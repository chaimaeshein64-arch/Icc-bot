#!/usr/bin/env python3
"""
ICC paper-trading bot (Indication - Correction - Continuation), SCI price action.

Modes
  scan      one pass over all symbols (signals + paper trades), then exit
  telegram-test  send one test message to check token and chat id
  loop      scan every minute, acts only when a new 15m candle has closed
  backtest  walk-forward replay on recent history (no look-ahead)

No real orders are ever placed. Data: Crypto.com public candles (no API key).
Optional Telegram alerts: set TELEGRAM_TOKEN and TELEGRAM_CHAT_ID.

Rules encoded (from the SCI course):
  * Structure only on 1H / 4H, levels on candle BODY closes, swings = 2 bars each side.
  * Indication : first 1H close beyond the last swing high (long) / swing low (short).
  * Correction : 15m counter-structure after the new high/low (lower highs for a long).
  * Continuation: 15m close above the last lower high, a higher low formed, and price
    back above the broken 1H level, with 4H and 1H not against the trade.
  * Stop below the last 15m higher low (+0.2 ATR), TP1 = the high made by the indication
    (take 50 percent, stop to entry), TP2 = next 4H swing, minimum R:R 1.5 to TP1 after fees.
Shorts are the exact mirror, done by negating prices.
"""
import argparse
import csv
import json
import math
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

API = "https://api.crypto.com/exchange/v1/public/get-candlestick"
TF_MS = {"15m": 900_000, "1h": 3_600_000, "4h": 14_400_000}

DEFAULTS = dict(
    symbols=["BTC_USDT", "SOL_USDT", "SHIB_USDT"],
    equity=57.0,            # paper account size in USDT
    risk_pct=0.01,          # 1 percent risk per trade
    max_lev=5.0,            # leverage cap
    max_open=2,             # max simultaneous paper positions
    fee=0.0005,             # 0.05 percent per side
    min_rr=1.5,             # minimum reward:risk to TP1 after fees
    swing_k=2,              # bars each side for a swing
    swing_tol=0.002,        # swings closer than 0.2 percent are one swing
    ind_lookback=36,        # how many 1H candles back an indication may be
    atr_buffer=0.2,         # stop buffer in ATR(14) of the 15m
    tz_offset_h=0,          # Morocco = UTC+0 (UTC+1 in Ramadan)
    flip_window=3,          # the confirming 15m close may be up to 3 candles old
    late_frac=0.5,          # skip if price already moved more than 0.5R from the entry
)


# ----------------------------------------------------------------------------
# data
# ----------------------------------------------------------------------------
def fetch_candles(symbol, tf, count=300, end_ts=None):
    q = {"instrument_name": symbol, "timeframe": tf, "count": count}
    if end_ts:
        q["end_ts"] = end_ts
    req = urllib.request.Request(API + "?" + urllib.parse.urlencode(q),
                                 headers={"User-Agent": "icc-bot/1.0"})
    with urllib.request.urlopen(req, timeout=20) as r:
        data = json.load(r)
    if data.get("code", 0) != 0:
        raise RuntimeError(f"API error: {data}")
    out = [dict(t=int(d["t"]), o=float(d["o"]), h=float(d["h"]), l=float(d["l"]),
                c=float(d["c"]), v=float(d["v"])) for d in data["result"]["data"]]
    out.sort(key=lambda x: x["t"])  # API returns newest first
    return out


def fetch_history(symbol, tf, n):
    got, end = {}, None
    while len(got) < n:
        page = fetch_candles(symbol, tf, 300, end)
        new = 0
        for c in page:
            if c["t"] not in got:
                got[c["t"]] = c
                new += 1
        if not page or new == 0:
            break
        end = page[0]["t"] - 1
    cs = sorted(got.values(), key=lambda c: c["t"])
    return cs[-n:]


def closed_only(cs, tf, now_ms):
    """t is the candle START time; drop the candle still forming."""
    return [c for c in cs if c["t"] + TF_MS[tf] <= now_ms]


def resample(c15, tf):
    ms = TF_MS[tf]
    per = ms // TF_MS["15m"]
    buckets = {}
    for c in c15:
        buckets.setdefault(c["t"] // ms * ms, []).append(c)
    out = []
    for t in sorted(buckets):
        b = buckets[t]
        if len(b) == per:  # complete buckets only
            out.append(dict(t=t, o=b[0]["o"], h=max(x["h"] for x in b),
                            l=min(x["l"] for x in b), c=b[-1]["c"],
                            v=sum(x["v"] for x in b)))
    return out


# ----------------------------------------------------------------------------
# structure
# ----------------------------------------------------------------------------
def body_hi(c):
    return max(c["o"], c["c"])


def body_lo(c):
    return min(c["o"], c["c"])


def swing_raw(cs, k):
    hb = [body_hi(c) for c in cs]
    lb = [body_lo(c) for c in cs]
    H, L = [], []
    for i in range(k, len(cs) - k):
        if all(hb[i] > hb[i - j] for j in range(1, k + 1)) and \
           all(hb[i] >= hb[i + j] for j in range(1, k + 1)):
            H.append((i, hb[i]))
        if all(lb[i] < lb[i - j] for j in range(1, k + 1)) and \
           all(lb[i] <= lb[i + j] for j in range(1, k + 1)):
            L.append((i, lb[i]))
    return H, L


def merge(pts, high, tol):
    """Several reactions at the same area count as ONE swing."""
    out = []
    for i, p in pts:
        if out and abs(p - out[-1][1]) / abs(out[-1][1]) < tol:
            if (high and p > out[-1][1]) or (not high and p < out[-1][1]):
                out[-1] = (i, p)
        else:
            out.append((i, p))
    return out


def swing_points(cs, k, tol):
    H, L = swing_raw(cs, k)
    return merge(H, True, tol), merge(L, False, tol)


def trend_of(H, L):
    if len(H) >= 2 and len(L) >= 2:
        if H[-1][1] > H[-2][1] and L[-1][1] > L[-2][1]:
            return "up"
        if H[-1][1] < H[-2][1] and L[-1][1] < L[-2][1]:
            return "down"
    return "range"


def atr(cs, n=14):
    trs = []
    for i in range(1, len(cs)):
        c, p = cs[i], cs[i - 1]
        trs.append(max(c["h"] - c["l"], abs(c["h"] - p["c"]), abs(c["l"] - p["c"])))
    trs = trs[-n:]
    return sum(trs) / len(trs) if trs else 0.0


def neg(cs):
    """Mirror the market so a short is searched as a long."""
    return [dict(t=c["t"], o=-c["o"], h=-c["l"], l=-c["h"], c=-c["c"], v=c["v"]) for c in cs]


# ----------------------------------------------------------------------------
# ICC detector (long). Shorts run on mirrored candles.
# ----------------------------------------------------------------------------
def find_long_setup(c15, c1h, c4h, p):
    k, tol = p["swing_k"], p["swing_tol"]
    if len(c1h) < 40 or len(c15) < 60 or len(c4h) < 20:
        return None

    # 4H must not be against the trade
    H4, L4 = swing_points(c4h, k, tol)
    if trend_of(H4, L4) == "down":
        return None

    rawH, rawL = swing_raw(c1h, k)
    n = len(c1h)
    ind = None
    for j in range(n - 1, max(n - 1 - p["ind_lookback"], 12), -1):
        H = merge([x for x in rawH if x[0] <= j - 1 - k], True, tol)
        L = merge([x for x in rawL if x[0] <= j - 1 - k], False, tol)
        if not H or not L:
            continue
        level = H[-1][1]
        # first 1H close beyond the last swing high = indication
        if c1h[j]["c"] > level and c1h[j - 1]["c"] <= level:
            ind = (j, level, L[-1][1])
            break
    if ind is None:
        return None
    j, level, last_low = ind

    seg = c1h[j:]
    if any(c["c"] < last_low for c in seg):  # structure broke: idea dead
        return None
    peak_i = j + max(range(len(seg)), key=lambda x: body_hi(seg[x]))
    ind_high = body_hi(c1h[peak_i])

    # 1H trend now must not be down
    H1, L1 = swing_points(c1h, k, tol)
    if trend_of(H1, L1) == "down":
        return None

    # correction on 15m, starting from the peak
    t_peak = c1h[peak_i]["t"]
    w = [c for c in c15 if c["t"] >= t_peak]
    if len(w) < 8:
        return None
    q = max(range(len(w)), key=lambda x: body_hi(w[x]))
    corr = w[q:]
    if len(corr) < 8:
        return None
    ci = min(range(len(corr)), key=lambda x: body_lo(corr[x]))
    corr_low = body_lo(corr[ci])
    Hc, Lc = swing_points(corr, k, tol)
    lows_after = [x for x in Lc if x[0] > ci]
    if not lows_after:
        return None
    hl_i, hl_body = lows_after[-1]
    if hl_body <= corr_low:
        return None
    highs_before = [x for x in Hc if x[0] < hl_i and x[1] < ind_high]
    if not highs_before:
        return None
    lh = highs_before[-1][1]

    # continuation: one of the last 2 closed 15m candles is the first close above lh
    n15 = len(c15)
    flip = None
    for idx in range(n15 - 1, n15 - 1 - p["flip_window"], -1):
        if c15[idx]["c"] > lh and c15[idx - 1]["c"] <= lh and c15[idx]["c"] > level:
            flip = idx
            break
    if flip is None:
        return None

    entry = c15[flip]["c"]
    a = atr(c15[:flip + 1])
    sl = corr[hl_i]["l"] - p["atr_buffer"] * a
    tp1 = ind_high
    if not (sl < entry < tp1):
        return None
    risk = entry - sl
    above = [x[1] for x in H4 if x[1] > tp1]
    tp2 = min(above) if above else max(entry + 3 * risk, tp1 + risk)  # always beyond TP1

    fees = p["fee"] * 2 * entry
    rr = (tp1 - entry - fees) / (risk + fees)
    if rr < p["min_rr"]:
        return None
    return dict(side="long", entry=entry, sl=sl, tp1=tp1, tp2=tp2, rr=rr, level=level,
                ind_high=ind_high, ind_t=c1h[j]["t"], corr_low=corr_low, lh=lh,
                flip_t=c15[flip]["t"], bar_t=c15[flip]["t"], trend4=trend_of(H4, L4))


def get_signal(c15, c1h, c4h, p):
    long_ = find_long_setup(c15, c1h, c4h, p)
    sh = find_long_setup(neg(c15), neg(c1h), neg(c4h), p)
    if sh:
        for key in ("entry", "sl", "tp1", "tp2", "level", "ind_high", "corr_low", "lh"):
            sh[key] = -sh[key]
        sh["side"] = "short"
    cands = [s for s in (long_, sh) if s]
    return max(cands, key=lambda s: s["rr"]) if cands else None  # ONE trade only


# ----------------------------------------------------------------------------
# sizing + paper book
# ----------------------------------------------------------------------------
def size_position(equity, entry, sl, risk_pct, max_lev):
    dist = abs(entry - sl)
    qty = equity * risk_pct / dist
    qty = min(qty, equity * max_lev / entry)  # leverage cap lowers the size, not the stop
    notional = qty * entry
    return dict(qty=qty, notional=notional, lev=max(1, math.ceil(notional / equity)),
                risk=qty * dist)


class Book:
    def __init__(self, path, equity):
        self.path = path
        if path and os.path.exists(path):
            with open(path) as f:
                self.s = json.load(f)
            self.s.setdefault("last_scan", {})
        else:
            self.s = dict(equity=equity, start=equity, open=[], closed=[], last_flip={}, last_scan={})

    def save(self):
        if self.path:
            keep = {k: v for k, v in self.s.items() if k != "last_scan"}
            with open(self.path, "w") as f:
                json.dump(keep, f, indent=1)

    def has_open(self, sym):
        return any(x["sym"] == sym for x in self.s["open"])

    def open_pos(self, sym, sig, sz):
        pos = dict(sym=sym, side=sig["side"], entry=sig["entry"], sl=sig["sl"], tp1=sig["tp1"],
                   tp2=sig["tp2"], qty=sz["qty"], qty_open=sz["qty"], risk=sz["risk"],
                   tp1_hit=False, pnl=0.0, checked_t=sig["bar_t"], opened_t=sig["bar_t"])
        self.s["open"].append(pos)
        return pos

    def _close_part(self, pos, qty, px, fee):
        d = 1 if pos["side"] == "long" else -1
        net = (px - pos["entry"]) * qty * d - fee * (pos["entry"] + px) * qty
        pos["pnl"] += net
        pos["qty_open"] -= qty
        self.s["equity"] += net

    def update(self, sym, candles, fee):
        """Walk new CLOSED 15m candles. If SL and TP touch in one candle, SL wins."""
        done = []
        for pos in [x for x in self.s["open"] if x["sym"] == sym]:
            d = 1 if pos["side"] == "long" else -1
            for c in candles:
                if c["t"] <= pos["checked_t"]:
                    continue
                pos["checked_t"] = c["t"]
                hit_sl = c["l"] <= pos["sl"] if d == 1 else c["h"] >= pos["sl"]
                if hit_sl:
                    reason = "BE" if pos["tp1_hit"] else "SL"
                    self._close_part(pos, pos["qty_open"], pos["sl"], fee)
                    done.append((pos, reason, c["t"]))
                    break
                hit = lambda lvl: (c["h"] >= lvl) if d == 1 else (c["l"] <= lvl)
                if not pos["tp1_hit"] and hit(pos["tp1"]):
                    self._close_part(pos, pos["qty"] * 0.5, pos["tp1"], fee)
                    pos["tp1_hit"] = True
                    pos["sl"] = pos["entry"]  # stop to entry after TP1
                if pos["tp1_hit"] and hit(pos["tp2"]):
                    self._close_part(pos, pos["qty_open"], pos["tp2"], fee)
                    done.append((pos, "TP2", c["t"]))
                    break
        for pos, reason, t in done:
            self.s["open"].remove(pos)
            rec = dict(sym=pos["sym"], side=pos["side"], entry=pos["entry"], opened_t=pos["opened_t"],
                       closed_t=t, reason=reason, pnl=pos["pnl"], r=pos["pnl"] / pos["risk"])
            self.s["closed"].append(rec)
        return [d_[0] for d_ in done]

    def stats(self):
        tr = self.s["closed"]
        n = len(tr)
        if not n:
            return dict(trades=0)
        wins = [t for t in tr if t["pnl"] > 0]
        eq, peak, dd = self.s["start"], self.s["start"], 0.0
        for t in tr:
            eq += t["pnl"]
            peak = max(peak, eq)
            dd = max(dd, (peak - eq) / peak)
        return dict(trades=n, win_rate=len(wins) / n, total_r=sum(t["r"] for t in tr),
                    avg_r=sum(t["r"] for t in tr) / n, pnl=sum(t["pnl"] for t in tr),
                    equity=self.s["equity"], max_dd=dd)


# ----------------------------------------------------------------------------
# output (Darija)
# ----------------------------------------------------------------------------
def fmt_price(x):
    return f"{x:.8f}".rstrip("0").rstrip(".") if abs(x) < 1 else f"{x:,.2f}"


def fmt_time(t_ms, tz):
    return (datetime.fromtimestamp(t_ms / 1000, tz=timezone.utc) + timedelta(hours=tz)).strftime("%H:%M %d/%m")


def in_session(t_ms, tz):
    h = ((datetime.fromtimestamp(t_ms / 1000, tz=timezone.utc) + timedelta(hours=tz)).hour * 60
         + (datetime.fromtimestamp(t_ms / 1000, tz=timezone.utc)).minute)
    return 8 * 60 <= h < 11 * 60 or 14 * 60 + 30 <= h < 17 * 60 + 30


def format_signal(sym, sig, sz, p):
    tz = p["tz_offset_h"]
    long_ = sig["side"] == "long"
    head = ("🟢 لونگ" if long_ else "🔴 شورت") + f" {sym.replace('_USDT', '')} — {fmt_time(sig['flip_t'], tz)}"
    lines = [
        head,
        f"- الترند 4H: {({'up': 'صاعد', 'down': 'هابط', 'range': 'تجميع'})[sig['trend4']]}",
        f"- Indication: شمعة 1H سدّات {'فوق' if long_ else 'تحت'} {fmt_price(sig['level'])} ({fmt_time(sig['ind_t'], tz)})",
        f"- Correction: رجع لـ {fmt_price(sig['corr_low'])}",
        f"- Continuation: شمعة 15m سدّات {'فوق' if long_ else 'تحت'} {fmt_price(sig['lh'])}",
        f"- الدخول: {fmt_price(sig['entry'])}" + (f" (الثمن دابا {fmt_price(sig['cur'])})" if "cur" in sig else ""),
        f"- الـ Stop: {fmt_price(sig['sl'])}",
        f"- TP1 (سدّي النص وحطي الـ stop ف الدخول): {fmt_price(sig['tp1'])}",
        f"- TP2: {fmt_price(sig['tp2'])}",
        f"- R:R: 1:{sig['rr']:.1f}",
        f"- الحجم: {sz['notional']:.1f} USDT (رافعة ~{sz['lev']}x) — الخسارة إلا ضرب الستوب: {sz['risk']:.2f} USDT",
    ]
    if not in_session(sig["flip_t"], tz):
        lines.append("- ⚠️ برا وقت لندن/نيويورك: الفوليوم ضعيف")
    lines.append("شوفي الشارت قبل ما تدخلي. ماشي نصيحة مالية.")
    return "\n".join(lines)


def telegram(msg):
    """Returns (ok, detail). Never raises: alerts must not crash the bot."""
    tok, chat = os.environ.get("TELEGRAM_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if not tok or not chat:
        return False, "TELEGRAM_TOKEN / TELEGRAM_CHAT_ID not set"
    try:
        data = urllib.parse.urlencode({"chat_id": chat, "text": msg}).encode()
        urllib.request.urlopen(f"https://api.telegram.org/bot{tok}/sendMessage", data, timeout=15)
        return True, "sent"
    except urllib.error.HTTPError as e:
        detail = f"HTTP {e.code} (401 = token غالط, 400/403 = chat id غالط ولا ما ضغطتيش Start)"
    except Exception as e:
        detail = str(e).replace(tok, "***")
    print("telegram failed:", detail, file=sys.stderr)
    return False, detail


# ----------------------------------------------------------------------------
# runners
# ----------------------------------------------------------------------------
def scan_symbol(sym, book, p, verbose=True):
    now = int(time.time() * 1000)
    c15 = closed_only(fetch_candles(sym, "15m", 300), "15m", now)
    c1h = closed_only(fetch_candles(sym, "1h", 300), "1h", now)
    c4h = closed_only(fetch_candles(sym, "4h", 300), "4h", now)
    if not c15:
        return
    last_t = c15[-1]["t"]
    if book.s["last_scan"].get(sym) == last_t:
        return  # nothing new
    book.s["last_scan"][sym] = last_t

    for pos in book.update(sym, c15, p["fee"]):
        r = pos["pnl"] / pos["risk"]
        msg = f"📕 {sym} {pos['side']} تسدات | {r:+.2f}R | {pos['pnl']:+.2f} USDT"
        print(msg)
        telegram(msg)

    if book.has_open(sym) or len(book.s["open"]) >= p["max_open"]:
        book.save()
        return
    sig = get_signal(c15, c1h, c4h, p)
    if not sig:
        if verbose:
            print(f"⚪ {sym} | الثمن {fmt_price(c15[-1]['c'])} | ما كاين حتى setup")
        book.save()
        return
    if book.s["last_flip"].get(sym) == sig["flip_t"]:
        book.save()
        return
    book.s["last_flip"][sym] = sig["flip_t"]
    cur = c15[-1]["c"]
    risk = abs(sig["entry"] - sig["sl"])
    moved = (cur - sig["entry"]) if sig["side"] == "long" else (sig["entry"] - cur)
    if moved > p["late_frac"] * risk or (cur <= sig["sl"] if sig["side"] == "long" else cur >= sig["sl"]):
        print(f"⏭️ {sym} {sig['side']} setup فات الوقت (الثمن بعد على الدخول)، تخطيته")
        book.save()
        return
    sig["cur"] = cur
    sz = size_position(book.s["equity"], sig["entry"], sig["sl"], p["risk_pct"], p["max_lev"])
    book.open_pos(sym, sig, sz)
    msg = format_signal(sym, sig, sz, p)
    print(msg + "\n(paper trade تسجلات)")
    telegram(msg)
    book.save()


def backtest(sym, days, p):
    n = days * 96 + 500
    c15 = fetch_history(sym, "15m", n)
    book = Book(None, p["equity"])
    last_flip = None
    warm = 420
    for i in range(warm, len(c15)):
        w = c15[:i + 1]
        book.update(sym, [w[-1]], p["fee"])
        if book.has_open(sym):
            continue
        sig = get_signal(w[-500:], resample(w[-800:], "1h"), resample(w[-1600:], "4h"), p)
        if not sig or sig["flip_t"] == last_flip or sig["flip_t"] != w[-1]["t"]:
            continue
        last_flip = sig["flip_t"]
        sz = size_position(book.s["equity"], sig["entry"], sig["sl"], p["risk_pct"], p["max_lev"])
        book.open_pos(sym, sig, sz)
    return book


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("mode", choices=["scan", "loop", "backtest", "telegram-test"])
    ap.add_argument("--symbols", nargs="+", default=DEFAULTS["symbols"])
    ap.add_argument("--equity", type=float, default=DEFAULTS["equity"])
    ap.add_argument("--risk", type=float, default=DEFAULTS["risk_pct"] * 100, help="percent risk per trade")
    ap.add_argument("--max-lev", type=float, default=DEFAULTS["max_lev"])
    ap.add_argument("--days", type=int, default=20, help="backtest length in days")
    ap.add_argument("--state", default="paper_state.json")
    a = ap.parse_args()
    p = dict(DEFAULTS, equity=a.equity, risk_pct=a.risk / 100, max_lev=a.max_lev)

    if a.mode == "telegram-test":
        ok, detail = telegram("✅ بوت ICC خدام. غادي توصلك هنا الإشارات.")
        print("telegram:", "OK" if ok else "FAILED", "-", detail)
        sys.exit(0 if ok else 1)

    if a.mode == "backtest":
        total = []
        for sym in a.symbols:
            b = backtest(sym, a.days, p)
            print(sym, json.dumps(b.stats(), indent=1))
            total += b.s["closed"]
        with open("backtest_trades.csv", "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=["sym", "side", "entry", "opened_t", "closed_t", "reason", "pnl", "r"])
            w.writeheader()
            w.writerows(total)
        print("trades saved to backtest_trades.csv")
        return

    book = Book(a.state, a.equity)
    while True:
        for sym in a.symbols:
            try:
                scan_symbol(sym, book, p)
            except Exception as e:
                print(f"{sym} error: {e}", file=sys.stderr)
        if a.mode == "scan":
            print("stats:", json.dumps(book.stats()))
            break
        time.sleep(60)


if __name__ == "__main__":
    main()
