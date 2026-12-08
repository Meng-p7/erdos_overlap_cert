from pathlib import Path
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
import time
if not __debug__:
    raise SystemExit('Run this proof checker without -O or -OO; assertions are required.')
DATA = (Path(__file__).resolve().parent.parent / 'certificates' / 'best_l60.dat').read_text(); assert __debug__, 'Assertions must be enabled'; started = time.monotonic(); lines = [list(map(int, s.split())) for s in DATA.splitlines() if s.strip()]; assert len(lines) == 19 * 6; cells = [lines[i:i + 6] for i in range(0, len(lines), 6)]; W = [F(x, 4) for x in [4, 22, 23, 32, 33, 44, 45, 57, 58, 72, 74, 82, 84, 108, 132, 138, 140, 160]]; C = 10 ** 8; S = 10 ** 60; N = 4096; params = []; rects = []
for g, sc, q, a, b, d in cells:
    assert len(g) == 4 and len(sc) == 7; assert all((len(v) == 18 for v in (q, a, b, d))); assert sc[1] >= 0 and sc[2] >= 0 and (min(q) > 0); assert 0 <= g[0] < g[1] <= 32 and 0 <= g[2] < g[3] <= 32; rects.append(tuple([F(x, 32) for x in g[:2]] + [F(x, 128) for x in g[2:]])); params.append([[F(x, C) for x in v] for v in (sc, q, a, b, d)])

def cover(rs):
    assert all((0 <= a < b <= 1 and 0 <= c < d <= F(1, 4) for a, b, c, d in rs)); xs = sorted({x for a, b, c, d in rs for x in (a, b)}); ys = sorted({y for a, b, c, d in rs for y in (c, d)}); assert (xs[0], xs[-1], ys[0], ys[-1]) == (0, 1, 0, F(1, 4))
    for yl, yh in zip(ys, ys[1:]):
        y = (yl + yh) / 2; end = F(0)
        for a, b in sorted(((a, b) for a, b, c, d in rs if c < y < d)):
            assert a == end; end = b
        assert end == 1
    for x in xs:
        for y in ys:
            assert any((a <= x <= b and c <= y <= d for a, b, c, d in rs))
    assert sum(((b - a) * (d - c) for a, b, c, d in rs)) == F(1, 4); return (len(xs) - 1) * (len(ys) - 1)
cover(rects);
def ceil(n, d):
    assert d > 0; return -(-n // d)

def exact(x):
    x = F(x) * S; return (x.numerator // x.denominator, ceil(x.numerator, x.denominator))

def add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def neg(x):
    return (-x[1], -x[0])

def scale(x, r):
    r = F(r); a, b = x if r >= 0 else (x[1], x[0]); return (a * r.numerator // r.denominator, ceil(b * r.numerator, r.denominator))

def mul(x, y):
    p = [a * b for a in x for b in y]; return (min(p) // S, ceil(max(p), S))

def mag(x):
    return max(abs(x[0]), abs(x[1]))

def down(x, digits):
    x = F(x); return F(x.numerator * 10 ** digits // x.denominator, 10 ** digits)

def up(x, digits):
    return -down(-F(x), digits)

def chordplus(x, y):
    if x >= 0 and y >= 0:
        return F(x + y, 2)
    if x <= 0 and y <= 0:
        return F(0)
    return F(max(x, y) ** 2, 2 * abs(x - y))

def bank_enclosures():
    CS = []
    for w in W:
        x = w / N; assert 0 <= x <= F(5, 512); cs = []
        for odd in (0, 1):
            v = sum(((-1) ** k * x ** (2 * k + odd) / factorial(2 * k + odd) for k in range(17))); e = x ** (34 + odd) / factorial(34 + odd); cs.append((exact(v - e)[0], exact(v + e)[1]))
        dc, ds = cs; c, s = ((S, S), (0, 0)); grid = [(c, s)]
        for k in range(2 * N):
            c, s = (add(mul(c, dc), neg(mul(s, ds))), add(mul(s, dc), mul(c, ds))); grid.append((c, s))
        CS.append(grid)
    result = []
    for i, (sc, q, a, b, d) in enumerate(params):
        A, B, D, E, theta, kappa, mu = sc; za, zb, _, _ = rects[i]; zs = [za, zb]; sj = [scale(CS[j][N][1], 1 / W[j]) for j in range(18)]; H = exact(A - 2 * B / 3 + 16 * D / 15)
        for qq, sn in zip(q, sj):
            H = add(H, scale(mul(sn, sn), -qq))
        aux = sum(((aa * aa + bb * bb) / qq for aa, bb, qq in zip(a, b, q))); bs = [add(exact(bb), scale(sn, dd)) for bb, sn, dd in zip(b, sj, d)]; MP = 2 * B + 48 * D + sum(((qq + abs(dd)) * w * w for qq, dd, w in zip(q, d, W))); MR = 2 * abs(mu) + 2 * sum(((abs(aa) + F(mag(bb), S)) * w * w for aa, bb, w in zip(a, bs, W))); psum = 0; plower = F(0); previous = None; qsum = [0, 0]
        for k in range(N + 1):
            u = F(k, N); t = 2 * u; pe = exact(A - B * t * t + D * t ** 4); po = exact(E * t); re = exact(-theta - mu * u * u); ro = exact(-2 * kappa * u)
            for j in range(18):
                ct, st = CS[j][2 * k]; cu, su = CS[j][k]; pe = add(pe, scale(ct, -q[j])); po = add(po, scale(st, d[j])); re = add(re, scale(cu, 2 * a[j])); ro = add(ro, mul(scale(su, 2), bs[j]))
            pp, pm = (add(pe, po), add(pe, neg(po))); weight = 1 if k in (0, N) else 2; psum += weight * (max(pp[1], 0) + max(pm[1], 0))
            if previous is not None:
                plower += chordplus(previous[0][0], pp[0]) + chordplus(previous[1][0], pm[0])
            previous = (pp, pm)
            for j, z in enumerate(zs):
                oz = add(ro, exact(4 * D * z * u ** 3)); qsum[j] += weight * max(mag(re), mag(oz))
        PU = F(psum, N * S) + 4 * MP / (3 * N * N); PL = 2 * plower / (N * S) - 4 * MP / (3 * N * N); QU = [F(qsum[j], 2 * N * S) + (MR + 24 * D * abs(zs[j])) / (12 * N * N) for j in range(2)]; assert PL >= F(999, 1000); result.append([up(PU, 9), down(F(H[0], S), 9), up(aux, 9)] + [up(x, 9) for x in QU])
    return result
enc = bank_enclosures()
for i, e in enumerate(enc):
    print('BANK', i, [int(x * 10 ** 9) for x in e], flush=True)

def numerator(i, en, z, v, Q, even=False, beta=F(0)):
    A, B, D, E, theta, kappa, mu = params[i][0]
    if even:
        E = kappa = F(0)
    return en[1] - en[2] + beta - Q - B * z * z / 2 - 6 * D * v * v + (E + kappa) * z + mu * v

def original_ratios(es, extra=F(0), slope=F(0), baseline=F(0)):
    vals = []
    for i, en in enumerate(es):
        za, zb, va, vb = rects[i]; k, ss = (extra, slope) if i == 9 else (F(0), F(0)); assert en[0] > ss; vals.extend(((numerator(i, en, z, v, Q) + k - ss * baseline) / (en[0] - ss) for z, Q in zip((za, zb), en[3:]) for v in (va, vb)))
    return vals
b42 = min(original_ratios(enc)); assert b42 > F(151, 400); CE = ceil(S * 5 ** 64, 8 ** 64 * factorial(64)); SE = ceil(S * 5 ** 65, 8 ** 65 * factorial(65));
@lru_cache(maxsize=60000)
def trig(t):
    t = F(t); assert 0 <= t <= 80; x = t / 128; n, d = (x.numerator ** 2, x.denominator ** 2); ct, st = ((S, S), exact(x)); c, s = (ct, st)
    for k in range(1, 32):
        dc = d * (2 * k - 1) * (2 * k); ds = d * (2 * k) * (2 * k + 1); ct = (-ct[1] * n // dc, ceil(-ct[0] * n, dc)); st = (-st[1] * n // ds, ceil(-st[0] * n, ds)); c, s = (add(c, ct), add(s, st))
    c = (c[0] - CE, c[1] + CE); s = (s[0] - SE, s[1] + SE)
    for k in range(7):
        s, c = (scale(mul(s, c), 2), add(scale(mul(c, c), 2), (-S, -S)))
    assert c[0] <= c[1] and s[0] <= s[1]; return (c, s)

def function(poly, co, si):

    def values(t):
        val = exact(sum((p * t ** j for j, p in enumerate(poly)))); der = exact(sum((j * p * t ** (j - 1) for j, p in enumerate(poly) if j)))
        for w, a, b in zip(W, co, si):
            cs, sn = trig(w * t); val = add(val, add(mul(a, cs), mul(b, sn))); der = add(der, add(scale(mul(a, sn), -w), scale(mul(b, cs), w)))
        return (val, der)

    def primitive(t, alpha=F(1), beta=F(0)):
        val = exact(sum((p * (alpha * t ** (j + 1) / F(j + 1) + beta * t ** (j + 2) / F(j + 2)) for j, p in enumerate(poly))))
        for w, a, b in zip(W, co, si):
            cs, sn = trig(w * t); cp = add(scale(sn, (alpha + beta * t) / w), scale(cs, beta / (w * w))); sp = add(scale(cs, -(alpha + beta * t) / w), scale(sn, beta / (w * w))); val = add(val, add(mul(a, cp), mul(b, sp)))
        return val
    return (values, primitive)

def cell_range(values, M, x, y):
    mid, rad = ((x + y) / 2, (y - x) / 2); val, der = values(mid); error = scale((mag(der),) * 2, rad)[1] + exact(M * rad * rad / 2)[1]; return (val[0] - error, val[1] + error)

def integrate(values, primitive, M, length, absolute):
    total = (0, 0)
    for k in range(1024):
        stack = [(length * F(k, 1024), length * F(k + 1, 1024), 0)]
        while stack:
            x, y, depth = stack.pop(); lo, hi = cell_range(values, M, x, y)
            if lo >= 0:
                piece = add(primitive(y), neg(primitive(x)))
            elif hi <= 0:
                piece = neg(add(primitive(y), neg(primitive(x)))) if absolute else (0, 0)
            elif depth < 10:
                mid = (x + y) / 2; stack.extend(((mid, y, depth + 1), (x, mid, depth + 1))); continue
            else:
                upper = max(abs(lo), abs(hi)) if absolute else max(0, hi); piece = (0, scale((upper,) * 2, y - x)[1])
            total = add(total, piece)
    return (F(total[0], S), F(total[1], S))
sc, q, a, b, d = params[9]; A, B, D, E, theta, kappa, mu = sc; sj = [scale(trig(w)[1], 1 / w) for w in W]; bs = [add(exact(bb), scale(sn, dd)) for bb, sn, dd in zip(b, sj, d)]; H = exact(A - 2 * B / 3 + 16 * D / 15)
for qq, sn in zip(q, sj):
    H = add(H, scale(mul(sn, sn), -qq))
aux = sum(((aa * aa + bb * bb) / qq for aa, bb, qq in zip(a, b, q))); MP = 2 * B + 48 * D + sum(((qq + abs(dd)) * w * w for qq, dd, w in zip(q, d, W))); kernels = {sign: function([A, sign * E, -B, 0, D], [exact(-qq) for qq in q], [exact(sign * dd) for dd in d]) for sign in (1, -1)}; PU = F(0)
for sign in (1, -1):
    PU += integrate(*kernels[sign], MP, F(2), False)[1]
Qends = []
for z in (F(0), F(1, 32)):
    MR = 2 * abs(mu) + 24 * D * z + 2 * sum(((abs(aa) + F(mag(bb), S)) * w * w for aa, bb, w in zip(a, bs, W))); QU = F(0)
    for sign in (1, -1):
        fn, pr = function([-theta, -sign * 2 * kappa, -mu, sign * 4 * D * z], [exact(2 * aa) for aa in a], [scale(bb, 2 * sign) for bb in bs]); QU += integrate(fn, pr, MR, F(1), True)[1] / 2
    Qends.append(up(QU, 12))
refined = [up(PU, 12), down(F(H[0], S), 12), up(aux, 12)] + Qends; es = enc.copy(); es[9] = refined
for sign in (1, -1):
    fn, _ = kernels[sign]
    for j in range(64):
        x = F(299, 200) + F(j, 6400); assert F(cell_range(fn, MP, x, x + F(1, 6400))[0], S) > F(1, 200000)
local = F(1, 100) * F(1, 200000) * F(1, 4); assert local == F(1, 80000000); b43 = min(original_ratios(es, extra=local)); assert b43 > b42; trig.cache_clear(); t1, t2 = (2 - 2 * b43, 2 - b43); assert 0 < t1 < t2 < 2; stack = []
for start, stop, region in ((t1, t2, 1), (t2, F(2), 2)):
    stack.extend(((start + (stop - start) * F(k, 128), start + (stop - start) * F(k + 1, 128), region, 0) for k in range(128)))
total = (0, 0); slope_total = (0, 0); counts = [0, 0, 0, 0];
def weighted(sign, alpha, beta, left, right):
    pr = kernels[sign][1]; return add(pr(right, alpha, beta), neg(pr(left, alpha, beta)))
while stack:
    left, right, region, depth = stack.pop(); mid = (left + right) / 2; p = cell_range(kernels[1][0], MP, left, right); n = cell_range(kernels[-1][0], MP, left, right); pzero, nzero = (p[1] <= 0, n[1] <= 0); ppos, npos = (p[0] >= 0, n[0] >= 0)
    if region == 1 and (pzero or nzero) or (pzero and nzero):
        counts[1] += 1; continue
    value = svalue = None
    if region == 2 and ppos and nzero:
        value = weighted(1, -t2, 1, left, right); svalue = weighted(1, 1, 0, left, right)
    elif region == 2 and npos and pzero:
        value = weighted(-1, -t2, 1, left, right); svalue = weighted(-1, 1, 0, left, right)
    elif ppos and npos:
        diff = (p[0] - n[1], p[1] - n[0])
        if diff[0] >= 0 or diff[1] <= 0:
            small = -1 if diff[0] >= 0 else 1
            if region == 1:
                value = weighted(small, -t1, 1, left, right); svalue = weighted(small, 2, 0, left, right)
            else:
                value = add(weighted(-small, -t2, 1, left, right), weighted(small, b43, 0, left, right)); svalue = add(weighted(1, 1, 0, left, right), weighted(-1, 1, 0, left, right))
    if value is not None:
        assert value[1] >= 0 and svalue[1] >= 0; total = add(total, (max(0, value[0]), value[1])); slope_total = add(slope_total, (max(0, svalue[0]), svalue[1])); counts[0] += 1
    elif depth < 24:
        stack.extend(((left, mid, region, depth + 1), (mid, right, region, depth + 1))); counts[3] += 1
    else:
        pp, nn = ((max(0, p[0]), max(0, p[1])), (max(0, n[0]), max(0, n[1]))); upper = scale((min(pp[1], nn[1]),) * 2, right - t1)[1]
        if region == 2:
            diffabs = max(abs(pp[0] - nn[1]), abs(pp[1] - nn[0])); upper += scale((diffabs,) * 2, right - t2)[1]
        total = add(total, (0, scale((upper,) * 2, right - left)[1])); su = 2 * min(pp[1], nn[1]) if region == 1 else pp[1] + nn[1]; slope_total = add(slope_total, (0, scale((su,) * 2, right - left)[1])); counts[2] += 1
Klo, Khi = [F(x, S) for x in total]; Slo, Shi = [F(x, S) for x in slope_total]; assert 0 < Klo <= Khi and 0 < Slo <= Shi; assert Khi - Klo < F(1, 10 ** 14) and Shi - Slo < F(1, 10 ** 13); kcharge, scharge = (down(Klo, 12), down(Slo, 12)); assert kcharge >= 0 and scharge >= 0; assert Khi <= kcharge + F(1, 10 ** 12) and Shi <= scharge + F(1, 10 ** 12); b44 = min(original_ratios(es, kcharge, scharge, b43)); assert b44 > b43; trig.cache_clear(); U, H, Tbar, Q0, Q1 = refined; beta = F(sum((10000 * bb * bb // qq for bb, qq in zip(cells[9][4], cells[9][2]))), 10 ** 12); assert beta > F(1, 100000); Z = F(1, 32); rr = F(3, 128); v0 = F(21, 128); v1 = F(11, 64);
def qline(z):
    return Q0 + (Q1 - Q0) * z / Z

def twenty_cover(zd, loss9, loss11, credit, qe, qo):
    assert U > loss9 + scharge; left = [numerator(9, refined, z, v, Q, True, credit) / (U - loss9) for z, Q in ((F(0), Q0), (zd, qe)) for v in (v0, v1)]; middle = [(numerator(9, refined, z, v, Q) + kcharge - scharge * b43) / (U - loss9 - scharge) for z, Q in ((zd, qo), (rr, qline(rr))) for v in (v0, v1)]; D8 = params[8][0][2]; en8 = enc[8]; right = [numerator(8, en8, z, v, Q) / en8[0] for z, Q in ((rr, en8[3] + D8 * (Z - rr)), (F(1, 16), en8[4])) for v in (v0, v1)]; rs = [(F(0), zd, v0, v1), (zd, rr, v0, v1), (rr, F(1, 16), v0, v1)]; other = []; assert rects[8] == (Z, F(1, 16), v0, v1) and rects[9] == (0, Z, v0, v1)
    for i, en in enumerate(enc):
        if i in (8, 9):
            continue
        za, zb, va, vb = rects[i]; area = en[0] - (loss11 if i == 11 else 0); assert area > 0; other.extend((numerator(i, en, z, v, Q) / area for z, Q in zip((za, zb), en[3:]) for v in (va, vb))); rs.append(rects[i])
    boxes = cover(rs); assert len(rs) == 20 and len(left + middle + right + other) == 80 and (boxes == 56); return left + middle + right + other
oldzd = F(1, 4608); oldvals = twenty_cover(oldzd, F(0), F(0), F(1, 100000), Q0 + D * oldzd, qline(oldzd)); b45 = min(oldvals); assert b45 > b44; PAIRS = [(12, 29, 35259, 35910), (12, 30, 7162, 7294), (13, 20, 52742, 53605), (13, 27, 75966, 76861), (13, 28, 62460, 63614), (14, 19, 7027, 7257), (14, 21, 40149, 40912), (14, 22, 100118, 102102), (14, 24, 162261, 165285), (14, 26, 25849, 25711), (14, 27, 12796, 13545), (15, 19, 105205, 107130), (15, 20, 1539, 1103), (15, 25, 138664, 141243), (15, 26, 88314, 90571), (16, 16, 43654, 44457), (16, 19, 81410, 83325), (16, 22, 33625, 34561), (16, 23, 115981, 117547), (17, 20, 189976, 193420), (17, 21, 43064, 43436), (17, 23, 68972, 70860), (18, 18, 70191, 71309), (18, 21, 144401, 147533), (19, 22, 72995, 73943), (20, 20, 1662, 2051)]; assert len(PAIRS) == 26; h = F(1, 2000); Hlim = F(31, 1000); losses = {}
for ri, pos in ((9, 2), (11, 3)):
    scalar, qq, aa, bb, dd = params[ri]; a0, b0, d0, e0, *_ = scalar; c = [F(0)] * 16; c[0] = a0; c[1] = e0; c[2] = -b0; c[4] = d0
    for j in range(16):
        if j % 2 == 0:
            c[j] -= sum((qj * (-1) ** (j // 2) * w ** j / factorial(j) for qj, w in zip(qq, W)))
        else:
            c[j] += sum((dj * (-1) ** ((j - 1) // 2) * w ** j / factorial(j) for dj, w in zip(dd, W)))
    err = sum(((qj + abs(dj)) * (w * Hlim) ** 16 / factorial(16) for qj, dj, w in zip(qq, dd, W))); de = sum(((qj + abs(dj)) * w * (w * Hlim) ** 15 / factorial(15) for qj, dj, w in zip(qq, dd, W))); additions = {}; removals = {}
    for entry in PAIRS:
        kk, ll = entry[:2]; gamma = F(entry[pos], C); assert 0 < kk <= ll and gamma > 0 and ((kk + ll + 2) * h <= Hlim)
        for j in (kk, ll):
            additions[j] = additions.get(j, F(0)) + gamma
        for j in (kk + ll, kk + ll + 1):
            removals[j] = removals.get(j, F(0)) + gamma / 2
    assert not set(additions) & set(removals) and c[2] > 0; val = lambda t: sum((c[j] * t ** j for j in range(16)))
    for j in set(additions) | set(removals):
        derivative = 2 * c[2] * j * h - abs(c[1]) - de - sum((n * abs(c[n]) * ((j + 1) * h) ** (n - 1) for n in range(3, 16))); assert derivative > 0
    for j, gamma in additions.items():
        assert max(val((j + 1) * h), val(-(j + 1) * h)) + err + gamma < 0
    for j, gamma in removals.items():
        assert min(val(j * h), val(-j * h)) - err - gamma > 0
    losses[ri] = 2 * h * sum((F(entry[pos], C) for entry in PAIRS))
assert losses == {9: F(890721, 50000000000), 11: F(362917, 20000000000)}; assert Hlim < 1 and b45 > b43; OUT = 10 ** 15; zd = F('0.000555552332146830');
def abslinear(av, bv):
    aa = (av[0] + av[1]) // 2; bb = (bv[0] + bv[1]) // 2; ea = max(aa - av[0], av[1] - aa); eb = max(bb - bv[0], bv[1] - bb)
    if 2 * N * abs(aa) >= abs(bb):
        base = ceil(abs(aa) * OUT, S * N)
    else:
        base = ceil(aa * aa * OUT, S * abs(bb)) + ceil(abs(bb) * OUT, 4 * S * N * N)
    return base + ceil(ea * OUT, S * N) + ceil(eb * OUT, 4 * S * N * N)
ca = [exact(2 * aa) for aa in a]; cad = [exact(-2 * aa * w) for aa, w in zip(a, W)]; cb = [scale(x, 2) for x in bs]; cbd = [scale(x, 2 * w) for x, w in zip(bs, W)]; rot = [trig(w / N) for w in W]; cur = [trig(w / (2 * N)) for w in W]; totals = [0, 0]
for i in range(N):
    u = F(2 * i + 1, 2 * N); ev = exact(-theta - mu * u * u); ed = exact(-2 * mu * u); ov = exact(-2 * kappa * u); od = exact(-2 * kappa)
    for j, (cs, sn) in enumerate(cur):
        ev = add(ev, mul(ca[j], cs)); ed = add(ed, mul(cad[j], sn)); ov = add(ov, mul(cb[j], sn)); od = add(od, mul(cbd[j], cs))
    cub = exact(4 * D * zd * u ** 3); cubd = exact(12 * D * zd * u * u)
    for mode in range(2):
        vv = cub if mode == 0 else add(ov, cub); dv = cubd if mode == 0 else add(od, cubd)
        for sign in (-1, 1):
            totals[mode] += abslinear(add(ev, scale(vv, sign)), add(ed, scale(dv, sign)))
    nxt = []
    for (cs, sn), (cc, ss) in zip(cur, rot):
        nc = add(mul(cs, cc), neg(mul(sn, ss))); ns = add(mul(sn, cc), mul(cs, ss)); nc = (max(-S, nc[0]), min(S, nc[1])); ns = (max(-S, ns[0]), min(S, ns[1])); assert nc[0] <= nc[1] and ns[0] <= ns[1]; nxt.append((nc, ns))
    cur = nxt
M2e = 24 * D * zd + 2 * abs(mu) + 2 * sum((abs(aa) * w * w for aa, w in zip(a, W))); M2o = M2e + 2 * sum(((abs(bb) + abs(dd) / w) * w * w for bb, dd, w in zip(b, d, W))); qe, qo = [up(F(total, 2 * OUT) + M2 / (24 * N * N), 12) for total, M2 in zip(totals, (M2e, M2o))]; assert qe >= 0 and qo >= 0; vals = twenty_cover(zd, losses[9], losses[11], beta, qe, qo); L60 = min(vals); assert L60 < F(1, 2) and all((x >= L60 for x in vals)); assert U - losses[9] > 0

print('L60', L60, flush=True)
print('PASS: exact rational replay', flush=True)
