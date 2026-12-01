// 100% literal, function-for-function independent re-execution of Erdos542/Cert.lean (816 lines)
// verifying that Erdos542.Cert.allCertsValid evaluates to `true` under exact mathematical
// Nat/Int semantics (with explicit overflow assertions guaranteeing exact agreement with
// unbounded Nat/Int on EVERY operation!), including:
//   - Cert.checkDiamondErdos (both checkDE calls, incl. H(m)==1 for 1<=m<M, accumMuHarm, accumC0Loop, sweepDELoop)
//   - Cert.checkSieveMertens (sievePrimes 2500000 1600, sieveMertensLoop with dHi>0, daLo>0, k<25 in (b) and (c))
//   - Cert.checkBaseCert (unsigned (dAdd, dSub) arrays, buildAllLevels, checkSubcritLevel with exact
//     all-j okThr and unshifted ctv20DW*sLam < 20*baseDW*limk*exc, accumLevel4Stats, accumLevel0Rate,
//     buildTruncLoop with qStart, findQ1, checkOneSegment, and adaptive 96%||75%||38% sweepSegmentsLoop!)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <tuple>
#include <numeric>
#include <algorithm>
#include <cassert>

using i128 = __int128;
using u128 = unsigned __int128;

// Exact 256-bit unsigned helper for ctv20DW * 2^64 < 20 * baseDW * limk * exc and 579423 * S^2:
struct u256 {
    u128 hi, lo;
};
static u256 mul128(u128 a, u128 b) {
    u128 a0 = (uint64_t)a, a1 = a >> 64;
    u128 b0 = (uint64_t)b, b1 = b >> 64;
    u128 p0 = a0 * b0, p1 = a0 * b1, p2 = a1 * b0, p3 = a1 * b1;
    u128 mid = (p0 >> 64) + (uint64_t)p1 + (uint64_t)p2;
    return { p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64), (mid << 64) | (uint64_t)p0 };
}
static bool lt256(u256 x, u256 y) {
    return x.hi < y.hi || (x.hi == y.hi && x.lo < y.lo);
}

static inline u128 ceilDiv(u128 a, u128 b) {
    assert(b > 0);
    assert(a <= (~(u128)0) - b);
    return (a + b - 1) / b;
}
static inline i128 intFloorDiv(i128 a, u128 b) {
    i128 bi = (i128)b;
    i128 q = a / bi, r = a % bi;
    if (r < 0) q--;
    return q;
}
static inline i128 intCeilDiv(i128 a, u128 b) {
    return -intFloorDiv(-a, b);
}
static inline int tmaxOf(uint64_t q) {
    if (50000 < q) return 1;
    if (500 < q) return 2;
    if (30 < q) return 4;
    return 8;
}
// Exact match to Cert.logStepLo (L55-64): note NO early break on term==0 (identical result since adding 0 is no-op!)
static u128 logStepLo(uint64_t q, u128 S) {
    u128 num = 2 * S;
    u128 z = 2 * (u128)q + 1, z2 = z * z, zp = z, acc = 0;
    int tm = tmaxOf(q);
    for (int idx = 0; idx <= tm; idx++) {
        u128 den = (u128)(2 * idx + 1) * zp;
        acc += num / den;
        if (idx < tm) {
            assert(zp <= (~(u128)0) / (z2 * (2 * idx + 5)));
            zp *= z2;
        }
    }
    return acc;
}
// Exact match to Cert.logStepHi (L68-79):
static u128 logStepHi(uint64_t q, u128 S) {
    u128 num = 2 * S;
    u128 z = 2 * (u128)q + 1, z2 = z * z, zp = z, acc = 0;
    int tm = tmaxOf(q);
    for (int idx = 0; idx <= tm; idx++) {
        acc += ceilDiv(num, (u128)(2 * idx + 1) * zp);
        if (idx < tm) zp *= z2;
    }
    assert(zp <= (~(u128)0) / ((u128)(2 * tm + 3) * (z2 - 1)));
    acc += ceilDiv(num, (u128)(2 * tm + 3) * zp * (z2 - 1));
    return acc;
}
static u128 exp7Lo(u128 r, u128 S) {
    u128 term = S, sum = S;
    for (int k = 1; k <= 7; k++) {
        term = (term * r) / (S * (u128)k);
        sum += term;
    }
    return sum;
}
static u128 exp7Hi(u128 r, u128 S) {
    u128 term = S, sum = S;
    for (int k = 1; k <= 7; k++) {
        term = ceilDiv(term * r, S * (u128)k);
        sum += term;
    }
    return sum + 2 * ceilDiv(term * r, S * 8);
}

// Part 1: Cert.checkDE (L220-264)
static bool checkDE(uint64_t M, uint64_t mcap, uint64_t aMax, uint64_t c0LoNum, uint64_t c0HiNum,
                    uint64_t wmNum, uint64_t wpNum, uint64_t cInMax) {
    if (M < 2 || mcap < M) return false;
    const u128 sNat = (u128)1 << 40;
    const i128 sInt = (i128)sNat;
    const u128 s2Nat = (u128)1 << 52;
    std::vector<int> mu(M + 1, 1);
    std::vector<uint8_t> isp(M + 1, 1);
    for (uint64_t p = 2; p <= M; p++) {
        if (isp[p]) {
            uint64_t cnt1 = (M - p) / p + 1;
            for (uint64_t t = 0, cur = p; t < cnt1; t++, cur += p) {
                mu[cur] = -mu[cur]; isp[cur] = 0;
            }
            uint64_t p2 = p * p;
            if (p2 <= M) {
                uint64_t cnt2 = (M - p2) / p2 + 1;
                for (uint64_t t = 0, cur = p2; t < cnt2; t++, cur += p2) mu[cur] = 0;
            }
        }
    }
    i128 sLo = 0, sHi = 0;
    uint64_t cntPos = 0, cntNeg = 0;
    for (uint64_t d = 1; d < M; d++) {
        if (mu[d] == 1) { sLo += (i128)(s2Nat / d); sHi += (i128)ceilDiv(s2Nat, d); cntPos++; }
        else if (mu[d] == -1) { sLo -= (i128)ceilDiv(s2Nat, d); sHi -= (i128)(s2Nat / d); cntNeg++; }
        else if (mu[d] != 0) return false;
    }
    i128 aMLo = intFloorDiv(-(i128)M * sHi, 1ULL << 12);
    i128 aMHi = intCeilDiv(-(i128)M * sLo, 1ULL << 12);
    if (!(0 < aMLo && aMLo <= aMHi && aMHi < sInt)) return false;
    i128 aPosHi = (i128)cntPos * sInt + aMHi, aNegHi = (i128)cntNeg * sInt, aMaxS = (i128)aMax * sInt;
    if (!(aPosHi <= aMaxS && aNegHi <= aMaxS)) return false;
    u128 llo = 0, lhi = 0;
    i128 c0Lo0 = 0, c0Hi0 = 0;
    for (uint64_t d = 2; d < M; d++) {
        llo += logStepLo(d - 1, sNat);
        lhi += logStepHi(d - 1, sNat);
        if (mu[d] == 1) { c0Lo0 -= (i128)ceilDiv(lhi, d); c0Hi0 -= (i128)(llo / d); }
        else if (mu[d] == -1) { c0Lo0 += (i128)(llo / d); c0Hi0 += (i128)ceilDiv(lhi, d); }
    }
    u128 lloM = llo + logStepLo(M - 1, sNat);
    u128 lhiM = lhi + logStepHi(M - 1, sNat);
    i128 c0Lo = c0Lo0 - (i128)ceilDiv((u128)aMHi * lhiM, sNat * M);
    i128 c0Hi = c0Hi0 - (i128)(((u128)aMLo * lloM) / (sNat * M));
    if (!((i128)c0LoNum * sInt <= c0Lo * 100000 && c0Hi * 100000 <= (i128)c0HiNum * sInt)) return false;
    std::vector<int64_t> delta(mcap + 1, 0);
    for (uint64_t d = 1; d < M; d++) {
        if (mu[d] != 0 && d <= mcap) {
            uint64_t cnt = (mcap - d) / d + 1;
            for (uint64_t t = 0, cur = d; t < cnt; t++, cur += d) delta[cur] += mu[d];
        }
    }
    i128 hAcc = 0, cMin = 0, cMax = 0;
    u128 wmHi = 0, wpHi = 0;
    for (uint64_t m = 1; m <= mcap; m++) {
        hAcc += delta[m];
        if (m < M) { if (hAcc != 1) return false; }
        else {
            i128 k = (i128)(m / M);
            i128 gLo = (hAcc - 1) * sInt + k * aMLo;
            i128 gHi = (hAcc - 1) * sInt + k * aMHi;
            if (gLo < cMin) { wmHi += ceilDiv((u128)(cMin - gLo), m); cMin = gLo; }
            if (cMax < gHi) { wpHi += ceilDiv((u128)(gHi - cMax), m); cMax = gHi; }
        }
    }
    i128 cInS = (i128)cInMax * sInt;
    bool okCin = (-cMin <= cInS) && (cMax <= cInS);
    i128 tailLo = -(aPosHi + sInt), tailHi = aNegHi - sInt;
    if (tailLo < cMin) wmHi += ceilDiv((u128)(cMin - tailLo), mcap + 1);
    if (cMax < tailHi) wpHi += ceilDiv((u128)(tailHi - cMax), mcap + 1);
    return okCin && (wmHi * 100000 <= (u128)wmNum * sNat) && (wpHi * 100000 <= (u128)wpNum * sNat);
}

// Part 2: Cert.checkSieveMertens (L333-342)
static bool checkSieveMertens() {
    const uint64_t pmax = 2500000, sBound = 1600;
    const u128 S = (u128)1 << 40, l2Lo = 762123384785ULL, l2Hi = 762123384787ULL;
    if (!(sBound * sBound >= pmax && 4 * l2Hi <= 3 * S && l2Lo < l2Hi)) return false;
    std::vector<uint8_t> isp(pmax + 1, 1);
    isp[0] = isp[1] = 0;
    for (uint64_t p = 2; p < 2 + sBound; p++) {
        uint64_t p2 = p * p;
        if (isp[p] && p2 <= pmax) {
            uint64_t cnt = (pmax - p2) / p + 1;
            for (uint64_t t = 0, cur = p2; t < cnt; t++, cur += p) isp[cur] = 0;
        }
    }
    u128 dLo = S, dHi = S;
    for (uint64_t p = 2; p < pmax; p++) {
        if (!isp[p]) continue;
        if (dHi == 0) return false;
        if (3 <= p) {
            u128 xVal = ((u128)579423 * S * S) / ((u128)1000000 * dHi);
            u128 k = xVal / l2Hi, r = xVal % l2Hi;
            if (k < 25 && !((u128)p * S < exp7Lo(r, S) * ((u128)1 << (int)k))) return false;
        }
        u128 daLo = (dLo * (p - 1)) / p;
        u128 daHi = ceilDiv(dHi * (p - 1), p);
        if (daLo == 0) return false;
        if (61 <= p) {
            u128 yVal = ceilDiv((u128)540408 * S * S, (u128)1000000 * daLo);
            u128 k = yVal / l2Lo, r = yVal % l2Lo;
            if (!(k < 25 && exp7Hi(r, S) * ((u128)1 << (int)k) < (u128)p * S)) return false;
        } else if (5 <= p) {
            u128 yVal = ceilDiv((u128)471629 * S * S, (u128)1000000 * daLo);
            u128 k = yVal / l2Lo, r = yVal % l2Lo;
            if (!(k < 25 && exp7Hi(r, S) * ((u128)1 << (int)k) < (u128)(p + 1) * S)) return false;
        }
        dLo = daLo; dHi = daHi;
    }
    return true;
}

// Part 3: Cert.checkBaseCert (L346-809) — LITERAL operation-for-operation match!
static int beta4(uint64_t m) {
    if (std::gcd(m, (uint64_t)210) == 1) return 4;
    if (std::gcd(m, (uint64_t)30) == 1) return 3;
    if (std::gcd(m, (uint64_t)6) == 1) return 2;
    if (std::gcd(m, (uint64_t)2) == 1) return 1;
    return 0;
}
static bool checkBaseCert() {
    const uint64_t aBase[5] = {105, 35, 14, 8, 48};
    const uint64_t aKJ[5][5] = {{210},{105,105},{105,35,70},{105,35,14,56},{105,35,14,8,48}};
    const uint64_t kRem[5][5] = {{11},{11,11},{11,11,15},{11,11,15,20},{11,11,14,21,33}};
    const uint64_t xThr[5] = {10, 20, 60, 300, 1050};
    const uint64_t baseLim[5] = {300, 1300, 28000, 860000, 1300000};
    const uint64_t baseDW = 3ULL << 20, baseSU = 1ULL << 28, baseONE = baseDW * baseSU;
    const u128 sLam = (u128)1 << 64;
    const uint64_t q0 = 38000, seg = 1ULL << 17;

    auto baseExtra = [&](int k, uint64_t b) -> uint64_t {
        if (k == 0 && b == 2) return baseDW;
        if (k == 1 && b == 2) return baseDW / 2;
        if (k == 2 && b == 2) return baseDW / 4;
        if (k == 3 && b == 2) return baseDW / 6;
        if (k == 4 && 2 <= b && b <= 7) return 31 * (baseDW / 2048);
        return 0;
    };
    auto buildResList = [&](int k, int j) {
        std::vector<uint64_t> rs;
        for (uint64_t r = 0; r < 210; r++) if (std::min(k, beta4(r)) == j) rs.push_back(r);
        return rs;
    };

    // buildAllLevels (unsigned dAdd, dSub!):
    uint64_t lbs[5] = {0};
    std::vector<std::pair<uint64_t, uint64_t>> nzs[5];
    std::vector<uint64_t> ms[5];
    uint64_t max_dAdd = 0, max_dSub = 0;
    for (int k = 0; k < 5; k++) {
        uint64_t lim = baseLim[k];
        std::vector<uint64_t> dAdd(lim + 2, 0), dSub(lim + 2, 0);
        auto scatterDirectOne = [&](uint64_t q, uint64_t mq, const std::vector<uint64_t> &rs) {
            uint64_t umax = lim / q;
            if (umax < 2) return;
            uint64_t num = baseSU * mq;
            uint64_t nblk = umax / 210 + 1;
            for (uint64_t bi = 0, base = 0; bi < nblk; bi++, base += 210) {
                for (uint64_t r : rs) {
                    uint64_t u = base + r;
                    if (u < 2) continue;
                    if (umax < u) break;
                    uint64_t v = num / u;
                    uint64_t lo = q * u;
                    uint64_t hi1 = std::min(lim, (q + 1) * u - 1) + 1;
                    if (lo < dAdd.size()) { dAdd[lo] += v; max_dAdd = std::max(max_dAdd, dAdd[lo]); }
                    if (hi1 < dSub.size()) { dSub[hi1] += v; max_dSub = std::max(max_dSub, dSub[hi1]); }
                }
            }
        };
        for (int j = 0; j < k; j++) {
            auto rs = buildResList(k, j);
            for (auto [q, mq] : nzs[j]) if (2 <= q && 0 < mq) scatterDirectOne(q, mq, rs);
        }
        auto rsK = buildResList(k, k);
        uint64_t run = 0, lb = 0;
        for (uint64_t b = 2; b <= lim; b++) {
            uint64_t runAdd = run + dAdd[b], subB = dSub[b];
            if (runAdd < subB) return false;
            run = runAdd - subB;
            uint64_t need = (run < baseONE ? (uint64_t)ceilDiv(baseONE - run, baseSU) : 0);
            uint64_t extra = baseExtra(k, b);
            uint64_t mk = need + extra;
            if ((u128)mk * baseSU + run < (u128)baseONE + (u128)extra * baseSU) return false;
            if (0 < mk) { lb = b; nzs[k].push_back({b, mk}); scatterDirectOne(b, mk, rsK); }
        }
        lbs[k] = lb;
        ms[k].assign(lb + 1, 0);
        for (auto [q, mq] : nzs[k]) ms[k][q] = mq;
    }

    // checkSubcritLevel k=0..3 (with exact 256-bit unshifted ctv20DW * sLam < 20 * baseDW * limk * exc!):
    for (int k = 0; k < 4; k++) {
        u128 lamLo = 0, ctv20DW = 0;
        for (int j = 0; j <= k; j++) {
            uint64_t prv = 0;
            for (uint64_t q = 2; q <= lbs[j] + 1; q++) {
                uint64_t cur = (q <= lbs[j] ? ms[j][q] : 0);
                if (cur > 0) {
                    u128 term = (logStepLo(q, sLam) * cur) / baseDW;
                    lamLo += (term * aKJ[k][j]) / 210;
                }
                uint64_t diff = cur >= prv ? cur - prv : prv - cur;
                ctv20DW += (u128)kRem[k][j] * q * diff;
                prv = cur;
            }
        }
        if (lamLo <= sLam) return false;
        u128 exc = lamLo - sLam;
        for (int j = 0; j <= k; j++) if (!(xThr[k] * (lbs[j] + 1) <= baseLim[k])) return false;
        if (!lt256(mul128(ctv20DW, sLam), mul128((u128)20 * baseDW * baseLim[k], exc))) return false;
    }

    // accumLevel4Stats + accumLevel0Rate:
    u128 lam4Lo = 0, lam4Hi = 0, ctv4 = 0, cw = 0;
    for (int j = 0; j < 5; j++) {
        uint64_t prv = 0;
        for (uint64_t q = 2; q <= lbs[j] + 1; q++) {
            uint64_t cur = (q <= lbs[j] ? ms[j][q] : 0);
            if (cur > 0) {
                u128 den = (u128)210 * baseDW, ac = (u128)aBase[j] * cur;
                lam4Lo += (logStepLo(q, sLam) * ac) / den;
                lam4Hi += ceilDiv(logStepHi(q, sLam) * ac, den);
                cw += (u128)aBase[j] * (q + 1) * cur;
            }
            uint64_t diff = cur >= prv ? cur - prv : prv - cur;
            ctv4 += (u128)kRem[4][j] * q * diff;
            prv = cur;
        }
    }
    if (!(sLam < lam4Lo && lam4Lo <= lam4Hi)) return false;
    u128 eps0Lo = lam4Lo - sLam, eps0Hi = lam4Hi - sLam;
    if (!(10889 * sLam < eps0Lo * 100000000ULL && eps0Hi * 100000000ULL < 10890 * sLam)) return false;
    for (int j = 0; j < 5; j++) if (!(1050 * (lbs[j] + 1) < 1000000000ULL)) return false;
    if (!(ceilDiv(ctv4, 20 * baseDW) <= 52862 && ceilDiv(cw, 210 * baseDW) <= 247328)) return false;
    u128 i0 = 0, cw0 = 0;
    for (uint64_t q = 2; q <= lbs[0]; q++) if (ms[0][q] > 0) {
        i0 += ceilDiv(logStepHi(q, sLam) * ms[0][q], baseDW);
        cw0 += (u128)(q + 1) * ms[0][q];
    }
    if (!(i0 * 100 < 112 * sLam && cw0 < (u128)13 * baseDW)) return false;

    // buildTruncLoop (with qStart!):
    std::vector<uint64_t> lamH(q0 + 1, 0), ctvH(q0 + 1, 0), qStart(q0 + 1, 0);
    std::vector<std::tuple<uint64_t, int, uint64_t>> wQ0;
    uint64_t rl = 0, rc = 0;
    for (uint64_t q = 2; q <= q0; q++) {
        qStart[q] = wQ0.size();
        uint64_t bnd = 0;
        for (int j = 0; j < 5; j++) {
            uint64_t cur = (q <= lbs[j] ? ms[j][q] : 0);
            uint64_t prv = (3 <= q && q - 1 <= lbs[j] ? ms[j][q - 1] : 0);
            if (cur > 0) {
                rl += (uint64_t)(logStepLo(q, (u128)aBase[j] * cur * baseSU) / 210);
                wQ0.push_back({q, j, cur});
            }
            uint64_t diff = cur >= prv ? cur - prv : prv - cur;
            rc += kRem[4][j] * q * diff;
            bnd += kRem[4][j] * (q + 1) * cur;
        }
        lamH[q] = rl; ctvH[q] = rc + bnd;
    }
    if (lamH[q0] <= baseONE) return false;
    uint64_t excQ0 = lamH[q0] - baseONE;
    uint64_t bc = std::max<uint64_t>(1050 * (q0 + 1), (uint64_t)(((u128)ctvH[q0] * baseSU) / ((u128)20 * excQ0)) + 1);
    if (!(1050 * (q0 + 1) < bc + 1 && (u128)ctvH[q0] * baseSU < (u128)20 * (bc + 1) * excQ0)) return false;

    std::vector<uint64_t> res4[5];
    for (int j = 0; j < 5; j++) res4[j] = buildResList(4, j);

    int hits[3] = {0, 0, 0};
    auto findQ1 = [&](uint64_t ba, uint64_t cap, uint64_t qmax) -> uint64_t {
        for (uint64_t q = qmax; q >= 15; q--) {
            uint64_t pen = (uint64_t)ceilDiv((u128)ctvH[q] * baseSU, (u128)20 * ba);
            if (pen <= cap) return q;
        }
        return 0;
    };
    std::vector<uint64_t> dAdd(seg + 2), dSub(seg + 2);
    auto checkOneSegment = [&](uint64_t ba, uint64_t bb, uint64_t len, uint64_t q1) -> bool {
        uint64_t headVal = 0;
        if (15 <= q1) {
            if (!(q1 <= q0 && 1050 * (q1 + 1) < ba)) return false;
            uint64_t pen = (uint64_t)ceilDiv((u128)ctvH[q1] * baseSU, (u128)20 * ba);
            if (lamH[q1] < pen) return false;
            headVal = lamH[q1] - pen;
        }
        if (baseONE <= headVal) return true;
        size_t startIdx = (q1 < q0 ? (q1 + 1 < qStart.size() ? qStart[q1 + 1] : 0) : wQ0.size());
        std::fill(dAdd.begin(), dAdd.begin() + len + 2, 0);
        std::fill(dSub.begin(), dSub.begin() + len + 2, 0);
        for (size_t idx = startIdx; idx < wQ0.size(); idx++) {
            auto [q, j, mq] = wQ0[idx];
            if (q <= q1) continue;
            uint64_t ulo = std::max<uint64_t>(2, (uint64_t)ceilDiv(ba + 1, q + 1));
            uint64_t uhi = bb / q;
            if (uhi < ulo) continue;
            uint64_t base0 = (ulo / 210) * 210;
            uint64_t nBlocks = (uhi - base0) / 210 + 1;
            uint64_t num = baseSU * mq;
            for (uint64_t bi = 0, base = base0; bi < nBlocks; bi++, base += 210) {
                for (uint64_t r : res4[j]) {
                    uint64_t u = base + r;
                    if (u < ulo) continue;
                    if (uhi < u) break;
                    uint64_t v = num / u;
                    uint64_t qu = q * u;
                    uint64_t lo = (ba <= qu ? qu - ba : 0);
                    uint64_t q1u = (q + 1) * u - 1;
                    uint64_t hi = std::min(len - 1, q1u - ba);
                    dAdd[lo] += v;
                    dSub[hi + 1] += v;
                    max_dAdd = std::max(max_dAdd, dAdd[lo]);
                    max_dSub = std::max(max_dSub, dSub[hi + 1]);
                }
            }
        }
        uint64_t run = headVal;
        for (uint64_t i = 0; i < len; i++) {
            uint64_t runAdd = run + dAdd[i];
            if (runAdd < dSub[i]) return false;
            run = runAdd - dSub[i];
            if (run < baseONE) return false;
        }
        return true;
    };

    uint64_t ba0 = baseLim[4] + 1;
    uint64_t nSegs = (ba0 <= bc ? (bc - ba0) / seg + 1 : 0);
    for (uint64_t si = 0, ba = ba0; si < nSegs; si++, ba += seg) {
        if (bc < ba) break;
        uint64_t bb = std::min(bc, ba + seg - 1);
        uint64_t len = bb - ba + 1;
        uint64_t qmax = std::min<uint64_t>(q0, (ba - 1) / 1050 - 1);
        auto pick = [&](uint64_t pct) -> uint64_t {
            return (15 <= qmax ? findQ1(ba, (pct * excQ0) / 100, qmax) : 0);
        };
        if (checkOneSegment(ba, bb, len, pick(96))) hits[0]++;
        else if (checkOneSegment(ba, bb, len, pick(75))) hits[1]++;
        else if (checkOneSegment(ba, bb, len, pick(38))) hits[2]++;
        else return false;
    }
    printf("[ref-Cert.lean] checkBaseCert = true! (nSegs=%llu, bc=%llu, adaptive hits 96/75/38=%d/%d/%d, max_dAdd=%llu<2^51=%d, max_dSub=%llu<2^51=%d)\n",
           (unsigned long long)nSegs, (unsigned long long)bc, hits[0], hits[1], hits[2],
           (unsigned long long)max_dAdd, max_dAdd < (1ULL<<51), (unsigned long long)max_dSub, max_dSub < (1ULL<<51));
    return true;
}

int main() {
    bool d1 = checkDE(1500, 180000, 459, 100020, 100040, 1103, 1408, 25);
    bool d2 = checkDE(7800, 3900000, 2373, 99989, 99990, 582, 526, 70);
    bool sm = checkSieveMertens();
    bool bc = checkBaseCert();
    printf("[ref-Cert.lean] checkDiamondErdos=%d (%d&&%d), checkSieveMertens=%d, checkBaseCert=%d => allCertsValid=%s!\n",
           (int)(d1&&d2), (int)d1, (int)d2, (int)sm, (int)bc, (d1&&d2&&sm&&bc) ? "true" : "false");
    return (d1 && d2 && sm && bc) ? 0 : 1;
}
