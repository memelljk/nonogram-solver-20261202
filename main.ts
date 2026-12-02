// Nonogram solver: exact line DP + propagation + probing + DFS (work-budgeted, deterministic).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0, F = 1, E = 2;
let TOT = 0; // global work across puzzles (line solves), keeps total time in budget
function SL(l, c, o, s) {
  const L = l.length, k = c.length, eP = s.a, fP = s.b;
  eP[0] = 0; fP[0] = 0;
  for (let i = 0; i < L; i++) { eP[i + 1] = eP[i] + (l[i] === E ? 1 : 0); fP[i + 1] = fP[i] + (l[i] === F ? 1 : 0); }
  const nE = (a, b) => eP[b] - eP[a] === 0, nF = (a, b) => fP[b] - fP[a] === 0;
  const W1 = L + 1, fw = s.f;
  for (let j = 1; j <= k; j++) fw[j * W1] = 0;
  for (let i = 0; i <= L; i++) fw[i] = nF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const n = c[j - 1], B = j * W1, P = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = l[i - 1] !== F && fw[B + i - 1] === 1;
      const t = i - n;
      if (!ok && t >= 0 && nE(t, i)) ok = j === 1 ? fw[t] === 1 : t >= 1 && l[t - 1] !== F && fw[P + t - 1] === 1;
      fw[B + i] = ok ? 1 : 0;
    }
  }
  if (fw[k * W1 + L] !== 1) return false;
  const W2 = L + 2, bw = s.g;
  for (let j = 0; j < k; j++) bw[j * W2 + L] = 0;
  for (let i = 0; i <= L; i++) bw[k * W2 + i] = nF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const n = c[j], B = j * W2, N = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = l[i] !== F && bw[B + i + 1] === 1;
      const e = i + n;
      if (!ok && e <= L && nE(i, e)) ok = j === k - 1 ? bw[k * W2 + e] === 1 : e < L && l[e] !== F && bw[N + e + 1] === 1;
      bw[B + i] = ok ? 1 : 0;
    }
  }
  const cE = s.h;
  for (let q = 0; q < L; q++) {
    if (l[q] === F) { cE[q] = 0; continue; }
    let v = 0;
    for (let j = 0; j <= k; j++) if (fw[j * W1 + q] === 1 && bw[j * W2 + q + 1] === 1) { v = 1; break; }
    cE[q] = v;
  }
  const mk = s.m;
  mk.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const n = c[j];
    for (let t = 0; t + n <= L; t++) {
      if (!nE(t, t + n)) continue;
      const e = t + n;
      if (!(j === 0 ? fw[t] === 1 : t >= 1 && l[t - 1] !== F && fw[j * W1 + t - 1] === 1)) continue;
      if (!(j === k - 1 ? bw[k * W2 + e] === 1 : e < L && l[e] !== F && bw[(j + 1) * W2 + e + 1] === 1)) continue;
      mk[t]++; mk[e]--;
    }
  }
  let r = 0;
  for (let q = 0; q < L; q++) {
    r += mk[q];
    const f = r > 0, e = cE[q] === 1;
    if (!f && !e) return false;
    o[q] = f && e ? U : f ? F : E;
  }
  return true;
}
function LS(p, g, s, rD, cD) {
  const { W, H, rows, cols } = p;
  rD = rD ?? s.r.fill(1); cD = cD ?? s.c.fill(1);
  const rB = s.i, rO = s.j, cB = s.k, cO = s.l;
  for (let mo = true; mo;) {
    mo = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let u = 0;
      for (let x = 0; x < W; x++) { rB[x] = g[y * W + x]; if (rB[x] === U) u++; }
      if (!u) continue;
      if (++s.w > s.B || ++TOT > 300000) { s.o = true; return 'stuck'; }
      if (!SL(rB, rows[y], rO, s)) return 'contradiction';
      for (let x = 0; x < W; x++) if (rO[x] !== rB[x]) { g[y * W + x] = rO[x]; cD[x] = 1; mo = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let u = 0;
      for (let y = 0; y < H; y++) { cB[y] = g[y * W + x]; if (cB[y] === U) u++; }
      if (!u) continue;
      if (++s.w > s.B || ++TOT > 300000) { s.o = true; return 'stuck'; }
      if (!SL(cB, cols[x], cO, s)) return 'contradiction';
      for (let y = 0; y < H; y++) if (cO[y] !== cB[y]) { g[y * W + x] = cO[y]; rD[y] = 1; mo = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return 'stuck';
  return VF(p, g) ? 'solved' : 'contradiction';
}
function VF(p, g) {
  const { W, H, rows, cols } = p;
  const co = (gt, n) => { const o = []; let r = 0; for (let i = 0; i < n; i++) { if (gt(i) === F) r++; else if (r) { o.push(r); r = 0; } } if (r) o.push(r); return o; };
  const sm = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!sm(co((x) => g[y * W + x], W), rows[y])) return false;
  for (let x = 0; x < W; x++) if (!sm(co((y) => g[y * W + x], H), cols[x])) return false;
  return true;
}
function PB(p, g, s) {
  let st = LS(p, g, s);
  if (st !== 'stuck') return st;
  const { W, H } = p, n = g.length;
  for (let mv = true; mv;) {
    mv = false;
    for (let cl = 0; cl < n; cl++) {
      if (g[cl] !== U || s.o) continue;
      const y = (cl / W) | 0, x = cl % W, gs = [], rs = [];
      for (const v of [F, E]) {
        const q = g.slice(); q[cl] = v;
        const rD = new Uint8Array(H); rD[y] = 1;
        const cD = new Uint8Array(W); cD[x] = 1;
        const t = LS(p, q, s, rD, cD);
        gs.push(q); rs.push(t);
        if (t === 'solved') { g.set(q); return 'solved'; }
      }
      const [a, b] = rs;
      if (a === 'contradiction' && b === 'contradiction') return 'contradiction';
      if (a === 'contradiction' || b === 'contradiction') { g.set(gs[a === 'contradiction' ? 1 : 0]); mv = true; continue; }
      let ch = false;
      for (let i = 0; i < n; i++) if (g[i] === U && gs[0][i] !== U && gs[0][i] === gs[1][i]) { g[i] = gs[0][i]; ch = true; }
      if (ch) { mv = true; st = LS(p, g, s); if (st !== 'stuck') return st; }
    }
    if (!mv) break;
    st = LS(p, g, s);
    if (st !== 'stuck') return st;
  }
  return 'stuck';
}
function BC(p, g) {
  const { W, H } = p;
  let be = -1, bn = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, fi = -1;
    for (let x = 0; x < W; x++) if (g[y * W + x] === U) { n++; if (fi < 0) fi = y * W + x; }
    if (n > 0 && n < bn) { bn = n; be = fi; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, fi = -1;
    for (let y = 0; y < H; y++) if (g[y * W + x] === U) { n++; if (fi < 0) fi = y * W + x; }
    if (n > 0 && n < bn) { bn = n; be = fi; }
  }
  return be;
}
function DF(p, g, s, rD, cD) {
  const st = LS(p, g, s, rD, cD);
  if (st !== 'stuck') return st;
  if (s.o) return 'stuck';
  const cl = BC(p, g), { W, H } = p, y = (cl / W) | 0, x = cl % W;
  for (const v of [F, E]) {
    const q = g.slice(); q[cl] = v;
    const rD2 = new Uint8Array(H); rD2[y] = 1;
    const cD2 = new Uint8Array(W); cD2[x] = 1;
    const r = DF(p, q, s, rD2, cD2);
    if (r === 'solved') { g.set(q); return 'solved'; }
    if (s.o) return 'stuck';
  }
  return 'contradiction';
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const ln = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [W, H] = ln[0].split(' ').map(Number);
  const cl = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const p = { W, H, rows: ln.slice(1, 1 + H).map(cl), cols: ln.slice(1 + H, 1 + H + W).map(cl) };
  const L = Math.max(W, H);
  const mK = Math.max(0, ...p.rows.map((c) => c.length), ...p.cols.map((c) => c.length));
  const s = {
    a: new Int32Array(L + 1), b: new Int32Array(L + 1),
    f: new Uint8Array((mK + 1) * (L + 1)), g: new Uint8Array((mK + 1) * (L + 2)),
    h: new Uint8Array(L), m: new Int32Array(L + 1),
    r: new Uint8Array(H), c: new Uint8Array(W),
    i: new Int8Array(W), j: new Int8Array(W), k: new Int8Array(H), l: new Int8Array(H),
    w: 0, B: 150000, o: false,
  };
  const g = new Int8Array(W * H);
  let st = PB(p, g, s);
  if (st === 'stuck') st = DF(p, g, s);
  const o = [];
  for (let y = 0; y < H; y++) {
    let t = '';
    for (let x = 0; x < W; x++) t += g[y * W + x] === F ? '#' : '.';
    o.push(t);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), o.join('\n') + '\n');
}
