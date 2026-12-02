// Nonogram solver entry #2: base exact line-DP + probing + DFS (entry #1),
// then CDCL(T) (line-DP propagator + 1-UIP nogood learning + VSIDS + counting-DP
// marginals) as a second attempt on puzzles the base solver leaves unsolved.
// Work-budgeted (deterministic): no wall clock, no randomness.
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
function mkS(p, B) {
  const { W, H, rows, cols } = p, L = Math.max(W, H);
  const mK = Math.max(0, ...rows.map((c) => c.length), ...cols.map((c) => c.length));
  return {
    a: new Int32Array(L + 1), b: new Int32Array(L + 1),
    f: new Uint8Array((mK + 1) * (L + 1)), g: new Uint8Array((mK + 1) * (L + 2)),
    h: new Uint8Array(L), m: new Int32Array(L + 1),
    r: new Uint8Array(H), c: new Uint8Array(W),
    i: new Int8Array(W), j: new Int8Array(W), k: new Int8Array(H), l: new Int8Array(H),
    w: 0, B, o: false,
  };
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
      if (++s.w > s.B || ++TOT > 180000) { s.o = true; return 'stuck'; }
      if (!SL(rB, rows[y], rO, s)) return 'contradiction';
      for (let x = 0; x < W; x++) if (rO[x] !== rB[x]) { g[y * W + x] = rO[x]; cD[x] = 1; mo = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let u = 0;
      for (let y = 0; y < H; y++) { cB[y] = g[y * W + x]; if (cB[y] === U) u++; }
      if (!u) continue;
      if (++s.w > s.B || ++TOT > 180000) { s.o = true; return 'stuck'; }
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
// ---- CDCL(T): line-DP propagator + 1-UIP learning + VSIDS + counting-DP marginals ----
function CDCL(p, budget, initGrid) {
  const { W, H, rows, cols } = p, N = W * H;
  const s = mkS(p, budget);
  const grid = new Int8Array(N);
  const level = new Int32Array(N).fill(-1);
  const reason = new Array(N).fill(null);
  const trailPos = new Int32Array(N).fill(-1);
  const phase = new Int8Array(N).fill(F);
  const activity = new Float64Array(N);
  const trail = [];
  let dl = 0, qhead = 0, work = 0, conflicts = 0, decisions = 0, varInc = 1, out = false;
  if (initGrid) {
    for (let i = 0; i < N; i++) {
      if (initGrid[i] === U) continue;
      grid[i] = initGrid[i]; level[i] = 0; reason[i] = null;
      trailPos[i] = trail.length; trail.push(i); phase[i] = initGrid[i];
    }
  }
  {
    const slack = (cl, L) => { let t = cl.reduce((a, b) => a + b, 0) + Math.max(0, cl.length - 1); return L - t; };
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
      const i = y * W + x;
      activity[i] = 1 / (1 + slack(rows[y], W)) + 1 / (1 + slack(cols[x], H));
    }
  }
  const watches = Array.from({ length: 2 * N }, () => []);
  const learnt = [];
  function addLearnt(lits) {
    const id = learnt.length;
    learnt.push({ lits, deleted: false });
    if (lits.length > 1) { watches[lits[0]].push(id); watches[lits[1]].push(id); }
    return id;
  }
  function litVal(l) {
    const v = grid[l >> 1];
    if (v === U) return -1;
    return (l & 1) === 0 ? (v === F ? 1 : 0) : (v === E ? 1 : 0);
  }
  function clausePropagate(l) {
    const wl = watches[l];
    for (let wi = 0; wi < wl.length; wi++) {
      const id = wl[wi], cl = learnt[id];
      if (cl.deleted) continue;
      const lits = cl.lits;
      if (lits[0] === l) { lits[0] = lits[1]; lits[1] = l; }
      const w0 = lits[0];
      if (litVal(w0) === 1) continue;
      let found = -1;
      for (let k = 2; k < lits.length; k++) if (litVal(lits[k]) !== 0) { found = k; break; }
      if (found >= 0) {
        const nl = lits[found];
        lits[1] = nl; lits[found] = l;
        watches[nl].push(id);
        wl.splice(wi, 1); wi--;
        continue;
      }
      if (litVal(w0) === 0) return lits;
      assignLit(w0, cl.lits);
    }
    return null;
  }
  function assignLit(l, rsn) {
    const v = l >> 1;
    grid[v] = (l & 1) === 0 ? F : E; level[v] = dl; reason[v] = rsn;
    trailPos[v] = trail.length; trail.push(v); phase[v] = grid[v];
  }
  function assignCell(v, val, rsn) {
    grid[v] = val; level[v] = dl; reason[v] = rsn;
    trailPos[v] = trail.length; trail.push(v); phase[v] = val;
  }
  const rowDirty = new Uint8Array(H), colDirty = new Uint8Array(W);
  const rowQ = [], colQ = [];
  let rqHead = 0, cqHead = 0;
  function markDirty(v) {
    const y = (v / W) | 0, x = v % W;
    if (!rowDirty[y]) { rowDirty[y] = 1; rowQ.push(y); }
    if (!colDirty[x]) { colDirty[x] = 1; colQ.push(x); }
  }
  function markAllDirty() {
    for (let y = 0; y < H; y++) if (!rowDirty[y]) { rowDirty[y] = 1; rowQ.push(y); }
    for (let x = 0; x < W; x++) if (!colDirty[x]) { colDirty[x] = 1; colQ.push(x); }
  }
  function lineOk(get, n, clue) {
    let run = 0, k = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === F) run++;
      else if (run) { if (k >= clue.length || clue[k] !== run) return false; k++; run = 0; }
    }
    if (run) { if (k >= clue.length || clue[k] !== run) return false; k++; }
    return k === clue.length;
  }
  function solveOneLine(isRow, idx) {
    const L = isRow ? W : H;
    const clue = isRow ? rows[idx] : cols[idx];
    const buf = isRow ? s.i : s.k;
    const outB = isRow ? s.j : s.l;
    let unk = 0;
    if (isRow) { for (let x = 0; x < W; x++) { buf[x] = grid[idx * W + x]; if (buf[x] === U) unk++; } }
    else { for (let y = 0; y < H; y++) { buf[y] = grid[y * W + idx]; if (buf[y] === U) unk++; } }
    if (unk === 0) {
      const get = isRow ? (x) => grid[idx * W + x] : (y) => grid[y * W + idx];
      if (lineOk(get, L, clue)) return null;
      const c = new Int32Array(L);
      for (let i = 0; i < L; i++) {
        const v = isRow ? idx * W + i : i * W + idx;
        c[i] = 2 * v + (grid[v] === F ? 1 : 0);
      }
      return c;
    }
    if (++work > budget) { out = true; return 'budget'; }
    s.w = 0;
    if (!SL(buf, clue, outB, s)) {
      const c = [];
      for (let i = 0; i < L; i++) {
        if (buf[i] === U) continue;
        const v = isRow ? idx * W + i : i * W + idx;
        c.push(2 * v + (buf[i] === F ? 1 : 0));
      }
      return new Int32Array(c);
    }
    let nd = 0;
    for (let i = 0; i < L; i++) if (outB[i] !== buf[i]) nd++;
    if (nd === 0) return null;
    const rsn = [];
    for (let i = 0; i < L; i++) {
      if (buf[i] === U) continue;
      const v = isRow ? idx * W + i : i * W + idx;
      rsn.push(2 * v + (buf[i] === F ? 1 : 0));
    }
    for (let i = 0; i < L; i++) {
      if (outB[i] === buf[i]) continue;
      const v = isRow ? idx * W + i : i * W + idx;
      const head = 2 * v + (outB[i] === F ? 0 : 1);
      const rc = new Int32Array(rsn.length + 1);
      rc.set(rsn, 0); rc[rsn.length] = head;
      assignCell(v, outB[i], rc);
    }
    return null;
  }
  function propagate() {
    while (true) {
      while (qhead < trail.length) {
        const v = trail[qhead++];
        const c = clausePropagate(2 * v + (grid[v] === F ? 1 : 0));
        if (c) return c;
        markDirty(v);
      }
      while (rqHead < rowQ.length || cqHead < colQ.length) {
        while (rqHead < rowQ.length) {
          const y = rowQ[rqHead++]; rowDirty[y] = 0;
          const c = solveOneLine(true, y);
          if (c) return c;
        }
        while (cqHead < colQ.length) {
          const x = colQ[cqHead++]; colDirty[x] = 0;
          const c = solveOneLine(false, x);
          if (c) return c;
        }
      }
      if (qhead >= trail.length) return null;
    }
  }
  function backtrack(toLevel) {
    while (trail.length > 0 && level[trail[trail.length - 1]] > toLevel) {
      const v = trail.pop();
      grid[v] = U; level[v] = -1; reason[v] = null; trailPos[v] = -1;
    }
    dl = toLevel;
    qhead = trail.length;
    rowQ.length = 0; colQ.length = 0; rqHead = 0; cqHead = 0;
    rowDirty.fill(0); colDirty.fill(0);
  }
  const seen = new Uint8Array(N);
  const redMark = new Int32Array(N);
  const redVal = new Uint8Array(N);
  let redStamp = 0;
  function litRedundant(l) {
    const v = l >> 1;
    if (redMark[v] === redStamp) return redVal[v] === 1;
    const rsn = reason[v];
    if (!rsn) { redMark[v] = redStamp; redVal[v] = 0; return false; }
    redMark[v] = redStamp; redVal[v] = 1;
    const head = 2 * v + (grid[v] === F ? 0 : 1);
    for (const m of rsn) {
      if (m === head) continue;
      const w = m >> 1;
      if (seen[w]) continue;
      if (litRedundant(m)) continue;
      redVal[v] = 0; return false;
    }
    return true;
  }
  function analyze(conflict) {
    const ll = [];
    let cur = 0;
    for (const l of conflict) {
      const v = l >> 1;
      if (!seen[v]) { seen[v] = 1; ll.push(l); if (level[v] === dl) cur++; }
    }
    let uipLit = -1;
    while (cur > 1) {
      let best = -1, bestPos = -1;
      for (const l of ll) {
        const v = l >> 1;
        if (level[v] === dl && trailPos[v] > bestPos) { bestPos = trailPos[v]; best = l; }
      }
      const v = best >> 1, rsn = reason[v];
      const head = 2 * v + (grid[v] === F ? 0 : 1);
      for (let i = 0; i < ll.length; i++) if (ll[i] === best) { ll.splice(i, 1); break; }
      seen[v] = 0; cur--;
      for (const l of rsn) {
        if (l === head) continue;
        const w = l >> 1;
        if (!seen[w]) { seen[w] = 1; ll.push(l); if (level[w] === dl) cur++; activity[w] += varInc; }
      }
    }
    for (const l of ll) if (level[l >> 1] === dl) { uipLit = l; break; }
    for (const l of ll) seen[l >> 1] = 0;
    redStamp++;
    for (const l of ll) seen[l >> 1] = 1;
    const out2 = [uipLit];
    for (const l of ll) {
      if (l === uipLit) continue;
      if (litRedundant(l)) continue;
      out2.push(l);
    }
    for (const l of ll) seen[l >> 1] = 0;
    let bl = 0;
    for (const l of out2) {
      if (l === uipLit) continue;
      const lv = level[l >> 1];
      if (lv > bl) bl = lv;
    }
    const ui = out2.indexOf(uipLit);
    if (ui > 0) { out2.splice(ui, 1); out2.unshift(uipLit); }
    let bi = 1, bLv = -1;
    for (let i = 1; i < out2.length; i++) {
      const lv = level[out2[i] >> 1];
      if (lv > bLv) { bLv = lv; bi = i; }
    }
    if (bi > 1) { const t = out2[1]; out2[1] = out2[bi]; out2[bi] = t; }
    return { lits: new Int32Array(out2), backLevel: bl, uipLit };
  }
  // counting-DP marginals
  const CAPC = 1e12;
  const rowMarg = new Float64Array(N).fill(-1);
  const colMarg = new Float64Array(N).fill(-1);
  const fc = new Float64Array(64 * 72), bc = new Float64Array(64 * 72);
  function lineMarginals(line, clue, margOut, off) {
    const L = line.length, k = clue.length, W1 = L + 1;
    for (let i = 0; i <= L; i++) {
      let ok = 1;
      for (let t = 0; t < i; t++) if (line[t] === F) { ok = 0; break; }
      fc[i] = ok;
    }
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], B = j * W1, P = (j - 1) * W1;
      fc[B] = 0;
      for (let i = 1; i <= L; i++) {
        let v = line[i - 1] !== F ? fc[B + i - 1] : 0;
        const s2 = i - len;
        if (s2 >= 0) {
          let okE = 1;
          for (let t = s2; t < i; t++) if (line[t] === E) { okE = 0; break; }
          if (okE) {
            if (j === 1) v += fc[s2];
            else if (s2 >= 1 && line[s2 - 1] !== F) v += fc[P + s2 - 1];
          }
        }
        fc[B + i] = v > CAPC ? CAPC : v;
      }
    }
    const total = fc[k * W1 + L];
    if (total <= 0) return;
    for (let i = 0; i <= L; i++) {
      let ok = 1;
      for (let t = i; t < L; t++) if (line[t] === F) { ok = 0; break; }
      bc[k * W1 + i] = ok;
    }
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j], B = j * W1, Nxt = (j + 1) * W1;
      bc[B + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let v = line[i] !== F ? bc[B + i + 1] : 0;
        const e = i + len;
        if (e <= L) {
          let okE = 1;
          for (let t = i; t < e; t++) if (line[t] === E) { okE = 0; break; }
          if (okE) {
            if (j === k - 1) v += bc[k * W1 + e];
            else if (e < L && line[e] !== F) v += bc[Nxt + e + 1];
          }
        }
        bc[B + i] = v > CAPC ? CAPC : v;
      }
    }
    for (let x = 0; x < L; x++) {
      if (line[x] !== U) { margOut[off + x] = -1; continue; }
      let pEmpty = 0;
      for (let j = 0; j <= k; j++) pEmpty += fc[j * W1 + x] * bc[j * W1 + x + 1];
      let p = 1 - pEmpty / total;
      if (p < 0) p = 0; if (p > 1) p = 1;
      margOut[off + x] = p;
    }
  }
  function computeMarginals() {
    const buf = new Int8Array(Math.max(W, H));
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) buf[x] = grid[y * W + x];
      lineMarginals(buf.subarray(0, W), rows[y], rowMarg, y * W);
    }
    const tmp = new Float64Array(Math.max(W, H));
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
      lineMarginals(buf.subarray(0, H), cols[x], tmp, 0);
      for (let y = 0; y < H; y++) colMarg[y * W + x] = tmp[y];
    }
  }
  function pickVar() {
    let best = -1, bestS = -1;
    for (let v = 0; v < N; v++) {
      if (grid[v] !== U) continue;
      const rm = rowMarg[v], cm = colMarg[v];
      let bal = 0.5;
      if (rm >= 0 && cm >= 0) bal = 1 - (Math.abs(rm - 0.5) + Math.abs(cm - 0.5));
      const s = activity[v] * (0.05 + bal);
      if (s > bestS) { bestS = s; best = v; }
    }
    return best;
  }
  function unk() { let n = 0; for (let i = 0; i < N; i++) if (grid[i] === U) n++; return n; }
  markAllDirty();
  let status = 'unknown';
  let c = propagate();
  if (c === 'budget') status = 'budget';
  else if (c) status = 'unsat';
  else if (unk() === 0) status = VF(p, grid) ? 'solved' : 'fail';
  computeMarginals();
  while (status === 'unknown') {
    const v = pickVar();
    if (v < 0) { status = VF(p, grid) ? 'solved' : 'fail'; break; }
    decisions++;
    dl++;
    const rm = rowMarg[v], cm = colMarg[v];
    if (rm >= 0 && cm >= 0) phase[v] = (rm + cm) / 2 >= 0.5 ? F : E;
    assignCell(v, phase[v], null);
    c = propagate();
    while (c && c !== 'budget') {
      conflicts++;
      varInc /= 0.95;
      if (varInc > 1e100) { for (let i = 0; i < N; i++) activity[i] *= 1e-100; varInc = 1; }
      if (dl === 0) { status = 'unsat'; break; }
      const a = analyze(c);
      for (const l of a.lits) activity[l >> 1] += varInc;
      const id = addLearnt(a.lits);
      backtrack(a.backLevel);
      assignLit(a.uipLit, learnt[id].lits);
      c = propagate();
    }
    if (c === 'budget') { status = 'budget'; break; }
    if (status !== 'unknown') break;
    if (unk() === 0) { status = VF(p, grid) ? 'solved' : 'fail'; break; }
  }
  return { status, grid, work, conflicts, decisions };
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const ln = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [W, H] = ln[0].split(' ').map(Number);
  const cl = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const p = { W, H, rows: ln.slice(1, 1 + H).map(cl), cols: ln.slice(1 + H, 1 + H + W).map(cl) };
  const s = mkS(p, 120000);
  const g = new Int8Array(W * H);
  let st = PB(p, g, s);
  if (st === 'stuck') st = DF(p, g, s);
  if (st !== 'solved') {
    const r = CDCL(p, 40000, g);
    if (r.status === 'solved') { g.set(r.grid); st = 'solved'; }
  }
  const o = [];
  for (let y = 0; y < H; y++) {
    let t = '';
    for (let x = 0; x < W; x++) t += g[y * W + x] === F ? '#' : '.';
    o.push(t);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), o.join('\n') + '\n');
}
