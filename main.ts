// Nonogram solver: exact line DP (forward/backward) + propagation,
// full probing, then deterministic DFS. Work-budgeted only (no clock,
// no randomness) so two runs are byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;

// Exact line solve: writes forced cells into out; false on contradiction.
function solveLine(line, clue, out, sc) {
  const L = line.length, k = clue.length;
  const ePre = sc.ePre, fPre = sc.fPre;
  ePre[0] = 0; fPre[0] = 0;
  for (let i = 0; i < L; i++) {
    ePre[i + 1] = ePre[i] + (line[i] === E ? 1 : 0);
    fPre[i + 1] = fPre[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => ePre[b] - ePre[a] === 0;
  const noF = (a, b) => fPre[b] - fPre[a] === 0;
  const W1 = L + 1, fwd = sc.fwd;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * W1, prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = line[i - 1] !== F && fwd[base + i - 1] === 1;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== F && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2, bwd = sc.bwd;
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== F && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }
  const canE = sc.canE;
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { canE[c] = 0; continue; }
    let v = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { v = 1; break; }
    }
    canE[c] = v;
  }
  const mark = sc.mark;
  mark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const e = s + len;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      mark[s]++; mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const f = run > 0, e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? U : f ? F : E;
  }
  return true;
}

// Propagate to a fixed point. 'solved'|'stuck'|'contradiction'.
// Counts each line solve in sc.work; 'stuck' once over budget.
function lineSolve(puz, grid, sc, dirtyRows, dirtyCols) {
  const { W, H, rows, cols } = puz;
  const rD = dirtyRows ?? sc.rD.fill(1);
  const cD = dirtyCols ?? sc.cD.fill(1);
  const rBuf = sc.rBuf, rOut = sc.rOut, cBuf = sc.cBuf, cOut = sc.cOut;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rBuf[x] = grid[y * W + x]; if (rBuf[x] === U) unk++; }
      if (!unk) continue;
      if (++sc.work > sc.budget) { sc.out = true; return 'stuck'; }
      if (!solveLine(rBuf, rows[y], rOut, sc)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rOut[x] !== rBuf[x]) { grid[y * W + x] = rOut[x]; cD[x] = 1; more = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { cBuf[y] = grid[y * W + x]; if (cBuf[y] === U) unk++; }
      if (!unk) continue;
      if (++sc.work > sc.budget) { sc.out = true; return 'stuck'; }
      if (!solveLine(cBuf, cols[x], cOut, sc)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (cOut[y] !== cBuf[y]) { grid[y * W + x] = cOut[y]; rD[y] = 1; more = true; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return verify(puz, grid) ? 'solved' : 'contradiction';
}

function verify(puz, grid) {
  const { W, H, rows, cols } = puz;
  const clueOf = (get, n) => {
    const out = []; let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === F) run++;
      else if (run) { out.push(run); run = 0; }
    }
    if (run) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(clueOf((x) => grid[y * W + x], W), rows[y])) return false;
  for (let x = 0; x < W; x++) if (!same(clueOf((y) => grid[y * W + x], H), cols[x])) return false;
  return true;
}

// Probing: each unknown cell tried both ways (lineSolve on a copy).
// A contradicting value is ruled out; cells both trials agree on are set.
function probe(puz, grid, sc) {
  let status = lineSolve(puz, grid, sc);
  if (status !== 'stuck') return status;
  const { W, H } = puz;
  const n = grid.length;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < n; cell++) {
      if (grid[cell] !== U) continue;
      if (sc.out) return 'stuck';
      const y = (cell / W) | 0, x = cell % W;
      const grids = [], results = [];
      for (const v of [F, E]) {
        const g = grid.slice();
        g[cell] = v;
        const rD = new Uint8Array(H); rD[y] = 1;
        const cD = new Uint8Array(W); cD[x] = 1;
        const st = lineSolve(puz, g, sc, rD, cD);
        grids.push(g); results.push(st);
        if (st === 'solved') { grid.set(g); return 'solved'; }
      }
      const [a, b] = results;
      if (a === 'contradiction' && b === 'contradiction') return 'contradiction';
      if (a === 'contradiction' || b === 'contradiction') {
        grid.set(grids[a === 'contradiction' ? 1 : 0]);
        moved = true;
        continue;
      }
      let changed = false;
      for (let i = 0; i < n; i++) {
        if (grid[i] === U && grids[0][i] !== U && grids[0][i] === grids[1][i]) { grid[i] = grids[0][i]; changed = true; }
      }
      if (changed) {
        moved = true;
        status = lineSolve(puz, grid, sc);
        if (status !== 'stuck') return status;
      }
    }
    if (!moved) break;
    status = lineSolve(puz, grid, sc);
    if (status !== 'stuck') return status;
  }
  return 'stuck';
}

// First unknown cell of the line with fewest unknowns.
function branchCell(puz, grid) {
  const { W, H } = puz;
  let best = -1, bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  return best;
}

// DFS with lineSolve at each node; grid is solved in place on success.
function dfs(puz, grid, sc, rD, cD) {
  const status = lineSolve(puz, grid, sc, rD, cD);
  if (status !== 'stuck') return status;
  if (sc.out) return 'stuck';
  const cell = branchCell(puz, grid);
  const { W, H } = puz;
  const y = (cell / W) | 0, x = cell % W;
  for (const v of [F, E]) {
    const g = grid.slice();
    g[cell] = v;
    const rD2 = new Uint8Array(H); rD2[y] = 1;
    const cD2 = new Uint8Array(W); cD2[x] = 1;
    const r = dfs(puz, g, sc, rD2, cD2);
    if (r === 'solved') { grid.set(g); return 'solved'; }
    if (sc.out) return 'stuck';
  }
  return 'contradiction';
}

function solvePuzzle(puz) {
  const { W, H } = puz;
  const L = Math.max(W, H);
  const maxK = Math.max(0, ...puz.rows.map((c) => c.length), ...puz.cols.map((c) => c.length));
  const sc = {
    ePre: new Int32Array(L + 1), fPre: new Int32Array(L + 1),
    fwd: new Uint8Array((maxK + 1) * (L + 1)),
    bwd: new Uint8Array((maxK + 1) * (L + 2)),
    canE: new Uint8Array(L), mark: new Int32Array(L + 1),
    rD: new Uint8Array(H), cD: new Uint8Array(W),
    rBuf: new Int8Array(W), rOut: new Int8Array(W),
    cBuf: new Int8Array(H), cOut: new Int8Array(H),
    work: 0, budget: 300000, out: false,
  };
  const grid = new Int8Array(W * H);
  let status = probe(puz, grid, sc);
  if (status === 'stuck') status = dfs(puz, grid, sc);
  return { grid, status, work: sc.work };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const puz = { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
  const { grid, status, work } = solvePuzzle(puz);
  if (process.env.DEBUG) console.error(id, puz.W + 'x' + puz.H, status, 'work=' + work);
  const out = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === F ? '#' : '.';
    out.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
