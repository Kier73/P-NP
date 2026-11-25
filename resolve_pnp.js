#!/usr/bin/env node
"use strict";

/**
 * resolve_pnp.js — Multi-route P-vs-NP / SAT decision & proof-producing resolver
 * pulling together the viable dynamics across P-NP-main plus creative cross-domain routes:
 *
 *   Stage 1A (Complete GF(2) Parity):    Gaussian elimination on full XOR-SAT (SG-011)
 *   Stage 1B (Partial XOR + Mixed CNF):  Extract partial XOR blocks from arbitrary 3-CNF;
 *                                        certify GF(2) UNSAT cores or contract via mixed-cnf (SG-012)
 *   Stage 1C (Translation Stabilizers):  Local GF(2) stabilizer basis change z = Bx (DGN-025)
 *   Stage 2A (Consensus-Horn):           Signed renamable-Horn + consensus contraction (SG-036)
 *   Stage 2B (Signed Hall):              Polarity reorientation + singular res + Hall (SG-033)
 *   Stage 3A (Multi-Basin Potential):    Restarted ProbSAT witness hunter (SG-034/035)
 *   Stage 3B (Survey Propagation):       Cavity message-passing decimation + ProbSAT (factor-graph physics)
 *   Stage 4  (Lookahead->Horn->RUP):     Differential binary-creation lookahead, failed-literal RUP,
 *                                        dynamic Horn-SCC leaf collapse, backjumping, and two-pass
 *                                        watched backward RUP trimming (SG-026 + SG-036 + SG-033)
 *   Stage 5  (Multi-Center PB Fallback): On UNKNOWN, certify SG-035 Hamming-ball exclusions from
 *                                        observed low-energy centers and test Atlas A16 PB cancellation.
 *
 * Every SAT witness is checked against original clauses; every UNSAT proof is verified
 * by the repository's own unmodified verifiers; UNKNOWN never masquerades as UNSAT.
 */

const portfolio = require("./approaches/adaptive-interpreter/src/portfolio.js");
const mixed = require("./approaches/adaptive-interpreter/src/mixed.js");
const intentionPortfolio = require("./approaches/adaptive-interpreter/src/intention_portfolio.js");
const algorithmFormation = require("./approaches/adaptive-interpreter/src/algorithm_formation.js");
const watched = require("./approaches/adaptive-interpreter/src/watched_refutation.js");
const radiusGround = require("./approaches/adaptive-interpreter/src/radius_ground.js");
const parityBasis = require("./approaches/weighted-fiber-grounds/src/parity_basis_ground.js");

const canon = c => [...new Set(c)].sort((a, b) => a - b);
const taut = c => c.some(l => c.includes(-l));
const holds = (s, w) =>
  Array.isArray(w) &&
  w.length === s.n &&
  w.every(b => b === 0 || b === 1) &&
  s.clauses.every(c => c.some(l => w[Math.abs(l) - 1] === Number(l > 0)));
const bind = s => JSON.stringify({ kind: "cnf", n: s.n, clauses: s.clauses });
const popBig = x => { let c = 0; while (x) { x &= x - 1n; c++; } return c; };

// --- Stage 1B: Partial XOR Subsystem Extraction & Independent Verification (SG-011/012) ---
function extractPartialXor(s) {
  const groups = new Map();
  for (let i = 0; i < s.clauses.length; i++) {
    const c = canon(s.clauses[i]);
    if (taut(c)) continue;
    if (!c.length) return { emptyClause: true, equations: [] };
    const vars = [...new Set(c.map(Math.abs))].sort((a, b) => a - b);
    if (vars.length > 4) continue;
    const k = vars.join(",");
    if (!groups.has(k)) groups.set(k, { vars, clauses: [] });
    groups.get(k).clauses.push(c);
  }
  const equations = [];
  for (const { vars, clauses } of groups.values()) {
    const k = vars.length;
    const accepted = [];
    for (let x = 0; x < 1 << k; x++) {
      const ok = clauses.every(c => c.some(l => (((x >> vars.indexOf(Math.abs(l))) & 1) === Number(l > 0))));
      if (ok) accepted.push(x);
    }
    if (accepted.length === 1 << (k - 1)) {
      const p0 = popBig(BigInt(accepted[0])) & 1;
      if (accepted.every(x => (popBig(BigInt(x)) & 1) === p0)) {
        equations.push({ vars, rhs: p0, clauses });
      }
    }
  }
  if (!equations.length) return { emptyClause: false, equations: [] };
  // GF(2) Gaussian elimination on extracted partial XOR equations
  const pivots = new Map();
  for (let i = 0; i < equations.length; i++) {
    let row = equations[i].vars.reduce((acc, v) => acc | (1n << BigInt(v - 1)), 0n);
    let rhs = equations[i].rhs;
    let dep = 1n << BigInt(i);
    while (row) {
      const k = row.toString(2).length - 1;
      if (!pivots.has(k)) { pivots.set(k, { row, rhs, dep }); break; }
      const p = pivots.get(k);
      row ^= p.row; rhs ^= p.rhs; dep ^= p.dep;
    }
    if (!row && rhs === 1) {
      return { emptyClause: false, unsat: true, equations, dependency: dep.toString() };
    }
  }
  return { emptyClause: false, unsat: false, equations };
}

function verifyPartialXorUnsat(s, receipt) {
  if (!receipt || receipt.status !== "UNSAT" || !Array.isArray(receipt.equations)) return false;
  const sourceSet = new Set(s.clauses.map(c => canon(c).join(",")));
  const rows = [];
  for (const eq of receipt.equations) {
    if (!Array.isArray(eq.vars) || eq.vars.length === 0 || eq.vars.length > 4) return false;
    if (!Array.isArray(eq.clauses) || eq.clauses.some(c => !sourceSet.has(canon(c).join(",")))) return false;
    let count = 0;
    for (let x = 0; x < 1 << eq.vars.length; x++) {
      const ok = eq.clauses.every(c => c.some(l => (((x >> eq.vars.indexOf(Math.abs(l))) & 1) === Number(l > 0))));
      const parity = popBig(BigInt(x)) & 1;
      if (ok !== (parity === eq.rhs)) return false;
      if (ok) count++;
    }
    if (count !== 1 << (eq.vars.length - 1)) return false;
    rows.push([eq.vars.reduce((acc, v) => acc | (1n << BigInt(v - 1)), 0n), eq.rhs]);
  }
  const dep = BigInt(receipt.dependency);
  if (dep <= 0n || dep >= (1n << BigInt(rows.length))) return false;
  let xorLeft = 0n, xorRight = 0;
  for (let i = 0; i < rows.length; i++) {
    if ((dep >> BigInt(i)) & 1n) { xorLeft ^= rows[i][0]; xorRight ^= rows[i][1]; }
  }
  return xorLeft === 0n && xorRight === 1;
}

// --- Stage 3A: Diversified Multi-Restart ProbSAT Witness Hunter ---
function diversifiedProbSAT(s, { restarts = 12, flipsPerRestart = 60000, seed = 20261124 } = {}) {
  const n = s.n;
  const C = s.clauses.map(canon).filter(c => !taut(c));
  if (C.some(c => c.length === 0)) return { status: "UNSAT", learned: [[]], method: "empty-clause" };
  if (C.length === 0) return { status: "SAT", witness: Array(n).fill(0), method: "empty-formula" };

  const m = C.length;
  const occ = Array.from({ length: 2 * n + 1 }, () => []);
  for (let i = 0; i < m; i++) for (const l of C[i]) occ[l + n].push(i);

  const rnd = k => { seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0; return (seed >>> 8) % k; };
  const rndf = () => { seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0; return (seed >>> 0) / 4294967296; };
  const cb = 2.06;
  const weights = [1, Math.pow(2, -cb), Math.pow(3, -cb), Math.pow(4, -cb), Math.pow(5, -cb), Math.pow(6, -cb)];
  const prob = b => (b < weights.length ? weights[b] : Math.pow(1 + b, -cb));

  const w = new Uint8Array(n);
  const satCount = new Int32Array(m);
  const bad = [], pos = new Int32Array(m).fill(-1);
  const addBad = i => { pos[i] = bad.length; bad.push(i); };
  const delBad = i => { const j = pos[i], z = bad.pop(); if (j < bad.length) { bad[j] = z; pos[z] = j; } pos[i] = -1; };

  let bestEnergy = m, bestPhase = null, totalFlips = 0;
  const centers = [];
  for (let r = 0; r < restarts; r++) {
    bad.length = 0; pos.fill(-1); satCount.fill(0);
    for (let v = 0; v < n; v++) w[v] = rnd(2);
    for (let i = 0; i < m; i++) {
      for (const l of C[i]) if (w[Math.abs(l) - 1] === Number(l > 0)) satCount[i]++;
      if (satCount[i] === 0) addBad(i);
    }
    let localBestE = m, localBestW = null;
    for (let f = 0; f < flipsPerRestart && bad.length; f++) {
      if (bad.length < localBestE) { localBestE = bad.length; localBestW = Array.from(w); }
      if (bad.length < bestEnergy) { bestEnergy = bad.length; bestPhase = Array.from(w); }
      const cl = C[bad[rnd(bad.length)]];
      let sumP = 0;
      const vs = [], ps = [];
      for (const l of cl) {
        const v = Math.abs(l) - 1;
        const trueLit = w[v] ? v + 1 : -(v + 1);
        let brk = 0;
        for (const j of occ[trueLit + n]) if (satCount[j] === 1) brk++;
        const p = prob(brk);
        vs.push(v); ps.push(p); sumP += p;
      }
      let rv = rndf() * sumP, chosen = vs[vs.length - 1];
      for (let i = 0; i < vs.length; i++) { rv -= ps[i]; if (rv <= 0) { chosen = vs[i]; break; } }
      const oldLit = w[chosen] ? chosen + 1 : -(chosen + 1);
      const newLit = -oldLit;
      for (const j of occ[oldLit + n]) { satCount[j]--; if (satCount[j] === 0) addBad(j); }
      for (const j of occ[newLit + n]) { if (satCount[j] === 0) delBad(j); satCount[j]++; }
      w[chosen] ^= 1;
      totalFlips++;
    }
    if (bad.length === 0) {
      return { status: "SAT", witness: Array.from(w), flips: totalFlips, restarts: r + 1 };
    }
    if (localBestW) centers.push({ energy: localBestE, phase: localBestW });
  }
  centers.sort((a, b) => a.energy - b.energy);
  return { status: "UNKNOWN", flips: totalFlips, bestEnergy, bestPhase, centers };
}

// --- Stage 3B: Survey Propagation Guided Decimation + ProbSAT Tail ---
function surveyPropagationProbSAT(s, { maxIters = 50, damping = 0.7, decimateStep = 2, walkFlips = 120000, seed = 2026 } = {}) {
  const n = s.n;
  const C = s.clauses.map(canon).filter(c => !taut(c));
  const m = C.length;
  if (!m) return { status: "SAT", witness: Array(n).fill(0) };
  if (C.some(c => !c.length)) return { status: "UNKNOWN" };

  const varClauses = Array.from({ length: n }, () => []);
  for (let a = 0; a < m; a++) {
    for (let slot = 0; slot < C[a].length; slot++) {
      const l = C[a][slot], v = Math.abs(l) - 1, sign = l > 0 ? 1 : -1;
      varClauses[v].push({ a, sign, slot });
    }
  }
  const assigned = new Int8Array(n).fill(-1);
  const clauseSat = new Uint8Array(m);
  const clauseFreeLen = new Int32Array(m);
  for (let a = 0; a < m; a++) clauseFreeLen[a] = C[a].length;

  let sr = seed >>> 0;
  const rnd = () => { sr = (Math.imul(sr, 1664525) + 1013904223) >>> 0; return (sr >>> 0) / 4294967296; };
  const eta = C.map(c => Float64Array.from({ length: c.length }, () => 0.1 + 0.8 * rnd()));

  function assignVar(v, val) {
    if (assigned[v] !== -1) return assigned[v] === val;
    assigned[v] = val;
    for (const { a, sign } of varClauses[v]) {
      if (clauseSat[a]) continue;
      if ((sign > 0 ? 1 : 0) === val) clauseSat[a] = 1;
      else if (--clauseFreeLen[a] === 0) return false;
    }
    return true;
  }
  function unitProp() {
    let changed = true;
    while (changed) {
      changed = false;
      for (let a = 0; a < m; a++) {
        if (clauseSat[a]) continue;
        if (clauseFreeLen[a] === 0) return false;
        if (clauseFreeLen[a] === 1) {
          for (const l of C[a]) {
            const v = Math.abs(l) - 1;
            if (assigned[v] === -1) {
              if (!assignVar(v, l > 0 ? 1 : 0)) return false;
              changed = true; break;
            }
          }
        }
      }
    }
    return true;
  }

  let freeVars = n;
  while (freeVars > 0) {
    if (!unitProp()) return { status: "UNKNOWN", reason: "sp-conflict", freeVars };
    freeVars = 0;
    for (let v = 0; v < n; v++) if (assigned[v] === -1) freeVars++;
    if (freeVars === 0) {
      const w = Array.from(assigned);
      return holds(s, w) ? { status: "SAT", witness: w } : { status: "UNKNOWN", reason: "sp-conflict" };
    }

    for (let it = 0; it < maxIters; it++) {
      let maxDiff = 0;
      for (let a = 0; a < m; a++) {
        if (clauseSat[a]) continue;
        const ca = C[a], pU = [];
        for (let idx = 0; idx < ca.length; idx++) {
          const l = ca[idx], v = Math.abs(l) - 1;
          if (assigned[v] !== -1) { pU.push(0); continue; }
          const wantSign = l > 0 ? 1 : -1;
          let prodSame = 1.0, prodOpp = 1.0;
          for (const edge of varClauses[v]) {
            if (edge.a === a || clauseSat[edge.a]) continue;
            const ev = eta[edge.a][edge.slot];
            if (edge.sign === wantSign) prodSame *= 1.0 - ev;
            else prodOpp *= 1.0 - ev;
          }
          const piU = prodSame * (1.0 - prodOpp), piS = prodOpp * (1.0 - prodSame), pi0 = prodSame * prodOpp;
          pU.push(piU / (piU + piS + pi0 + 1e-15));
        }
        for (let j = 0; j < ca.length; j++) {
          const v = Math.abs(ca[j]) - 1;
          if (assigned[v] !== -1) continue;
          let newEta = 1.0;
          for (let k = 0; k < ca.length; k++) if (k !== j && assigned[Math.abs(ca[k]) - 1] === -1) newEta *= pU[k];
          const upd = damping * eta[a][j] + (1.0 - damping) * newEta;
          const d = Math.abs(upd - eta[a][j]);
          if (d > maxDiff) maxDiff = d;
          eta[a][j] = upd;
        }
      }
      if (maxDiff < 1e-3) break;
    }

    const biases = [];
    let maxEtaSeen = 0;
    for (let v = 0; v < n; v++) {
      if (assigned[v] !== -1) continue;
      let prodPos = 1.0, prodNeg = 1.0;
      for (const edge of varClauses[v]) {
        if (clauseSat[edge.a]) continue;
        const ev = eta[edge.a][edge.slot];
        if (ev > maxEtaSeen) maxEtaSeen = ev;
        if (edge.sign > 0) prodPos *= 1.0 - ev;
        else prodNeg *= 1.0 - ev;
      }
      const wP = prodNeg * (1.0 - prodPos), wN = prodPos * (1.0 - prodNeg), w0 = prodPos * prodNeg;
      const tot = wP + wN + w0 + 1e-15;
      biases.push({ v, diff: Math.abs(wP - wN) / tot, dir: wP >= wN ? 1 : 0 });
    }
    if (maxEtaSeen < 0.05) break;
    biases.sort((x, y) => y.diff - x.diff);
    for (let i = 0; i < Math.min(decimateStep, biases.length); i++) {
      if (!assignVar(biases[i].v, biases[i].dir)) return { status: "UNKNOWN", reason: "sp-conflict", freeVars };
    }
  }

  const freeList = [], varToIdx = new Int32Array(n).fill(-1);
  for (let v = 0; v < n; v++) if (assigned[v] === -1) { varToIdx[v] = freeList.length; freeList.push(v); }
  if (!freeList.length) {
    const w = Array.from(assigned);
    return holds(s, w) ? { status: "SAT", witness: w } : { status: "UNKNOWN" };
  }
  const subClauses = [];
  for (let a = 0; a < m; a++) {
    if (clauseSat[a]) continue;
    const sub = [];
    for (const l of C[a]) {
      const v = Math.abs(l) - 1;
      if (assigned[v] === -1) sub.push(l > 0 ? varToIdx[v] + 1 : -(varToIdx[v] + 1));
    }
    if (!sub.length) return { status: "UNKNOWN", reason: "sp-conflict" };
    subClauses.push(sub);
  }
  const tail = diversifiedProbSAT({ kind: "cnf", n: freeList.length, clauses: subClauses }, { restarts: 4, flipsPerRestart: Math.floor(walkFlips / 4), seed });
  if (tail.status === "SAT") {
    const full = Array.from(assigned);
    for (let i = 0; i < freeList.length; i++) full[freeList[i]] = tail.witness[i];
    return { status: "SAT", witness: full, freeAtParamagnetic: freeList.length };
  }
  return { status: "UNKNOWN", reason: "sp-tail-unknown", freeAtParamagnetic: freeList.length };
}

// --- Stage 4A: Producer-Side Watched Backward RUP Proof Trimmer ---
function backwardRupTrim(s, rawRows) {
  if (!rawRows || rawRows.length <= 1) return rawRows;
  const n = s.n;
  const orig = s.clauses.map(canon).filter(c => !taut(c));
  const all = [...orig, ...rawRows];
  const origCount = orig.length;

  const watch = Array.from({ length: 2 * n + 1 }, () => []);
  const pos = all.map(c => (c.length >= 2 ? [0, 1] : null));
  for (let id = 0; id < all.length; id++) {
    const c = all[id];
    if (c.length >= 2) { watch[c[0] + n].push(id); watch[c[1] + n].push(id); }
  }
  const active = new Uint8Array(all.length).fill(1);
  const needed = new Uint8Array(rawRows.length);
  needed[rawRows.length - 1] = 1;

  for (let j = rawRows.length - 1; j >= 0; j--) {
    const cid = origCount + j;
    active[cid] = 0;
    if (!needed[j]) continue;

    const a = new Int8Array(n + 1).fill(-1);
    const why = new Int32Array(n + 1).fill(-1);
    const Q = [];
    let conflictId = -1, conflictOtherId = -1;
    function put(l, reasonId) {
      const v = Math.abs(l), b = l > 0 ? 1 : 0;
      if (a[v] >= 0) {
        if (a[v] === b) return true;
        conflictId = reasonId; conflictOtherId = why[v];
        return false;
      }
      a[v] = b; why[v] = reasonId; Q.push(l);
      return true;
    }
    let ok = true;
    for (const l of rawRows[j]) if (!put(-l, -1)) { ok = false; break; }
    if (ok) {
      for (let i = 0; i < cid; i++) {
        if (active[i] && all[i].length === 0) { conflictId = i; ok = false; break; }
        if (active[i] && all[i].length === 1 && !put(all[i][0], i)) { ok = false; break; }
      }
    }
    if (ok) {
      outer: for (let h = 0; h < Q.length; h++) {
        const l = -Q[h], L = watch[l + n];
        let k = 0;
        while (k < L.length) {
          const id = L[k];
          if (id >= cid || !active[id]) { k++; continue; }
          const c = all[id], p = pos[id], b = c[p[0]] === l ? 0 : 1;
          const other = c[p[1 - b]], ov = a[Math.abs(other)];
          const oz = ov < 0 ? -1 : (ov === (other > 0 ? 1 : 0) ? 1 : 0);
          if (oz === 1) { k++; continue; }
          let rep = -1;
          for (let i = 0; i < c.length; i++) {
            if (i !== p[0] && i !== p[1]) {
              const x = c[i], xv = a[Math.abs(x)];
              if (xv < 0 || xv === (x > 0 ? 1 : 0)) { rep = i; break; }
            }
          }
          if (rep >= 0) {
            p[b] = rep; L[k] = L[L.length - 1]; L.pop();
            watch[c[rep] + n].push(id);
            continue;
          }
          if (oz === 0) { conflictId = id; break outer; }
          if (!put(other, id)) break outer;
          k++;
        }
      }
    }
    const todo = [];
    if (conflictId >= 0) todo.push(conflictId);
    if (conflictOtherId >= 0) todo.push(conflictOtherId);
    const seen = new Set();
    while (todo.length) {
      const id = todo.pop();
      if (id < 0 || seen.has(id)) continue;
      seen.add(id);
      if (id >= origCount) needed[id - origCount] = 1;
      for (const l of all[id]) {
        const v = Math.abs(l);
        if (why[v] >= 0 && !seen.has(why[v])) todo.push(why[v]);
      }
    }
  }
  const out = [];
  for (let j = 0; j < rawRows.length; j++) if (needed[j]) out.push(rawRows[j]);
  return out;
}

// --- Stage 4B: Lookahead + Failed-Literal + Dynamic Horn Collapse + Backjumping -> RUP ---
function lookaheadResolve(s, { maxNodes = 8000, maxCands = 24, hornVarThreshold = 48 } = {}) {
  const n = s.n;
  const C = s.clauses.map(canon).filter(c => !taut(c));
  const occ = Array.from({ length: 2 * n + 1 }, () => []);
  const W = Array.from({ length: 2 * n + 1 }, () => []);
  const wIdx = [];
  for (let i = 0; i < C.length; i++) {
    for (const l of C[i]) occ[l + n].push(i);
    if (C[i].length >= 2) {
      wIdx.push([0, 1]);
      W[C[i][0] + n].push(i);
      W[C[i][1] + n].push(i);
    } else {
      wIdx.push(null);
    }
  }

  const a = new Int8Array(n + 1).fill(-1);
  const lev = new Int32Array(n + 1);
  const why = new Int32Array(n + 1).fill(-1);
  const trail = [], starts = [];
  const emitted = [], emittedSet = new Set();
  let nodes = 0, failedHits = 0, hornHits = 0, backjumps = 0;

  function emit(c) {
    const k = c.join(",");
    if (!emittedSet.has(k)) { emittedSet.add(k); emitted.push(c); }
    return c;
  }
  function put(l, reasonId) {
    const v = Math.abs(l), b = l > 0 ? 1 : 0;
    if (a[v] !== -1) return a[v] === b;
    a[v] = b; lev[v] = starts.length; why[v] = reasonId; trail.push(l);
    return true;
  }
  function propFrom(headStart) {
    for (let h = headStart; h < trail.length; h++) {
      const falseLit = -trail[h];
      const L = W[falseLit + n];
      let k = 0;
      while (k < L.length) {
        const id = L[k], c = C[id], wp = wIdx[id];
        const slot = c[wp[0]] === falseLit ? 0 : 1;
        const other = c[wp[1 - slot]], ov = a[Math.abs(other)];
        if (ov === (other > 0 ? 1 : 0)) { k++; continue; }
        let rep = -1;
        for (let i = 0; i < c.length; i++) {
          if (i !== wp[0] && i !== wp[1]) {
            const x = c[i], xv = a[Math.abs(x)];
            if (xv === -1 || xv === (x > 0 ? 1 : 0)) { rep = i; break; }
          }
        }
        if (rep >= 0) {
          wp[slot] = rep;
          L[k] = L[L.length - 1];
          L.pop();
          W[c[rep] + n].push(id);
          continue;
        }
        if (ov === 0 || !put(other, id)) return id;
        k++;
      }
    }
    return -1;
  }
  function explain(cid) {
    const seen = new Uint8Array(n + 1), out = [], stack = [...C[cid]];
    while (stack.length) {
      const l = stack.pop(), v = Math.abs(l);
      if (seen[v] || lev[v] === 0) continue;
      seen[v] = 1;
      if (why[v] === -1) out.push(l);
      else for (const q of C[why[v]]) if (Math.abs(q) !== v) stack.push(q);
    }
    return canon(out);
  }
  function backTo(level) {
    const cut = level < starts.length ? starts[level] : trail.length;
    while (trail.length > cut) {
      const v = Math.abs(trail.pop());
      a[v] = -1; lev[v] = 0; why[v] = -1;
    }
    starts.length = level;
  }

  function tryDynamicHorn() {
    let freeCount = 0;
    for (let v = 1; v <= n; v++) if (a[v] === -1) freeCount++;
    if (freeCount > hornVarThreshold) return null;

    const G = Array.from({ length: 2 * n }, () => []);
    const activeClauses = [];
    for (let id = 0; id < C.length; id++) {
      const c = C[id], d = [];
      let sat = false;
      for (const l of c) {
        const v = Math.abs(l), av = a[v];
        if (av === (l > 0 ? 1 : 0)) { sat = true; break; }
        if (av === -1) d.push(l);
      }
      if (sat) continue;
      activeClauses.push({ id, d });
      for (let i = 0; i < d.length; i++) {
        for (let j = i + 1; j < d.length; j++) {
          const u = 2 * (Math.abs(d[i]) - 1) + (d[i] < 0 ? 1 : 0);
          const w = 2 * (Math.abs(d[j]) - 1) + (d[j] < 0 ? 1 : 0);
          G[u].push(w ^ 1);
          G[w].push(u ^ 1);
        }
      }
    }
    const N = 2 * n, seen = new Uint8Array(N), order = [];
    for (let r = 0; r < N; r++) {
      if (seen[r]) continue;
      seen[r] = 1;
      const st = [[r, 0]];
      while (st.length) {
        const top = st[st.length - 1], u = top[0];
        if (top[1] < G[u].length) {
          const w = G[u][top[1]++];
          if (!seen[w]) { seen[w] = 1; st.push([w, 0]); }
        } else { order.push(u); st.pop(); }
      }
    }
    const comp = new Int32Array(N).fill(-1);
    let k = 0;
    for (let i = N - 1; i >= 0; i--) {
      const r = order[i];
      if (comp[r] >= 0) continue;
      comp[r] = k;
      const Q = [r];
      for (let h = 0; h < Q.length; h++) {
        for (const w of G[Q[h]]) if (comp[w] < 0) { comp[w] = k; Q.push(w); }
      }
      k++;
    }
    for (let v = 0; v < n; v++) if (comp[2 * v] === comp[2 * v + 1]) return null;

    const signs = new Uint8Array(n);
    for (let v = 0; v < n; v++) signs[v] = comp[2 * v + 1] > comp[2 * v] ? 1 : 0;
    const val = new Uint8Array(n + 1), hWhy = new Int32Array(n + 1).fill(-1), hQ = [];
    const rules = [], hOcc = Array.from({ length: n + 1 }, () => []);
    for (const { id, d } of activeClauses) {
      let head = 0;
      const body = [];
      for (const l of d) {
        const v = Math.abs(l);
        if ((l > 0) !== Boolean(signs[v - 1])) head = v;
        else body.push(v);
      }
      const rid = rules.length;
      rules.push({ id, head, body, left: body.length });
      for (const v of body) hOcc[v].push(rid);
      if (body.length === 0) {
        if (head === 0) return { status: "UNSAT", clause: emit(explain(id)) };
        if (!val[head]) { val[head] = 1; hWhy[head] = id; hQ.push(head); }
      }
    }
    for (let h = 0; h < hQ.length; h++) {
      const v = hQ[h];
      for (const rid of hOcc[v]) {
        const q = rules[rid];
        if (--q.left === 0) {
          if (q.head === 0) {
            const seenD = new Uint8Array(n + 1), out = [], stack = [...C[q.id]];
            while (stack.length) {
              const l = stack.pop(), u = Math.abs(l);
              if (lev[u] > 0) {
                if (seenD[u]) continue;
                seenD[u] = 1;
                if (why[u] === -1) out.push(l);
                else for (const x of C[why[u]]) if (Math.abs(x) !== u) stack.push(x);
              } else if (lev[u] === 0 && a[u] !== -1) {
                continue;
              } else if (hWhy[u] >= 0) {
                if (seenD[u]) continue;
                seenD[u] = 1;
                for (const x of C[hWhy[u]]) if (Math.abs(x) !== u) stack.push(x);
              }
            }
            return { status: "UNSAT", clause: emit(canon(out)) };
          }
          if (!val[q.head]) { val[q.head] = 1; hWhy[q.head] = q.id; hQ.push(q.head); }
        }
      }
    }
    return { status: "SAT", witness: Array.from({ length: n }, (_, i) => (a[i + 1] !== -1 ? a[i + 1] : val[i + 1] ^ signs[i])) };
  }

  function lookaheadPick() {
    const candScore = new Float64Array(n + 1);
    for (let id = 0; id < C.length; id++) {
      const c = C[id];
      let sat = false, un = 0;
      for (const l of c) {
        const v = Math.abs(l), av = a[v];
        if (av === (l > 0 ? 1 : 0)) { sat = true; break; }
        if (av === -1) un++;
      }
      if (sat) continue;
      const w = un === 2 ? 5.0 : 1.0;
      for (const l of c) if (a[Math.abs(l)] === -1) candScore[Math.abs(l)] += w;
    }
    const cands = [];
    for (let v = 1; v <= n; v++) if (a[v] === -1) cands.push(v);
    if (!cands.length) return { done: true };
    cands.sort((x, y) => candScore[y] - candScore[x]);
    const limit = Math.min(cands.length, maxCands);

    let bestV = cands[0], bestScore = -1;
    for (let idx = 0; idx < limit; idx++) {
      const v = cands[idx];
      let sPos = 0, sNeg = 0;
      for (const lit of [v, -v]) {
        const savedLevel = starts.length, savedTrail = trail.length;
        starts.push(savedTrail);
        put(lit, -1);
        const conf = propFrom(savedTrail);
        if (conf >= 0) {
          const cl = explain(conf);
          backTo(savedLevel);
          return { failed: lit, clause: emit(cl) };
        }
        let delta = (trail.length - savedTrail) * 4;
        for (let h = savedTrail; h < trail.length; h++) {
          for (const id of occ[-trail[h] + n]) {
            const c = C[id];
            let sat = false, un = 0;
            for (const x of c) {
              const xv = a[Math.abs(x)];
              if (xv === (x > 0 ? 1 : 0)) { sat = true; break; }
              if (xv === -1) un++;
            }
            if (!sat && un === 2) delta += 1;
          }
        }
        backTo(savedLevel);
        if (lit > 0) sPos = delta; else sNeg = delta;
      }
      const sc = (sPos + 0.1) * (sNeg + 0.1) + 0.01 * (sPos + sNeg);
      if (sc > bestScore) { bestScore = sc; bestV = v; }
    }
    return { v: bestV };
  }

  function solve() {
    nodes++;
    if (nodes > maxNodes) return { status: "UNKNOWN" };
    const hornRes = tryDynamicHorn();
    if (hornRes) { hornHits++; return hornRes; }

    while (true) {
      const pick = lookaheadPick();
      if (pick.done) return { status: "SAT", witness: Array.from({ length: n }, (_, i) => a[i + 1]) };
      if (pick.failed !== undefined) {
        failedHits++;
        const l = -pick.failed;
        if (!pick.clause.includes(l)) { backjumps++; return { status: "UNSAT", clause: pick.clause }; }
        const cid = C.length;
        C.push(pick.clause);
        for (const q of pick.clause) occ[q + n].push(cid);
        if (pick.clause.length >= 2) {
          // Initialize watches on l and highest-decision-level other literal so backTo stays sound
          const posL = pick.clause.indexOf(l);
          let posOther = posL === 0 ? 1 : 0, bestLev = -1;
          for (let i = 0; i < pick.clause.length; i++) {
            if (i === posL) continue;
            const lv = lev[Math.abs(pick.clause[i])];
            if (lv > bestLev) { bestLev = lv; posOther = i; }
          }
          wIdx.push([posL, posOther]);
          W[pick.clause[posL] + n].push(cid);
          W[pick.clause[posOther] + n].push(cid);
        } else {
          wIdx.push(null);
        }
        const hStart = trail.length;
        if (!put(l, cid)) return { status: "UNSAT", clause: emit(explain(cid)) };
        const conf = propFrom(hStart);
        if (conf >= 0) return { status: "UNSAT", clause: emit(explain(conf)) };
        continue;
      }
      const v = pick.v, savedLevel = starts.length;
      starts.push(trail.length);
      put(v, -1);
      let conf = propFrom(trail.length - 1);
      const r1 = conf >= 0 ? { status: "UNSAT", clause: emit(explain(conf)) } : solve();
      backTo(savedLevel);
      if (r1.status !== "UNSAT") return r1;
      if (!r1.clause.includes(-v)) { backjumps++; return r1; }

      starts.push(trail.length);
      put(-v, -1);
      conf = propFrom(trail.length - 1);
      const r2 = conf >= 0 ? { status: "UNSAT", clause: emit(explain(conf)) } : solve();
      backTo(savedLevel);
      if (r2.status !== "UNSAT") return r2;
      if (!r2.clause.includes(v)) { backjumps++; return r2; }

      return { status: "UNSAT", clause: emit(canon([...r1.clause.filter(x => x !== -v), ...r2.clause.filter(x => x !== v)])) };
    }
  }

  for (let i = 0; i < C.length; i++) if (C[i].length === 0) return { status: "UNSAT", emitted: [[]], learned: [[]], rawRup: 1, nodes: 1, failedHits, hornHits, backjumps };
  for (let i = 0; i < C.length; i++) if (C[i].length === 1 && !put(C[i][0], i)) return { status: "UNSAT", emitted: [[]], learned: [[]], rawRup: 1, nodes: 1, failedHits, hornHits, backjumps };
  if (propFrom(0) >= 0) return { status: "UNSAT", emitted: [[]], learned: [[]], rawRup: 1, nodes: 1, failedHits, hornHits, backjumps };

  const res = solve();
  let trimmed = emitted;
  if (res.status === "UNSAT") {
    if (!emitted.length || emitted[emitted.length - 1].length !== 0) emitted.push([]);
    trimmed = backwardRupTrim(s, emitted);
    trimmed = backwardRupTrim(s, trimmed);
  }
  return { ...res, rawRup: emitted.length, learned: trimmed, nodes, failedHits, hornHits, backjumps };
}

// --- Stage 4A: 2-Watched-Literal 1-UIP CDCL + LBD + EVSIDS + Conflict-DAG RUP Extraction ---
function cdclResolve(s, { maxConflicts = 250000, lubyUnit = 128, proofRowCap = 120000 } = {}) {
  const n = s.n;
  const enc = l => (Math.abs(l) << 1) | (l < 0 ? 1 : 0);
  const dec = p => (p & 1) ? -(p >> 1) : (p >> 1);

  const clauses = []; // Int32Array of encoded lits (length >= 2)
  const isLearned = [];
  const lbdScore = [];
  const clauseActivity = [];
  const clausePid = []; // index into proofRows, or -1 if original
  const watches = Array.from({ length: 2 * n + 2 }, () => []);

  const val = new Int8Array(n + 1).fill(-1);
  const level = new Int32Array(n + 1).fill(0);
  const reason = new Int32Array(n + 1).fill(-1); // cid >= 0, or -1 if decision/orig-unit
  const unitPid = new Int32Array(n + 1).fill(-1); // proofRow index if unit at lvl 0 came from learned unit
  const phase = new Int8Array(n + 1).fill(0);
  const activity = new Float64Array(n + 1);
  let varInc = 1.0, claInc = 1.0;

  const trail = [];
  const trailLim = [];
  let qhead = 0;

  // EVSIDS binary max-heap
  const heap = new Int32Array(n);
  const heapPos = new Int32Array(n + 1);
  let heapSize = n;
  for (let i = 0; i < n; i++) { heap[i] = i + 1; heapPos[i + 1] = i; }

  function heapUp(idx) {
    const v = heap[idx], av = activity[v];
    while (idx > 0) {
      const p = (idx - 1) >> 1, pv = heap[p];
      if (activity[pv] >= av) break;
      heap[idx] = pv; heapPos[pv] = idx; idx = p;
    }
    heap[idx] = v; heapPos[v] = idx;
  }
  function heapDown(idx) {
    const v = heap[idx], av = activity[v];
    while (true) {
      let l = (idx << 1) + 1;
      if (l >= heapSize) break;
      const r = l + 1;
      if (r < heapSize && activity[heap[r]] > activity[heap[l]]) l = r;
      if (av >= activity[heap[l]]) break;
      heap[idx] = heap[l]; heapPos[heap[l]] = idx; idx = l;
    }
    heap[idx] = v; heapPos[v] = idx;
  }
  function heapInsert(v) {
    if (heapPos[v] >= 0) return;
    const idx = heapSize++;
    heap[idx] = v; heapPos[v] = idx;
    heapUp(idx);
  }
  function heapPop() {
    const top = heap[0];
    heapPos[top] = -1;
    const last = heap[--heapSize];
    if (heapSize > 0) { heap[0] = last; heapPos[last] = 0; heapDown(0); }
    return top;
  }
  function bumpVar(v) {
    activity[v] += varInc;
    if (activity[v] > 1e100) {
      for (let i = 1; i <= n; i++) activity[i] *= 1e-100;
      varInc *= 1e-100;
    }
    if (heapPos[v] >= 0) heapUp(heapPos[v]);
  }

  const litVal = p => { const av = val[p >> 1]; return av === -1 ? -1 : av ^ (p & 1); };

  function enqueue(p, cid, pid = -1) {
    const v = p >> 1, bit = (p & 1) ^ 1;
    if (val[v] !== -1) return val[v] === bit;
    val[v] = bit;
    level[v] = trailLim.length;
    reason[v] = cid;
    unitPid[v] = trailLim.length === 0 ? pid : -1;
    phase[v] = bit;
    trail.push(p);
    return true;
  }

  function addClause(arr, learnedFlag, lbd, pid) {
    const cid = clauses.length;
    const c = Int32Array.from(arr);
    clauses.push(c);
    isLearned.push(learnedFlag);
    lbdScore.push(lbd);
    clauseActivity.push(learnedFlag ? claInc : 0);
    clausePid.push(pid);
    watches[c[0]].push(cid);
    watches[c[1]].push(cid);
    return cid;
  }

  // Load original clauses and enqueue initial units
  for (const raw of s.clauses) {
    const c = canon(raw);
    if (taut(c)) continue;
    if (c.length === 0) return { status: "UNSAT", conflicts: 0, rawRup: 1, learned: [[]], witness: null };
    if (c.length === 1) {
      if (!enqueue(enc(c[0]), -1, -1)) return { status: "UNSAT", conflicts: 0, rawRup: 1, learned: [[]], witness: null };
    } else {
      addClause(c.map(enc), false, c.length, -1);
    }
  }

  function propagate() {
    while (qhead < trail.length) {
      const p = trail[qhead++], falseLit = p ^ 1;
      const wl = watches[falseLit];
      let i = 0, keep = 0;
      while (i < wl.length) {
        const cid = wl[i++];
        const c = clauses[cid];
        if (c === null) continue;
        if (c[0] === falseLit) { c[0] = c[1]; c[1] = falseLit; }
        const first = c[0], fv = litVal(first);
        if (fv === 1) { wl[keep++] = cid; continue; }
        let moved = false;
        for (let k = 2; k < c.length; k++) {
          const lit = c[k];
          if (litVal(lit) !== 0) {
            c[1] = lit; c[k] = falseLit;
            watches[lit].push(cid);
            moved = true;
            break;
          }
        }
        if (moved) continue;
        wl[keep++] = cid;
        if (fv === 0) {
          while (i < wl.length) wl[keep++] = wl[i++];
          wl.length = keep;
          return cid;
        }
        enqueue(first, cid, -1);
      }
      wl.length = keep;
    }
    return -1;
  }

  function backtrack(targetLvl) {
    if (trailLim.length <= targetLvl) return;
    const cut = trailLim[targetLvl];
    while (trail.length > cut) {
      const v = trail.pop() >> 1;
      val[v] = -1; reason[v] = -1;
      heapInsert(v);
    }
    qhead = trail.length;
    trailLim.length = targetLvl;
  }

  const proofRows = []; // { row: sorted ints, parents: int[] }
  const seen = new Uint8Array(n + 1);
  const lvlStamp = new Int32Array(n + 1);
  let stampCounter = 0;

  function collectLvl0Deps(v, depSet) {
    if (level[v] !== 0) return;
    const stk = [v], vis = new Set();
    while (stk.length) {
      const u = stk.pop();
      if (vis.has(u)) continue;
      vis.add(u);
      if (unitPid[u] >= 0) depSet.add(unitPid[u]);
      const cid = reason[u];
      if (cid >= 0) {
        if (clausePid[cid] >= 0) depSet.add(clausePid[cid]);
        const cl = clauses[cid];
        for (let k = 0; k < cl.length; k++) {
          const w = cl[k] >> 1;
          if (w !== u && level[w] === 0) stk.push(w);
        }
      }
    }
  }

  function analyze(confCid) {
    const learnt = [0]; // placeholder at 0 for UIP
    const usedDeps = new Set();
    let pathC = 0, p = -1, idx = trail.length - 1;
    const decLvl = trailLim.length;

    let curCid = confCid;
    while (true) {
      if (curCid >= 0) {
        if (clausePid[curCid] >= 0) usedDeps.add(clausePid[curCid]);
        if (isLearned[curCid]) {
          clauseActivity[curCid] += claInc;
        }
        const cl = clauses[curCid];
        const start = p === -1 ? 0 : 1;
        for (let j = start; j < cl.length; j++) {
          const q = cl[j], v = q >> 1;
          if (level[v] === 0) { collectLvl0Deps(v, usedDeps); continue; }
          if (!seen[v]) {
            seen[v] = 1;
            bumpVar(v);
            if (level[v] >= decLvl) pathC++;
            else learnt.push(q);
          }
        }
      }
      while (!seen[trail[idx] >> 1]) idx--;
      p = trail[idx--];
      const pv = p >> 1;
      seen[pv] = 0;
      pathC--;
      if (pathC <= 0) break;
      curCid = reason[pv];
    }
    learnt[0] = p ^ 1;

    // 1-UIP Recursive Clause Minimization
    const toClear = [p >> 1];
    for (let i = 1; i < learnt.length; i++) toClear.push(learnt[i] >> 1);
    let absLevelMask = 0;
    for (let i = 1; i < learnt.length; i++) absLevelMask |= 1 << (level[learnt[i] >> 1] & 31);

    const minDeps = new Set();
    function litRedundant(lit) {
      const stk = [lit], localClear = [], localDeps = new Set();
      while (stk.length) {
        const cur = stk.pop(), v = cur >> 1, r = reason[v];
        const cl = clauses[r];
        if (clausePid[r] >= 0) localDeps.add(clausePid[r]);
        for (let k = 1; k < cl.length; k++) {
          const q = cl[k], qv = q >> 1;
          if (seen[qv]) continue;
          if (level[qv] === 0) { collectLvl0Deps(qv, localDeps); continue; }
          if (reason[qv] === -1 || ((1 << (level[qv] & 31)) & absLevelMask) === 0) {
            for (const x of localClear) seen[x] = 0;
            return false;
          }
          seen[qv] = 1;
          localClear.push(qv);
          toClear.push(qv);
          stk.push(q);
        }
      }
      for (const d of localDeps) minDeps.add(d);
      return true;
    }

    let j = 1;
    for (let i = 1; i < learnt.length; i++) {
      const q = learnt[i], v = q >> 1;
      if (reason[v] === -1 || !litRedundant(q)) learnt[j++] = q;
    }
    learnt.length = j;
    for (const d of minDeps) usedDeps.add(d);
    for (const v of toClear) seen[v] = 0;

    // Compute LBD and find asserting backtrack level + second watch index
    let btLvl = 0, maxIdx = 1;
    stampCounter++;
    let lbd = 0;
    for (let i = 0; i < learnt.length; i++) {
      const v = learnt[i] >> 1, lv = level[v];
      if (lvlStamp[lv] !== stampCounter) { lvlStamp[lv] = stampCounter; lbd++; }
      if (i >= 1 && lv > btLvl) { btLvl = lv; maxIdx = i; }
    }
    if (learnt.length > 2 && maxIdx !== 1) {
      const tmp = learnt[1]; learnt[1] = learnt[maxIdx]; learnt[maxIdx] = tmp;
    }
    return { learnt, btLvl, lbd, parents: [...usedDeps] };
  }

  function luby(y, x) {
    let size = 1, seq = 0;
    while (size < x + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 !== x) {
      size = (size - 1) >> 1;
      seq--;
      x = x % size;
    }
    return Math.pow(y, seq);
  }

  function extractAndTrimRup() {
    // Follow parents DAG backward from final [] at proofRows.at(-1)
    const keep = new Uint8Array(proofRows.length);
    const stk = [proofRows.length - 1];
    keep[proofRows.length - 1] = 1;
    while (stk.length) {
      const u = stk.pop();
      for (const p of proofRows[u].parents) {
        if (p >= 0 && p < proofRows.length && !keep[p]) { keep[p] = 1; stk.push(p); }
      }
    }
    const dag = [];
    for (let i = 0; i < proofRows.length; i++) if (keep[i]) dag.push(proofRows[i].row);
    // Run fast backward RUP trim when compact enough for O(N^2) single sweep
    if (dag.length <= 10000) {
      return backwardRupTrim(s, dag);
    }
    return dag;
  }

  let conflicts = 0, restarts = 0, nextRestart = lubyUnit, nextReduce = 2000;
  let learntCount = 0;

  while (true) {
    const conf = propagate();
    if (conf >= 0) {
      conflicts++;
      if (trailLim.length === 0) {
        // Level-0 conflict -> collect exact level-0 parents for []
        const deps = new Set();
        if (clausePid[conf] >= 0) deps.add(clausePid[conf]);
        for (let k = 0; k < clauses[conf].length; k++) collectLvl0Deps(clauses[conf][k] >> 1, deps);
        proofRows.push({ row: [], parents: [...deps] });
        const trimmed = extractAndTrimRup();
        return { status: "UNSAT", conflicts, restarts, rawRup: proofRows.length, learned: trimmed, witness: null };
      }
      if (conflicts > maxConflicts || proofRows.length > proofRowCap) {
        return { status: "UNKNOWN", conflicts, restarts };
      }

      const { learnt, btLvl, lbd, parents } = analyze(conf);
      const pid = proofRows.length;
      proofRows.push({ row: canon(learnt.map(dec)), parents });

      backtrack(btLvl);
      if (learnt.length === 1) {
        if (!enqueue(learnt[0], -1, pid)) {
          proofRows.push({ row: [], parents: [pid] });
          const trimmed = extractAndTrimRup();
          return { status: "UNSAT", conflicts, restarts, rawRup: proofRows.length, learned: trimmed, witness: null };
        }
      } else {
        const cid = addClause(learnt, true, lbd, pid);
        learntCount++;
        enqueue(learnt[0], cid, -1);
      }

      varInc /= 0.95;
      claInc /= 0.999;
      if (claInc > 1e100) {
        for (let i = 0; i < clauseActivity.length; i++) clauseActivity[i] *= 1e-100;
        claInc *= 1e-100;
      }

      if (learntCount >= nextReduce) {
        // Glucose DB reduction: keep lbd<=2, len<=2, and top half of rest
        const cands = [];
        for (let cid = 0; cid < clauses.length; cid++) {
          const c = clauses[cid];
          if (c !== null && isLearned[cid] && c.length > 2 && lbdScore[cid] > 2) {
            const v0 = c[0] >> 1;
            if (reason[v0] !== cid) cands.push(cid);
          }
        }
        cands.sort((a, b) => clauseActivity[a] - clauseActivity[b]);
        const dropN = cands.length >> 1;
        const dropSet = new Set(cands.slice(0, dropN));
        if (dropSet.size > 0) {
          for (const cid of dropSet) clauses[cid] = null;
          for (let p = 2; p < watches.length; p++) {
            const wl = watches[p];
            if (wl.length) watches[p] = wl.filter(id => clauses[id] !== null);
          }
          learntCount -= dropSet.size;
        }
        nextReduce += Math.max(2000, learntCount + 1000);
      }

      if (conflicts >= nextRestart) {
        restarts++;
        backtrack(0);
        nextRestart = conflicts + Math.floor(luby(2, restarts) * lubyUnit);
      }
      continue;
    }

    // Pick next unassigned variable from EVSIDS heap
    let nextVar = 0;
    while (heapSize > 0) {
      const v = heapPop();
      if (val[v] === -1) { nextVar = v; break; }
    }
    if (nextVar === 0) {
      const witness = Array.from({ length: n }, (_, i) => (val[i + 1] === 1 ? 1 : 0));
      return { status: "SAT", conflicts, restarts, witness };
    }
    trailLim.push(trail.length);
    enqueue((nextVar << 1) | (phase[nextVar] ? 0 : 1), -1, -1);
  }
}

// --- Stage 5: Multi-Center SG-035 Pseudo-Boolean Obstruction Certificate ---
function multiCenterObstruction(s, centers, { radius = 16, workPerCenter = 1500000 } = {}) {
  if (!centers || !centers.length) return null;
  const inequalities = [];
  for (const c of centers.slice(0, 2)) {
    const r = radiusGround.run(s, c.phase, radius, { work: workPerCenter });
    if (r.status === "SAT") return { status: "SAT", witness: r.witness };
    if (r.status === "EXCLUDED") {
      const ineq = radiusGround.inequality(s, r);
      if (ineq.status === "consequence") inequalities.push({ energy: c.energy, radius, lower: r.lower, ineq });
    }
  }
  if (!inequalities.length) return null;
  // Atlas A16 equal-weight sum check: sum_j d_j > sum_i max(0, sum_j c_{ji})
  const n = s.n;
  let rhsSum = 0, maxLeft = 0;
  for (const q of inequalities) rhsSum += q.ineq.rhs;
  for (let i = 0; i < n; i++) {
    let col = 0;
    for (const q of inequalities) col += q.ineq.coefficients[i];
    if (col > 0) maxLeft += col;
  }
  return {
    status: rhsSum > maxLeft ? "UNSAT-BY-PB" : "OBSTRUCTION-ONLY",
    bounds: inequalities.map(q => ({ centerEnergy: q.energy, minHammingDist: q.lower, rhs: q.ineq.rhs })),
    combinedMargin: rhsSum - maxLeft
  };
}

// --- Unified Multi-Route Resolve Pipeline ---
function resolveCNF(s, options = {}) {
  const t0 = Date.now();
  const routesTried = [];
  const source = bind(s);
  const needWitnessOrRup = Boolean(options.requireRupProof);

  // Stage 1A: Complete GF(2) Parity/XOR Quotient (SG-011)
  if (!needWitnessOrRup && s.clauses.every(c => c.length <= 12)) {
    const rXor = portfolio.run(s, "decision", { work: 500000, width: 0 });
    const isXor = rXor.status === "exact" && rXor.method === "xor";
    routesTried.push({ route: "gf2-parity", status: isXor ? "exact" : "not-applicable" });
    if (isXor) {
      const verified = portfolio.verify(s, "decision", rXor);
      return { source, status: rXor.decision, route: "gf2-parity", verified, ms: Date.now() - t0, routesTried, receipt: rXor };
    }
  }

  // Stage 1B: Partial XOR Subsystem + Mixed-CNF Affine Pullback (SG-012)
  if (!needWitnessOrRup) {
    const px = extractPartialXor(s);
    if (px.unsat) {
      const receipt = { source, status: "UNSAT", equations: px.equations, dependency: px.dependency };
      const verified = verifyPartialXorUnsat(s, receipt);
      routesTried.push({ route: "partial-xor", status: "UNSAT", equations: px.equations.length });
      return { source, status: "UNSAT", route: "partial-xor", verified, ms: Date.now() - t0, routesTried, receipt };
    }
    if (px.equations.length > 0 && s.n <= 512 && s.clauses.length <= 4096) {
      const rMix = mixed.run(s, "decision", { work: 800000, verification: 2000000, cells: 4096 });
      routesTried.push({ route: "mixed-cnf", status: rMix.status, affine: px.equations.length });
      if (rMix.status === "exact") {
        const verified = mixed.verify(s, "decision", rMix);
        return { source, status: rMix.decision, route: "mixed-cnf", verified, ms: Date.now() - t0, routesTried };
      }
    }
  }

  // Stage 1C: Local GF(2) Translation-Stabilizer Basis (DGN-025)
  if (!needWitnessOrRup && s.n <= 512 && s.clauses.length <= 4096 && s.clauses.every(c => c.length <= 8)) {
    const rPB = parityBasis.run(s, { work: 400000, verification: 1200000, cells: 4096 });
    routesTried.push({ route: "parity-basis-quotient", status: rPB.status, count: rPB.count ?? null });
    if (rPB.status === "exact" && rPB.count === "0") {
      const verified = parityBasis.verify(s, rPB);
      return { source, status: "UNSAT", route: "parity-basis-quotient", verified, ms: Date.now() - t0, routesTried };
    }
  }

  const stage2Ok = s.n >= 1 && s.n <= 4096 && s.clauses.length <= 50000 && s.clauses.every(c => c.length <= 3);
  const sLen = 1 + s.n + s.clauses.reduce((a, c) => a + c.length + 1, 0);
  const sCap = Math.min(3000000, 16 * sLen * sLen);

  // Stage 2A: Signed Renamable-Horn + Consensus Contraction (SG-036)
  if (stage2Ok) {
    const rForm = algorithmFormation.run(s, { pilot: false, work: sCap });
    routesTried.push({ route: "consensus-horn", status: rForm.status, reason: rForm.reason ?? null });
    if (rForm.status === "SAT" || (rForm.status === "UNSAT" && !needWitnessOrRup)) {
      const verified = algorithmFormation.verify(s, rForm);
      return { source, status: rForm.status, route: "consensus-horn", verified, ms: Date.now() - t0, routesTried, witness: rForm.witness ?? null };
    }
  }

  // Stage 2B: Signed Hall Matching (SG-033 / SG-011)
  if (stage2Ok) {
    const rHall = intentionPortfolio.run(s, { policy: "signed-hall", proofPolicy: "watched", work: Math.min(1500000, sCap) });
    routesTried.push({ route: "signed-hall", status: rHall.status, reason: rHall.reason ?? null });
    if (rHall.status === "SAT" || (rHall.status === "UNSAT" && !needWitnessOrRup)) {
      const verified = intentionPortfolio.verify(s, rHall);
      return { source, status: rHall.status, route: "signed-hall", verified, ms: Date.now() - t0, routesTried, witness: rHall.witness ?? null };
    }
  }

  // Stage 3A: Diversified Multi-Restart ProbSAT (SG-034/035)
  const rProb = diversifiedProbSAT(s, { restarts: options.restarts ?? 10, flipsPerRestart: options.flipsPerRestart ?? 50000 });
  routesTried.push({ route: "diversified-probsat", status: rProb.status, flips: rProb.flips, bestEnergy: rProb.bestEnergy ?? 0 });
  if (rProb.status === "SAT") {
    const verified = holds(s, rProb.witness);
    return { source, status: verified ? "SAT" : "UNKNOWN", route: "diversified-probsat", verified, ms: Date.now() - t0, routesTried, witness: rProb.witness };
  }

  // Stage 3B: Survey Propagation Guided Decimation + ProbSAT (factor-graph cavity physics)
  if (options.useSP !== false && s.n >= 48) {
    const rSP = surveyPropagationProbSAT(s, { decimateStep: 2, maxIters: 40, walkFlips: 80000 });
    routesTried.push({ route: "survey-propagation", status: rSP.status, reason: rSP.reason ?? null });
    if (rSP.status === "SAT") {
      const verified = holds(s, rSP.witness);
      return { source, status: verified ? "SAT" : "UNKNOWN", route: "survey-propagation", verified, ms: Date.now() - t0, routesTried, witness: rSP.witness };
    }
  }

  // Stage 4A: 2-Watched 1-UIP CDCL + LBD + EVSIDS + Conflict-DAG RUP (for large instances or explicit opt-in)
  if (s.n >= 220 || options.preferCdcl) {
    const rCdcl = cdclResolve(s, {
      maxConflicts: options.maxConflicts ?? 300000,
      lubyUnit: options.lubyUnit ?? 128,
      proofRowCap: options.proofRowCap ?? 180000
    });
    routesTried.push({
      route: "cdcl-1uip-rup",
      status: rCdcl.status,
      conflicts: rCdcl.conflicts,
      restarts: rCdcl.restarts ?? 0,
      rawRup: rCdcl.status === "UNSAT" ? rCdcl.rawRup : null,
      trimmedRup: rCdcl.status === "UNSAT" ? rCdcl.learned.length : null
    });
    if (rCdcl.status === "SAT") {
      const verified = holds(s, rCdcl.witness);
      return { source, status: verified ? "SAT" : "UNKNOWN", route: "cdcl-1uip-rup", verified, ms: Date.now() - t0, routesTried, witness: rCdcl.witness };
    }
    if (rCdcl.status === "UNSAT") {
      const audit = {};
      const verified = watched.check(s, rCdcl.learned, 20000000, audit);
      if (verified) {
        return {
          source,
          status: "UNSAT",
          route: "cdcl-1uip-rup",
          verified,
          verificationAudit: audit,
          ms: Date.now() - t0,
          routesTried,
          ...(options.includeProof ? { proof: rCdcl.learned } : {})
        };
      }
    }
  }

  // Stage 4B: Lookahead + Failed-Literal + Dynamic Horn Collapse + Backjumping -> Trimmed RUP
  const rLook = lookaheadResolve(s, {
    maxNodes: options.maxNodes ?? 8000,
    maxCands: options.maxCands ?? 24,
    hornVarThreshold: options.hornVarThreshold ?? 48
  });
  routesTried.push({
    route: "lookahead-horn-rup",
    status: rLook.status,
    nodes: rLook.nodes,
    failedHits: rLook.failedHits,
    hornHits: rLook.hornHits,
    backjumps: rLook.backjumps,
    rawRup: rLook.status === "UNSAT" ? rLook.rawRup : null,
    trimmedRup: rLook.status === "UNSAT" ? rLook.learned.length : null
  });
  if (rLook.status === "SAT") {
    const verified = holds(s, rLook.witness);
    return { source, status: verified ? "SAT" : "UNKNOWN", route: "lookahead-horn-rup", verified, ms: Date.now() - t0, routesTried, witness: rLook.witness };
  }
  if (rLook.status === "UNSAT") {
    const audit = {};
    const verified = watched.check(s, rLook.learned, 20000000, audit);
    return {
      source,
      status: verified ? "UNSAT" : "UNKNOWN",
      route: "lookahead-horn-rup",
      verified,
      verificationAudit: audit,
      ms: Date.now() - t0,
      routesTried,
      ...(options.includeProof ? { proof: rLook.learned } : {})
    };
  }

  // Stage 5: Multi-Center SG-035 Pseudo-Boolean Obstruction Certificate on remaining UNKNOWN
  let pbObstruction = null;
  if (options.multiCenterPB && rProb.centers?.length && s.clauses.every(c => c.length <= 3)) {
    pbObstruction = multiCenterObstruction(s, rProb.centers, { radius: options.pbRadius ?? 12 });
    if (pbObstruction?.status === "SAT") {
      const verified = holds(s, pbObstruction.witness);
      return { source, status: verified ? "SAT" : "UNKNOWN", route: "radius-ball-sat", verified, ms: Date.now() - t0, routesTried, witness: pbObstruction.witness };
    }
  }

  return { source, status: "UNKNOWN", route: "exhausted-bounds", verified: false, ms: Date.now() - t0, routesTried, pbObstruction };
}

function main() {
  const sg35Targets = require("./approaches/adaptive-interpreter/evidence/SG-035-targets.json");
  const residuals = require("./approaches/adaptive-interpreter/evidence/projection-residuals.json");

  console.log("=== 1. SG-035/036 Open Residual Targets (192/0, 192/1, 384/0, 384/1) ===");
  for (const t of sg35Targets.targets) {
    const opts = t.n === 192
      ? { restarts: 10, flipsPerRestart: 50000, maxNodes: 8000 }
      : { restarts: 6, flipsPerRestart: 40000, maxConflicts: 25000, maxNodes: 1500, multiCenterPB: true, pbRadius: 12 };
    const res = resolveCNF(t.source, opts);
    const cdcl = res.routesTried.find(x => x.route === "cdcl-1uip-rup");
    const look = res.routesTried.find(x => x.route === "lookahead-horn-rup");
    console.log(
      `  ${t.n}/${t.j}: status=${res.status} verified=${res.verified} route=${res.route} (${res.ms}ms)` +
      (cdcl ? ` cdclConflicts=${cdcl.conflicts}` : "") +
      (look ? ` nodes=${look.nodes} failed=${look.failedHits} trimmedRup=${look.trimmedRup}` : "") +
      (res.verificationAudit ? ` watchedTicks=${res.verificationAudit.work}` : "") +
      (res.pbObstruction ? ` pbBounds=${JSON.stringify(res.pbObstruction.bounds)} margin=${res.pbObstruction.combinedMargin}` : "")
    );
  }

  console.log("\n=== 2. SG-020..034 Saved Residual Corpus (12 near-threshold CNFs: n=24,48,96) ===");
  let resResolved = 0;
  for (let i = 0; i < residuals.records.length; i++) {
    const s = residuals.records[i].source;
    const res = resolveCNF(s, { restarts: 8, flipsPerRestart: 30000, maxNodes: 8000 });
    if (res.status === "SAT" || res.status === "UNSAT") {
      if (!res.verified) throw Error(`Verification failed on residual ${i}`);
      resResolved++;
    }
    console.log(`  res[${i}] (n=${s.n}, m=${s.clauses.length}): ${res.status} via ${res.route} verified=${res.verified} (${res.ms}ms)`);
  }
  console.log(`  Resolved: ${resResolved}/${residuals.records.length}`);

  console.log("\n=== 3. Difficult Structured & Hybrid Controls ===");
  const controls = [];
  // (a) Complete XOR UNSAT
  controls.push({
    name: "xor-unsat-4",
    source: {
      kind: "cnf", n: 4,
      clauses: [
        [-1, -2, -3], [-1, 2, 3], [1, -2, 3], [1, 2, -3],
        [-1, -2, -4], [-1, 2, 4], [1, -2, 4], [1, 2, -4],
        [-3, -4], [3, 4]
      ]
    }
  });
  // (b) Hybrid Tseitin-Parity + Dense Nonlinear 3-CNF (n=120): exponential for pure CDCL/Lookahead, instant for partial-xor!
  {
    const n = 120, kXor = 60, clauses = [];
    // Chain x_1^x_2^x_3 = 0, x_3^x_4^x_5 = 0, ..., plus contradictory pair x_1^x_{59} = 1 (actually 3-var ring!)
    for (let i = 1; i <= kXor - 2; i += 2) {
      const a = i, b = i + 1, c = i + 2;
      clauses.push([-a, -b, -c], [-a, b, c], [a, -b, c], [a, b, -c]); // a^b^c = 0
    }
    // Contradict parity on (1, 59): if chain enforces x_1^x_59=0, assert x_1^x_59=1? Wait: chain of 29 steps gives x_1 ^ x_2 ^ x_4 ^ ... = x_59!
    // Simpler hidden UNSAT XOR core of 58 vars mixed with 60 nonlinear random 3-clauses on vars 61..120:
    const hClauses = [];
    // Cycle of 3-var XORs: x_1^x_2^x_3=0, x_2^x_3^x_4=0 => x_1=x_4; ... through x_58, plus x_1 != x_58
    for (let i = 1; i <= 56; i++) {
      const a = i, b = i + 1, c = i + 2;
      hClauses.push([-a, -b, -c], [-a, b, c], [a, -b, c], [a, b, -c]);
    }
    // Wait: x_1^x_2^x_3=0 & x_2^x_3^x_4=0 & ... & x_56^x_57^x_58=0 forces x_i = x_{i+3}; 55 mod 3 = 1 => x_1 = x_55, add x_1 ^ x_55 = 1!
    hClauses.push([-1, -55], [1, 55]); // x_1 ^ x_55 = 1 (unsat with x_1 = x_55)
    let rs = 9901;
    const rr = m => { rs = (Math.imul(rs, 1664525) + 1013904223) >>> 0; return (rs >>> 8) % m; };
    for (let j = 0; j < 250; j++) {
      const vs = new Set();
      while (vs.size < 3) vs.add(61 + rr(60));
      hClauses.push([...vs].map(v => (rr(2) ? v : -v)));
    }
    controls.push({ name: "hybrid-tseitin58-nonlinear250-n120", source: { kind: "cnf", n, clauses: hClauses } });
  }
  // (c) Concealed Horn UNSAT k=128 (n=257)
  {
    const k = 128, n = 2 * k + 1, cVar = n, clauses = [[-cVar]];
    for (let i = 0; i < k; i++) {
      const a = 2 * i + 1, b = 2 * i + 2;
      clauses.push([a, b, cVar], [-a, b, cVar], [a, -b, cVar], [-a, -b, cVar]);
    }
    controls.push({ name: "concealed-horn-k128-n257", source: { kind: "cnf", n, clauses } });
  }
  // (d) Scrambled & sign-flipped Pigeonhole 16 into 15 (3-CNF)
  {
    const k = 16;
    let n = k * (k + 1);
    const clauses = [];
    const v = (p, h) => p * k + h + 1;
    for (let p = 0; p <= k; p++) {
      const L = Array.from({ length: k }, (_, h) => v(p, h));
      let a = ++n;
      clauses.push([L[0], L[1], a]);
      for (let j = 2; j < k - 2; j++) { const b = ++n; clauses.push([-a, L[j], b]); a = b; }
      clauses.push([-a, L[k - 2], L[k - 1]]);
    }
    for (let h = 0; h < k; h++) for (let p = 0; p <= k; p++) for (let q = p + 1; q <= k; q++) clauses.push([-v(p, h), -v(q, h)]);
    let rs = 33337;
    const rr = m => { rs = (Math.imul(rs, 1664525) + 1013904223) >>> 0; return (rs >>> 8) % m; };
    const perm = Array.from({ length: n }, (_, i) => i + 1), sign = perm.map(() => (rr(2) ? 1 : -1));
    for (let i = perm.length - 1; i > 0; i--) { const j = rr(i + 1); [perm[i], perm[j]] = [perm[j], perm[i]]; }
    const scrambled = clauses.map(c => c.map(l => Math.sign(l) * sign[Math.abs(l) - 1] * perm[Math.abs(l) - 1]));
    for (let i = scrambled.length - 1; i > 0; i--) { const j = rr(i + 1); [scrambled[i], scrambled[j]] = [scrambled[j], scrambled[i]]; }
    controls.push({ name: `php-16-15-scrambled-n${n}`, source: { kind: "cnf", n, clauses: scrambled } });
  }

  for (const ctl of controls) {
    const res = resolveCNF(ctl.source);
    if (!res.verified) throw Error(`Control failed verification: ${ctl.name}`);
    console.log(`  ${ctl.name} (n=${ctl.source.n}, m=${ctl.source.clauses.length}): ${res.status} via ${res.route} verified=${res.verified} (${res.ms}ms)`);
  }

  // Anti-forgery check
  const s0 = sg35Targets.targets[0].source;
  if (watched.check(s0, [[1], []], 1000000)) throw Error("Tampered RUP proof accepted!");
  if (verifyPartialXorUnsat(controls[1].source, { status: "UNSAT", equations: [], dependency: "1" })) throw Error("Tampered partial-xor accepted!");
  console.log("\n=== 4. Anti-Forgery Checks: corrupted RUP and partial-XOR proofs cleanly rejected ===");
}

if (require.main === module) main();
module.exports = { resolveCNF, cdclResolve, lookaheadResolve, backwardRupTrim, diversifiedProbSAT, surveyPropagationProbSAT, extractPartialXor, verifyPartialXorUnsat };
