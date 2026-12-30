// Extended-Resolution Tseitin-XOR & RUP -> Standard LRAT Exporter + Independent Verifier.
// Bridges P-NP adaptive-interpreter (`affine_logic.js`, `logic_closure.js`, `conflict_ground.js`)
// directly to standard LRAT proofs accepted by VL-64 `micro_proof.py` and VL-Math Lean 4 `checkLRAT`.
"use strict";

function makeLratExport() {
  const norm = (c) => {
    const out = [];
    const seen = new Set();
    for (const raw of c) {
      if (!Number.isInteger(raw) || raw === 0) throw Error("invalid literal");
      if (seen.has(-raw)) return null;
      if (!seen.has(raw)) {
        seen.add(raw);
        out.push(raw);
      }
    }
    return out;
  };

  function toDimacs(s) {
    const lines = [`p cnf ${s.n} ${s.clauses.length}`];
    for (const c of s.clauses) {
      lines.push(c.length ? `${c.join(" ")} 0` : "0");
    }
    return lines.join("\n") + "\n";
  }

  // Independent fail-closed LRAT verifier (RUP + RAT + Deletion)
  function verifyLrat(s, lratText) {
    try {
      const db = new Map();
      for (let i = 0; i < s.clauses.length; i++) {
        const nc = norm(s.clauses[i]);
        if (nc !== null) db.set(i + 1, nc);
      }
      let maxId = s.clauses.length;
      let maxVar = s.n;
      const steps = [];
      for (const rawLine of lratText.split(/\r?\n/)) {
        const toks = rawLine.trim().split(/\s+/).filter(Boolean);
        if (!toks.length || toks[0] === "c") continue;
        if (toks[toks.length - 1] !== "0") return { verified: false, reason: "missing_zero" };
        const sid = Number(toks[0]);
        if (!Number.isInteger(sid) || sid <= 0 || toks.length < 3) return { verified: false, reason: "bad_header" };
        if (toks[1] === "d") {
          const ds = toks.slice(2, -1).map(Number);
          if (ds.some((x) => !Number.isInteger(x) || x <= 0)) return { verified: false, reason: "bad_delete" };
          steps.push({ kind: "d", sid, lits: ds, hints: [] });
          continue;
        }
        const nums = toks.slice(1).map(Number);
        if (nums.some((x) => !Number.isInteger(x))) return { verified: false, reason: "bad_int" };
        const z = nums.indexOf(0);
        if (z < 0 || nums.indexOf(0, z + 1) !== nums.length - 1) return { verified: false, reason: "expected_two_zeros" };
        const lits = nums.slice(0, z);
        const hints = nums.slice(z + 1, -1);
        for (const x of lits) maxVar = Math.max(maxVar, Math.abs(x));
        steps.push({ kind: "a", sid, lits, hints });
      }

      const val = new Int8Array(2 * maxVar + 1);
      const idxOf = (l) => (l > 0 ? l : maxVar - l);
      const assign = (trail, l) => {
        val[idxOf(l)] = 1;
        val[idxOf(-l)] = -1;
        trail.push(l);
      };
      const undo = (trail) => {
        for (const l of trail) {
          val[idxOf(l)] = 0;
          val[idxOf(-l)] = 0;
        }
      };
      const prop = (hints, trail, wantConflict) => {
        for (let i = 0; i < hints.length; i++) {
          const cl = db.get(hints[i]);
          if (!cl) return false;
          let u = 0;
          for (const x of cl) {
            const v = val[idxOf(x)];
            if (v === 1) return false;
            if (v === 0) {
              if (u !== 0) return false;
              u = x;
            }
          }
          if (u === 0) return wantConflict && i === hints.length - 1;
          assign(trail, u);
        }
        return !wantConflict;
      };

      let derivedEmpty = false;
      let rupSteps = 0;
      let ratSteps = 0;
      let deletions = 0;
      for (const st of steps) {
        if (st.kind === "d") {
          for (const id of st.lits) {
            db.delete(id);
            deletions++;
          }
          continue;
        }
        if (st.sid <= maxId) return { verified: false, reason: "non_monotonic_id" };
        maxId = st.sid;
        const nc = norm(st.lits);
        if (nc === null) {
          if (st.hints.length) return { verified: false, reason: "taut_with_hints" };
          continue;
        }
        const trail = [];
        for (const x of nc) assign(trail, -x);
        const negPos = st.hints.findIndex((h) => h < 0);
        const np = negPos < 0 ? st.hints.length : negPos;
        if (np === st.hints.length && st.hints.length > 0) {
          rupSteps++;
          if (!prop(st.hints, trail, true)) {
            undo(trail);
            return { verified: false, reason: `rup_fail:${st.sid}` };
          }
        } else {
          ratSteps++;
          if (!nc.length) {
            undo(trail);
            return { verified: false, reason: "empty_rat" };
          }
          const pv = nc[0];
          if (!prop(st.hints.slice(0, np), trail, false)) {
            undo(trail);
            return { verified: false, reason: `rat_p1_fail:${st.sid}` };
          }
          const groups = new Map();
          let cur = null;
          for (let k = np; k < st.hints.length; k++) {
            const h = st.hints[k];
            if (h < 0) {
              cur = -h;
              if (groups.has(cur)) {
                undo(trail);
                return { verified: false, reason: "dup_rat_ref" };
              }
              groups.set(cur, []);
            } else {
              if (cur === null) {
                undo(trail);
                return { verified: false, reason: "orphan_rat_hint" };
              }
              groups.get(cur).push(h);
            }
          }
          for (const [rid, rcl] of db.entries()) {
            if (!rcl.includes(-pv)) continue;
            const sh = groups.get(rid);
            groups.delete(rid);
            if (rcl.some((q) => q !== -pv && val[idxOf(q)] === 1)) {
              if (sh && sh.length) {
                undo(trail);
                return { verified: false, reason: "blk_has_hints" };
              }
              continue;
            }
            if (!sh) {
              undo(trail);
              return { verified: false, reason: `missing_rat:${st.sid}:${rid}` };
            }
            const sub = [];
            for (const q of rcl) {
              if (q !== -pv && val[idxOf(q)] === 0) assign(sub, -q);
            }
            const ok = prop(sh, sub, true);
            undo(sub);
            if (!ok) {
              undo(trail);
              return { verified: false, reason: `rat_res_fail:${st.sid}:${rid}` };
            }
          }
          if (groups.size > 0) {
            undo(trail);
            return { verified: false, reason: "unused_rat_hints" };
          }
        }
        undo(trail);
        db.set(st.sid, nc);
        if (nc.length === 0) derivedEmpty = true;
      }
      return { verified: derivedEmpty, rupSteps, ratSteps, deletions, reason: derivedEmpty ? null : "no_empty" };
    } catch (e) {
      return { verified: false, reason: String(e.message || e) };
    }
  }

  // Convert a conflict_ground RUP clause sequence (learned[]) into explicit-hint LRAT!
  function rupClausesToLrat(s, learnedClauses) {
    const db = new Map();
    for (let i = 0; i < s.clauses.length; i++) {
      const nc = norm(s.clauses[i]);
      if (nc !== null) db.set(i + 1, nc);
    }
    let nextId = s.clauses.length + 1;
    const lines = [];
    for (const raw of learnedClauses) {
      const nc = norm(raw);
      if (nc === null) continue;
      const assign = new Map();
      const reason = new Map();
      const order = [];
      for (const l of nc) assign.set(Math.abs(l), l < 0);
      let confl = null;
      let changed = true;
      while (changed && confl === null) {
        changed = false;
        for (const [cid, cl] of db.entries()) {
          let sat = false;
          let undef = 0;
          let u = 0;
          for (const l of cl) {
            const v = Math.abs(l);
            if (assign.has(v)) {
              if (assign.get(v) === (l > 0)) {
                sat = true;
                break;
              }
            } else {
              undef++;
              u = l;
              if (undef > 1) break;
            }
          }
          if (sat) continue;
          if (undef === 0) {
            confl = cid;
            break;
          }
          if (undef === 1) {
            assign.set(Math.abs(u), u > 0);
            reason.set(Math.abs(u), cid);
            order.push(Math.abs(u));
            changed = true;
          }
        }
      }
      if (confl === null) throw Error("RUP clause failed hint extraction");
      const needed = new Set();
      const stack = [confl];
      const seen = new Set([confl]);
      while (stack.length) {
        const cid = stack.pop();
        for (const l of db.get(cid)) {
          const v = Math.abs(l);
          if (reason.has(v) && !needed.has(v)) {
            needed.add(v);
            const rcid = reason.get(v);
            if (!seen.has(rcid)) {
              seen.add(rcid);
              stack.push(rcid);
            }
          }
        }
      }
      const hints = order.filter((v) => needed.has(v)).map((v) => reason.get(v));
      hints.push(confl);
      const cid = nextId++;
      db.set(cid, nc);
      const lp = nc.length ? ` ${nc.join(" ")}` : "";
      lines.push(`${cid}${lp} 0 ${hints.join(" ")} 0`);
      if (!nc.length) break;
    }
    return lines.join("\n") + "\n";
  }

  // Convert an affine_logic.js GF(2) UNSAT proof into Extended-Resolution Tseitin-XOR LRAT!
  function affineProofToTseitinLrat(s, affineResult) {
    if (!affineResult || affineResult.status !== "proved-unsat") {
      throw Error("affineResult must be proved-unsat");
    }
    // Collect leaf `local` equations used in the contradiction DAG
    const eqs = [];
    for (const node of affineResult.proof) {
      if (node.op === "local") {
        const row = BigInt(node.row);
        const rhs = Number(row & 1n);
        const supp = [];
        for (const v of node.scope) {
          if ((row >> BigInt(v)) & 1n) supp.push(v);
        }
        const cids = node.clauses.map((i) => i + 1);
        eqs.push({ supp, rhs, cids });
      }
    }
    // Extract minimal XOR contradiction subset via GF(2) elimination
    const pivots = new Map();
    let conflict = null;
    for (let i = 0; i < eqs.length; i++) {
      let mask = 0n;
      for (const v of eqs[i].supp) mask ^= 1n << BigInt(v - 1);
      let rhs = eqs[i].rhs;
      let trace = 1n << BigInt(i);
      while (mask !== 0n) {
        const p = mask.toString(2).length - 1;
        if (pivots.has(p)) {
          const pv = pivots.get(p);
          mask ^= pv.mask;
          rhs ^= pv.rhs;
          trace ^= pv.trace;
        } else {
          pivots.set(p, { mask, rhs, trace });
          break;
        }
      }
      if (mask === 0n && rhs === 1) {
        conflict = [];
        for (let j = 0; j < eqs.length; j++) {
          if ((trace >> BigInt(j)) & 1n) conflict.push(eqs[j]);
        }
        break;
      }
    }
    if (!conflict) throw Error("No GF(2) contradiction in affine proof leaves");

    const db = new Map();
    for (let i = 0; i < s.clauses.length; i++) {
      const nc = norm(s.clauses[i]);
      if (nc !== null) db.set(i + 1, nc);
    }
    let nextId = s.clauses.length + 1;
    let lastAddId = s.clauses.length;
    let extVar = s.n;
    const lines = [];
    let rupCount = 0;
    let ratCount = 0;
    let delCount = 0;

    const freshVar = () => ++extVar;
    const emitRat = (cl) => {
      const nc = norm(cl);
      const cid = nextId++;
      lastAddId = cid;
      db.set(cid, nc);
      ratCount++;
      lines.push(`${cid} ${nc.join(" ")} 0 0`);
      return cid;
    };
    const findRup = (cl, cands) => {
      const nc = norm(cl);
      if (nc === null) return null;
      const assign = new Map();
      const reason = new Map();
      const order = [];
      for (const l of nc) assign.set(Math.abs(l), l < 0);
      const active = [...new Set(cands)].filter((id) => db.has(id));
      let confl = null;
      let changed = true;
      while (changed && confl === null) {
        changed = false;
        for (const cid of active) {
          const c = db.get(cid);
          let sat = false;
          let undef = 0;
          let u = 0;
          for (const l of c) {
            const v = Math.abs(l);
            if (assign.has(v)) {
              if (assign.get(v) === (l > 0)) {
                sat = true;
                break;
              }
            } else {
              undef++;
              u = l;
              if (undef > 1) break;
            }
          }
          if (sat) continue;
          if (undef === 0) {
            confl = cid;
            break;
          }
          if (undef === 1) {
            assign.set(Math.abs(u), u > 0);
            reason.set(Math.abs(u), cid);
            order.push(Math.abs(u));
            changed = true;
          }
        }
      }
      if (confl === null) return null;
      const needed = new Set();
      const stack = [confl];
      const seen = new Set([confl]);
      while (stack.length) {
        const cid = stack.pop();
        for (const l of db.get(cid)) {
          const v = Math.abs(l);
          if (reason.has(v) && !needed.has(v)) {
            needed.add(v);
            const rcid = reason.get(v);
            if (!seen.has(rcid)) {
              seen.add(rcid);
              stack.push(rcid);
            }
          }
        }
      }
      const hints = order.filter((v) => needed.has(v)).map((v) => reason.get(v));
      hints.push(confl);
      return hints;
    };
    const emitRup = (cl, cands) => {
      const hints = findRup(cl, cands);
      if (!hints) throw Error(`RUP failed for [${cl.join(",")}]`);
      const nc = norm(cl);
      const cid = nextId++;
      lastAddId = cid;
      db.set(cid, nc);
      rupCount++;
      const lp = nc.length ? ` ${nc.join(" ")}` : "";
      lines.push(`${cid}${lp} 0 ${hints.join(" ")} 0`);
      return cid;
    };
    const emitDel = (ids) => {
      const pres = [...new Set(ids)].filter((id) => db.has(id));
      if (!pres.length) return;
      for (const id of pres) db.delete(id);
      delCount += pres.length;
      lines.push(`${Math.max(1, lastAddId)} d ${pres.join(" ")} 0`);
    };
    const defXor = (a, b) => {
      const z = freshVar();
      return { z, cids: [emitRat([-z, a, b]), emitRat([-z, -a, -b]), emitRat([z, -a, b]), emitRat([z, a, -b])] };
    };

    const z0 = freshVar();
    const cidZ0 = emitRat([-z0]);
    const chain = [];
    let topZ = z0;
    let topVal = 0;
    let topUnitCid = cidZ0;

    const swapAdj = (i) => {
      const sVar = i === 0 ? z0 : chain[i - 1].z;
      const { v: a, z: p, cids: gp } = chain[i];
      const { v: b, z: q, cids: gq } = chain[i + 1];
      const pNew = defXor(sVar, b);
      const pool = [...pNew.cids, ...gp, ...gq];
      const gqNew = [];
      for (const tc of [[-q, pNew.z, a], [-q, -pNew.z, -a], [q, -pNew.z, a], [q, pNew.z, -a]]) {
        const h = emitRup([...tc, sVar], pool);
        const t = emitRup(tc, [h, ...pool]);
        emitDel([h]);
        gqNew.push(t);
      }
      emitDel([...gp, ...gq]);
      chain[i] = { v: b, z: pNew.z, cids: pNew.cids };
      chain[i + 1] = { v: a, z: q, cids: gqNew };
    };

    const cancelAdj = (i) => {
      const sVar = i === 0 ? z0 : chain[i - 1].z;
      const { v: a, cids: gp } = chain[i];
      const { z: q, cids: gq } = chain[i + 1];
      const pool = [...gp, ...gq];
      const eq = [];
      for (const tc of [[q, -sVar], [-q, sVar]]) {
        const h = emitRup([...tc, a], pool);
        const t = emitRup(tc, [h, ...pool]);
        emitDel([h]);
        eq.push(t);
      }
      if (i + 1 === chain.length - 1) {
        const want = topVal === 1 ? sVar : -sVar;
        const newU = sVar === z0 && topVal === 0 ? cidZ0 : emitRup([want], [topUnitCid, ...eq]);
        const del = [...gp, ...gq, ...eq];
        if (topUnitCid !== cidZ0) del.push(topUnitCid);
        emitDel(del);
        chain.splice(i, 2);
        topZ = sVar;
        topUnitCid = newU;
      } else {
        const { v: cVar, z: r, cids: gr } = chain[i + 2];
        const sp = [...gr, ...eq];
        const grNew = [
          emitRup([-r, sVar, cVar], sp),
          emitRup([-r, -sVar, -cVar], sp),
          emitRup([r, -sVar, cVar], sp),
          emitRup([r, sVar, -cVar], sp),
        ];
        emitDel([...gp, ...gq, ...gr, ...eq]);
        chain[i + 2] = { v: cVar, z: r, cids: grNew };
        chain.splice(i, 2);
      }
    };

    for (const eq of conflict) {
      const oldU = topUnitCid;
      const newGateCids = [];
      for (const v of eq.supp) {
        const prev = chain.length ? chain[chain.length - 1].z : z0;
        const g = defXor(prev, v);
        chain.push({ v, z: g.z, cids: g.cids });
        newGateCids.push(...g.cids);
      }
      const newTopZ = chain.length ? chain[chain.length - 1].z : z0;
      const newTopVal = topVal ^ (eq.rhs & 1);
      const target = newTopVal === 1 ? newTopZ : -newTopZ;
      const pool = [oldU, ...newGateCids, ...eq.cids];
      const prove = (prefix, idx) => {
        const cl = [target, ...prefix];
        if (findRup(cl, pool)) return emitRup(cl, pool);
        const v = eq.supp[idx];
        const c1 = prove([...prefix, v], idx + 1);
        const c2 = prove([...prefix, -v], idx + 1);
        const m = emitRup(cl, [c1, c2]);
        emitDel([c1, c2]);
        return m;
      };
      const newU = prove([], 0);
      if (oldU !== cidZ0) emitDel([oldU]);
      topZ = newTopZ;
      topVal = newTopVal;
      topUnitCid = newU;

      while (true) {
        const seen = new Map();
        let best = null;
        for (let idx = 0; idx < chain.length; idx++) {
          const v = chain[idx].v;
          if (seen.has(v)) {
            const p = [seen.get(v), idx];
            if (!best || p[1] - p[0] < best[1] - best[0]) best = p;
          }
          seen.set(v, idx);
        }
        if (!best) break;
        let [i1, i2] = best;
        while (i2 > i1 + 1) {
          swapAdj(i2 - 1);
          i2--;
        }
        cancelAdj(i1);
      }
    }

    emitRup([], [cidZ0, topUnitCid]);
    const lratText = lines.join("\n") + "\n";
    return { lratText, rupSteps: rupCount, ratSteps: ratCount, deletions: delCount, extVars: extVar - s.n };
  }

  return { toDimacs, verifyLrat, rupClausesToLrat, affineProofToTseitinLrat };
}

module.exports = makeLratExport();
