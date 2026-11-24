"""DGN-001: source-qualified native and imported Ground comparison."""
import json
import random
import subprocess
import sys
from itertools import product
from pathlib import Path
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "spectral_phase_navigation"))
from language_choice_sat import compile_language, verify_language_receipt
from direct_sat_compiler import source_digest


def oracle(clauses, n):
    return sum(all(any(bits[abs(lit)-1] == (lit > 0) for lit in clause)
                   for clause in clauses)
               for bits in product((False, True), repeat=n))


def cases():
    yield "empty-formula", 4, []
    yield "empty-clause", 4, [[]]
    yield "contradiction", 3, [[1], [-1]]
    parity = [[1,2,3], [1,-2,-3], [-1,2,-3], [-1,-2,3]]
    yield "parity", 4, parity
    yield "mixed", 4, parity + [[3,4]]
    rng = random.Random(24112026)
    for i in range(16):
        n = 3 + i % 5
        clauses = [[v if rng.randrange(2) else -v
                    for v in rng.sample(range(1,n+1), rng.randint(1,3))]
                   for _ in range(2*n+3)]
        yield "seeded-"+str(i), n, clauses


def campaign():
    rows = []
    for label, n, clauses in cases():
        count = oracle(clauses, n)
        for goal in ("decision", "count"):
            expected = str(count) if goal == "count" else ("SAT" if count else "UNSAT")
            t = perf_counter_ns()
            receipt = compile_language(clauses, n, goal=goal)
            p = perf_counter_ns()
            checked = verify_language_receipt(clauses, n, receipt)
            q = perf_counter_ns()
            assert checked == receipt["result"]
            assert checked == expected, (label, goal, "SPN", checked)
            payload = {"source":{"kind":"cnf","n":n,"clauses":clauses},"goal":goal}
            t2 = perf_counter_ns()
            response = subprocess.run(["node", str(HERE/"mixed_bridge.js")],
                input=json.dumps(payload), text=True, capture_output=True, check=True, timeout=30)
            process_ns = perf_counter_ns()-t2
            native = json.loads(response.stdout)
            assert native["result"] in (expected,"UNKNOWN"), (label,goal,native["result"])
            if native["result"] != "UNKNOWN":
                assert native["verified"]
            rows.append({"case":label,"n":n,"goal":goal,
                         "source_sha256":source_digest(clauses,n),
                         "oracle":expected,
                         "spn":{"result":checked,"language":receipt["language"],
                                "producer_ns_including_internal_check":p-t,
                                "external_check_ns":q-p,
                                "receipt_bytes":len(json.dumps(receipt).encode())},
                         "sg":{"result":native["result"],"verified":native["verified"],
                               "producer_ns_including_internal_check":int(native["produce_ns"]),
                               "external_check_ns":int(native["check_ns"]),
                               "process_roundtrip_ns":process_ns,
                               "receipt_bytes":len(json.dumps(native["receipt"]).encode())}})
    assert any(r["sg"]["verified"] for r in rows), "native route never qualified"
    return {"study":"DGN-001","rows":rows}


if __name__ == "__main__":
    print(json.dumps(campaign(), indent=2))
