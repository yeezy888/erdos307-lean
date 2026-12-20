from verify_graph import check,parse
from math import prod
from pathlib import Path
from sys import argv
root=Path(__file__).resolve().parents[1]
ids=argv[1:] or ['78','84']
header="""import Graph19
/-! Generated from the explicit witnesses via src/graph_emit.py.
The sums below are after omitting the listed pairs. -/
namespace E307.Graph
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
"""
out=[header]
for idx in ids:
    (P,Q,F),=list(parse(root/"evidence"/f"graph_{idx}.txt"))
    n,m,k=check(P,Q,F)
    assert n==int(idx)
    out.append(f"""
def P{n} : List ℕ := {P}
def Q{n} : List ℕ := {Q}
def F{n} : List Pair := {F}

theorem cert{n} : Valid P{n} Q{n} F{n} {prod(P)} {prod(Q)} {len(P)} {m} {k} := by
  decide +kernel

theorem graph{n} : Conclusion P{n} Q{n} F{n} {len(P)} {m} {k} := verify cert{n}
#print axioms graph{n}
""")
out.append("end E307.Graph\n")
(root/"lean"/"Witness19.lean").write_text("".join(out))

