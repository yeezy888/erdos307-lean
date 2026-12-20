"""Emit a closed Lean theorem on the actual output supports. No enumerator trust in this theorem."""
from pathlib import Path
from verify import parse,check
import math,argparse,csv
base=Path(__file__).resolve().parent.parent
parser=argparse.ArgumentParser()
parser.add_argument('bound',type=int)
parser.add_argument('--limit',type=int)
args=parser.parse_args()
y=args.bound
with (base/'evidence'/f'witness{y}.csv').open() as f:
    ls=[tuple(map(int,s['primes'].split())) for s in csv.DictReader(f)]
assert len(ls)==len(set(ls))
if args.limit:ls=ls[:args.limit]
dest=base/'lean'/('Trial19.lean' if args.limit else f'Leaves{y}.lean')
with dest.open('w') as f:
    print('''import Terminal19
/-! This generated file certifies only the supports in this explicit list. -/
namespace E307.Dec19.Leaves
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000''',file=f)
    name=f'list{y}'
    values=[]
    for i,s in enumerate(ls):
        assert check(s)=='minus_not_square'
        a=math.prod(s)
        m=sum(a//p for p in s)-2*a
        values.append(f'([{",".join(map(str,s))}],{math.isqrt(m)})')
    print(f'def {name} : List (List ℕ × ℕ) := [\\n  '.replace('\\n','\n')+',\n  '.join(values)+']\n',file=f)
    print(f'''theorem {name}_checked : {name}.all valid = true := by decide +kernel
theorem excluded{y} {{A B : Bag}} (ha : Primes A) (hb : Primes B)
    (hAB : ∃ z ∈ {name}, z.1.toFinset = A ∪ B) : mass A * mass B ≠ 1 :=
  certified_list {name} {name}_checked ha hb hAB

#print axioms excluded{y}
end E307.Dec19.Leaves''',file=f)
print(dest.name,len(ls),'supports')
