"""Recreate either standalone source. No project-local imports remain."""
from pathlib import Path
from sys import argv
root=Path(__file__).resolve().parent
modules=['PrimeMass','Reference','Tables','Shape','Control','Barrier','Three',
         'FourShape','FourData','FourControl','Four','Pratt','Tail','TwoRoots',
         'PrattNodes','Core1471','Core1087','Reductions','Level61','Refine',
         'Next','HeightProduct','Height','Divisor','OrderGate','Candidate41']
def emit(name,mods,short=False):
    headers=[]
    bodies=[]
    for mod in mods:
        src=(root/'lean'/(mod+'.lean')).read_text()
        if short:
            if mod=='Reference':
                src="namespace E307\nopen Finset\n\ntheorem tail "+src.split('theorem tail ')[1]
            if mod=='PrimeMass':
                src=src[:src.index('theorem separated')]+src[src.index('theorem partsD'):]
            if mod=='Divisor':
                src=src[:src.index('theorem no_small_from_factorial')]+'end E307\n'
                src=src.replace('import Mathlib.Data.Nat.Factorial.Basic\n','')
            if mod=='Candidate41':
                src=src[:src.index('/- Independent second obstruction')]+src[src.index('end E307.Index41'):]
                src=src.replace('#print axioms E307.Index41.via_sieve','')
        lines=src.splitlines()
        for line in lines:
            if line.startswith('import Mathlib') and line not in headers:
                headers.append(line)
        bodies.append('\n'.join(l for l in lines if not l.startswith('import ')).strip())
    prefix="""/- Partial results for Erdős problem 307. Lean 4.31.0, mathlib v4.31.0.
   No external computation is relied on by the unconditional results.
   See README.md for precise statements and source credits. -/"""
    if short:
        prefix="""/- Excluding Yicheng Qiao's index-41 candidate for Erdős problem 307.
   Standalone proof. Lean 4.31.0 and mathlib v4.31.0.
   Data: https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12/computations/squarefree-halves
   Identification: E307.Index41.identify. Main proof: E307.Index41.no_reciprocal_partner.
   The 2221-digit subject need not be proved prime for the two necessary
   integer equalities to be incompatible. No primality test of R is used. -/"""
    result=prefix+'\n'+'\n'.join(headers)+'\n\n'+'\n\n'.join(bodies)+'\n'
    path=root/(name+'.lean')
    if '--check' in argv:
        assert result==path.read_text(),path
    else:
        path.write_text(result)
emit('Erdos307',modules)
emit('Index41',['PrimeMass','Reference','Pratt','Divisor','OrderGate','Candidate41'],True)
