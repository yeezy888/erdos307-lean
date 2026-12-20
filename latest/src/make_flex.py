"""Emit flex.cpp from the exact source of the earlier fixed-cut program.
The sole mathematical change is the use of possibly overlapping rank windows.
"""
from pathlib import Path
src=Path(__file__).resolve().parent
t=(src/'adjoin.cpp').read_text().split('int main(')[0]
for a,b in [
 ('int fixedKey;', 'int fixedKey,upper=0;'),
 ('    tested++;','    if(t[0]<128 && (mask>>t[0]))return;\n    tested++;'),
 ('i<a?list[i]<b:', 'i<a?list[i]<upper:'),
 ('keys=min({keys,b-1,28});', 'if(!fixedKey&&keys<=21)keys=min(keys+4,23);\n    keys=min({keys,b-1,28});'),
 ('walkL<true>(b,a,','walkL<true>(upper,a,'),
 ('walkL<false>(b,a,','walkL<false>(upper,a,'),
 ('auto [nl,nr]=counts(cap);','U nl=countL(upper,a,left,cap),nr=countR(b,r,right,cap);'),
 ('U x=countL(b,a,u,cap);','U x=countL(upper,a,u,cap);'),
 ('{50,35,65,20,80,10,90,5,95}', '{50,35,65,20,80,10,90,5,95,25,75,15,85,30,70,40,60,45,55}'),
]:
    assert t.count(a)==1,(a,t.count(a))
    t=t.replace(a,b)
t+=(src/'flex_main.inc').read_text()
(src/'flex.cpp').write_text(t)

