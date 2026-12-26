import math
from pathlib import Path
from lean_header import module_header
root=Path(__file__).resolve().parents[1]; f=root/"Arratia/WheelTest.lean"
s=module_header("Arratia.Wheel")+"""

namespace Arratia.Wheel
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

"""
c=0
for n in range(0,510510,4096):
 d=c+sum(math.gcd(510510,i)==1 for i in range(n+1,min(n+4096,510510)+1))
 s+=f'theorem batch{n} : run {min(510510-n,4096)} {n} {c} {d} = true := by decide +kernel\n'
 c=d
f.write_text(s+'\nend Arratia.Wheel\n', encoding="utf-8", newline="\n")
def join(a):
 if len(a)==1:return f'(correct batch{a[0]})'
 k=len(a)//2
 return f'(combine\n   {join(a[:k])}\n   {join(a[k:])})'
header = module_header("Arratia.WheelTest", "Arratia.WheelProof")
(root/"Arratia/WheelFull.lean").write_text(header+'''

namespace Arratia.Wheel

theorem full : Checked 0 510510 0 92160 :=
  '''+join(list(range(0,510510,4096)))+'''

theorem all_real (y : ℝ) (hy : 0 ≤ y) : |SmallTail.error 19 y| ≤ 6 :=
  seed full y hy

end Arratia.Wheel
''', encoding="utf-8", newline="\n")
