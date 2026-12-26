#!/usr/bin/env python3
"""Create endpoint counts for replay by the Lean kernel.

This optional generator uses NumPy only for convenience. Lean computes all
sieve masks, verifies the proposed endpoint digits and checks each interval.
"""
import math
import sys
from pathlib import Path
import numpy as np
from lean_header import module_header

root=Path(__file__).resolve().parents[1]/'Arratia'
def emit(name,k,start,stop,pack=4,perfile=16):
    length=32768
    live=np.ones(stop*length,dtype=np.bool_)
    accum=[0]*(stop+1)
    j=0
    for p in range(2,k+2):
        if any(p%d==0 for d in range(2,math.isqrt(p)+1)): continue
        c=live.reshape((-1,length)).sum(axis=1).cumsum()
        for i,w in enumerate(c,1):
            accum[i]+=int(w)<<(32*j)
        j+=1
        live[p-1::p]=False
    # Each leaf has explicit incoming and outgoing counts. Equal numbers
    # are shared by name between adjacent statements.
    decl=[module_header('Arratia.Stripes'),'',f'namespace Arratia.Stripes.{name}','',
          f'def width : ℕ := {k}','']
    for i in range(start,stop+1,pack):
        decl.append(f'def c{i} : ℕ := {hex(accum[i])}')
    decl+=['',f'end Arratia.Stripes.{name}']
    (root/f'{name}Counts.lean').write_text('\n'.join(decl)+'\n', encoding="utf-8", newline="\n")
    names=[]
    for j0 in range(start,stop,pack*perfile):
        nm=f'{name}Part{len(names)+1:02}'
        names.append(nm)
        out=[module_header(f'Arratia.{name}Counts'),'',f'namespace Arratia.Stripes.{name}','','set_option maxRecDepth 30000','set_option maxHeartbeats 16000000','']
        for i in range(j0,min(stop,j0+pack*perfile),pack):
            nums=',\n    '.join(hex(t) for t in accum[i+1:i+pack])
            out+= [f'def rows{i} : List ℕ := [\n    {nums},\n    c{i+pack}]',
                   f'theorem tested{i} : batch width {1+i*length} c{i} rows{i} = true := by decide +kernel','']
        out+= [f'end Arratia.Stripes.{name}']
        (root/f'{nm}.lean').write_text('\n'.join(out)+'\n', encoding="utf-8", newline="\n")
    imports = module_header(*(f'Arratia.{nm}' for nm in names), declarations=False)
    (root/f'{name}Tests.lean').write_text(imports+'\n', encoding="utf-8", newline="\n")
    if not (root/'StripesProof.lean').exists():
        print(name,k, start, stop, f"last count = {c[-1]}")
    def join(i,j):
        if j-i==pack: return f'(checked (r:={1+j*length}) (d:=c{j}) tested{i} rfl rfl)'
        m=i+pack*((j-i)//(2*pack))
        return f'(combine\n    {join(i,m)}\n    {join(m,j)})'
    out=[module_header('Arratia.StripesProof',f'Arratia.{name}Tests'),'',f'namespace Arratia.Stripes.{name}','','set_option maxRecDepth 30000','set_option maxHeartbeats 16000000','',
         f'theorem segment : Segment width {1+start*length} {1+stop*length} c{start} c{stop} :=', '  '+join(start,stop),'',f'end Arratia.Stripes.{name}']
    (root/f'{name}Range.lean').write_text('\n'.join(out)+'\n', encoding="utf-8", newline="\n")

if __name__=='__main__':
    for name,k,a,b in [('Broad',2160,0,192),('Band',1600,192,256),
                       ('Above',1200,256,512),('Far',600,512,1024)]:
        if len(sys.argv)==1 or name in sys.argv[1:]:
            emit(name,k,a,b)
