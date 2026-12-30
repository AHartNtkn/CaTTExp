import sys
# to_lean.py CERT.txt Name: writes NameData.lean and NameK.lean
name=sys.argv[2]
L=open(sys.argv[1]).read().split('\n')
N,QN,g,t,qg=L[0].split(); A,qA=L[1].split(),L[2].split(); p=3; S=[]
TR=bytes.maketrans(bytes(range(93,125))+bytes(range(48,80)),b'0123456789abcdefghijklmnopqrstuv'*2)
import re
for _ in range(4):
    n=int(L[p]); s=''.join(L[p+1:p+1+n]); p+=1+n
    ns=[int(m.translate(TR),32) for m in re.findall(rb'[\x5d-\x7c]*[0-O]',s.encode())]
    S.append([sum(x<<(24*k) for k,x in enumerate(ns[i:i+32])) for i in range(0,len(ns),32)])
ty=lambda v:'(pTy [%s]).1'%', '.join(v)
def defs(nm,l):
    # pieces of 500 numerals, so that no single list literal is deep
    ps=[l[i:i+500] for i in range(0,len(l),500)]
    o=''.join(f'def {nm}{k} : List Nat → List Nat := fun r => '+' :: '.join(['0x%x'%x for x in q]+['r'])+'\n' for k,q in enumerate(ps))
    return o+f'def {nm} : List Nat := '+''.join(f'{nm}{k} (' for k in range(len(ps)))+'[]'+')'*len(ps)+'\n'
args=f'{QN} qs {g} {t} ({ty(A)}) {qg} ({ty(qA)})'
open(f'{name}Data.lean','w').write('import CaTT.Decode\nset_option maxRecDepth 100000\nnamespace CaTT.%s\n'%name+''.join(map(defs,('its','js','fs','qs'),S))+'end CaTT.%s\n'%name)
hd=f'import CaTT.DagSound\nimport {name}Data\nset_option maxRecDepth 1000000\nnamespace CaTT.{name}\n'
q=f'(qtab {QN} (fillT pItem {QN} 0 (nums qs) .lf))'
open(f'{name}K.lean','w').write(hd+f'''theorem accepted : runK {N} its js fs {args} = true := by decide +kernel
theorem answer : ∃ w, WfTm noConst Side (tctx {q} {qg}) w (tty {q} ({ty(qA)})) := ⟨_, certOK_sound accepted⟩
end CaTT.{name}
#print axioms CaTT.{name}.answer
''')
