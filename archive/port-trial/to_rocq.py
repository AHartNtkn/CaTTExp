import sys; from conv import *
data,qt,out,name=sys.argv[1:5]
R,J,F,Q,g,n,A,qg,qA=load(open(data).read(),open(qt).read())
N,i,j,f,QN,q=streams(R,J,F,Q)
print(N,'items',sum(map(len,J.values())),'claims',len(i),len(j),len(f),'numbers')
def strl(nm,ns):
    cs=[];cur=[];l=0
    for x in ns:
        e=enc(x)
        if l+len(e)>1048000: cs.append(''.join(cur));cur=[];l=0
        cur.append(e);l+=len(e)
    cs.append(''.join(cur))
    return 'Definition %s : list string := [%s]%%pstring.\n'%(nm,'; '.join('"%s"'%c for c in cs))
L=lambda v:'['+'; '.join('%d'%x for x in v)+']'
open(out+'/%sData.v'%name,'w').write('From Stdlib Require Import Uint63 PrimString List.\nImport ListNotations.\nOpen Scope uint63_scope.\n'
 +strl('its',i)+strl('js',j)+strl('fs',f)+strl('qs',q))
for how in ('vm','native'):
  open(out+'/%s_%s.v'%(name,how),'w').write(f'''From Stdlib Require Import Uint63 List.
From CaTT Require Import Syntax Typing Dag Decode DagSound {name}Data.
Import ListNotations.
Open Scope uint63_scope.
Lemma accepted : runCertQ {N} its js fs {QN} qs {g} {n} {L(A)} {qg} {L(qA)} = true.
Proof. {how}_cast_no_check (eq_refl true). Time Qed.
Theorem answer : exists w, wftm (tctx (qtable_ {QN} qs) {qg}) w (tty (qtable_ {QN} qs) (rty_ {L(qA)})).
Proof. exact (certifiedQ _ _ _ _ _ _ _ _ _ _ _ accepted). Qed.
''')
