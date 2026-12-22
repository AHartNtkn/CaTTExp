(* Pasting.agda, TypingWith.agda, Typing.agda *)
From Stdlib Require Import NArith List Bool Lia.
From CaTT Require Import Syntax.
Import ListNotations.
Open Scope N_scope.

Section Typing.
Context (S : Sig) (side : ctx S -> ty S -> tm S -> tm S -> bool).

Inductive psx : ctx S -> N -> ty S -> Prop :=
| pss : psx (ext emp star) 0 star
| pse G x A : psx G x A ->
    psx (ext (ext G A) (arr A (var x) (var (len G)))) (N.succ (len G)) (arr A (var x) (var (len G)))
| psd G f A x y : psx G f (arr A (var x) (var y)) -> psx G y A.
Definition ps G := exists x, psx G x star.

Inductive wfctx : ctx S -> Prop :=
| wf_emp : wfctx emp
| wf_ext G A : wfctx G -> wfty G A -> wfctx (ext G A)
with wfty : ctx S -> ty S -> Prop :=
| wf_star G : wfctx G -> wfty G star
| wf_arr G A t u : wftm G t A -> wftm G u A -> wfty G (arr A t u)
with wftm : ctx S -> tm S -> ty S -> Prop :=
| wf_var G i A : wfctx G -> lookup G i = Some A -> wftm G (var i) A
| wf_coh G D A t u s : ps D -> wfctx D -> wfty D (arr A t u) -> side D A t u = true ->
    wfsub G s D -> wftm G (coh D (arr A t u) s) (sbty (arr A t u) s)
| wf_cst G k : wfctx G -> kvalid S k = true -> wftm G (cst k) (kty S k)
with wfsub : ctx S -> sub S -> ctx S -> Prop :=
| wf_snil G : wfctx G -> wfsub G snil emp
| wf_scons G s D t A : wfsub G s D -> wftm G t (sbty A s) -> wfsub G (scons s t) (ext D A).

Scheme wfctx_mi := Minimality for wfctx Sort Prop
with wfty_mi := Minimality for wfty Sort Prop
with wftm_mi := Minimality for wftm Sort Prop
with wfsub_mi := Minimality for wfsub Sort Prop.
Combined Scheme wf_mi from wfctx_mi, wfty_mi, wftm_mi, wfsub_mi.
End Typing.

(* The side condition of plain CaTT. *)
Definition elem (x : N) l := existsb (N.eqb x) l.
Definition subl (l r : list N) := forallb (fun x => elem x r) l.
Definition seteq l r := subl l r && subl r l.
Section Catt.
Context {K : Type}.
Definition fvtt (t : tm K) (A : ty K) : list N := fvtm t ++ fvty A.
Definition cattSide (G : ctx K) (A : ty K) (t u : tm K) : bool :=
  (seteq (fvtt t A) (vars G) && seteq (fvtt u A) (vars G))
  || (seteq (fvtt t A) (bdm G) && seteq (fvtt u A) (bdp G)).
End Catt.
