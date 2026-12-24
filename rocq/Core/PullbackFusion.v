(* Typing and projection calculations for composing a map with a
   pullback lift. The final entry of the context uses the displayed
   cone path, before its translation to the raw morphism context. *)
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).

Definition fusion_context : Ctx K := ctx_of PullLiftLoops.Ms.
Local Definition pullback := pull st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition lift i l r c :=
  pair_ st (v 0) (v 1) (v 2) (v 3) (v 4) (v i) (v l) (v r) (v c).
Definition fusion_type :=
  eqv (hom (v 5) pullback)
    (comp (v 5) (v 9) (v 13) pullback (lift 9 10 11 12)) (lift 5 6 7 8).

Theorem fusion_ok : ok_tm K bare_kernel fusion_context PullLiftLoops.PFs fusion_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Definition solved := sub_extend (ids 16) PullLiftLoops.FKK.
Local Lemma solved_ok : ok_sub K bare_kernel fusion_context solved (ctx_of PullLifts.Mg).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Definition fusion_projection (test : bool) :=
  subst_tm (if test then PullLifts.PAd else PullLifts.PAt) solved.
Definition fusion_projection_type (test : bool) :=
  let leg := if test then 7 else 6 in
  let triangle := if test then PullLifts.UX else PullLifts.UE in
  subst_ty (PullLifts.pat_ty leg triangle) solved.
Theorem fusion_projection_ok test :
  ok_tm K bare_kernel fusion_context (fusion_projection test) (fusion_projection_type test).
Proof.
  destruct test.
  - exact (tm_subst K bare_kernel _ _ _ solved_ok eq_refl _ _ (snd PullLifts.pull_fuse_at)).
  - exact (tm_subst K bare_kernel _ _ _ solved_ok eq_refl _ _ (fst PullLifts.pull_fuse_at)).
Qed.

Print Assumptions fusion_ok.
Print Assumptions fusion_projection_ok.
