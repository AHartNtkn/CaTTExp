(* The input diagram of literal mere closure (S139). The declaration will
   be checked at a closed instance of this telescope. The two presentation
   premises use the two generic fibres below. Their checks belong to the
   declaration checker, once representation projections are constructed. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Brep Core.Desc Core.Contract
  Core.FibData Core.Kernel Core.Fill Core.UniverseRepresentations.
From CaTTExp Require Core.CoreCan.
Import ListNotations.

Local Abbreviation v := (@var Fill.K).
Local Abbreviation st := (@structure Fill.fill_name).

(* P, Inv(ev_P), B, b : B → P, then Fib(B) for the total A and q : A → B. *)
Definition closure_base : Ctx Fill.K :=
  ctx ([star] ++ groupoid_entries (v 0) (v 1) ++ [star; ob 3 0]).

Definition closure_diagram : Ctx Fill.K :=
  fib_ctx st (@rule Fill.fill_name) closure_base (v 3).

Lemma closure_diagram_ok : ok_ctx Fill.K Fill.T closure_diagram.
Proof.
  apply (check_ctx_sound Fill.K Fill.T (check_premises Fill.K Fill.T 60)
    (check_premises_sound Fill.K Fill.T 60)).
  vm_compute. reflexivity.
Qed.

Definition point : Tm Fill.K := in_tm CoreCan.Top.
Definition base_point_context : Ctx Fill.K :=
  extend closure_diagram (hom point (v 0)).
Definition total_point_context : Ctx Fill.K :=
  extend closure_diagram (hom point (v 3)).

Definition generic_point : Tm Fill.K := v (len closure_diagram).
Definition base_fibre : Tm Fill.K :=
  pull st (v 3) (v 0) (v 4) point generic_point.
Definition total_fibre : Tm Fill.K :=
  pull st (v 5) (v 3) (v 6) point generic_point.
Definition composite : Tm Fill.K := comp (v 5) (v 3) (v 6) (v 0) (v 4).

Lemma base_fibre_checked : Fill.checks base_point_context base_fibre star = true.
Proof. vm_compute. reflexivity. Qed.

Lemma base_fibre_ok : ok_tm Fill.K Fill.T base_point_context base_fibre star.
Proof. exact (snd (accepted _ _ _ base_fibre_checked)). Qed.

Lemma total_fibre_checked : Fill.checks total_point_context total_fibre star = true.
Proof. vm_compute. reflexivity. Qed.

Lemma total_fibre_ok : ok_tm Fill.K Fill.T total_point_context total_fibre star.
Proof. exact (snd (accepted _ _ _ total_fibre_checked)). Qed.

Lemma composite_ok : ok_tm Fill.K Fill.T closure_diagram composite (ob 5 0).
Proof.
  assert (checked : Fill.checks closure_diagram composite (ob 5 0) = true)
    by (vm_compute; reflexivity).
  exact (snd (accepted _ _ _ checked)).
Qed.

(* For the closed instance, substitute a diagram from the empty context.
   Each presentation then has just its own generic point in scope. This
   calculation is in Fill.T, the base for the planned declaration table. *)
Section ClosedInstance.
Context (diagram : Sub Fill.K).
Hypothesis diagram_ok : ok_sub Fill.K Fill.T empty diagram closure_diagram.

Lemma closed_composite_ok :
  ok_tm Fill.K Fill.T empty (subst_tm composite diagram)
    (hom (subst_tm (v 5) diagram) (subst_tm (v 0) diagram)).
Proof.
  exact (tm_subst Fill.K Fill.T _ _ _ diagram_ok
    (ctx_scope _ _ _ closure_diagram_ok) _ _ composite_ok).
Qed.

Definition closed_base_point : Ctx Fill.K :=
  extend empty (subst_ty (hom point (v 0)) diagram).
Definition closed_total_point : Ctx Fill.K :=
  extend empty (subst_ty (hom point (v 3)) diagram).

Definition at_generic_point : Sub Fill.K := sub_extend diagram (v 0).

Lemma generic_substitution A :
  ok_sub Fill.K Fill.T (extend empty (subst_ty A diagram)) at_generic_point
    (extend closure_diagram A).
Proof.
  apply ok_snoc.
  - pose proof (sub_subst Fill.K Fill.T empty (extend empty (subst_ty A diagram))
      sub_empty (ok_nil _ _ _) eq_refl diagram closure_diagram diagram_ok
      (ctx_scope _ _ _ closure_diagram_ok)) as weakened.
    pose proof (proj2 (proj2 (subst_ids (K := Fill.K) 0)) diagram) as unchanged.
    change (compose diagram sub_empty = diagram) in unchanged.
    now rewrite unchanged in weakened.
  - apply ok_var. reflexivity.
Qed.

Lemma closed_base_fibre_ok :
  ok_tm Fill.K Fill.T closed_base_point (subst_tm base_fibre at_generic_point) star.
Proof.
  exact (tm_subst Fill.K Fill.T _ _ _ (generic_substitution (hom point (v 0)))
    (ctx_scope _ _ _ (fst (accepted _ _ _ base_fibre_checked))) _ _ base_fibre_ok).
Qed.

Lemma closed_total_fibre_ok :
  ok_tm Fill.K Fill.T closed_total_point (subst_tm total_fibre at_generic_point) star.
Proof.
  exact (tm_subst Fill.K Fill.T _ _ _ (generic_substitution (hom point (v 3)))
    (ctx_scope _ _ _ (fst (accepted _ _ _ total_fibre_checked))) _ _ total_fibre_ok).
Qed.
End ClosedInstance.
