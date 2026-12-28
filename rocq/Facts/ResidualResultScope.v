(* The generated residual and evaluation terms stay within their ambient scope. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope RuleResultScope ScopeTraversal WhiskScope.
Import ListNotations.

Lemma res_sg_scope n lf A C :
  scoped_tm n A -> scoped_tm n C -> scoped_sg n (res_sg lf A C).
Proof.
  intros domain codomain.
  pose proof (Logic.proj2 (wk_tm_scope_iff A n 1) domain) as under_domain.
  pose proof (Logic.proj2 (wk_tm_scope_iff C n 1) codomain) as under_codomain.
  destruct lf.
  - change (scoped_ty (1+n) (maps [wk 1 A; var 0] (wk 1 C)) /\ True /\ True).
    cbn [scoped_ty scoped_all]. repeat split; try assumption; cbn [scoped_tm]; lia.
  - change (scoped_ty (1+n) (maps [var 0; wk 1 A] (wk 1 C)) /\ True /\ True).
    cbn [scoped_ty scoped_all]. repeat split; try assumption; cbn [scoped_tm]; lia.
Qed.

Lemma eval_at_scope n lf A C Ws f :
  scoped_tm n A -> scoped_tm n C -> scoped_args n Ws -> scoped_tm n f ->
  scoped_tm n (eval_at lf A C Ws f).
Proof.
  intros domain codomain inputs arrow.
  pose proof (res_sg_scope n lf A C domain codomain) as signature.
  assert (object_scope : scoped_tm n (resid lf A C)) by exact signature.
  assert (eval_scope : scoped_tm n (gen (res_sg lf A C) 1)) by exact signature.
  unfold eval_at.
  destruct lf.
  - pose proof (map_cel_hom_scope n [A;resid true A C] C (gen (res_sg true A C) 1) (conj domain (conj object_scope I)) codomain) as shape.
    exact (Logic.proj2 (whisk_insert_scope n (hom_of (map_cel [A;resid true A C] C (gen (res_sg true A C) 1)))
      (gen (res_sg true A C) 1) [A] (resid true A C) [] C Ws f 0 eq_refl shape eval_scope inputs arrow)).
  - pose proof (map_cel_hom_scope n [resid false A C;A] C (gen (res_sg false A C) 1) (conj object_scope (conj domain I)) codomain) as shape.
    exact (Logic.proj2 (whisk_insert_scope n (hom_of (map_cel [resid false A C;A] C (gen (res_sg false A C) 1)))
      (gen (res_sg false A C) 1) [] (resid false A C) [A] C Ws f 1 eq_refl shape eval_scope inputs arrow)).
Qed.

Lemma residual_result_scope Σ Γ lf X Z Ws t i :
  term_row_result_scope Σ Γ (res lf X Z Ws t i).
Proof.
  unfold term_row_result_scope. intros A ps row _ _ [domain [codomain [inputs arrow]]].
  cbn [rule_tm] in row. destruct (i <? 2); [|discriminate].
  injection row as _ <-. unfold res_part. destruct i.
  - split; [exact inputs|]. exact (res_sg_scope (length Γ) lf X Z domain codomain).
  - apply eqT_scope.
    + split; [|exact codomain]. destruct lf; [now split|].
      apply scoped_all_app. now split.
    + apply eval_at_scope; try assumption. exact (conj domain (conj codomain (conj inputs arrow))).
    + exact arrow.
Qed.
