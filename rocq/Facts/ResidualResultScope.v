(* The generated residual and evaluation terms stay within their ambient scope. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope RuleResultScope ScopeTraversal.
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

Local Definition plugged (first : bool) Ws f : plugs :=
  if first then [Some (Ws,f); None] else [None; Some (Ws,f)].

Local Lemma whisk_map_two_inputs first X Y Z t Ws f :
  term (whisk (plugged first Ws f) None (map_cel [X;Y] Z t)) =
  gencoh
    (repeat star (3 + length Ws) ++
     [maps (vs 3 (length Ws)) (var (if first then 0 else 1));
      maps [var 0; var 1] (var 2)])
    (maps (if first then vs 3 (length Ws) ++ [var 1] else var 0 :: vs 3 (length Ws)) (var 2))
    ([X;Y;Z] ++ Ws ++ [f;t]).
Proof.
  destruct first; unfold whisk, plugged, map_cel.
  all: cbn [whisk_ trivial dim hom_of term inputs base_of faces length forallb andb
    plug_obs plug_maps plug_ob_args plug_map_args generic flat_ins whisk_hom output
    gap_of app Nat.add seq combine map face_args flat_map].
  all: unfold ty_of, whisk_hom;
    cbn [base_of faces fold_left base_ty flat_ins inputs output map seq combine dim length vs app].
  all: now rewrite ?app_nil_r.
Qed.

Local Lemma whisk_map_two_inputs_scope n first X Y Z t Ws f :
  scoped_tm n X -> scoped_tm n Y -> scoped_tm n Z -> scoped_tm n t ->
  scoped_args n Ws -> scoped_tm n f ->
  scoped_tm n (term (whisk (plugged first Ws f) None (map_cel [X;Y] Z t))).
Proof.
  intros X_scope Y_scope Z_scope t_scope inputs f_scope.
  rewrite whisk_map_two_inputs. apply gencoh_scope.
  - apply levels_scope_app; [apply repeat_star_levels|].
    rewrite repeat_length, Nat.add_0_l.
    intros [|[|i]] A declared.
    + injection declared as <-. rewrite Nat.add_0_r. split.
      * apply scoped_variable_list. lia.
      * destruct first; cbn [scoped_tm]; lia.
    + injection declared as <-. cbn [scoped_ty scoped_all scoped_tm].
      repeat split; lia.
    + destruct i; discriminate.
  - rewrite length_app, repeat_length. cbn [length scoped_ty scoped_tm].
    split; [|lia].
    destruct first; cbn [scoped_all].
    + apply scoped_all_app. split; [apply scoped_variable_list|cbn [scoped_all scoped_tm]; split]; lia.
    + split; [cbn [scoped_tm]; lia|apply scoped_variable_list; lia].
  - unfold scoped_args. apply scoped_all_app. split.
    + cbn [scoped_all]. tauto.
    + apply scoped_all_app. split; [exact inputs|]. cbn [scoped_all]. tauto.
Qed.

Lemma eval_at_scope n lf A C Ws f :
  scoped_tm n A -> scoped_tm n C -> scoped_args n Ws -> scoped_tm n f ->
  scoped_tm n (eval_at lf A C Ws f).
Proof.
  intros domain codomain inputs arrow.
  pose proof (res_sg_scope n lf A C domain codomain) as signature.
  unfold eval_at, resid. destruct lf.
  - change (scoped_tm n (term (whisk (plugged false Ws f) None
      (map_cel [A; gen (res_sg true A C) 0] C (gen (res_sg true A C) 1))))).
    now apply whisk_map_two_inputs_scope.
  - change (scoped_tm n (term (whisk (plugged true Ws f) None
      (map_cel [gen (res_sg false A C) 0; A] C (gen (res_sg false A C) 1))))).
    now apply whisk_map_two_inputs_scope.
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
