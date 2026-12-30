(* The cells of the lift from the cone defining the self-pull map. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LiftRenaming Presupposition ProductProjectionTyping PullbackFormation SelfPullCellCoherences
  SelfPullEndomorphismFormation SelfPullFormation SelfPullNatPasteTyping.
Import ListNotations.

Local Lemma another_lift_component_typed Σ Γ P σ i j A :
  derivable Σ (j_tm Γ (lft P σ i) A) -> j < sg_mor P ->
  derivable Σ (j_tm Γ (lft P σ j) (lift_result_type P σ j)).
Proof.
  intros typed index.
  apply term_derivation_iff in typed as (ps & computed & checked).
  pose proof (f_equal (option_map fst) computed) as premises_eq.
  rewrite LiftRenaming.lift_row in premises_eq.
  destruct (i <? sg_mor P); [|discriminate].
  injection premises_eq as <-.
  eapply derive; [apply r_tm|exact checked].
  rewrite LiftRenaming.lift_row.
  now rewrite (Logic.proj2 (Nat.ltb_lt _ _) index).
Qed.

Section Comparison.
Context (Σ : list opaque) (Γ : list ty) (E X p : tm).
Let P := pull_sg E X X p (id_ob X).
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let i0 := swap_one E X p.
Let σ := [i0; p; id_ob E; E].
Let m := self_m E X p.
Let h1 := lft P σ 1. Let h2 := lft P σ 2.
Let f := thenm B E X u p. Let g := thenm B X X q (id_ob X).
Let cf := thenm E B X m f. Let cg := thenm E B X m g.
Let em := [h2; h1; m; q; u; B].
Let D3 := part_at P σ 3.

Lemma self_lift_comparisons_typed :
  derivable Σ (j_tm Γ m (mapT E B)) ->
  derivable Σ (j_tm Γ h1 (eqm E E (carried_ (part_at P σ 1) [m; B]) (thenm E B E m u))) /\
  derivable Σ (j_tm Γ h2 (eqm E X (carried_ (part_at P σ 2) [h1; m; u; B]) (thenm E B X m q))) /\
  derivable Σ (j_tm Γ (lft P σ 3) (eqq E X cf cg (carried_ D3 em) (wh E B X m f g i))).
Proof.
  intro map_typed.
  change (derivable Σ (j_tm Γ (lft P σ 0) (mapT E B))) in map_typed.
  assert (width : sg_mor P = 4) by reflexivity.
  pose proof (another_lift_component_typed Σ Γ P σ 0 1 _ map_typed ltac:(rewrite width; repeat constructor)) as first.
  pose proof (another_lift_component_typed Σ Γ P σ 0 2 _ map_typed ltac:(rewrite width; repeat constructor)) as second.
  pose proof (another_lift_component_typed Σ Γ P σ 0 3 _ map_typed ltac:(rewrite width; repeat constructor)) as third.
  assert (first_type : lift_result_type P σ 1 = eqm E E (carried_ (part_at P σ 1) [m; B]) (thenm E B E m u)).
  { exact (pullback_first_morphism_row E X p E (id_ob E) p i0 B u q i m). }
  assert (second_type : lift_result_type P σ 2 = eqm E X (carried_ (part_at P σ 2) [h1; m; u; B]) (thenm E B X m q)).
  { exact (pullback_second_morphism_row E X p E (id_ob E) p i0 B u q i m h1). }
  assert (third_type : lift_result_type P σ 3 = eqq E X cf cg (carried_ D3 em) (wh E B X m f g i)).
  { exact (pullback_cell_morphism_row E X p E (id_ob E) p i0 B u q i m h1 h2). }
  rewrite first_type in first. rewrite second_type in second. rewrite third_type in third.
  exact (conj first (conj second third)).
Qed.

Theorem self_a_typed :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (self_a E X p) (eqq E X cf cg (wh E B X m f g i) (paste E X p σ em))).
Proof.
  intros registry E_typed X_typed p_typed.
  pose proof (object_identity_typed _ _ _ X_typed) as one.
  pose proof (object_identity_typed _ _ _ E_typed) as E_one.
  pose proof (swap_one_typed _ _ _ _ _ E_typed X_typed p_typed) as i0_typed.
  assert (B_typed : derivable Σ (j_tm Γ B star)) by (unfold B, P; now apply pull_typed).
  assert (u_typed : derivable Σ (j_tm Γ u (mapT B E))) by (unfold u, B, P; now apply pull_first_projection_typed).
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ registry E_typed X_typed X_typed p_typed one)
    as (q_typed & i_typed).
  pose proof (self_m_typed _ _ _ _ _ registry E_typed X_typed p_typed) as map_typed.
  change (derivable Σ (j_tm Γ m (mapT E B))) in map_typed.
  destruct (self_lift_comparisons_typed map_typed) as (first & second & third).
  pose proof (nat_paste_typed Σ Γ E X p E (id_ob E) p i0 B u q m h1 h2 registry E_typed X_typed p_typed
    E_typed E_one p_typed i0_typed B_typed u_typed q_typed map_typed first second) as comparison.
  destruct (nat_paste_endpoints_typed Σ Γ E X p E (id_ob E) p i0 B u q m h1 h2 registry comparison)
    as (carried_typed & paste_typed).
  assert (f_typed : derivable Σ (j_tm Γ f (mapT B X))) by (unfold f; now apply thenm_typed).
  assert (g_typed : derivable Σ (j_tm Γ g (mapT B X))) by (unfold g; now apply thenm_typed).
  pose proof (wh_typed Σ Γ E B X m f g i registry E_typed B_typed X_typed
    map_typed f_typed g_typed i_typed) as whisk_typed.
  assert (cf_typed : derivable Σ (j_tm Γ cf (mapT E X))).
  { unfold cf. now apply thenm_typed. }
  assert (cg_typed : derivable Σ (j_tm Γ cg (mapT E X))).
  { unfold cg. now apply thenm_typed. }
  exact (equality_span_typed Σ Γ E X cf cg (wh E B X m f g i) (carried_ D3 em) (paste E X p σ em)
    (lft P σ 3) (nat_paste E X p σ em) E_typed X_typed cf_typed cg_typed whisk_typed
    carried_typed paste_typed third comparison).
Qed.
End Comparison.
