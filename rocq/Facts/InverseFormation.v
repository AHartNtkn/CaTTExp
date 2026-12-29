(* Defs 4 and 12, Thm 6. Formation at the two inverse rules in sheet §4. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionReflexivityTyping HigherArrowTyping ObjectArrowTyping
  RenamingInduction.

Section Formation.
Context (Σ : list opaque).
Local Abbreviation holds := (derivable Σ).

Local Lemma unary_map_formation Γ x y :
  holds (j_ty Γ (maps [x] y)) ->
  holds (j_ty Γ star) /\ holds (j_tm Γ x star) /\ holds (j_tm Γ y star).
Proof.
  intros H. inversion H as [? ? R ps]; subst. inversion R; subst.
  cbn [map] in ps. rewrite !Forall_cons_iff in ps.
  destruct ps as (ctx & target & source & _). repeat split; try assumption.
  eapply derive; [apply r_star | now constructor].
Qed.

Local Lemma directed_gap_is_equality_gap g A :
  side_holds (s_gap To g A) -> side_holds (s_gap Eq g A).
Proof. destruct A; cbn [side_holds]; intros [_ gap]; split; try discriminate; tauto. Qed.

(* The displayed arrow already has a type by term presupposition at [t]. *)
Definition inverse_input_type (g : nat) (A : ty) (x y : tm) : ty :=
  match A with star => maps [x] y | _ => cell To g A x y end.

Lemma inverse_input_formation_admissible Γ g A x y t :
  (forall B, holds (j_tm Γ t B) -> holds (j_ty Γ B)) ->
  holds (j_tm Γ t (inverse_input_type g A x y)) ->
  holds (j_ty Γ (inverse_input_type g A x y)).
Proof. auto. Qed.

Lemma inverse_equality_type Γ g A x y :
  holds (j_ty Γ (inverse_input_type g A x y)) ->
  (A = star -> g = 0) ->
  holds (j_ty Γ (cell Eq g A x y)).
Proof.
  intros formed object_gap.
  destruct A as [|Xs Z|k h B a b].
  1: { specialize (object_gap eq_refl). subst g.
       apply unary_map_formation in formed as (base & source & target).
       apply reflexivity_cell_formation; [exact base|exact source|exact target|].
       cbn [side_holds]. intuition discriminate. }
  all: apply reflexivity_cell_premises in formed as (base & source & target & gap);
    apply reflexivity_cell_formation; [exact base|exact source|exact target|];
    now apply directed_gap_is_equality_gap.
Qed.

Lemma inverse_table_input Γ b g A x y t s s' l r ps B :
  rule_tm Σ Γ (inv b g A x y t s s' l r) = Some (ps, B) ->
  Forall holds ps ->
  holds (j_ty Γ (inverse_input_type g A x y)) /\
  holds (j_tm Γ t (inverse_input_type g A x y)) /\
  (A = star -> g = 0).
Proof.
  intros table premises.
  pose proof (f_equal (option_map fst) table) as listed. clear table.
  destruct A as [|Xs Z|k h C u v].
  all: cbn [rule_tm option_map fst] in listed; injection listed as <-;
    apply Forall_cons_iff in premises as [formed tail].
  1: { apply Forall_cons_iff in tail as [gap tail].
       apply Forall_cons_iff in tail as [typed _].
       apply derivable_side_holds in gap as [_ [_ gap]].
       exact (conj formed (conj typed (fun _ => gap))). }
  all: apply Forall_cons_iff in tail as [typed _];
    split; [exact formed|split; [exact typed|discriminate]].
Qed.

(* Thm 6 for (eqv), with any registry and any dimension, number of inputs or gap. *)
Theorem inverse_rule_formation Γ g A x y t s s' l r ps B :
  rule_tm Σ Γ (inv false g A x y t s s' l r) = Some (ps, B) ->
  Forall holds ps -> holds (j_ty Γ B).
Proof.
  intros table premises. pose proof (inverse_table_input _ _ _ _ _ _ _ _ _ _ _ _ _ table premises)
    as (formed & _ & obj_gap).
  pose proof (f_equal (option_map snd) table) as computed.
  assert (result : B = cell Eq g A x y) by (destruct A; now inversion computed).
  rewrite result.
  now apply inverse_equality_type.
Qed.

(* At (eqv°), the sole further typing fact is the coherence that turns an
   invertible cell into a directed arrow. The input formation and gap already
   account for the rest of the comparison type. *)
Theorem inverse_comparison_formation_iff Γ g A x y t s s' l r ps B :
  rule_tm Σ Γ (inv true g A x y t s s' l r) = Some (ps, B) ->
  Forall holds ps ->
  (holds (j_ty Γ B) <->
   holds (j_tm Γ (arrow_of (inverse_hom g A) x y (inv false g A x y t s s' l r))
                (inverse_input_type g A x y))).
Proof.
  intros table premises. pose proof (inverse_table_input _ _ _ _ _ _ _ _ _ _ _ _ _ table premises)
    as (formed & typed & obj_gap).
  pose proof (f_equal (option_map snd) table) as computed.
  assert (result : B = cell Eq (match A with star => 1 | _ => g end) (inverse_input_type g A x y)
    (arrow_of (inverse_hom g A) x y (inv false g A x y t s s' l r)) t).
  { destruct A; [specialize (obj_gap eq_refl); subst g| |]; now inversion computed. }
  subst B. split.
  - intros comparison. apply reflexivity_cell_premises in comparison as (_ & arrow & _ & _).
    exact arrow.
  - intros arrow. apply reflexivity_cell_formation; [exact formed|exact arrow|exact typed|].
    destruct A; cbn [inverse_input_type side_holds length].
    all: split; [discriminate | lia].
Qed.

Local Lemma comparison_inverse_typed Γ g A x y t s s' l r ps B :
  rule_tm Σ Γ (inv true g A x y t s s' l r) = Some (ps, B) ->
  Forall holds ps -> holds (j_tm Γ (inv false g A x y t s s' l r) (cell Eq g A x y)).
Proof.
  intros table premises. eapply (derive Σ _ ps); [apply r_tm|exact premises].
  pose proof (f_equal (option_map fst) table) as listed.
  destruct A; cbn [rule_tm option_map fst] in listed; injection listed as <-; reflexivity.
Qed.

(* Thm 6 for (eqv°) between objects. The corresponding (eqv) row
   has the same premises and supplies the object equality used by its arrow. *)
Theorem object_inverse_comparison_formation Γ g x y t s s' l r ps B :
  rule_tm Σ Γ (inv true g star x y t s s' l r) = Some (ps, B) ->
  Forall holds ps -> holds (j_ty Γ B).
Proof.
  intros table premises.
  pose proof (inverse_table_input _ _ _ _ _ _ _ _ _ _ _ _ _ table premises)
    as (formed & _ & gap).
  specialize (gap eq_refl). subst g.
  change (holds (j_ty Γ (maps [x] y))) in formed.
  apply unary_map_formation in formed as (_ & source & target).
  apply (Logic.proj2 (inverse_comparison_formation_iff _ _ _ _ _ _ _ _ _ _ _ _ table premises)).
  change (holds (j_tm Γ (cong_T star x y (inv false 0 star x y t s s' l r)) (maps [x] y))).
  apply object_arrow_typed; [exact source|exact target|].
  exact (comparison_inverse_typed _ _ _ _ _ _ _ _ _ _ _ _ table premises).
Qed.

(* Thm 6 for (eqv°), with any registry, dimension, arity and legal gap. *)
Theorem inverse_comparison_formation Γ g A x y t s s' l r ps B :
  rule_tm Σ Γ (inv true g A x y t s s' l r) = Some (ps, B) ->
  Forall holds ps -> holds (j_ty Γ B).
Proof.
  destruct A as [|Xs Z|k h A u v]; [apply object_inverse_comparison_formation| |].
  all: intros table premises;
    pose proof (inverse_table_input _ _ _ _ _ _ _ _ _ _ _ _ _ table premises) as (formed & _ & _);
    apply (Logic.proj2 (inverse_comparison_formation_iff _ _ _ _ _ _ _ _ _ _ _ _ table premises));
    apply higher_arrow_typed; [discriminate|exact formed|];
    exact (comparison_inverse_typed _ _ _ _ _ _ _ _ _ _ _ _ table premises).
Qed.
End Formation.
