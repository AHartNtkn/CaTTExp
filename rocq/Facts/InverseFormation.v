(* Defs 4 and 12, Thm 6. Formation at the two inverse rules in sheet §4. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ObjectArrowTyping.

Section Formation.
Context (Σ : list opaque).
Local Abbreviation holds := (derivable Σ).

Local Lemma side_iff s : holds (j_side s) <-> side_holds s.
Proof.
  split.
  - intros H. inversion H as [? ? R]; now inversion R.
  - intros H. eapply derive; [now apply r_side | constructor].
Qed.

Local Lemma cell_iff Γ k g A x y :
  holds (j_ty Γ (cell k g A x y)) <->
  holds (j_ty Γ A) /\ holds (j_tm Γ x A) /\ holds (j_tm Γ y A) /\ side_holds (s_gap k g A).
Proof.
  split.
  - intros H. inversion H as [? ? R ps]; subst. inversion R; subst.
    now rewrite !Forall_cons_iff, Forall_nil_iff, side_iff in ps.
  - intros (base & source & target & gap). eapply derive; [apply r_cell |].
    rewrite !Forall_cons_iff, Forall_nil_iff, side_iff. tauto.
Qed.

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
  intros formed object_gap. apply cell_iff.
  destruct A as [|Xs Z|k h B a b].
  - specialize (object_gap eq_refl). subst g.
    apply unary_map_formation in formed. cbn [side_holds]. intuition discriminate.
  - apply cell_iff in formed as (base & source & target & gap).
    exact (conj base (conj source (conj target (directed_gap_is_equality_gap _ _ gap)))).
  - apply cell_iff in formed as (base & source & target & gap).
    exact (conj base (conj source (conj target (directed_gap_is_equality_gap _ _ gap)))).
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
  all: cbn [rule_tm option_map fst] in listed; injection listed as <-.
  - apply Forall_cons_iff in premises as [formed tail].
    apply Forall_cons_iff in tail as [gap tail].
    apply Forall_cons_iff in tail as [typed _].
    apply side_iff in gap as [_ [_ gap]].
    exact (conj formed (conj typed (fun _ => gap))).
  - apply Forall_cons_iff in premises as [formed tail].
    apply Forall_cons_iff in tail as [typed _].
    split; [exact formed|split; [exact typed|discriminate]].
  - apply Forall_cons_iff in premises as [formed tail].
    apply Forall_cons_iff in tail as [typed _].
    split; [exact formed|split; [exact typed|discriminate]].
Qed.

(* Thm 6 for (eqv), with any registry and any dimension, number of inputs or gap. *)
Theorem inverse_rule_formation Γ g A x y t s s' l r ps B :
  rule_tm Σ Γ (inv false g A x y t s s' l r) = Some (ps, B) ->
  Forall holds ps -> holds (j_ty Γ B).
Proof.
  intros table premises. pose proof (inverse_table_input _ _ _ _ _ _ _ _ _ _ _ _ _ table premises)
    as (formed & _ & obj_gap).
  assert (result : B = cell Eq g A x y) by (destruct A; now inversion table). subst B.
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
  assert (result : B = cell Eq (match A with star => 1 | _ => g end) (inverse_input_type g A x y)
    (arrow_of (inverse_hom g A) x y (inv false g A x y t s s' l r)) t).
  { destruct A.
    - specialize (obj_gap eq_refl). subst g. now inversion table.
    - now inversion table.
    - now inversion table. }
  subst B. rewrite cell_iff.
  assert (gap : side_holds (s_gap Eq (match A with star => 1 | _ => g end) (inverse_input_type g A x y))).
  { destruct A; cbn [inverse_input_type side_holds length].
    all: split; [discriminate | lia]. }
  tauto.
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
  eapply (derive Σ _ ps); [apply r_tm|exact premises].
  pose proof (f_equal (option_map fst) table) as listed.
  cbn [rule_tm option_map fst] in listed. injection listed as <-. reflexivity.
Qed.
End Formation.
