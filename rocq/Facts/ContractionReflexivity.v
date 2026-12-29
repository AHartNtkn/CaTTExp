(* A formed equality admits its generic reflexivity term. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ReflexivityDirected
  ReflexivityEquality ReflexivityTemplate.

Local Lemma formed_directed_type Σ Γ B :
  derivable Σ (j_ty Γ B) -> directed B -> B = star \/ all_to B.
Proof.
  induction B as [|Xs Z|k g B IH t u]; intros formed directed.
  - now left.
  - now right.
  - destruct directed as [-> directed].
    destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ formed)
      as (base & _ & _ & gap).
    destruct (IH base directed) as [->|to_base].
    + destruct gap as [_ [impossible _]]. discriminate.
    + right. exact (conj eq_refl to_base).
Qed.

Lemma reflexivity_view_formed_shape Σ Γ k g B u v :
  derivable Σ (j_ty Γ (cell k g B u v)) ->
  exists n, reflexivity_shape (set_gap g (view B)) n.
Proof.
  revert k g u v.
  induction B as [|Xs Z|k' h B IH t r]; intros k g u v formed;
    destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ formed)
      as (base & _ & _ & [_ gap]).
  - destruct gap as [_ ->]. exists 0. apply reflexivity_shape_object.
  - exists 0. apply reflexivity_shape_directed; [exact I|exact gap].
  - change (g = h) in gap. subst g.
    destruct k'.
    + exists 0. apply reflexivity_shape_directed.
      * rewrite (reflexivity_view_at_formed _ _ _ _ _ _ _ formed).
        destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ base)
          as (_ & _ & _ & [directed _]).
        destruct (formed_directed_type _ _ _ base (conj eq_refl (directed eq_refl))) as [absurd|to_base].
        -- discriminate.
        -- exact to_base.
      * exact (reflexivity_view_gap_bound _ _ _ _ _ _ _ formed).
    + destruct (IH Eq h t r base) as (n & shape). exists (S n).
      change (reflexivity_shape (with_face (set_gap h (view B)) Eq t r) (S n)).
      now apply reflexivity_shape_equality.
Qed.

Theorem refl_at_typed Σ Γ g B u v :
  derivable Σ (j_ty Γ (cell Eq g B u v)) ->
  derivable Σ (j_tm Γ (refl_at g B u) (cell Eq g B u u)).
Proof.
  intros formed. apply (Logic.proj2 (refl_at_typed_iff_template Σ Γ g B u v formed)).
  destruct (reflexivity_view_formed_shape _ _ _ _ _ _ _ formed) as (n & shape).
  exact (reflexivity_shape_coherent _ n shape).
Qed.
