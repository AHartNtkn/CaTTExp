(* The dependent El comparison of the sliced chosen filler (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import DependentPairPathTyping FibrationUnaryWhiskering FullStarCoreBoundaries
  FullStarCoreFillerBoundaryTyping FullStarCoreFillerGenerators FullStarCoreProduct
  FullStarCoreProductTyping FullStarFillerComparison StructurePairComparisonActions.
From CaTTExp.Derived Require Import FullStarFillerValueTyping.
Import ListNotations.

Local Strategy 1 [pre_lift_cell full_star_filler_comparison].

Theorem full_star_core_filler_el_value_typed Σ Γ C X p v s G d δ δc :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let F := Fam v s G in let H := gen (full_star_core_arrows C X p F) in
  let Q := gen (full_star_core_fillers C X p v s G) in
  let M := H 0 in let W := Q 0 in let h := Q 2 in let r := Q 4 in
  let l := H 2 in let u := H 4 in
  derivable Σ (j_tm Γ M star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ d (arrv Cocart s M X l u)) ->
  let '(a,b) := match v with Cart => (l,u) | Cocart => (u,l) end in
  let '(g,c) := full_star_core_classifier_value H X F in
  let previous := comma_pair F M X To b a d in
  let chosen := Pair (pT previous) (pS previous) g c in
  derivable Σ (j_tm Γ δ (eq_fst previous chosen)) ->
  derivable Σ (j_tm Γ δc (eq_snd previous chosen δ)) ->
  let ha := thenm W M X h l in let hb := thenm W M X h u in
  let e := eqT (arrv Cocart s W X ha hb) (pre_lift_cell Cocart s W M X h l u d) r in
  let T := transport 2 F (view e) (var 0) in
  let value := full_star_filler_comparison v s G X M W h a b d r g c δ δc (Q 6) (Q 7) in
  derivable Σ (j_tm Γ (fst value) (pT T)) /\
  derivable Σ (j_tm Γ (snd value) (ty_at (pS T) (fst value))).
Proof.
  intros checked width Xt family F H Q M W h r l u Ht Wt dt.
  pose proof (full_star_core_classifier_value_typed Σ Γ C X p v s G checked width Xt family Ht) as boundary.
  pose proof (full_star_core_filler_kappa_typed Σ Γ C X p v s G width Wt) as kappas.
  destruct (full_star_core_arrows_base_generators Σ Γ C X p v s G Ht)
    as (_ & lt & ut & _).
  destruct (full_star_core_filler_generators_typed Σ Γ C X p v s G Wt)
    as (_ & ht & _ & rt).
  cbv zeta in boundary, kappas. fold F H Q M W h r l u in boundary, kappas.
  destruct v; cbv beta iota zeta in boundary, kappas |- *.
  all: destruct (full_star_core_classifier_value H X F) as [g c] eqn:chosen.
  all: try rewrite chosen in boundary; try rewrite chosen in kappas;
    cbv beta iota zeta in boundary, kappas.
  all: destruct boundary as [gt ct]; destruct kappas as [kt kct].
  all: intros delta_type delta_eq_type.
  - pose proof (full_star_filler_comparison_typed Σ Γ Cocart s G X M W h u l d r g c δ δc (Q 6) (Q 7)
      checked family Xt Ht Wt ht ut lt dt rt gt) as comparison.
    cbv zeta in comparison.
    specialize (comparison ltac:(rewrite family_condition_instance; exact ct)
      delta_type delta_eq_type kt kct).
    cbv zeta in comparison. destruct comparison as [map_type square_type].
    set (left := comma_pair F W X To (thenm W M X h l) (thenm W M X h u)
      (pre_lift_cell Cocart s W M X h l u d)).
    set (right := comma_pair F W X To (thenm W M X h l) (thenm W M X h u) r).
    set (result := full_star_filler_comparison Cocart s G X M W h u l d r g c δ δc (Q 6) (Q 7)).
    change (derivable Σ (j_tm Γ (fst result) (eq_fst left right)) /\
      derivable Σ (j_tm Γ (snd result) (ty_at (eq_snd_over left right) (fst result)))).
    rewrite instantiate_eq_snd_at_first.
    exact (conj map_type square_type).
  - pose proof (full_star_filler_comparison_typed Σ Γ Cart s G X M W h l u d r g c δ δc (Q 6) (Q 7)
      checked family Xt Ht Wt ht lt ut dt rt gt) as comparison.
    cbv zeta in comparison.
    specialize (comparison ltac:(rewrite family_condition_instance; exact ct)
      delta_type delta_eq_type kt kct).
    cbv zeta in comparison. destruct comparison as [map_type square_type].
    set (left := comma_pair F W X To (thenm W M X h u) (thenm W M X h l)
      (pre_lift_cell Cocart s W M X h l u d)).
    set (right := comma_pair F W X To (thenm W M X h u) (thenm W M X h l) r).
    set (result := full_star_filler_comparison Cart s G X M W h l u d r g c δ δc (Q 6) (Q 7)).
    change (derivable Σ (j_tm Γ (fst result) (eq_fst left right)) /\
      derivable Σ (j_tm Γ (snd result) (ty_at (eq_snd_over left right) (fst result)))).
    rewrite instantiate_eq_snd_at_first.
    exact (conj map_type square_type).
Qed.
