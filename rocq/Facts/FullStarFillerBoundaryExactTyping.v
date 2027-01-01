(* The actual κ components of the filler signature, in the ambient context (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import Def19FamilyBoundaryShape FullStarFillerBoundaryGenerators
 ConeSubstitution Def19FamilyBoundaryActions FullStarValueSubstitution PasteSubstitution RenamingSound RenamingSyntax
 SourceSubstitution SignatureOverCellPartsSubstitution StructurePairSubstitution FullStarFillerBoundaryInstantiation FullStarFillers PullbackPairProjection TransportFamilyRestriction.
Import ListNotations.

Theorem full_star_filler_kappa_typed Σ Γ X v s G :
  definitions_ok Σ -> length G = fib_size -> derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let F := Fam v s G in
  let Hsg := full_star_arrows X F in let H := gen Hsg in let Q := gen (full_star_fillers v s X G) in
  let W := Q 0 in let h := Q 1 in let r := Q 2 in
  let ha := thenm W (H 0) X h (H 1) in let hb := thenm W (H 0) X h (H 2) in
  let '(a,b,ah,bh) := match v with Cart => (H 1,H 2,ha,hb) | Cocart => (H 2,H 1,hb,ha) end in
  let '(g,c) := full_star_classifier_value Hsg X F in
  let restricted := restricted_family_map F W (H 0) X h a b (Pair star star g c) in
  let supplied := comma_pair F W X To bh ah r in
  let left := filler_lift_pair F W X ah bh restricted in
  let right := filler_lift_pair F W X ah bh supplied in
  derivable Σ (j_tm Γ (Q 3) (eq_fst left right)) /\
  derivable Σ (j_tm Γ (Q 4) (eq_snd left right (Q 3))).
Proof.
  intros checked width X_type family F Hsg H Q W h r ha hb.
  pose proof (full_star_filler_boundary_generators_typed Σ Γ v s X G checked width X_type family) as typed.
  pose proof (full_star_filler_left_instantiation v s G X W h r width) as first.
  pose proof (full_star_filler_right_instantiation v s G X W h r width) as second.
  destruct v; cbv beta iota zeta in typed, first, second |- *.
  all: fold F Hsg Q W h r in typed, first, second.
  all: lazymatch type of typed with context[full_star_classifier_value ?P ?base ?fam] =>
    destruct (full_star_classifier_value P base fam) as [g3 c3] eqn:chosen end.
  all: destruct (full_star_classifier_value Hsg X F) as [g c] eqn:value.
  all: try rewrite value in first.
  all: cbv beta iota zeta in typed, first, second |- *.
  all: lazymatch type of typed with
  | context[transport 1 ?F' (view (cell To ?gap (mapT ?U ?Y) ?l ?r')) ?z] =>
      lazymatch F' with
      | Fam Cocart _ _ =>
          change (transport 1 F' (view (cell To gap (mapT U Y) l r')) z)
            with (comma_pair F' U Y To l r' z) in typed
      | Fam Cart _ _ =>
          change (transport 1 F' (view (cell To gap (mapT U Y) l r')) z)
            with (comma_pair F' U Y To r' l z) in typed
      end
  end.
  all: rewrite first, second in typed; exact typed.
Qed.

Local Lemma shifted_args n G :
  sub_args (fun i => var (n+i)) G = map (wk n) G.
Proof. apply map_ext. intro t. symmetry. apply wk_as_sub. Qed.

Local Lemma shifted_family n v s G :
  sub_fam (fun i => var (n+i)) (Fam v s G) = Fam v s (map (wk n) G).
Proof.
  change (Fam v s (sub_args (fun i => var (n+i)) G) = Fam v s (map (wk n) G)).
  now rewrite shifted_args.
Qed.

Theorem full_star_filler_kappa_in_extension Σ Γ D X v s G :
  definitions_ok Σ -> length G = fib_size -> derivable Σ (j_ctx (D ++ Γ)) ->
  derivable Σ (j_tm Γ X star) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let n := length D in let Δ := D ++ Γ in
  let F := Fam v s (map (wk n) G) in let X' := wk n X in
  let Hsg := wk_sg n (full_star_arrows X (Fam v s G)) in let H := gen Hsg in
  let Q := gen (wk_sg n (full_star_fillers v s X G)) in
  let W := Q 0 in let h := Q 1 in let r := Q 2 in
  let ha := thenm W (H 0) X' h (H 1) in let hb := thenm W (H 0) X' h (H 2) in
  let '(a,b,ah,bh) := match v with Cart => (H 1,H 2,ha,hb) | Cocart => (H 2,H 1,hb,ha) end in
  let '(g,c) := full_star_classifier_value Hsg X' F in
  let restricted := restricted_family_map F W (H 0) X' h a b (Pair star star g c) in
  let supplied := comma_pair F W X' To bh ah r in
  let left := filler_lift_pair F W X' ah bh restricted in
  let right := filler_lift_pair F W X' ah bh supplied in
  derivable Σ (j_tm Δ (Q 3) (eq_fst left right)) /\
  derivable Σ (j_tm Δ (Q 4) (eq_snd left right (Q 3))).
Proof.
  intros checked width frame X_type family n Δ F X' Hsg H Q W h r ha hb.
  pose proof (full_star_filler_kappa_typed Σ Γ X v s G checked width X_type family) as original.
  set (oldF := Fam v s G).
  set (C := full_star_arrows X oldF).
  pose proof (full_star_classifier_value_weaken n C X v s G width) as values.
  assert (κ_action : sub (fun i => var (length D+i)) (gen (full_star_fillers v s X G) 3) = Q 3).
  { unfold Q. rewrite <- wk_as_sub. reflexivity. }
  destruct v; cbv beta iota zeta in original, values |- *.
  all: destruct (full_star_classifier_value C X oldF) as [g c] eqn:source.
  all: fold oldF in values; rewrite source in values.
  all: assert (new_value : full_star_classifier_value Hsg X' F = (wk n g, wk n c)) by (symmetry; exact values).
  all: rewrite new_value.
  all: fold oldF C in original.
  all: rewrite source in original; cbv zeta iota in original.
  all: destruct original as [map_type eq_type].
  all: pose proof (weaken_typed_term_aligned _ _ D _ _ checked frame map_type) as map'.
  all: pose proof (weaken_typed_term_aligned _ _ D _ _ checked frame eq_type) as eq'.
  all: unfold wk_ty in map', eq'; rewrite ren_ty_as_sub in map', eq'.
  all: rewrite eq_fst_substitution in map'; rewrite eq_snd_substitution in eq'.
  all: unfold oldF in map', eq'. fold n in map', eq'.
  all: rewrite !filler_lift_pair_substitution in map', eq' by exact width.
  all: rewrite !filler_restriction_substitution in map', eq' by exact width.
  all: rewrite !SignatureOverCellPartsSubstitution.comma_pair_substitution in map', eq' by exact width.
  all: rewrite !shifted_family, !shifted_args, !subst_thenm in map', eq'.
  all: unfold sub_pair in map', eq'; cbn [pT pS fst_ snd_ sub_ty tr_ty] in map', eq'.
  all: rewrite <- !wk_as_sub in map', eq'.
  all: unfold n in eq'; rewrite κ_action in eq'.
  all: exact (conj map' eq').
Qed.
