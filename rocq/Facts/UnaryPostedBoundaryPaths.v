(* Prefix the map comparison of the posted cell model, with explicit association. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution SelfPullDataSubstitution FullStarSourceSquareTyping PlanarPostcompositionTyping
  Presupposition PullbackSquarePastingLaws ResultTypeFormation SelfPullCellCoherences
  SelfPullSupportingCoherences UnaryArrowTransport.
Import ListNotations.
Local Notation chain := PullbackSquarePastingLaws.chain.

Definition posted_boundary_path W U V X B q h j f p beta :=
  let a := thenm W V B (thenm W U V q h) j in
  let b := thenm W U B q (thenm U V B h j) in
  let c := thenm W U B q (thenm U X B f p) in
  let d := thenm W X B (thenm W U X q f) p in
  let ab := assoc3 W U V B q h j in
  let bc := wh W U B q (thenm U V B h j) (thenm U X B f p) beta in
  let cd := reverse_map_equality W B d c (assoc3 W U X B q f p) in
  chain W B a b d ab (chain W B b c d bc cd).

Theorem posted_boundary_path_typed Sigma Gamma W U V X B q h j f p beta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma h (maps [U] V)) ->
  derivable Sigma (j_tm Gamma j (maps [V] B)) ->
  derivable Sigma (j_tm Gamma f (maps [U] X)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma beta (eqm U B (thenm U V B h j) (thenm U X B f p))) ->
  derivable Sigma (j_tm Gamma (posted_boundary_path W U V X B q h j f p beta)
    (eqm W B (thenm W V B (thenm W U V q h) j) (thenm W X B (thenm W U X q f) p))).
Proof.
  intros checked Wt Ut Vt Xt Bt qt ht jt ft pt mid.
  pose proof (SelfPullSupportingCoherences.assoc3_typed Sigma Gamma W U V B q h j Wt Ut Vt Bt qt ht jt) as ab.
  pose proof (SelfPullSupportingCoherences.assoc3_typed Sigma Gamma W U X B q f p Wt Ut Xt Bt qt ft pt) as dc.
  Local Ltac map_ends checked p :=
    let formed := fresh "eq_formed" in
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p)) as formed;
    unfold eqm,eqT,eq_ in formed;
    cbn [last_gap view inputs base_of faces gap_of set_gap ty_of base_ty] in formed;
    let left := fresh "map_left" in let right := fresh "map_right" in
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [left right].
  map_ends checked ab. map_ends checked dc. map_ends checked mid.
  unfold posted_boundary_path. cbv zeta.
  apply full_star_map_chain_typed; try assumption.
  apply full_star_map_chain_typed; try assumption.
  - apply wh_typed; assumption.
  - apply reverse_map_equality_typed; assumption.
Qed.

Local Lemma posted_boundary_chain_substitution rho W X a b c p q :
  sub rho (chain W X a b c p q) =
  chain (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c) (sub rho p) (sub rho q).
Proof. unfold PullbackSquarePastingLaws.chain. now rewrite subst_glue. Qed.

Lemma posted_boundary_path_substitution rho W U V X B q h j f p beta :
  sub rho (posted_boundary_path W U V X B q h j f p beta) =
  posted_boundary_path (sub rho W) (sub rho U) (sub rho V) (sub rho X) (sub rho B)
    (sub rho q) (sub rho h) (sub rho j) (sub rho f) (sub rho p) (sub rho beta).
Proof.
  unfold posted_boundary_path. cbv zeta.
  now rewrite !posted_boundary_chain_substitution, reverse_map_equality_substitution,
    !subst_assoc3,subst_wh,!subst_thenm.
Qed.
