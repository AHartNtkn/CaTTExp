(* Cancel the two edge routes in the first triangle's coordinate square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution CoherenceSound Presupposition RunSound SubstitutionJudgment TermFormation CylinderEvaluationPostcomposition UnaryArrowTransport.
From CaTTExp.Facts Require Import PullbackConeComparison.
From CaTTExp.Derived Require Import ChiPostMapPasting.
Import ListNotations.
Local Abbreviation v := var.

Local Definition route_type W T a b c d r l z ab cd br dr ar cl rl (rz lz : tm) :=
  let given := cylinder_endpoint_chain W T a b d ab
    (cylinder_endpoint_chain W T b z d br (reverse_map_equality W T d z dr)) in
  let ordinary := cylinder_endpoint_chain W T a c d (three (mH W T) a r l c ar rl cl) cd in
  eqq W T a d given ordinary.
Local Definition right_type W T a b r z ab br ar rz :=
  eqq W T a z (cylinder_endpoint_chain W T a b z ab br) (cylinder_endpoint_chain W T a r z ar rz).
Local Definition left_type W T c d l z cd dr cl lz :=
  eqq W T c z (cylinder_endpoint_chain W T c d z cd dr) (cylinder_endpoint_chain W T c l z cl lz).
Local Definition type_of W T r l z rl (rz lz : tm) :=
  eqq W T r z rz (cylinder_endpoint_chain W T r l z rl lz).

Local Definition parameters :=
  [star; star;
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 3) (v 8); eqm (v 0) (v 1) (v 5) (v 8);
   eqm (v 0) (v 1) (v 2) (v 6); eqm (v 0) (v 1) (v 4) (v 7); eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 6) (v 8); eqm (v 0) (v 1) (v 7) (v 8);
   route_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
     (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17);
   right_type (v 0) (v 1) (v 2) (v 3) (v 6) (v 8) (v 9) (v 11) (v 13) (v 16);
   left_type (v 0) (v 1) (v 4) (v 5) (v 7) (v 8) (v 10) (v 12) (v 14) (v 17)].
Local Definition template_type :=
  type_of (v 20) (v 19) (v 14) (v 13) (v 12) (v 5) (v 4) (v 3).

Local Definition supplied_type W T a b d z ab br dr :=
  let given := cylinder_endpoint_chain W T a b d ab
    (cylinder_endpoint_chain W T b z d br (reverse_map_equality W T d z dr)) in
  eqq W T a z (cylinder_endpoint_chain W T a b z ab br) (cylinder_endpoint_chain W T a d z given dr).
Local Definition supplied_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition supplied W T a b d z ab br dr :=
  gencoh supplied_parameters (supplied_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; T; a; b; d; z; ab; br; dr].

Local Definition association_type W T a b c d ab bc cd :=
  eqq W T a d
    (cylinder_endpoint_chain W T a c d (cylinder_endpoint_chain W T a b c ab bc) cd)
    (cylinder_endpoint_chain W T a b d ab (cylinder_endpoint_chain W T b c d bc cd)).
Local Definition association_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition associate W T a b c d ab bc cd :=
  gencoh association_parameters
    (association_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; T; a; b; c; d; ab; bc; cd].

Local Definition ordinary_last_type W T a c r l z ar cl rl lz :=
  eqq W T a z (cylinder_endpoint_chain W T a c z (three (mH W T) a r l c ar rl cl)
    (cylinder_endpoint_chain W T c l z cl lz))
    (cylinder_endpoint_chain W T a r z ar (cylinder_endpoint_chain W T r l z rl lz)).
Local Definition ordinary_last_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6)].
Local Definition ordinary_last W T a c r l z ar cl rl lz :=
  gencoh ordinary_last_parameters
    (ordinary_last_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; T; a; c; r; l; z; ar; cl; rl; lz].

Local Definition ordinary W T a c d r l z cd dr ar cl rl lz left_match :=
  let core := three (mH W T) a r l c ar rl cl in
  let before := cylinder_endpoint_chain W T a d z (cylinder_endpoint_chain W T a c d core cd) dr in
  let current := cylinder_endpoint_chain W T a c z core (cylinder_endpoint_chain W T c d z cd dr) in
  let after := cylinder_endpoint_chain W T a c z core (cylinder_endpoint_chain W T c l z cl lz) in
  let result := cylinder_endpoint_chain W T a r z ar (cylinder_endpoint_chain W T r l z rl lz) in
  let first := PullbackConeComparison.square_chain W T a z before current after
    (associate W T a c d z core cd dr)
    (chi_map_paste_congruence W T a c z core core (cylinder_endpoint_chain W T c d z cd dr)
      (cylinder_endpoint_chain W T c l z cl lz) (reflT (eqm W T a c) core) left_match) in
  PullbackConeComparison.square_chain W T a z before after result first (ordinary_last W T a c r l z ar cl rl lz).

Local Definition reversal_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)].
Local Definition reverse_comparison W T a b u v' comparison :=
  gencoh reversal_parameters (eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 4)) [W; T; a; b; u; v'; comparison].

Local Definition prefix_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4)].
Local Definition prefixed_return W T a b c prefix tail :=
  cylinder_endpoint_chain W T b a c (reverse_map_equality W T a b prefix)
    (cylinder_endpoint_chain W T a b c prefix tail).
Local Definition cancel_prefix W T a b c prefix tail :=
  gencoh prefix_parameters
    (eqq (v 0) (v 1) (v 3) (v 4) (prefixed_return (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 6))
    [W; T; a; b; c; prefix; tail].

Local Definition trim W T a b c first prefix f g e0 e1 :=
  let left := cylinder_endpoint_chain W T a b c prefix f in
  let right := cylinder_endpoint_chain W T a b c prefix g in
  let unprefixed := PullbackConeComparison.square_chain W T a c left first right
    (reverse_comparison W T a c first left e0) e1 in
  let undo := reverse_map_equality W T a b prefix in
  let prefixed_f := prefixed_return W T a b c prefix f in
  let prefixed_g := prefixed_return W T a b c prefix g in
  let added := chi_map_paste_congruence W T b a c undo undo left right
    (reflT (eqm W T b a) undo) unprefixed in
  let left_normal := PullbackConeComparison.square_chain W T b c f prefixed_f prefixed_g
    (reverse_comparison W T b c prefixed_f f (cancel_prefix W T a b c prefix f)) added in
  PullbackConeComparison.square_chain W T b c f prefixed_g g left_normal (cancel_prefix W T a b c prefix g).

Local Definition proof W T a b c d r l z ab cd br dr ar cl rl rz lz square right_match left_match :=
  let given := cylinder_endpoint_chain W T a b d ab
    (cylinder_endpoint_chain W T b z d br (reverse_map_equality W T d z dr)) in
  let standard := cylinder_endpoint_chain W T a c d (three (mH W T) a r l c ar rl cl) cd in
  let first := cylinder_endpoint_chain W T a b z ab br in
  let returning := cylinder_endpoint_chain W T r l z rl lz in
  let precomparison := PullbackConeComparison.square_chain W T a z first (cylinder_endpoint_chain W T a d z given dr)
    (cylinder_endpoint_chain W T a d z standard dr) (supplied W T a b d z ab br dr)
    (chi_map_paste_congruence W T a d z given standard dr dr square (reflT (eqm W T d z) dr)) in
  let comparison := PullbackConeComparison.square_chain W T a z first (cylinder_endpoint_chain W T a d z standard dr)
    (cylinder_endpoint_chain W T a r z ar returning) precomparison (ordinary W T a c d r l z cd dr ar cl rl lz left_match) in
  trim W T a r z first ar rz returning right_match comparison.
Local Definition template :=
  proof (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12)
    (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 54 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma template_typed : derivable [] (j_tm (tel_ctx parameters) template template_type).
Proof. apply (run_at_sound [] 60 69 _ _ context_typed). vm_compute. reflexivity. Qed.

Definition chi_coordinate_triangle_return W T a b c d r l z ab cd br dr ar cl rl rz lz square right_match left_match :=
  template[! [left_match; right_match; square; lz; rz; rl; cl; ar; dr; br; cd; ab; z; l; r; d; c; b; a; T; W]].

Theorem chi_coordinate_triangle_return_typed Sigma Gamma W T a b c d r l z ab cd br dr ar cl rl rz lz square right_match left_match :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma r (mapT W T)) -> derivable Sigma (j_tm Gamma l (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma ab (eqm W T a b)) -> derivable Sigma (j_tm Gamma cd (eqm W T c d)) ->
  derivable Sigma (j_tm Gamma br (eqm W T b z)) -> derivable Sigma (j_tm Gamma dr (eqm W T d z)) ->
  derivable Sigma (j_tm Gamma ar (eqm W T a r)) -> derivable Sigma (j_tm Gamma cl (eqm W T c l)) ->
  derivable Sigma (j_tm Gamma rl (eqm W T r l)) -> derivable Sigma (j_tm Gamma rz (eqm W T r z)) ->
  derivable Sigma (j_tm Gamma lz (eqm W T l z)) ->
  derivable Sigma (j_tm Gamma square (route_type W T a b c d r l z ab cd br dr ar cl rl rz lz)) ->
  derivable Sigma (j_tm Gamma right_match (right_type W T a b r z ab br ar rz)) ->
  derivable Sigma (j_tm Gamma left_match (left_type W T c d l z cd dr cl lz)) ->
  derivable Sigma (j_tm Gamma
    (chi_coordinate_triangle_return W T a b c d r l z ab cd br dr ar cl rl rz lz square right_match left_match)
    (type_of W T r l z rl rz lz)).
Proof.
  intros registry W_type T_type a_type b_type c_type d_type r_type l_type z_type ab_type cd_type br_type dr_type
    ar_type cl_type rl_type rz_type lz_type square_type right_match_type left_match_type.
  set (args := [left_match; right_match; square; lz; rz; rl; cl; ar; dr; br; cd; ab; z; l; r; d; c; b; a; T; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx parameters))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ context_typed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  exact (substitute_complete_term Sigma registry _ _ _ _ _ input (derivable_registry_extension [] Sigma _ template_typed)).
Qed.
