From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CoherenceSound RunSound SubstitutionJudgment CanonicalCylinderPostcomposition
  ContractionReflexivityTyping CylinderEvaluationPostcomposition LiftArrowTransformEquations Presupposition
  PullbackConeComparison ResultTypeFormation SolveLeftSquare TermFormation UnaryArrowTransport
  CanonicalCylinderEndpointCancellation CylinderEndpointPostcompositionCoherences ProductProjectionTyping
  PullbackConeReadout PullbackConeSquareEndpointRebase PullbackFormation PullbackSquareProjectionRestriction
  SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping UnaryMapEquations.
From CaTTExp.Derived Require ChiCoordinateTriangleReturn ChiPostMapPasting FamilyChiReverseLeftPosting.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping ProductProjectionTyping
  Presupposition PullbackSquareProjectionRestriction RunSound SubstitutionJudgment SelfPullCellCoherences
  SelfPullPasteFormation SelfPullSupportingCoherences TermFormation UnaryArrowTransport
  CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition PullbackConeComparison
  PullbackConeReadout PullbackEndpointProjectionPasting PullbackFormation ResidualFormation
  ResultTypeFormation SelfPullProjectionCoherences SphereBridgeTyping.
From CaTTExp.Derived Require Import ChiProjectedPullbackReturn ChiConeStructures ChiLeftInverse
  ChiRestrictionCoordinates ChiRestrictionEquation ChiRightCoordinatePathTransport ChiRightRestriction
  ChiRightUnrestrictionOfMap ChiRightUnrestrictionPathCongruence ChiRightUnrestrictionPullback
  ChiRightUnrestrictionPullbackUnit.

Module ChiPullbackPrecompositionSquare.
(* Assemble two projection squares and compare the transported coordinate. *)
Import Judgments.
Import CoherenceSound RunSound SubstitutionJudgment CanonicalCylinderPostcomposition ContractionReflexivityTyping CylinderEvaluationPostcomposition LiftArrowTransformEquations Presupposition PullbackConeComparison ResultTypeFormation SolveLeftSquare TermFormation UnaryArrowTransport.
Import ChiCoordinateTriangleReturn ChiPostMapPasting.
Import FamilyChiReverseLeftPosting.
Import ChiReverseCoordinatePaste.
Import ListNotations.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation join := PullbackConeComparison.square_chain.
Local Abbreviation congruent := chi_map_paste_congruence.

Local Definition path_refl W T a b p := reflT (eqm W T a b) p.

Local Abbreviation v := var.
Lemma reverse_comparison_typed Sigma Gamma W T a b l r path :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma l (eqm W T a b)) -> derivable Sigma (j_tm Gamma r (eqm W T a b)) ->
  derivable Sigma (j_tm Gamma path (eqq W T a b l r)) ->
  derivable Sigma (j_tm Gamma (ChiCoordinateTriangleReturn.reverse_comparison W T a b l r path) (eqq W T a b r l)).
Proof.
  intros W_type T_type a_type b_type l_type r_type path_type.
  set (D := tel_ctx ChiCoordinateTriangleReturn.reversal_parameters).
  set (C := eqq (v 6) (v 5) (v 4) (v 3) (v 1) (v 2)).
  set (args := [path;r;l;b;a;T;W]).
  assert (formed : derivable [] (j_ty D C)).
  { apply (run_sound [] 45 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^args]))).
  pose proof (derivable_registry_extension [] Sigma _ formed) as template.
  apply reflexivity_apply_coherence; [exact template|apply (coherent_b_sound 40); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Associativity.
Context (W T a b c d p q r : tm).
Local Definition lhs := chain W T a c d (chain W T a b c p q) r.
Local Definition tail := chain W T b c d q r.
Local Definition rhs := chain W T a b d p tail.
Local Definition associate :=
  reverse_coordinate_paste W T a b c d p q r tail rhs (path_refl W T b d tail) (path_refl W T a d rhs).
Local Definition associate_back :=
  ChiCoordinateTriangleReturn.reverse_comparison W T a d lhs rhs associate.

Local Lemma associate_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T c d)) ->
  derivable Sigma (j_tm Gamma associate (eqq W T a d lhs rhs)) /\
  derivable Sigma (j_tm Gamma associate_back (eqq W T a d rhs lhs)).
Proof.
  intros registry W_type T_type a_type b_type c_type d_type p_type q_type r_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W T b c d q r
    W_type T_type b_type c_type d_type q_type r_type) as tail_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W T a b d p tail
    W_type T_type a_type b_type d_type p_type tail_type) as rhs_type.
  pose proof (reverse_coordinate_paste_typed Sigma Gamma W T a b c d p q r tail rhs _ _
    W_type T_type a_type b_type c_type d_type p_type q_type r_type tail_type rhs_type
    (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T b d tail registry tail_type)
    (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T a d rhs registry rhs_type)) as forward.
  split; [exact forward|].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forward)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & lhs_type & _ & _).
  exact (reverse_comparison_typed Sigma Gamma W T a d lhs rhs _
    W_type T_type a_type d_type lhs_type rhs_type forward).
Qed.
End Associativity.

Section Square.
Context (W T a b c d e f p q r l0 r0 l1 r1 l r' s0 s1 sl sr : tm).
Local Abbreviation left := (chain W T a c e l0 l1).
Local Abbreviation right := (chain W T b d f r0 r1).
Local Abbreviation first_a := (chain W T a b d p r0).
Local Abbreviation first_b := (chain W T a c d l0 q).
Local Abbreviation second_a := (chain W T c d f q r1).
Local Abbreviation second_b := (chain W T c e f l1 r).
Local Abbreviation A := (chain W T a b f p r').
Local Abbreviation B := (chain W T a b f p right).
Local Abbreviation C := (chain W T a d f first_a r1).
Local Abbreviation D := (chain W T a d f first_b r1).
Local Abbreviation E := (chain W T a c f l0 second_a).
Local Abbreviation F := (chain W T a c f l0 second_b).
Local Abbreviation G := (chain W T a e f left r).
Local Abbreviation I := (chain W T a e f l r).
Local Definition together :=
  join W T a f A B I
    (congruent W T a b f p p r' right (path_refl W T a b p) sr)
    (join W T a f B C I (associate_back W T a b d f p r0 r1)
      (join W T a f C D I (congruent W T a d f first_a first_b r1 r1 s0 (path_refl W T d f r1))
        (join W T a f D E I (associate W T a c d f l0 q r1)
          (join W T a f E F I (congruent W T a c f l0 l0 second_a second_b (path_refl W T a c l0) s1)
            (join W T a f F G I (associate_back W T a c e f l0 l1 r)
              (congruent W T a e f left l r r
                (ChiCoordinateTriangleReturn.reverse_comparison W T a e l left sl) (path_refl W T e f r))))))).
Local Abbreviation inverse := (reverse_map_equality W T a e l).
Local Abbreviation transport := (chain W T e b f (chain W T e a b inverse p) r').
Local Abbreviation nested := (chain W T e a f inverse A).

Definition chi_pullback_precomposition_square_type := eqq W T e f transport r.
Definition chi_pullback_precomposition_square :=
  join W T e f transport nested r (associate W T e a b f inverse p r')
    (solve_left W T a e f l A r together).

Theorem chi_pullback_precomposition_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma e (mapT W T)) -> derivable Sigma (j_tm Gamma f (mapT W T)) ->
  derivable Sigma (j_tm Gamma p (eqm W T a b)) -> derivable Sigma (j_tm Gamma q (eqm W T c d)) ->
  derivable Sigma (j_tm Gamma r (eqm W T e f)) ->
  derivable Sigma (j_tm Gamma l0 (eqm W T a c)) -> derivable Sigma (j_tm Gamma r0 (eqm W T b d)) ->
  derivable Sigma (j_tm Gamma l1 (eqm W T c e)) -> derivable Sigma (j_tm Gamma r1 (eqm W T d f)) ->
  derivable Sigma (j_tm Gamma l (eqm W T a e)) -> derivable Sigma (j_tm Gamma r' (eqm W T b f)) ->
  derivable Sigma (j_tm Gamma s0 (eqq W T a d first_a first_b)) ->
  derivable Sigma (j_tm Gamma s1 (eqq W T c f second_a second_b)) ->
  derivable Sigma (j_tm Gamma sl (eqq W T a e l left)) ->
  derivable Sigma (j_tm Gamma sr (eqq W T b f r' right)) ->
  derivable Sigma (j_tm Gamma chi_pullback_precomposition_square chi_pullback_precomposition_square_type).
Proof.
  intros registry W_type T_type a_type b_type c_type d_type e_type f_type p_type q_type r_type
    l0_type r0_type l1_type r1_type l_type r'_type s0_type s1_type sl_type sr_type.
  pose proof (fun a b c p q => cylinder_endpoint_chain_typed Sigma Gamma W T a b c p q W_type T_type) as paste.
  pose proof (fun a b c d p q r => associate_typed W T a b c d p q r Sigma Gamma registry W_type T_type) as assoc.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T a b p registry p_type) as p_refl.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T a c l0 registry l0_type) as l0_refl.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T d f r1 registry r1_type) as r1_refl.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T e f r registry r_type) as r_refl.
  pose proof (paste a c e l0 l1 a_type c_type e_type l0_type l1_type) as left_type.
  pose proof (paste b d f r0 r1 b_type d_type f_type r0_type r1_type) as right_type.
  pose proof (paste a b d p r0 a_type b_type d_type p_type r0_type) as first_a_type.
  pose proof (paste a c d l0 q a_type c_type d_type l0_type q_type) as first_b_type.
  pose proof (paste c d f q r1 c_type d_type f_type q_type r1_type) as second_a_type.
  pose proof (paste c e f l1 r c_type e_type f_type l1_type r_type) as second_b_type.
  pose proof (paste a b f p r' a_type b_type f_type p_type r'_type) as A_type.
  pose proof (paste a b f p right a_type b_type f_type p_type right_type) as B_type.
  pose proof (paste a d f first_a r1 a_type d_type f_type first_a_type r1_type) as C_type.
  pose proof (paste a d f first_b r1 a_type d_type f_type first_b_type r1_type) as D_type.
  pose proof (paste a c f l0 second_a a_type c_type f_type l0_type second_a_type) as E_type.
  pose proof (paste a c f l0 second_b a_type c_type f_type l0_type second_b_type) as F_type.
  pose proof (paste a e f left r a_type e_type f_type left_type r_type) as G_type.
  pose proof (paste a e f l r a_type e_type f_type l_type r_type) as I_type.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T a b f p p r' right _ _
    W_type T_type a_type b_type f_type p_type p_type r'_type right_type p_refl sr_type) as AB.
  destruct (assoc a b d f p r0 r1 a_type b_type d_type f_type p_type r0_type r1_type) as (_ & BC).
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T a d f first_a first_b r1 r1 _ _
    W_type T_type a_type d_type f_type first_a_type first_b_type r1_type r1_type s0_type r1_refl) as CD.
  destruct (assoc a c d f l0 q r1 a_type c_type d_type f_type l0_type q_type r1_type) as (DE & _).
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T a c f l0 l0 second_a second_b _ _
    W_type T_type a_type c_type f_type l0_type l0_type second_a_type second_b_type l0_refl s1_type) as EF.
  destruct (assoc a c e f l0 l1 r a_type c_type e_type f_type l0_type l1_type r_type) as (_ & FG).
  pose proof (reverse_comparison_typed Sigma Gamma W T a e l left sl
    W_type T_type a_type e_type l_type left_type sl_type) as left_back.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T a e f left l r r _ _
    W_type T_type a_type e_type f_type left_type l_type r_type r_type left_back r_refl) as GI.
  pose proof (fun x y z h j =>
    PullbackConeComparison.square_chain_typed Sigma Gamma W T a f x y z h j W_type T_type a_type f_type)
    as join_af.
  pose proof (join_af F G I _ _ F_type G_type I_type FG GI) as FI.
  pose proof (join_af E F I _ _ E_type F_type I_type EF FI) as EI.
  pose proof (join_af D E I _ _ D_type E_type I_type DE EI) as DI.
  pose proof (join_af C D I _ _ C_type D_type I_type CD DI) as CI.
  pose proof (join_af B C I _ _ B_type C_type I_type BC CI) as BI.
  pose proof (join_af A B I _ _ A_type B_type I_type AB BI) as AI.
  pose proof (solve_left_typed Sigma Gamma W T a e f l A r _ registry
    W_type T_type a_type e_type f_type l_type A_type r_type AI) as cancel.
  pose proof (reverse_map_equality_typed Sigma Gamma W T a e l W_type T_type a_type e_type l_type) as inverse_type.
  destruct (assoc e a b f inverse p r' e_type a_type b_type f_type inverse_type p_type r'_type) as (reassociate & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry reassociate)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & transport_type & nested_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T e f transport nested r _ _
    W_type T_type e_type f_type transport_type nested_type r_type reassociate cancel).
Qed.
End Square.
End ChiPullbackPrecompositionSquare.

Module ChiPullbackPrecompositionWitness.
(* Read the precomposition of a pullback lift as a compatible triple of cone data. *)
Import Judgments.
Import CanonicalCylinderEndpointCancellation CanonicalCylinderPostcomposition ContractionReflexivityTyping CylinderEndpointPostcompositionCoherences CylinderEvaluationPostcomposition Presupposition ProductProjectionTyping PullbackConeReadout PullbackConeSquareEndpointRebase PullbackFormation PullbackSquareProjectionRestriction SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping ResultTypeFormation TermFormation UnaryMapEquations.
Import ChiCoordinateTriangleReturn ChiPostMapPasting.
Import ChiPullbackPrecompositionSquare.
Import ListNotations.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation post := CylinderEndpointPostcompositionCoherences.post_eq.
Local Opaque thenm assoc3 wh postc glue.

Section Precompose.
Context (E S X p t W V g a b z : tm).
Local Abbreviation P := (pull_sg E S X p t).
Local Abbreviation U := (gen P 0).
Local Abbreviation e := (gen P 1).
Local Abbreviation q := (gen P 2).
Local Abbreviation k := (into_pull E S X p t V a b z).
Local Abbreviation f := (thenm W V U g k).
Local Abbreviation delta := (reflT (mapT W U) f).
Local Abbreviation args := [z;b;a;V].
Local Abbreviation e_k := (thenm V U E k e).
Local Abbreviation q_k := (thenm V U S k q).
Local Abbreviation old_e := (thenm W U E f e).
Local Abbreviation old_q := (thenm W U S f q).
Local Abbreviation mid_e := (thenm W V E g e_k).
Local Abbreviation mid_q := (thenm W V S g q_k).
Local Abbreviation new_e := (thenm W V E g a).
Local Abbreviation new_q := (thenm W V S g b).
Local Abbreviation L0 := (thenm W E X old_e p).
Local Abbreviation R0 := (thenm W S X old_q t).
Local Abbreviation L1 := (thenm W E X mid_e p).
Local Abbreviation R1 := (thenm W S X mid_q t).
Local Abbreviation L2 := (thenm W E X new_e p).
Local Abbreviation R2 := (thenm W S X new_q t).
Local Abbreviation at_f := (pullback_cone_readout_square E S X p t W f).
Local Abbreviation at_k := (PullbackSquareProjectionRestriction.ordinary_cone_square E S X p t V a b z).
Local Abbreviation at_mid := (restricted_given_square W V E S X g e_k q_k p t at_k).
Local Abbreviation at_given := (restricted_given_square W V E S X g a b p t z).
Local Definition map_change Z v :=
  let before := thenm W U Z f v in
  let after := thenm W V Z g (thenm V U Z k v) in
  chain W Z before before after (post W U Z f f delta v) (assoc3 W V U Z g k v).
Local Abbreviation first0 := (map_change E e).
Local Abbreviation second0 := (map_change S q).
Local Abbreviation first1 := (wh W V E g e_k a (cone_beta P args 1)).
Local Abbreviation second1 := (wh W V S g q_k b (cone_beta P args 2)).
Definition pullback_precomposition_first := chain W E old_e mid_e new_e first0 first1.
Definition pullback_precomposition_second := chain W S old_q mid_q new_q second0 second1.
Local Abbreviation l0 := (post W E X old_e mid_e first0 p).
Local Abbreviation r0 := (post W S X old_q mid_q second0 t).
Local Abbreviation l1 := (post W E X mid_e new_e first1 p).
Local Abbreviation r1 := (post W S X mid_q new_q second1 t).
Local Abbreviation l := (post W E X old_e new_e pullback_precomposition_first p).
Local Abbreviation r := (post W S X old_q new_q pullback_precomposition_second t).
Local Abbreviation at_right := (chain W X L1 R1 R2 at_mid r1).
Local Abbreviation at_left := (chain W X L1 L2 R2 l1 at_given).
Definition pullback_precomposition_witness :=
  chi_pullback_precomposition_square W X L0 R0 L1 R1 L2 R2 at_f at_mid at_given l0 r0 l1 r1 l r
    (cone_square_endpoint_rebase W V U E S X g k f e q p t delta (gen P 3))
    (ChiCoordinateTriangleReturn.reverse_comparison W X L1 R2 at_left at_right
      (pullback_square_projection_restriction E S X p t V a b z W g))
    (chi_post_map_paste true W E X p old_e mid_e new_e first0 first1)
    (chi_post_map_paste true W S X t old_q mid_q new_q second0 second1).
Definition pullback_precomposition_witness_type :=
  chi_pullback_precomposition_square_type W X L0 R0 L2 R2 at_f at_given l r.

Theorem pullback_precomposition_witness_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma b (mapT V S)) ->
  derivable Sigma (j_tm Gamma z (eqm V X (thenm V E X a p) (thenm V S X b t))) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma g (mapT W V)) ->
  derivable Sigma (j_tm Gamma pullback_precomposition_first (eqm W E old_e new_e)) /\
  derivable Sigma (j_tm Gamma pullback_precomposition_second (eqm W S old_q new_q)) /\
  derivable Sigma (j_tm Gamma pullback_precomposition_witness pullback_precomposition_witness_type).
Proof.
  intros registry E_type S_type X_type p_type t_type V_type a_type b_type z_type W_type g_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as (q_type & universal).
  pose proof (into_pull_typed Sigma Gamma E S X p t V a b z registry
    E_type S_type X_type p_type t_type V_type a_type b_type z_type) as k_type.
  pose proof (thenm_typed Sigma Gamma W V U g k W_type V_type U_type g_type k_type) as f_type.
  pose proof (unary_map_refl_typed Sigma Gamma W U f W_type U_type f_type) as delta_type.
  pose proof (thenm_typed Sigma Gamma V U E k e V_type U_type E_type k_type e_type) as ke_type.
  pose proof (thenm_typed Sigma Gamma V U S k q V_type U_type S_type k_type q_type) as kq_type.
  pose proof (thenm_typed Sigma Gamma W U E f e W_type U_type E_type f_type e_type) as old_e_type.
  pose proof (thenm_typed Sigma Gamma W U S f q W_type U_type S_type f_type q_type) as old_q_type.
  pose proof (thenm_typed Sigma Gamma W V E g e_k W_type V_type E_type g_type ke_type) as mid_e_type.
  pose proof (thenm_typed Sigma Gamma W V S g q_k W_type V_type S_type g_type kq_type) as mid_q_type.
  pose proof (thenm_typed Sigma Gamma W V E g a W_type V_type E_type g_type a_type) as new_e_type.
  pose proof (thenm_typed Sigma Gamma W V S g b W_type V_type S_type g_type b_type) as new_q_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t V a b z true registry
    E_type S_type X_type p_type t_type V_type a_type b_type z_type) as beta_e.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t V a b z false registry
    E_type S_type X_type p_type t_type V_type a_type b_type z_type) as beta_q.
  cbv zeta in beta_e, beta_q.
  pose proof (wh_typed Sigma Gamma W V E g e_k a _ registry W_type V_type E_type g_type ke_type a_type beta_e)
    as first1_type.
  pose proof (wh_typed Sigma Gamma W V S g q_k b _ registry W_type V_type S_type g_type kq_type b_type beta_q)
    as second1_type.
  assert (change_typed : forall Z v,
    derivable Sigma (j_tm Gamma Z star) -> derivable Sigma (j_tm Gamma v (mapT U Z)) ->
    derivable Sigma (j_tm Gamma (map_change Z v)
      (eqm W Z (thenm W U Z f v) (thenm W V Z g (thenm V U Z k v))))).
  {
    intros Z v Z_type v_type.
    pose proof (thenm_typed Sigma Gamma W U Z f v W_type U_type Z_type f_type v_type) as before.
    pose proof (thenm_typed Sigma Gamma V U Z k v V_type U_type Z_type k_type v_type) as at_k_type.
    pose proof (thenm_typed Sigma Gamma W V Z g _ W_type V_type Z_type g_type at_k_type) as after.
    unfold map_change. eapply cylinder_endpoint_chain_typed; try eassumption.
    - exact (sphere_post_equation_typed Sigma Gamma W U Z f f delta v registry
        W_type U_type Z_type f_type f_type delta_type v_type).
    - exact (assoc3_typed Sigma Gamma W V U Z g k v W_type V_type U_type Z_type g_type k_type v_type).
  }
  pose proof (change_typed E e E_type e_type) as first0_type.
  pose proof (change_typed S q S_type q_type) as second0_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E old_e mid_e new_e first0 first1
    W_type E_type old_e_type mid_e_type new_e_type first0_type first1_type) as left_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W S old_q mid_q new_q second0 second1
    W_type S_type old_q_type mid_q_type new_q_type second0_type second1_type) as right_type.
  split; [exact left_type|]. split; [exact right_type|].
  pose proof (cone_square_endpoint_rebase_typed W V U E S X g k f e q p t delta (gen P 3) Sigma Gamma
    registry W_type V_type U_type E_type S_type X_type g_type k_type f_type e_type q_type p_type t_type delta_type universal)
    as first_square.
  pose proof (pullback_square_projection_restriction_typed E S X p t V a b z W g Sigma Gamma registry
    E_type S_type X_type p_type t_type V_type a_type b_type z_type W_type g_type) as second_square.
  unfold pullback_square_projection_restriction_type, PullbackSquareProjectionRestriction.left_route,
    PullbackSquareProjectionRestriction.right_route in second_square.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_square)) as first_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second_square)) as second_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ first_formed) as (frame0 & first_path & _ & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ second_formed) as (frame1 & left_path & right_path & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ frame0) as (_ & L0_type & _ & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ frame1) as (_ & L1_type & R2_type & _).
  pose proof (thenm_typed Sigma Gamma W S X old_q t W_type S_type X_type old_q_type t_type) as R0_type.
  pose proof (thenm_typed Sigma Gamma W S X mid_q t W_type S_type X_type mid_q_type t_type) as R1_type.
  pose proof (thenm_typed Sigma Gamma W E X new_e p W_type E_type X_type new_e_type p_type) as L2_type.
  pose proof (ChiPullbackPrecompositionSquare.reverse_comparison_typed Sigma Gamma W X L1 R2 at_left at_right _
    W_type X_type L1_type R2_type left_path right_path second_square) as second_back.
  pose proof (chi_post_map_paste_typed Sigma Gamma true W E X p old_e mid_e new_e first0 first1
    W_type E_type X_type p_type old_e_type mid_e_type new_e_type first0_type first1_type) as left_compare.
  pose proof (chi_post_map_paste_typed Sigma Gamma true W S X t old_q mid_q new_q second0 second1
    W_type S_type X_type t_type old_q_type mid_q_type new_q_type second0_type second1_type) as right_compare.
  pose proof (fun Y q Y_type q_type x y l x_type y_type l_type =>
    sphere_post_equation_typed Sigma Gamma W Y X x y l q registry W_type Y_type X_type x_type y_type l_type q_type)
    as post_typed.
  pose proof (post_typed E p E_type p_type old_e mid_e first0 old_e_type mid_e_type first0_type) as l0_type.
  pose proof (post_typed S t S_type t_type old_q mid_q second0 old_q_type mid_q_type second0_type) as r0_type.
  pose proof (post_typed E p E_type p_type mid_e new_e first1 mid_e_type new_e_type first1_type) as l1_type.
  pose proof (post_typed S t S_type t_type mid_q new_q second1 mid_q_type new_q_type second1_type) as r1_type.
  pose proof (post_typed E p E_type p_type old_e new_e pullback_precomposition_first old_e_type new_e_type left_type)
    as l_type.
  pose proof (post_typed S t S_type t_type old_q new_q pullback_precomposition_second old_q_type new_q_type right_type)
    as r_type.
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X L0 R0 R1 at_f r0 first_path) as (at_f_type & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X L1 R1 R2 at_mid r1 right_path) as (at_mid_type & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X L1 L2 R2 l1 at_given left_path) as (_ & at_given_type).
  exact (chi_pullback_precomposition_square_typed W X L0 R0 L1 R1 L2 R2 at_f at_mid at_given l0 r0 l1 r1 l r
    _ _ _ _ Sigma Gamma registry W_type X_type L0_type R0_type L1_type R1_type L2_type R2_type
    at_f_type at_mid_type at_given_type l0_type r0_type l1_type r1_type l_type r_type
    first_square second_back left_compare right_compare).
Qed.
End Precompose.
End ChiPullbackPrecompositionWitness.

Section ChiRightUnrestrictionBoundaryProofs.
(* The inverse coordinate witness for unrestricting along an arbitrary map into the restricted cone. *)
Import ListNotations.

Section Boundary.
Context (W H U V T k rho q h pi beta : tm).
Local Abbreviation from_r := (thenm H U T rho pi).
Local Abbreviation from_q := (thenm H V T q h).
Local Abbreviation t := (thenm W H V k q).
Local Abbreviation j := (thenm W H U k rho).
Local Abbreviation source := (thenm W V T t h).
Local Abbreviation target := (thenm W U T j pi).
Local Abbreviation r_mid := (thenm W H T k from_r).
Local Abbreviation q_mid := (thenm W H T k from_q).
Definition right_unrestriction_boundary :=
  reverse_map_equality W T target source (ChiProjectedPullbackReturn.compare_left_at W H U V T k rho q h pi beta).

Theorem right_unrestriction_boundary_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma k (mapT W H)) -> derivable Sigma (j_tm Gamma rho (mapT H U)) ->
  derivable Sigma (j_tm Gamma q (mapT H V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma pi (mapT U T)) ->
  derivable Sigma (j_tm Gamma beta (eqm H T from_r from_q)) ->
  derivable Sigma (j_tm Gamma right_unrestriction_boundary (eqm W T source target)).
Proof.
  intros registry W_type H_type U_type V_type T_type k_type rho_type q_type h_type pi_type beta_type.
  pose proof (thenm_typed Sigma Gamma H U T rho pi H_type U_type T_type rho_type pi_type) as from_r_type.
  pose proof (thenm_typed Sigma Gamma H V T q h H_type V_type T_type q_type h_type) as from_q_type.
  pose proof (thenm_typed Sigma Gamma W H U k rho W_type H_type U_type k_type rho_type) as j_type.
  pose proof (thenm_typed Sigma Gamma W H V k q W_type H_type V_type k_type q_type) as t_type.
  pose proof (thenm_typed Sigma Gamma W U T j pi W_type U_type T_type j_type pi_type) as target_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as source_type.
  pose proof (thenm_typed Sigma Gamma W H T k from_r W_type H_type T_type k_type from_r_type) as r_type.
  pose proof (thenm_typed Sigma Gamma W H T k from_q W_type H_type T_type k_type from_q_type) as q_mid_type.
  pose proof (assoc3_typed Sigma Gamma W H U T k rho pi W_type H_type U_type T_type k_type rho_type pi_type)
    as r_assoc.
  pose proof (assoc3_typed Sigma Gamma W H V T k q h W_type H_type V_type T_type k_type q_type h_type)
    as q_assoc.
  pose proof (wh_typed Sigma Gamma W H T k from_r from_q beta registry W_type H_type T_type k_type from_r_type from_q_type beta_type)
    as whiskered.
  unfold right_unrestriction_boundary.
  apply reverse_map_equality_typed; try assumption.
  exact (three_typed Sigma Gamma W T target r_mid q_mid source _ _ _
    W_type T_type target_type r_type q_mid_type source_type r_assoc whiskered q_assoc).
Qed.

Definition right_unrestriction_restricted_square :=
  restricted_given_square W H V U T k q rho h pi (reverse_map_equality H T from_r from_q beta).
Definition right_unrestriction_boundary_naturality_type :=
  eqq W T source target right_unrestriction_restricted_square right_unrestriction_boundary.
End Boundary.

Local Abbreviation v := var.
Local Definition swap_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);eqm (v 0) (v 1) (v 5) (v 4)].
Local Definition revwh_type W H T k a b q := eqq W T (thenm W H T k b) (thenm W H T k a)
  (wh W H T k b a (reverse_map_equality H T a b q))
  (reverse_map_equality W T (thenm W H T k a) (thenm W H T k b) (wh W H T k a b q)).
Local Definition revwh_parameters :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 1) (v 2);eqm (v 1) (v 2) (v 4) (v 5)].
Local Definition revwh_template := lower_ty 7 (revwh_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Local Definition invert_type W T a b c d l m r n := eqq W T d a
  (three (mH W T) d c b a r n l)
  (reverse_map_equality W T a d (three (mH W T) a b c d l m r)).
Local Definition invert_parameters :=
  swap_parameters ++ [eqm (v 0) (v 1) (v 4) (v 3);
    eqq (v 0) (v 1) (v 4) (v 3) (v 9) (reverse_map_equality (v 0) (v 1) (v 3) (v 4) (v 7))].
Local Definition invert_template := lower_ty 11 (invert_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)).

Local Ltac check_path_template Sigma Gamma parameters template args base :=
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^args])));
  let formed := fresh in
  assert (formed : derivable [] (j_ty (tel_ctx parameters) template)) by
    (apply (run_sound [] 65 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]);
  apply reflexivity_apply_coherence; [exact (derivable_registry_extension [] Sigma _ formed)|
    apply (coherent_b_sound 85); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (type_context _ _ _ (derivable_registry_extension [] Sigma _ formed))|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (term_context _ _ _ _ base).

Local Definition revwh W H T k a b q := coh (tel_ctx revwh_parameters) revwh_template [q;b;a;k;T;H;W].
Local Lemma revwh_typed Sigma Gamma W H T k a b q :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma k (mapT W H)) ->
  derivable Sigma (j_tm Gamma a (mapT H T)) -> derivable Sigma (j_tm Gamma b (mapT H T)) ->
  derivable Sigma (j_tm Gamma q (eqm H T a b)) ->
  derivable Sigma (j_tm Gamma (revwh W H T k a b q) (revwh_type W H T k a b q)).
Proof.
  intros W_type H_type T_type k_type a_type b_type q_type.
  check_path_template Sigma Gamma revwh_parameters revwh_template [q;b;a;k;T;H;W] W_type.
Qed.

Local Definition invert W T a b c d l m r n eq :=
  coh (tel_ctx invert_parameters) invert_template [eq;n;r;m;l;d;c;b;a;T;W].
Local Lemma invert_typed Sigma Gamma W T a b c d l m r n eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma b (mapT W T)) ->
  derivable Sigma (j_tm Gamma c (mapT W T)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma l (eqm W T a b)) -> derivable Sigma (j_tm Gamma m (eqm W T b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T d c)) -> derivable Sigma (j_tm Gamma n (eqm W T c b)) ->
  derivable Sigma (j_tm Gamma eq (eqq W T c b n (reverse_map_equality W T b c m))) ->
  derivable Sigma (j_tm Gamma (invert W T a b c d l m r n eq) (invert_type W T a b c d l m r n)).
Proof.
  intros W_type T_type a_type b_type c_type d_type l_type m_type r_type n_type eq_type.
  check_path_template Sigma Gamma invert_parameters invert_template [eq;n;r;m;l;d;c;b;a;T;W] W_type.
Qed.

Section Naturality.
Context (W H U V T k rho q h pi beta : tm).
Local Abbreviation from_r := (thenm H U T rho pi).
Local Abbreviation from_q := (thenm H V T q h).
Local Abbreviation source := (thenm W V T (thenm W H V k q) h).
Local Abbreviation target := (thenm W U T (thenm W H U k rho) pi).
Local Abbreviation r_mid := (thenm W H T k from_r).
Local Abbreviation q_mid := (thenm W H T k from_q).
Local Abbreviation left := (assoc3 W H U T k rho pi).
Local Abbreviation right := (assoc3 W H V T k q h).
Local Abbreviation posted := (wh W H T k from_r from_q beta).
Local Abbreviation posted_inverse := (wh W H T k from_q from_r (reverse_map_equality H T from_r from_q beta)).

Definition right_unrestriction_boundary_naturality :=
  invert W T target r_mid q_mid source left posted right posted_inverse (revwh W H T k from_r from_q beta).
Theorem right_unrestriction_boundary_naturality_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma H star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma k (mapT W H)) -> derivable Sigma (j_tm Gamma rho (mapT H U)) ->
  derivable Sigma (j_tm Gamma q (mapT H V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma pi (mapT U T)) ->
  derivable Sigma (j_tm Gamma beta (eqm H T from_r from_q)) ->
  derivable Sigma (j_tm Gamma right_unrestriction_boundary_naturality
    (right_unrestriction_boundary_naturality_type W H U V T k rho q h pi beta)).
Proof.
  intros registry W_type H_type U_type V_type T_type k_type rho_type q_type h_type pi_type beta_type.
  pose proof (thenm_typed Sigma Gamma H U T rho pi H_type U_type T_type rho_type pi_type) as from_r_type.
  pose proof (thenm_typed Sigma Gamma H V T q h H_type V_type T_type q_type h_type) as from_q_type.
  pose proof (thenm_typed Sigma Gamma W H U k rho W_type H_type U_type k_type rho_type) as j_type.
  pose proof (thenm_typed Sigma Gamma W H V k q W_type H_type V_type k_type q_type) as t_type.
  pose proof (thenm_typed Sigma Gamma W U T _ pi W_type U_type T_type j_type pi_type) as target_type.
  pose proof (thenm_typed Sigma Gamma W V T _ h W_type V_type T_type t_type h_type) as source_type.
  pose proof (thenm_typed Sigma Gamma W H T k from_r W_type H_type T_type k_type from_r_type) as r_type.
  pose proof (thenm_typed Sigma Gamma W H T k from_q W_type H_type T_type k_type from_q_type) as q_mid_type.
  pose proof (assoc3_typed Sigma Gamma W H U T k rho pi W_type H_type U_type T_type k_type rho_type pi_type)
    as r_assoc.
  pose proof (assoc3_typed Sigma Gamma W H V T k q h W_type H_type V_type T_type k_type q_type h_type)
    as q_assoc.
  pose proof (wh_typed Sigma Gamma W H T k from_r from_q beta registry W_type H_type T_type k_type from_r_type from_q_type beta_type)
    as whiskered.
  pose proof (reverse_map_equality_typed Sigma Gamma H T from_r from_q beta H_type T_type from_r_type from_q_type beta_type)
    as rev.
  pose proof (wh_typed Sigma Gamma W H T k from_q from_r _ registry W_type H_type T_type k_type from_q_type from_r_type rev)
    as whiskered_inverse.
  unfold right_unrestriction_boundary_naturality, right_unrestriction_boundary_naturality_type.
  exact (invert_typed Sigma Gamma W T target r_mid q_mid source left posted right posted_inverse _
    W_type T_type target_type r_type q_mid_type source_type r_assoc whiskered q_assoc whiskered_inverse
    (revwh_typed Sigma Gamma W H T k from_r from_q beta W_type H_type T_type k_type from_r_type from_q_type beta_type)).
Qed.
End Naturality.
End ChiRightUnrestrictionBoundaryProofs.

Section ChiRightUnrestrictionPrecompositionProofs.
(* Evaluate the canonical right unrestriction after an arbitrary map into the restricted cone. *)
Import ChiPullbackPrecompositionWitness.
Import ListNotations.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Precompose.
Context (variance : sign) (side : side) (E X p T u u' ell V h W k : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation q := (gen H 1).
Local Abbreviation rho := (chi_right_restriction variance side E X p T u u' ell V h).
Local Abbreviation D := (pull_sg V U T h pi).
Local Abbreviation D0 := (gen D 0).
Local Abbreviation beta := (chi_restriction_first_coordinate variance side E X p T u u' ell V h).
Local Abbreviation map_back := (right_unrestriction_pullback_map variance side E X p T u u' ell V h).
Local Abbreviation i := (right_unrestriction_pullback_section_map variance side E X p T u u' ell V h).
Local Abbreviation square := (right_unrestriction_pullback_section_square variance side E X p T u u' ell V h).
Local Abbreviation f := (thenm W H0 D0 k i).
Local Abbreviation old_t := (thenm W D0 V f (gen D 1)).
Local Abbreviation old_j := (thenm W D0 U f (gen D 2)).
Local Abbreviation old_coord := (pullback_cone_readout_square V U T h pi W f).
Local Abbreviation old_lift := (pullback_cone_readout V U T h pi W f).
Local Abbreviation new_t := (thenm W H0 V k q).
Local Abbreviation new_j := (thenm W H0 U k rho).
Local Abbreviation new_coord := (right_unrestriction_boundary W H0 U V T k rho q h pi beta).
Local Abbreviation unrestrict := (right_unrestriction_of_map variance side E X p T u u' ell V h W).
Local Abbreviation l := (pullback_precomposition_first V U T h pi W H0 k q rho square).
Local Abbreviation r := (pullback_precomposition_second V U T h pi W H0 k q rho square).
Local Abbreviation source := (thenm W V T new_t h).
Local Abbreviation target := (thenm W U T new_j pi).
Local Abbreviation transported :=
  (move_right_coordinate_right W U T pi old_j new_j source
    (move_right_coordinate_left W V T h old_t new_t (thenm W U T old_j pi) old_coord l) r).
Local Abbreviation restricted := (right_unrestriction_restricted_square W H0 U V T k rho q h pi beta).
Local Definition compared :=
  PullbackConeComparison.square_chain W T source target transported restricted new_coord
    (pullback_precomposition_witness V U T h pi W H0 k q rho square)
    (right_unrestriction_boundary_naturality W H0 U V T k rho q h pi beta).
Local Abbreviation via := (thenm W D0 H0 old_lift map_back).
Local Abbreviation initial := (thenm W D0 H0 f map_back).
Local Abbreviation readout := (pullback_cone_readout_comparison V U T h pi W f).

Definition right_unrestriction_precomposition :=
  chain W H0 initial via (unrestrict new_t new_j new_coord)
    (reverse_map_equality W H0 via initial
      (PullbackEndpointProjectionPasting.post_path W D0 H0 map_back old_lift f readout))
    (chain W H0 via (unrestrict old_t old_j old_coord) (unrestrict new_t new_j new_coord)
      (right_unrestriction_pullback_eval variance side E X p T u u' ell V h W old_t old_j old_coord)
      (right_unrestriction_path_congruence variance side E X p T u u' ell V h W old_t old_j old_coord
        new_t new_j l r new_coord compared)).
Definition right_unrestriction_precomposition_type :=
  eqm W H0 initial (unrestrict new_t new_j new_coord).

Theorem right_unrestriction_precomposition_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma k (mapT W H0)) ->
  derivable Sigma (j_tm Gamma right_unrestriction_precomposition right_unrestriction_precomposition_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type W_type k_type.
  pose proof (chi_right_restriction_typed Sigma Gamma variance side E X p T u u' ell V h
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as rho_type.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [H0] U)
    (Logic.proj2 (term_presupposition _ _ _ _ registry rho_type))) as (_ & U_type & H_types).
  pose proof (Forall_inv H_types) as H_type.
  destruct (chi_restriction_coordinates_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as (q_type & pi_type & _ & beta_type).
  pose proof (thenm_typed Sigma Gamma H0 U T rho pi H_type U_type T_type rho_type pi_type) as r_post.
  pose proof (thenm_typed Sigma Gamma H0 V T q h H_type V_type T_type q_type h_type) as q_post.
  pose proof (reverse_map_equality_typed Sigma Gamma H0 T _ _ _ H_type T_type r_post q_post beta_type) as square_type.
  pose proof (into_pull_typed Sigma Gamma V U T h pi H0 q rho square registry
    V_type U_type T_type h_type pi_type H_type q_type rho_type square_type) as i_type.
  pose proof (pull_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type) as D_type.
  pose proof (thenm_typed Sigma Gamma W H0 D0 k i W_type H_type D_type k_type i_type) as f_type.
  pose proof (pull_first_projection_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type) as d1_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma V U T h pi registry V_type U_type T_type h_type pi_type)
    as (d2_type & d3_type).
  pose proof (thenm_typed Sigma Gamma W D0 V f (gen D 1) W_type D_type V_type f_type d1_type) as old_t_type.
  pose proof (thenm_typed Sigma Gamma W D0 U f (gen D 2) W_type D_type U_type f_type d2_type) as old_j_type.
  pose proof (restricted_given_square_typed Sigma Gamma W D0 V U T f (gen D 1) (gen D 2) h pi (gen D 3)
    registry W_type D_type V_type U_type T_type f_type d1_type d2_type h_type pi_type d3_type) as old_coord_type.
  pose proof (thenm_typed Sigma Gamma W H0 V k q W_type H_type V_type k_type q_type) as new_t_type.
  pose proof (thenm_typed Sigma Gamma W H0 U k rho W_type H_type U_type k_type rho_type) as new_j_type.
  destruct (pullback_precomposition_witness_typed V U T h pi W H0 k q rho square Sigma Gamma registry
    V_type U_type T_type h_type pi_type H_type q_type rho_type square_type W_type k_type)
    as (l_type & r_type & transport_type).
  pose proof (right_unrestriction_boundary_naturality_typed W H0 U V T k rho q h pi beta Sigma Gamma registry
    W_type H_type U_type V_type T_type k_type rho_type q_type h_type pi_type beta_type) as canonical_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry transport_type)) as transport_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical_type)) as canonical_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ transport_formed) as (frame & transported_type & restricted_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ canonical_formed) as (_ & _ & new_coord_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ frame) as (_ & src_type & dst_type & _).
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T source target transported restricted new_coord _ _
    W_type T_type src_type dst_type transported_type restricted_type new_coord_type transport_type canonical_type) as compared_type.
  pose proof (right_unrestriction_path_congruence_typed variance side E X p T u u' ell V h W old_t old_j old_coord
    new_t new_j l r new_coord compared Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type
    V_type W_type h_type old_t_type old_j_type old_coord_type l_type r_type compared_type) as congruence.
  pose proof (right_unrestriction_pullback_eval_typed variance side E X p T u u' ell V h Sigma Gamma W old_t old_j old_coord
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type W_type old_t_type old_j_type old_coord_type) as evaluate.
  pose proof (right_unrestriction_of_map_typed variance side E X p T u u' ell V h D0 (gen D 1) (gen D 2)
    Sigma Gamma (gen D 3) registry E_type X_type p_type T_type u_type u'_type ell_type V_type D_type h_type
    d1_type d2_type d3_type) as back_type.
  pose proof (pullback_cone_readout_comparison_typed V U T h pi W f Sigma Gamma registry
    V_type U_type T_type h_type pi_type W_type f_type) as readout_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry readout_type)) as readout_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ readout_formed) as (_ & old_lift_type & _ & _).
  pose proof (sphere_post_equation_typed Sigma Gamma W D0 H0 old_lift f readout map_back registry
    W_type D_type H_type old_lift_type f_type readout_type back_type) as back_readout.
  pose proof (thenm_typed Sigma Gamma W D0 H0 old_lift map_back W_type D_type H_type old_lift_type back_type) as via_type.
  pose proof (thenm_typed Sigma Gamma W D0 H0 f map_back W_type D_type H_type f_type back_type) as initial_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W H0 via initial _ W_type H_type via_type initial_type back_readout)
    as back_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry congruence)) as congruence_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ congruence_formed) as (_ & old_type & new_type & _).
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W H0 via (unrestrict old_t old_j old_coord)
    (unrestrict new_t new_j new_coord) _ _ W_type H_type via_type old_type new_type evaluate congruence) as tail.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W H0 initial via (unrestrict new_t new_j new_coord) _ _
    W_type H_type initial_type via_type new_type back_comparison tail).
Qed.

Section Recovery.
Context (section_path : tm).
Local Abbreviation composite := (thenm H0 D0 H0 i map_back).
Local Abbreviation associated := (thenm W H0 H0 k composite).
Local Abbreviation with_unit := (thenm W H0 H0 k (id_ob H0)).
Definition right_unrestriction_section_type := eqm H0 H0 composite (id_ob H0).
Definition right_unrestriction_from_section :=
  chain W H0 (unrestrict new_t new_j new_coord) initial k
    (reverse_map_equality W H0 initial (unrestrict new_t new_j new_coord) right_unrestriction_precomposition)
    (chain_three_maps W H0 initial associated with_unit k
      (assoc3 W H0 D0 H0 k i map_back)
      (wh W H0 H0 k composite (id_ob H0) section_path)
      (unit_r W H0 k)).
Definition right_unrestriction_from_section_type := eqm W H0 (unrestrict new_t new_j new_coord) k.

Theorem right_unrestriction_from_section_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma k (mapT W H0)) ->
  derivable Sigma (j_tm Gamma section_path right_unrestriction_section_type) ->
  derivable Sigma (j_tm Gamma right_unrestriction_from_section right_unrestriction_from_section_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type W_type k_type section_type.
  destruct (right_unrestriction_pullback_section_data_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type)
    as (H_type & D_type & i_type & back_type & _).
  pose proof (right_unrestriction_precomposition_typed Sigma Gamma registry E_type X_type p_type
    T_type u_type u'_type ell_type V_type h_type W_type k_type) as precomposed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry precomposed)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & initial_type & unrestrict_type & _).
  pose proof (thenm_typed Sigma Gamma H0 D0 H0 i map_back H_type D_type H_type i_type back_type) as composite_type.
  pose proof (object_identity_typed Sigma Gamma H0 H_type) as id_type.
  pose proof (thenm_typed Sigma Gamma W H0 H0 k composite W_type H_type H_type k_type composite_type)
    as associated_type.
  pose proof (thenm_typed Sigma Gamma W H0 H0 k (id_ob H0) W_type H_type H_type k_type id_type) as with_unit_type.
  pose proof (assoc3_typed Sigma Gamma W H0 D0 H0 k i map_back W_type H_type D_type H_type k_type i_type back_type)
    as associate_type.
  pose proof (wh_typed Sigma Gamma W H0 H0 k composite (id_ob H0) section_path registry W_type H_type H_type
    k_type composite_type id_type section_type) as whisker_type.
  pose proof (unit_r_typed Sigma Gamma W H0 k W_type H_type k_type) as unit_type.
  pose proof (chain_three_maps_typed Sigma Gamma W H0 initial associated with_unit k _ _ _
    W_type H_type initial_type associated_type with_unit_type k_type associate_type whisker_type unit_type) as tail.
  pose proof (reverse_map_equality_typed Sigma Gamma W H0 initial _ _ W_type H_type initial_type
    unrestrict_type precomposed) as reverse_type.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W H0 _ initial k _ _
    W_type H_type unrestrict_type initial_type k_type reverse_type tail).
Qed.
End Recovery.
End Precompose.
End ChiRightUnrestrictionPrecompositionProofs.
