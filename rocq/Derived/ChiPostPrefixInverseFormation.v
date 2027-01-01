(* Posting the inverse of a moved prefix agrees with inverting the posted comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping
  EqualityTelescopeFormation FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations
  Presupposition ProductProjectionTyping PullbackEndpointProjectionPasting PullbackLiftTotalArrow ResultTypeFormation
  RunSound SphereBridgeTyping SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiPostReturnLoops ChiRestrictionEquation ChiTriangleTransportCancellation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := post_lift_cell.
Local Abbreviation path := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Local Definition parameters variance side :=
  let W := v 0 in let E := v 1 in let A := v 2 in let a := v 3 in let l := v 4 in let d := v 5 in let e := v 6 in
  let B := v 7 in let b := v 8 in let r := v 9 in let D := v 10 in let F := v 11 in
  let X := v 12 in let p := v 13 in let rest := v 14 in let orig := v 15 in
  ChiPostReturnLoops.path_parameters ++
  [mapT W E; mapT W E; eqm W E B b; eqm W E B B; eqq W E B B D (reflT (mapT W E) B);
   star; mapT E X; arrv variance side W E a b; arrv variance side W E A B;
   eqT (arrv variance side W E A B) (move variance side W E a b A B l r rest) orig;
   source_type W E A a l d; eqT (source_type W E A a l d) (v 17) (source_loop W E A a l d e);
   source_type W E B b r D; eqT (source_type W E B b r D) (v 19) (source_loop W E B b r D F);
   posted_type W E A a l d X p; eqT (posted_type W E A a l d X p) (v 21) (posted_loop W E A a l d e X p);
   posted_type W E B b r D X p; eqT (posted_type W E B b r D X p) (v 23) (posted_loop W E B b r D F X p)].

Definition post_prefix_inverse_type variance side W E A a l d B b r D X p rest orig forward source_a source_b posted_a posted_b :=
  let LA := ChiPostReturnLoops.back W E A a l d in
  let RB := ChiPostReturnLoops.back W E B b r D in
  let inverse := reverse_transport_readout variance side W E A B a b LA RB l r rest orig forward
    source_a source_b in
  let on q := thenm W E X q p in
  let ap := on a in let bp := on b in let AP := on A in let BP := on B in
  let l' := path W E X p A a l in let r' := path W E X p B b r in
  let L' := path W E X p a A LA in let R' := path W E X p b B RB in
  let pref := post variance side W E X a b rest p in
  let new_pref := post variance side W E X A B orig p in
  let pref_forward := ChiRestrictionEquation.prefix_comparison variance side W E X p a b A B l r rest orig forward in
  let pref_back := ChiRestrictionEquation.prefix_comparison variance side W E X p A B a b LA RB orig rest inverse in
  let expected := reverse_transport_readout variance side W X AP BP ap bp L' R' l' r' pref new_pref pref_forward
    posted_a posted_b in
  eqT (eqT (arrv variance side W X ap bp) (move variance side W X AP BP ap bp L' R' new_pref) pref)
    pref_back expected.


Local Definition template variance side := post_prefix_inverse_type variance side
  (v 24) (v 23) (v 22) (v 21) (v 20) (v 19) (v 17) (v 16) (v 15) (v 14) (v 12) (v 11)
  (v 10) (v 9) (v 8) (v 7) (v 5) (v 3) (v 1).

Definition post_prefix_inverse variance side W E A a l d e B b r D F X p rest orig forward
    source_a cmp_a source_b cmp_b posted_a cmp_posted_a posted_b cmp_posted_b :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [cmp_posted_b; posted_b; cmp_posted_a; posted_a; cmp_b; source_b; cmp_a; source_a;
     forward; orig; rest; p; X; F; D; r; b; B; e; d; l; a; A; E; W].

Local Lemma back_typed Sigma Gamma W E A a l d :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma d (eqm W E A A)) ->
  derivable Sigma (j_tm Gamma (ChiPostReturnLoops.back W E A a l d) (eqm W E a A)).
Proof.
  intros W_type E_type A_type a_type l_type d_type.
  unfold ChiPostReturnLoops.back.
  apply cylinder_endpoint_chain_typed; try assumption.
  now apply reverse_map_equality_typed.
Qed.

Local Definition posted_prefix_type variance side W E X p a b A B l r rest orig :=
  eqT (arrv variance side W X (thenm W E X A p) (thenm W E X B p))
    (move variance side W X (thenm W E X a p) (thenm W E X b p) (thenm W E X A p) (thenm W E X B p)
      (path W E X p A a l) (path W E X p B b r) (post variance side W E X a b rest p))
    (post variance side W E X A B orig p).

Lemma posted_prefix_typed Sigma Gamma variance side W E X p a b A B l r rest orig forward :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma rest (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma orig (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma forward (moved_prefix_equality variance side W E a b A B l r rest orig)) ->
  derivable Sigma (j_tm Gamma (ChiRestrictionEquation.prefix_comparison variance side W E X p a b A B l r rest orig forward)
    (posted_prefix_type variance side W E X p a b A B l r rest orig)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type A_type B_type l_type r_type rest_type orig_type forward_type.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X a b A B l r rest p
    W_type E_type X_type a_type b_type A_type B_type l_type r_type rest_type p_type) as commute.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _ registry commute) as (center & left).
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E a b A B l r rest
    W_type E_type a_type b_type A_type B_type l_type r_type rest_type) as moved.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E X p A B _ orig forward
    W_type E_type X_type p_type A_type B_type moved orig_type forward_type) as post_forward.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _ registry post_forward) as (_ & right).
  pose proof (thenm_typed Sigma Gamma W E X A p W_type E_type X_type A_type p_type) as post_A.
  pose proof (thenm_typed Sigma Gamma W E X B p W_type E_type X_type B_type p_type) as post_B.
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X _ _ _ _ _ _ _
    W_type X_type post_A post_B center left right commute post_forward).
Qed.

Local Lemma post_prefix_inverse_type_formed Sigma Gamma variance side W E A a l d B b r D X p rest orig forward
    source_a source_b posted_a posted_b :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma B (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma d (eqm W E A A)) -> derivable Sigma (j_tm Gamma D (eqm W E B B)) ->
  derivable Sigma (j_tm Gamma rest (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma orig (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma forward (moved_prefix_equality variance side W E a b A B l r rest orig)) ->
  derivable Sigma (j_tm Gamma source_a (source_type W E A a l d)) ->
  derivable Sigma (j_tm Gamma source_b (source_type W E B b r D)) ->
  derivable Sigma (j_tm Gamma posted_a (posted_type W E A a l d X p)) ->
  derivable Sigma (j_tm Gamma posted_b (posted_type W E B b r D X p)) ->
  derivable Sigma (j_ty Gamma (post_prefix_inverse_type variance side W E A a l d B b r D X p rest orig forward
    source_a source_b posted_a posted_b)).
Proof.
  intros registry W_type E_type X_type p_type A_type a_type B_type b_type l_type r_type d_type D_type
    rest_type orig_type forward_type source_a_type source_b_type posted_a_type posted_b_type.
  pose proof (back_typed Sigma Gamma W E A a l d W_type E_type A_type a_type l_type d_type) as inverse_l.
  pose proof (back_typed Sigma Gamma W E B b r D W_type E_type B_type b_type r_type D_type) as inverse_r.
  pose proof (reverse_transport_readout_typed variance side W E A B a b _ _ l r rest orig forward source_a source_b
    Sigma Gamma registry W_type E_type A_type B_type a_type b_type inverse_l inverse_r l_type r_type rest_type
    forward_type source_a_type source_b_type) as inverse.
  pose proof (posted_prefix_typed Sigma Gamma variance side W E X p a b A B l r rest orig forward
    registry W_type E_type X_type p_type a_type b_type A_type B_type l_type r_type rest_type orig_type forward_type) as left_forward.
  pose proof (posted_prefix_typed Sigma Gamma variance side W E X p A B a b _ _ orig rest _
    registry W_type E_type X_type p_type A_type B_type a_type b_type inverse_l inverse_r orig_type rest_type inverse) as left.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as image_a.
  pose proof (thenm_typed Sigma Gamma W E X b p W_type E_type X_type b_type p_type) as image_b.
  pose proof (thenm_typed Sigma Gamma W E X A p W_type E_type X_type A_type p_type) as image_A.
  pose proof (thenm_typed Sigma Gamma W E X B p W_type E_type X_type B_type p_type) as image_B.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X A a l p
    registry W_type E_type X_type A_type a_type l_type p_type) as image_l.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X B b r p
    registry W_type E_type X_type B_type b_type r_type p_type) as image_r.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X a A _ p
    registry W_type E_type X_type a_type A_type inverse_l p_type) as image_inverse_l.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X b B _ p
    registry W_type E_type X_type b_type B_type inverse_r p_type) as image_inverse_r.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X a b rest p
    registry W_type E_type X_type a_type b_type rest_type p_type) as image_rest.
  pose proof (reverse_transport_readout_typed variance side W X _ _ _ _ _ _ _ _ _ _ _ posted_a posted_b Sigma Gamma
    registry W_type X_type image_A image_B image_a image_b image_inverse_l image_inverse_r image_l image_r image_rest
    left_forward posted_a_type posted_b_type) as right.
  unfold post_prefix_inverse_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry left)) left right).
Qed.

Lemma template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 145 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  unfold template.
  apply post_prefix_inverse_type_formed; [exact no_definitions|..].
  all: try (match goal with |- derivable _ (j_tm _ (var ?index) _) =>
    apply (variable_derivable [] D index (nth index D star)); [exact formed|reflexivity]
    end).
  all: destruct variance, side.
  all: match goal with |- derivable _ (j_tm _ (var ?index) _) =>
    apply (variable_derivable [] D index (nth index D star)); [exact formed|reflexivity]
    end.
Qed.
