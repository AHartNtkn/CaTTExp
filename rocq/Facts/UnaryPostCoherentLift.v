(* Postcomposition with an equivalence lifts an arbitrary prescribed unary map path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  ProductProjectionTyping PullbackConeComparison SphereBridgeTyping UnaryArrowTransport
  UnaryLiftPathAlgebra UnaryPathAlgebra UnaryPathCancellation UnaryPostNormalization.

Local Opaque thenm postc glue reverse_map_equality unary_post_retraction.
Section Lift.
Context (W A B f g l r x y h : tm).
Local Definition F := fun a => thenm W A B a f.
Local Definition G := fun b => thenm W B A b g.
Local Definition apF a b p := term (postc (Cel (Hm W A a b) p) B f).
Local Definition apG a b p := term (postc (Cel (Hm W B a b) p) A g).
Local Definition composeA := cylinder_endpoint_chain W A.
Local Definition composeB := cylinder_endpoint_chain W B.
Local Definition reverseA := reverse_map_equality W A.
Local Definition reverseB := reverse_map_equality W B.
Local Definition unit t := unary_post_retraction W A B f g l t.
Local Definition counit t := unary_post_retraction W B A g f r t.
Local Definition before_x := reverseA (G (F x)) x (unit x).
Local Definition before_y := reverseA (G (F y)) y (unit y).
Local Definition source_path := apF x (G (F x)) before_x.
Local Definition target_path := apF y (G (F y)) before_y.
Local Definition return_x := counit (F x).
Local Definition return_y := counit (F y).
Local Definition normalized :=
  composeB (F (G (F x))) (F x) (F (G (F y))) (reverseB (F x) (F (G (F x))) source_path)
    (composeB (F x) (F y) (F (G (F y))) h target_path).
Local Definition after_target :=
  composeB (F (G (F x))) (F (G (F y))) (F y) normalized return_y.
Local Definition adjust :=
  composeB (F x) (F (G (F x))) (F y) (reverseB (F (G (F x))) (F x) return_x) after_target.
Local Definition lifted := apG (F x) (F y) adjust.
Local Definition posted_lifted := apF (G (F x)) (G (F y)) lifted.
Local Definition target_tail := reverseB (F y) (F (G (F y))) target_path.

Definition unary_post_coherent_lift :=
  composeA x (G (F x)) y before_x
    (composeA (G (F x)) (G (F y)) y lifted (reverseA y (G (F y)) before_y)).

Local Definition nat := unary_post_retraction_naturality W B A g f r (F x) (F y) adjust.
Local Definition posted_with_return :=
  composeB (F (G (F x))) (F (G (F y))) (F y) posted_lifted return_y.
Local Definition adjust_with_return := composeB (F (G (F x))) (F x) (F y) return_x adjust.
Local Definition cancel :=
  unary_path_cancel_head W B (F (G (F x))) (F x) (F y) return_x after_target.
Local Definition agree_appended :=
  PullbackConeComparison.square_chain W B (F (G (F x))) (F y) posted_with_return adjust_with_return after_target nat cancel.
Local Definition agree_normalized :=
  unary_path_compare_prefix W B (F (G (F x))) (F (G (F y))) (F y) posted_lifted normalized return_y agree_appended.
Local Definition source_tail := composeB (F (G (F x))) (F (G (F y))) (F y) posted_lifted target_tail.
Local Definition normalized_tail := composeB (F (G (F x))) (F (G (F y))) (F y) normalized target_tail.
Local Definition posted_word := composeB (F x) (F (G (F x))) (F y) source_path source_tail.
Local Definition normalized_word := composeB (F x) (F (G (F x))) (F y) source_path normalized_tail.
Local Definition replace_tail :=
  unary_path_head_congruence W B (F (G (F x))) (F (G (F y))) (F y) posted_lifted normalized target_tail agree_normalized.
Local Definition replace_word :=
  unary_path_tail_congruence W B (F x) (F (G (F x))) (F y) source_path source_tail normalized_tail replace_tail.
Local Definition post_lift :=
  unary_post_conjugation W A B x (G (F x)) (G (F y)) y f before_x lifted before_y.
Local Definition reduce_normalized :=
  unary_path_conjugation_return W B (F x) (F (G (F x))) (F (G (F y))) (F y) source_path target_path h.
Definition unary_post_coherent_lift_agrees :=
  PullbackConeComparison.square_chain W B (F x) (F y) (apF x y unary_post_coherent_lift) posted_word h post_lift
    (PullbackConeComparison.square_chain W B (F x) (F y) posted_word normalized_word h replace_word reduce_normalized).

Theorem unary_post_coherent_lift_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ g (mapT B A)) ->
  derivable Σ (j_tm Γ l (eqm A A (thenm A B A f g) (id_ob A))) ->
  derivable Σ (j_tm Γ r (eqm B B (thenm B A B g f) (id_ob B))) ->
  derivable Σ (j_tm Γ x (mapT W A)) -> derivable Σ (j_tm Γ y (mapT W A)) ->
  derivable Σ (j_tm Γ h (eqm W B (F x) (F y))) ->
  derivable Σ (j_tm Γ unary_post_coherent_lift (eqm W A x y)) /\
  derivable Σ (j_tm Γ unary_post_coherent_lift_agrees
    (eqq W B (F x) (F y) (apF x y unary_post_coherent_lift) h)).
Proof.
  intros reg Wt At Bt ft gt lt rt xt yt ht.
  assert (F_t : forall a, derivable Σ (j_tm Γ a (mapT W A)) -> derivable Σ (j_tm Γ (F a) (mapT W B))).
  { intros a atype. exact (thenm_typed _ _ _ _ _ _ _ Wt At Bt atype ft). }
  assert (G_t : forall a, derivable Σ (j_tm Γ a (mapT W B)) -> derivable Σ (j_tm Γ (G a) (mapT W A))).
  { intros a atype. exact (thenm_typed _ _ _ _ _ _ _ Wt Bt At atype gt). }
  pose proof (F_t _ xt) as Fx.
  pose proof (F_t _ yt) as Fy.
  pose proof (G_t _ Fx) as GFx.
  pose proof (G_t _ Fy) as GFy.
  pose proof (F_t _ GFx) as FGFx.
  pose proof (F_t _ GFy) as FGFy.
  pose proof (unary_post_retraction_typed W A B f g l Σ Γ x reg Wt At Bt xt ft gt lt) as unit_x.
  pose proof (unary_post_retraction_typed W A B f g l Σ Γ y reg Wt At Bt yt ft gt lt) as unit_y.
  pose proof (unary_post_retraction_typed W B A g f r Σ Γ (F x) reg Wt Bt At Fx gt ft rt) as counit_x.
  pose proof (unary_post_retraction_typed W B A g f r Σ Γ (F y) reg Wt Bt At Fy gt ft rt) as counit_y.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt At GFx xt unit_x) as before_xt.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt At GFy yt unit_y) as before_yt.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt At Bt xt GFx before_xt ft) as source_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt At Bt yt GFy before_yt ft) as target_t.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Bt Fx FGFx source_t) as reverse_source_t.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Bt FGFx Fx counit_x) as reverse_return_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt Fx Fy FGFy ht target_t) as norm_tail_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt FGFx Fx FGFy reverse_source_t norm_tail_t) as normalized_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt FGFx FGFy Fy normalized_t counit_y) as after_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt Fx FGFx Fy reverse_return_t after_t) as adjust_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt Bt At Fx Fy adjust_t gt) as lifted_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt At Bt GFx GFy lifted_t ft) as posted_lifted_t.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt At yt GFy before_yt) as reverse_before_yt.
  pose proof (cylinder_endpoint_chain_typed _ _ W A _ _ _ _ _ Wt At GFx GFy yt lifted_t reverse_before_yt) as lifted_tail_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W A _ _ _ _ _ Wt At xt GFx yt before_xt lifted_tail_t) as lift_t.
  split; [exact lift_t|].
  pose proof (unary_post_retraction_naturality_typed W B A g f r Σ Γ (F x) (F y) adjust
    reg Wt Bt At Fx Fy gt ft adjust_t rt) as natural_t.
  pose proof (unary_path_cancel_head_typed Σ Γ W B _ _ _ _ _ Wt Bt FGFx Fx Fy counit_x after_t) as cancel_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt FGFx FGFy Fy posted_lifted_t counit_y) as posted_return_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt FGFx Fx Fy counit_x adjust_t) as adjust_return_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W B _ _ _ _ _ _ _
    Wt Bt FGFx Fy posted_return_t adjust_return_t after_t natural_t cancel_t) as appended_t.
  pose proof (unary_path_compare_prefix_typed W B _ _ _ _ _ _ _ Σ Γ
    Wt Bt FGFx FGFy Fy posted_lifted_t normalized_t counit_y appended_t) as agree_t.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Bt Fy FGFy target_t) as target_tail_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt FGFx FGFy Fy posted_lifted_t target_tail_t) as source_tail_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt FGFx FGFy Fy normalized_t target_tail_t) as normalized_tail_t.
  pose proof (unary_path_head_congruence_typed Σ Γ W B _ _ _ _ _ _ _
    Wt Bt FGFx FGFy Fy posted_lifted_t normalized_t target_tail_t agree_t) as replace_tail_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ W B _ _ _ _ _ _ _
    Wt Bt Fx FGFx Fy source_t source_tail_t normalized_tail_t replace_tail_t) as replace_word_t.
  pose proof (unary_post_conjugation_typed Σ Γ W A B _ _ _ _ f _ _ _
    Wt At Bt xt GFx GFy yt ft before_xt lifted_t before_yt) as post_lift_t.
  pose proof (unary_path_conjugation_return_typed Σ Γ W B _ _ _ _ _ _ _
    Wt Bt Fx FGFx FGFy Fy source_t target_t ht) as reduce_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt At Bt xt yt lift_t ft) as posted_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt Fx FGFx Fy source_t source_tail_t) as word_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W B _ _ _ _ _ Wt Bt Fx FGFx Fy source_t normalized_tail_t) as normal_word_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W B _ _ _ _ _ _ _
    Wt Bt Fx Fy word_t normal_word_t ht replace_word_t reduce_t) as word_agreement.
  exact (PullbackConeComparison.square_chain_typed Σ Γ W B _ _ _ _ _ _ _
    Wt Bt Fx Fy posted_t word_t ht post_lift_t word_agreement).
Qed.
End Lift.
