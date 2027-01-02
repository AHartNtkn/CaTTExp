(* The directed readout respects a higher comparison of the precomposition paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition CanonicalCylinderPostcomposition
  DirectedEndpointTransportLaws DirectedArrowEquality RestrictedLiftProjection SphereBridgeTyping DirectedPrecompositionEquality DirectedLiftTransportComposition FibrationUnaryWhiskering LiftArrowTransformEquations
  Presupposition EqualityTelescopeFormation ResidualFormation ResultTypeFormation SelfPullSupportingCoherences ProductProjectionTyping PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation TypedRenaming UnaryPathAlgebra
  UnaryWhiskPathCongruence.
From CaTTExp.Facts Require Import DirectedTransportIdentityPasting UnaryPostPathIdentity UnaryPathHeadIdentity
  ConeSubstitution DirectedPostcompositionEquality SelfPullDataSubstitution DiagonalPathSubstitution NamedTermSubstitution PasteSubstitution SourceSubstitution
  UnaryArrowTransport UnaryWhiskeringEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.

Section Readout.
Context (variance : sign) (side : side)
  (W U X f g a b o z gamma arrow left right old : tm).
Local Definition fa := thenm W U X f a.
Local Definition fb := thenm W U X f b.
Local Definition ga := thenm W U X g a.
Local Definition gb := thenm W U X g b.
Local Definition actual := pre_lift_cell variance side W U X f a b gamma.
Local Definition at_g := pre_lift_cell variance side W U X g a b gamma.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side W X.
Local Definition base := move o z ga gb left right arrow.
Local Definition post x h := term (postc (Cel (Hm W U f g) h) X x).
Local Definition ap h := chain W X fa ga o (post a h) left.
Local Definition bp h := chain W X fb gb z (post b h) right.
Local Definition result h := move o z fa fb (ap h) (bp h) arrow.
Local Definition first h := move ga gb fa fb (post a h) (post b h) at_g.
Local Definition second h := move ga gb fa fb (post a h) (post b h) base.
Local Definition edge := directed_arrow_equality_chain variance side W X fa fb.
Local Definition eq1 h := directed_precomposition_equality variance side W U X f g h a b gamma.
Local Definition eq2 h := lift_transport_arrow_equation variance side W X ga gb fa fb
  (post a h) (post b h) at_g base old.
Local Definition eq3 h := lift_endpoint_transport_composition variance side W X o z ga gb fa fb arrow
  left right (post a h) (post b h).
Local Definition readout h :=
  edge actual (second h) (result h) (edge actual (first h) (second h) (eq1 h) (eq2 h)) (eq3 h).
Local Definition cap p q e x y beta :=
  unary_path_head_congruence W X (thenm W U X f x) (thenm W U X g x) y
    (post x p) (post x q) beta (unary_post_path_congruence W U X f g x p q e).
Local Definition chord p q e :=
  directed_endpoint_transport_congruence variance side W X o z fa fb (ap p) (bp p) (ap q) (bp q) arrow arrow
    (cap p q e a o left) (cap p q e b z right) (reflT (arrv variance side W X o z) arrow).
Definition directed_precomposition_readout_naturality_type p q e :=
  eqT (eqT (arrv variance side W X fa fb) actual (result q))
    (edge actual (result p) (result q) (readout p) (chord p q e)) (readout q).
End Readout.

Section Formation.
Local Opaque thenm postc pre glue PullbackLiftTotalArrow.move_lift_leg.
Context (variance : sign) (side : side)
  (W U X f g a b o z gamma arrow left right old p q e : tm).
Local Lemma readout_naturality_data Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W U)) -> derivable Σ (j_tm Γ g (mapT W U)) ->
  derivable Σ (j_tm Γ a (mapT U X)) -> derivable Σ (j_tm Γ b (mapT U X)) ->
  derivable Σ (j_tm Γ o (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ gamma (arrv variance side U X a b)) ->
  derivable Σ (j_tm Γ arrow (arrv variance side W X o z)) ->
  derivable Σ (j_tm Γ left (eqm W X (ga W U X g a) o)) ->
  derivable Σ (j_tm Γ right (eqm W X (gb W U X g b) z)) ->
  derivable Σ (j_tm Γ old (eqT (arrv variance side W X (ga W U X g a) (gb W U X g b))
    (at_g variance side W U X g a b gamma) (base variance side W U X g a b o z arrow left right))) ->
  derivable Σ (j_tm Γ p (eqm W U f g)) -> derivable Σ (j_tm Γ q (eqm W U f g)) ->
  derivable Σ (j_tm Γ e (eqq W U f g p q)) ->
  derivable Σ (j_ty Γ (directed_precomposition_readout_naturality_type variance side W U X f g a b o z gamma arrow left right old p q e)) /\
  derivable Σ (j_tm Γ (readout variance side W U X f g a b o z gamma arrow left right old p)
    (eqT (arrv variance side W X (fa W U X f a) (fb W U X f b))
      (actual variance side W U X f a b gamma) (result variance side W U X f g a b o z arrow left right p))) /\
  derivable Σ (j_tm Γ (ap W U X f g a o left p) (eqm W X (fa W U X f a) o)) /\
  derivable Σ (j_tm Γ (bp W U X f g b z right p) (eqm W X (fb W U X f b) z)).
Proof.
  intros registry Wt Ut Xt ft gt atype bt ot zt gammat mt lt rt oldt pt qt ht.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt ft atype) as fat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt ft bt) as fbt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt gt atype) as gat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt gt bt) as gbt.
  assert (all_readouts : forall h, derivable Σ (j_tm Γ h (eqm W U f g)) ->
    derivable Σ (j_tm Γ (readout variance side W U X f g a b o z gamma arrow left right old h)
      (eqT (arrv variance side W X (fa W U X f a) (fb W U X f b))
        (actual variance side W U X f a b gamma) (result variance side W U X f g a b o z arrow left right h))) /\
    derivable Σ (j_tm Γ (ap W U X f g a o left h) (eqm W X (fa W U X f a) o)) /\
    derivable Σ (j_tm Γ (bp W U X f g b z right h) (eqm W X (fb W U X f b) z))).
  { intros h htype.
    pose proof (sphere_post_equation_typed Σ Γ W U X f g h a registry Wt Ut Xt ft gt htype atype) as lht.
    pose proof (sphere_post_equation_typed Σ Γ W U X f g h b registry Wt Ut Xt ft gt htype bt) as rht.
    pose proof (directed_precomposition_equality_typed Σ Γ variance side W U X f g h a b gamma
      Wt Ut Xt ft gt htype atype bt gammat) as e1.
    pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X (ga W U X g a) (gb W U X g b)
      (fa W U X f a) (fb W U X f b) _ _ _ _ old registry Wt Xt gat gbt fat fbt lht rht oldt) as e2.
    pose proof (lift_endpoint_transport_composition_typed Σ Γ variance side W X o z (ga W U X g a)
      (gb W U X g b) (fa W U X f a) (fb W U X f b) arrow left right _ _ Wt Xt ot zt gat gbt fat fbt mt lt rt lht rht) as e3.
    pose proof (RestrictedLiftProjection.chain_typed_from_equations variance side W Σ Γ X _ _
      _ _ _ _ _ registry Wt Xt fat fbt e1 e2) as joined.
    split.
    - exact (RestrictedLiftProjection.chain_typed_from_equations variance side W Σ Γ X _ _
        _ _ _ _ _ registry Wt Xt fat fbt joined e3).
    - exact (conj (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Xt fat gat ot lht lt)
        (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Xt fbt gbt zt rht rt)). }
  destruct (all_readouts p pt) as [pr [pa pb]].
  destruct (all_readouts q qt) as [qr [qa qb]].
  assert (cap_t : forall x y beta, derivable Σ (j_tm Γ x (mapT U X)) ->
    derivable Σ (j_tm Γ (thenm W U X f x) (mapT W X)) ->
    derivable Σ (j_tm Γ (thenm W U X g x) (mapT W X)) ->
    derivable Σ (j_tm Γ y (mapT W X)) -> derivable Σ (j_tm Γ beta (eqm W X (thenm W U X g x) y)) ->
    derivable Σ (j_tm Γ (cap W U X f g p q e x y beta)
      (eqq W X (thenm W U X f x) y (chain W X (thenm W U X f x) (thenm W U X g x) y (post W U X f g x p) beta)
        (chain W X (thenm W U X f x) (thenm W U X g x) y (post W U X f g x q) beta)))).
  { intros x y beta xt fxt gxt yt betat.
    pose proof (unary_post_path_congruence_typed Σ Γ W U X f g x p q e Wt Ut Xt ft gt xt pt qt ht) as post_t.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry post_t)) as post_type.
    apply typed_cell_endpoints in post_type as [first_t second_t].
    exact (unary_path_head_congruence_typed Σ Γ W X _ _ _ _ _ _ _ Wt Xt fxt gxt yt first_t second_t betat post_t). }
  pose proof (directed_arrow_refl_typed Σ Γ variance side W X o z arrow registry mt) as id.
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ variance side W X o z
    (fa W U X f a) (fb W U X f b) _ _ _ _ arrow arrow _ _ _
    Wt Xt ot zt fat fbt pa pb qa qb mt mt (cap_t a o left atype fat gat ot lt) (cap_t b z right bt fbt gbt zt rt) id) as act.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations variance side W Σ Γ X _ _
    _ _ _ _ _ registry Wt Xt fat fbt pr act) as pasted.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry qr)) as shell.
  unfold directed_precomposition_readout_naturality_type.
  exact (conj (equality_type_formation_at_last_gap _ _ _ _ _ shell pasted qr) (conj pr (conj pa pb))).
Qed.
End Formation.

Section Centre.
Context (variance : sign) (side : side)
  (W U X f g a b o z gamma arrow left right old p : tm).
Local Definition identity := reflT (eqm W U f g) p.
Local Definition src := fa W U X f a.
Local Definition dst := fb W U X f b.
Local Definition lp := ap W U X f g a o left p.
Local Definition rp := bp W U X f g b z right p.
Local Definition orig := readout variance side W U X f g a b o z gamma arrow left right old p.
Local Definition actual_arrow := actual variance side W U X f a b gamma.
Local Definition capl := cap W U X f g p p identity a o left.
Local Definition capr := cap W U X f g p p identity b z right.
Local Definition identity_at x y beta :=
  unary_path_head_identity W X (thenm W U X f x) (thenm W U X g x) y (post W U X f g x p) beta
    (unary_post_path_congruence W U X f g x p p identity) (unary_post_path_identity W U X f g x p).

Definition directed_precomposition_readout_naturality_centre :=
  directed_transport_identity_pasting variance side W X o z src dst lp rp arrow actual_arrow orig capl capr
    (identity_at a o left) (identity_at b z right).

Theorem directed_precomposition_readout_naturality_centre_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W U)) -> derivable Σ (j_tm Γ g (mapT W U)) ->
  derivable Σ (j_tm Γ a (mapT U X)) -> derivable Σ (j_tm Γ b (mapT U X)) ->
  derivable Σ (j_tm Γ o (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ gamma (arrv variance side U X a b)) ->
  derivable Σ (j_tm Γ arrow (arrv variance side W X o z)) ->
  derivable Σ (j_tm Γ left (eqm W X (ga W U X g a) o)) ->
  derivable Σ (j_tm Γ right (eqm W X (gb W U X g b) z)) ->
  derivable Σ (j_tm Γ old (eqT (arrv variance side W X (ga W U X g a) (gb W U X g b))
    (at_g variance side W U X g a b gamma) (base variance side W U X g a b o z arrow left right))) ->
  derivable Σ (j_tm Γ p (eqm W U f g)) ->
  derivable Σ (j_tm Γ directed_precomposition_readout_naturality_centre
    (directed_precomposition_readout_naturality_type variance side W U X f g a b o z gamma arrow left right old p p identity)).
Proof.
  intros registry Wt Ut Xt ft gt atype bt ot zt gammat mt lt rt oldt pt.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W U f g p registry pt) as refl.
  destruct (readout_naturality_data variance side W U X f g a b o z gamma arrow left right old p p _
    Σ Γ registry Wt Ut Xt ft gt atype bt ot zt gammat mt lt rt oldt pt pt refl) as (_ & orig_t & lp_t & rp_t).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt ft atype) as src_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt ft bt) as dst_t.
  pose proof (pre_lift_cell_typed Σ Γ variance side W U X f a b gamma registry Wt Ut Xt ft atype bt gammat)
    as actual_typed.
  assert (cap_data : forall x y beta,
    derivable Σ (j_tm Γ x (mapT U X)) -> derivable Σ (j_tm Γ y (mapT W X)) ->
    derivable Σ (j_tm Γ beta (eqm W X (thenm W U X g x) y)) ->
    let xy := thenm W U X f x in
    let path := chain W X xy (thenm W U X g x) y (post W U X f g x p) beta in
    let tile := cap W U X f g p p identity x y beta in
    derivable Σ (j_tm Γ tile (eqq W X xy y path path)) /\
    derivable Σ (j_tm Γ (identity_at x y beta)
      (eqT (eqq W X xy y path path) tile (reflT (eqm W X xy y) path)))).
  { intros x y beta xt yt betat.
    pose proof (unary_post_path_identity_typed Σ Γ W U X f g x p Wt Ut Xt ft gt xt pt) as id.
    pose proof (unary_post_path_congruence_typed Σ Γ W U X f g x p p _ Wt Ut Xt ft gt xt pt pt refl) as cap_post_t.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry cap_post_t)) as cap_post_type.
    apply typed_cell_endpoints in cap_post_type as [post_t _].
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt ft xt) as fxt.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt gt xt) as gxt.
    pose proof (unary_path_head_identity_typed Σ Γ W X _ _ y _ beta _ _ Wt Xt fxt gxt yt post_t betat cap_post_t id)
      as id_at.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry id_at)) as id_at_type.
    apply typed_cell_endpoints in id_at_type as [tile_t _].
    exact (conj tile_t id_at). }
  destruct (cap_data a o left atype ot lt) as [capl_t il].
  destruct (cap_data b z right bt zt rt) as [capr_t ir].
  exact (directed_transport_identity_pasting_typed Σ Γ variance side W X o z src dst lp rp arrow actual_arrow orig capl capr _ _
    Wt Xt ot zt src_t dst_t lp_t rp_t mt actual_typed orig_t capl_t capr_t il ir).
Qed.
End Centre.
Local Lemma edge_sub rho variance side W X a b z w u l r :
  sub rho (directed_arrow_equality_chain variance side W X a b z w u l r) =
  directed_arrow_equality_chain variance side (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho z) (sub rho w) (sub rho u) (sub rho l) (sub rho r).
Proof. unfold directed_arrow_equality_chain, directed_arrow_equality_reverse, LaxCommaProjectionTransport.chain.
  rewrite !subst_gencoh. cbn [sub_args List.map]. rewrite subst_gencoh. cbn [sub_args List.map]. rewrite subst_reflT. now destruct variance. Qed.

Local Lemma chord_sub rho variance side W X o z a b l r l0 r0 m n el er em :
  sub rho (directed_endpoint_transport_congruence variance side W X o z a b l r l0 r0 m n el er em) =
  directed_endpoint_transport_congruence variance side (sub rho W) (sub rho X) (sub rho o) (sub rho z) (sub rho a) (sub rho b) (sub rho l) (sub rho r) (sub rho l0) (sub rho r0) (sub rho m) (sub rho n) (sub rho el) (sub rho er) (sub rho em).
Proof. unfold directed_endpoint_transport_congruence. now rewrite subst_gencoh. Qed.

Local Lemma compose_sub rho variance side W X o z a b a0 b0 m l r l0 r0 :
  sub rho (lift_endpoint_transport_composition variance side W X o z a b a0 b0 m l r l0 r0) =
  lift_endpoint_transport_composition variance side (sub rho W) (sub rho X) (sub rho o) (sub rho z) (sub rho a) (sub rho b) (sub rho a0) (sub rho b0) (sub rho m) (sub rho l) (sub rho r) (sub rho l0) (sub rho r0).
Proof. destruct variance; unfold lift_endpoint_transport_composition, DirectedEndpointTransportComposition.directed_endpoint_transport_composition; now rewrite subst_gencoh. Qed.

Local Lemma pre_compare_sub rho variance side W U X f g p a b m :
  sub rho (directed_precomposition_equality variance side W U X f g p a b m) =
  directed_precomposition_equality variance side (sub rho W) (sub rho U) (sub rho X) (sub rho f) (sub rho g) (sub rho p) (sub rho a) (sub rho b) (sub rho m).
Proof. reflexivity. Qed.

Local Lemma head_congruence_sub rho W X a b c p q r e :
  sub rho (unary_path_head_congruence W X a b c p q r e) =
  unary_path_head_congruence (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c) (sub rho p) (sub rho q) (sub rho r) (sub rho e).
Proof. unfold unary_path_head_congruence. now rewrite subst_gencoh. Qed.

Local Lemma post_congruence_sub rho W U X a b f p q e :
  sub rho (unary_post_path_congruence W U X a b f p q e) =
  unary_post_path_congruence (sub rho W) (sub rho U) (sub rho X) (sub rho a) (sub rho b) (sub rho f) (sub rho p) (sub rho q) (sub rho e).
Proof. unfold unary_post_path_congruence. now rewrite subst_gencoh. Qed.

Lemma directed_precomposition_readout_naturality_type_substitution rho variance side W U X f g a b o z gamma arrow left right old p q e :
  sub_ty rho (directed_precomposition_readout_naturality_type variance side W U X f g a b o z gamma arrow left right old p q e) =
  directed_precomposition_readout_naturality_type variance side
    (sub rho W) (sub rho U) (sub rho X) (sub rho f) (sub rho g) (sub rho a) (sub rho b) (sub rho o) (sub rho z)
    (sub rho gamma) (sub rho arrow) (sub rho left) (sub rho right) (sub rho old) (sub rho p) (sub rho q) (sub rho e).
Proof.
  cbv beta iota zeta delta [directed_precomposition_readout_naturality_type edge readout eq1 eq2 eq3 chord cap result
    first second actual at_g base bp ap fa fb ga gb move post chain lift_transport_arrow_equation].
  rewrite !subst_eqT, ?edge_sub, ?chord_sub, ?pre_compare_sub, ?compose_sub.
  rewrite ?head_congruence_sub, ?post_congruence_sub, ?DirectedPostcompositionEquality.move_lift_leg_substitution.
  rewrite ?UnaryWhiskeringEquations.pre_lift_cell_substitution.
  unfold cylinder_endpoint_chain. rewrite ?subst_glue, ?subst_mH, ?subst_reflT.
  cbn [sub_args List.map].
  rewrite ?DiagonalPathSubstitution.post_equation_substitution, ?subst_thenm.
  destruct variance; reflexivity.
Qed.
