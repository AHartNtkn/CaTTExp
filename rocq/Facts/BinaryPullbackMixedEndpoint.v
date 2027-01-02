(* Both binary mixed routes have the same endpoint observation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryMixedEndpointRectangle BinaryMixedEndpointSquare BinaryPostcompositionComparisons
  BinaryPostcompositionTyping BinaryPullbackSquareEndpoint BinaryPullbackSquarePath CylinderEndpointBinaryChain
  CanonicalCylinderPostcomposition CylinderEndpointPostcompositionCoherences CylinderEndpointProjection CylinderPostcomposition CylinderEvaluationPostcomposition.
From CaTTExp.Facts Require Import ContractionReflexivity EqualityTelescopeFormation PostedMixedEndpointLeg Presupposition ProductProjectionTyping PullbackSquareAt
  PullbackSquareAtPath ResultTypeFormation SelfPullSupportingCoherences SphereBridgeTyping TensorUnit UnaryArrowTransport.

Module P := BinaryPullbackSquareEndpoint.
Module R := BinaryPullbackSquarePath.
Module C := CylinderEndpointBinaryChain.
Module N := CylinderEndpointPostcompositionCoherences.
Module H := PullbackSquareAtPath.
Section Mixed.
Context (s : side) (W J U E S X e q p t sq m n z m_beta n_beta pe pq j : tm).
Local Abbreviation A := (P.A s W J).
Local Abbreviation B := (P.B s W J).
Local Abbreviation inputs := (CylinderEndpointProjection.shape s W J).
Local Abbreviation ev Y x := (CylinderEndpointProjection.evaluate s W J Y x j).
Local Abbreviation ap Y x y k := (CylinderEndpointProjection.evaluated_equation s W J Y x y k j).
Local Abbreviation post := (CylinderPostcomposition.post s W J).
Local Abbreviation edge Y e0 x := (post U Y x e0).
Local Abbreviation face Y e0 p0 x := (post Y X (edge Y e0 x) p0).
Local Abbreviation edge_beta Y e0 x := (cylinder_post_endpoint s W J U Y x e0 j).
Local Abbreviation face_beta Y e0 p0 x := (cylinder_post_endpoint s W J Y X (edge Y e0 x) p0 j).
Local Definition post_eq Y Z x y k f := term (postc (Cel (Hm W Y x y) k) Z f).
Local Definition local_end Y e0 x := thenm W U Y (ev U x) e0.
Local Definition common Y e0 := thenm W U Y z e0.
Local Definition local_flat Y e0 p0 x := thenm W Y X (local_end Y e0 x) p0.
Local Definition local_beta Y e0 x beta := post_eq U Y (ev U x) z beta e0.
Local Definition inner_beta Y e0 p0 x :=
  post_eq Y X (ev Y (edge Y e0 x)) (local_end Y e0 x) (edge_beta Y e0 x) p0.
Local Definition to_flat Y e0 p0 x :=
  cylinder_endpoint_chain W X (ev X (face Y e0 p0 x)) (thenm W Y X (ev Y (edge Y e0 x)) p0)
    (local_flat Y e0 p0 x) (face_beta Y e0 p0 x) (inner_beta Y e0 p0 x).
Local Definition to_common Y e0 p0 x beta :=
  PostedMixedEndpointLeg.to_center W Y X p0 (common Y e0) (ev X (face Y e0 p0 x))
    (ev Y (edge Y e0 x)) (local_end Y e0 x)
    (face_beta Y e0 p0 x) (edge_beta Y e0 x) (local_beta Y e0 x beta).
Local Definition edge_end Y e0 x beta :=
  cylinder_endpoint_chain W Y (ev Y (edge Y e0 x)) (local_end Y e0 x) (common Y e0)
    (edge_beta Y e0 x) (local_beta Y e0 x beta).
Local Definition edge_type Y e0 k :=
  eqq W Y (ev Y (edge Y e0 m)) (ev Y (edge Y e0 n)) (ap Y (edge Y e0 m) (edge Y e0 n) k)
    (cylinder_endpoint_chain W Y (ev Y (edge Y e0 m)) (common Y e0) (ev Y (edge Y e0 n))
      (edge_end Y e0 m m_beta) (reverse_map_equality W Y (ev Y (edge Y e0 n)) (common Y e0) (edge_end Y e0 n n_beta))).
Local Definition posted Y e0 p0 k := N.binary_post_eq_at s W J Y X (edge Y e0 m) (edge Y e0 n) k p0.
Local Definition leg_obs Y e0 p0 k := ap X (face Y e0 p0 m) (face Y e0 p0 n) (posted Y e0 p0 k).
Local Definition leg_calc Y e0 p0 k normalized :=
  posted_mixed_endpoint_leg W Y X p0 (common Y e0) (ev Y (edge Y e0 m)) (ev Y (edge Y e0 n))
    (local_end Y e0 m) (local_end Y e0 n) (ev X (face Y e0 p0 m)) (ev X (face Y e0 p0 n))
    (face_beta Y e0 p0 m) (face_beta Y e0 p0 n) (edge_beta Y e0 m) (edge_beta Y e0 n)
    (local_beta Y e0 m m_beta) (local_beta Y e0 n n_beta) (ap Y (edge Y e0 m) (edge Y e0 n) k)
    (leg_obs Y e0 p0 k) normalized (cylinder_endpoint_post_eq s W J Y X (edge Y e0 m) (edge Y e0 n) k p0 j).

Local Abbreviation l x := (face E e p x).
Local Abbreviation r x := (face S q t x).
Local Abbreviation square x := (binary_pullback_square_path A B U E S X e q p t sq x).
Local Definition square_obs x := ap X (l x) (r x) (square x).
Local Definition square_calc x beta :=
  binary_mixed_endpoint_square W X (ev X (l x)) (ev X (r x)) (local_flat E e p x) (local_flat S q t x)
    (thenm W E X (common E e) p) (thenm W S X (common S q) t)
    (to_flat E e p x) (to_flat S q t x)
    (post_eq E X (local_end E e x) (common E e) (local_beta E e x beta) p)
    (post_eq S X (local_end S q x) (common S q) (local_beta S q x beta) t)
    (pullback_square_at W U E S X z e q p t sq)
    (pullback_square_at W U E S X (ev U x) e q p t sq) (square_obs x)
    (pullback_square_at_path W U E S X e q p t sq (ev U x) z beta)
    (binary_pullback_square_endpoint s W J U E S X e q p t sq x j).
Local Definition route first := binary_pullback_square_path_route A B U E S X e q p t sq m n pe pq first.
Local Definition obs first := ap X (l m) (r n) (route first).

Definition binary_pullback_mixed_endpoint_type :=
  eqq W X (ev X (l m)) (ev X (r n)) (obs true) (obs false).

Definition binary_pullback_mixed_endpoint normalize_e normalize_s :=
  binary_mixed_endpoint_rectangle W X (ev X (l m)) (ev X (l n)) (ev X (r m)) (ev X (r n))
    (thenm W E X (common E e) p) (thenm W S X (common S q) t)
    (to_common E e p m m_beta) (to_common E e p n n_beta)
    (to_common S q t m m_beta) (to_common S q t n n_beta)
    (pullback_square_at W U E S X z e q p t sq)
    (leg_obs E e p pe) (leg_obs S q t pq) (square_obs m) (square_obs n) (obs true) (obs false)
    (leg_calc E e p pe normalize_e) (leg_calc S q t pq normalize_s) (square_calc m m_beta) (square_calc n n_beta)
    (cylinder_endpoint_binary_chain s W J X (l m) (l n) (r n) (posted E e p pe) (square n) j)
    (cylinder_endpoint_binary_chain s W J X (l m) (r m) (r n) (square m) (posted S q t pq) j).

Local Lemma route_shape first :
  route first =
  if first then C.binary_chain s W J X (l m) (l n) (r n) (posted E e p pe) (square n)
  else C.binary_chain s W J X (l m) (r m) (r n) (square m) (posted S q t pq).
Proof.
  unfold route, binary_pullback_square_path_route, R.posted_E, R.posted_S, R.chain, R.left, R.right, R.on_E, R.on_S, posted.
  assert (post_shape : forall Y Z x f, post Y Z x f = binary_comp A B Y Z x f) by (intros; now destruct s).
  rewrite !post_shape.
  now destruct s, first.
Qed.

Local Lemma common_shape Y e0 p0 x beta :
  to_common Y e0 p0 x beta =
  cylinder_endpoint_chain W X (ev X (face Y e0 p0 x)) (local_flat Y e0 p0 x)
    (thenm W Y X (common Y e0) p0) (to_flat Y e0 p0 x)
    (post_eq Y X (local_end Y e0 x) (common Y e0) (local_beta Y e0 x beta) p0).
Proof.
  unfold to_common, PostedMixedEndpointLeg.to_center, PostedMixedEndpointLeg.image, PostedMixedEndpointLeg.post,
    to_flat, inner_beta, local_flat, common, post_eq.
  reflexivity.
Qed.

Local Lemma square_outer_shape x :
  binary_pullback_square_endpoint_type s W J U E S X e q p t sq x j =
  eqq W X (ev X (l x)) (ev X (r x)) (square_obs x)
    (BinaryMixedEndpointSquare.conjugate W X (ev X (l x)) (ev X (r x))
      (local_flat E e p x) (local_flat S q t x) (to_flat E e p x) (to_flat S q t x)
      (pullback_square_at W U E S X (ev U x) e q p t sq)).
Proof.
  unfold binary_pullback_square_endpoint_type, P.actual, P.desired, P.to_E, P.to_S,
    P.at_, P.l, P.r, P.l', P.r', P.ep, P.qp, P.post, P.beta,
    BinaryMixedEndpointSquare.conjugate, BinaryMixedEndpointSquare.chain, BinaryMixedEndpointSquare.reverse,
    to_flat, inner_beta, local_flat, local_end, post_eq, square_obs.
  reflexivity.
Qed.

Local Lemma square_inner_shape x beta :
  pullback_square_at_path_type W U E S X e q p t sq (ev U x) z beta =
  eqq W X (local_flat E e p x) (local_flat S q t x)
    (pullback_square_at W U E S X (ev U x) e q p t sq)
    (BinaryMixedEndpointSquare.conjugate W X (local_flat E e p x) (local_flat S q t x)
      (thenm W E X (common E e) p) (thenm W S X (common S q) t)
      (post_eq E X (local_end E e x) (common E e) (local_beta E e x beta) p)
      (post_eq S X (local_end S q x) (common S q) (local_beta S q x beta) t)
      (pullback_square_at W U E S X z e q p t sq)).
Proof.
  unfold pullback_square_at_path_type, H.square, H.left, H.right, H.post.
  unfold BinaryMixedEndpointSquare.conjugate, local_flat, local_end, common, local_beta, post_eq.
  reflexivity.
Qed.

Local Lemma conjugate_shape : BinaryMixedEndpointRectangle.conjugate = BinaryMixedEndpointSquare.conjugate.
Proof. reflexivity. Qed.

Local Strategy 1000 [thenm postc glue CylinderEndpointProjection.evaluated_equation CylinderEndpointProjection.evaluate
  pullback_square_at cylinder_endpoint_chain binary_pullback_square_path binary_pullback_square_endpoint].
Section Typing.
Context (Σ : list opaque) (Γ : list ty) (registry : definitions_ok Σ).
Context (Wt : derivable Σ (j_tm Γ W star)) (Jt : derivable Σ (j_tm Γ J star))
  (Ut : derivable Σ (j_tm Γ U star)) (Et : derivable Σ (j_tm Γ E star))
  (St : derivable Σ (j_tm Γ S star)) (Xt : derivable Σ (j_tm Γ X star)).
Context (et : derivable Σ (j_tm Γ e (mapT U E))) (qt : derivable Σ (j_tm Γ q (mapT U S)))
  (pt : derivable Σ (j_tm Γ p (mapT E X))) (tt : derivable Σ (j_tm Γ t (mapT S X)))
  (sqt : derivable Σ (j_tm Γ sq (eqm U X (thenm U E X e p) (thenm U S X q t))))
  (jt : derivable Σ (j_tm Γ j (maps nil J))) (zt : derivable Σ (j_tm Γ z (mapT W U))).

Local Lemma post_t Y Z x f :
  derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ x (maps inputs Y)) -> derivable Σ (j_tm Γ f (mapT Y Z)) ->
  derivable Σ (j_tm Γ (post Y Z x f) (maps inputs Z)).
Proof. intros. destruct s; apply binary_postcomposition_typed; assumption. Qed.

Local Lemma eval_t Y x :
  derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ x (maps inputs Y)) ->
  derivable Σ (j_tm Γ (ev Y x) (mapT W Y)).
Proof.
  intros Yt xt.
  assert (idt : derivable Σ (j_tm Γ (reflT (maps inputs Y) x) (eqT (maps inputs Y) x x))).
  { apply (refl_at_typed Σ Γ (length inputs) _ x x).
    exact (equality_type_formation_at_last_gap _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry xt)) xt xt). }
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J Y x x _ j Wt Jt Yt xt xt idt jt) as read.
  exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry read)))).
Qed.

Local Lemma norm_leg_t Y e0 p0 k normalized :
  derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ e0 (mapT U Y)) -> derivable Σ (j_tm Γ p0 (mapT Y X)) ->
  derivable Σ (j_tm Γ m (maps inputs U)) -> derivable Σ (j_tm Γ n (maps inputs U)) ->
  derivable Σ (j_tm Γ m_beta (eqm W U (ev U m) z)) -> derivable Σ (j_tm Γ n_beta (eqm W U (ev U n) z)) ->
  derivable Σ (j_tm Γ k (eqT (maps inputs Y) (edge Y e0 m) (edge Y e0 n))) ->
  derivable Σ (j_tm Γ normalized (edge_type Y e0 k)) ->
  derivable Σ (j_tm Γ (leg_calc Y e0 p0 k normalized)
    (PostedMixedEndpointLeg.conclusion W Y X p0 (common Y e0) (ev X (face Y e0 p0 m)) (ev X (face Y e0 p0 n))
      (ev Y (edge Y e0 m)) (ev Y (edge Y e0 n)) (local_end Y e0 m) (local_end Y e0 n)
      (face_beta Y e0 p0 m) (face_beta Y e0 p0 n) (edge_beta Y e0 m) (edge_beta Y e0 n)
      (local_beta Y e0 m m_beta) (local_beta Y e0 n n_beta) (leg_obs Y e0 p0 k))).
Proof.
  intros Yt e0t p0t mt nt mb nb kt normt.
  pose proof (post_t U Y m e0 Ut Yt mt e0t) as em.
  pose proof (post_t U Y n e0 Ut Yt nt e0t) as en.
  pose proof (post_t Y X (edge Y e0 m) p0 Yt Xt em p0t) as fm.
  pose proof (post_t Y X (edge Y e0 n) p0 Yt Xt en p0t) as fn.
  pose proof (eval_t U m Ut mt) as mu.
  pose proof (eval_t U n Ut nt) as nu.
  pose proof (eval_t Y (edge Y e0 m) Yt em) as my.
  pose proof (eval_t Y (edge Y e0 n) Yt en) as ny.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Yt mu e0t) as lm.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Yt nu e0t) as ln.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Yt zt e0t) as cy.
  pose proof (sphere_post_equation_typed _ _ W U Y _ _ _ e0 registry Wt Ut Yt mu zt mb e0t) as pm.
  pose proof (sphere_post_equation_typed _ _ W U Y _ _ _ e0 registry Wt Ut Yt nu zt nb e0t) as pn.
  pose proof (cylinder_post_endpoint_typed _ _ s W J U Y m e0 j Wt Jt Ut Yt mt e0t jt) as ce_m.
  pose proof (cylinder_post_endpoint_typed _ _ s W J U Y n e0 j Wt Jt Ut Yt nt e0t jt) as ce_n.
  pose proof (cylinder_post_endpoint_typed _ _ s W J Y X (edge Y e0 m) p0 j Wt Jt Yt Xt em p0t jt) as cf_m.
  pose proof (cylinder_post_endpoint_typed _ _ s W J Y X (edge Y e0 n) p0 j Wt Jt Yt Xt en p0t jt) as cf_n.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed _ _ s W J Y (edge Y e0 m) (edge Y e0 n) k j
    Wt Jt Yt em en kt jt) as local_leg.
  pose proof (cylinder_endpoint_post_eq_typed _ _ s W J Y X (edge Y e0 m) (edge Y e0 n) k p0 j
    Wt Jt Yt Xt em en kt p0t jt) as outer_norm.
  assert (outer_norm_shape : cylinder_endpoint_post_eq_type s W J Y X (edge Y e0 m) (edge Y e0 n) k p0 j =
    eqq W X (ev X (face Y e0 p0 m)) (ev X (face Y e0 p0 n)) (leg_obs Y e0 p0 k)
      (PostedMixedEndpointLeg.raw_leg W Y X p0 (ev X (face Y e0 p0 m)) (ev X (face Y e0 p0 n))
        (ev Y (edge Y e0 m)) (ev Y (edge Y e0 n)) (face_beta Y e0 p0 m) (face_beta Y e0 p0 n)
        (ap Y (edge Y e0 m) (edge Y e0 n) k))).
  { cbv beta iota zeta delta [cylinder_endpoint_post_eq_type N.post N.eval N.ap N.chain N.post_eq N.endpoint N.reverse].
    unfold PostedMixedEndpointLeg.raw_leg, PostedMixedEndpointLeg.image, PostedMixedEndpointLeg.post, leg_obs, posted.
    now rewrite P.eval_shape. }
  rewrite outer_norm_shape in outer_norm.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry outer_norm)) as norm_type.
  change (derivable Σ (j_ty Γ (cell Eq 1 (eqm W X (ev X (face Y e0 p0 m)) (ev X (face Y e0 p0 n)))
    (leg_obs Y e0 p0 k) (PostedMixedEndpointLeg.raw_leg W Y X p0 (ev X (face Y e0 p0 m)) (ev X (face Y e0 p0 n))
      (ev Y (edge Y e0 m)) (ev Y (edge Y e0 n)) (face_beta Y e0 p0 m) (face_beta Y e0 p0 n)
      (ap Y (edge Y e0 m) (edge Y e0 n) k))))) in norm_type.
  pose proof (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ norm_type)) as observed.
  exact (posted_mixed_endpoint_leg_typed Σ Γ W Y X p0 (common Y e0) (ev Y (edge Y e0 m)) (ev Y (edge Y e0 n))
    (local_end Y e0 m) (local_end Y e0 n) (ev X (face Y e0 p0 m)) (ev X (face Y e0 p0 n))
    _ _ _ _ _ _ _ _ _ _
    Wt Yt Xt p0t cy my ny lm ln (eval_t X (face Y e0 p0 m) Xt fm) (eval_t X (face Y e0 p0 n) Xt fn)
    cf_m cf_n ce_m ce_n pm pn local_leg observed normt outer_norm).
Qed.
Local Lemma norm_square_t x beta :
  derivable Σ (j_tm Γ x (maps inputs U)) -> derivable Σ (j_tm Γ beta (eqm W U (ev U x) z)) ->
  derivable Σ (j_tm Γ (square_calc x beta)
    (eqq W X (ev X (l x)) (ev X (r x)) (square_obs x)
      (BinaryMixedEndpointRectangle.conjugate W X (ev X (l x)) (ev X (r x))
        (thenm W E X (common E e) p) (thenm W S X (common S q) t)
        (to_common E e p x beta) (to_common S q t x beta) (pullback_square_at W U E S X z e q p t sq)))).
Proof.
  intros xt beta_t.
  pose proof (post_t U E x e Ut Et xt et) as xe.
  pose proof (post_t U S x q Ut St xt qt) as xs.
  pose proof (post_t E X (edge E e x) p Et Xt xe pt) as lx.
  pose proof (post_t S X (edge S q x) t St Xt xs tt) as rx.
  pose proof (eval_t U x Ut xt) as u.
  pose proof (eval_t E (edge E e x) Et xe) as xet.
  pose proof (eval_t S (edge S q x) St xs) as xst.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et u et) as e_x.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St u qt) as s_x.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et) as e_z.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St zt qt) as s_z.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt e_x pt) as f_e.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt s_x tt) as f_s.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt e_z pt) as p_e.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt s_z tt) as p_s.
  pose proof (fun Y e0 p0 Yt p0t xt_q =>
    cylinder_post_endpoint_typed Σ Γ s W J Y X (edge Y e0 x) p0 j
      Wt Jt Yt Xt xt_q p0t jt) as post_ep.
  pose proof (fun Y e0 Yt e0t =>
    cylinder_post_endpoint_typed Σ Γ s W J U Y x e0 j Wt Jt Ut Yt xt e0t jt) as base_ep.
  pose proof (fun Y e0 p0 Yt e0t p0t x_q eval_q =>
    sphere_post_equation_typed Σ Γ W Y X (ev Y (edge Y e0 x)) (local_end Y e0 x) (edge_beta Y e0 x) p0
      registry Wt Yt Xt eval_q x_q (base_ep Y e0 Yt e0t) p0t) as inner_ep.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt xet pt) as xe_post.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt xst tt) as xs_post.
  pose proof (cylinder_endpoint_chain_typed _ _ W X _ _ _ _ _ Wt Xt (eval_t X (l x) Xt lx) xe_post f_e
    (post_ep E e p Et pt xe) (inner_ep E e p Et et pt e_x xet)) as e_flat.
  pose proof (cylinder_endpoint_chain_typed _ _ W X _ _ _ _ _ Wt Xt (eval_t X (r x) Xt rx) xs_post f_s
    (post_ep S q t St tt xs) (inner_ep S q t St qt tt s_x xst)) as s_flat.
  pose proof (sphere_post_equation_typed _ _ W U E (ev U x) z beta e registry Wt Ut Et u zt beta_t et) as e_beta.
  pose proof (sphere_post_equation_typed _ _ W U S (ev U x) z beta q registry Wt Ut St u zt beta_t qt) as s_beta.
  pose proof (sphere_post_equation_typed _ _ W E X (local_end E e x) (common E e) (local_beta E e x beta) p
    registry Wt Et Xt e_x e_z e_beta pt) as de.
  pose proof (sphere_post_equation_typed _ _ W S X (local_end S q x) (common S q) (local_beta S q x beta) t
    registry Wt St Xt s_x s_z s_beta tt) as ds.
  pose proof (pullback_square_at_typed _ _ W U E S X z e q p t sq registry Wt Ut Et St Xt zt et qt pt tt sqt)
    as common_sq.
  pose proof (pullback_square_at_typed _ _ W U E S X (ev U x) e q p t sq registry Wt Ut Et St Xt u et qt pt tt sqt)
    as frame_sq.
  pose proof (pullback_square_at_path_typed _ _ W U E S X e q p t sq (ev U x) z beta
    registry Wt Ut Et St Xt et qt pt tt sqt u zt beta_t) as inner_sq.
  pose proof (binary_pullback_square_endpoint_typed s W J U E S X e q p t sq x j
    Σ Γ registry Wt Jt Ut Et St Xt et qt pt tt sqt xt jt) as outer_sq.
  assert (raw_square : derivable Σ (j_tm Γ (square x) (eqT (maps inputs X) (l x) (r x)))).
  { destruct s; apply binary_pullback_square_path_typed; assumption. }
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J X (l x) (r x) (square x) j
    Wt Jt Xt lx rx raw_square jt) as observed.
  rewrite conjugate_shape, !common_shape.
  refine (binary_mixed_endpoint_square_typed Σ Γ W X (ev X (l x)) (ev X (r x))
    (local_flat E e p x) (local_flat S q t x) (thenm W E X (common E e) p) (thenm W S X (common S q) t)
    (to_flat E e p x) (to_flat S q t x)
    (post_eq E X (local_end E e x) (common E e) (local_beta E e x beta) p)
    (post_eq S X (local_end S q x) (common S q) (local_beta S q x beta) t)
    (pullback_square_at W U E S X z e q p t sq)
    (pullback_square_at W U E S X (ev U x) e q p t sq) (square_obs x)
    (pullback_square_at_path W U E S X e q p t sq (ev U x) z beta)
    (binary_pullback_square_endpoint s W J U E S X e q p t sq x j)
    Wt Xt (eval_t X (l x) Xt lx) (eval_t X (r x) Xt rx) f_e f_s p_e p_s
    e_flat s_flat de ds common_sq frame_sq observed _ _).
  - now rewrite square_inner_shape in inner_sq.
  - now rewrite square_outer_shape in outer_sq.
Qed.

Theorem binary_pullback_mixed_endpoint_typed normalize_e normalize_s :
  derivable Σ (j_tm Γ m (maps inputs U)) -> derivable Σ (j_tm Γ n (maps inputs U)) ->
  derivable Σ (j_tm Γ m_beta (eqm W U (ev U m) z)) -> derivable Σ (j_tm Γ n_beta (eqm W U (ev U n) z)) ->
  derivable Σ (j_tm Γ pe (eqT (maps inputs E) (edge E e m) (edge E e n))) ->
  derivable Σ (j_tm Γ pq (eqT (maps inputs S) (edge S q m) (edge S q n))) ->
  derivable Σ (j_tm Γ normalize_e (edge_type E e pe)) ->
  derivable Σ (j_tm Γ normalize_s (edge_type S q pq)) ->
  derivable Σ (j_tm Γ (binary_pullback_mixed_endpoint normalize_e normalize_s) binary_pullback_mixed_endpoint_type).
Proof.
  intros mt nt mb nb pet pqt ne ns.
  pose proof (post_t U E m e Ut Et mt et) as em.
  pose proof (post_t U E n e Ut Et nt et) as en.
  pose proof (post_t U S m q Ut St mt qt) as sm.
  pose proof (post_t U S n q Ut St nt qt) as sn.
  pose proof (post_t E X (edge E e m) p Et Xt em pt) as lm.
  pose proof (post_t E X (edge E e n) p Et Xt en pt) as ln.
  pose proof (post_t S X (edge S q m) t St Xt sm tt) as rm.
  pose proof (post_t S X (edge S q n) t St Xt sn tt) as rn.
  assert (square_t : forall x, derivable Σ (j_tm Γ x (maps inputs U)) ->
    derivable Σ (j_tm Γ (square x) (eqT (maps inputs X) (l x) (r x)))).
  { intros x xt. destruct s; apply binary_pullback_square_path_typed; assumption. }
  assert (leg_et : derivable Σ (j_tm Γ (posted E e p pe) (eqT (maps inputs X) (l m) (l n)))).
  { unfold posted. destruct s.
    - exact (binary_post_equation_typed Σ Γ W J E X _ _ pe p registry Wt Jt Et Xt em en pet pt).
    - exact (binary_post_equation_typed Σ Γ J W E X _ _ pe p registry Jt Wt Et Xt em en pet pt). }
  assert (leg_st : derivable Σ (j_tm Γ (posted S q t pq) (eqT (maps inputs X) (r m) (r n)))).
  { unfold posted. destruct s.
    - exact (binary_post_equation_typed Σ Γ W J S X _ _ pq t registry Wt Jt St Xt sm sn pqt tt).
    - exact (binary_post_equation_typed Σ Γ J W S X _ _ pq t registry Jt Wt St Xt sm sn pqt tt). }
  pose proof (cylinder_endpoint_binary_chain_typed s W J X (l m) (l n) (r n) (posted E e p pe) (square n) j
    Σ Γ registry Wt Jt Xt lm ln rn leg_et (square_t n nt) jt) as cross_a.
  pose proof (cylinder_endpoint_binary_chain_typed s W J X (l m) (r m) (r n) (square m) (posted S q t pq) j
    Σ Γ registry Wt Jt Xt lm rm rn (square_t m mt) leg_st jt) as cross_b.
  pose proof (norm_leg_t E e p pe normalize_e Et et pt mt nt mb nb pet ne) as edge_e.
  pose proof (norm_leg_t S q t pq normalize_s St qt tt mt nt mb nb pqt ns) as edge_s.
  pose proof (norm_square_t m m_beta mt mb) as sq_m.
  pose proof (norm_square_t n n_beta nt nb) as sq_n.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et) as z_e.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St zt qt) as z_s.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Et Xt z_e pt) as z_ep.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt z_s tt) as z_qt.
  pose proof (pullback_square_at_typed _ _ W U E S X z e q p t sq registry Wt Ut Et St Xt zt et qt pt tt sqt)
    as common_sq.
  pose proof (fun x y h xt yt ht => CylinderEndpointProjection.evaluated_equation_typed Σ Γ s W J X x y h j
    Wt Jt Xt xt yt ht jt) as read.
  assert (route_t : forall first, derivable Σ (j_tm Γ (route first) (eqT (maps inputs X) (l m) (r n)))).
  { intro first. unfold route. destruct s; apply binary_pullback_square_path_route_typed; assumption. }
  pose proof (read _ _ _ lm rn (route_t true)) as ra.
  pose proof (read _ _ _ lm rn (route_t false)) as rb.
  pose proof (read _ _ _ lm ln leg_et) as le.
  pose proof (read _ _ _ rm rn leg_st) as ls.
  pose proof (read _ _ _ lm rm (square_t m mt)) as sa.
  pose proof (read _ _ _ ln rn (square_t n nt)) as sb.
  assert (incoming_t : forall Y e0 p0 x beta,
    derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ e0 (mapT U Y)) ->
    derivable Σ (j_tm Γ p0 (mapT Y X)) -> derivable Σ (j_tm Γ x (maps inputs U)) ->
    derivable Σ (j_tm Γ beta (eqm W U (ev U x) z)) ->
    derivable Σ (j_tm Γ (to_common Y e0 p0 x beta) (eqm W X (ev X (face Y e0 p0 x)) (thenm W Y X (common Y e0) p0)))).
  { intros Y e0 p0 x beta Yt e0t p0t xt bt.
    pose proof (post_t U Y x e0 Ut Yt xt e0t) as edge_x.
    pose proof (post_t Y X (edge Y e0 x) p0 Yt Xt edge_x p0t) as face_x.
    pose proof (eval_t U x Ut xt) as u.
    pose proof (eval_t Y (edge Y e0 x) Yt edge_x) as y.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Yt u e0t) as flat.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Yt zt e0t) as target.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Yt Xt y p0t) as nested.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Yt Xt flat p0t) as flattened.
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Yt Xt target p0t) as common_t.
    pose proof (cylinder_post_endpoint_typed _ _ s W J U Y x e0 j Wt Jt Ut Yt xt e0t jt) as edge_b.
    pose proof (cylinder_post_endpoint_typed _ _ s W J Y X (edge Y e0 x) p0 j Wt Jt Yt Xt edge_x p0t jt) as face_b.
    pose proof (sphere_post_equation_typed _ _ W Y X (ev Y (edge Y e0 x)) _ _ p0 registry Wt Yt Xt y flat edge_b p0t)
      as beta1.
    pose proof (sphere_post_equation_typed _ _ W U Y (ev U x) z beta e0 registry Wt Ut Yt u zt bt e0t) as beta2.
    pose proof (sphere_post_equation_typed _ _ W Y X (local_end Y e0 x) (common Y e0) _ p0
      registry Wt Yt Xt flat target beta2 p0t) as beta3.
    pose proof (cylinder_endpoint_chain_typed _ _ W X _ _ _ _ _ Wt Xt (eval_t X (face Y e0 p0 x) Xt face_x)
      nested flattened face_b beta1) as to_flat_t.
    rewrite common_shape.
    exact (cylinder_endpoint_chain_typed _ _ W X _ _ _ _ _ Wt Xt (eval_t X (face Y e0 p0 x) Xt face_x)
      flattened common_t to_flat_t beta3). }
  assert (cross_shape_a :
    C.cylinder_endpoint_binary_chain_type s W J X (l m) (l n) (r n) (posted E e p pe) (square n) j =
    eqq W X (ev X (l m)) (ev X (r n)) (obs true)
      (cylinder_endpoint_chain W X (ev X (l m)) (ev X (l n)) (ev X (r n)) (leg_obs E e p pe) (square_obs n))).
  { unfold C.cylinder_endpoint_binary_chain_type, C.cancellation_type, C.composite, C.ev, C.ev_eq, C.image, C.ap, obs, leg_obs, square_obs.
    now rewrite (route_shape true). }
  assert (cross_shape_b :
    C.cylinder_endpoint_binary_chain_type s W J X (l m) (r m) (r n) (square m) (posted S q t pq) j =
    eqq W X (ev X (l m)) (ev X (r n)) (obs false)
      (cylinder_endpoint_chain W X (ev X (l m)) (ev X (r m)) (ev X (r n)) (square_obs m) (leg_obs S q t pq))).
  { unfold C.cylinder_endpoint_binary_chain_type, C.cancellation_type, C.composite, C.ev, C.ev_eq, C.image, C.ap, obs, leg_obs, square_obs.
    now rewrite (route_shape false). }
  rewrite cross_shape_a in cross_a. rewrite cross_shape_b in cross_b.
  exact (binary_mixed_endpoint_rectangle_typed Σ Γ W X (ev X (l m)) (ev X (l n)) (ev X (r m)) (ev X (r n))
    (thenm W E X (common E e) p) (thenm W S X (common S q) t)
    (to_common E e p m m_beta) (to_common E e p n n_beta)
    (to_common S q t m m_beta) (to_common S q t n n_beta)
    _ _ _ _ _ _ _ _ _ _ _ _ _
    Wt Xt (eval_t X (l m) Xt lm) (eval_t X (l n) Xt ln) (eval_t X (r m) Xt rm) (eval_t X (r n) Xt rn) z_ep z_qt
    (incoming_t E e p m m_beta Et et pt mt mb) (incoming_t E e p n n_beta Et et pt nt nb)
    (incoming_t S q t m m_beta St qt tt mt mb) (incoming_t S q t n n_beta St qt tt nt nb)
    common_sq le ls sa sb ra rb edge_e edge_s sq_m sq_n cross_a cross_b).
Qed.
End Typing.
End Mixed.
