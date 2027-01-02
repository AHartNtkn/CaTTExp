(* Distribution in a typed square with the total and outgoing arrows rebased. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality DirectedArrowPrecomposition LaxCommaProjectionTransport DirectedArrowRebasePasting DirectedEquationChain
  DirectedPostcompositionPair FibrationUnaryWhiskering LiftArrowTransformEquations
  Presupposition ProductProjectionTyping RestrictedLiftProjection ResultTypeFormation PullbackArrowProjectionAgreement PullbackRebasedArrowProjection PullbackSquareAt SphereBridgeTyping UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRightConeRebase DirectedPairPostEndpointRebase
  DirectedPairProjectionRebase DirectedPairTransportCoefficients DirectedPairTransportCongruence
  DirectedPairTransportFusion SquareDirectedPairDistribution ChiRightPrefixTransportTyping.

Local Opaque thenm postc pre glue post_lift_cell arrv.

Module Square := SquareDirectedPairDistribution.
Module Endpoint := DirectedPairPostEndpointRebase.
Module Projection := PullbackRebasedArrowProjection.
Module Pair := DirectedPairTransportFusion.
Module Rebase := DirectedPairProjectionRebase.

Section Distribution.
Context (v : sign) (s : side)
  (W U E S X e q p t sq a b c A B C l m n prefix outgoing pref cmp : tm).

Local Definition pair := DirectedPostcompositionPair.seq_ v s W.
Local Definition raw := pair U a b c prefix outgoing.
Local Definition from x := Square.sq0 W U S X q t x.
Local Definition middle x := Square.sq3 W U E X e p x.
Local Definition into x := thenm W E X x p.
Local Definition post_S := Square.post0 v s W U S X q t.
Local Definition post_E := Square.post3 v s W U E X e p.
Local Definition post a b z := post_lift_cell v s W E X a b z p.
Local Definition x := post_S a c raw.
Local Definition y := post_E a c raw.
Local Definition pp := post_S a b prefix.
Local Definition pq := post_E a b prefix.
Local Definition kk := post_S b c outgoing.
Local Definition kq := post_E b c outgoing.
Local Definition mapped := Projection.square_rebased v s W U E e a c A C l n raw.
Local Definition raw_pref := Projection.square_rebased v s W U E e a b A B l m prefix.
Local Definition mapped_outgoing := Projection.square_rebased v s W U E e b c B C m n outgoing.
Local Definition expected := pair E A B C pref mapped_outgoing.
Local Definition image_m := post A C mapped.
Local Definition image_m' := post A C expected.
Local Definition image_prefix := post A B pref.
Local Definition image_k' := post B C mapped_outgoing.
Local Definition square_at := fun x => pullback_square_at W U E S X x e q p t sq.
Local Definition post_path := Endpoint.path W E X p.
Local Definition pathA := post_path A (Endpoint.img W U E e a) l.
Local Definition pathB := post_path B (Endpoint.img W U E e b) m.
Local Definition pathC := post_path C (Endpoint.img W U E e c) n.
Local Definition AB := Projection.square_left W U E S X e q p t sq a A l.
Local Definition BC := Projection.square_left W U E S X e q p t sq b B m.
Local Definition CD := Projection.square_left W U E S X e q p t sq c C n.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition image_k := move (from b) (from c) (into B) (into C) BC CD kk.

Local Definition square_arc := Square.square_arc v s W U E S X e q p t sq.
Local Definition qx := square_arc a c raw.
Local Definition qp := square_arc a b prefix.
Local Definition qk := square_arc b c outgoing.
Local Definition em := Endpoint.m_compare v s W U E X e p a b c A B C l m n prefix outgoing pref cmp.
Local Definition ep := Endpoint.p_compare v s W U E X e p a b A B l m prefix pref cmp.
Local Definition ek := Endpoint.raw_move v s W E X p (Endpoint.img W U E e b) (Endpoint.img W U E e c)
  B C m n (Endpoint.raw_w v s W U E e b c outgoing).
Local Definition mx := Projection.square_rebased_arrow_projection v s W U E S X e q p t sq a c A C l n raw.
Local Definition px := Projection.square_rebased_arrow_projection v s W U E S X e q p t sq a b A B l m prefix.
Local Definition kx := Projection.square_rebased_arrow_projection v s W U E S X e q p t sq b c B C m n outgoing.
Local Definition prefix_post := post_lift_arrow_equation v s W E X p A B raw_pref pref cmp.
Local Definition move_prefix := move (from a) (from b) (into A) (into B) AB BC pp.
Local Definition compare_prefix := LaxCommaProjectionTransport.chain v s W X (into A) (into B)
  (post A B raw_pref) image_prefix move_prefix prefix_post px.
Local Definition compare_m := Endpoint.m_path v s W U E e a b c A B C l m n prefix outgoing pref cmp.
Local Definition compare_post := post_lift_arrow_equation v s W E X p A C mapped expected compare_m.
Local Definition reverse_k := directed_arrow_equality_reverse v s W X (into B) (into C) image_k' image_k kx.
Local Definition r0 := Square.r0 v s W U S X q t a b c prefix outgoing.
Local Definition r3 := Square.r3 v s W U E X e p a b c prefix outgoing.
Local Definition r_projected :=
  precompose_directed_transport v s W X (from a) (from b) (from c) (into A) (into B) (into C)
    AB BC CD x pp kk image_m image_prefix r0 mx compare_prefix.
Local Definition desired := distr v s W E A B pref C mapped_outgoing X p.
Local Definition rebased := rebase_right_cone_equation v s W E X p A B C image_prefix
  mapped expected image_k image_k' r_projected compare_m reverse_k.
Local Definition equation := eqT (arrv v s W X (into A) (into C)) image_m'
  (pair X (into A) (into B) (into C) image_prefix image_k').
Definition rebased_square_directed_pair_distribution_type := eqT equation rebased desired.

Local Definition rebase_path := directed_pair_projection_rebase v s W X
  (from a) (from b) (from c) (into A) (into B) (into C) AB BC CD
  x pp kk image_m image_prefix image_m' image_k' r0 mx compare_prefix compare_post reverse_k.
Local Definition rebased_m := Rebase.compare_y v s W X (from a) (from c) (into A) (into C)
  AB CD x image_m image_m' mx compare_post.
Local Definition rebased_k := Rebase.return_k v s W X (from b) (from c) (into B) (into C)
  BC CD kk image_k' reverse_k.
Local Definition fused_m := Pair.fuse v s W X (from a) (from c) (middle a) (middle c) (into A) (into C)
  (square_at a) (square_at c) pathA pathC x y image_m' qx em.
Local Definition fused_p := Pair.fuse v s W X (from a) (from b) (middle a) (middle b) (into A) (into B)
  (square_at a) (square_at b) pathA pathB pp pq image_prefix qp ep.
Local Definition fused_k := Pair.fuse v s W X (from b) (from c) (middle b) (middle c) (into B) (into C)
  (square_at b) (square_at c) pathB pathC kk kq image_k' qk ek.
Local Definition coefficient_m := directed_arrow_rebase_pasting v s W X (into A) (into C)
  image_m image_m' (Projection.step1 v s W U E X e p a c A C l n raw)
  (Projection.step2 v s W U E S X e q p t sq a c A C l n raw)
  (move (from a) (from c) (into A) (into C) AB CD x)
  compare_post (Projection.eq1 v s W U E X e p a c A C l n raw)
  (Projection.eq2 v s W U E S X e q p t sq a c A C l n raw)
  (Projection.eq3 v s W U E S X e q p t sq a c A C l n raw) false.
Local Definition coefficient_prefix := directed_arrow_rebase_pasting v s W X (into A) (into B)
  (post A B raw_pref) image_prefix (Projection.step1 v s W U E X e p a b A B l m prefix)
  (Projection.step2 v s W U E S X e q p t sq a b A B l m prefix) move_prefix
  prefix_post (Projection.eq1 v s W U E X e p a b A B l m prefix)
  (Projection.eq2 v s W U E S X e q p t sq a b A B l m prefix)
  (Projection.eq3 v s W U E S X e q p t sq a b A B l m prefix) true.
Local Definition coefficient_k := directed_arrow_double_reverse v s W X (into B) (into C) image_k' image_k kx.
Local Definition normalize_coefficients :=
  directed_pair_transport_coefficients v s W X (from a) (from b) (from c) (into A) (into B) (into C)
    AB BC CD x pp kk image_m' image_prefix image_k' r0
    rebased_m compare_prefix rebased_k fused_m fused_p fused_k
    coefficient_m coefficient_prefix coefficient_k.
Local Definition fused_transport hm hp hk := directed_pair_transport v s W X
  (from a) (from b) (from c) (into A) (into B) (into C) AB BC CD x pp kk image_m' image_prefix image_k' r0 hm hp hk.
Local Definition assembled := fused_transport rebased_m compare_prefix rebased_k.
Local Definition fused := fused_transport fused_m fused_p fused_k.
Local Definition staged := Square.transported v s W U E S X e q p t sq a b c prefix outgoing.
Local Definition distribute r := directed_pair_transport v s W X (middle a) (middle b) (middle c)
  (into A) (into B) (into C) pathA pathB pathC y pq kq image_m' image_prefix image_k' r em ep ek.
Local Definition reassociate := directed_pair_transport_fusion v s W X
  (from a) (from b) (from c) (middle a) (middle b) (middle c) (into A) (into B) (into C)
  x pp kk y pq kq image_m' image_prefix image_k'
  (square_at a) (square_at b) (square_at c) pathA pathB pathC r0 qx qp qk em ep ek.
Local Definition move_distribution :=
  directed_pair_transport_congruence v s W X (middle a) (middle b) (middle c) (into A) (into B) (into C)
  pathA pathB pathC y pq kq image_m' image_prefix image_k' staged r3 em ep ek
  (square_directed_pair_distribution v s W U E S X e q p t sq a b c prefix outgoing).
Local Definition read_distribution :=
  directed_pair_post_endpoint_rebase v s W U E X e p a b c A B C l m n prefix outgoing pref cmp.
Local Definition chain := directed_equation_chain v s W X (into A) (into C)
  image_m' (pair X (into A) (into B) (into C) image_prefix image_k').
Definition rebased_square_directed_pair_distribution :=
  chain rebased (distribute staged) desired
    (chain rebased fused (distribute staged)
      (chain rebased assembled fused rebase_path normalize_coefficients) reassociate)
    (chain (distribute staged) (distribute r3) desired move_distribution read_distribution).

Theorem rebased_square_directed_pair_distribution_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ sq (eqm U X (thenm U E X e p) (thenm U S X q t))) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ c (mapT W U)) -> derivable Σ (j_tm Γ A (mapT W E)) ->
  derivable Σ (j_tm Γ B (mapT W E)) -> derivable Σ (j_tm Γ C (mapT W E)) ->
  derivable Σ (j_tm Γ l (eqm W E A (Endpoint.img W U E e a))) ->
  derivable Σ (j_tm Γ m (eqm W E B (Endpoint.img W U E e b))) ->
  derivable Σ (j_tm Γ n (eqm W E C (Endpoint.img W U E e c))) ->
  derivable Σ (j_tm Γ prefix (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ outgoing (arrv v s W U b c)) ->
  derivable Σ (j_tm Γ pref (arrv v s W E A B)) ->
  derivable Σ (j_tm Γ cmp (eqT (arrv v s W E A B) raw_pref pref)) ->
  derivable Σ (j_tm Γ compare_m (eqT (arrv v s W E A C) mapped expected)) ->
  derivable Σ (j_tm Γ rebased_square_directed_pair_distribution rebased_square_directed_pair_distribution_type).
Proof.
  intros registry Wt Ut Et St Xt et qt pt tt sqt atype btype ctype At Bt Ct lt mt nt pref_t out_t pref'_t cmp_t compare_m_t.
  pose proof (fun x xt => thenm_typed Σ Γ W U E x e Wt Ut Et xt et) as E_image.
  pose proof (fun x xt => thenm_typed Σ Γ W E X x p Wt Et Xt xt pt) as X_image.
  pose proof (fun x xt => Square.posted_coordinates_typed W U E S X e q p t Σ Γ x
    Wt Ut Et St Xt et qt pt tt xt) as coords.
  destruct (coords a atype) as (a0 & _ & _ & a3).
  destruct (coords b btype) as (b0 & _ & _ & b3).
  destruct (coords c ctype) as (c0 & _ & _ & c3).
  pose proof (X_image A At) as A_x. pose proof (X_image B Bt) as B_x. pose proof (X_image C Ct) as C_x.
  pose proof (fun a0 b0 l0 a0t b0t l0t =>
    sphere_post_equation_typed Σ Γ W E X a0 b0 l0 p registry Wt Et Xt a0t b0t l0t pt) as post_coeff.
  pose proof (post_coeff A _ l At (E_image a atype) lt) as pathAt.
  pose proof (post_coeff B _ m Bt (E_image b btype) mt) as pathBt.
  pose proof (post_coeff C _ n Ct (E_image c ctype) nt) as pathCt.
  pose proof (fun x xt => pullback_square_at_typed Σ Γ W U E S X x e q p t sq
    registry Wt Ut Et St Xt xt et qt pt tt sqt) as square_on.
  pose proof (square_on a atype) as sa. pose proof (square_on b btype) as sb. pose proof (square_on c ctype) as sc.
  pose proof (directed_arrow_refl_typed Σ Γ v s W U a b prefix registry pref_t) as pref_id.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Σ Γ v s W U a b c prefix prefix outgoing _
    Wt Ut atype btype ctype pref_t pref_t out_t pref_id) as raw_id.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W U a c raw raw _ registry raw_id) as [raw_t _].
  pose proof (fun a0 b0 A0 B0 la lb cell at0 bt0 At0 Bt0 lat lbt cellt =>
    square_rebased_arrow_projection_components_typed v s W U E S X e q p t sq a0 b0 A0 B0 la lb cell Σ Γ
      registry Wt Et St Xt pt tt Ut et qt sqt at0 bt0 At0 Bt0 lat lbt cellt) as parts.
  destruct (parts a c A C l n raw atype ctype At Ct lt nt raw_t) as (AB_t & CD_t & m1 & m2 & m3).
  destruct (parts a b A B l m prefix atype btype At Bt lt mt pref_t) as (_ & BC_t & p1 & p2 & p3).
  destruct (parts b c B C m n outgoing btype ctype Bt Ct mt nt out_t) as (_ & _ & k1 & _).
  pose proof (fun a0 b0 z0 a0t b0t z0t =>
    PullbackArrowProjectionAgreement.square_arrow_projection_agreement_typed v s W U E S X e q p t sq a0 b0 z0 Σ Γ
      registry Wt Et St Xt pt tt Ut et qt sqt a0t b0t z0t) as project_square.
  pose proof (project_square a c raw atype ctype raw_t) as qx_t.
  pose proof (project_square a b prefix atype btype pref_t) as qp_t.
  pose proof (project_square b c outgoing btype ctype out_t) as qk_t.
  pose proof (fun a0 b0 z0 z1 path path_t =>
    LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X a0 b0 z0 z1 path registry path_t) as ends.
  destruct (ends (middle a) (middle c) y _ qx qx_t) as [y_t _].
  destruct (ends (middle a) (middle b) pq _ qp qp_t) as [pq_t _].
  destruct (ends (middle b) (middle c) kq _ qk qk_t) as [kq_t _].
  pose proof (fun a0 b0 z0 z1 path path_t =>
    LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E a0 b0 z0 z1 path registry path_t) as total_ends.
  destruct (total_ends A C mapped expected compare_m compare_m_t) as [mapped_t expected_t].
  destruct (total_ends A B raw_pref pref cmp cmp_t) as [raw_pref_t _].
  pose proof (post_lift_arrow_equation_typed Σ Γ v s W E X p A C mapped expected compare_m
    Wt Et Xt pt At Ct mapped_t expected_t compare_m_t) as compare_post_t.
  pose proof (post_lift_arrow_equation_typed Σ Γ v s W E X p A B raw_pref pref cmp
    Wt Et Xt pt At Bt raw_pref_t pref'_t cmp_t) as prefix_post_t.
  destruct (ends (into A) (into C) image_m image_m' compare_post compare_post_t) as [image_m_t image_m'_t].
  destruct (ends (into A) (into B) _ image_prefix prefix_post prefix_post_t) as [pref_before_t image_prefix_t].
  destruct (ends (into A) (into C) image_m _ _ m1) as [_ m_after1_t].
  destruct (ends (into A) (into C) _ _ _ m2) as [_ m_after2_t].
  destruct (ends (into A) (into C) _ _ _ m3) as [_ m_after3_t].
  destruct (ends (into A) (into B) _ _ _ p1) as [_ p_after1_t].
  destruct (ends (into A) (into B) _ _ _ p2) as [_ p_after2_t].
  destruct (ends (into A) (into B) _ _ _ p3) as [_ p_after3_t].
  destruct (square_rebased_arrow_projection_typed v s W U E S X e q p t sq b c B C m n outgoing Σ Γ
    registry Wt Et St Xt pt tt Ut et qt sqt btype ctype Bt Ct mt nt out_t) as (_ & _ & kx_t).
  destruct (ends (into B) (into C) image_k' image_k kx kx_t) as [image_k'_t image_k_t].
  pose proof (fun a0 b0 z0 z1 path at0 bt0 path_t =>
    directed_arrow_reverse_typed Σ Γ v s W X a0 b0 z0 z1 path registry Wt Xt at0 bt0 path_t) as rev_arrow.
  pose proof (rev_arrow (into B) (into C) image_k' image_k kx B_x C_x kx_t) as reverse_k_t.
  pose proof (rev_arrow (into A) (into C) image_m image_m' compare_post A_x C_x compare_post_t) as back_m_t.
  pose proof (rev_arrow (into A) (into B) (post A B raw_pref) image_prefix prefix_post A_x B_x prefix_post_t) as back_p_t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (into A) (into C)
    image_m' image_m _ _ _ registry Wt Xt A_x C_x back_m_t m1) as em_t.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (into A) (into B)
    image_prefix (post A B raw_pref) _ _ _ registry Wt Xt A_x B_x back_p_t p1) as ep_t.
  pose proof (directed_arrow_rebase_pasting_typed Σ Γ v s W X (into A) (into C)
    image_m image_m' _ _ _ compare_post _ _ _ false
    Wt Xt A_x C_x image_m_t image_m'_t m_after1_t m_after2_t m_after3_t compare_post_t m1 m2 m3) as coefficient_m_t.
  pose proof (directed_arrow_rebase_pasting_typed Σ Γ v s W X (into A) (into B)
    (post A B raw_pref) image_prefix _ _ _ prefix_post _ _ _ true
    Wt Xt A_x B_x pref_before_t image_prefix_t p_after1_t p_after2_t p_after3_t prefix_post_t p1 p2 p3) as coefficient_p_t.
  pose proof (directed_arrow_double_reverse_typed Σ Γ v s W X (into B) (into C) image_k' image_k kx
    Wt Xt B_x C_x image_k'_t image_k_t kx_t) as coefficient_k_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coefficient_m_t)) as m_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coefficient_p_t)) as p_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coefficient_k_t)) as k_eq.
  apply directed_equation_path_endpoints in m_eq as [rebased_m_t fused_m_t].
  apply directed_equation_path_endpoints in p_eq as [compare_prefix_t fused_p_t].
  apply directed_equation_path_endpoints in k_eq as [rebased_k_t fused_k_t].
  pose proof (square_directed_pair_distribution_typed v s W U E S X e q p t sq a b c prefix outgoing Σ Γ
    registry Wt Ut Et St Xt et qt pt tt sqt atype btype ctype pref_t out_t) as staged_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry staged_path)) as staged_eq.
  apply directed_equation_path_endpoints in staged_eq as [staged_t r3_t].
  pose proof (DirectedPairDoublePosting.directed_pair_double_posting_typed Σ Γ v s W U S X a b c prefix outgoing q t
    Wt Ut St Xt atype btype ctype pref_t out_t qt tt) as r0_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r0_path)) as r0_eq.
  apply directed_equation_path_endpoints in r0_eq as [_ r0_t].
  destruct (ends (from a) (from c) x _ r0 r0_t) as [x_t _].
  destruct (Square.posted_arrow_and_paths_typed v s W U E S X e q p t sq Σ Γ a b prefix
    registry Wt Ut Et St Xt et qt pt tt sqt atype btype pref_t) as (pp_t & _).
  destruct (Square.posted_arrow_and_paths_typed v s W U E S X e q p t sq Σ Γ b c outgoing
    registry Wt Ut Et St Xt et qt pt tt sqt btype ctype out_t) as (kk_t & _).
  pose proof (square_rebased_arrow_projection_typed v s W U E S X e q p t sq a c A C l n raw Σ Γ
    registry Wt Et St Xt pt tt Ut et qt sqt atype ctype At Ct lt nt raw_t) as (_ & _ & mx_t).
  pose proof (directed_pair_projection_rebase_typed Σ Γ v s W X (from a) (from b) (from c) (into A) (into B) (into C)
    AB BC CD x pp kk image_m image_prefix image_m' image_k' r0 mx compare_prefix compare_post reverse_k
    Wt Xt a0 b0 c0 A_x B_x C_x AB_t BC_t CD_t x_t pp_t kk_t image_m_t image_prefix_t image_m'_t image_k'_t
    r0_t mx_t compare_prefix_t compare_post_t reverse_k_t) as rebase_t.
  pose proof (directed_pair_transport_coefficients_typed Σ Γ v s W X (from a) (from b) (from c) (into A) (into B) (into C)
    AB BC CD x pp kk image_m' image_prefix image_k' r0 rebased_m compare_prefix rebased_k fused_m fused_p fused_k
    coefficient_m coefficient_prefix coefficient_k
    Wt Xt a0 b0 c0 A_x B_x C_x AB_t BC_t CD_t x_t pp_t kk_t image_m'_t image_prefix_t image_k'_t
    r0_t rebased_m_t compare_prefix_t rebased_k_t fused_m_t fused_p_t fused_k_t coefficient_m_t coefficient_p_t coefficient_k_t)
    as normalize_t.
  pose proof (directed_pair_transport_fusion_typed Σ Γ v s W X (from a) (from b) (from c)
    (middle a) (middle b) (middle c) (into A) (into B) (into C)
    x pp kk y pq kq image_m' image_prefix image_k' (square_at a) (square_at b) (square_at c)
    pathA pathB pathC r0 qx qp qk em ep ek
    Wt Xt a0 b0 c0 a3 b3 c3 A_x B_x C_x x_t pp_t kk_t y_t pq_t kq_t image_m'_t image_prefix_t image_k'_t
    sa sb sc pathAt pathBt pathCt r0_t qx_t qp_t qk_t em_t ep_t k1) as fuse_t.
  pose proof (directed_pair_transport_congruence_typed Σ Γ v s W X (middle a) (middle b) (middle c) (into A) (into B) (into C)
    pathA pathB pathC y pq kq image_m' image_prefix image_k' staged r3 em ep ek _
    Wt Xt a3 b3 c3 A_x B_x C_x pathAt pathBt pathCt y_t pq_t kq_t image_m'_t image_prefix_t image_k'_t
    staged_t r3_t em_t ep_t k1 staged_path) as move_t.
  pose proof (directed_pair_post_endpoint_rebase_typed Σ Γ v s W U E X e p a b c A B C l m n prefix outgoing pref cmp
    Wt Ut Et Xt et pt atype btype ctype At Bt Ct lt mt nt pref_t out_t pref'_t cmp_t) as read_t.
  pose proof (fun q0 q1 q2 =>
    directed_equation_chain_typed Σ Γ v s W X (into A) (into C)
      image_m' (pair X (into A) (into B) (into C) image_prefix image_k') q0 q1 q2) as chain_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rebase_t)) as rebase_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalize_t)) as normalize_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fuse_t)) as fuse_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry move_t)) as move_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry read_t)) as read_eq.
  apply directed_equation_path_endpoints in rebase_eq as [rebased_t assembled_t].
  apply directed_equation_path_endpoints in normalize_eq as [_ fused_t].
  apply directed_equation_path_endpoints in fuse_eq as [_ distribute_staged_t].
  apply directed_equation_path_endpoints in move_eq as [_ distribute_r3_t].
  apply directed_equation_path_endpoints in read_eq as [_ desired_t].
  destruct (ends (into A) (into C) image_m' _ desired desired_t) as [_ target_t].
  pose proof (chain_t rebased assembled fused rebase_path normalize_coefficients Wt Xt A_x C_x image_m'_t target_t
    rebased_t assembled_t fused_t rebase_t normalize_t) as first.
  pose proof (chain_t rebased fused (distribute staged) _ reassociate Wt Xt A_x C_x image_m'_t target_t
    rebased_t fused_t distribute_staged_t first fuse_t) as second.
  pose proof (chain_t (distribute staged) (distribute r3) desired move_distribution read_distribution
    Wt Xt A_x C_x image_m'_t target_t distribute_staged_t distribute_r3_t desired_t move_t read_t) as third.
  exact (chain_t rebased (distribute staged) desired _ _ Wt Xt A_x C_x image_m'_t target_t
    rebased_t distribute_staged_t desired_t second third).
Qed.
End Distribution.
