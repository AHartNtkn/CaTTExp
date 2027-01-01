(* The posted normalization is compatible with a simultaneous change of both legs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DiagonalRetractionPasting EqualityDifferenceReadback EqualityEndpointTransport
  EqualityEndpointTransportCoherentRight EqualityNaturalityComposition EqualityPathTransport EqualityTargetTransportLaws
  PostCubeTransport PostSquareBoundaryPairNaturality PostSquareBoundaryPairPoint PostUnaryCube PostUnaryEqComparison
  Presupposition RenamingInduction ResultTypeFormation SphereBridgeTyping.

Local Opaque thenm postc glue pull_sg cone_beta post_unary_eq_comparison post_unary_cube
  post_square_boundary_pair_point equality_endpoint_transport equality_endpoint_transport_change target_transport.

Section Both.
Context (W X B p a b u v x y field l l' r r' lc rc : tm).
Local Definition A := eqm W X a b.
Local Definition K := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition U := eqq W X a b x y.
Local Definition V := eqq W B (thenm W X B a p) (thenm W X B b p) (P x) (P y).
Local Definition post l r t := term (post_unary_eq_comparison W X B a b l r t p).
Local Definition cube l r f h c := term (post_unary_cube W X B a b l r f h c p).
Local Definition L := post x u l.
Local Definition L' := post x u l'.
Local Definition R := post y v r.
Local Definition R' := post y v r'.
Local Definition p_lc := cube x u l l' lc.
Local Definition p_rc := cube y v r r' rc.
Local Definition source p q := equality_endpoint_transport 1 A u v x y field p q.
Local Definition base p q := equality_endpoint_transport 1 K (P u) (P v) (P x) (P y) (post u v field) p q.
Local Definition comparison s t := post_square_boundary_pair_point W X B p a b u v field x y s t.
Local Definition f0 := source l r.
Local Definition fm := source l' r.
Local Definition f1 := source l' r'.
Local Definition g0 := base L R.
Local Definition gm := base L' R.
Local Definition g1 := base L' R'.
Local Definition alpha := equality_endpoint_transport_comparison 1 (mapT W X) a b u v x y field l l' r r' lc rc.
Local Definition beta := equality_endpoint_transport_comparison 1 (mapT W B) (thenm W X B a p) (thenm W X B b p)
  (P u) (P v) (P x) (P y) (post u v field) L L' R R' p_lc p_rc.
Local Definition aL := equality_endpoint_transport_change true 1 A u v x y field r l l' lc.
Local Definition aR := equality_endpoint_transport_change false 1 A u v x y field l' r r' rc.
Local Definition bL := equality_endpoint_transport_change true 1 K (P u) (P v) (P x) (P y) (post u v field) R L L' p_lc.
Local Definition bR := equality_endpoint_transport_change false 1 K (P u) (P v) (P x) (P y) (post u v field) L' R R' p_rc.
Definition post_square_boundary_pair_coherence_type :=
  eqT (eqT V (post x y f0) g1)
    (target_transport 1 V (post x y f0) (post x y f1) g1 (cube x y f0 f1 alpha) (comparison l' r'))
    (target_transport 1 V (post x y f0) g0 g1 (comparison l r) beta).

Theorem post_square_boundary_pair_coherence_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma field (eqq W X a b u v)) ->
  derivable Sigma (j_tm Gamma l (eqq W X a b x u)) ->
  derivable Sigma (j_tm Gamma l' (eqq W X a b x u)) ->
  derivable Sigma (j_tm Gamma r (eqq W X a b y v)) ->
  derivable Sigma (j_tm Gamma r' (eqq W X a b y v)) ->
  derivable Sigma (j_tm Gamma lc (eqT (eqq W X a b x u) l l')) ->
  derivable Sigma (j_tm Gamma rc (eqT (eqq W X a b y v) r r')) ->
  exists comparison, derivable Sigma (j_tm Gamma comparison post_square_boundary_pair_coherence_type).
Proof.
  intros checked Wt Xt Bt pt a_type bt ut vt xt yt field_t lt lt' rt rt' lct rct.
  destruct (post_square_boundary_pair_naturality_typed true W X B p a b u v x y field r
    Sigma Gamma checked Wt Xt Bt pt a_type bt ut vt xt yt field_t rt l l' lc lt lt' lct) as [squareL squareLt].
  destruct (post_square_boundary_pair_naturality_typed false W X B p a b u v x y field l'
    Sigma Gamma checked Wt Xt Bt pt a_type bt ut vt xt yt field_t lt' r r' rc rt rt' rct) as [squareR squareRt].
  assert (post_leg : forall t, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma (P t) K)).
  { intros t T. exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Bt a_type bt T pt). }
  pose proof (post_leg _ ut) as pu.
  pose proof (post_leg _ vt) as pv.
  pose proof (post_leg _ xt) as px.
  pose proof (post_leg _ yt) as py.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as A_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pu)) as K_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (V_type : derivable Sigma (j_ty Gamma V)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in K_gap. }
  assert (V_gap : derivable Sigma (j_side (s_gap Eq 1 V)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (posted : forall t z q, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma z A) ->
    derivable Sigma (j_tm Gamma q (eqq W X a b t z)) ->
    derivable Sigma (j_tm Gamma (post t z q)
      (eqq W B (thenm W X B a p) (thenm W X B b p) (P t) (P z)))).
  { intros t z q tt zt qt.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b t z q p checked Wt Xt Bt pt a_type bt tt zt qt) as H.
    cbn zeta in H. now rewrite post_unary_eq_comparison_type in H. }
  assert (cubed : forall t z q q' c, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma z A) ->
    derivable Sigma (j_tm Gamma q (eqq W X a b t z)) -> derivable Sigma (j_tm Gamma q' (eqq W X a b t z)) ->
    derivable Sigma (j_tm Gamma c (eqT (eqq W X a b t z) q q')) ->
    derivable Sigma (j_tm Gamma (cube t z q q' c)
      (eqT (eqq W B (thenm W X B a p) (thenm W X B b p) (P t) (P z)) (post t z q) (post t z q')))).
  { intros t z q q' c tt zt qt qt' cap.
    pose proof (post_unary_cube_typed Sigma Gamma W X B a b t z q q' c p checked Wt Xt Bt pt a_type bt tt zt qt qt' cap) as H.
    cbn zeta in H. now rewrite post_unary_cube_type,post_unary_eq_comparison_type in H. }
  pose proof (posted _ _ _ xt ut lt) as Lt.
  pose proof (posted _ _ _ xt ut lt') as Lt'.
  pose proof (posted _ _ _ yt vt rt) as Rt.
  pose proof (posted _ _ _ yt vt rt') as Rt'.
  pose proof (posted _ _ _ ut vt field_t) as pf.
  pose proof (cubed _ _ _ _ _ xt ut lt lt' lct) as plct.
  pose proof (cubed _ _ _ _ _ yt vt rt rt' rct) as prct.
  assert (source_typed : forall L R, derivable Sigma (j_tm Gamma L (eqq W X a b x u)) ->
    derivable Sigma (j_tm Gamma R (eqq W X a b y v)) -> derivable Sigma (j_tm Gamma (source L R) U)).
  { intros. unfold source. eapply equality_endpoint_transport_typed; eassumption. }
  assert (base_typed : forall L R, derivable Sigma (j_tm Gamma L (eqq W B (thenm W X B a p) (thenm W X B b p) (P x) (P u))) ->
    derivable Sigma (j_tm Gamma R (eqq W B (thenm W X B a p) (thenm W X B b p) (P y) (P v))) ->
    derivable Sigma (j_tm Gamma (base L R) V)).
  { intros. unfold base. eapply equality_endpoint_transport_typed; eassumption. }
  pose proof (source_typed _ _ lt rt) as f0t.
  pose proof (source_typed _ _ lt' rt) as fmt.
  pose proof (source_typed _ _ lt' rt') as f1t.
  pose proof (base_typed _ _ Lt Rt) as g0t.
  pose proof (base_typed _ _ Lt' Rt) as gmt.
  pose proof (base_typed _ _ Lt' Rt') as g1t.
  pose proof (equality_endpoint_transport_change_typed true 1 A u v x y field r Sigma Gamma l l' lc
    checked A_type A_gap ut vt xt yt field_t rt lt lt' lct) as aLt.
  pose proof (equality_endpoint_transport_change_typed false 1 A u v x y field l' Sigma Gamma r r' rc
    checked A_type A_gap ut vt xt yt field_t lt' rt rt' rct) as aRt.
  pose proof (equality_endpoint_transport_change_typed true 1 K (P u) (P v) (P x) (P y) (post u v field) R Sigma Gamma L L' p_lc
    checked K_type K_gap pu pv px py pf Rt Lt Lt' plct) as bLt.
  pose proof (equality_endpoint_transport_change_typed false 1 K (P u) (P v) (P x) (P y) (post u v field) L' Sigma Gamma R R' p_rc
    checked K_type K_gap pu pv px py pf Lt' Rt Rt' prct) as bRt.
  assert (comparison_typed : forall L R, derivable Sigma (j_tm Gamma L (eqq W X a b x u)) ->
    derivable Sigma (j_tm Gamma R (eqq W X a b y v)) ->
    derivable Sigma (j_tm Gamma (comparison L R) (eqT V (post x y (source L R)) (base (post x u L) (post y v R))))).
  { intros. unfold comparison. eapply post_square_boundary_pair_point_typed; eassumption. }
  rewrite post_square_boundary_pair_naturality_type_expansion in squareLt,squareRt.
  cbn beta iota zeta in squareLt,squareRt.
  fold P in squareLt.
  fold P in squareRt.
  fold A K V in squareLt,squareRt.
  fold (post u v field) L L' R R' p_lc p_rc in squareLt,squareRt.
  fold f0 fm f1 g0 gm g1 aL aR bL bR in squareLt,squareRt.
  fold (post x y f0) (post x y fm) (post x y f1) (cube x y f0 fm aL) (cube x y fm f1 aR) in squareLt,squareRt.
  fold (comparison l r) (comparison l' r) (comparison l' r') in squareLt,squareRt.
  pose proof (equality_naturality_composition_typed 1 V
    (post x y f0) (post x y fm) (post x y f1) g0 gm g1
    (cube x y f0 fm aL) (cube x y fm f1 aR) bL bR (comparison l r) (comparison l' r) (comparison l' r')
    squareL squareR Sigma Gamma checked V_type V_gap
    (posted _ _ _ xt yt f0t) (posted _ _ _ xt yt fmt) (posted _ _ _ xt yt f1t) g0t gmt g1t
    (cubed _ _ _ _ _ xt yt f0t fmt aLt) (cubed _ _ _ _ _ xt yt fmt f1t aRt) bLt bRt
    (comparison_typed _ _ lt rt) (comparison_typed _ _ lt' rt) (comparison_typed _ _ lt' rt') squareLt squareRt)
    as [joined joined_type].
  pose proof (post_cube_transport_typed W X B p a b x y f0 fm f1 aL aR Sigma Gamma checked Wt Xt Bt pt a_type bt xt yt f0t fmt f1t aLt aRt)
    as maps_composition.
  pose proof (equality_endpoint_transport_comparison_expansion 1 (mapT W X) a b u v x y field l l' r r' lc rc) as alpha_eq.
  pose proof (equality_endpoint_transport_comparison_expansion 1 (mapT W B) (thenm W X B a p) (thenm W X B b p)
    (P u) (P v) (P x) (P y) (post u v field) L L' R R' p_lc p_rc) as beta_eq.
  fold alpha f0 fm f1 aL aR in alpha_eq.
  fold beta g0 gm g1 bL bR in beta_eq.
  set (source_comp := target_transport 1 U f0 fm f1 aL aR).
  fold source_comp in alpha_eq.
  set (base_comp := target_transport 1 V g0 gm g1 bL bR).
  fold base_comp in beta_eq.
  set (p0 := post x y f0).
  set (pm := post x y fm).
  set (p1 := post x y f1).
  set (top_comp := target_transport 1 V p0 pm p1 (cube x y f0 fm aL) (cube x y fm f1 aR)).
  set (c1 := comparison l' r').
  set (top_route := target_transport 1 V p0 p1 g1 top_comp c1).
  set (source_route := target_transport 1 V p0 p1 g1 (cube x y f0 f1 source_comp) c1).
  set (base_route := target_transport 1 V p0 g0 g1 (comparison l r) base_comp).
  assert (U_gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked f0t)) as U_type.
  pose proof (target_transport_typed Sigma Gamma 1 U _ _ _ _ _
    checked U_type U_gap f0t fmt f1t aLt aRt) as source_comp_type.
  pose proof (posted _ _ _ xt yt f0t) as p0t.
  pose proof (posted _ _ _ xt yt fmt) as pmt.
  pose proof (posted _ _ _ xt yt f1t) as p1t.
  pose proof (comparison_typed _ _ lt' rt') as c1t.
  pose proof (comparison_typed _ _ lt rt) as c0t.
  pose proof (target_transport_typed Sigma Gamma 1 V _ _ _ _ _
    checked V_type V_gap p0t pmt p1t
    (cubed _ _ _ _ _ xt yt f0t fmt aLt) (cubed _ _ _ _ _ xt yt fmt f1t aRt)) as top_comp_type.
  pose proof (cubed _ _ _ _ _ xt yt f0t f1t source_comp_type) as posted_comp_type.
  pose proof (target_transport_typed Sigma Gamma 1 V _ _ _ _ _
    checked V_type V_gap g0t gmt g1t bLt bRt) as base_comp_type.
  pose proof (target_transport_path_change_typed 1 V p0 p1 g1 c1 Sigma Gamma top_comp (cube x y f0 f1 source_comp)
    (post_cube_transport W X B p a b x y f0 fm f1 aL aR) checked V_type V_gap p0t p1t g1t
    c1t top_comp_type posted_comp_type maps_composition) as top_change.
  pose proof (target_transport_typed Sigma Gamma 1 V _ _ _ _ _
    checked V_type V_gap p0t p1t g1t top_comp_type c1t) as top_route_type.
  pose proof (target_transport_typed Sigma Gamma 1 V _ _ _ _ _
    checked V_type V_gap p0t p1t g1t posted_comp_type c1t) as source_route_type.
  pose proof (target_transport_typed Sigma Gamma 1 V _ _ _ _ _
    checked V_type V_gap p0t g0t g1t c0t base_comp_type) as base_route_type.
  set (span := eqT V p0 g1).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked base_route_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall u v, eqT span u v = cell Eq 1 span u v) by reflexivity.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_type source_route_type) as id_type.
  change (derivable Sigma (j_tm Gamma joined (eqT span top_route base_route))) in joined_type.
  change (derivable Sigma (j_tm Gamma
    (target_transport_path_change 1 V p0 p1 g1 c1 top_comp (cube x y f0 f1 source_comp)
      (post_cube_transport W X B p a b x y f0 fm f1 aL aR))
    (eqT span top_route source_route))) in top_change.
  rewrite shape in joined_type,top_change,id_type.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 span _ _ _ _ _
    checked span_type span_gap source_route_type source_route_type top_route_type id_type top_change) as back.
  unfold post_square_boundary_pair_coherence_type. rewrite alpha_eq,beta_eq. fold source_route base_route span.
  rewrite shape. eexists.
  exact (equality_path_rebase_typed Sigma Gamma true 1 span _ _ _ _ _
    checked span_type span_gap source_route_type top_route_type base_route_type back joined_type).
Qed.
End Both.
