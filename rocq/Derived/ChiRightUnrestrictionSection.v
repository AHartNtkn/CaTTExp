From CaTTExp.Derived Require Import ChiRightEquationTransport ChiForwardNaturality ChiRestrictionEquation
  ChiRightRestrictionPoint ChiRightReturnFields ChiRightUnrestriction ChiTransportedEquationReturn
  ChiReturnPaste ChiRightConeLiftEquality ChiRightReturnedComposition ChiRightReturnedPost
  ChiRightPrefixReturn ChiTransportFourPaste ChiTransportedEquationReflexivity
  ChiTriangleTransportCancellation ChiRightPrefixTransportTyping ChiConeStructures
  ChiOutgoingTransportReturn ChiRightConeTopChange ChiRightConeTyping ChiRightRestrictionNaturality
  ChiRightUnrestrictionCongruence LastCarrierUnits LastLiftTopChange ChiLeftInverse ChiRightRestriction
  ChiRightUnrestrictionOfMap ChiRightUnrestrictionPrecomposition ChiRightUnrestrictionPullback
  ChiRightUnrestrictionPullbackUnit.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering ProductProjectionTyping
  PullbackEndpointProjectionPasting SelfPullSupportingCoherences SphereBridgeTyping UnaryMapEquations
  ConeSubstitution GenericTemplateInstantiation GlueTyping NamedScope ReflexivityTemplate
  SignatureProjectionTyping SubstitutionJudgment DirectedArrowEquality LaxCommaProjectionTransport
  LiftArrowTransformEquations Presupposition PullbackLiftTotalArrow ResultTypeFormation TermFormation
  UnaryWhiskeringEquations CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  LiftCarrierFormation RecordedSignatureSyntax ResidualFormation ContractionReflexivityTyping.
From Stdlib Require Import List Lia.

Section ChiRightReturnedEquationCoreProofs.
(* Return the supplied equation after transporting it in both directions. *)
Import ListNotations.
(* Prefer unfolding the local cone formulas over the shared compositions. *)
Local Strategy 1000 [thenm postc glue].
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Core.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Definition restricted q := thenm V T E h q.
Local Definition nested q := thenm W V E t (restricted q).
Local Definition s := thenm W V T t h.
Local Definition flat q := thenm W T E s q.
Local Definition on q := thenm W E X q p.
Local Definition through_nested := on (nested u).
Local Definition through_flat := on (flat u).
Local Definition target := on z.
Local Definition associate := assoc3 W V T E t h u.
Local Definition reverse := ChiRightReturnFields.back W T E s u (nested u) associate.
Local Definition outward := post W E X p (flat u) (nested u) associate.
Local Definition inward := post W E X p (nested u) (flat u) reverse.
Local Definition unit := post W E X p z z (reflT (mapT W E) z).
Local Definition source_cancel := ChiRightReturnFields.posted_loop W T E s u (nested u) associate X p.
Local Definition target_cancel := ChiRightReturnFields.posted_unit W E X p z.
Local Definition image := post_lift_cell variance side W E X (nested u) z m p.
Local Definition prefix :=
  post_lift_cell variance side W E X (nested u) (nested u')
    (ChiRightUnrestriction.restricted_prefix variance side W V T E t h u u' ell) p.
Local Definition composite := ChiRestrictionEquation.seq_ variance side W X through_nested (on (nested u')) target prefix k.

Definition right_returned_equation_core :=
  transported_equation_return variance side W X through_nested target through_flat target outward unit inward unit
    source_cancel target_cancel image composite r.
Definition right_returned_equation_core_type :=
  transported_equation_return_type variance side W X through_nested target through_flat target outward unit inward unit
    source_cancel target_cancel image composite r.

Theorem right_returned_equation_core_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] (sg_ctx (entries H))) ->
  derivable Sigma (j_tm Gamma right_returned_equation_core right_returned_equation_core_type).
Proof.
  intros registry E_type X_type p_type T_type u_type V_type h_type args.
  destruct (read_right_cone Sigma Gamma variance side E X p V (restricted u) (restricted u')
    (pre_lift_cell variance side V T E h u u' ell) W t z m k r args) as (left & _ & r_type).
  destruct (read_left_cone Sigma Gamma variance side E V (restricted u) W t z m left)
    as (W_type & t_type & z_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_type.
  pose proof (thenm_typed Sigma Gamma W V E t (restricted u) W_type V_type E_type t_type restricted_type) as nested_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (thenm_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as flat_type.
  pose proof (assoc3_typed Sigma Gamma W V T E t h u W_type V_type T_type E_type t_type h_type u_type) as assoc_type.
  pose proof (ChiRightReturnFields.back_typed Sigma Gamma W T E s u (nested u) associate
    registry W_type T_type E_type s_type u_type nested_type assoc_type) as reverse_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as z_refl.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (flat u) (nested u) associate p
    registry W_type E_type X_type flat_type nested_type assoc_type p_type) as outward_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (nested u) (flat u) reverse p
    registry W_type E_type X_type nested_type flat_type reverse_type p_type) as inward_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z (reflT (mapT W E) z) p
    registry W_type E_type X_type z_type z_type z_refl p_type) as unit_type.
  pose proof (ChiRightReturnFields.posted_loop_typed Sigma Gamma W T E s u (nested u) associate X p
    W_type T_type E_type X_type s_type u_type p_type nested_type assoc_type) as source_cancel_type.
  pose proof (ChiRightReturnFields.posted_unit_typed Sigma Gamma W E X p z
    W_type E_type X_type p_type z_type) as target_cancel_type.
  pose proof (thenm_typed Sigma Gamma W E X (nested u) p W_type E_type X_type nested_type p_type) as through_nested_type.
  pose proof (thenm_typed Sigma Gamma W E X (flat u) p W_type E_type X_type flat_type p_type) as through_flat_type.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as target_type.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_type.
  exact (transported_equation_return_typed variance side W X through_nested target through_flat target outward unit
    inward unit source_cancel target_cancel image Sigma Gamma composite r registry W_type X_type
    through_nested_type target_type through_flat_type target_type outward_type unit_type inward_type unit_type
    source_cancel_type target_cancel_type r_type).
Qed.
End Core.
End ChiRightReturnedEquationCoreProofs.

Section ChiCheckedEquationPasteProofs.
(* Read the supplied boundary paths of a checked equality paste. *)
Import ListNotations.

Local Definition represented_edge H (c : nat * nat * tm) :=
  eq_ (generic 0 H) (var (shape_size H + fst (fst c))) (var (shape_size H + snd (fst c))).
Local Definition vertex_context H (xs : list tm) := generic_ctx 0 H ++ repeat (ty_of (generic 0 H)) (length xs).

Local Definition bounded_edge (xs : list tm) (c : nat * nat * tm) :=
  let '((i, j), _) := c in exists a b, nth_error xs i = Some a /\ nth_error xs j = Some b.

Local Lemma checked_edge_arguments Sigma Gamma H xs cs :
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  Forall (bounded_edge xs) cs ->
  derivable Sigma (j_args Gamma (rev (shape_args H ++ xs ++ map snd cs))
    (tel_ctx (vertex_context H xs ++ map (represented_edge H) cs))) ->
  Forall (typed_glue_edge Sigma Gamma H xs) cs.
Proof.
  intros H_formed. induction cs as [|[[i j] e] cs IH] using rev_ind.
  - intros. constructor.
  - intros bounded arguments.
    apply Forall_app in bounded as (prefix & last).
    destruct (Forall_inv last) as (a & b & at_i & at_j).
    rewrite !map_app, !app_assoc in arguments. cbn [map] in arguments.
    rewrite rev_app_distr, tel_ctx_app in arguments. cbn [rev tel_ctx_from app] in arguments.
    apply arguments_ext_iff in arguments as [tail head].
    apply Forall_app. split.
    + apply IH; [exact prefix|now rewrite <- app_assoc in tail].
    + constructor; [|constructor].
      exists a, b. split; [exact at_i|]. split; [exact at_j|].
      assert (width : length (vertex_context H xs ++ map (represented_edge H) cs) =
        length (shape_args H ++ xs ++ map snd cs)).
      { unfold vertex_context. rewrite !length_app, !length_map, repeat_length,
          generic_ctx_length, template_shape_args_length. lia. }
      rewrite width in head.
      rewrite <- app_assoc in head.
      rewrite template_lower_instance in head.
      unfold represented_edge in head. cbn [fst snd] in head. rewrite subst_eq_ in head.
      rewrite (template_generic_instance Sigma Gamma H (xs ++ map snd cs) H_formed) in head.
      change (derivable Sigma (j_tm Gamma e
        (eq_ H (template_level_instance (shape_args H ++ xs ++ map snd cs) (shape_size H + i))
          (template_level_instance (shape_args H ++ xs ++ map snd cs) (shape_size H + j))))) in head.
      rewrite <- template_shape_args_length in head.
      assert (at_i' : nth_error (xs ++ map snd cs) i = Some a)
        by (rewrite nth_error_app1; [exact at_i|apply nth_error_Some; congruence]).
      assert (at_j' : nth_error (xs ++ map snd cs) j = Some b)
        by (rewrite nth_error_app1; [exact at_j|apply nth_error_Some; congruence]).
      now rewrite (template_level_extension _ _ _ _ at_i'), (template_level_extension _ _ _ _ at_j') in head.
Qed.

Theorem checked_glue_edges Sigma Gamma H xs cs i j C :
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  Forall (bounded_edge xs) cs ->
  derivable Sigma (j_tm Gamma (glue H xs cs i j) C) ->
  Forall (typed_glue_edge Sigma Gamma H xs) cs.
Proof.
  intros H_formed bounded checked.
  apply checked_edge_arguments; [exact H_formed|exact bounded|].
  unfold glue, gencoh in checked. cbv zeta in checked.
  unfold vertex_context, represented_edge. rewrite <- app_assoc.
  exact (SignatureProjectionTyping.typed_coherence_arguments _ _ _ _ _ _ checked).
Qed.

Lemma checked_glue_four Sigma Gamma H x0 x1 x2 x3 x4 e0 e1 e2 e3 C :
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma
    (glue H [x0; x1; x2; x3; x4] [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)] 0 4) C) ->
  derivable Sigma (j_tm Gamma e0 (eq_ H x0 x1)) /\
  derivable Sigma (j_tm Gamma e1 (eq_ H x1 x2)) /\
  derivable Sigma (j_tm Gamma e2 (eq_ H x2 x3)) /\
  derivable Sigma (j_tm Gamma e3 (eq_ H x3 x4)).
Proof.
  intros H_type checked.
  assert (indices : Forall (bounded_edge [x0; x1; x2; x3; x4]) [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)]).
  { repeat constructor; cbn [bounded_edge fst snd]; do 2 eexists; split; reflexivity. }
  pose proof (checked_glue_edges Sigma Gamma H _ _ _ _ C H_type indices checked) as edges.
  pose proof (Forall_inv edges) as h0.
  pose proof (Forall_inv (Forall_inv_tail edges)) as h1.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail edges))) as h2.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail edges)))) as h3.
  cbn [typed_glue_edge nth_error] in h0,h1,h2,h3.
  destruct h0 as (a & b & [= <-] & [= <-] & h0).
  destruct h1 as (a & b & [= <-] & [= <-] & h1).
  destruct h2 as (a & b & [= <-] & [= <-] & h2).
  destruct h3 as (a & b & [= <-] & [= <-] & h3).
  exact (conj h0 (conj h1 (conj h2 h3))).
Qed.
End ChiCheckedEquationPasteProofs.

Section ChiRightReturnedLastProofs.
(* The last rebased entry of the right χ return with its inverse prefix. *)
Import ListNotations.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation action := lift_transport_arrow_equation.
Local Abbreviation seq_ := ChiRestrictionEquation.seq_.
Local Abbreviation path := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation post := post_lift_cell.

Local Lemma pasted_equation_endpoints Sigma Gamma variance side W X a b x y e f h :
  let C := eqT (arrv variance side W X a b) x y in
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma h (eqT C e f)) ->
  derivable Sigma (j_tm Gamma e C) /\ derivable Sigma (j_tm Gamma f C).
Proof.
  intros C registry typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed)) as formed.
  destruct variance, side; now apply typed_cell_endpoints in formed.
Qed.

Section Last.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t z m k r : tm).
Local Definition chirightreturnedlast_s := thenm W V T t h.
Local Definition chirightreturnedlast_flat q := thenm W T E chirightreturnedlast_s q.
Local Definition chirightreturnedlast_nested q := thenm W V E t (thenm V T E h q).
Local Definition chirightreturnedlast_on q := thenm W E X q p.
Local Definition assoc_path q := assoc3 W V T E t h q.
Local Definition reverse_path q := ChiRightReturnFields.back W T E chirightreturnedlast_s q (chirightreturnedlast_nested q) (assoc_path q).
Local Definition l q := path W E X p (chirightreturnedlast_flat q) (chirightreturnedlast_nested q) (assoc_path q).
Local Definition L q := path W E X p (chirightreturnedlast_nested q) (chirightreturnedlast_flat q) (reverse_path q).
Local Definition chirightreturnedlast_unit := path W E X p z z (reflT (mapT W E) z).
Local Definition original := ChiRightUnrestriction.original_prefix variance side W T E u u' ell chirightreturnedlast_s.
Local Definition chirightreturnedlast_restricted := ChiRightUnrestriction.restricted_prefix variance side W V T E t h u u' ell.
Local Definition forward := ChiRestrictionEquation.chi_precompose_comparison variance side W V T E t h u u' ell.
Local Definition backward := inverse_right_prefix variance side W V T E t h u u' ell.
Local Definition pref := post variance side W E X (chirightreturnedlast_nested u) (chirightreturnedlast_nested u') chirightreturnedlast_restricted p.
Local Definition pref' := post variance side W E X (chirightreturnedlast_flat u) (chirightreturnedlast_flat u') original p.
Local Definition pref_forward := ChiRestrictionEquation.prefix_comparison variance side W E X p
  (chirightreturnedlast_nested u) (chirightreturnedlast_nested u') (chirightreturnedlast_flat u) (chirightreturnedlast_flat u') (assoc_path u) (assoc_path u') chirightreturnedlast_restricted original forward.
Local Definition pref_backward := ChiRestrictionEquation.prefix_comparison variance side W E X p
  (chirightreturnedlast_flat u) (chirightreturnedlast_flat u') (chirightreturnedlast_nested u) (chirightreturnedlast_nested u') (reverse_path u) (reverse_path u') original chirightreturnedlast_restricted backward.
Local Definition m' := restrict_m variance side E T u V h W t z m.
Local Definition k' := restrict_k variance side E X p T u' V h W t z k.
Local Definition m'' := ChiRightReturnFields.restored_m variance side E T u V h W t z m.
Local Definition k'' := ChiRightReturnFields.restored_k variance side E X p T u' V h W t z k.
Local Definition r' := cone_comparison variance side E X p T u u' ell V h W t z m k r.
Local Definition r'' := ChiRightUnrestriction.equation_at_prefix variance side W E X p T u u' ell V h t chirightreturnedlast_s
  (reflT (mapT W T) chirightreturnedlast_s) z m' k' r' backward.
Local Abbreviation a := (chirightreturnedlast_on (chirightreturnedlast_nested u)).
Local Abbreviation b := (chirightreturnedlast_on (chirightreturnedlast_nested u')).
Local Abbreviation A := (chirightreturnedlast_on (chirightreturnedlast_flat u)).
Local Abbreviation B := (chirightreturnedlast_on (chirightreturnedlast_flat u')).
Local Abbreviation c := (chirightreturnedlast_on z).
Local Abbreviation F := (arrv variance side W X A c).
Local Abbreviation R := (arrv variance side W X a c).
Local Abbreviation move_plus := (move variance side W X a c A c (l u) chirightreturnedlast_unit).
Local Abbreviation move_minus := (move variance side W X A c a c (L u) chirightreturnedlast_unit).
Local Abbreviation action_minus := (action variance side W X A c a c (L u) chirightreturnedlast_unit).
Local Definition x := post variance side W E X (chirightreturnedlast_nested u) z m p.
Local Definition y := seq_ variance side W X a b c pref k.
Local Definition f0 := post variance side W E X (chirightreturnedlast_flat u) z m' p.
Local Definition f1 := move_plus x.
Local Definition f2 := move_plus y.
Local Definition f3 := seq_ variance side W X A B c (move variance side W X a b A B (l u) (l u') pref) k'.
Local Definition f4 := seq_ variance side W X A B c pref' k'.
Local Definition e0 := lift_moved_arrow_postcomposition variance side W E X (chirightreturnedlast_nested u) z (chirightreturnedlast_flat u) z
  (assoc_path u) (reflT (mapT W E) z) m p.
Local Definition e1 := action variance side W X a c A c (l u) chirightreturnedlast_unit x y r.
Local Definition e2 := ChiRestrictionEquation.chi_transport_composite variance side W X a b c A B c
  (l u) (l u') chirightreturnedlast_unit pref k.
Local Definition e3 := ChiRestrictionEquation.chi_compose_comparison variance side W X A B c
  (move variance side W X a b A B (l u) (l u') pref) pref' k' pref_forward.

Local Definition x0 := post variance side W E X (chirightreturnedlast_nested u) z m'' p.
Local Definition x1 := move_minus f0.
Local Definition x2 := move_minus f1.
Local Definition y0 := move_minus f2.
Local Definition y1 := move_minus f3.
Local Definition y2 := move_minus f4.
Local Definition y3 := seq_ variance side W X a b c (move variance side W X A B a b (L u) (L u') pref') k''.
Local Definition y4 := seq_ variance side W X a b c pref k''.
Local Definition out0 := lift_moved_arrow_postcomposition variance side W E X (chirightreturnedlast_flat u) z (chirightreturnedlast_nested u) z
  (reverse_path u) (reflT (mapT W E) z) m' p.
Local Definition out1 := action_minus f0 f1 e0.
Local Definition middle := action_minus f1 f2 e1.
Local Definition mid1 := action_minus f2 f3 e2.
Local Definition mid2 := action_minus f3 f4 e3.
Local Definition back1 := ChiRestrictionEquation.chi_transport_composite variance side W X A B c a b c
  (L u) (L u') chirightreturnedlast_unit pref' k'.
Local Definition back2 := ChiRestrictionEquation.chi_compose_comparison variance side W X a b c
  (move variance side W X A B a b (L u) (L u') pref') pref k'' pref_backward.
Local Definition back3 := ChiRightConeRebase.change_outgoing variance side W X a b c pref k'' k
  (right_return_k variance side E X p T u' V h W t z k).
Local Definition left := post_lift_arrow_equation variance side W E X p (chirightreturnedlast_nested u) z m'' m
  (right_return_m variance side E T u V h W t z m).
Local Definition expanded := action_minus f0 f4 r'.
Local Definition chirightreturnedlast_source_cancel := ChiRightReturnFields.posted_loop W T E chirightreturnedlast_s u (chirightreturnedlast_nested u) (assoc_path u) X p.
Local Definition chirightreturnedlast_target_cancel := ChiRightReturnFields.posted_unit W E X p z.
Local Definition ret q := ChiTransportedEquationReturn.returned variance side W X a c A c (l u) chirightreturnedlast_unit (L u) chirightreturnedlast_unit
  chirightreturnedlast_source_cancel chirightreturnedlast_target_cancel q.
Local Definition to_y := directed_arrow_equality_chain variance side W X a c x2 y0 y middle (ret y).
Local Definition left_compare := right_returned_post variance side W E X p T u V h t z m.
Local Definition right_compare := right_returned_composition variance side W E X p T u u' ell V h t z k.
Local Definition expand_compare := transported_four_paste variance side W X A c a c (L u) chirightreturnedlast_unit
  f0 f1 f2 f3 f4 e0 e1 e2 e3.
Local Definition naturality := right_returned_equation_core variance side W E X p T u u' ell V h t z m k r.

Definition right_returned_last_rebased :=
  ChiRightConeRebase.rebase_right_cone_equation variance side W E X p (chirightreturnedlast_nested u) (chirightreturnedlast_nested u') z pref
    m'' m k'' k r'' (right_return_m variance side E T u V h W t z m)
    (right_return_k variance side E X p T u' V h W t z k).
Local Definition normalized := glue (view R) [x2; x; y] [(0,1,ret x);(0,2,to_y)] 1 2.
Local Definition normalize := return_paste variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x
  out0 out1 middle mid1 mid2 back1 back2 back3 left (ret x) (ret y) expanded left_compare right_compare expand_compare.
Local Definition cancel := cancel_return_paste variance side W X a c x2 x y (ret x) r to_y naturality.
Definition right_returned_last := ChiTransportedEquationReflexivity.equation_chain variance side W X a c x y right_returned_last_rebased normalized r
  normalize cancel.
Definition right_returned_last_type := eqT (eqT R x y) right_returned_last_rebased r.

Local Opaque post_lift_cell pre_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
  ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison reverse_transport_readout.
Local Lemma forward_shape :
  r' = glue (view F) [f0;f1;f2;f3;f4] [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)] 0 4.
Proof.
  with_strategy opaque [post_lift_cell pre_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
    ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison] reflexivity.
Qed.

Local Lemma backward_shape :
  r'' = glue (view R) [x0;x1;y2;y3;y4] [(0,1,out0);(1,2,expanded);(2,3,back1);(3,4,back2)] 0 4.
Proof.
  with_strategy opaque [post_lift_cell pre_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
    ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison] reflexivity.
Qed.

Local Lemma normalized_type_shape :
  return_paste_type variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x out0 middle back1 back2 back3
    left (ret x) (ret y) expanded = eqT (eqT R x y) right_returned_last_rebased normalized.
Proof. unfold return_paste_type, right_returned_last_rebased. rewrite backward_shape. reflexivity. Qed.


Local Lemma right_last_from_comparisons Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma (l u) (eqm W X A a)) ->
  derivable Sigma (j_tm Gamma (L u) (eqm W X a A)) ->
  derivable Sigma (j_tm Gamma chirightreturnedlast_unit (eqm W X c c)) ->
  derivable Sigma (j_tm Gamma chirightreturnedlast_source_cancel
    (eqq W X a a (CylinderEvaluationPostcomposition.cylinder_endpoint_chain W X a A a (L u) (l u))
      (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma chirightreturnedlast_target_cancel
    (eqq W X c c (CylinderEvaluationPostcomposition.cylinder_endpoint_chain W X c c c chirightreturnedlast_unit chirightreturnedlast_unit)
      (reflT (mapT W X) c))) ->
  derivable Sigma (j_tm Gamma r (eqT R x y)) ->
  derivable Sigma (j_tm Gamma r' (eqT F f0 f4)) ->
  derivable Sigma (j_tm Gamma r'' (eqT R x0 y4)) ->
  derivable Sigma (j_tm Gamma left (eqT R x0 x)) ->
  derivable Sigma (j_tm Gamma back3 (eqT R y4 y)) ->
  derivable Sigma (j_tm Gamma left_compare (right_returned_post_type variance side W E X p T u V h t z m)) ->
  derivable Sigma (j_tm Gamma right_compare (right_returned_composition_type variance side W E X p T u u' ell V h t z k)) ->
  derivable Sigma (j_tm Gamma naturality (right_returned_equation_core_type variance side W E X p T u u' ell V h t z m k r)) ->
  derivable Sigma (j_tm Gamma right_returned_last right_returned_last_type).
Proof.
  intros registry W_type X_type a_type A_type c_type l_type L_type unit_type source_type target_type r_type
    forward_type backward_type left_type back3_type left_compare_type right_compare_type naturality_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry r_type)
    as (x_type & y_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X A c _ _ _ registry forward_type)
    as (f0_type & f4_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry x_type)) as R_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry f0_type)) as F_formed.
  rewrite forward_shape in forward_type.
  rewrite backward_shape in backward_type.
  assert (right_view : ty_of (view R) = R) by (destruct variance, side; reflexivity).
  assert (forward_view : ty_of (view F) = F) by (destruct variance, side; reflexivity).
  assert (right_edge : forall q q', eq_ (view R) q q' = eqT R q q') by (destruct variance, side; reflexivity).
  assert (forward_edge : forall q q', eq_ (view F) q q' = eqT F q q') by (destruct variance, side; reflexivity).
  rewrite <- right_view in R_formed. rewrite <- forward_view in F_formed.
  destruct (checked_glue_four Sigma Gamma _ _ _ _ _ _ _ _ _ _ _ F_formed forward_type)
    as (e0_type & e1_type & e2_type & e3_type).
  destruct (checked_glue_four Sigma Gamma _ _ _ _ _ _ _ _ _ _ _ R_formed backward_type)
    as (out0_type & expanded_type & back1_type & back2_type).
  rewrite forward_edge in e0_type,e1_type,e2_type,e3_type.
  rewrite right_edge in out0_type,expanded_type,back1_type,back2_type.
  pose proof (transported_four_paste_typed Sigma Gamma variance side W X A c a c (L u) chirightreturnedlast_unit
    f0 f1 f2 f3 f4 e0 e1 e2 e3) as distribution.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X A c _ _ _ registry e1_type)
    as (f1_type & f2_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X A c _ _ _ registry e3_type)
    as (f3_type & _).
  specialize (distribution W_type X_type A_type c_type a_type c_type L_type unit_type
    f0_type f1_type f2_type f3_type f4_type e0_type e1_type e2_type e3_type).
  unfold transported_four_paste_type in distribution. cbv zeta in distribution.
  rewrite <- forward_shape in distribution.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c (L u) chirightreturnedlast_unit f0 f1 e0
    registry W_type X_type A_type c_type a_type c_type L_type unit_type e0_type) as out1_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c (L u) chirightreturnedlast_unit f1 f2 e1
    registry W_type X_type A_type c_type a_type c_type L_type unit_type e1_type) as middle_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c (L u) chirightreturnedlast_unit f2 f3 e2
    registry W_type X_type A_type c_type a_type c_type L_type unit_type e2_type) as mid1_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c (L u) chirightreturnedlast_unit f3 f4 e3
    registry W_type X_type A_type c_type a_type c_type L_type unit_type e3_type) as mid2_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry out0_type)
    as (x0_type & x1_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry middle_type)
    as (x2_type & y0_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry mid2_type)
    as (y1_type & y2_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry back2_type)
    as (y3_type & y4_type).
  pose proof (ChiTransportedEquationReturn.returned_arrow_typed variance side W X a c A c (l u) chirightreturnedlast_unit (L u) chirightreturnedlast_unit
    chirightreturnedlast_source_cancel chirightreturnedlast_target_cancel Sigma Gamma) as returned.
  destruct (returned x registry W_type X_type a_type c_type A_type c_type l_type unit_type L_type unit_type
    source_type target_type x_type) as (_ & _ & ret_x_type).
  destruct (returned y registry W_type X_type a_type c_type A_type c_type l_type unit_type L_type unit_type
    source_type target_type y_type) as (_ & _ & ret_y_type).
  change (derivable Sigma (j_tm Gamma expand_compare
    (eqT (eqT R x1 y2) expanded (forward_paste R x1 x2 y0 y1 y2 out1 middle mid1 mid2)))) in distribution.
  change (derivable Sigma (j_tm Gamma left_compare (eqT (eqT R x0 x) left
    (fst (goal_paths variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x
      out0 out1 mid1 mid2 back1 back2 back3 (ret x)))))) in left_compare_type.
  change (derivable Sigma (j_tm Gamma right_compare (eqT (eqT R y0 y)
    (snd (goal_paths variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x
      out0 out1 mid1 mid2 back1 back2 back3 (ret x))) (ret y)))) in right_compare_type.
  pose proof (return_paste_typed Sigma Gamma variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x
    out0 out1 middle mid1 mid2 back1 back2 back3 left (ret x) (ret y) expanded left_compare right_compare expand_compare
    W_type X_type a_type c_type x0_type x1_type x2_type y0_type y1_type y2_type y3_type y4_type y_type x_type
    out0_type out1_type middle_type mid1_type mid2_type back1_type back2_type back3_type left_type ret_x_type ret_y_type
    expanded_type left_compare_type right_compare_type distribution) as first.
  rewrite normalized_type_shape in first.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c x2 y0 y middle (ret y)
    registry W_type X_type a_type c_type x2_type y0_type y_type middle_type ret_y_type) as to_y_type.
  change (derivable Sigma (j_tm Gamma naturality
    (eqT (eqT R x2 y) to_y (directed_arrow_equality_chain variance side W X a c x2 x y (ret x) r)))) in naturality_type.
  pose proof (cancel_return_paste_typed Sigma Gamma variance side W X a c x2 x y (ret x) r to_y naturality
    W_type X_type a_type c_type x2_type x_type y_type ret_x_type r_type to_y_type naturality_type) as second.
  destruct (pasted_equation_endpoints Sigma Gamma variance side W X a c x y _ _ _ registry first)
    as (rebased_type & normalized_type).
  exact (ChiTransportedEquationReflexivity.equation_chain_typed Sigma Gamma variance side W X a c x y
    right_returned_last_rebased normalized r normalize cancel
    W_type X_type a_type c_type x_type y_type rebased_type normalized_type r_type first second).
Qed.
End Last.
End ChiRightReturnedLastProofs.

Section ChiRightReturnIdentityProofs.
(* The pointwise and universal identities for right restriction return. *)
Import ListNotations.

(* Instantiate the right-return equation calculation at any restricted cone. *)
Section Instance.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation s := (chirightreturnedlast_s W T V h t).
Local Abbreviation flat := (chirightreturnedlast_flat W E T V h t).
Local Abbreviation nested := (chirightreturnedlast_nested W E T V h t).
Local Abbreviation on := (chirightreturnedlast_on W E X p).
Local Abbreviation associate := (assoc_path W E T V h t).
Local Abbreviation reverse := (reverse_path W E T V h t).
Local Abbreviation m' := (m' variance side W E T u V h t z m).
Local Abbreviation k' := (k' variance side W E X p T u' V h t z k).
Local Abbreviation m'' := (m'' variance side W E T u V h t z m).
Local Abbreviation k'' := (k'' variance side W E X p T u' V h t z k).
Local Abbreviation r' := (r' variance side W E X p T u u' ell V h t z m k r).
Local Abbreviation r'' := (r'' variance side W E X p T u u' ell V h t z m k r).
Local Abbreviation prefix := (backward variance side W E T u u' ell V h t).
Local Abbreviation a := (on (nested u)).
Local Abbreviation A := (on (flat u)).
Local Abbreviation c := (on z).
Local Abbreviation x0 := (x0 variance side W E X p T u V h t z m).
Local Abbreviation x := (x variance side W E X p T u V h t z m).
Local Abbreviation y := (y variance side W E X p T u u' ell V h t z k).
Local Abbreviation y4 := (y4 variance side W E X p T u u' ell V h t z k).
Local Abbreviation f0 := (f0 variance side W E X p T u V h t z m).
Local Abbreviation f4 := (f4 variance side W E X p T u u' ell V h t z k).
Local Abbreviation F := (arrv variance side W X A c).
Local Abbreviation R := (arrv variance side W X a c).

Local Opaque pre_lift_cell post_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
  ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison reverse_transport_readout.

Theorem right_returned_last_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] (sg_ctx (entries H))) ->
  derivable Sigma (j_tm Gamma (right_returned_last variance side W E X p T u u' ell V h t z m k r)
    (right_returned_last_type variance side W E X p T u u' ell V h t z m k r)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u') _
    W t z m k r fields) as (left_fields & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m left_fields)
    as (W_type & t_type & z_type & m_type).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as coordinate_type.
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as forwarded.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m' k' r' forwarded)
    as (_ & _ & forward_type).
  pose proof (right_prefix_return_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as prefix_compare.
  unfold right_prefix_return_type, moved_prefix_equality in prefix_compare.
  destruct (pasted_equation_endpoints Sigma Gamma variance side W E (nested u) (nested u') _ _ _ _ _
    registry prefix_compare) as (_ & prefix_type).
  pose proof (right_unrestriction_at_prefix_typed variance side W E X p T u u' ell V h t s
    (reflT (mapT W T) s) z m' k' r' Sigma Gamma prefix registry E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type t_type coordinate_type forwarded prefix_type) as returned.
  change (derivable Sigma (j_tm Gamma (lft H [r''; k''; m''; z; t; W] 0) (mapT W (gen H 0)))) in returned.
  apply term_derivation_iff in returned as (premises & row & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row checked) as (_ & _ & _ & return_fields).
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u') _
    W t z m'' k'' r'' return_fields) as (returned_left & returned_k_type & backward_type).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m'' returned_left)
    as (_ & _ & _ & returned_m_type).
  destruct (right_return_arrows_typed variance side E X p T u u' V h W t z m k Sigma Gamma ell r
    registry E_type X_type p_type T_type u_type u'_type V_type h_type fields) as (m_return & k_return).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_u_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as restricted_u'_type.
  pose proof (thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type restricted_u_type) as nested_u_type.
  pose proof (thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type restricted_u'_type) as nested_u'_type.
  pose proof (thenm_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as flat_u_type.
  pose proof (thenm_typed Sigma Gamma W E X (nested u) p W_type E_type X_type nested_u_type p_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W E X (nested u') p W_type E_type X_type nested_u'_type p_type) as b_type.
  pose proof (thenm_typed Sigma Gamma W E X (flat u) p W_type E_type X_type flat_u_type p_type) as A_type.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as c_type.
  pose proof (assoc3_typed Sigma Gamma W V T E t h u W_type V_type T_type E_type t_type h_type u_type) as assoc_type.
  pose proof (ChiRightReturnFields.back_typed Sigma Gamma W T E s u (nested u) (associate u)
    registry W_type T_type E_type s_type u_type nested_u_type assoc_type) as reverse_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as z_refl.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (flat u) (nested u) (associate u) p
    registry W_type E_type X_type flat_u_type nested_u_type assoc_type p_type) as forward_path_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (nested u) (flat u) (reverse u) p
    registry W_type E_type X_type nested_u_type flat_u_type reverse_type p_type) as back_path_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z _ p
    registry W_type E_type X_type z_type z_type z_refl p_type) as unit_type.
  pose proof (ChiRightReturnFields.posted_loop_typed Sigma Gamma W T E s u (nested u) (associate u) X p
    W_type T_type E_type X_type s_type u_type p_type nested_u_type assoc_type) as source_type.
  pose proof (ChiRightReturnFields.posted_unit_typed Sigma Gamma W E X p z
    W_type E_type X_type p_type z_type) as target_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as restricted_map_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t _ _ _
    registry W_type V_type E_type t_type restricted_u_type restricted_u'_type restricted_map_type) as restricted_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X (nested u) (nested u') _ p
    registry W_type E_type X_type nested_u_type nested_u'_type restricted_type p_type) as pref_type.
  pose proof (ChiRightPrefixTransportTyping.change_outgoing_typed Sigma Gamma variance side W X a (on (nested u')) c
    _ k'' k _ W_type X_type a_type b_type c_type pref_type returned_k_type k_type k_return) as back3_type.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E X p (nested u) z m'' m _
    W_type E_type X_type p_type nested_u_type z_type returned_m_type m_type m_return) as left_type.
  pose proof (right_returned_post_typed variance side W E X p T u V h t z m Sigma Gamma
    registry W_type E_type X_type T_type V_type p_type u_type h_type t_type z_type m_type) as left_compare.
  pose proof (right_returned_composition_typed variance side W E X p T u u' ell V h t z k Sigma Gamma
    registry W_type E_type X_type T_type V_type p_type u_type u'_type h_type t_type ell_type z_type k_type) as right_compare.
  pose proof (right_returned_equation_core_typed variance side W E X p T u u' ell V h t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type V_type h_type fields) as naturality.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_type, forward_type, backward_type.
  exact (right_last_from_comparisons variance side W E X p T u u' ell V h t z m k r Sigma Gamma
    registry W_type X_type a_type A_type c_type forward_path_type back_path_type unit_type source_type target_type
    r_type forward_type backward_type left_type back3_type left_compare right_compare naturality).
Qed.
End Instance.

(* The right restriction return recovers the carrier lift of each supplied cone. *)
Section Identity.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Context (W t z m k r : tm).
Local Abbreviation restricted_u := (thenm V T E h u).
Local Abbreviation restricted_u' := (thenm V T E h u').
Local Abbreviation restricted_arrow := (pre_lift_cell variance side V T E h u u' ell).
Local Abbreviation C := (right_cone_comparison_type variance side E X p V restricted_u restricted_u' restricted_arrow W t z m k).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation coord := (reflT (mapT W T) s).
Local Abbreviation rm := (restrict_m variance side E T u V h W t z m).
Local Abbreviation rk := (restrict_k variance side E X p T u' V h W t z k).
Local Abbreviation rr := (cone_comparison variance side E X p T u u' ell V h W t z m k r).
Definition right_return_at_cone :=
  right_unrestriction_at_cone variance side W E X p T u u' ell V h t s coord z rm rk rr.
Local Definition inverse := right_unrestriction_at_prefix variance side W E X p T u u' ell V h
  t s coord z rm rk rr (inverse_right_prefix variance side W V T E t h u u' ell).
Local Abbreviation m'' := (m'' variance side W E T u V h t z m).
Local Abbreviation k'' := (k'' variance side W E X p T u' V h t z k).
Local Abbreviation r'' := (r'' variance side W E X p T u u' ell V h t z m k r).
Local Definition rebased_last := right_returned_last_rebased variance side W E X p T u u' ell V h t z m k r.
Local Definition rebased := lft H [rebased_last; k; m; z; t; W] 0.
Local Definition self := lft H [r; k; m; z; t; W] 0.
Local Definition use_inverse :=
  right_unrestriction_prefix_comparison variance side W E X p T u u' ell V h t s coord z rm rk rr
    (ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s coord)
    (inverse_right_prefix variance side W V T E t h u u' ell)
    (right_prefix_return variance side W V T E t h u u' ell).
Local Definition use_rebase :=
  right_cone_rebase_lift variance side E X p V restricted_u restricted_u' restricted_arrow W t z
    m'' k'' r'' m k (right_return_m variance side E T u V h W t z m) (right_return_k variance side E X p T u' V h W t z k).
Local Definition use_last :=
  last_lift_top_change true (gap_at side) H W C [k; m; z; t; W] rebased_last r
    (right_returned_last variance side W E X p T u u' ell V h t z m k r).
Definition right_return_to_lift :=
  cylinder_endpoint_chain W (gen H 0) right_return_at_cone inverse self use_inverse
    (cylinder_endpoint_chain W (gen H 0) inverse rebased self use_rebase use_last).

Local Opaque pre_lift_cell post_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
  ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison reverse_transport_readout.

Theorem right_return_to_lift_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;t;W] (sg_ctx (entries H))) ->
  derivable Sigma (j_tm Gamma right_return_to_lift (eqm W (gen H 0) right_return_at_cone self)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow W t z m k r fields)
    as (left & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E V restricted_u W t z m left)
    as (W_type & t_type & z_type & m_type).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as ru_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as ru'_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as re_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    registry E_type X_type p_type V_type ru_type ru'_type re_type) as (signed & _).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as coord_type.
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as restricted.
  pose proof (right_prefix_return_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as prefix.
  pose proof (right_unrestriction_prefix_comparison_typed variance side W E X p T u u' ell V h t s coord
    z rm rk rr Sigma Gamma _ _ _ registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type
    t_type coord_type restricted prefix) as first.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ first_formed) as (original_type & inverse_type).
  change (derivable Sigma (j_tm Gamma (lft H [r''; k''; m''; z; t; W] 0) (mapT W (gen H 0)))) in inverse_type.
  pose proof inverse_type as inverse_lift.
  apply term_derivation_iff in inverse_lift as (premises & row & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row checked) as (_ & _ & _ & returned_fields).
  destruct (read_right_cone Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow W t z
    m'' k'' r'' returned_fields) as (returned_left & returned_k_type & returned_r_type).
  destruct (read_left_cone Sigma Gamma variance side E V restricted_u W t z m'' returned_left) as (_ & _ & _ & returned_m_type).
  destruct (right_return_arrows_typed variance side E X p T u u' V h W t z m k Sigma Gamma ell r
    registry E_type X_type p_type T_type u_type u'_type V_type h_type fields) as (m_return & k_return).
  pose proof (right_cone_rebase_lift_typed Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    W t z m'' k'' r'' m k _ _ registry E_type X_type p_type V_type ru_type ru'_type re_type
    W_type t_type z_type returned_m_type returned_k_type returned_r_type m_type k_type m_return k_return) as second.
  pose proof (right_returned_last_typed variance side W E X p T u u' ell V h t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as top_comparison.
  assert (C_shape : C =
    eqT (arrv variance side W X (chirightreturnedlast_on W E X p (chirightreturnedlast_nested W E T V h t u)) (chirightreturnedlast_on W E X p z))
      (x variance side W E X p T u V h t z m) (y variance side W E X p T u u' ell V h t z k)).
  { rewrite ChiRightEquationTransport.right_comparison_shape. reflexivity. }
  unfold right_returned_last_type in top_comparison.
  rewrite <- C_shape in top_comparison.
  change (derivable Sigma (j_tm Gamma
    (right_returned_last variance side W E X p T u u' ell V h t z m k r) (eqT C rebased_last r))) in top_comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r_type)) as C_formed.
  assert (rebased_last_type : derivable Sigma (j_tm Gamma rebased_last C)).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry top_comparison)) as top_formed.
    destruct variance, side; now apply typed_cell_endpoints in top_formed as [typed _]. }
  pose proof (right_cone_tail_args Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    W t z m k left k_type) as tail.
  pose proof (right_cone_top_change_typed Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    W t z m k rebased_last r _ registry signed tail C_formed rebased_last_type r_type top_comparison) as third.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second)) as second_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ second_formed) as (_ & rebased_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry third)) as third_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ third_formed) as (_ & self_type).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry self_type))) as (_ & H_type & _).
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0) inverse rebased self _ _
    W_type H_type inverse_type rebased_type self_type second third) as tail1.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W (gen H 0) right_return_at_cone inverse self _ _
    W_type H_type original_type inverse_type self_type first tail1).
Qed.
End Identity.

(* At the restricted generators, the right return recovers the identity. *)
Section GeneratorIdentity.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (gen H 3).
Local Abbreviation k := (gen H 4).
Local Abbreviation r := (gen H 5).
Local Abbreviation restricted_u := (thenm V T E h u).
Local Abbreviation restricted_u' := (thenm V T E h u').
Local Abbreviation restricted_arrow := (pre_lift_cell variance side V T E h u u' ell).
Local Definition chirightreturnidentity_original := right_restriction_return variance side E X p T u u' ell V h.
Local Definition generator_lift := lft H [r; k; m; z; t; W] 0.
Local Definition to_lift := right_return_to_lift variance side E X p T u u' ell V h W t z m k r.
Local Definition use_unit := last_first_carrier_unit (firstn 5 (entries H)).
Definition right_return_identity :=
  cylinder_endpoint_chain W W chirightreturnidentity_original generator_lift (id_ob W) to_lift use_unit.

Theorem right_return_identity_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_return_identity (eqm W W chirightreturnidentity_original (id_ob W))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as fields.
  pose proof (right_return_to_lift_typed variance side E X p T u u' ell V h W t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields) as lift_path.
  destruct (read_right_cone Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow W t z m k r fields)
    as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E V restricted_u W t z m left) as (W_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as ru_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as ru'_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as re_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V restricted_u restricted_u' restricted_arrow
    registry E_type X_type p_type V_type ru_type ru'_type re_type) as (signed & _).
  assert (shape : Sg Last (firstn 5 (entries H) ++ [carrier]) = H).
  { exact (Logic.proj1 (right_cone_carrier_shape variance side E X p V restricted_u restricted_u' restricted_arrow)). }
  assert (generated : gens H = [r; k; m; z; t; W]).
  { destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p V restricted_u restricted_u' restricted_arrow) as (width & _).
    change (sg_size H = 6) in width. unfold gens. now rewrite width. }
  pose proof (last_first_carrier_unit_typed (firstn 5 (entries H)) Sigma Gamma registry) as unit.
  change (operation_entries (entries (Sg Last (firstn 5 (entries H) ++ [carrier]))) ->
    signature_over Sigma Gamma Last (entries (Sg Last (firstn 5 (entries H) ++ [carrier]))) ->
    derivable Sigma (j_tm Gamma use_unit
      (eqm (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0)
        (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0)
        (lft (Sg Last (firstn 5 (entries H) ++ [carrier])) (gens (Sg Last (firstn 5 (entries H) ++ [carrier]))) 0)
        (id_ob (gen (Sg Last (firstn 5 (entries H) ++ [carrier])) 0))))) in unit.
  rewrite shape, generated in unit.
  pose proof (right_cone_operations variance side E X p V restricted_u restricted_u' restricted_arrow) as operations.
  specialize (unit operations signed).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lift_path)) as lift_formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ lift_formed) as (return_type & self_type).
  pose proof (object_identity_typed Sigma Gamma W W_type) as id_type.
  unfold right_return_identity.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W W chirightreturnidentity_original generator_lift (id_ob W) _ _
    W_type W_type return_type self_type id_type lift_path unit).
Qed.
End GeneratorIdentity.
End ChiRightReturnIdentityProofs.

Section ChiRightUnrestrictionSectionProofs.
(* Reduce the coordinate pullback section to the return at the universal right cone. *)
Import ListNotations.

Section SectionPath.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation q := (gen H 1).
Local Abbreviation rho := (chi_right_restriction variance side E X p T u u' ell V h).
Local Abbreviation D := (pull_sg V U T h pi).
Local Abbreviation f := (right_unrestriction_pullback_section_map variance side E X p T u u' ell V h).
Local Abbreviation g := (right_unrestriction_pullback_map variance side E X p T u u' ell V h).
Local Abbreviation coord := (right_unrestriction_pullback_section_square variance side E X p T u u' ell V h).
Local Abbreviation evaluated := (right_unrestriction_of_map variance side E X p T u u' ell V h H0 q rho coord).
Local Abbreviation returned := (right_restriction_return variance side E X p T u u' ell V h).
Local Abbreviation composite := (thenm H0 (gen D 0) H0 f g).

Definition right_unrestriction_universal_comparison_type := eqm H0 H0 evaluated returned.
Definition right_unrestriction_section_from_universal path :=
  chain_three_maps H0 H0 composite evaluated returned (id_ob H0)
    (right_unrestriction_pullback_section_evaluation variance side E X p T u u' ell V h)
    path (right_return_identity variance side E X p T u u' ell V h).
Theorem right_unrestriction_section_from_universal_typed Sigma Gamma path :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma path right_unrestriction_universal_comparison_type) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_section_from_universal path)
    (right_unrestriction_section_type variance side E X p T u u' ell V h)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type path_type.
  destruct (right_unrestriction_pullback_section_data_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type)
    as (H_type & D_type & f_type & g_type & evaluation).
  pose proof (right_return_identity_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as identity_return.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry path_type)) as formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & evaluated_type & returned_type & _).
  pose proof (thenm_typed Sigma Gamma H0 (gen D 0) H0 f g H_type D_type H_type f_type g_type) as composite_type.
  pose proof (object_identity_typed Sigma Gamma H0 H_type) as id_type.
  exact (chain_three_maps_typed Sigma Gamma H0 H0 composite evaluated returned (id_ob H0) _ _ _
    H_type H_type composite_type evaluated_type returned_type id_type evaluation path_type identity_return).
Qed.
End SectionPath.
End ChiRightUnrestrictionSectionProofs.
