From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ConeSubstitution LiftAtomSubstitution RecordedMorphismSources
  SourceSubstitution StructureSourceSubstitution CheckedSignaturePrefixes OrdinaryLastLiftFormation
  CompleteSubstitution JudgmentPresentations MorphismContextSubstitution MorphismContractionComputation
  MorphismPrefixFormation MorphismTelescopeFormation OrdinaryMorphismFormation Presupposition RuleScope
  RuleWidths ScopePremises SignatureContractionSubstitution SignatureScope SubstitutionJudgment
  TypedRenaming TypingScope ConePartsSubstitution FibrationSubstitution FibrationUnaryWhiskering
  RecordedSignatureSyntax PullConeSubstitution RenamingSound RenamingSyntax ResultTypeFormation Substitution
  EqualityTelescopeFormation LaxCommaTransport ProductProjectionTyping TermFormation PasteSubstitution
  UnaryArrowTransport UnaryMapEquations.
From Stdlib Require Import Lia.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionEquation
  ChiRightRestrictionPoint ChiRightCanonicalCoordinate ChiRightConeTopChange ChiRightConeTyping
  ChiRightRestrictionNaturality ChiRightUnrestriction ChiLeftCoordinateIdentity
  ChiRightUnrestrictionCongruence ChiRightUnrestrictionWhiskeredEquation ChiRightUpperLiftComponents
  ChiRightUpperMorphismReadout ChiSourceChange ChiTransportedEquationReturn LastMorphismUpperArgument
  UnaryDirectedTransport.

Section LastCarrierTopCarriedSubstitutionProofs.
(* Substitution of the carried term at a top field with a single object source. *)
Import ListNotations.

Lemma last_carrier_top_carried_substitution f later A Z x sigma h :
  let es := later ++ [carrier] in
  let a := atom_of A [Some 1] in
  let P := Sg Last (field A [Some 1] :: es) in
  carrier_cone es ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  Forall (recorded_source_placement es) (sources a) ->
  length sigma = total entry_size es ->
  sub f (carried_ (part_at P (x :: sigma) (length es)) h) =
  carried_ (part_at (sub_sg f P) (sub_args f (x :: sigma)) (length es)) (sub_args f h).
Proof.
  intros es a P carrier base placed width.
  set (es' := entries (sub_sg f (Sg Last es))).
  assert (len : length es' = length es) by (apply substituted_signature_length).
  assert (same : substitute_atom f (total entry_size es) a =
    atom_of (sub_ty (up_sub (total entry_size es) f) A) [Some 1]).
  {
    unfold a, substitute_atom, atom_of, inputs.
    cbn [atom_ty sources]. rewrite base, ConeSubstitution.view_substitution.
    unfold sub_hom. cbn [base_of]. rewrite base. cbn [map combine].
    reflexivity.
  }
  assert (one : cone_ones es' (sub_args f sigma) = sub_args f (cone_ones es sigma)).
  { symmetry. exact (cone_ones_substitution f Last es sigma carrier width). }
  assert (atom_source : sources a = [of_ty (var (total entry_size later)) (Some 1)]).
  { unfold a, atom_of, inputs. now rewrite base. }
  change (sub f (carried_ (part_at P (x :: sigma) (length es)) h) =
    carried_ (part_at (Sg Last (field (sub_ty (up_sub (total entry_size es) f) A) [Some 1] :: es'))
      (sub f x :: sub_args f sigma) (length es)) (sub_args f h)).
  unfold P, part_at. cbn [entries length]. rewrite len.
  replace (S (length es) - length es) with 1 by lia.
  cbn [Nat.sub nth skipn carried_].
  change (sub f (con (eMor (Sg Last es) sigma) (gen_C no_self Last es a sigma (cone_ones es sigma))
    (point_of no_self Last es a sigma (cone_ones es sigma) x) h) =
    con (eMor (Sg Last es') (sub_args f sigma))
      (gen_C no_self Last es' (atom_of (sub_ty (up_sub (total entry_size es) f) A) [Some 1])
        (sub_args f sigma) (cone_ones es' (sub_args f sigma)))
      (point_of no_self Last es' (atom_of (sub_ty (up_sub (total entry_size es) f) A) [Some 1])
        (sub_args f sigma) (cone_ones es' (sub_args f sigma)) (sub f x)) (sub_args f h)).
  rewrite <- same, one.
  assert (as_object : a = Atom A [of_ty (var (total entry_size later)) (Some 1)]).
  { unfold a, atom_of, inputs. now rewrite base. }
  assert (src' : substitute_atom f (total entry_size es) a =
    Atom (sub_ty (up_sub (total entry_size es) f) A) [of_ty (sub (up_sub (total entry_size es) f) (var (total entry_size later))) (Some 1)]).
  { rewrite as_object. reflexivity. }
  assert (arg_width : length (cone_ones es sigma) = total mor_size es)
    by now apply cone_ones_length.
  assert (base_exists : base_of (view (atom_ty a)) <> None) by (change (base_of (view A) <> None); rewrite base; discriminate).
  pose proof (gen_C_placed_substitution f Last es a sigma (cone_ones es sigma) base_exists placed width) as C.
  pose proof (point_of_placed_substitution f Last es a sigma (cone_ones es sigma) x base_exists placed width arg_width) as pt.
  rewrite subst_mor_con.
  change (sg_size (Sg Last es)) with (total entry_size es).
  change (sg_mor (Sg Last es)) with (total mor_size es).
  assert (self_type : forall self d es B v j sigma ones,
    gen_C self d es (Atom B [of_ty v j]) sigma ones =
    gen_C self_pull d es (Atom B [of_ty v j]) sigma ones).
  { intros. destruct j; reflexivity. }
  assert (self_point : forall self d es B v j sigma ones x,
    point_of self d es (Atom B [of_ty v j]) sigma ones x =
    point_of self_pull d es (Atom B [of_ty v j]) sigma ones x).
  { intros. destruct j; reflexivity. }
  rewrite src', as_object, !self_type, !self_point.
  rewrite src', as_object in C, pt.
  now rewrite C, pt.
Qed.
End LastCarrierTopCarriedSubstitutionProofs.

Section LastFrameMorphismVariablesProofs.
(* Read the ordinary morphism variables in a formed frame. *)
Import ListNotations.

Local Lemma split_relative_arguments Sigma Gamma T H s h :
  length h = length H ->
  derivable Sigma (j_args Gamma (h ++ s) (H ++ T)) ->
  derivable Sigma (j_args Gamma s T) /\ derivable Sigma (j_args Gamma h (sub_ctx (at_ s) H)).
Proof.
  revert h. induction H as [|A H IH]; intros [|t h] width typed; try discriminate.
  - cbn [app sub_ctx] in *. split; [exact typed|].
    apply arguments_empty_iff. exact (arguments_context _ _ _ _ typed).
  - apply arguments_ext_iff in typed as [tail head].
    destruct (IH h ltac:(now inversion width) tail) as [base inner].
    split; [exact base|]. apply arguments_ext_iff. split; [exact inner|].
    cbn [app] in head.
    change (derivable Sigma (j_tm Gamma t ((sub_ty (up_sub (length H) (at_ s)) A)[^h]))).
    replace (length H) with (length h) by now inversion width.
    now rewrite OrdinaryMorphismFormation.instantiate_context_head.
Qed.

Section Frame.
Context (Sigma : list opaque) (Gamma : list ty) (es : list entry) (source : list tm).
Local Abbreviation P := (Sg Last es).
Local Abbreviation n := (sg_size P).
Local Abbreviation m := (sg_mor P).
Local Abbreviation width := (n + m).
Local Abbreviation F := (morphism_frame P source).
Local Abbreviation Delta := (F ++ Gamma).
Local Abbreviation s := (wks width source).
Local Abbreviation t := (vs m n).
Local Abbreviation h := (vs 0 m).
Local Abbreviation Q := (wk_sg width P).

Theorem last_frame_morphism_variables :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last es -> derivable Sigma (j_args Gamma source (sg_ctx es)) ->
  derivable Sigma (j_ctx Delta) ->
  derivable Sigma (j_args Delta t (sg_ctx (entries Q))) /\ derivable Sigma (j_args Delta h (mor_ctx Q s t (one_mor Last (entries Q) s))).
Proof.
  intros registry signature src formed.
  pose proof (formed_signature_placement_in_any Sigma Gamma Last es signature) as any_P.
  destruct (any_signature_entries _ any_P) as (base & base_placed).
  apply signature_over_iff in signature as facts.
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Sigma Gamma Last es registry any_P (Forall_inv_tail facts))
    as (scope & ctx_scope).
  assert (arg_width : length source = n).
  { now rewrite (arguments_length _ _ _ _ src), sg_ctx_length. }
  pose proof (variables_of_weakened_telescope Sigma Gamma F [] formed) as vars.
  change (derivable Sigma (j_args Delta (vs 0 (length F))
    (sub_ctx (shift_variables (length F)) F))) in vars.
  rewrite morphism_frame_width in vars.
  pose proof (morphism_contraction_data_substitution (length Gamma) (shift_variables width) AnySignature Last es source
    base_placed scope ctx_scope arg_width) as data.
  change (sub_ctx (shift_variables width) F =
    morphism_frame (sub_sg (shift_variables width) P) (sub_args (shift_variables width) source) /\ sub_args (shift_variables width) (one_mor Last es source ++ source) =
      one_mor Last (entries (sub_sg (shift_variables width) P)) (sub_args (shift_variables width) source) ++
      sub_args (shift_variables width) source) in data.
  destruct data as [moved_frame _].
  rewrite moved_frame in vars.
  unfold shift_variables in vars.
  rewrite <- ConeSubstitution.wk_sg_as_sub, <- MorphismContractionComputation.wks_as_sub in vars.
  assert (nQ : sg_size Q = n).
  { rewrite ConeSubstitution.wk_sg_as_sub. apply substituted_signature_entry_size. }
  assert (mQ : sg_mor Q = m) by apply RuleWidths.wk_signature_mor_length.
  change (derivable Sigma (j_args Delta (vs 0 width)
    (mor_ctx (wk_sg (sg_size Q) Q) (wks (sg_size Q) s) (vs 0 (sg_size Q))
      (wks (sg_size Q) (one_mor Last (entries Q) s)) ++ sg_ctx (entries Q)))) in vars.
  rewrite nQ in vars.
  set (H := mor_ctx (wk_sg n Q) (wks n s) (vs 0 n) (wks n (one_mor Last (entries Q) s))) in *.
  assert (vars_split : vs 0 width = h ++ t).
  { unfold vs. rewrite (Nat.add_comm n m), seq_app, map_app. reflexivity. }
  rewrite vars_split in vars.
  assert (h_width : length h = length H).
  { unfold H. rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length, mQ. apply telescope_variables_length. }
  destruct (split_relative_arguments _ _ _ _ _ _ h_width vars) as (target & morphism).
  destruct (morphism_signature_weakening (length Gamma) width Last es AnySignature base_placed scope ctx_scope)
    as (pQ & scopeQ & ctxQ).
  pose proof (morphism_frame_instantiation_at_placement (width + length Gamma) Last (entries Q) s t
    pQ scopeQ ctxQ) as read.
  specialize (read ltac:(unfold s, wks; rewrite length_map; change (length source = sg_size Q); rewrite nQ; exact arg_width)
    ltac:(change (length t = sg_size Q); rewrite nQ; apply telescope_variables_length)).
  cbv zeta in read.
  change (sub_ctx (at_ t) (mor_ctx (wk_sg (sg_size Q) Q) (wks (sg_size Q) s) (vs 0 (sg_size Q))
    (wks (sg_size Q) (one_mor Last (entries Q) s))) = mor_ctx Q s t (one_mor Last (entries Q) s)) in read.
  rewrite nQ in read.
  change (sub_ctx (at_ t) H = mor_ctx Q s t (one_mor Last (entries Q) s)) in read.
  now rewrite read in morphism.
Qed.
End Frame.
End LastFrameMorphismVariablesProofs.

Section ChiRightUnrestrictionMorphismFrameProofs.
(* Read unrestriction along the generic ordinary morphism of the right cone. *)
Import ListNotations.

Local Abbreviation v := var.

Local Lemma whiskered_left_endpoint Sigma Gamma variance side W X a b x y l r :
  derivable Sigma (j_ty Gamma (eqT (eqT (arrv variance side W X a b) x y) l r)) ->
  derivable Sigma (j_tm Gamma l (eqT (arrv variance side W X a b) x y)).
Proof. destruct variance, side; intros formed; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ formed)). Qed.

Section Frame.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t s z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;s;W].
Local Abbreviation F := (morphism_frame R args).
Local Abbreviation w := (wk 12).
Local Abbreviation Q := (Rsg variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)).
Local Abbreviation target := [v 6;v 7;v 8;v 9;v 10;v 11].
Local Abbreviation prefix := [v 0;v 1;v 2;v 3;v 4;v 5].
Local Abbreviation input := [v 1;v 2;v 3;v 4;v 5].
Local Abbreviation low := [v 7;v 8;v 9;v 10;v 11].
Local Abbreviation from := (thenm (w W) (v 11) (w T) (v 5) (v 10)).
Local Abbreviation to := (w s).
Local Abbreviation coord := (ChiRightCanonicalCoordinate.canonical_in_frame T W s).
Local Abbreviation outer := (reverse_map_equality (w W) (w T) from to coord).
Local Abbreviation carried := (carried_ (part_at Q [w r;w k;w m;w z;w s;w W] 5) (input ++ low)).
Local Abbreviation equation_type := (right_whiskered_equation_type variance side (w W) (v 11) (w E) (w X) (w T)
  (v 5) (w p) (w u) (w u') (w ell) (v 10) (v 9) (v 8) (v 7)).
Definition right_unrestriction_in_morphism_frame :=
  right_unrestriction_from_whiskered_equation variance side (w W) (v 11) (w E) (w X) (w T) (v 5)
    (w p) (w u) (w u') (w ell) (w V) (w h) (w t) (v 10) outer (v 9) (v 8) (v 7) carried.
Local Lemma frame_signature : wk_sg 12 R = Q.
Proof. now rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution, <- !wk_as_sub. Qed.

Local Lemma right_unrestriction_morphism_frame_instance h5 h4 h3 h2 h1 h0 s5 s4 s3 s2 s1 s0 :
  let inputs := [h5;h4;h3;h2;h1;h0;s5;s4;s3;s2;s1;s0] in
  let coord_image := unary_map_span W T (carried_ (ChiLeftCoordinateIdentity.part T W s) [h0;s0])
    (thenm W s0 T h0 s1) s h1 (drop_ (ChiLeftCoordinateIdentity.part T W s) [h0;s0]) in
  right_unrestriction_in_morphism_frame[! inputs] =
  right_unrestriction_from_whiskered_equation variance side W s0 E X T h0 p u u' ell V h t s1
    (reverse_map_equality W T (thenm W s0 T h0 s1) s coord_image) s2 s3 s4
    (carried_ (part_at R args 5) [h4;h3;h2;h1;h0;s4;s3;s2;s1;s0]).
Proof.
  cbv zeta. unfold right_unrestriction_in_morphism_frame.
  rewrite right_unrestriction_from_whiskered_equation_substitution, reverse_map_equality_substitution, subst_thenm.
  unfold ChiRightCanonicalCoordinate.canonical_in_frame; cbv zeta.
  change (unary_map_span _ _ _ _ _ _ _) with
    (map_span (w W) (w T) (carried_ (ChiLeftCoordinateIdentity.part (w T) (w W) (w s)) [v 5;v 11])
      (thenm (w W) (v 11) (w T) (v 5) (v 10)) (w s) (v 4)
      (drop_ (ChiLeftCoordinateIdentity.part (w T) (w W) (w s)) [v 5;v 11])) at 1.
  rewrite map_span_substitution, subst_thenm.
  rewrite (carried_substitution _ _ _ (ChiRightCanonicalCoordinate.first_part_substitution _ _ _ _)).
  rewrite (drop_substitution _ _ _ (ChiRightCanonicalCoordinate.first_part_substitution _ _ _ _)).
  assert (carried_image :
    (carried_ (part_at Q [w r;w k;w m;w z;w s;w W] 5) (input ++ low))[!
      [h5;h4;h3;h2;h1;h0;s5;s4;s3;s2;s1;s0]] =
    carried_ (part_at R args 5) [h4;h3;h2;h1;h0;s4;s3;s2;s1;s0]).
  {
    set (ins := [h5;h4;h3;h2;h1;h0;s5;s4;s3;s2;s1;s0]).
    set (upper := ChiRightUpperLiftComponents.upper variance side (w E) (w X) (w p) (w T) (w u) (w u')).
    set (typ := ChiRightUpperLiftComponents.r_type variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)).
    assert (Q_shape : Q = Sg Last (field typ [Some 1] :: upper)).
    { unfold typ, upper. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. }
    assert (base : base_of (view typ) = Some ([v 4], wk 5 (w X))).
    { unfold typ, ChiRightUpperLiftComponents.r_type, right_cone_comparison_type. destruct variance, side; reflexivity. }
    assert (carrier : carrier_cone upper) by apply ChiRightUpperLiftComponents.upper_carrier.
    assert (placed : Forall (recorded_source_placement upper) (sources (atom_of typ [Some 1]))).
    { unfold atom_of, inputs. rewrite base. constructor; [|constructor].
      change (1 <= 5 /\ over_ctx 4 (v 4)). split; [lia|now exists (v 0)]. }
    pose proof (last_carrier_top_carried_substitution (at_ ins) (firstn 4 upper) typ (wk 5 (w X)) (w r)
      [w k;w m;w z;w s;w W] (input ++ low) carrier base placed eq_refl) as action.
    change (((carried_ (part_at (Sg Last (field typ [Some 1] :: upper))
      [w r;w k;w m;w z;w s;w W] 5) (input ++ low))[!ins]) =
      carried_ (part_at (sub_sg (at_ ins) (Sg Last (field typ [Some 1] :: upper)))
        (sub_args (at_ ins) (wks 12 args)) 5) (sub_args (at_ ins) (input ++ low))) in action.
    rewrite <- Q_shape, <- frame_signature in action.
    assert (sub_signature : sub_sg (at_ ins) (wk_sg 12 R) = R).
    { pose proof (instantiate_weakened_telescope_term 12 ins (gen R 0) eq_refl) as same.
      change (gen (sub_sg (at_ ins) (wk_sg 12 R)) 0 = gen R 0) in same.
      exact (f_equal (fun t => match t with gen P _ => P | _ => R end) same). }
    rewrite sub_signature in action. unfold wks in action.
    rewrite instantiate_weakened_telescope_arguments in action by reflexivity.
    rewrite frame_signature in action. exact action.
  }
  rewrite carried_image.
  cbn [sub_args map app]. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem right_unrestriction_in_morphism_frame_typed Sigma Gamma :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_ctx (F ++ Gamma)) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm (F ++ Gamma) (v 5) (mapT (w W) (v 11))) ->
  w s = thenm (w W) (w V) (w T) (w t) (w h) ->
  derivable Sigma (j_tm (F ++ Gamma) right_unrestriction_in_morphism_frame
    (mapT (w W) (gen (restricted_chi_right variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell) (w V) (w h)) 0))).
Proof.
  intros registry signature fields frame E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type j_type anchor.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & _).
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & mors).
  assert (width : length F = 12) by (now rewrite morphism_frame_width, size, mors).
  pose proof (fun value A typed => weaken_typed_term_aligned Sigma Gamma F value A registry frame typed) as weak.
  rewrite width in weak.
  pose proof (last_frame_morphism_variables Sigma Gamma (entries R) args registry signature fields frame) as vars.
  assert (signature_shape : Sg Last (entries R) = R) by reflexivity.
  rewrite signature_shape, size, mors in vars.
  cbn [Nat.add wks map vs seq] in vars.
  rewrite frame_signature in vars.
  destruct vars as [target_type prefix_type].
  destruct (read_right_cone Sigma (F ++ Gamma) variance side (w E) (w X) (w p) (w T) (w u) (w u') (w ell)
    (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) target_type) as (target_left & target_k & _).
  destruct (read_left_cone Sigma (F ++ Gamma) variance side (w E) (w T) (w u) (v 11) (v 10) (v 9) (v 8)
    target_left) as (carrier & target_coord & _).
  pose proof (ChiRightCanonicalCoordinate.canonical_frame_typed variance side E X p T u u' ell W s z m k r
    Sigma Gamma registry frame (weak _ _ W_type) (weak _ _ T_type) (weak _ _ s_type)
    carrier j_type target_coord) as beta.
  pose proof (thenm_typed Sigma (F ++ Gamma) (w W) (v 11) (w T) (v 5) (v 10)
    (weak _ _ W_type) carrier (weak _ _ T_type) j_type target_coord) as projected.
  pose proof (reverse_map_equality_typed Sigma (F ++ Gamma) (w W) (w T) from to coord
    (weak _ _ W_type) (weak _ _ T_type) projected (weak _ _ s_type) beta) as outer_type.
  assert (outer_typed : derivable Sigma (j_tm (F ++ Gamma) outer
    (eqm (w W) (w T) (thenm (w W) (w V) (w T) (w t) (w h)) from))).
  { rewrite <- anchor. exact outer_type. }
  pose proof (formed_signature_placement_in_any Sigma Gamma Last (entries R) signature) as placed.
  destruct (any_signature_entries _ placed) as (base & base_placed).
  apply signature_over_iff in signature as checks.
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Sigma Gamma Last (entries R) registry placed (Forall_inv_tail checks))
    as (scope & context).
  destruct (morphism_signature_weakening (length Gamma) 12 Last (entries R) AnySignature base_placed scope context)
    as (pQ & sQ & cQ).
  change (all_entries AnySignature [] [] (PlacesAmbientFrame.place_base (shift_variables 12) [] base)
    (entries (wk_sg 12 R))) in pQ.
  change (scoped_sg (12 + length Gamma) (wk_sg 12 R)) in sQ.
  change (scoped_ctx (12 + length Gamma) (sg_ctx (entries (wk_sg 12 R)))) in cQ.
  rewrite frame_signature in pQ, sQ, cQ.
  replace (12 + length Gamma) with (length (F ++ Gamma)) in sQ, cQ by now rewrite length_app, width.
  assert (shifted_args : derivable Sigma (j_args (F ++ Gamma) [w r;w k;w m;w z;w s;w W] (sg_ctx (entries Q)))).
  {
    pose proof (weaken_relative_arguments Sigma Gamma F args (sg_ctx (entries R)) registry frame fields)
      as weakened.
    rewrite width in weakened.
    rewrite <- frame_signature.
    change (derivable Sigma (j_args (F ++ Gamma) (wks 12 args) (sg_ctx (entries (wk_sg 12 (Sg Last (entries R))))))).
    rewrite (weakened_operation_signature_context Last 12 (entries R)) by apply right_cone_operations.
    exact weakened.
  }
  assert (morsQ : sg_mor Q = 6).
  { apply (Logic.proj2 (ChiRightRestrictionNaturality.right_cone_widths variance side
      (w E) (w X) (w p) (w T) (w u) (w u') (w ell))). }
  pose proof (last_morphism_upper_argument Sigma (F ++ Gamma) (entries Q)
    [w r;w k;w m;w z;w s;w W] target input (v 0) 5
    pQ sQ cQ shifted_args target_type prefix_type morsQ) as equation.
  rewrite right_upper_morphism_readout in equation.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry equation)) as equation_formed.
  assert (carried_type : derivable Sigma (j_tm (F ++ Gamma) carried equation_type)).
  { unfold right_upper_morphism_readout_type, ChiRightUpperMorphismReadout.equation_type, right_whiskered_equation_type in equation_formed.
    eapply whiskered_left_endpoint. exact equation_formed. }
  pose proof (weak _ _ ell_type) as shifted_ell.
  rewrite ChiTransportedEquationReturn.shifted_arrow in shifted_ell.
  unfold right_unrestriction_in_morphism_frame.
  pose proof (right_cone_tail_args Sigma (F ++ Gamma) variance side (w E) (w X) (w p) (w T)
    (w u) (w u') (w ell) (v 11) (v 10) (v 9) (v 8) (v 7) target_left target_k) as lower.
  exact (right_unrestriction_from_whiskered_equation_typed Sigma (F ++ Gamma) variance side (w W) (v 11)
    (w E) (w X) (w T) (v 5) (w p) (w u) (w u') (w ell) (w V) (w h) (w t) (v 10) outer (v 9) (v 8) (v 7)
    carried registry (weak _ _ W_type) carrier (weak _ _ E_type) (weak _ _ X_type) (weak _ _ T_type)
    (weak _ _ V_type) j_type (weak _ _ h_type) (weak _ _ p_type) (weak _ _ u_type) (weak _ _ u'_type)
    shifted_ell (weak _ _ t_type) outer_typed lower carried_type).
Qed.
End Frame.
End ChiRightUnrestrictionMorphismFrameProofs.
