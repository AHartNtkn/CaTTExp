(* The ordinary signatures and cone of the exact comparison at the identity lift. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowMoveScope ConeSubstitution FibrationSubstitution JudgmentPresentations
  LiftCarrierFormation NamedTermSubstitution PasteSubstitution Presupposition RecordedSignatureSyntax
  SourceSubstitution Substitution SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiIdentityCancellation ChiIdentityMaps ChiSourceChange
  InvertibleUnaryLift.
Import ListNotations.
Local Abbreviation v := var.

Definition right_cone_base_type sign side E X p T u W t z :=
  arrv sign side W X (thenm W E X (thenm W T E t u) p) (thenm W E X z p).
Definition right_cone_comparison_type sign side E X p T u u' a W t z m k :=
  let tu := thenm W T E t u in
  let tu' := thenm W T E t u' in
  eqc (postc (celv sign side W E tu z m) X p)
    (thenv sign (postc (pre W t (celv sign side T E u u' a)) X p)
      (celv sign side W X (thenm W E X tu' p) (thenm W E X z p) k)).
Local Definition extend_right_cone L K Q := Sg Last (field Q [Some 1] :: field K [Some 1] :: entries L).


Local Definition right_parameter_substitution E X p T u u' a := at_ [a; u'; u; T; p; X; E].


Local Lemma record_lowered_unary es n A i Z :
  base_of (view A) = Some ([v i], Z) ->
  record es (lower_entry n (op_ A)) =
  field (lower_ty n A) [shortest es (v (n - 1 - i))].
Proof.
  intro base. change (field (lower_ty n A) (map (shortest es) (inputs (view (lower_ty n A)))) =
    field (lower_ty n A) [shortest es (v (n - 1 - i))]).
  assert (source : inputs (view (lower_ty n A)) = [v (n - 1 - i)]).
  { unfold lower_ty. rewrite ren_ty_as_sub, view_substitution.
    unfold inputs, sub_hom. now rewrite base. }
  now rewrite source.
Qed.

Local Lemma base_of_arrv sign side W X a b :
  base_of (view (arrv sign side W X a b)) = Some ([W], X).
Proof. now destruct sign. Qed.

Local Lemma base_of_comparison sign side E X p T u u' a W t z m k :
  base_of (view (right_cone_comparison_type sign side E X p T u u' a W t z m k)) = Some ([W], X).
Proof.
  unfold right_cone_comparison_type, eqc. cbv zeta.
  unfold eq_. cbn [view base_of].
  rewrite view_ty_of_base, ChiIdentityCancellation.post_arrv_hom. apply base_of_arrv.
Qed.

(* The common four declarations are constructed with seven ambient parameters
   in Rsg and with three in Lsg. The specialization below identifies them. *)
Local Definition initial_right_entries sign side :=
  fold_left (fun es e => record es (lower_entry (7 + total entry_size es) e) :: es)
    [carrier; op_ (maps [v 7] (v 3)); op_ (maps [v 7] (v 0));
      op_ (arrv sign side (v 7) (v 0) (thenm (v 7) (v 3) (v 0) (v 8) (v 4)) (v 9))] [].

Local Lemma initial_right_cone_shape sign side :
  initial_right_entries sign side =
    [field (lower_ty 10 (arrv sign side (v 7) (v 0) (thenm (v 7) (v 3) (v 0) (v 8) (v 4)) (v 9))) [Some 1];
      field (maps [v 1] (v 8)) [Some 1]; field (maps [v 0] (v 4)) [Some 1]; carrier].
Proof.
  unfold initial_right_entries. cbn [fold_left].
  rewrite record_lowered_unary with (i := 7) (Z := v 0) by apply base_of_arrv.
  reflexivity.
Qed.
(* Compute the source records before substituting through the field types.
   Comparing the fully expanded signatures duplicates the whiskering terms. *)
Local Lemma right_cone_shape_raw sign side E X p T u u' a :
  let f := right_parameter_substitution E X p T u u' a in
  Rsg sign side E X p T u u' a =
  extend_right_cone (Lsg sign side T E u)
    (sub_ty (up_sub 4 f) (lower_ty 11 (right_cone_base_type sign side (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9))))
    (sub_ty (up_sub 5 f) (lower_ty 12 (right_cone_comparison_type sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)))).
Proof.
  cbv zeta. set (f := right_parameter_substitution E X p T u u' a).
  set (P := initial_right_entries sign side).
  set (K := right_cone_base_type sign side (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9)).
  set (Q := right_cone_comparison_type sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).
  change (sub_sg f (Sg Last
    (record (record P (lower_entry (7 + total entry_size P) (op_ K)) :: P)
      (lower_entry (7 + total entry_size (record P (lower_entry (7 + total entry_size P) (op_ K)) :: P)) (op_ Q)) ::
    record P (lower_entry (7 + total entry_size P) (op_ K)) :: P)) = extend_right_cone (Lsg sign side T E u) (sub_ty (up_sub 4 f) (lower_ty 11 K)) (sub_ty (up_sub 5 f) (lower_ty 12 Q))).
  rewrite (record_lowered_unary _ _ K 7 (v 1)) by (unfold K, right_cone_base_type; apply base_of_arrv).
  rewrite (record_lowered_unary _ _ Q 7 (v 1)) by (unfold Q; apply base_of_comparison).
  unfold P. rewrite (initial_right_cone_shape sign side).
  set (tail := [field (lower_ty 10 (arrv sign side (v 7) (v 0)
    (thenm (v 7) (v 3) (v 0) (v 8) (v 4)) (v 9))) [Some 1];
    field (maps [v 1] (v 8)) [Some 1]; field (maps [v 0] (v 4)) [Some 1]; carrier]).
  change (extend_right_cone (sub_sg f (Sg Last tail)) (sub_ty (up_sub 4 f) (lower_ty 11 K))
      (sub_ty (up_sub 5 f) (lower_ty 12 Q)) =
    extend_right_cone (Lsg sign side T E u) (sub_ty (up_sub 4 f) (lower_ty 11 K))
      (sub_ty (up_sub 5 f) (lower_ty 12 Q))).
  assert (tail_instance : sub_sg f (Sg Last tail) = Lsg sign side T E u).
  { unfold f, tail, right_parameter_substitution. destruct sign, side; reflexivity. }
  now rewrite tail_instance.
Qed.

Lemma right_cone_base_type_substitution f sign side E X p T u W t z :
  sub_ty f (right_cone_base_type sign side E X p T u W t z) =
  right_cone_base_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f W) (sub f t) (sub f z).
Proof.
  unfold right_cone_base_type. destruct sign; cbn [arrv cellT sub_ty tr_ty]; fold sub;
    now rewrite !subst_thenm.
Qed.

Lemma right_cone_comparison_type_substitution f sign side E X p T u u' a W t z m k :
  sub_ty f (right_cone_comparison_type sign side E X p T u u' a W t z m k) =
  right_cone_comparison_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f k).
Proof.
  unfold right_cone_comparison_type. cbv zeta.
  rewrite FibrationSubstitution.eqc_substitution, postc_celv_substitution.
  rewrite thenv_one_substitution by (try apply celv_dimension; destruct sign; reflexivity).
  now rewrite post_pre_celv_substitution, celv_substitution, !subst_thenm.
Qed.

Local Lemma lower_then_specialize n k (f : nat -> tm) A :
  sub_ty (up_sub n f) (lower_ty k A) =
  sub_ty (fun i => up_sub n f (k - 1 - i)) A.
Proof.
  unfold lower_ty. rewrite Substitution.ren_ty_as_sub.
  apply Substitution.sub_ty_comp. reflexivity.
Qed.

Lemma right_cone_shape sign side E X p T u u' a :
  Rsg sign side E X p T u u' a =
  extend_right_cone (Lsg sign side T E u)
    (right_cone_base_type sign side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u') (v 3) (v 2) (v 1))
    (right_cone_comparison_type sign side (wk 5 E) (wk 5 X) (wk 5 p) (wk 5 T) (wk 5 u) (wk 5 u') (wk 5 a)
      (v 4) (v 3) (v 2) (v 1) (v 0)).
Proof.
  rewrite right_cone_shape_raw. cbv zeta.
  rewrite !lower_then_specialize, right_cone_base_type_substitution, right_cone_comparison_type_substitution.
  reflexivity.
Qed.

Definition chi_arguments sign side E X p T u u' a :=
  match chi sign side E X p T u u' a with lft _ args _ => args | _ => [] end.

Lemma chi_is_lift sign side E X p T u u' a :
  chi sign side E X p T u u' a =
  lft (Rsg sign side E X p T u u' a) (chi_arguments sign side E X p T u u' a) 0.
Proof. reflexivity. Qed.

Theorem chi_right_structure Σ Γ sign side E X p T u u' a :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ u' (mapT T E)) ->
  derivable Σ (j_tm Γ a (arrv sign side T E u u')) ->
  let R := Rsg sign side E X p T u u' a in
  signature_over Σ Γ Last (entries R) /\
  derivable Σ (j_args Γ (chi_arguments sign side E X p T u u' a) (sg_ctx (entries R))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed u'_typed a_typed R.
  pose proof (chi_map_typed Σ Γ sign side E X p T u u' a checked
    E_typed X_typed p_typed T_typed u_typed u'_typed a_typed) as chi_typed.
  rewrite chi_is_lift in chi_typed. fold R in chi_typed.
  apply term_derivation_iff in chi_typed as (premises & row & typed).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row typed) as (_ & _ & signature & args).
  exact (conj signature args).
Qed.

Definition identity_chi_left sign side E T u := Lsg sign side T E u.
Definition identity_chi_right sign side E X p T u :=
  Rsg sign side E X p T u u (identity_lift_arrow side T E u).
Definition identity_chi sign side E X p T u :=
  chi sign side E X p T u u (identity_lift_arrow side T E u).
Definition identity_chi_arguments sign side E X p T u :=
  chi_arguments sign side E X p T u u (identity_lift_arrow side T E u).

Lemma identity_chi_is_lift sign side E X p T u :
  identity_chi sign side E X p T u =
  lft (identity_chi_right sign side E X p T u) (identity_chi_arguments sign side E X p T u) 0.
Proof. reflexivity. Qed.

Lemma identity_chi_right_shape sign side E X p T u :
  identity_chi_right sign side E X p T u =
  Sg Last
    (field (right_cone_comparison_type sign side (wk 5 E) (wk 5 X) (wk 5 p) (wk 5 T) (wk 5 u)
        (wk 5 u) (identity_lift_arrow side (wk 5 T) (wk 5 E) (wk 5 u)) (v 4) (v 3) (v 2) (v 1) (v 0)) [Some 1] ::
      field (right_cone_base_type sign side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u) (v 3) (v 2) (v 1)) [Some 1] ::
      entries (identity_chi_left sign side E T u)).
Proof.
  unfold identity_chi_right, identity_chi_left. rewrite right_cone_shape.
  assert (weaken : wk 5 (identity_lift_arrow side T E u) =
    identity_lift_arrow side (wk 5 T) (wk 5 E) (wk 5 u)).
  { rewrite wk_as_sub, ChiIdentityCancellation.identity_lift_arrow_substitution. now rewrite <- !wk_as_sub. }
  now rewrite weaken.
Qed.

Lemma identity_chi_right_tail sign side E X p T u :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  entries R = nth 0 (entries R) carrier :: nth 1 (entries R) carrier :: entries L.
Proof. cbv zeta. now rewrite identity_chi_right_shape. Qed.

Lemma identity_chi_right_context sign side E X p T u :
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  sg_ctx (entries R) = nth 0 (sg_ctx (entries R)) star :: nth 1 (sg_ctx (entries R)) star :: sg_ctx (entries L).
Proof. cbv zeta. now rewrite identity_chi_right_shape. Qed.

Lemma identity_chi_right_direction sign side E X p T u :
  Sg Last (entries (identity_chi_right sign side E X p T u)) = identity_chi_right sign side E X p T u.
Proof. now rewrite identity_chi_right_shape. Qed.

Lemma identity_chi_right_carrier_shape sign side E X p T u :
  let R := identity_chi_right sign side E X p T u in
  Sg Last (firstn 5 (entries R) ++ [carrier]) = R.
Proof.
  cbv zeta. rewrite identity_chi_right_shape.
  unfold identity_chi_left. now rewrite ChiSourceChange.left_chi_shape.
Qed.

Lemma identity_chi_right_widths sign side E X p T u :
  let R := identity_chi_right sign side E X p T u in
  sg_size R = 6 /\ sg_mor R = 6.
Proof.
  cbv zeta. rewrite identity_chi_right_shape.
  unfold identity_chi_left. rewrite ChiSourceChange.left_chi_shape. now split.
Qed.

Lemma identity_chi_left_operations sign side E T u : operation_entries (entries (identity_chi_left sign side E T u)).
Proof.
  unfold identity_chi_left. rewrite ChiSourceChange.left_chi_shape. cbn [entries].
  set (B := field (mapT (v 0) (wk 1 T)) [Some 1]).
  set (A := field (mapT (v 1) (wk 2 E)) [Some 1]).
  assert (under_t : operation_entries [B; carrier]).
  { apply operation_map; [now repeat constructor|exact (operation_ambient_target [carrier] T)|].
    constructor; [exact (recorded_carrier_operation_source [] [] [])|constructor]. }
  assert (under_z : operation_entries [A; B; carrier]).
  { apply operation_map; [exact under_t|exact (operation_ambient_target [B; carrier] E)|].
    constructor; [exact (recorded_carrier_operation_source [B] [] [])|constructor]. }
  destruct sign; apply operation_field_at; try exact under_z; try exact I;
    try exact (operation_ambient_target [A; B; carrier] E).
  all: constructor; [exact (recorded_carrier_operation_source [A; B] [] [])|constructor].
Qed.

Local Lemma right_field_over_carrier later A Z :
  base_of (view A) =
    Some ([v (total entry_size later)], wk (total entry_size (later ++ [carrier])) Z) ->
  operation_entries (later ++ [carrier]) ->
  operation_entries (field A [Some 1] :: later ++ [carrier]).
Proof.
  intros hom before.
  assert (based : of_maps A /\ base_type A =
    ([v (total entry_size later)], wk (total entry_size (later ++ [carrier])) Z)).
  { induction A; cbn [view base_of of_maps base_type] in *;
      [discriminate|now injection hom as <- <-|now apply IHA]. }
  destruct based as [mapped base].
  apply operation_field_at; [exact before|exact mapped|rewrite base|rewrite base].
  - exact (operation_ambient_target (later ++ [carrier]) Z).
  - constructor; [|constructor].
    pose proof (recorded_carrier_operation_source later [] []) as source.
    change (operation_source (later ++ [carrier]) (v (total entry_size later + 0)) (Some 1)) in source.
    now rewrite Nat.add_0_r in source.
Qed.

Lemma identity_chi_right_operations sign side E X p T u : operation_entries (entries (identity_chi_right sign side E X p T u)).
Proof.
  pose proof (identity_chi_left_operations sign side E T u) as left.
  rewrite identity_chi_right_shape.
  unfold identity_chi_left in left |- *. rewrite ChiSourceChange.left_chi_shape in left |- *.
  cbn [entries].
  lazymatch goal with
  | |- operation_entries (field ?Q [Some 1] :: ?k :: ?m :: ?z :: ?t :: [carrier]) =>
      refine (right_field_over_carrier [k; m; z; t] Q X _ _)
  end.
  - apply base_of_comparison.
  - cbn [app]. lazymatch goal with
    | |- operation_entries (field ?K [Some 1] :: ?m :: ?z :: ?t :: [carrier]) =>
        refine (right_field_over_carrier [m; z; t] K X _ left)
    end.
    apply base_of_arrv.
Qed.

Theorem identity_chi_right_structure Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ u (mapT T E)) ->
  let R := identity_chi_right sign side E X p T u in
  signature_over Σ Γ Last (entries R) /\
  derivable Σ (j_args Γ (identity_chi_arguments sign side E X p T u) (sg_ctx (entries R))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed R.
  pose proof (identity_lift_arrow_typed Σ Γ side T E u T_typed E_typed u_typed) as id.
  assert (id_typed : derivable Σ (j_tm Γ (identity_lift_arrow side T E u) (arrv sign side T E u u)))
    by now destruct sign.
  exact (chi_right_structure Σ Γ sign side E X p T u u _ checked
    E_typed X_typed p_typed T_typed u_typed u_typed id_typed).
Qed.
