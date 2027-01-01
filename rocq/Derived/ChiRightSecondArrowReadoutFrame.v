(* Form the ordinary-morphism motive for the base-directed entry. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition
  ConePartsSubstitution SignatureContractionSubstitution SideChecks ConeSubstitution DirectedIdentityMove StructureSourceSubstitution SourceSubstitution PasteSubstitution SelfPullDataSubstitution OrdinaryMorphismFormation FibrationUnaryWhiskering Presupposition PullbackEndpointProjectionPasting PullbackLiftTotalArrow
  RunSound CompleteSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftCoordinateIdentity.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Local Definition attach W U E X j a p b path :=
  let flat := thenm W E X (thenm W U E j a) p in
  let nested := thenm W U X j (thenm U E X a p) in
  chain W X nested flat (thenm W E X b p)
    (reverse_map_equality W X flat nested (assoc3 W U E X j a p))
    (post W E X p (thenm W U E j a) b path).

Local Definition attach_unit_type W E X a p l :=
  let y := thenm W E X a p in
  eqq W X (thenm W W X (id_ob W) y) y (attach W W E X (id_ob W) a p a l) (unit_l W X y).
Local Definition unit_parameters :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);
   eqm (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 3)) (v 3);
   eqq (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 3)) (v 3) (v 5) (unit_l (v 0) (v 1) (v 3))].
Local Definition unit_template :=
  lower_ty 7 (attach_unit_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)).
Local Definition attach_unit W E X a p l comparison :=
  coh (tel_ctx unit_parameters) unit_template [comparison;l;p;a;X;E;W].
Local Definition reverse_comparison W X a b l r comparison :=
  gencoh [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
    eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)]
    (eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 4)) [W;X;a;b;l;r;comparison].

Local Definition first_entry T := field (mapT (v 0) (wk 1 T)) [Some 1].
Local Definition second_entry E := field (mapT (v 1) (wk 2 E)) [Some 1].
Local Definition third_entry variance side T E u :=
  field (arrv variance side (v 2) (wk 3 E) (thenm (v 2) (wk 3 T) (wk 3 E) (v 1) (wk 3 u)) (v 0)) [Some 1].
Local Definition fourth_entry variance side T E X p u' :=
  field (right_cone_base_type variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u')
    (v 3) (v 2) (v 1)) [Some 1].
Definition right_second_arrow_prefix variance side T E u :=
  Sg Last [third_entry variance side T E u; second_entry E; first_entry T; carrier].
Local Definition last_part variance side T E X p u u' W t z m k :=
  part_at (Sg Last (fourth_entry variance side T E X p u' :: entries (right_second_arrow_prefix variance side T E u))) [k;m;z;t;W] 4.
Local Definition total_part T E W t z :=
  part_at (Sg Last [second_entry E;first_entry T;carrier]) [z;t;W] 2.
Local Definition second_canonical T E W t z U s y j j1 j2 :=
  let D := total_part T E W t z in let inputs := [j1;j;s;U] in
  unary_map_span W E (carried_ D inputs) (thenm W U E j y) z j2 (drop_ D inputs).
Local Definition second_appearance W E z := thenm W W E (id_ob W) z.
Local Definition second_identity T E W t z :=
  let D := total_part T E W t z in
  let inv := id_ob W in
  let first := carried_one (ChiLeftCoordinateIdentity.part T W t) in
  let inputs := [first;inv;t;W] in
  ChiLeftCoordinateIdentity.cancellation W E (carried_ D inputs) (second_appearance W E z) z
    (carried_one D) (unit_l W E z) (drop_ D inputs) (drop_one D).

Section Arrow.
Context (variance : sign) (side : side) (T E X p u u' W t z m k : tm).
Local Abbreviation D1 := (ChiLeftCoordinateIdentity.part T W t).
Local Abbreviation D2 := (total_part T E W t z).
Local Abbreviation D3 := (part_at (right_second_arrow_prefix variance side T E u) [m;z;t;W] 3).
Local Abbreviation D4 := (last_part variance side T E X p u u' W t z m k).
Local Abbreviation start := (thenm W E X (thenm W T E t u') p).
Local Abbreviation finish := (thenm W E X z p).

Section Frame.
Context (U s y m' j i1 i2 i3 : tm).
Local Definition target_start := thenm U E X (thenm U T E s u') p.
Local Definition target_finish := thenm U E X y p.
Local Abbreviation A := (thenm W U X j target_start).
Local Abbreviation B := (thenm W U X j target_finish).
Local Abbreviation beta1 := (unary_map_span W T (carried_ D1 [j;U]) (thenm W U T j s) t i1 (drop_ D1 [j;U])).
Local Definition source_path := attach W U E X j (thenm U T E s u') p (thenm W T E t u')
  (attach W U T E j s u' t beta1).
Local Definition total_path := attach W U E X j y p z (second_canonical T E W t z U s y j i1 i2).
Definition right_second_arrow_moved := PullbackLiftTotalArrow.move_lift_leg variance side W X start finish A B source_path total_path k.
Local Definition arrow_carried := carried_ D4 [i3;i2;i1;j;m';y;s;U].
Definition right_second_arrow_naturality_type := eqT (arrv variance side W X A B) arrow_carried right_second_arrow_moved.
End Frame.

Local Definition point :=
  let j := id_ob W in
  let i1 := carried_one D1 in let i2 := carried_one D2 in let i3 := carried_one D3 in
  let raw_left := attach_unit W T E t u' (ChiLeftCoordinateIdentity.canonical T W t)
    (reverse_comparison W T (thenm W W T j t) t (unit_l W T t)
      (ChiLeftCoordinateIdentity.canonical T W t) (ChiLeftCoordinateIdentity.proof T W t)) in
  let L := source_path W t j i1 in
  let R := total_path W t z j i1 i2 in
  let q := arrow_carried W t z m j i1 i2 i3 in
  let left := attach_unit W E X (thenm W T E t u') p (attach W W T E j t u' t (ChiLeftCoordinateIdentity.canonical T W t)) raw_left in
  let right := attach_unit W E X z p (second_canonical T E W t z W t z j i1 i2)
    (reverse_comparison W E (thenm W W E j z) z (unit_l W E z)
      (second_canonical T E W t z W t z j i1 i2) (second_identity T E W t z)) in
  match variance with
  | Cocart => directed_identity_move side W X start finish k L R left right q (carried_one D4)
  | Cart => directed_identity_move side W X finish start k R L right left q (carried_one D4)
  end.

End Arrow.

Definition right_second_arrow_naturality variance side T E X p u u' W t z m k U s y m' j i1 i2 i3 :=
  let w := wk 8 in
  con (ordinary_motive (eMor (right_second_arrow_prefix variance side T E u) [m;z;t;W]))
    (right_second_arrow_naturality_type variance side (w T) (w E) (w X) (w p) (w u) (w u')
      (w W) (w t) (w z) (w m) (w k) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (point variance side T E X p u u' W t z m k) [i3;i2;i1;j;m';y;s;U].

Definition right_second_arrow_parameters variance side :=
  [right_cone_base_type variance side (v 8) (v 7) (v 6) (v 9) (v 4) (v 3) (v 2) (v 1);
   arrv variance side (v 2) (v 7) (thenm (v 2) (v 8) (v 7) (v 1) (v 4)) (v 0);
   mapT (v 1) (v 6); mapT (v 0) (v 6); star;
   mapT (v 4) (v 3); mapT (v 3) (v 2); mapT (v 1) (v 0); star; star; star].

Definition second_arrow_frame variance side :=
  morphism_frame (right_second_arrow_prefix variance side (v 10) (v 9) (v 6)) [v 1;v 2;v 3;v 4].

Lemma second_arrow_frame_formed variance side : derivable [] (j_ctx (second_arrow_frame variance side ++ right_second_arrow_parameters variance side)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma selected_part f later A Z x tail :
  carrier_cone (later ++ [carrier]) ->
  base_of (view A) = Some ([v (total entry_size later)], Z) ->
  length (faces (view A)) <= 1 -> gap_of (view A) <= 1 ->
  length tail = S (total entry_size later) ->
  let P := Sg Last (field A [Some 1] :: later ++ [carrier]) in
  cone_part_substituted f (part_at P (x :: tail) (S (length later)))
    (part_at (sub_sg f P) (sub_args f (x :: tail)) (S (length later))).
Proof.
  intros shape base size gap width P.
  replace (S (length later)) with (length (later ++ [carrier])) by (rewrite length_app; cbn; lia).
  apply (part_at_selected_substitution f Last [] [] later A Z x tail); auto.
Qed.

Local Lemma first_part_substitution f T W t :
  cone_part_substituted f (ChiLeftCoordinateIdentity.part T W t)
    (ChiLeftCoordinateIdentity.part (sub f T) (sub f W) (sub f t)).
Proof.
  pose proof (selected_part f [] (mapT (v 0) (wk 1 T)) (wk 1 T) t [W]
    ltac:(constructor) eq_refl ltac:(cbn; lia) ltac:(cbn; lia) eq_refl) as data.
  change (cone_part_substituted f (ChiLeftCoordinateIdentity.part T W t)
    (part_at (Sg Last [field (mapT (v 0) (sub (up_sub 1 f) (wk 1 T))) [Some 1];carrier])
      [sub f t;sub f W] 1)) in data.
  now rewrite sub_wk_ambient in data.
Qed.

Local Lemma first_shape T : carrier_cone [first_entry T;carrier].
Proof.
  exact (carrier_cone_field [] (mapT (v 0) (wk 1 T)) (wk 1 T) carrier_cone_base eq_refl ltac:(cbn; lia) ltac:(cbn; lia)).
Qed.

Local Lemma second_shape T E : carrier_cone [second_entry E;first_entry T;carrier].
Proof.
  exact (carrier_cone_field [first_entry T] (mapT (v 1) (wk 2 E)) (wk 2 E) (first_shape T)
    eq_refl ltac:(cbn; lia) ltac:(cbn; lia)).
Qed.

Local Lemma second_part_substitution f T E W t z :
  cone_part_substituted f (total_part T E W t z)
    (total_part (sub f T) (sub f E) (sub f W) (sub f t) (sub f z)).
Proof.
  pose proof (selected_part f [first_entry T] (mapT (v 1) (wk 2 E)) (wk 2 E) z [t;W]
    (first_shape T) eq_refl ltac:(cbn; lia) ltac:(cbn; lia) eq_refl) as data.
  change (cone_part_substituted f (total_part T E W t z)
    (part_at (Sg Last [field (mapT (v 1) (sub (up_sub 2 f) (wk 2 E))) [Some 1];
      field (mapT (v 0) (sub (up_sub 1 f) (wk 1 T))) [Some 1];carrier]) [sub f z;sub f t;sub f W] 2)) in data.
  now rewrite !sub_wk_ambient in data.
Qed.

Local Lemma arrv_substitution f variance side W X a b :
  sub_ty f (arrv variance side W X a b) = arrv variance side (sub f W) (sub f X) (sub f a) (sub f b).
Proof. now destruct variance. Qed.

Lemma prefix_substitution f variance side T E u :
  sub_sg f (right_second_arrow_prefix variance side T E u) =
  right_second_arrow_prefix variance side (sub f T) (sub f E) (sub f u).
Proof.
  change (Sg Last [field (sub_ty (up_sub 3 f)
    (arrv variance side (v 2) (wk 3 E) (thenm (v 2) (wk 3 T) (wk 3 E) (v 1) (wk 3 u)) (v 0))) [Some 1];
    field (mapT (v 1) (sub (up_sub 2 f) (wk 2 E))) [Some 1];
    field (mapT (v 0) (sub (up_sub 1 f) (wk 1 T))) [Some 1];carrier] = right_second_arrow_prefix variance side (sub f T) (sub f E) (sub f u)).
  assert (moved : sub_ty (up_sub 3 f)
    (arrv variance side (v 2) (wk 3 E) (thenm (v 2) (wk 3 T) (wk 3 E) (v 1) (wk 3 u)) (v 0)) =
    arrv variance side (v 2) (wk 3 (sub f E))
      (thenm (v 2) (wk 3 (sub f T)) (wk 3 (sub f E)) (v 1) (wk 3 (sub f u))) (v 0)).
  { rewrite (arrv_substitution);
      rewrite subst_thenm, !sub_wk_ambient; reflexivity. }
  now rewrite moved, !sub_wk_ambient.
Qed.

Local Lemma third_part_substitution f variance side T E u W t z m :
  cone_part_substituted f (part_at (right_second_arrow_prefix variance side T E u) [m;z;t;W] 3)
    (part_at (right_second_arrow_prefix variance side (sub f T) (sub f E) (sub f u))
      [sub f m;sub f z;sub f t;sub f W] 3).
Proof.
  pose proof (selected_part f [second_entry E;first_entry T]
    (arrv variance side (v 2) (wk 3 E) (thenm (v 2) (wk 3 T) (wk 3 E) (v 1) (wk 3 u)) (v 0))
    (wk 3 E) m [z;t;W] (second_shape T E)
    ltac:(destruct variance, side; reflexivity)
    ltac:(destruct variance, side; cbn; lia) ltac:(destruct variance, side; cbn; lia) eq_refl) as data.
  change (cone_part_substituted f (part_at (right_second_arrow_prefix variance side T E u) [m;z;t;W] 3)
    (part_at (sub_sg f (right_second_arrow_prefix variance side T E u)) [sub f m;sub f z;sub f t;sub f W] 3)) in data.
  now rewrite prefix_substitution in data.
Qed.


Local Lemma fourth_part_substitution f variance side T E X p u u' W t z m k :
  cone_part_substituted f (last_part variance side T E X p u u' W t z m k)
    (last_part variance side (sub f T) (sub f E) (sub f X) (sub f p) (sub f u) (sub f u')
      (sub f W) (sub f t) (sub f z) (sub f m) (sub f k)).
Proof.
  set (As := arrv variance side (v 2) (wk 3 E)
    (thenm (v 2) (wk 3 T) (wk 3 E) (v 1) (wk 3 u)) (v 0)).
  pose proof (carrier_cone_field [second_entry E;first_entry T] As (wk 3 E)
    (second_shape T E) ltac:(destruct variance, side; reflexivity)
    ltac:(destruct variance, side; cbn; lia) ltac:(destruct variance, side; cbn; lia)) as lower.
  set (Ak := right_cone_base_type variance side (wk 4 E) (wk 4 X) (wk 4 p)
    (wk 4 T) (wk 4 u') (v 3) (v 2) (v 1)).
  pose proof (selected_part f [field As [Some 1];second_entry E;first_entry T] Ak (wk 4 X)
    k [m;z;t;W] lower ltac:(destruct variance, side; reflexivity)
    ltac:(destruct variance, side; cbn; lia) ltac:(destruct variance, side; cbn; lia) eq_refl) as data.
  change (cone_part_substituted f (last_part variance side T E X p u u' W t z m k)
    (part_at (Sg Last (field (sub_ty (up_sub 4 f) Ak) [Some 1] ::
        entries (sub_sg f (right_second_arrow_prefix variance side T E u))))
        [sub f k;sub f m;sub f z;sub f t;sub f W] 4)) in data.
  unfold Ak in data.
  now rewrite prefix_substitution, right_cone_base_type_substitution, !sub_wk_ambient in data.
Qed.

Local Lemma attach_substitution f W U E X j a p b l :
  sub f (attach W U E X j a p b l) =
  attach (sub f W) (sub f U) (sub f E) (sub f X) (sub f j) (sub f a) (sub f p) (sub f b) (sub f l).
Proof.
  unfold attach, cylinder_endpoint_chain. cbv zeta.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  unfold reverse_map_equality, PullbackEndpointProjectionPasting.post_path.
  cbn [sub tr_tm map postc term]. fold sub.
  rewrite ?subst_assoc3, !subst_thenm. reflexivity.
Qed.

Local Lemma span_substitution f W Z a b c h l :
  sub f (unary_map_span W Z a b c h l) =
  unary_map_span (sub f W) (sub f Z) (sub f a) (sub f b) (sub f c) (sub f h) (sub f l).
Proof. reflexivity. Qed.

Local Lemma move_substitution f variance side W E a b A B start finish arrow :
  sub f (PullbackLiftTotalArrow.move_lift_leg variance side W E a b A B start finish arrow) =
  PullbackLiftTotalArrow.move_lift_leg variance side (sub f W) (sub f E) (sub f a) (sub f b)
    (sub f A) (sub f B) (sub f start) (sub f finish) (sub f arrow).
Proof. destruct variance; apply move_unary_arrow_substitution. Qed.

Lemma naturality_type_substitution f variance side T E X p u u' W t z m k U s y m' j i1 i2 i3 :
  sub_ty f (right_second_arrow_naturality_type variance side T E X p u u' W t z m k U s y m' j i1 i2 i3) =
  right_second_arrow_naturality_type variance side (sub f T) (sub f E) (sub f X) (sub f p) (sub f u) (sub f u')
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f U) (sub f s) (sub f y) (sub f m')
    (sub f j) (sub f i1) (sub f i2) (sub f i3).
Proof.
  pose proof (first_part_substitution f T W t) as first.
  pose proof (second_part_substitution f T E W t z) as second.
  pose proof (fourth_part_substitution f variance side T E X p u u' W t z m k) as fourth.
  unfold right_second_arrow_naturality_type, arrow_carried, right_second_arrow_moved, source_path, total_path,
    target_start, target_finish, second_canonical.
  cbv zeta. rewrite subst_eqT, arrv_substitution, move_substitution, !attach_substitution,
    !span_substitution, !subst_thenm.
  rewrite !(carried_substitution _ _ _ first), !(carried_substitution _ _ _ second),
    !(carried_substitution _ _ _ fourth), !(drop_substitution _ _ _ first), !(drop_substitution _ _ _ second).
  reflexivity.
Qed.

Local Lemma attach_unit_substitution f W E X a p l comparison :
  sub f (attach_unit W E X a p l comparison) =
  attach_unit (sub f W) (sub f E) (sub f X) (sub f a) (sub f p) (sub f l) (sub f comparison).
Proof. reflexivity. Qed.

Local Lemma reverse_comparison_substitution f W E a b l r comparison :
  sub f (reverse_comparison W E a b l r comparison) =
  reverse_comparison (sub f W) (sub f E) (sub f a) (sub f b) (sub f l) (sub f r) (sub f comparison).
Proof. reflexivity. Qed.

Local Lemma canonical_cancellation_substitution f W E a b c h unit d comparison :
  sub f (ChiLeftCoordinateIdentity.cancellation W E a b c h unit d comparison) =
  ChiLeftCoordinateIdentity.cancellation (sub f W) (sub f E) (sub f a) (sub f b) (sub f c)
    (sub f h) (sub f unit) (sub f d) (sub f comparison).
Proof. reflexivity. Qed.

Local Lemma directed_identity_move_substitution f side W X a b z l r u_l u_r q q_id :
  sub f (directed_identity_move side W X a b z l r u_l u_r q q_id) =
  directed_identity_move side (sub f W) (sub f X) (sub f a) (sub f b) (sub f z)
    (sub f l) (sub f r) (sub f u_l) (sub f u_r) (sub f q) (sub f q_id).
Proof. reflexivity. Qed.

Local Lemma point_substitution f variance side T E X p u u' W t z m k :
  sub f (point variance side T E X p u u' W t z m k) =
  point variance side (sub f T) (sub f E) (sub f X) (sub f p) (sub f u) (sub f u')
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f k).
Proof.
  pose proof (first_part_substitution f T W t) as first.
  pose proof (second_part_substitution f T E W t z) as second.
  pose proof (third_part_substitution f variance side T E u W t z m) as third.
  pose proof (fourth_part_substitution f variance side T E X p u u' W t z m k) as fourth.
  unfold point, source_path, total_path, arrow_carried, second_canonical, second_identity,
    ChiLeftCoordinateIdentity.proof, ChiLeftCoordinateIdentity.canonical,
    ChiLeftCoordinateIdentity.carried, ChiLeftCoordinateIdentity.comparison,
    ChiLeftCoordinateIdentity.center, ChiLeftCoordinateIdentity.appearing, second_appearance.
  destruct variance; cbv beta iota zeta;
    rewrite directed_identity_move_substitution, !attach_unit_substitution, !reverse_comparison_substitution,
      !attach_substitution, !canonical_cancellation_substitution, !span_substitution, !subst_thenm;
    rewrite !(carried_substitution _ _ _ first), !(carried_substitution _ _ _ second),
      !(carried_substitution _ _ _ fourth), !(drop_substitution _ _ _ first), !(drop_substitution _ _ _ second),
      !(drop_one_substitution _ _ _ first), !(drop_one_substitution _ _ _ second);
    cbn [sub_args map];
    rewrite !(carried_one_substitution _ _ _ first), !(carried_one_substitution _ _ _ second),
      !(carried_one_substitution _ _ _ third), !(carried_one_substitution _ _ _ fourth), !subst_identity;
    reflexivity.
Qed.

Lemma naturality_substitution f variance side T E X p u u' W t z m k U s y m' j i1 i2 i3 :
  sub f (right_second_arrow_naturality variance side T E X p u u' W t z m k U s y m' j i1 i2 i3) =
  right_second_arrow_naturality variance side (sub f T) (sub f E) (sub f X) (sub f p) (sub f u) (sub f u')
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f U) (sub f s) (sub f y) (sub f m')
    (sub f j) (sub f i1) (sub f i2) (sub f i3).
Proof.
  unfold right_second_arrow_naturality. cbv zeta.
  rewrite subst_mor_con, prefix_substitution, point_substitution.
  change (sg_size (right_second_arrow_prefix variance side T E u) + sg_mor (right_second_arrow_prefix variance side T E u)) with 8.
  rewrite naturality_type_substitution, !sub_wk_ambient.
  reflexivity.
Qed.

Definition second_arrow_template variance side := j_tm (second_arrow_frame variance side ++ right_second_arrow_parameters variance side)
    (right_second_arrow_naturality variance side (v 18) (v 17) (v 16) (v 15) (v 14) (v 13)
      (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (right_second_arrow_naturality_type variance side (v 18) (v 17) (v 16) (v 15) (v 14) (v 13)
      (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).

(* Split the reflected instances between the motive and its application to keep each check small. *)
Lemma second_arrow_template_cocart_after : derivable [] (second_arrow_template Cocart After).
Proof.
  apply (run_sound [] 65 _ _ (second_arrow_frame_formed Cocart After)).
  vm_compute. reflexivity.
Qed.

Lemma second_arrow_template_cart_after : derivable [] (second_arrow_template Cart After).
Proof.
  apply (run_sound [] 65 _ _ (second_arrow_frame_formed Cart After)).
  vm_compute. reflexivity.
Qed.
