(* The nullary endpoint result is instantiated by the original ladder and plug. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowEndpointFormation CompositeScope ConeSubstitution ContractionReflexivityTyping NamedScope NamedTermSubstitution Presupposition SubstitutionJudgment
  RenamingSyntax ReflexivityEquality ReflexivityTemplate Substitution WhiskScope WhiskSubstitution.
Import ListNotations.

Local Definition endpoint_levels_args H f t :=
  inputs H ++ [output H; f] ++ face_args H ++ [t].

Local Lemma endpoint_face_args_length H : length (face_args H) = 2 * dim H.
Proof.
  destruct H as [base gap fs]. unfold face_args, dim. cbn [faces].
  induction fs as [|[[k a] b] fs IH]; cbn [flat_map app length] in *; lia.
Qed.

Local Lemma endpoint_levels_args_length Xs Z g fs f t :
  let H := Hom (Some (Xs,Z)) g fs in
  length (endpoint_levels_args H f t) = S (nullary_template_depth H).
Proof.
  cbn zeta. unfold endpoint_levels_args, nullary_template_depth, nullary_template_offset.
  rewrite !length_app, endpoint_face_args_length. cbn [length]. lia.
Qed.

Local Lemma endpoint_levels_args_rev H f t :
  rev (endpoint_levels_args H f t) = t :: nullary_template_s H f.
Proof.
  unfold endpoint_levels_args, nullary_template_s. rewrite !rev_app_distr.
  cbn [rev app]. now rewrite <- app_assoc.
Qed.

Local Lemma endpoint_levels_at_rev s i :
  i < length s ->
  at_ (rev s) (length s - 1 - i) = nth i s (var 0).
Proof.
  intros bound. unfold at_. rewrite length_rev.
  rewrite (@nth_indep _ (rev s) _ _ (var 0)) by (rewrite length_rev; lia).
  rewrite rev_nth by lia. now replace (length s - S (length s - 1 - i)) with i by lia.
Qed.

Local Lemma endpoint_map_nth_list xs (σ : nat -> tm) :
  (forall i, i < length xs -> σ i = nth i xs (var 0)) ->
  map σ (seq 0 (length xs)) = xs.
Proof.
  intros lookup. apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite length_map, length_seq.
  - rewrite length_map, length_seq. intros i bound.
    rewrite (@nth_indep _ _ i (var 0) (σ 0)) by now rewrite length_map, length_seq.
    now rewrite map_nth, seq_nth, Nat.add_0_l, lookup by exact bound.
Qed.

Local Lemma endpoint_instantiate_generic Xs Z g fs (σ : nat -> tm) :
  let H := Hom (Some (Xs,Z)) g fs in
  map σ (seq 0 (length Xs)) = Xs ->
  σ (length Xs) = Z ->
  map σ (seq (nullary_template_offset H) (length (face_args H))) = face_args H ->
  sub_hom σ (nullary_template_generic H) = H.
Proof.
  cbn zeta. intros obj target.
  induction fs as [|[[k s] t] fs IH] using rev_ind.
  - cbn [face_args faces flat_map length seq map]. intros _.
    unfold nullary_template_generic, numbered_hom, generic, dim.
    cbn [base_of inputs gap_of faces length seq combine map Nat.add sub_hom option_map sub_args sub tr_tm].
    unfold vs, sub_hom, sub_args. cbn [base_of gap_of faces option_map sub tr_tm map].
    rewrite map_map. cbn [sub tr_tm]. change (fun x => σ x) with σ. now rewrite obj, target.
  - change (Hom (Some (Xs,Z)) g (fs ++ [(k,s,t)])) with
      (with_face (Hom (Some (Xs,Z)) g fs) k s t).
    set (H := Hom (Some (Xs,Z)) g fs) in *. unfold nullary_template_generic in *.
    change (nullary_template_offset (with_face H k s t)) with (nullary_template_offset H).
    assert (face_snoc : face_args (with_face H k s t) = face_args H ++ [s;t]).
    { unfold face_args, with_face. cbn [faces]. now rewrite flat_map_app. }
    rewrite face_snoc, length_app, seq_app, map_app. intros supplied.
    assert (parts : map σ (seq (nullary_template_offset H) (length (face_args H))) = face_args H /\
      σ (nullary_template_offset H + length (face_args H)) = s /\
      σ (S (nullary_template_offset H + length (face_args H))) = t).
    { cbn [seq length map Nat.add] in supplied.
      change ([σ (nullary_template_offset H + length (face_args H));
        σ (S (nullary_template_offset H + length (face_args H)))]) with
        ([σ (nullary_template_offset H + length (face_args H))] ++
        [σ (S (nullary_template_offset H + length (face_args H)))]) in supplied.
      change [s;t] with ([s] ++ [t]) in supplied.
      rewrite !app_assoc in supplied.
      apply app_inj_tail in supplied as (partial & second).
      apply app_inj_tail in partial as (prefix & first). now repeat split. }
    destruct parts as (prefix & first & second).
    rewrite endpoint_numbered_snoc, subst_hom_with_face, IH by exact prefix.
    cbn [sub tr_tm]. rewrite endpoint_face_args_length in first, second.
    rewrite first. replace (nullary_template_offset H + 2 * dim H + 1) with
      (S (nullary_template_offset H + 2 * dim H)) by lia. now rewrite second.
Qed.

Local Lemma endpoint_resolve_level_args Xs Z g fs f t :
  let H := Hom (Some (Xs,Z)) g fs in
  let s := endpoint_levels_args H f t in
  let σ := fun i => at_ (t :: nullary_template_s H f) (S (nullary_template_depth H) - 1 - i) in
  sub_hom σ (nullary_template_generic H) = H /\ σ (S (length Xs)) = f.
Proof.
  cbn zeta. set (H := Hom (Some (Xs,Z)) g fs). set (s := endpoint_levels_args H f t).
  assert (width : length s = S (nullary_template_depth H)) by apply endpoint_levels_args_length.
  rewrite <- (endpoint_levels_args_rev H f t). fold s. rewrite <- width.
  assert (lookup : forall i, i < length s -> at_ (rev s) (length s - 1 - i) = nth i s (var 0))
    by exact (endpoint_levels_at_rev s).
  assert (s_shape : s = Xs ++ [Z; f] ++ face_args H ++ [t]) by reflexivity.
  assert (s_size : length s = length Xs + 2 + length (face_args H) + 1).
  { rewrite s_shape, !length_app. cbn [length]. lia. }
  split.
  - apply endpoint_instantiate_generic.
    + apply endpoint_map_nth_list. intros i inside. rewrite lookup by lia.
      now rewrite s_shape, app_nth1.
    + rewrite lookup by lia. rewrite s_shape, app_nth2 by lia. now rewrite Nat.sub_diag.
    + set (offset := nullary_template_offset H).
      assert (pos : offset = length Xs + 2) by (unfold offset, H, nullary_template_offset; cbn [inputs base_of]; lia).
      apply nth_ext with (d := var 0) (d' := var 0).
      * now rewrite length_map, length_seq.
      * rewrite length_map, length_seq. intros i inside.
        set (ρ := fun i => at_ (rev s) (length s - 1 - i)).
        rewrite (@nth_indep _ _ i (var 0) (ρ 0)) by now rewrite length_map, length_seq.
        rewrite map_nth, seq_nth by exact inside. unfold ρ. fold H in inside. fold H. fold offset.
        rewrite lookup by lia. rewrite s_shape.
        rewrite app_nth2 by lia. replace (offset + i - length Xs) with (2 + i) by lia.
        change (nth i (face_args H ++ [t]) (var 0) = nth i (face_args H) (var 0)).
        now rewrite app_nth1.
  - rewrite lookup by lia. rewrite s_shape, app_nth2 by lia.
    now replace (S (length Xs) - length Xs) with 1 by lia.
Qed.

Lemma nullary_template_output_whisk left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  nullary_template_output H =
  hom_of (whisk (one_plug (length left) (length right) [] (var (S (length (inputs H))))) None
    (Cel (nullary_template_generic H) (var 0))).
Proof.
  cbn zeta. set (H := Hom _ _ _).
  assert (left_width : length (nullary_template_left H) = length left) by apply vs_length.
  assert (right_width : length (nullary_template_right H) = length right).
  { unfold nullary_template_right, H. rewrite vs_length.
    cbn [inputs base_of gap_of]. rewrite length_app. cbn [length]. lia. }
  unfold nullary_template_output, nullary_end_hom. rewrite left_width, right_width.
  set (G := nullary_template_generic H).
  pose proof (nullary_numbered_shape left X right Z fs) as shape. cbn zeta in shape.
  fold H G in shape. rewrite left_width in shape.
  change (gap_of H) with (length left). now rewrite <- shape.
Qed.

Local Lemma endpoint_sub_plugs σ n m f :
  sub_plugs σ (one_plug n m [] f) = one_plug n m [] (sub σ f).
Proof.
  unfold one_plug. rewrite sub_plugs_app, sub_plugs_repeat_none.
  change (repeat None n ++ Some ([], sub σ f) :: sub_plugs σ (repeat None m) =
    repeat None n ++ Some ([], sub σ f) :: repeat None m). now rewrite sub_plugs_repeat_none.
Qed.

Lemma nullary_template_result_instantiated left X right Z fs f t :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  (nullary_template_result H)[^ t :: nullary_template_s H f] =
  ty_of (nullary_end_hom left X right Z fs f).
Proof.
  cbn zeta. set (H := Hom _ _ _).
  unfold nullary_template_result, lower_ty. rewrite ren_ty_as_sub.
  set (σ := fun i => at_ (t :: nullary_template_s H f) (S (nullary_template_depth H) - 1 - i)).
  rewrite (sub_ty_comp _ _ _ σ) by reflexivity.
  destruct (endpoint_resolve_level_args (left ++ X :: right) Z (length left) fs f t) as (generic & plug).
  change (sub_hom σ (nullary_template_generic H) = H) in generic.
  change (σ (S (length (inputs H))) = f) in plug.
  pose proof (nullary_template_output_whisk left X right Z fs) as output_shape.
  cbn zeta in output_shape. fold H in output_shape.
  rewrite <- ty_of_substitution, output_shape.
  change (ty_of (hom_of (sub_cel σ (whisk (one_plug (length left) (length right) []
    (var (S (length (inputs H))))) None (Cel (nullary_template_generic H) (var 0))))) =
      ty_of (nullary_end_hom left X right Z fs f)).
  rewrite whisk_no_post_substitution.
  - cbn [sub_cel term hom_of]. rewrite endpoint_sub_plugs, generic.
    change (sub σ (var (S (length (inputs H))))) with (σ (S (length (inputs H)))).
    rewrite plug. unfold nullary_end_hom, H.
    now rewrite !nullary_end_hom_independent.
  - unfold H. rewrite (nullary_numbered_shape left X right Z fs) at 1. discriminate.
Qed.

Lemma nullary_whisk_typing_from_template Σ Γ left X right Z fs f t :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let D := nullary_template_A H :: nullary_template_D H in
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ t (ty_of H)) ->
  derivable Σ (j_tm Γ f (maps [] X)) ->
  derivable Σ (j_ty D (nullary_template_result H)) ->
  coherent D (nullary_template_result H) ->
  derivable Σ (j_tm Γ (term (whisk (one_plug (length left) (length right) [] f) None (Cel H t)))
    (ty_of (nullary_end_hom left X right Z fs f))).
Proof.
  cbn zeta. set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs).
  set (D := nullary_template_A H :: nullary_template_D H).
  intros formed typed nullary result coherent_result.
  pose proof (nullary_whisk_as_coherence left X right Z fs f t) as term_shape.
  pose proof (nullary_template_result_instantiated left X right Z fs f t) as type_shape.
  cbn zeta in term_shape, type_shape. fold H in term_shape, type_shape.
  rewrite term_shape, <- type_shape.
  apply reflexivity_apply_coherence; [exact result|exact coherent_result|].
  destruct (nullary_template_typed_arguments Σ Γ left X right Z fs f formed nullary) as (args & result_inst).
  apply substitution_iff. split.
  - exact (type_context Σ D _ result).
  - apply arguments_ext_iff. fold H in args, result_inst. now rewrite result_inst.
Qed.

Local Lemma nullary_template_output_scope left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  scoped_hom (nullary_template_depth H) (nullary_template_output H).
Proof.
  cbn zeta. set (H := Hom _ _ _). set (G := nullary_template_generic H).
  pose proof (nullary_numbered_shape left X right Z fs) as shape.
  cbn zeta in shape. fold H G in shape.
  assert (generic_scoped : scoped_hom (nullary_template_depth H) G).
  { unfold G, nullary_template_generic, nullary_template_depth. apply numbered_scope.
    change (scoped_ty (nullary_template_offset H) (base_ty (base_of G))).
    rewrite shape at 1. cbn [base_of base_ty scoped_ty scoped_tm].
    assert (width : length (inputs H) = length left + S (length right)).
    { unfold H. cbn [inputs base_of]. now rewrite length_app. }
    assert (L : scoped_args (nullary_template_offset H) (nullary_template_left H)).
    { unfold nullary_template_left, nullary_template_offset. apply scoped_variable_list.
      change (gap_of H) with (length left). lia. }
    assert (R : scoped_args (nullary_template_offset H) (nullary_template_right H)).
    { unfold nullary_template_right, nullary_template_offset. apply scoped_variable_list.
      change (gap_of H) with (length left). lia. }
    split; [apply scoped_all_app; split; [exact L|]|unfold nullary_template_offset; lia].
    split; [unfold nullary_template_offset; cbn [scoped_tm]; change (gap_of H) with (length left); lia|exact R]. }
  assert (zero : scoped_tm (nullary_template_depth H) (var 0)).
  { unfold nullary_template_depth, nullary_template_offset. cbn [scoped_tm]. lia. }
  assert (plug : scoped_tm (nullary_template_depth H) (var (S (length (inputs H))))).
  { unfold nullary_template_depth, nullary_template_offset. cbn [scoped_tm]. lia. }
  assert (generic_split : scoped_hom (nullary_template_depth H)
    (Hom (Some (nullary_template_left H ++ var (gap_of H) :: nullary_template_right H,
       var (length (inputs H)))) (length (nullary_template_left H)) (faces G))).
  { change (gap_of H) with (length left). now rewrite <- shape. }
  unfold nullary_template_output, nullary_end_hom.
  exact (Logic.proj1 (whisk_insert_scope (nullary_template_depth H)
    (Hom (Some (nullary_template_left H ++ var (gap_of H) :: nullary_template_right H,
       var (length (inputs H)))) (length (nullary_template_left H)) (faces G))
    (var 0) (nullary_template_left H) (var (gap_of H)) (nullary_template_right H) (var (length (inputs H)))
    [] (var (S (length (inputs H)))) (length (nullary_template_right H)) eq_refl generic_split zero I plug)).
Qed.

Local Lemma nullary_end_type_gap left X right Z fs f :
  ty_of (set_gap (length left) (nullary_end_hom left X right Z fs f)) =
  ty_of (nullary_end_hom left X right Z fs f).
Proof.
  destruct fs as [|[k s] fs].
  - unfold nullary_end_hom, whisk. cbn [hom_of Nat.add]. rewrite whisk_one_step.
    reflexivity.
  - pose proof (nullary_end_hom_shape left X right Z ((k,s) :: fs) f) as [_ gap].
    cbn in gap. destruct (nullary_end_hom left X right Z ((k,s) :: fs) f) as [base gap' fs'].
    cbn [gap_of] in gap. now subst.
Qed.

Definition nullary_symbolic_endpoint H x :=
  term (whisk (one_plug (length (nullary_template_left H)) (length (nullary_template_right H))
      [] (var (S (length (inputs H))))) None (Cel (nullary_template_generic H) x)).

Lemma nullary_template_result_snoc left X right Z fs k t u :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let n := S (nullary_template_depth H + 2) in
  nullary_template_result (with_face H k t u) =
  cell k (length left) (wk_ty 2 (nullary_template_result H))
    (lower n (nullary_symbolic_endpoint H (var (nullary_template_depth H))))
    (lower n (nullary_symbolic_endpoint H (var (S (nullary_template_depth H))))).
Proof.
  cbn zeta. set (H := Hom _ _ _).
  assert (width : length (nullary_template_left H) = length left) by apply vs_length.
  unfold nullary_template_result.
  assert (depth : nullary_template_depth (with_face H k t u) = nullary_template_depth H + 2).
  { unfold nullary_template_depth. change (nullary_template_offset (with_face H k t u)) with
      (nullary_template_offset H). rewrite with_face_dimension. lia. }
  rewrite depth.
  unfold nullary_template_output at 1.
  change (inputs (with_face H k t u)) with (inputs H).
  change (gap_of (with_face H k t u)) with (gap_of H).
  change (nullary_template_left (with_face H k t u)) with (nullary_template_left H).
  change (nullary_template_right (with_face H k t u)) with (nullary_template_right H).
  unfold nullary_template_generic.
  change (nullary_template_offset (with_face H k t u)) with (nullary_template_offset H).
  rewrite endpoint_numbered_snoc. cbn [with_face faces].
  fold (nullary_template_generic H). unfold nullary_template_depth at 1 2.
  rewrite nullary_end_hom_snoc, reflexivity_type_add_face, nullary_end_type_gap.
  fold (nullary_template_output H). fold (nullary_template_depth H).
  assert (G_shape : nullary_template_generic H =
    Hom (Some (nullary_template_left H ++ var (gap_of H) :: nullary_template_right H,
      var (length (inputs H)))) (length (nullary_template_left H)) (faces (nullary_template_generic H))).
  { unfold H. apply nullary_numbered_shape. }
  rewrite <- G_shape. change (gap_of H) with (length left). cbn [set_gap gap_of].
  assert (index : nullary_template_depth H + 1 = S (nullary_template_depth H)) by lia.
  rewrite index, width.
  unfold nullary_symbolic_endpoint. rewrite width.
  match goal with |- lower_ty ?n (cell ?kind ?g ?A ?x ?y) = _ =>
    change (lower_ty n (cell kind g A x y)) with (cell kind g (lower_ty n A) (lower n x) (lower n y))
  end.
  assert (base_result : lower_ty (S (nullary_template_depth H + 2)) (ty_of (nullary_template_output H)) =
    wk_ty 2 (lower_ty (S (nullary_template_depth H)) (ty_of (nullary_template_output H)))).
  { replace (S (nullary_template_depth H + 2)) with (S (nullary_template_depth H) + 2) by lia.
    apply reflexivity_lower_ambient, ty_of_scope.
    apply (scoped_hom_weaken_depth (nullary_template_depth H)); [lia|unfold H; apply nullary_template_output_scope]. }
  now rewrite base_result.
Qed.

Local Lemma endpoint_numbered_ladder Xs Z g fs o :
  let H := Hom (Some (Xs,Z)) g fs in
  base_of (numbered_hom H o) = Some (vs 0 (length Xs),var (length Xs)) /\
  gap_of (numbered_hom H o) = g.
Proof. split; reflexivity. Qed.

Local Lemma endpoint_numbered_ladder_iterated Xs Z g fs o p :
  let H := Hom (Some (Xs,Z)) g fs in
  numbered_hom (numbered_hom H o) p = numbered_hom H p.
Proof.
  cbn zeta. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - change (Hom (Some (vs 0 (length (vs 0 (length Xs))), var (length (vs 0 (length Xs))))) g [] =
      Hom (Some (vs 0 (length Xs),var (length Xs))) g []). now rewrite vs_length.
  - set (H := Hom (Some (Xs,Z)) g fs) in *.
    change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with (with_face H k t u).
    rewrite !endpoint_numbered_snoc, numbered_dimension, IH. reflexivity.
Qed.

Local Lemma endpoint_numbered_ladder_face_args Xs Z g fs o :
  face_args (numbered_hom (Hom (Some (Xs,Z)) g fs) o) = vs o (2 * length fs).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind; [reflexivity|].
  set (H := Hom (Some (Xs,Z)) g fs) in *.
  change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with (with_face H k t u).
  rewrite endpoint_numbered_snoc.
  unfold face_args, with_face at 1. cbn [faces]. rewrite flat_map_app.
  fold (face_args (numbered_hom H o)). rewrite IH.
  rewrite length_app; cbn [length]. replace (2 * (length fs + 1)) with (2 * length fs + 2) by lia.
  unfold vs. rewrite seq_app, map_app. cbn [seq map dim faces]. now rewrite Nat.add_1_r.
Qed.

Local Lemma endpoint_symbolic_levels Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in
  let G := nullary_template_generic H in
  inputs G = vs 0 (length Xs) /\ output G = var (length Xs) /\
  gap_of G = g /\ dim G = dim H /\ nullary_template_generic G = G.
Proof.
  cbn zeta. set (H := Hom (Some (Xs,Z)) g fs). set (G := nullary_template_generic H).
  pose proof (endpoint_numbered_ladder Xs Z g fs (nullary_template_offset H)) as shape.
  cbn zeta in shape. fold H G in shape. destruct shape as (base & gap).
  change (base_of G = Some (vs 0 (length Xs),var (length Xs))) in base.
  change (gap_of G = g) in gap.
  unfold inputs at 1, output at 1. rewrite base.
  repeat split; [unfold G, nullary_template_generic; apply numbered_dimension|].
  assert (offset_eq : nullary_template_offset G = nullary_template_offset H).
  { unfold nullary_template_offset, inputs. rewrite base. now rewrite vs_length. }
  unfold nullary_template_generic at 1. rewrite offset_eq.
  unfold G, nullary_template_generic. now apply endpoint_numbered_ladder_iterated.
Qed.

Local Lemma endpoint_symbolic_template_eq Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in
  let G := nullary_template_generic H in
  nullary_template_A G = nullary_template_A H /\
  nullary_template_D G = nullary_template_D H /\
  nullary_template_result G = nullary_template_result H.
Proof.
  cbn zeta. set (H := Hom _ _ _). set (G := nullary_template_generic H).
  destruct (endpoint_symbolic_levels Xs Z g fs) as (inputs_eq & output_eq & gap & dim_eq & generic).
  fold H G in inputs_eq, output_eq, gap, dim_eq, generic.
  assert (size : length (inputs G) = length (inputs H)) by (rewrite inputs_eq, vs_length; reflexivity).
  assert (gap_eq : gap_of G = gap_of H) by exact gap.
  assert (depth : nullary_template_depth G = nullary_template_depth H).
  { unfold nullary_template_depth, nullary_template_offset. now rewrite size, dim_eq. }
  repeat split.
  - unfold nullary_template_A. now rewrite depth, generic.
  - unfold nullary_template_D, nullary_template_levels. rewrite size, gap_eq, generic.
    unfold numbered_types. now rewrite dim_eq.
  - unfold nullary_template_result, nullary_template_output, nullary_template_left, nullary_template_right.
    now rewrite depth, size, gap_eq, generic.
Qed.

Local Lemma endpoint_symbolic_arguments Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in
  let G := nullary_template_generic H in
  nullary_template_s G (var (S (length Xs))) = rev (vs 0 (nullary_template_depth H)).
Proof.
  cbn zeta. set (H := Hom _ _ _). set (G := nullary_template_generic H).
  destruct (endpoint_symbolic_levels Xs Z g fs) as (inputs_eq & output_eq & _).
  fold H G in inputs_eq, output_eq.
  unfold nullary_template_s. rewrite inputs_eq, output_eq.
  assert (faces_eq : face_args G = vs (S (S (length Xs))) (2 * length fs)).
  { unfold G, nullary_template_generic. apply endpoint_numbered_ladder_face_args. }
  rewrite faces_eq.
  unfold nullary_template_depth, nullary_template_offset. change (length (inputs H)) with (length Xs).
  change (dim H) with (length fs).
  assert (vs_app : forall start a b, vs start (a + b) = vs start a ++ vs (start + a) b).
  { intros. unfold vs. now rewrite seq_app, map_app. }
  rewrite vs_app, rev_app_distr. cbn [Nat.add].
  replace (S (S (length Xs))) with (length Xs + 2) by lia.
  rewrite vs_app, rev_app_distr. cbn [Nat.add vs seq map rev app].
  now replace (length Xs + 1) with (S (length Xs)) by lia.
Qed.

Lemma nullary_symbolic_endpoint_coherence left X right Z fs x :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  nullary_symbolic_endpoint H x =
  coh (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)
    (x :: rev (vs 0 (nullary_template_depth H))).
Proof.
  cbn zeta. set (H := Hom _ _ _). set (G := nullary_template_generic H).
  pose proof (nullary_numbered_shape left X right Z fs) as shape. cbn zeta in shape. fold H G in shape.
  change (G = Hom (Some (nullary_template_left H ++ var (gap_of H) :: nullary_template_right H,
    var (length (inputs H)))) (length (nullary_template_left H)) (faces G)) in shape.
  unfold nullary_symbolic_endpoint. fold G. rewrite shape at 1.
  rewrite nullary_whisk_as_coherence. rewrite <- shape.
  destruct (endpoint_symbolic_template_eq (left ++ X :: right) Z (length left) fs) as (A & D & result).
  pose proof (endpoint_symbolic_arguments (left ++ X :: right) Z (length left) fs) as args.
  cbn zeta in args. fold H G in A, D, result, args.
  change (length (inputs H)) with (length (left ++ X :: right)).
  now rewrite A, D, result, args.
Qed.

Lemma nullary_symbolic_endpoint_lower left X right Z fs (b : bool) :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let depth := nullary_template_depth H in
  lower (S (depth + 2)) (nullary_symbolic_endpoint H (var (if b then S depth else depth))) =
  coh (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)
    (var (if b then 1 else 2) :: vs 3 depth).
Proof.
  cbn zeta. rewrite nullary_symbolic_endpoint_coherence.
  set (H := Hom _ _ _). set (d := nullary_template_depth H).
  change (coh (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)
    (map (lower (S (d + 2))) (var (if b then S d else d) :: rev (vs 0 d))) =
    coh (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)
      (var (if b then 1 else 2) :: vs 3 d)).
  cbn [map lower ren tr_tm]. f_equal.
  assert (idx : S (d + 2) - 1 - (if b then S d else d) = if b then 1 else 2)
    by (destruct b; lia).
  rewrite idx. f_equal.
  unfold vs. rewrite map_rev, map_map.
  transitivity (rev (map (fun i => var (3 + (d - 1 - i))) (seq 0 d))).
  - apply (f_equal (@rev tm)), map_ext_in. intros i inside. apply in_seq in inside.
    change (var (S (d+2) - 1 - i) = var (3 + (d - 1 - i))). f_equal. lia.
  - apply ReflexivityEquality.reflexivity_reverse_variables.
Qed.

Lemma nullary_template_result_base left X right Z :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) [] in
  nullary_template_result H =
  maps (map (lower (S (nullary_template_depth H))) (nullary_template_left H ++ nullary_template_right H)) (var 2).
Proof.
  cbn zeta. set (H := Hom _ _ _).
  unfold nullary_template_result. unfold nullary_template_output.
  change (faces (nullary_template_generic H)) with (@nil (kind * tm * tm)).
  set (l := nullary_template_left H). set (r := nullary_template_right H).
  set (q := var (S (length (inputs H)))).
  pose proof (nullary_end_hom_shape l (var (gap_of H)) r (var (length (inputs H))) [] q) as [base _].
  assert (empty : faces (nullary_end_hom l (var (gap_of H)) r (var (length (inputs H))) [] q) = []).
  { unfold nullary_end_hom, whisk. cbn [hom_of Nat.add]. rewrite whisk_one_step. reflexivity. }
  unfold ty_of. rewrite base, empty.
  change (maps (map (lower (S (nullary_template_depth H))) (l ++ r))
    (var (S (nullary_template_depth H) - 1 - length (inputs H))) =
    maps (map (lower (S (nullary_template_depth H))) (l ++ r)) (var 2)).
  unfold nullary_template_depth, nullary_template_offset.
  change (dim H) with 0. do 2 f_equal. lia.
Qed.
