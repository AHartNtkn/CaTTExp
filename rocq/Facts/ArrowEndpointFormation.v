(* Substituting a nullary map at the cell's gap in a directed multimap ladder. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowFuel ArrowIntervalFormation CompositeScope ContractionReflexivityTyping
  NamedScope ReflexivityTemplate RenamingInduction RenamingSyntax SubstitutionJudgment TypedRenaming WhiskScope WhiskSubstitution.
Import ListNotations.

Local Lemma endpoint_combine_snoc {A B} (xs : list A) (ys : list B) x y :
  length xs = length ys -> combine (xs ++ [x]) (ys ++ [y]) = combine xs ys ++ [(x,y)].
Proof.
  revert ys. induction xs as [|a xs IH]; intros [|b ys] same; try discriminate.
  - reflexivity.
  - cbn [app combine]. now rewrite IH by now injection same.
Qed.

Local Lemma endpoint_upto_snoc H k t u i :
  i <= dim H -> upto i (with_face H k t u) = upto i H.
Proof.
  intros bound. unfold upto, with_face, dim in *. cbn [faces base_of gap_of] in *.
  rewrite firstn_app. replace (i - length (faces H)) with 0 by lia. now rewrite app_nil_r.
Qed.

Local Lemma endpoint_upto_all H : upto (dim H) H = H.
Proof. destruct H as [base gap fs]. unfold upto, dim. cbn. now rewrite firstn_all. Qed.

Local Lemma endpoint_firstn_combine {A B} (xs : list A) (ys : list B) i :
  firstn i (combine xs ys) = combine (firstn i xs) (firstn i ys).
Proof.
  induction i as [|i IH] in xs, ys |- *; [reflexivity|].
  now destruct xs, ys; cbn [firstn combine]; try rewrite IH.
Qed.

Local Lemma endpoint_firstn_seq start count i :
  i <= count -> firstn i (seq start count) = seq start i.
Proof.
  intros bound. replace count with (i + (count-i)) at 1 by lia.
  rewrite seq_app, firstn_app, length_seq, Nat.sub_diag.
  rewrite firstn_all2 by now rewrite length_seq.
  now rewrite app_nil_r.
Qed.

Lemma endpoint_numbered_upto H offset i :
  i <= dim H -> upto i (numbered_hom H offset) = numbered_hom (upto i H) offset.
Proof.
  intros bound.
  destruct H as [base gap fs]. unfold numbered_hom, generic, upto, dim.
  cbn [base_of gap_of faces inputs].
  f_equal. rewrite firstn_map, endpoint_firstn_combine, endpoint_firstn_seq by exact bound.
  rewrite length_firstn, Nat.min_l by exact bound. reflexivity.
Qed.

Lemma endpoint_numbered_snoc H offset k t u :
  numbered_hom (with_face H k t u) offset =
  with_face (numbered_hom H offset) k (var (offset + 2 * dim H)) (var (offset + 2 * dim H + 1)).
Proof.
  destruct H as [base gap fs]. unfold numbered_hom, generic, with_face, dim.
  cbn [base_of gap_of faces inputs]. rewrite length_app; cbn [length].
  rewrite Nat.add_1_r, seq_S, endpoint_combine_snoc by now rewrite length_seq.
  now rewrite map_app.
Qed.

Lemma endpoint_numbered_types_snoc H offset k t u :
  let G := numbered_hom H offset in
  numbered_types (with_face H k t u) (numbered_hom (with_face H k t u) offset) =
  numbered_types H G ++ [ty_of G;ty_of G].
Proof.
  cbn zeta. rewrite endpoint_numbered_snoc. unfold numbered_types.
  rewrite with_face_dimension.
  rewrite seq_S, flat_map_app.
  rewrite Nat.add_0_l. cbn [flat_map]. rewrite app_nil_r.
  f_equal.
  - rewrite !flat_map_concat_map. f_equal. apply map_ext_in. intros i inside. apply in_seq in inside.
    now rewrite !endpoint_upto_snoc by (rewrite numbered_dimension; lia).
  - rewrite !endpoint_upto_snoc by now rewrite numbered_dimension.
    assert (same : upto (dim H) (numbered_hom H offset) = numbered_hom H offset).
    { rewrite <- (numbered_dimension H offset). apply endpoint_upto_all. }
    now rewrite same.
Qed.

Definition nullary_end_hom left X right Z fs f :=
  hom_of (whisk (one_plug (length left) (length right) [] f) None
    (Cel (Hom (Some (left ++ X :: right,Z)) (length left) fs) (var 0))).

Local Lemma nullary_input_flatten A left X right f :
  flat_ins (left ++ X :: right) (one_plug (length left) A [] f) = left ++ right.
Proof.
  assert (unchanged : forall n xs, flat_ins xs (repeat None n) = xs).
  { induction n; intros [|x xs]; cbn [flat_ins repeat]; now try rewrite IHn. }
  unfold one_plug. induction left; cbn [app length repeat flat_ins]; [apply unchanged|now rewrite IHleft].
Qed.

Local Lemma nullary_gap_flatten A (left right : list tm) X f :
  length (flat_ins (firstn (length left) (left ++ X :: right))
    (firstn (length left) (one_plug (length left) A [] f))) = length left.
Proof.
  unfold one_plug. induction left as [|x left IH]; cbn [app length repeat firstn flat_ins]; congruence.
Qed.

Lemma nullary_end_hom_shape left X right Z fs f :
  base_of (nullary_end_hom left X right Z fs f) = Some (left ++ right,Z) /\
  gap_of (nullary_end_hom left X right Z fs f) = (match fs with [] => 0 | _ => length left end).
Proof.
  unfold nullary_end_hom, whisk. cbn [hom_of Nat.add]. rewrite whisk_one_step.
  cbn [hom_of whisk_hom base_of faces gap_of inputs output].
  now rewrite nullary_input_flatten, nullary_gap_flatten.
Qed.

Lemma nullary_end_hom_independent left X right Z fs f t :
  hom_of (whisk (one_plug (length left) (length right) [] f) None
    (Cel (Hom (Some (left ++ X :: right,Z)) (length left) fs) t)) =
  nullary_end_hom left X right Z fs f.
Proof. unfold nullary_end_hom, whisk. cbn [hom_of Nat.add]. now rewrite !whisk_one_step. Qed.

Local Lemma nullary_whisk_hom_formula before after f H t :
  let ps := one_plug before after [] f in
  hom_of (whisk ps None (Cel H t)) =
  whisk_hom (fun i s => term (whisk ps None (Cel (upto i H) s))) ps None H.
Proof.
  cbn zeta. unfold whisk at 1. cbn [hom_of Nat.add]. rewrite whisk_one_step.
  cbn [hom_of]. unfold whisk_hom. f_equal. apply map_ext_in.
  intros [i [[k a] b]] inside. apply in_combine_l, in_seq in inside.
  repeat f_equal; unfold whisk; apply whisk_no_post_fuel_stable;
    cbn [hom_of Nat.add]; rewrite upto_dimension; lia.
Qed.

Local Lemma endpoint_upto_snoc_raw base gap fs k t u i :
  i <= length fs ->
  upto i (Hom base gap (fs ++ [(k,t,u)])) = upto i (Hom base gap fs).
Proof. apply (endpoint_upto_snoc (Hom base gap fs)). Qed.

Local Lemma endpoint_upto_all_raw base gap fs : upto (length fs) (Hom base gap fs) = Hom base gap fs.
Proof. apply endpoint_upto_all. Qed.

Lemma nullary_end_hom_snoc left X right Z fs f k t u :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let ps := one_plug (length left) (length right) [] f in
  nullary_end_hom left X right Z (fs ++ [(k,t,u)]) f =
  with_face (set_gap (length left) (nullary_end_hom left X right Z fs f)) k
    (term (whisk ps None (Cel H t))) (term (whisk ps None (Cel H u))).
Proof.
  cbn zeta. unfold nullary_end_hom. rewrite !nullary_whisk_hom_formula.
  unfold whisk_hom, with_face, set_gap. cbn [base_of gap_of faces inputs output].
  f_equal.
  - rewrite nullary_gap_flatten. destruct fs; reflexivity.
  - unfold dim. cbn [faces].
    rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S.
    rewrite endpoint_combine_snoc by now rewrite length_seq.
    rewrite map_app. f_equal.
    + apply map_ext_in. intros [i [[r a] b]] inside. apply in_combine_l, in_seq in inside.
      rewrite !endpoint_upto_snoc_raw by lia.
      reflexivity.
    + cbn [map Nat.add]. now rewrite !endpoint_upto_snoc_raw, !endpoint_upto_all_raw by lia.
Qed.

Definition nullary_template_offset H := S (S (length (inputs H))).
Definition nullary_template_generic H := numbered_hom H (nullary_template_offset H).
Definition nullary_template_depth H := nullary_template_offset H + 2 * dim H.
Definition nullary_template_levels H :=
  repeat star (S (length (inputs H))) ++ [maps [] (var (gap_of H))] ++
  numbered_types H (nullary_template_generic H).
Definition nullary_template_D H := tel_ctx (nullary_template_levels H).
Definition nullary_template_A H := lower_ty (nullary_template_depth H) (ty_of (nullary_template_generic H)).

Local Lemma nullary_template_levels_length H :
  length (nullary_template_levels H) = nullary_template_depth H.
Proof.
  unfold nullary_template_levels, nullary_template_depth, nullary_template_offset.
  rewrite !length_app, repeat_length, numbered_types_length. cbn [length]. lia.
Qed.

Local Lemma nullary_numbered_base Xs Z g fs offset :
  let H := Hom (Some (Xs,Z)) g fs in
  base_of (numbered_hom H offset) = Some (vs 0 (length Xs), var (length Xs)) /\
  gap_of (numbered_hom H offset) = g.
Proof. cbn zeta. unfold numbered_hom, generic. cbn [base_of inputs gap_of]. now rewrite Nat.add_0_l. Qed.

Local Lemma nullary_numbered_scope Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in
  scoped_ty (nullary_template_depth H) (ty_of (nullary_template_generic H)).
Proof.
  cbn zeta. unfold nullary_template_depth, nullary_template_generic.
  apply ty_of_scope, numbered_scope.
  change (scoped_ty (nullary_template_offset (Hom (Some (Xs,Z)) g fs)) (base_ty (base_of (numbered_hom (Hom (Some (Xs,Z)) g fs)
    (nullary_template_offset (Hom (Some (Xs,Z)) g fs)))))).
  rewrite (Logic.proj1 (nullary_numbered_base Xs Z g fs _)).
  cbn [base_ty nullary_template_offset inputs base_of scoped_ty scoped_tm].
  split; [apply scoped_variable_list|]; unfold nullary_template_offset; cbn [inputs base_of]; lia.
Qed.

Local Lemma nullary_levels_snoc H k t u :
  nullary_template_levels (with_face H k t u) =
  nullary_template_levels H ++ [ty_of (nullary_template_generic H); ty_of (nullary_template_generic H)].
Proof.
  unfold nullary_template_levels, nullary_template_generic, nullary_template_offset.
  change (inputs (with_face H k t u)) with (inputs H).
  change (gap_of (with_face H k t u)) with (gap_of H).
  rewrite endpoint_numbered_types_snoc. now rewrite !app_assoc.
Qed.

Lemma nullary_D_snoc Xs Z g fs k t u :
  let H := Hom (Some (Xs,Z)) g fs in
  nullary_template_D (with_face H k t u) =
  wk_ty 1 (nullary_template_A H) :: nullary_template_A H :: nullary_template_D H.
Proof.
  cbn zeta. unfold nullary_template_D, nullary_template_A.
  rewrite nullary_levels_snoc, tel_ctx_app, nullary_template_levels_length. cbn [tel_ctx_from].
  replace (S (nullary_template_depth (Hom (Some (Xs,Z)) g fs))) with
    (nullary_template_depth (Hom (Some (Xs,Z)) g fs) + 1) by lia.
  now rewrite reflexivity_lower_ambient by apply nullary_numbered_scope.
Qed.

Lemma nullary_A_snoc Xs Z g fs k t u :
  let H := Hom (Some (Xs,Z)) g fs in
  nullary_template_A (with_face H k t u) =
  cell k g (wk_ty 2 (nullary_template_A H)) (var 1) (var 0).
Proof.
  cbn zeta. unfold nullary_template_A, nullary_template_generic, nullary_template_depth.
  change (nullary_template_offset (with_face (Hom (Some (Xs,Z)) g fs) k t u)) with
    (nullary_template_offset (Hom (Some (Xs,Z)) g fs)).
  rewrite endpoint_numbered_snoc, reflexivity_type_add_face, with_face_dimension.
  set (H := Hom _ _ _). set (o := nullary_template_offset H). set (d := dim H).
  replace (o + 2 * S d) with ((o + 2 * d) + 2) by lia.
  change (cell k g
    (lower_ty (o + 2 * d + 2) (ty_of (numbered_hom H o)))
    (var (o + 2*d + 2 - 1 - (o + 2*d)))
    (var (o + 2*d + 2 - 1 - (o + 2*d + 1))) =
    cell k g (wk_ty 2 (lower_ty (o + 2*d) (ty_of (numbered_hom H o)))) (var 1) (var 0)).
  rewrite reflexivity_lower_ambient by apply nullary_numbered_scope.
  replace (o + 2 * d + 2 - 1 - (o + 2 * d)) with 1 by lia.
  now replace (o + 2 * d + 2 - 1 - (o + 2 * d + 1)) with 0 by lia.
Qed.

Local Lemma nullary_tel_stars n i acc :
  tel_ctx_from i (repeat star n) acc = repeat star n ++ acc.
Proof.
  revert i acc. induction n as [|n IH]; intros i acc; [reflexivity|].
  cbn [repeat tel_ctx_from lower_ty ren_ty tr_ty].
  rewrite IH. change (repeat star n ++ repeat star 1 ++ acc = repeat star (S n) ++ acc).
  rewrite app_assoc, <- repeat_app. now replace (n+1) with (S n) by lia.
Qed.

Lemma nullary_template_base Xs Z g :
  let H := Hom (Some (Xs,Z)) g [] in
  nullary_template_D H = maps [] (var (length Xs - g)) :: repeat star (S (length Xs)) /\
  nullary_template_A H = wk_ty 1 (reflexivity_map_indices (length Xs) 0).
Proof.
  cbn zeta. split.
  - unfold nullary_template_D, nullary_template_levels, numbered_types, tel_ctx.
    cbn [dim faces length seq flat_map app inputs base_of gap_of].
    change (tel_ctx (repeat star (S (length Xs)) ++ [maps [] (var g)]) = maps [] (var (length Xs - g)) :: repeat star (S (length Xs))).
    rewrite tel_ctx_app, repeat_length. unfold tel_ctx.
    rewrite nullary_tel_stars, app_nil_r. cbn [tel_ctx_from lower_ty ren_ty tr_ty tr_tm].
    now replace (S (length Xs) - 1) with (length Xs) by lia.
  - set (H := Hom (Some (Xs,Z)) g []).
    assert (same : nullary_template_generic H = generic 0 H) by reflexivity.
    unfold nullary_template_A. rewrite same.
    change (lower_ty (S (S (length Xs)) + 2 * 0) (ty_of (generic 0 H)) = wk_ty 1 (reflexivity_map_indices (length Xs) 0)).
    rewrite Nat.mul_0_r, Nat.add_0_r.
    replace (S (S (length Xs))) with (shape_size H + 1)
      by (unfold H, shape_size, dim; cbn [base_of length faces]; lia).
    rewrite reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
    fold (reflexivity_shape_type H).
    exact (f_equal (wk_ty 1) (Logic.proj1 (Logic.proj2 (reflexivity_shape_map_base Xs Z g)))).
Qed.

Lemma arrow_endpoint_nullary_shape Xs Ys Z fs (b : bool) :
  let H := Hom (Some (Xs ++ I_ :: Ys,Z)) (length Xs) fs in
  end_hom (the_I (length Xs)) b H =
  nullary_end_hom Xs I_ Ys Z fs (Iend b).
Proof.
  cbn zeta. unfold end_hom, at_end, the_I, nullary_end_hom.
  cbn [I_at I_0 I_1 hom_of inputs base_of]. rewrite length_app.
  replace (length Xs + length (I_ :: Ys) - S (length Xs)) with (length Ys) by (cbn [length]; lia).
  now destruct b.
Qed.

Local Lemma nullary_template_directed Xs Z g fs :
  directed (nullary_template_A (Hom (Some (Xs,Z)) g fs)) <->
  directed (ty_of (Hom (Some (Xs,Z)) g fs)).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - rewrite (Logic.proj2 (nullary_template_base Xs Z g)). reflexivity.
  - change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with
      (with_face (Hom (Some (Xs,Z)) g fs) k t u).
    rewrite nullary_A_snoc, reflexivity_type_add_face. cbn [directed].
    assert (weak_directed : forall T, directed (wk_ty 2 T) <-> directed T).
    { induction T; cbn [wk_ty ren_ty tr_ty directed] in *; tauto. }
    now rewrite weak_directed, IH.
Qed.

Local Lemma nullary_template_gap Xs Z g fs k h :
  side_holds (s_gap k h (ty_of (Hom (Some (Xs,Z)) g fs))) ->
  side_holds (s_gap k h (nullary_template_A (Hom (Some (Xs,Z)) g fs))).
Proof.
  intros [dir gap]. split.
  - intro directed_k. apply nullary_template_directed. now apply dir.
  - destruct fs as [|[[r a] b] fs] using rev_ind.
    + rewrite (Logic.proj2 (nullary_template_base Xs Z g)), reflexivity_map_indices_weaken.
      cbn [side_holds reflexivity_map_indices]. rewrite length_map, length_rev, length_seq.
      exact gap.
    + change (Hom (Some (Xs,Z)) g (fs ++ [(r,a,b)])) with
        (with_face (Hom (Some (Xs,Z)) g fs) r a b) in *.
      rewrite nullary_A_snoc. rewrite reflexivity_type_add_face in gap. exact gap.
Qed.

Lemma nullary_template_typed_context Σ Γ Xs Z g fs :
  g <= length Xs -> derivable Σ (j_ty Γ (ty_of (Hom (Some (Xs,Z)) g fs))) ->
  let H := Hom (Some (Xs,Z)) g fs in
  derivable Σ (j_ctx (nullary_template_D H)) /\
    forall P, derivable Σ (j_ctx (P ++ nullary_template_D H)) ->
    derivable Σ (j_ty (P ++ nullary_template_D H) (wk_ty (length P) (nullary_template_A H))).
Proof.
  intros g_bound. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - intros formed. cbn zeta.
    destruct (nullary_template_base Xs Z g) as (D & A).
    destruct (reflexivity_shape_map_base Xs Z g) as (old_D & old_A & _).
    destruct (reflexivity_shape_formed Σ Γ (Hom (Some (Xs,Z)) g []) formed) as (ctx & weaken).
    rewrite D, A, old_D, old_A in *. split.
    + apply reflexivity_context_extend. eapply derive; [apply r_maps|].
      constructor; [exact ctx|]. constructor; [|constructor].
      apply (variable_derivable Σ _ (length Xs - g) star); [exact ctx|].
      apply nth_error_repeat. lia.
    + intros P P_formed. rewrite wk_ty_plus.
      pose proof (weaken (P ++ [maps [] (var (length Xs - g))])) as result.
      rewrite <- app_assoc, length_app in result. exact (result P_formed).
  - change (Hom _ _ (fs ++ [(k,t,u)])) with (with_face (Hom (Some (Xs,Z)) g fs) k t u).
    rewrite reflexivity_type_add_face. intros formed. cbn zeta.
    rewrite nullary_D_snoc, nullary_A_snoc.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base & _ & _ & gap).
    destruct (IH base) as (ctx & weaken).
    set (H := Hom (Some (Xs,Z)) g fs) in *. set (D := nullary_template_D H) in *.
    set (A := nullary_template_A H) in *.
    assert (A_formed : derivable Σ (j_ty D A)).
    { pose proof (weaken [] ctx) as typed. unfold wk_ty in typed. now rewrite ren_ty_id in typed. }
    assert (one : derivable Σ (j_ctx (A :: D))) by now apply reflexivity_context_extend.
    split.
    + apply reflexivity_context_extend. exact (weaken [A] one).
    + intros P P_formed.
      change (derivable Σ (j_ty (P ++ wk_ty 1 A :: A :: D) (cell k g (wk_ty (length P) (wk_ty 2 A))
        (var (length P + 1)) (var (length P + 0))))).
      apply reflexivity_cell_formation.
      * rewrite wk_ty_plus.
        pose proof (weaken (P ++ [wk_ty 1 A;A])) as extension.
        rewrite <- app_assoc, length_app in extension. exact (extension P_formed).
      * replace (wk_ty (length P) (wk_ty 2 A)) with (wk_ty (S (length P+1)) A)
          by (rewrite wk_ty_plus; f_equal; lia).
        apply variable_derivable; [exact P_formed|].
        rewrite nth_error_app2 by lia. now replace (length P + 1 - length P) with 1 by lia.
      * replace (wk_ty (length P) (wk_ty 2 A)) with (wk_ty (S (length P+0)) (wk_ty 1 A))
          by (rewrite !wk_ty_plus; f_equal; lia).
        apply variable_derivable; [exact P_formed|].
        rewrite nth_error_app2 by lia. now replace (length P + 0 - length P) with 0 by lia.
      * apply rename_gap, rename_gap. now apply nullary_template_gap.
Qed.

Definition nullary_template_s H f :=
  rev (face_args H) ++ f :: output H :: rev (inputs H).

Local Lemma nullary_template_s_snoc H k t u f :
  nullary_template_s (with_face H k t u) f = u :: t :: nullary_template_s H f.
Proof.
  unfold nullary_template_s, face_args, with_face. cbn [faces].
  rewrite flat_map_app, rev_app_distr. reflexivity.
Qed.

Local Lemma nullary_slot_lookup left (X : tm) right Z :
  at_ (Z :: rev (left ++ X :: right)) (S (length right)) = X.
Proof.
  rewrite rev_app_distr. cbn [rev]. rewrite <- app_assoc.
  change (at_ (Z :: rev right ++ X :: rev left) (S (length right)) = X).
  unfold at_. cbn [nth]. rewrite app_nth2 by (rewrite length_rev; lia).
  now rewrite length_rev, Nat.sub_diag.
Qed.

Lemma nullary_template_typed_arguments Σ Γ left X right Z fs f :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  derivable Σ (j_ty Γ (ty_of H)) -> derivable Σ (j_tm Γ f (maps [] X)) ->
  derivable Σ (j_args Γ (nullary_template_s H f) (nullary_template_D H)) /\
    (nullary_template_A H)[^ nullary_template_s H f] = ty_of H.
Proof.
  cbn zeta. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - set (Xs := left ++ X :: right). set (H := Hom (Some (Xs,Z)) (length left) []).
    intros formed f_typed. destruct (nullary_template_base Xs Z (length left)) as (D & A).
    destruct (reflexivity_shape_map_base Xs Z (length left)) as (old_D & old_A & old_s).
    destruct (reflexivity_shape_arguments Σ Γ H formed) as (args & result).
    fold H in old_D, old_A, old_s, D, A.
    rewrite old_D, old_s, rev_app_distr in args.
    rewrite old_A, old_s, rev_app_distr in result. cbn [rev] in args, result.
    rewrite D, A. unfold nullary_template_s, H, face_args. cbn [faces flat_map rev app inputs base_of output].
    split.
    + apply arguments_ext_iff. split; [exact args|].
      change (derivable Σ (j_tm Γ f (maps [] (at_ (Z :: rev Xs) (length Xs - length left))))).
      assert (index : length Xs - length left = S (length right)).
      { unfold Xs. rewrite length_app. cbn [length]. lia. }
      rewrite index. unfold Xs. now rewrite nullary_slot_lookup.
    + change ((wk_ty (length [f]) (reflexivity_map_indices (length Xs) 0))[^ [f] ++ Z :: rev Xs] = ty_of H).
      now rewrite reflexivity_substitute_outer.
  - change (Hom _ _ (fs ++ [(k,t,u)])) with (with_face (Hom (Some (left ++ X :: right,Z)) (length left) fs) k t u).
    rewrite !nullary_template_s_snoc, nullary_D_snoc, nullary_A_snoc, reflexivity_type_add_face.
    intros formed f_typed.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base & first & second & _).
    destruct (IH base f_typed) as (args & result).
    set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs) in *.
    set (s := nullary_template_s H f) in *. set (A := nullary_template_A H) in *.
    split.
    + apply arguments_ext_iff. split.
      * apply arguments_ext_iff. now rewrite result.
      * change (derivable Σ (j_tm Γ u ((wk_ty (length [t]) A)[^ [t] ++ s]))).
        now rewrite reflexivity_substitute_outer, result.
    + change (cell k (length left) ((wk_ty (length [u;t]) A)[^ [u;t] ++ s]) t u =
        cell k (length left) (ty_of H) t u).
      now rewrite reflexivity_substitute_outer, result.
Qed.

Definition nullary_template_left H := vs 0 (gap_of H).
Definition nullary_template_right H := vs (S (gap_of H)) (length (inputs H) - S (gap_of H)).
Definition nullary_template_output H :=
  nullary_end_hom (nullary_template_left H) (var (gap_of H)) (nullary_template_right H)
    (var (length (inputs H))) (faces (nullary_template_generic H))
    (var (S (length (inputs H)))).
Definition nullary_template_result H :=
  lower_ty (S (nullary_template_depth H)) (ty_of (nullary_template_output H)).

Local Lemma nullary_vs_split first a b :
  vs first (a + S b) = vs first a ++ var (first + a) :: vs (S (first+a)) b.
Proof. unfold vs. now rewrite seq_app, map_app. Qed.

Lemma nullary_numbered_shape left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  nullary_template_generic H =
  Hom (Some (nullary_template_left H ++ var (length left) :: nullary_template_right H,
    var (length (inputs H)))) (length (nullary_template_left H)) (faces (nullary_template_generic H)).
Proof.
  cbn zeta. set (H := Hom _ _ _). set (G := nullary_template_generic H).
  assert (shape := nullary_numbered_base (left ++ X :: right) Z (length left) fs (nullary_template_offset H)).
  destruct shape as (base & gap).
  change (base_of G = Some (vs 0 (length (inputs H)),var (length (inputs H)))) in base.
  change (gap_of G = length left) in gap.
  assert (inputs_eq : length (inputs H) = length left + S (length right)).
  { unfold H. cbn [inputs base_of]. now rewrite length_app. }
  assert (left_width : length (nullary_template_left H) = length left) by apply vs_length.
  rewrite left_width. unfold nullary_template_left, nullary_template_right.
  change (gap_of H) with (length left).
  replace (length (inputs H) - S (length left)) with (length right) by lia.
  pose proof (nullary_vs_split 0 (length left) (length right)) as split.
  cbn [Nat.add] in split. rewrite <- split, <- inputs_eq.
  destruct G as [b g' fs']. cbn [base_of gap_of faces] in *. now subst.
Qed.

Local Lemma nullary_whisk_template_gen_hom before after f fuel G :
  dim G <= fuel ->
  whisk_hom (fun i s => term (whisk_ fuel (one_plug before after [] f) None (Cel (upto i G) s)))
      (one_plug before after [] f) None G =
  hom_of (whisk (one_plug before after [] f) None (Cel G (var 0))).
Proof.
  intros enough. rewrite nullary_whisk_hom_formula.
  unfold whisk_hom. f_equal. apply map_ext_in.
  intros [i [[k s] t]] inside. apply in_combine_l, in_seq in inside.
  repeat f_equal; unfold whisk; apply whisk_no_post_fuel_stable;
    cbn [hom_of Nat.add]; rewrite upto_dimension; unfold dim in *; lia.
Qed.

Lemma nullary_whisk_as_coherence left X right Z fs f t :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  term (whisk (one_plug (length left) (length right) [] f) None (Cel H t)) =
  coh (nullary_template_A H :: nullary_template_D H) (nullary_template_result H)
    (t :: nullary_template_s H f).
Proof.
  cbn zeta. set (H := Hom _ _ _).
  unfold whisk at 1. cbn [hom_of Nat.add]. rewrite whisk_one_step.
  cbn [term length vs seq map]. rewrite Nat.add_0_r.
  change (gap_of H) with (length left).
  fold (nullary_template_offset H). fold (nullary_template_generic H).
  rewrite nullary_whisk_template_gen_hom by (unfold nullary_template_generic; rewrite numbered_dimension; lia).
  assert (right_width : length (nullary_template_right H) = length right).
  { unfold nullary_template_right, H. rewrite vs_length.
    cbn [inputs base_of gap_of]. rewrite length_app. cbn [length]. lia. }
  assert (left_width : length (nullary_template_left H) = length left) by apply vs_length.
  assert (shape_output :
    hom_of (whisk (one_plug (length left) (length right) [] (var (S (length (inputs H))))) None
        (Cel (nullary_template_generic H) (var 0))) = nullary_template_output H).
  { unfold nullary_template_output, nullary_end_hom.
    rewrite left_width, right_width.
    set (G := nullary_template_generic H).
    pose proof (nullary_numbered_shape left X right Z fs) as shape. cbn zeta in shape. fold H G in shape.
    rewrite left_width in shape. change (gap_of H) with (length left). now rewrite <- shape. }
  rewrite shape_output. unfold gencoh, nullary_template_D, nullary_template_A, nullary_template_result.
  change (var (length left)) with (var (gap_of H)).
  rewrite !app_assoc.
  replace ((repeat star (S (length (inputs H))) ++ [maps [] (var (gap_of H))]) ++
      numbered_types H (nullary_template_generic H)) with (nullary_template_levels H)
      by (unfold nullary_template_levels; now rewrite app_assoc).
  rewrite tel_ctx_app, length_app, nullary_template_levels_length.
  cbn [tel_ctx_from length].
  replace (nullary_template_depth H + 1) with (S (nullary_template_depth H)) by lia.
  f_equal. unfold nullary_template_s.
  rewrite app_nil_r, !rev_app_distr. reflexivity.
Qed.
