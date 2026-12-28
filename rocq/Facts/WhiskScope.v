(* A single inserted multimap, including an arrow endpoint. *)
From CaTTExp.Kernel Require Import Named Scope.
From CaTTExp.Facts Require Import NamedScope ScopeTraversal.
Import ListNotations.

Local Definition one_plug before after Ws f : plugs :=
  repeat None before ++ Some (Ws,f) :: repeat None after.

Local Lemma plug_obs_none o count :
  plug_obs o (repeat None count) = ([],repeat None count,o).
Proof. induction count; cbn [repeat plug_obs]; [reflexivity|now rewrite IHcount]. Qed.

Local Lemma plug_maps_none o i count :
  plug_maps o i (repeat None count) = ([],repeat None count,o).
Proof.
  revert i. induction count; intro i; cbn [repeat plug_maps]; [reflexivity|now rewrite IHcount].
Qed.

Local Lemma plug_obs_one o before after Ws f :
  plug_obs o (one_plug before after Ws f) =
  (repeat star (length Ws), one_plug before after (vs o (length Ws)) (var 0), o + length Ws).
Proof.
  unfold one_plug. induction before; cbn [repeat app plug_obs].
  - now rewrite plug_obs_none, app_nil_r.
  - now rewrite IHbefore.
Qed.

Local Lemma plug_maps_one o i before after Ws f :
  plug_maps o i (one_plug before after Ws f) =
  ([maps Ws (var (i + before))], one_plug before after Ws (var o), S o).
Proof.
  unfold one_plug. revert i. induction before; intro i; cbn [repeat app plug_maps].
  - now rewrite plug_maps_none, Nat.add_0_r.
  - rewrite IHbefore. now replace (S i + before) with (i + S before) by lia.
Qed.

Local Lemma one_plug_not_trivial before after Ws f :
  trivial (one_plug before after Ws f) None = false.
Proof.
  unfold trivial, one_plug. rewrite forallb_app. cbn [forallb].
  now rewrite andb_false_r.
Qed.

Local Lemma flat_map_repeat_empty {A B} (f : A -> list B) x count :
  f x = [] -> flat_map f (repeat x count) = [].
Proof. intros empty. induction count; cbn [repeat flat_map]; [reflexivity|now rewrite empty, IHcount]. Qed.

Local Lemma one_plug_ob_arguments before after Ws f :
  plug_ob_args (one_plug before after Ws f) = Ws.
Proof.
  unfold plug_ob_args, one_plug. rewrite flat_map_app. cbn [flat_map].
  now rewrite !flat_map_repeat_empty, app_nil_r.
Qed.

Local Lemma one_plug_map_arguments before after Ws f :
  plug_map_args (one_plug before after Ws f) = [f].
Proof.
  unfold plug_map_args, one_plug. rewrite flat_map_app. cbn [flat_map].
  now rewrite !flat_map_repeat_empty.
Qed.

Local Lemma flat_ins_none Xs count :
  flat_ins Xs (repeat None count) = Xs.
Proof.
  revert Xs. induction count; intros [|X Xs]; cbn [repeat flat_ins]; [reflexivity..|now rewrite IHcount].
Qed.

Local Lemma flat_ins_one left X right Ws f after :
  flat_ins (left ++ X :: right) (one_plug (length left) after Ws f) = left ++ Ws ++ right.
Proof.
  unfold one_plug. induction left as [|Y left IH]; cbn [app length repeat flat_ins].
  - now rewrite flat_ins_none.
  - now rewrite IH.
Qed.

Local Lemma scoped_all_firstn {A} (P : A -> Prop) i xs :
  scoped_all P xs -> scoped_all P (firstn i xs).
Proof.
  revert xs. induction i; intros [|x xs] scoped; cbn [firstn scoped_all]; try exact I.
  destruct scoped as [head tail]. now split; [exact head|apply IHi].
Qed.

Lemma scoped_upto n i H : scoped_hom n H -> scoped_hom n (upto i H).
Proof. intros [base faces]. split; [exact base|now apply scoped_all_firstn]. Qed.

Lemma scoped_hom_face n H k t u :
  scoped_hom n H -> In (k,t,u) (faces H) -> scoped_tm n t /\ scoped_tm n u.
Proof.
  intros [_ typed] inside. apply scoped_all_iff_Forall in typed.
  rewrite Forall_forall in typed. exact (typed _ inside).
Qed.

Local Lemma scoped_whisk_hom_one n left X right Z H Ws f after up :
  base_of H = Some (left ++ X :: right,Z) -> scoped_hom n H -> scoped_args n Ws ->
  (forall i s, scoped_tm n s -> scoped_hom n (upto i H) -> scoped_tm n (up i s)) ->
  scoped_hom n (whisk_hom up (one_plug (length left) after Ws f) None H).
Proof.
  intros shape hom_scope sources up_scope. unfold scoped_hom, whisk_hom.
  cbn [base_of faces base_ty]. unfold inputs, output. rewrite shape, flat_ins_one.
  split.
  - destruct hom_scope as [base _]. rewrite shape in base. cbn [scoped_ty base_ty] in base.
    destruct base as [ins output_scope]. apply scoped_all_app in ins as [left_scope all].
    destruct all as [_ right_scope]. split; [|exact output_scope].
    apply scoped_all_app. split; [exact left_scope|].
    apply scoped_all_app. now split.
  - rewrite scoped_all_map. apply scoped_all_iff_Forall, Forall_forall.
    intros [i [[k t] u]] occurs. cbn.
    apply in_combine_r in occurs. destruct (scoped_hom_face n H k t u hom_scope occurs) as [left_scope right_scope].
    split; apply up_scope; try assumption; now apply scoped_upto.
Qed.

Lemma vs_length first count : length (vs first count) = count.
Proof. unfold vs. now rewrite length_map, length_seq. Qed.

Definition numbered_hom H offset :=
  let G := generic 0 H in
  Hom (base_of G) (gap_of G)
    (map (fun p => (fst (fst (snd p)), var (offset + 2 * fst p), var (offset + 2 * fst p + 1)))
      (combine (seq 0 (dim H)) (faces H))).

Definition numbered_types H G :=
  flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H)).

Lemma numbered_dimension H offset : dim (numbered_hom H offset) = dim H.
Proof.
  unfold dim at 1. cbn [numbered_hom faces].
  now rewrite length_map, length_combine, length_seq, Nat.min_id.
Qed.

Lemma numbered_prefix_scope H offset i :
  scoped_ty offset (base_ty (base_of (generic 0 H))) ->
  scoped_hom (offset + 2*i) (upto i (numbered_hom H offset)).
Proof.
  intros base. split.
  - eapply scoped_ty_weaken_depth; [|exact base]. lia.
  - cbn [upto numbered_hom faces]. rewrite firstn_map, scoped_all_map.
    apply scoped_all_iff_Forall, Forall_forall.
    intros [j [[k t] u]] inside. apply numbered_prefix_bound in inside.
    cbn [fst snd scoped_tm]. lia.
Qed.

Lemma numbered_scope H offset :
  scoped_ty offset (base_ty (base_of (generic 0 H))) ->
  scoped_hom (offset + 2*dim H) (numbered_hom H offset).
Proof.
  intros base. pose proof (numbered_prefix_scope H offset (dim H) base) as scoped.
  assert (whole : upto (dim H) (numbered_hom H offset) = numbered_hom H offset).
  { unfold upto. destruct (numbered_hom H offset) as [b g fs] eqn:shape. cbn [base_of gap_of faces].
    f_equal. apply firstn_all2. change (dim (Hom b g fs) <= dim H).
    now rewrite <- shape, numbered_dimension. }
  now rewrite whole in scoped.
Qed.

Lemma numbered_types_scope H offset :
  scoped_ty offset (base_ty (base_of (generic 0 H))) ->
  levels_scope offset (numbered_types H (numbered_hom H offset)).
Proof.
  intros base. unfold numbered_types.
  assert (levels : forall first count,
    levels_scope (offset + 2*first)
      (flat_map (fun i => [ty_of (upto i (numbered_hom H offset));
                          ty_of (upto i (numbered_hom H offset))]) (seq first count))).
  { intros first count. revert first. induction count as [|count IH]; intro first; [now intros [|i]|].
    cbn [seq flat_map]. apply levels_scope_app.
    - apply scoped_pair_levels, ty_of_scope, numbered_prefix_scope. exact base.
    - cbn [length]. replace (offset + 2*first + 2) with (offset + 2*S first) by lia.
      apply IH. }
  replace offset with (offset + 2*0) at 1 by lia. apply levels.
Qed.

Local Lemma whisk_one_step fuel H t before after Ws f :
  whisk_ (S fuel) (one_plug before after Ws f) None (Cel H t) =
  let k := length (inputs H) in
  let o := S k in let offset := S (o + length Ws) in
  let qs := one_plug before after (vs o (length Ws)) (var (o + length Ws)) in
  let G := numbered_hom H offset in
  Cel (whisk_hom (fun i s => term
        (whisk_ fuel (one_plug before after Ws f) None (Cel (upto i H) s)))
       (one_plug before after Ws f) None H)
    (gencoh (repeat star (o + length Ws) ++ [maps (vs o (length Ws)) (var before)] ++
       numbered_types H G ++ [ty_of G])
     (ty_of (whisk_hom
       (fun i s => term (whisk_ fuel qs None (Cel (upto i G) s))) qs None G))
     (inputs H ++ [output H] ++ Ws ++ [f] ++ face_args H ++ [t])).
Proof.
  cbn [whisk_ hom_of term]. rewrite !one_plug_not_trivial.
  cbn [dim]. rewrite plug_obs_one, plug_maps_one.
  rewrite one_plug_ob_arguments, one_plug_map_arguments.
  rewrite repeat_app, <- !app_assoc. reflexivity.
Qed.

Lemma numbered_types_length H G :
  length (numbered_types H G) = 2 * dim H.
Proof. unfold numbered_types. now rewrite pair_levels_length, length_seq. Qed.

Local Lemma vs_split first before after :
  vs first (before + S after) =
  vs first before ++ var (first + before) :: vs (S (first + before)) after.
Proof. unfold vs. now rewrite seq_app, map_app. Qed.

Local Lemma whisk_one_scope fuel n H t left X right Z Ws f after :
  base_of H = Some (left ++ X :: right,Z) -> scoped_hom n H ->
  scoped_tm n t -> scoped_args n Ws -> scoped_tm n f ->
  let result := whisk_ fuel (one_plug (length left) after Ws f) None (Cel H t) in
  scoped_hom n (hom_of result) /\ scoped_tm n (term result).
Proof.
  revert n H t left X right Z Ws f after.
  induction fuel as [|fuel IH]; intros n H t left X right Z Ws f after shape hom_scope term_scope sources wf.
  - cbn [whisk_]. now rewrite one_plug_not_trivial.
  - rewrite whisk_one_step. cbn [hom_of term].
    split.
    + apply (scoped_whisk_hom_one n left X right Z H Ws f after); try assumption.
      intros i s face prefix.
      exact (Logic.proj2 (IH n (upto i H) s left X right Z Ws f after shape prefix face sources wf)).
    + set (k := length (inputs H)).
      assert (width : k = length left + S (length right)).
      { unfold k, inputs. rewrite shape, length_app. reflexivity. }
      set (o := S k).
      set (offset := S (o + length Ws)).
      set (G := numbered_hom H offset).
      set (Qs := one_plug (length left) after (vs o (length Ws)) (var (o + length Ws))).
      assert (generic_base : base_of (generic 0 H) = Some (vs 0 k,var k)).
      { unfold generic. cbn [base_of]. now rewrite shape. }
      assert (gen_base_scope : scoped_ty offset (base_ty (base_of (generic 0 H)))).
      { rewrite generic_base. cbn [base_ty scoped_ty scoped_tm].
        split; [apply scoped_variable_list|]; unfold offset, o; lia. }
      assert (G_scope : scoped_hom (offset + 2*dim H) G) by now apply numbered_scope.
      apply gencoh_scope.
      * apply levels_scope_app; [apply repeat_star_levels|].
        rewrite repeat_length, Nat.add_0_l. apply levels_scope_app.
        -- intros [|i] B declared; [|destruct i; discriminate].
           injection declared as <-. rewrite Nat.add_0_r. cbn [scoped_ty scoped_tm].
           split; [apply scoped_variable_list; lia|]. unfold o. lia.
        -- cbn [length]. replace (o + length Ws + 1) with offset by (unfold offset; lia).
           apply levels_scope_app; [now apply numbered_types_scope|].
           rewrite numbered_types_length. intros [|i] B declared; [|destruct i; discriminate].
           injection declared as <-. rewrite Nat.add_0_r. now apply ty_of_scope.
      * rewrite !length_app, repeat_length, numbered_types_length. cbn [length].
        set (depth := o + length Ws + (1 + (2 * dim H + 1))).
        assert (G_depth : scoped_hom depth G).
        { apply (scoped_hom_weaken_depth (offset + 2*dim H)); [unfold offset, depth; lia|exact G_scope]. }
        assert (vars_depth : scoped_args depth (vs o (length Ws))) by (apply scoped_variable_list; unfold depth; lia).
        assert (at_depth : scoped_tm depth (var (o + length Ws))) by (cbn [scoped_tm]; unfold depth; lia).
        set (before := vs 0 (length left)).
        set (middle := var (length left)).
        set (suffix := vs (S (length left)) (length right)).
        assert (split_G : base_of G = Some (before ++ middle :: suffix,var k)).
        { change (base_of (generic 0 H) = Some (before ++ middle :: suffix,var k)).
          rewrite generic_base. replace k with (length left + S (length right)) at 1 by (symmetry; exact width).
          unfold before, middle, suffix. now rewrite vs_split. }
        assert (Qs_form : Qs = one_plug (length before) after (vs o (length Ws)) (var (o + length Ws))).
        { unfold Qs, before. now rewrite vs_length. }
        apply ty_of_scope. rewrite Qs_form.
        apply (scoped_whisk_hom_one depth before middle suffix (var k) G (vs o (length Ws))
          (var (o + length Ws)) after); try assumption.
        intros i s face prefix.
        exact (Logic.proj2 (IH depth (upto i G) s before middle suffix (var k) (vs o (length Ws))
          (var (o + length Ws)) after split_G prefix face vars_depth at_depth)).
      * assert (original : scoped_args n (inputs H ++ [output H] ++ face_args H)).
        { pose proof (scoped_shape_arguments n H hom_scope) as args.
          unfold shape_args in args. rewrite shape, <- app_assoc in args. unfold inputs, output. now rewrite shape. }
        unfold scoped_args in *. apply scoped_all_app in original as [old_inputs old_rest].
        apply scoped_all_app in old_rest as [output_scope faces_scope].
        rewrite !scoped_all_app. cbn [scoped_all] in output_scope |- *. tauto.
Qed.

Lemma whisk_insert_scope n H t left X right Z Ws f after :
  base_of H = Some (left ++ X :: right,Z) -> scoped_hom n H ->
  scoped_tm n t -> scoped_args n Ws -> scoped_tm n f ->
  let result := whisk (repeat None (length left) ++ Some (Ws,f) :: repeat None after) None (Cel H t) in
  scoped_hom n (hom_of result) /\ scoped_tm n (term result).
Proof. exact (whisk_one_scope (2 + dim H) n H t left X right Z Ws f after). Qed.

Lemma map_cel_hom_scope n Xs Z f :
  scoped_args n Xs -> scoped_tm n Z -> scoped_hom n (hom_of (map_cel Xs Z f)).
Proof. intros ins out. exact (conj (conj ins out) I). Qed.

Lemma at_end_scope n I Xs X Ys A H t (b : bool) :
  I_at I = length Xs -> base_of H = Some (Xs ++ X :: Ys,A) ->
  scoped_hom n H -> scoped_tm n t -> scoped_tm n (if b then I_1 I else I_0 I) ->
  scoped_tm n (term (at_end I b (Cel H t))).
Proof.
  intros slot shape hom_scope cell_scope endpoint_scope. unfold at_end.
  cbn [hom_of]. rewrite slot.
  exact (Logic.proj2 (whisk_one_scope (2 + dim H) n H t Xs X Ys A []
    (if b then I_1 I else I_0 I) (length (inputs H) - S (length Xs))
    shape hom_scope cell_scope Logic.I endpoint_scope)).
Qed.

Lemma arrow_endpoint_scope n Xs Ys A H t b :
  base_of H = Some (Xs ++ I_ :: Ys,A) ->
  scoped_hom n H -> scoped_tm n t ->
  scoped_tm n (term (at_end (the_I (length Xs)) b (Cel H t))).
Proof.
  intros shape hom_scope scope.
  apply (at_end_scope n (the_I (length Xs)) Xs I_ Ys A H t b eq_refl shape hom_scope scope).
  destruct b; cbn [the_I I_0 I_1 Iend arrow_sg scoped_tm scoped_sg scoped_bindings total entry_size scoped_entry
    scoped_ty scoped_all length Nat.add]; repeat split; lia.
Qed.

Lemma end_hom_scope n I Xs X Ys A H (b : bool) :
  I_at I = length Xs -> base_of H = Some (Xs ++ X :: Ys,A) ->
  scoped_hom n H -> scoped_tm n (if b then I_1 I else I_0 I) ->
  scoped_hom n (end_hom I b H).
Proof.
  intros slot shape hom_scope endpoint_scope. unfold end_hom, at_end.
  cbn [hom_of]. rewrite slot.
  set (f := if b then I_1 I else I_0 I).
  set (after := length (inputs H) - S (length Xs)).
  assert (same : hom_of (whisk_ (2 + dim H) (one_plug (length Xs) after [] f) None (Cel H (var 0))) =
    hom_of (whisk_ (2 + dim H) (one_plug (length Xs) after [] f) None (Cel H f))).
  { replace (2 + dim H) with (S (S (dim H))) by lia.
    now rewrite !whisk_one_step. }
  change (scoped_hom n
    (hom_of (whisk_ (2 + dim H) (one_plug (length Xs) after [] f) None (Cel H (var 0))))).
  rewrite same.
  exact (Logic.proj1 (whisk_one_scope (2 + dim H) n H f Xs X Ys A [] f after
    shape hom_scope endpoint_scope Logic.I endpoint_scope)).
Qed.

Lemma end_hom_dimension I b H : dim (end_hom I b H) = dim H.
Proof.
  unfold end_hom, at_end, whisk. cbn [hom_of].
  change (dim (hom_of (whisk_ (S (S (dim H)))
    (one_plug (I_at I) (length (inputs H) - S (I_at I)) [] (if b then I_1 I else I_0 I)) None
    (Cel H (var 0)))) = dim H).
  rewrite whisk_one_step. unfold dim at 1. cbn [hom_of whisk_hom faces].
  now rewrite length_map, length_combine, length_seq, Nat.min_id.
Qed.
