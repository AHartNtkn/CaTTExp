(* Scope of simultaneous input whiskering used in morphism components. *)
From CaTTExp.Kernel Require Import Named Scope.
From CaTTExp.Facts Require Import NamedScope ScopeTraversal Substitution WhiskScope.

Definition scoped_plug_arguments n ps :=
  scoped_args n (plug_ob_args ps) /\ scoped_args n (plug_map_args ps).

Local Lemma scoped_argument_list_depth n m xs :
  n <= m -> scoped_args n xs -> scoped_args m xs.
Proof.
  intros le. induction xs as [|x xs IH]; [exact (fun scoped => scoped)|].
  intros [head tail]. split; [|now apply IH].
  assert (same : sub var x = x) by (apply sub_tm_identity; intro i; reflexivity).
  rewrite <- same. eapply substitute_tm_scope; [|exact head].
  cbn [scoped_tm]. lia.
Qed.

Local Lemma scoped_flat_inputs n Xs ps :
  scoped_args n Xs -> scoped_args n (plug_ob_args ps) ->
  scoped_args n (flat_ins Xs ps).
Proof.
  revert Xs. induction ps as [|[[Ws f]|] ps IH]; intros [|X Xs]; try exact (fun _ _ => I).
  - exact (fun args _ => args).
  - intros [_ rest] plugs. cbn [plug_ob_args flat_map] in plugs. cbn [flat_ins].
    unfold scoped_args in *. rewrite scoped_all_app in plugs |- *. intuition.
  - intros [head tail] plugs. split; [exact head|now apply IH].
Qed.

Local Lemma whisk_hom_none_scope n H Xs Z ps up :
  base_of H = Some (Xs, Z) -> scoped_hom n H ->
  scoped_args n (plug_ob_args ps) ->
  (forall i s, scoped_tm n s -> scoped_hom n (upto i H) -> scoped_tm n (up i s)) ->
  scoped_hom n (whisk_hom up ps None H).
Proof.
  intros base hom_scope inputs_scope recur.
  unfold whisk_hom, scoped_hom. cbn [base_of faces base_ty].
  unfold inputs, output. rewrite base.
  split.
  - destruct hom_scope as [base_scope _]. rewrite base in base_scope.
    destruct base_scope as [ins out]. split; [now apply scoped_flat_inputs|exact out].
  - rewrite scoped_all_map. apply scoped_all_iff_Forall, Forall_forall.
    intros [i [[k t] u]] occurs. cbn.
    apply in_combine_r in occurs.
    destruct (scoped_hom_face n H k t u hom_scope occurs) as [left_scope right_scope].
    split; apply recur; try assumption; now apply scoped_upto.
Qed.

Local Lemma scoped_plug_obs o ps D qs finish :
  plug_obs o ps = (D, qs, finish) ->
  finish = o + length D /\ length qs = length ps /\
  levels_scope o D /\ scoped_args finish (plug_ob_args qs).
Proof.
  revert o D qs finish.
  induction ps as [|[[Ws f]|] ps IH]; intros o D qs finish computed; cbn [plug_obs] in computed.
  - injection computed as <- <- <-. cbn [length]; repeat split; try lia. now intros [|i].
  - destruct (plug_obs (o + length Ws) ps) as [[tail rest] next] eqn:tail_eq.
    injection computed as <- <- <-.
    destruct (IH _ _ _ _ tail_eq) as [final [width [levels typed]]].
    refine (conj _ (conj _ (conj _ _))).
    + rewrite length_app, repeat_length. lia.
    + now cbn [length]; rewrite width.
    + apply levels_scope_app; [apply repeat_star_levels|now rewrite repeat_length].
    + cbn [plug_ob_args flat_map]. unfold scoped_args in *.
      apply scoped_all_app. split; [|exact typed].
      apply scoped_variable_list. lia.
  - destruct (plug_obs o ps) as [[tail rest] next] eqn:tail_eq.
    injection computed as <- <- <-.
    destruct (IH _ _ _ _ tail_eq) as [final [width [levels typed]]].
    now repeat split; try assumption; cbn [length]; rewrite width.
Qed.

Local Lemma scoped_plug_maps o i qs D rs finish :
  i + length qs <= o -> scoped_args o (plug_ob_args qs) ->
  plug_maps o i qs = (D, rs, finish) ->
  finish = o + length D /\ length rs = length qs /\
  levels_scope o D /\ scoped_plug_arguments finish rs.
Proof.
  revert o i D rs finish.
  induction qs as [|[[Ws f]|] qs IH]; intros o i D rs finish bound args computed; cbn [plug_maps] in computed.
  - injection computed as <- <- <-. cbn [length]; repeat split; try lia. now intros [|j].
  - destruct (plug_maps (S o) (S i) qs) as [[tail rest] next] eqn:tail_eq.
    injection computed as <- <- <-.
    cbn [plug_ob_args flat_map] in args. unfold scoped_args in args.
    apply scoped_all_app in args as [inputs rest_inputs].
    destruct (IH (S o) (S i) tail rest next ltac:(cbn [length] in bound; lia)
      (scoped_argument_list_depth o (S o) _ ltac:(lia) rest_inputs) tail_eq)
      as [final [width [levels [objects maps_scope]]]].
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + cbn [length]. lia.
    + now cbn [length]; rewrite width.
    + change (levels_scope o ([maps Ws (var i)] ++ tail)).
      apply levels_scope_app.
      * intros [|j] A declared; [|destruct j; discriminate].
        injection declared as <-. rewrite Nat.add_0_r. split; [exact inputs|cbn [scoped_tm]; cbn [length] in bound; lia].
      * cbn [length]. now replace (o+1) with (S o) by lia.
    + cbn [plug_ob_args flat_map]. unfold scoped_args in *.
      apply scoped_all_app. split; [|exact objects].
      apply (scoped_argument_list_depth o); [lia|exact inputs].
    + split; [cbn [scoped_tm]; lia|exact maps_scope].
  - destruct (plug_maps o (S i) qs) as [[tail rest] next] eqn:tail_eq.
    injection computed as <- <- <-.
    destruct (IH o (S i) tail rest next ltac:(cbn [length] in bound; lia) args tail_eq)
      as [final [width [levels [objects maps_scope]]]].
    now repeat split; try assumption; cbn [length]; rewrite width.
Qed.

Local Lemma no_post_whisk_step fuel H t ps D1 qs o1 D3 rs o3 :
  trivial ps None = false ->
  plug_obs (S (length (inputs H))) ps = (D1, qs, o1) ->
  plug_maps o1 0 qs = (D3, rs, o3) ->
  whisk_ (S fuel) ps None (Cel H t) =
  let G := numbered_hom H o3 in
  Cel (whisk_hom (fun i s => term (whisk_ fuel ps None (Cel (upto i H) s))) ps None H)
    (gencoh (repeat star (S (length (inputs H))) ++ D1 ++ D3 ++ numbered_types H G ++ [ty_of G])
      (ty_of (whisk_hom (fun i s => term (whisk_ fuel rs None (Cel (upto i G) s))) rs None G))
      (inputs H ++ [output H] ++ plug_ob_args ps ++ plug_map_args ps ++ face_args H ++ [t])).
Proof.
  intros nontrivial objects maps. cbn [whisk_ hom_of term].
  now rewrite nontrivial, objects, maps; cbn [app].
Qed.

Lemma whisk_no_post_scope fuel n H t Xs Z ps :
  base_of H = Some (Xs, Z) -> length ps <= length Xs ->
  scoped_hom n H -> scoped_tm n t -> scoped_plug_arguments n ps ->
  let result := whisk_ fuel ps None (Cel H t) in
  scoped_hom n (hom_of result) /\ scoped_tm n (term result).
Proof.
  revert n H t Xs Z ps. induction fuel as [|fuel IH];
    intros n H t Xs Z ps shape width H_scope t_scope [plug_ins plug_terms].
  - cbn [whisk_]. now destruct (trivial ps None).
  - destruct (trivial ps None) eqn:nontrivial.
    { cbn [whisk_]. now rewrite nontrivial. }
    set (k := length (inputs H)).
    assert (input_width : k = length Xs) by (unfold k, inputs; now rewrite shape).
    destruct (plug_obs (S k) ps) as [[D1 qs] o1] eqn:objects.
    destruct (plug_maps o1 0 qs) as [[D3 rs] o3] eqn:maps.
    rewrite (no_post_whisk_step _ _ _ _ _ _ _ _ _ _ nontrivial objects maps).
    fold k.
    destruct (scoped_plug_obs _ _ _ _ _ objects) as [input_end [qs_count [D1_scope qs_scope]]].
    assert (qs_bound : length qs <= o1) by lia.
    destruct (scoped_plug_maps o1 0 qs _ _ _ qs_bound qs_scope maps)
      as [map_end [rs_count [D3_scope [rs_inputs rs_terms]]]].
    cbn [hom_of term]. split.
    + eapply whisk_hom_none_scope; try eassumption.
      intros i s face prefix.
      exact (Logic.proj2 (IH n (upto i H) s Xs Z ps shape width prefix face
        (conj plug_ins plug_terms))).
    + set (G := numbered_hom H o3).
      assert (G_shape : base_of G = Some (vs 0 k, var k)).
      { change (base_of (generic 0 H) = Some (vs 0 k, var k)).
        unfold generic, k. cbn [base_of]. now rewrite shape. }
      assert (gen_base_scope : scoped_ty o3 (base_ty (base_of (generic 0 H)))).
      { change (scoped_ty o3 (base_ty (base_of G))). rewrite G_shape.
        split; [apply scoped_variable_list; lia|cbn [scoped_tm]; lia]. }
      pose proof (numbered_scope H o3 gen_base_scope) as G_scope.
      apply gencoh_scope.
      * apply levels_scope_app; [apply repeat_star_levels|].
        rewrite repeat_length, Nat.add_0_l. apply levels_scope_app; [exact D1_scope|].
        rewrite <- input_end. apply levels_scope_app; [exact D3_scope|].
        rewrite <- map_end. apply levels_scope_app; [now apply numbered_types_scope|].
        rewrite numbered_types_length. intros [|i] A declared; [|destruct i; discriminate].
        injection declared as <-. rewrite Nat.add_0_r. now apply ty_of_scope.
      * rewrite !length_app, repeat_length, numbered_types_length. cbn [length].
        set (depth := S k + (length D1 + (length D3 + (2 * dim H + 1)))).
        assert (G_depth : scoped_hom depth G).
        { apply (scoped_hom_weaken_depth (o3 + 2 * dim H)); [unfold depth; lia|exact G_scope]. }
        assert (plug_depth : scoped_plug_arguments depth rs).
        { split; apply (scoped_argument_list_depth o3); try assumption; unfold depth; lia. }
        assert (rs_bound : length rs <= length (vs 0 k)) by (rewrite vs_length; lia).
        apply ty_of_scope. eapply whisk_hom_none_scope; [exact G_shape|exact G_depth|exact (Logic.proj1 plug_depth)|].
        intros i s face prefix.
        exact (Logic.proj2 (IH depth (upto i G) s (vs 0 k) (var k) rs G_shape rs_bound
          prefix face plug_depth)).
      * assert (original : scoped_args n (inputs H ++ [output H] ++ face_args H)).
        { pose proof (scoped_shape_arguments n H H_scope) as args.
          unfold shape_args in args. rewrite shape, <- app_assoc in args. unfold inputs, output. now rewrite shape. }
        unfold scoped_args in *. apply scoped_all_app in original as [old_inputs old_rest].
        apply scoped_all_app in old_rest as [out faces].
        rewrite !scoped_all_app. cbn [scoped_all] in out |- *. tauto.
Qed.
