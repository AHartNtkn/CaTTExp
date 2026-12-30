(* Ranks of hom boundaries and their postcomposites. The estimates concern
   the raw terms the named builders produce, including malformed inputs. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions.

Local Lemma sum_sizes_upper {X : Type} (size : X -> nat) n xs :
  Forall (fun x => size x <= n) xs -> sum_sizes size xs <= length xs * n.
Proof.
  induction 1 as [|x xs lower _ IH]; [reflexivity|].
  change (size x + sum_sizes size xs <= n + length xs * n). lia.
Qed.

Local Lemma sum_sizes_repeat {X : Type} (size : X -> nat) x n :
  sum_sizes size (repeat x n) = n * size x.
Proof. induction n; [reflexivity|]. change (size x + sum_sizes size (repeat x n) = size x + n * size x). now rewrite IHn. Qed.

Definition face_ranks cost (f : kind * tm * tm) : nat :=
  let '(_, s, t) := f in term_rank cost s + term_rank cost t.

Definition hom_parts_rank cost n H : Prop :=
  Forall (fun t => term_rank cost t <= n) (inputs H) /\ term_rank cost (output H) <= n /\
  Forall (fun '(_, s, t) => term_rank cost s <= n /\ term_rank cost t <= n) (faces H).

Lemma hom_parts_rank_monotone cost a b H :
  a <= b -> hom_parts_rank cost a H -> hom_parts_rank cost b H.
Proof.
  intros below (ins & out & fs). repeat split; [|lia|].
  - eapply Forall_impl; [|exact ins]. intros t lower. cbn beta in lower. lia.
  - eapply Forall_impl; [|exact fs]. intros [[k s] t]. cbn beta. intros [L R]. split; lia.
Qed.

Lemma view_parts_rank cost A : hom_parts_rank cost (type_rank cost A) (view A).
Proof.
  induction A as [|Xs Z|k g A IH t u].
  - repeat split; constructor.
  - repeat split; cbn [view inputs output base_of faces type_rank].
    + apply Forall_forall. intros X inside.
      pose proof (member_size_le_sum (term_rank cost) X Xs inside). lia.
    + lia.
    + constructor.
  - assert (super : type_rank cost A <= type_rank cost (cell k g A t u)) by (cbn [type_rank]; lia).
    destruct (hom_parts_rank_monotone cost _ _ _ super IH) as (ins & out & fs).
    repeat split; [exact ins|exact out|].
    cbn [view faces]. apply Forall_app. split; [exact fs|].
    apply Forall_cons; [|constructor]. cbn [type_rank]; split; lia.
Qed.

Lemma view_geometry_rank A : type_geometry A = 1 + length (inputs (view A)) + dim (view A).
Proof.
  induction A as [|Xs Z|k g A IH t u]; [reflexivity|cbn [type_geometry view]; unfold dim; cbn [faces inputs base_of length]; lia|].
  change (1 + type_geometry A = 1 + length (inputs (view A)) +
    length (faces (view A) ++ [(k,t,u)])).
  unfold dim in IH. rewrite length_app. cbn [length]. lia.
Qed.

Local Lemma upto_parts_rank cost n H i : hom_parts_rank cost n H -> hom_parts_rank cost n (upto i H).
Proof.
  intros (ins & out & fs). repeat split; [exact ins|exact out|].
  cbn [upto faces]. revert i. induction fs; intros [|i]; try constructor; auto.
Qed.

Local Lemma upto_arity H i : length (inputs (upto i H)) = length (inputs H).
Proof. reflexivity. Qed.

Local Lemma upto_dim H i : dim (upto i H) <= dim H.
Proof. unfold dim, upto; cbn [faces]. rewrite length_firstn. lia. Qed.

Local Lemma fold_face_rank cost g fs A :
  type_rank cost (fold_left (fun B '(k, s, t) => cell k g B s t) fs A) =
  type_rank cost A + length fs + sum_sizes (face_ranks cost) fs.
Proof.
  revert A. induction fs as [|[[k s] t] fs IH]; intros A.
  - change (type_rank cost A = type_rank cost A + 0 + 0). lia.
  - cbn [fold_left]. rewrite IH. change (1 + type_rank cost A + term_rank cost s + term_rank cost t +
      length fs + sum_sizes (face_ranks cost) fs =
      type_rank cost A + S (length fs) + (term_rank cost s + term_rank cost t + sum_sizes (face_ranks cost) fs)). lia.
Qed.

Local Lemma face_list_ranks cost n fs :
  Forall (fun '(_, s, t) => term_rank cost s <= n /\ term_rank cost t <= n) fs ->
  sum_sizes (face_ranks cost) fs <= length fs * (2*n).
Proof.
  intros each. apply sum_sizes_upper. eapply Forall_impl; [|exact each].
  intros [[k s] t] [L R]. cbn [face_ranks]. lia.
Qed.

Lemma hom_type_rank_bound cost g n H :
  1 <= n -> length (inputs H) <= g -> dim H <= g -> hom_parts_rank cost n H ->
  type_rank cost (ty_of H) <= (3*g + 2) * n + g.
Proof.
  intros positive arity degree (ins & out & fs).
  unfold ty_of. rewrite fold_face_rank. fold (dim H).
  pose proof (face_list_ranks cost n _ fs) as boundary. fold (dim H) in boundary.
  assert (base : type_rank cost (base_ty (base_of H)) <= (g+2)*n).
  { unfold inputs, output in *. destruct (base_of H) as [[Xs Z]|]; cbn [base_ty type_rank] in *; [|nia].
    pose proof (sum_sizes_upper _ _ _ ins). nia. }
  nia.
Qed.

Local Lemma telescope_context_rank cost i D acc :
  context_rank cost (tel_ctx_from i D acc) <= context_rank cost D + context_rank cost acc.
Proof.
  revert i acc. induction D as [|A D IH]; intros i acc; [reflexivity|].
  cbn [tel_ctx_from]. eapply Nat.le_trans; [apply IH|].
  change (context_rank cost D + (S (type_rank cost (lower_ty i A)) + context_rank cost acc) <=
    (S (type_rank cost A) + context_rank cost D) + context_rank cost acc).
  pose proof (@syntax_costs_scale cost 1 (Nat.le_refl 1) (nat -> nat)
    (fun f j => var (f j)) up_ren (fun _ _ _ _ => Nat.le_refl 1)) as (lower & _).
  pose proof (lower A (fun j => i - 1 - j) (fun _ => Nat.le_refl 1)) as h.
  rewrite Nat.mul_1_r in h. change (type_rank cost (lower_ty i A) <= type_rank cost A) in h. lia.
Qed.

Lemma gencoh_term_rank_bound cost D A args :
  term_rank cost (gencoh D A args) <= 3 + context_rank cost D + type_rank cost A + arguments_rank cost args.
Proof.
  unfold gencoh. change (3 + context_rank cost (tel_ctx D) + type_rank cost (lower_ty (length D) A) +
    arguments_rank cost (rev args) <= 3 + context_rank cost D + type_rank cost A + arguments_rank cost args).
  assert (rev_eq : forall xs, arguments_rank cost (rev xs) = arguments_rank cost xs).
  { induction xs as [|x xs IH]; [reflexivity|]. unfold arguments_rank in *. cbn [rev]. rewrite sum_sizes_app, IH.
    change (sum_sizes (term_rank cost) xs + (term_rank cost x + 0) = term_rank cost x + sum_sizes (term_rank cost) xs). lia. }
  rewrite rev_eq. unfold tel_ctx. pose proof (telescope_context_rank cost 0 D []) as ctx.
  change (context_rank cost (tel_ctx_from 0 D []) <= context_rank cost D + 0) in ctx.
  pose proof (@syntax_costs_scale cost 1 (Nat.le_refl 1) (nat -> nat)
    (fun f j => var (f j)) up_ren (fun _ _ _ _ => Nat.le_refl 1)) as (at_ty & _).
  pose proof (at_ty A (fun j => length D - 1 - j) (fun _ => Nat.le_refl 1)) as h.
  rewrite Nat.mul_1_r in h. change (type_rank cost (lower_ty (length D) A) <= type_rank cost A) in h. lia.
Qed.

Local Lemma numbered_terms_rank cost offset n : Forall (fun t => term_rank cost t <= 1) (vs offset n).
Proof. unfold vs. rewrite Forall_map. apply Forall_forall. now intros. Qed.

Local Lemma numbered_terms_length offset n : length (vs offset n) = n.
Proof. unfold vs. now rewrite length_map, length_seq. Qed.

(* These are the names allotted by the no-plug, one-post-map branch. *)
Local Definition post_numbered_hom H : hom :=
  let offset := S (S (length (inputs H)) + 1) in
  let G := generic 0 H in
  Hom (base_of G) (gap_of G)
    (map (fun p => (fst (fst (snd p)), var (offset + 2 * fst p), var (offset + 2 * fst p + 1)))
       (combine (seq 0 (dim H)) (faces H))).

Local Lemma post_numbered_hom_shape cost H :
  length (inputs (post_numbered_hom H)) = length (inputs H) /\
  dim (post_numbered_hom H) = dim H /\ hom_parts_rank cost 1 (post_numbered_hom H).
Proof.
  unfold post_numbered_hom, hom_parts_rank, inputs, output. cbn [base_of faces generic].
  assert (dimension : dim H = length (faces H)) by reflexivity.
  repeat split.
  - destruct (base_of H) as [[Xs Z]|] eqn:shape; cbn [fst].
    + rewrite numbered_terms_length. unfold inputs. now rewrite shape.
    + reflexivity.
  - unfold dim at 1. cbn [faces]. rewrite length_map, length_combine, length_seq, <- dimension. apply Nat.min_id.
  - destruct (base_of H) as [[Xs Z]|]; cbn [fst]; [apply numbered_terms_rank|constructor].
  - destruct (base_of H) as [[Xs Z]|]; reflexivity.
  - rewrite Forall_map. apply Forall_forall. intros p _; cbn [fst snd term_rank]; now split.
Qed.

Local Definition post_at n B p H : hom :=
  let q := Some (Post [] [] B p) in
  whisk_hom (fun i s => term (whisk_ n [] q (Cel (upto i H) s))) [] q H.

Local Definition post_numbered_context H : list ty :=
  let k := length (inputs H) in let G := post_numbered_hom H in
  repeat star (S k) ++ [star; maps [var k] (var (S k))] ++
    flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H)) ++ [ty_of G].

Local Lemma post_step_ordinary n H t B p : faces H <> [] ->
  whisk_ (S n) [] (Some (Post [] [] B p)) (Cel H t) =
  let k := length (inputs H) in
  Cel (post_at n B p H)
    (gencoh (post_numbered_context H)
      (ty_of (post_at n (var (S k)) (var (S k + 1)) (post_numbered_hom H)))
      (inputs H ++ [output H; B; p] ++ face_args H ++ [t])).
Proof.
  intro nonempty. destruct (faces H) eqn:nonempty_faces; [contradiction|].
  unfold post_at, post_numbered_context, post_numbered_hom.
  cbn [whisk_ hom_of term trivial forallb plug_obs plug_maps left_ins right_ins new_out post_map
    plug_ob_args plug_map_args length repeat app vs seq map].
  rewrite nonempty_faces.
  cbn [plug_obs plug_maps left_ins right_ins new_out post_map length repeat app vs seq map].
  rewrite ?Nat.add_0_r. reflexivity.
Qed.

Local Lemma post_step_zero n H t B p : faces H = [] ->
  whisk_ (S n) [] (Some (Post [] [] B p)) (Cel H t) =
  whisk_ n [Some (inputs H, t)] None (map_cel [output H] B p).
Proof.
  intro empty. cbn [whisk_ hom_of term trivial forallb]. rewrite empty. reflexivity.
Qed.

Local Lemma unary_precompose_step n Xs Y B t p :
  whisk_ (S n) [Some (Xs, t)] None (map_cel [Y] B p) =
  Cel (Hom (Some (Xs, B)) 0 [])
    (gencoh ([star; star] ++ repeat star (length Xs) ++ [maps (vs 2 (length Xs)) (var 0); maps [var 0] (var 1)])
      (maps (vs 2 (length Xs)) (var 1)) ([Y; B] ++ Xs ++ [t; p])).
Proof.
  cbv beta iota zeta delta [whisk_ trivial forallb andb map_cel hom_of term plug_obs plug_maps faces dim
    inputs output base_of generic left_ins right_ins new_out post_map flat_ins face_args plug_ob_args
    plug_map_args flat_map seq rev length app whisk_hom ty_of base_ty fold_left combine fst snd repeat
    gap_of base_of map vs].
  fold (@app tm) (@app ty). rewrite ?app_nil_r. reflexivity.
Qed.

Local Lemma inputs_without_plugs Xs : flat_ins Xs [] = Xs.
Proof. now destruct Xs. Qed.

Local Lemma post_at_type_bound cost g fuel n m H B p :
  1 <= n -> length (inputs H) <= g -> dim H <= g -> hom_parts_rank cost n H -> term_rank cost B <= n ->
  (forall i t, term_rank cost t <= n ->
    term_rank cost (term (whisk_ fuel [] (Some (Post [] [] B p)) (Cel (upto i H) t))) <= m) ->
  type_rank cost (ty_of (post_at fuel B p H)) <= (2*g+2)*n + 2*g*m.
Proof.
  intros positive arity degree (ins & _ & fs) target smaller.
  unfold post_at, whisk_hom, ty_of. cbn [faces base_of left_ins right_ins new_out app].
  rewrite fold_face_rank. cbn [base_ty]. rewrite inputs_without_plugs, app_nil_r.
  set (out_faces := map _ (combine _ _)).
  assert (out_degree : length out_faces = dim H).
  { unfold out_faces. rewrite length_map, length_combine, length_seq. change (Nat.min (dim H) (dim H) = dim H). apply Nat.min_id. }
  assert (out_ranks : sum_sizes (face_ranks cost) out_faces <= length out_faces * (2*m)).
  { apply face_list_ranks. unfold out_faces. rewrite Forall_map. apply Forall_forall.
    intros [i [[k s] t]] member. apply in_combine_r in member.
    rewrite Forall_forall in fs. specialize (fs (k,s,t) member) as [s_small t_small].
    cbn [fst snd]. split; now apply smaller. }
  pose proof (sum_sizes_upper _ _ _ ins) as ins_rank. cbn [type_rank]. nia.
Qed.

Local Lemma face_args_rank cost H : arguments_rank cost (face_args H) = sum_sizes (face_ranks cost) (faces H).
Proof.
  unfold face_args. induction (faces H) as [|[[k s] t] fs IH]; [reflexivity|].
  change (term_rank cost s + (term_rank cost t + arguments_rank cost (flat_map (fun '(_, s, t) => [s;t]) fs)) =
    term_rank cost s + term_rank cost t + sum_sizes (face_ranks cost) fs).
  rewrite IH. lia.
Qed.

Local Lemma numbered_context_rank cost H g : length (inputs H) <= g -> dim H <= g ->
  context_rank cost (post_numbered_context H) <= 24 * (S g) * (S g).
Proof.
  intros arity degree. destruct (post_numbered_hom_shape cost H) as (ins & faces_ & generic_ranks).
  set (G := post_numbered_hom H) in *.
  assert (small_type : forall i, type_rank cost (ty_of (upto i G)) <= 4*g+2).
  { intro i. pose proof (upto_parts_rank cost 1 G i generic_ranks) as parts.
    pose proof (upto_dim G i). pose proof (hom_type_rank_bound cost g 1 (upto i G)) as bounds.
    rewrite upto_arity in bounds. specialize (bounds ltac:(lia) ltac:(lia) ltac:(lia) parts). lia. }
  assert (small_G : type_rank cost (ty_of G) <= 4*g+2).
  { pose proof (hom_type_rank_bound cost g 1 G ltac:(lia) ltac:(lia) ltac:(lia) generic_ranks). lia. }
  assert (face_context : forall ids : list nat,
    context_rank cost (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) ids) <= length ids * (2*(4*g+3))).
  { induction ids as [|i ids IH]; [reflexivity|].
    change (S (type_rank cost (ty_of (upto i G))) +
      (S (type_rank cost (ty_of (upto i G))) +
        context_rank cost (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) ids)) <=
      (2*(4*g+3)) + length ids * (2*(4*g+3))).
    specialize (small_type i). lia. }
  specialize (face_context (seq 0 (dim H))). rewrite length_seq in face_context.
  unfold post_numbered_context, context_rank in *. fold G. rewrite !sum_sizes_app, sum_sizes_repeat.
  change (S (length (inputs H)) * 2 + ((2 + (4 + 0)) +
    (sum_sizes (fun A => S (type_rank cost A))
       (flat_map (fun i => [ty_of (upto i G);ty_of (upto i G)]) (seq 0 (dim H))) +
     (S (type_rank cost (ty_of G)) + 0))) <= 24*(S g)*(S g)).
  nia.
Qed.

Local Lemma unary_precompose_rank cost fuel Xs Y B t p n g :
  1 <= n -> length Xs <= g -> Forall (fun x => term_rank cost x <= n) Xs ->
  term_rank cost Y <= n -> term_rank cost B <= n -> term_rank cost t <= n -> term_rank cost p <= n ->
  let C := whisk_ fuel [Some (Xs,t)] None (map_cel [Y] B p) in
  type_rank cost (ty_of (hom_of C)) <= 64 * (S g) * (S g) * n /\
  term_rank cost (term C) <= 64 * (S g) * (S g) * n.
Proof.
  intros positive arity ins y b r proj.
  pose proof (sum_sizes_upper _ _ _ ins) as ins_rank.
  destruct fuel as [|fuel].
  - change ((1 + (term_rank cost Y + 0) + term_rank cost B <= 64 * S g * S g * n) /\
      (term_rank cost p <= 64 * S g * S g * n)). split; nia.
  - rewrite unary_precompose_step. cbn [hom_of term ty_of faces base_of base_ty fold_left]. split.
    + cbn [type_rank]. nia.
    + eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
      pose proof (sum_sizes_upper _ _ _ (numbered_terms_rank cost 2 (length Xs))) as numbered.
      rewrite numbered_terms_length, Nat.mul_1_r in numbered.
      unfold context_rank, arguments_rank. rewrite !sum_sizes_app, sum_sizes_repeat.
      change (3 + (2 + (2 + 0) + (length Xs * 2 +
        (S (1 + sum_sizes (term_rank cost) (vs 2 (length Xs)) + 1) + (4 + 0)))) +
        (1 + sum_sizes (term_rank cost) (vs 2 (length Xs)) + 1) +
        ((term_rank cost Y + (term_rank cost B + 0)) +
            (sum_sizes (term_rank cost) Xs + (term_rank cost t + (term_rank cost p + 0)))) <= 64*(S g)*(S g)*n).
      nia.
Qed.

Lemma postcompose_multiplier_increases g fuel fuel' :
  fuel <= fuel' -> postcompose_multiplier g fuel <= postcompose_multiplier g fuel'.
Proof.
  assert (step : forall j, postcompose_multiplier g j <= postcompose_multiplier g (S j)).
  { induction j as [|j IH]; [cbn [postcompose_multiplier]; lia|].
    change (postcompose_seed g + 2*g*postcompose_multiplier g j <=
      postcompose_seed g + 2*g*postcompose_multiplier g (S j)).
    now apply Nat.add_le_mono_l, Nat.mul_le_mono_l. }
  induction 1; [reflexivity|]. eapply Nat.le_trans; [exact IHle|apply step].
Qed.

Local Lemma postcompose_step_arithmetic g n m :
  1 <= n -> 3 + 24 * S g * S g + (2*g+2+m) + (3*g+4)*n <= (postcompose_seed g + m)*n.
Proof.
  intro positive. set (fixed := 3 + 24*S g*S g + (2*g+2+m)).
  assert (scaled : fixed <= fixed*n).
  { rewrite <- (Nat.mul_1_r fixed) at 1. now apply Nat.mul_le_mono_l. }
  eapply Nat.le_trans with (fixed*n + (3*g+4)*n); [lia|].
  rewrite <- Nat.mul_add_distr_r. apply Nat.mul_le_mono_r.
  unfold fixed, postcompose_seed. nia.
Qed.

Theorem postcompose_fuel_rank cost g fuel H t B p n :
  1 <= n -> length (inputs H) <= g -> dim H <= g -> hom_parts_rank cost n H ->
  term_rank cost t <= n -> term_rank cost B <= n -> term_rank cost p <= n ->
  let C := whisk_ fuel [] (Some (Post [] [] B p)) (Cel H t) in
  type_rank cost (ty_of (hom_of C)) <= postcompose_multiplier g fuel * n /\
  term_rank cost (term C) <= postcompose_multiplier g fuel * n.
Proof.
  revert H t B p n. induction fuel as [|fuel IH]; intros H t B p n positive arity degree parts t_small B_small p_small.
  - change (type_rank cost (ty_of H) <= postcompose_seed g * n /\
      term_rank cost t <= postcompose_seed g * n).
    pose proof (hom_type_rank_bound cost g n H positive arity degree parts) as shape.
    unfold postcompose_seed. split; nia.
  - destruct (faces H) as [|face fs] eqn:boundary.
    + rewrite post_step_zero by exact boundary. destruct parts as (inside & outside & _).
      pose proof (unary_precompose_rank cost fuel (inputs H) (output H) B t p n g
        positive arity inside outside B_small t_small p_small) as [type_small term_small].
      cbn [postcompose_multiplier]. unfold postcompose_seed. split; nia.
    + rewrite post_step_ordinary by (rewrite boundary; discriminate).
      set (G := post_numbered_hom H). set (k := length (inputs H)).
      cbn [hom_of term postcompose_multiplier]. fold G k.
      assert (previous : forall n' H' B' p',
        1 <= n' -> length (inputs H') <= g -> dim H' <= g -> hom_parts_rank cost n' H' ->
        term_rank cost B' <= n' -> term_rank cost p' <= n' ->
        forall i u, term_rank cost u <= n' ->
        term_rank cost (term (whisk_ fuel [] (Some (Post [] [] B' p')) (Cel (upto i H') u))) <=
        postcompose_multiplier g fuel * n').
      { intros n' H' B' p' pos ins d shape B_ok p_ok i u u_ok.
        pose proof (upto_dim H' i) as shorter.
        apply (Logic.proj2 (IH (upto i H') u B' p' n' pos
          ltac:(now rewrite upto_arity) ltac:(lia) (upto_parts_rank cost n' H' i shape) u_ok B_ok p_ok)). }
      assert (actual_type : type_rank cost (ty_of (post_at fuel B p H)) <=
        (2*g+2)*n + 2*g*(postcompose_multiplier g fuel*n)).
      { apply post_at_type_bound; try assumption. now apply previous. }
      destruct (post_numbered_hom_shape cost H) as (G_arity & G_degree & G_parts).
      fold G in G_arity, G_degree, G_parts.
      assert (generic_type : type_rank cost (ty_of (post_at fuel (var (S k)) (var (S k+1)) G)) <=
        (2*g+2)*1 + 2*g*(postcompose_multiplier g fuel*1)).
      { apply post_at_type_bound; [lia|lia|lia|exact G_parts|reflexivity|].
        apply previous; [lia|lia|lia|exact G_parts|reflexivity|reflexivity]. }
      assert (generic_context := numbered_context_rank cost H g arity degree).
      destruct parts as (inside & outside & fs_small).
      pose proof (sum_sizes_upper _ _ _ inside) as input_rank.
      pose proof (face_list_ranks cost n _ fs_small) as boundary_rank. fold (dim H) in boundary_rank.
      split.
      * unfold postcompose_seed. nia.
      * eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
        change (3 + context_rank cost (post_numbered_context H) +
          type_rank cost (ty_of (post_at fuel (var (S k)) (var (S k + 1)) G)) +
          arguments_rank cost (inputs H ++ [output H; B; p] ++ face_args H ++ [t]) <=
          (postcompose_seed g + 2*g*postcompose_multiplier g fuel)*n).
        unfold arguments_rank. rewrite !sum_sizes_app. change (3 + context_rank cost (post_numbered_context H) +
          type_rank cost (ty_of (post_at fuel (var (S k)) (var (S k + 1)) G)) +
          (sum_sizes (term_rank cost) (inputs H) +
            ((term_rank cost (output H) + (term_rank cost B + (term_rank cost p + 0))) +
              (arguments_rank cost (face_args H) + (term_rank cost t + 0)))) <=
          (postcompose_seed g + 2*g*postcompose_multiplier g fuel)*n).
        rewrite face_args_rank.
        assert (inputs_small : sum_sizes (term_rank cost) (inputs H) <= g*n).
        { eapply Nat.le_trans; [exact input_rank|now apply Nat.mul_le_mono_r]. }
        assert (faces_small : sum_sizes (face_ranks cost) (faces H) <= 2*(g*n)).
        { replace (2*(g*n)) with (g*(2*n)) by (rewrite !Nat.mul_assoc; now rewrite (Nat.mul_comm 2 g)).
          eapply Nat.le_trans; [exact boundary_rank|now apply Nat.mul_le_mono_r]. }
        set (m := 2*g*postcompose_multiplier g fuel) in *.
        rewrite !Nat.mul_1_r in generic_type. fold m in generic_type.
        eapply Nat.le_trans; [|apply postcompose_step_arithmetic, positive].
        replace ((3*g+4)*n) with (3*(g*n)+4*n) by (rewrite Nat.mul_add_distr_r, <- Nat.mul_assoc; reflexivity). lia.
Qed.

Theorem postcompose_rank cost g H t B p n :
  1 <= n -> length (inputs H) <= g -> dim H <= g -> hom_parts_rank cost n H ->
  term_rank cost t <= n -> term_rank cost B <= n -> term_rank cost p <= n ->
  let C := postc (Cel H t) B p in
  type_rank cost (ty_of (hom_of C)) <= postcompose_multiplier g (2+g)*n /\
  term_rank cost (term C) <= postcompose_multiplier g (2+g)*n.
Proof.
  intros positive arity degree parts t_small B_small p_small. unfold postc, whisk. cbn [hom_of].
  destruct (postcompose_fuel_rank cost g (2+dim H) H t B p n positive arity degree parts t_small B_small p_small)
    as [type_small term_small].
  assert (fuel_small : postcompose_multiplier g (2+dim H) <= postcompose_multiplier g (2+g))
    by (apply postcompose_multiplier_increases; lia).
  split; eapply Nat.le_trans; [exact type_small| |exact term_small|]; now apply Nat.mul_le_mono_r.
Qed.
