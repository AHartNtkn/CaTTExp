(* Operation heads in the common named coherence templates. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal.

Definition bounded_types n := Forall (fun A => type_head_bound A <= n).
Definition bounded_terms n := Forall (fun t => term_head_bound t <= n).

Lemma bounded_cell n k g A t u :
  type_head_bound (cell k g A t u) <= n <->
  type_head_bound A <= n /\ term_head_bound t <= n /\ term_head_bound u <= n.
Proof.
  change (Nat.max (type_head_bound A) (Nat.max (term_head_bound t) (term_head_bound u)) <= n <->
    type_head_bound A <= n /\ term_head_bound t <= n /\ term_head_bound u <= n).
  now rewrite !Nat.max_lub_iff.
Qed.

Lemma bounded_maps n Xs Z :
  type_head_bound (maps Xs Z) <= n <-> bounded_terms n Xs /\ term_head_bound Z <= n.
Proof.
  change (Nat.max (list_head_bound term_head_bound Xs) (term_head_bound Z) <= n <->
    bounded_terms n Xs /\ term_head_bound Z <= n).
  now rewrite Nat.max_lub_iff, list_head_bound_iff.
Qed.

Local Lemma bounded_tel_ctx_from n i D acc :
  bounded_types n D -> bounded_types n acc -> bounded_types n (tel_ctx_from i D acc).
Proof.
  intros all. induction all as [|A D head tail IH] in i, acc |- *; cbn [tel_ctx_from]; [exact (fun h => h)|].
  intros accumulated. apply IH. constructor; [|exact accumulated].
  apply rename_type_head_bound. exact head.
Qed.

Lemma bounded_tel_ctx n D : bounded_types n D -> bounded_types n (tel_ctx D).
Proof. intro types. apply bounded_tel_ctx_from; [exact types|constructor]. Qed.

Lemma bounded_gencoh n D A s :
  bounded_types n D -> type_head_bound A <= n -> bounded_terms n s ->
  term_head_bound (gencoh D A s) <= n.
Proof.
  unfold gencoh. intros context result args.
  change (Nat.max (context_head_bound (tel_ctx D))
    (Nat.max (type_head_bound (lower_ty (length D) A)) (args_head_bound (rev s))) <= n).
  rewrite !Nat.max_lub_iff. repeat split.
  - apply list_head_bound_iff, bounded_tel_ctx. exact context.
  - apply rename_type_head_bound. exact result.
  - apply list_head_bound_iff, Forall_rev. exact args.
Qed.

Definition bounded_face n (b : kind * tm * tm) :=
  term_head_bound (snd (fst b)) <= n /\ term_head_bound (snd b) <= n.

Definition bounded_hom n H :=
  bounded_terms n (inputs H) /\ term_head_bound (output H) <= n /\ Forall (bounded_face n) (faces H).

Definition bounded_cel n c := bounded_hom n (hom_of c) /\ term_head_bound (term c) <= n.

Lemma bounded_ty_of n H : type_head_bound (ty_of H) <= n <-> bounded_hom n H.
Proof.
  destruct H as [base gap bs].
  assert (fold : forall A, type_head_bound (fold_left (fun A '(k, s, t) => cell k gap A s t) bs A) <= n <->
      type_head_bound A <= n /\ Forall (bounded_face n) bs).
  { induction bs as [|[[k s] t] bs IH]; intros A; cbn [fold_left].
    - split; [intros head; now split; [|constructor]|now intros []].
    - rewrite IH, bounded_cell, Forall_cons_iff.
      change ((type_head_bound A <= n /\ term_head_bound s <= n /\ term_head_bound t <= n) /\ Forall (bounded_face n) bs <->
        type_head_bound A <= n /\ (term_head_bound s <= n /\ term_head_bound t <= n) /\ Forall (bounded_face n) bs).
      tauto. }
  unfold ty_of, bounded_hom. cbn [faces base_of gap_of]. rewrite fold.
  destruct base as [[Xs Z]|].
  - cbn [base_ty inputs output base_of]. rewrite bounded_maps. tauto.
  - cbn [base_ty inputs output base_of type_head_bound term_head_bound].
    split.
    + intros [_ tail]. split; [constructor|]. split; [apply Nat.le_0_l|exact tail].
    + intros [_ [_ tail]]. split; [lia|exact tail].
Qed.

Lemma bounded_set_gap n H g : bounded_hom n H -> bounded_hom n (set_gap g H).
Proof. destruct H. exact (fun h => h). Qed.

Lemma bounded_upto n H i : bounded_hom n H -> bounded_hom n (upto i H).
Proof.
  destruct H as [base gap bs]. intros [sources [result faces_]].
  repeat split; try assumption.
  rewrite <- (firstn_skipn i bs) in faces_.
  now apply Forall_app in faces_ as [prefix _].
Qed.

Lemma bounded_with_face n H k t u :
  bounded_hom n H -> term_head_bound t <= n -> term_head_bound u <= n ->
  bounded_hom n (with_face H k t u).
Proof.
  destruct H as [base gap bs]; intros [sources [target faces_]] left right.
  split; [exact sources|]. split; [exact target|].
  change (Forall (bounded_face n) (bs ++ [(k, t, u)])).
  apply Forall_app. split; [exact faces_|]. constructor; [exact (conj left right)|constructor].
Qed.

Lemma bounded_view n A : type_head_bound A <= n -> bounded_hom n (view A).
Proof.
  induction A as [|Xs Z|k g A IH t u].
  - intros _. split; [constructor|]. split; [apply Nat.le_0_l|constructor].
  - rewrite bounded_maps. intros [sources result].
    exact (conj sources (conj result (Forall_nil _))).
  - rewrite bounded_cell. intros [base [left right]].
    change (bounded_hom n (set_gap g (with_face (view A) k t u))).
    apply bounded_set_gap, bounded_with_face; [now apply IH|exact left|exact right].
Qed.

Lemma bounded_eqT n A t u :
  type_head_bound A <= n -> term_head_bound t <= n -> term_head_bound u <= n ->
  type_head_bound (eqT A t u) <= n.
Proof.
  intros type source target. apply bounded_cell. split; [|now split].
  apply bounded_ty_of. unfold last_gap. destruct (faces (view A)).
  - apply bounded_set_gap, bounded_view, type.
  - apply bounded_view, type.
Qed.

Lemma bounded_var n i : term_head_bound (var i) <= n.
Proof. apply Nat.le_0_l. Qed.

Lemma bounded_vs n start length_ : bounded_terms n (vs start length_).
Proof. apply Forall_map, Forall_forall. intros i _. apply bounded_var. Qed.

Local Lemma bounded_numbered_faces {X} n (bs : list X) (f : X -> kind) (left right : X -> nat) :
  Forall (bounded_face n) (map (fun x => (f x, var (left x), var (right x))) bs).
Proof. apply Forall_map, Forall_forall. intros. split; apply bounded_var. Qed.

Lemma bounded_generic n o H : bounded_hom n (generic o H).
Proof.
  unfold generic, bounded_hom.
  destruct (base_of H); cbn [inputs output faces base_of].
  all: split; [first [apply bounded_vs|constructor]|split; [apply bounded_var|apply bounded_numbered_faces]].
Qed.

Lemma bounded_numbered_types n H G :
  bounded_hom n G ->
  bounded_types n (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H))).
Proof.
  intros template. induction (seq 0 (dim H)) as [|i rest IH]; [constructor|].
  cbn [flat_map app]. do 2 (constructor; [apply bounded_ty_of, bounded_upto, template|]).
  exact IH.
Qed.

Lemma bounded_stars n k : bounded_types n (repeat star k).
Proof. induction k; constructor; auto using Nat.le_0_l. Qed.

Lemma bounded_generic_ctx n o H : bounded_types n (generic_ctx o H).
Proof.
  unfold generic_ctx, generic_faces. apply Forall_app. split.
  - destruct (base_of H) as [[Xs Z]|]; [apply bounded_stars|constructor].
  - apply bounded_numbered_types, bounded_generic.
Qed.

Lemma bounded_face_args n H : bounded_hom n H -> bounded_terms n (face_args H).
Proof.
  intros [_ [_ all]]. unfold face_args.
  induction all as [|[[k t] u] bs head _ IH]; [constructor|].
  destruct head as [left right]. cbn [flat_map app].
  constructor; [exact left|]. constructor; [exact right|exact IH].
Qed.

Lemma bounded_shape_args n H : bounded_hom n H -> bounded_terms n (shape_args H).
Proof.
  intros all. pose proof (bounded_face_args n H all) as faces.
  unfold shape_args. apply Forall_app. split; [|exact faces].
  destruct all as [sources [target _]]. unfold inputs, output in *.
  destruct (base_of H) as [[Xs Z]|]; [|constructor].
  apply Forall_app; split; [exact sources|now constructor].
Qed.

Lemma bounded_arrow_in n g H x y c :
  bounded_hom n H -> term_head_bound x <= n -> term_head_bound y <= n ->
  term_head_bound c <= n -> term_head_bound (arrow_in g H x y c) <= n.
Proof.
  intros all source target cell_. unfold arrow_in. apply bounded_gencoh.
  - apply Forall_app. split; [apply bounded_generic_ctx|].
    constructor; [apply bounded_ty_of, bounded_generic|].
    constructor; [apply bounded_ty_of, bounded_generic|].
    constructor; [|constructor].
    apply bounded_cell. split; [apply bounded_ty_of, bounded_generic|]. split; apply bounded_var.
  - unfold arrow_ty. destruct (base_of (set_gap g (generic 0 H))), (faces (set_gap g (generic 0 H))).
    all: try (apply bounded_cell; split; [apply bounded_ty_of, bounded_set_gap, bounded_generic|]; split; apply bounded_var).
    apply bounded_maps. split; [now constructor; [apply bounded_var|constructor]|apply bounded_var].
  - apply Forall_app; split; [now apply bounded_shape_args|now repeat constructor].
Qed.

Lemma bounded_refl n H t :
  bounded_hom n H -> term_head_bound t <= n -> term_head_bound (refl H t) <= n.
Proof.
  intros H_bound term_. unfold refl, over_generic. apply bounded_gencoh.
  - apply Forall_app. split; [apply bounded_generic_ctx|].
    constructor; [apply bounded_ty_of, bounded_generic|constructor].
  - apply bounded_cell. split; [apply bounded_ty_of, bounded_generic|]. split; apply bounded_var.
  - apply Forall_app. split; [exact (bounded_shape_args n _ H_bound)|now constructor].
Qed.

Lemma bounded_reflT n A t :
  type_head_bound A <= n -> term_head_bound t <= n ->
  term_head_bound (reflT A t) <= n.
Proof.
  intros type term_. unfold reflT. apply bounded_refl; [|exact term_].
  unfold last_gap. destruct (faces (view A)); [apply bounded_set_gap|]; now apply bounded_view.
Qed.

Lemma bounded_id_ob n X : term_head_bound X <= n -> term_head_bound (id_ob X) <= n.
Proof.
  intros X_bound. unfold id_ob. apply bounded_gencoh.
  - constructor; [apply Nat.le_0_l|constructor].
  - apply bounded_maps. split; [now constructor; [apply bounded_var|constructor]|apply bounded_var].
  - now constructor.
Qed.

Lemma bounded_thenm n X Y Z f g :
  bounded_terms n [X; Y; Z; f; g] -> term_head_bound (thenm X Y Z f g) <= n.
Proof.
  intros all.
  change (term_head_bound (gencoh [star; star; star; maps [var 2] (var 0); maps [var 0] (var 1)]
      (maps [var 2] (var 1)) [Y; Z; X; f; g]) <= n).
  unfold bounded_terms in all. rewrite !Forall_cons_iff in all. destruct all as (a & b & c & d & e & _).
  apply bounded_gencoh.
  - repeat constructor; apply Nat.le_0_l.
  - apply Nat.le_0_l.
  - now repeat constructor.
Qed.

Lemma bounded_eq n H t u :
  bounded_hom n H -> term_head_bound t <= n -> term_head_bound u <= n ->
  type_head_bound (eq_ H t u) <= n.
Proof. intros H_bound left right. apply bounded_cell. split; [now apply bounded_ty_of|now split]. Qed.

Lemma bounded_glue n H xs cs i j :
  bounded_hom n H -> bounded_terms n xs -> bounded_terms n (map snd cs) ->
  term_head_bound (glue H xs cs i j) <= n.
Proof.
  intros H_bound xs_bound cs_bound. unfold glue. apply bounded_gencoh.
  - apply Forall_app. split; [apply bounded_generic_ctx|].
    apply Forall_app. split.
    + induction (length xs) as [|m IH]; [constructor|].
      constructor; [apply bounded_ty_of, bounded_generic|exact IH].
    + apply Forall_map, Forall_forall. intros c _. apply bounded_eq; [apply bounded_generic|apply bounded_var|apply bounded_var].
  - apply bounded_eq; [apply bounded_generic|apply bounded_var|apply bounded_var].
  - apply Forall_app. split; [now apply bounded_shape_args|]. now apply Forall_app.
Qed.

Lemma bounded_map_cel n Xs Z t :
  bounded_terms n Xs -> term_head_bound Z <= n -> term_head_bound t <= n ->
  bounded_cel n (map_cel Xs Z t).
Proof.
  intros sources target subject. split; [|exact subject].
  split; [exact sources|]. split; [exact target|constructor].
Qed.

Lemma bounded_cong_T n A x y c :
  type_head_bound A <= n ->
  term_head_bound x <= n -> term_head_bound y <= n -> term_head_bound c <= n ->
  term_head_bound (cong_T A x y c) <= n.
Proof.
  intros type left right witness. unfold cong_T, arrow_of. apply bounded_arrow_in; try assumption.
  unfold last_gap. destruct (faces (view A)); [apply bounded_set_gap|]; now apply bounded_view.
Qed.
