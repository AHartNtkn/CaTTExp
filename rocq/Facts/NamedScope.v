(* Scope of types and coherences written with names and levels. *)
From CaTTExp.Kernel Require Import Limits Scope.
From CaTTExp.Facts Require Import ScopeReflection ScopeTraversal Substitution.
Import ListNotations.

Local Lemma view_fold_base g (fs : list (kind * tm * tm)) A :
  base_of (view (fold_left (fun B '(k,t,u) => cell k g B t u) fs A)) = base_of (view A).
Proof.
  revert A. induction fs as [|[[k t] u] fs IH]; intro A; [reflexivity|].
  cbn [fold_left]. now rewrite IH.
Qed.

Lemma view_ty_of_base H :
  base_of (view (ty_of H)) = base_of H.
Proof.
  unfold ty_of. rewrite view_fold_base. now destruct (base_of H) as [[Xs Z]|].
Qed.

Lemma eqT_base A t u :
  base_of (view (eqT A t u)) = base_of (view A).
Proof.
  unfold eqT, eq_. cbn [view base_of].
  rewrite view_ty_of_base.
  unfold last_gap. now destruct (faces (view A)).
Qed.

Lemma scoped_all_app {A} (P : A -> Prop) xs ys :
  scoped_all P (xs ++ ys) <-> scoped_all P xs /\ scoped_all P ys.
Proof. induction xs; cbn [app scoped_all]; [tauto|rewrite IHxs; tauto]. Qed.

Lemma scoped_all_map {A B} (P : B -> Prop) (f : A -> B) xs :
  scoped_all P (map f xs) <-> scoped_all (fun x => P (f x)) xs.
Proof. induction xs; cbn [map scoped_all]; [reflexivity|now rewrite IHxs]. Qed.

Lemma scoped_ty_weaken_depth n m A : n <= m -> scoped_ty n A -> scoped_ty m A.
Proof.
  intros smaller scoped.
  assert (same : sub_ty var A = A) by (apply sub_ty_identity; intro i; reflexivity).
  rewrite <- same. apply (substitute_ty_scope A n m var); [|exact scoped]. cbn [scoped_tm]. lia.
Qed.

Definition scoped_hom n H :=
  scoped_ty n (base_ty (base_of H)) /\
  scoped_all (fun '(_,t,u) => scoped_tm n t /\ scoped_tm n u) (faces H).

Lemma scoped_ty_of_faces n g faces A :
  scoped_ty n (fold_left (fun A '(k,t,u) => cell k g A t u) faces A) <->
  scoped_ty n A /\ scoped_all (fun '(_,t,u) => scoped_tm n t /\ scoped_tm n u) faces.
Proof.
  revert A. induction faces as [|[[k t] u] faces IH]; intro A; cbn [fold_left scoped_all].
  - tauto.
  - rewrite IH. cbn [scoped_ty]. tauto.
Qed.

Lemma ty_of_scope n H : scoped_ty n (ty_of H) <-> scoped_hom n H.
Proof. apply scoped_ty_of_faces. Qed.

Lemma view_scope n A : scoped_ty n A -> scoped_hom n (view A).
Proof.
  induction A as [|Xs Z|k g A IH t u].
  - intros _. split; exact I.
  - intros scope. split; [exact scope|exact I].
  - intros [base [left right]]. destruct (IH base) as [base_scope face_scope].
    unfold scoped_hom. cbn [view base_of faces].
    rewrite scoped_all_app. cbn [scoped_all]. tauto.
Qed.

Lemma scoped_view_unchanged_gap n H g :
  scoped_hom n H -> scoped_hom n (set_gap g H).
Proof. now destruct H. Qed.

Lemma eqT_scope n A t u :
  scoped_ty n A -> scoped_tm n t -> scoped_tm n u -> scoped_ty n (eqT A t u).
Proof.
  intros base left right. change (scoped_ty n (ty_of (last_gap (view A))) /\
    scoped_tm n t /\ scoped_tm n u).
  split; [|now split]. apply ty_of_scope.
  pose proof (view_scope n A base) as scope.
  unfold last_gap. destruct (faces (view A)); [now apply scoped_view_unchanged_gap|exact scope].
Qed.

Definition levels_scope n D :=
  forall i A, nth_error D i = Some A -> scoped_ty (n + i) A.

Local Lemma tel_ctx_from_scope n D acc :
  length acc = n -> scoped_ctx 0 acc -> levels_scope n D ->
  scoped_ctx 0 (tel_ctx_from n D acc).
Proof.
  revert n acc. induction D as [|A D IH]; intros n acc width acc_scope entries; [exact acc_scope|].
  cbn [tel_ctx_from]. apply IH.
  - cbn [length]. now rewrite width.
  - split; [|exact acc_scope]. rewrite width, Nat.add_0_r.
    apply (rename_ty_scope A n n (fun i => n - 1 - i)); [lia|].
    pose proof (entries 0 A eq_refl) as scope. now rewrite Nat.add_0_r in scope.
  - intros i B declared. replace (S n + i) with (n + S i) by lia.
    exact (entries (S i) B declared).
Qed.

Local Lemma tel_ctx_from_length n D acc : length (tel_ctx_from n D acc) = length D + length acc.
Proof.
  revert n acc. induction D as [|A D IH]; intros n acc; [reflexivity|].
  cbn [tel_ctx_from length]. rewrite IH. cbn [length]. lia.
Qed.

Lemma tel_ctx_length D : length (tel_ctx D) = length D.
Proof. unfold tel_ctx. now rewrite tel_ctx_from_length, Nat.add_0_r. Qed.

Lemma gencoh_scope n D A s :
  levels_scope 0 D -> scoped_ty (length D) A -> scoped_args n s ->
  scoped_tm n (gencoh D A s).
Proof.
  intros entries annotation args. unfold gencoh. split.
  - exact (tel_ctx_from_scope 0 D [] eq_refl I entries).
  - split.
    + rewrite tel_ctx_length. apply (rename_ty_scope A (length D) _ (fun i => length D - 1 - i));
        [lia|exact annotation].
    + apply scoped_all_iff_Forall, Forall_rev, scoped_all_iff_Forall. exact args.
Qed.

Lemma levels_scope_app n D E :
  levels_scope n D -> levels_scope (n + length D) E -> levels_scope n (D ++ E).
Proof.
  intros left right i A declared.
  destruct (Nat.lt_ge_cases i (length D)) as [before|after].
  - rewrite nth_error_app1 in declared by exact before. exact (left i A declared).
  - rewrite nth_error_app2 in declared by exact after.
    replace (n + i) with (n + length D + (i - length D)) by lia.
    exact (right _ A declared).
Qed.

Lemma scoped_variable_list n first count :
  first + count <= n -> scoped_args n (vs first count).
Proof.
  intros width. unfold vs, scoped_args.
  apply scoped_all_iff_Forall, Forall_forall.
  intros t present. apply in_map_iff in present as (i & <- & inside).
  apply in_seq in inside. cbn [scoped_tm]. lia.
Qed.

Local Definition object_count H :=
  match base_of H with Some (Xs, _) => S (length Xs) | None => 0 end.

Local Lemma scoped_generic_base n H :
  object_count H <= n -> scoped_ty n (base_ty (base_of (generic 0 H))).
Proof.
  destruct H as [[[Xs Z]|] gap faces]; [|intros _; exact I].
  cbn [object_count generic base_of base_ty inputs scoped_ty scoped_tm].
  intro width. split; [apply scoped_variable_list|]; lia.
Qed.

Lemma numbered_prefix_bound {A} j first count (entries : list A) i v :
  In (i,v) (firstn j (combine (seq first count) entries)) -> i < first + j.
Proof.
  revert first count entries. induction j as [|j IH]; intros first [|count] [|x xs];
    cbn [firstn seq combine In]; try contradiction.
  intros [same|inside].
  - injection same as -> _. lia.
  - specialize (IH (S first) count xs inside). lia.
Qed.

Local Lemma generic_prefix_scope H j :
  scoped_hom (object_count H + 2*j) (upto j (generic 0 H)).
Proof.
  split.
  - apply scoped_generic_base. lia.
  - cbn [upto generic faces]. rewrite firstn_map, scoped_all_map.
    apply scoped_all_iff_Forall, Forall_forall.
    intros [i [[k t] u]] occurs.
    apply numbered_prefix_bound in occurs.
    cbn [fst snd scoped_tm].
    unfold object_count, inputs. destruct (base_of H) as [[Xs Z]|]; lia.
Qed.

Lemma generic_hom_scope H : scoped_hom (shape_size H) (generic 0 H).
Proof.
  pose proof (generic_prefix_scope H (dim H)) as scoped.
  assert (same : upto (dim H) (generic 0 H) = generic 0 H).
  { unfold upto. destruct (generic 0 H) as [b g fs] eqn:shape.
    cbn [base_of gap_of faces]. f_equal. apply firstn_all2.
    change (length (faces (Hom b g fs)) <= dim H). rewrite <- shape.
    unfold generic. cbn [faces]. rewrite length_map, length_combine, length_seq. unfold dim. lia. }
  now rewrite same in scoped.
Qed.

Lemma scoped_pair_levels n A :
  scoped_ty n A -> levels_scope n [A; A].
Proof.
  intros scoped [|[|i]] B found.
  - injection found as <-. now rewrite Nat.add_0_r.
  - injection found as <-. eapply scoped_ty_weaken_depth; [|exact scoped]. lia.
  - destruct i; discriminate.
Qed.

Local Lemma generic_faces_levels H start count :
  levels_scope (object_count H + 2*start)
    (flat_map (fun i => [ty_of (upto i (generic 0 H)); ty_of (upto i (generic 0 H))])
      (seq start count)).
Proof.
  revert start. induction count as [|count IH]; intros start; [now intros [|i]|].
  cbn [seq flat_map]. apply levels_scope_app.
  - apply scoped_pair_levels, ty_of_scope, generic_prefix_scope.
  - cbn [length]. replace (object_count H + 2*start + 2) with (object_count H + 2*S start) by lia.
    apply IH.
Qed.

Lemma repeat_star_levels n count : levels_scope n (repeat star count).
Proof.
  intros i A declared. assert (In A (repeat star count)) by now apply nth_error_In in declared.
  now apply repeat_spec in H as ->.
Qed.

Lemma generic_ctx_levels H : levels_scope 0 (generic_ctx 0 H).
Proof.
  assert (decomposition :
    generic_ctx 0 H = repeat star (object_count H) ++ generic_faces 0 H).
  { unfold generic_ctx, object_count. now destruct (base_of H) as [[Xs Z]|]. }
  rewrite decomposition. apply levels_scope_app; [apply repeat_star_levels|].
  unfold generic_faces. rewrite repeat_length.
  replace (0 + object_count H) with (object_count H + 2*0) by lia.
  apply generic_faces_levels.
Qed.

Lemma pair_levels_length {A B} (f : A -> B) xs :
  length (flat_map (fun i => [f i; f i]) xs) = 2 * length xs.
Proof. induction xs; cbn [flat_map app length]; [reflexivity|lia]. Qed.

Lemma generic_ctx_length H : length (generic_ctx 0 H) = shape_size H.
Proof.
  unfold generic_ctx, generic_faces, shape_size.
  destruct (base_of H) as [[Xs Z]|] eqn:base.
  - rewrite length_app, repeat_length, pair_levels_length, length_seq.
    reflexivity.
  - cbn [app Nat.add]. now rewrite pair_levels_length, length_seq.
Qed.

Local Lemma scoped_face_arguments n (faces : list (kind * tm * tm)) :
  scoped_all (fun '(_,t,u) => scoped_tm n t /\ scoped_tm n u) faces ->
  scoped_args n (flat_map (fun '(_,t,u) => [t;u]) faces).
Proof.
  induction faces as [|[[k t] u] faces IH]; [exact (fun _ => I)|].
  intros [[left right] tail]. exact (conj left (conj right (IH tail))).
Qed.

Lemma scoped_shape_arguments n H :
  scoped_hom n H -> scoped_args n (shape_args H).
Proof.
  intros [base boundary]. unfold shape_args, face_args.
  destruct (base_of H); [destruct p as [Xs Z]|now apply scoped_face_arguments].
  apply scoped_all_app. split; [|now apply scoped_face_arguments].
  cbn [base_ty scoped_ty] in base. destruct base as [inputs output].
  apply scoped_all_app. now split.
Qed.

Lemma scoped_hom_weaken_depth n m H :
  n <= m -> scoped_hom n H -> scoped_hom m H.
Proof.
  intros smaller scoped. apply ty_of_scope.
  apply (scoped_ty_weaken_depth n m); [exact smaller|now apply ty_of_scope].
Qed.

Local Lemma scoped_arrow_type n H x y :
  scoped_hom n H -> scoped_tm n x -> scoped_tm n y -> scoped_ty n (arrow_ty H x y).
Proof.
  intros hom left right. unfold arrow_ty. destruct (base_of H), (faces H);
    try solve [unfold to_; cbn [scoped_ty]; split; [now apply ty_of_scope|now split]].
  cbn [scoped_ty scoped_all]. tauto.
Qed.

Local Lemma arrow_extension_levels H :
  let G := generic 0 H in
  let d := shape_size H in
  levels_scope d [ty_of G; ty_of G; eq_ G (var d) (var (S d))].
Proof.
  cbn zeta. intros [|[|[|i]]] A declared.
  - injection declared as <-. rewrite Nat.add_0_r. apply ty_of_scope, generic_hom_scope.
  - injection declared as <-.
    apply ty_of_scope, (scoped_hom_weaken_depth (shape_size H)); [lia|apply generic_hom_scope].
  - injection declared as <-. unfold eq_. cbn [scoped_ty scoped_tm].
    split; [|lia].
    apply ty_of_scope, (scoped_hom_weaken_depth (shape_size H)); [lia|apply generic_hom_scope].
  - destruct i; discriminate.
Qed.

Lemma arrow_in_scope n g H x y c :
  scoped_hom n H -> scoped_tm n x -> scoped_tm n y -> scoped_tm n c ->
  scoped_tm n (arrow_in g H x y c).
Proof.
  intros typed left right proof. unfold arrow_in. apply gencoh_scope.
  - apply levels_scope_app; [apply generic_ctx_levels|].
    rewrite generic_ctx_length. apply arrow_extension_levels.
  - rewrite length_app, generic_ctx_length. cbn [length].
    apply scoped_arrow_type; [|cbn [scoped_tm]; lia|cbn [scoped_tm]; lia].
    apply scoped_view_unchanged_gap, (scoped_hom_weaken_depth (shape_size H));
      [lia|apply generic_hom_scope].
  - apply scoped_all_app. split; [now apply scoped_shape_arguments|].
    cbn [scoped_all]. tauto.
Qed.

Lemma arrow_of_scope n H x y c :
  scoped_hom n H -> scoped_tm n x -> scoped_tm n y -> scoped_tm n c ->
  scoped_tm n (arrow_of H x y c).
Proof. apply arrow_in_scope. Qed.

Lemma refl_scope n H x :
  scoped_hom n H -> scoped_tm n x -> scoped_tm n (refl H x).
Proof.
  intros typed term_scope. unfold refl, over_generic. apply gencoh_scope.
  - apply levels_scope_app; [apply generic_ctx_levels|].
    rewrite generic_ctx_length, Nat.add_0_l.
    intros [|i] A declared; [|destruct i; discriminate].
    injection declared as <-. rewrite Nat.add_0_r. apply ty_of_scope, generic_hom_scope.
  - unfold eq_. rewrite length_app, generic_ctx_length. cbn [length scoped_ty scoped_tm].
    split; [|lia]. apply ty_of_scope, (scoped_hom_weaken_depth (shape_size H));
      [lia|apply generic_hom_scope].
  - apply scoped_all_app. split; [now apply scoped_shape_arguments|now split].
Qed.


Lemma pull_template_scope i :
  scoped_tm 5 (gen (pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) i).
Proof.
  change (scoped_tm 5 (gen (pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) 0)).
  apply check_tm_scope_sound. vm_compute. reflexivity.
Qed.

Lemma id_ob_scope n X : scoped_tm n X -> scoped_tm n (id_ob X).
Proof.
  intros scope. apply gencoh_scope.
  - intros [|i] A declared; [|destruct i; discriminate]. now injection declared as <-.
  - cbn [length scoped_ty scoped_all scoped_tm]. repeat split; lia.
  - now split.
Qed.

Lemma thenm_scope n X Y Z f g :
  scoped_tm n X -> scoped_tm n Y -> scoped_tm n Z -> scoped_tm n f -> scoped_tm n g ->
  scoped_tm n (thenm X Y Z f g).
Proof.
  intros X_scope Y_scope Z_scope f_scope g_scope.
  assert (template : scoped_tm 5 (thenm (var 4) (var 3) (var 2) (var 1) (var 0)))
    by (apply check_tm_scope_sound; vm_compute; reflexivity).
  destruct template as [context [result _]].
  exact (conj context (conj result (conj g_scope (conj f_scope
    (conj X_scope (conj Z_scope (conj Y_scope I))))))).
Qed.
