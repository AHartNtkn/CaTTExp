(* Ambient substitution in the cone terms used by self-pull. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import SourceSubstitution StructureSourceSubstitution Substitution.
From Stdlib Require Import Lia.
Import ListNotations.

Definition sub_hom (f : nat -> tm) (H : hom) : hom :=
  Hom (option_map (fun '(Xs, Z) => (sub_args f Xs, sub f Z)) (base_of H))
    (gap_of H) (map (fun '(k, x, y) => (k, sub f x, sub f y)) (faces H)).

Lemma view_substitution f A :
  view (sub_ty f A) = sub_hom f (view A).
Proof.
  induction A as [|Xs Z|k g A IH x y]; try reflexivity.
  cbn [sub_ty tr_ty view]. fold sub_ty sub. rewrite IH.
  unfold sub_hom. cbn [base_of faces gap_of]. now rewrite map_app.
Qed.

Lemma shape_args_substitution f H :
  shape_args (sub_hom f H) = sub_args f (shape_args H).
Proof.
  destruct H as [[(Xs, Z)|] g fs]; unfold shape_args, sub_hom, sub_args;
    cbn [base_of faces option_map]; rewrite ?map_app; cbn [map]; f_equal.
  all: unfold face_args; cbn [faces]; induction fs as [|[[k x] y] fs IH]; cbn [map flat_map app]; [reflexivity|now rewrite IH].
Qed.

Lemma generic_substitution f o H : generic o (sub_hom f H) = generic o H.
Proof.
  destruct H as [[(Xs,Z)|] g fs]; unfold generic, sub_hom;
    cbn [base_of gap_of faces inputs option_map]; unfold sub_args;
    rewrite ?length_map;
    assert (dimensions : dim (Hom None g (map (fun '(k, x, y) => (k, sub f x, sub f y)) fs)) =
      dim (Hom None g fs)) by (unfold dim; cbn [faces]; apply length_map);
    unfold dim in *; cbn [faces] in *; rewrite dimensions;
    f_equal.
  all: clear dimensions; generalize (seq 0 (length fs)) as indexes;
    induction fs as [|[[k x] y] fs IH]; intros [|i indexes]; cbn; try reflexivity; now rewrite IH.
Qed.

Lemma generic_ctx_substitution f o H : generic_ctx o (sub_hom f H) = generic_ctx o H.
Proof.
  unfold generic_ctx, generic_faces. rewrite generic_substitution.
  destruct H as [[(Xs,Z)|] g fs]; unfold sub_hom, sub_args;
    cbn [base_of inputs gap_of faces option_map]; unfold dim; cbn [faces]; now rewrite !length_map.
Qed.

Lemma shape_size_substitution f H : shape_size (sub_hom f H) = shape_size H.
Proof.
  destruct H as [[(Xs,Z)|] g fs]; unfold shape_size, sub_hom, dim, sub_args;
    cbn [base_of faces option_map]; now rewrite !length_map.
Qed.

Lemma subst_glue f H xs cs i j :
  sub f (glue H xs cs i j) =
  glue (sub_hom f H) (sub_args f xs) (map (fun '(i0,j0,t) => (i0,j0,sub f t)) cs) i j.
Proof.
  unfold glue.
  rewrite generic_substitution, generic_ctx_substitution, shape_size_substitution, shape_args_substitution.
  unfold sub_args. rewrite length_map.
  assert (ctx : forall G o,
    map (fun c => eq_ G (var (o + fst (fst c))) (var (o + snd (fst c))))
      (map (fun '(i0,j0,t) => (i0,j0,sub f t)) cs) =
    map (fun c => eq_ G (var (o + fst (fst c))) (var (o + snd (fst c)))) cs).
  { intros. rewrite map_map. apply map_ext. intros [[i0 j0] t]. reflexivity. }
  assert (cells : map snd (map (fun '(i0,j0,t) => (i0,j0,sub f t)) cs) = map (sub f) (map snd cs)).
  { rewrite !map_map. apply map_ext. intros [[i0 j0] t]. reflexivity. }
  rewrite ctx, cells. unfold gencoh. cbn [sub tr_tm]. fold sub.
  rewrite map_rev, !map_app. reflexivity.
Qed.

Lemma ty_of_substitution f H :
  ty_of (sub_hom f H) = sub_ty f (ty_of H).
Proof.
  destruct H as [base gap fs]. unfold ty_of, sub_hom. cbn [base_of gap_of faces].
  assert (fold_sub : forall A,
    fold_left (fun A0 '(k, s, t) => cell k gap A0 s t)
      (map (fun '(k, x, y) => (k, sub f x, sub f y)) fs) (sub_ty f A) =
    sub_ty f (fold_left (fun A0 '(k, s, t) => cell k gap A0 s t) fs A)).
  { induction fs as [|[[k x] y] fs IH]; intros A; [reflexivity|].
    cbn [map fold_left]. apply (IH (cell k gap A x y)). }
  destruct base as [[Xs Z]|]; [exact (fold_sub (maps Xs Z))|exact (fold_sub star)].
Qed.

Lemma last_gap_substitution f H :
  last_gap (sub_hom f H) = sub_hom f (last_gap H).
Proof.
  destruct H as [[(Xs,Z)|] g [|[[k x] y] fs]]; try reflexivity.
  unfold last_gap, sub_hom, set_gap, inputs, sub_args.
  cbn [base_of faces map option_map gap_of]. now rewrite length_map.
Qed.

Lemma subst_eqT f A x y :
  sub_ty f (eqT A x y) = eqT (sub_ty f A) (sub f x) (sub f y).
Proof.
  unfold eqT. rewrite view_substitution, last_gap_substitution.
  unfold eq_. rewrite ty_of_substitution. reflexivity.
Qed.

Local Lemma refl_hom_substitution f H t :
  sub f (refl H t) = refl (sub_hom f H) (sub f t).
Proof.
  unfold refl, over_generic.
  rewrite generic_substitution, generic_ctx_substitution, shape_size_substitution, shape_args_substitution.
  unfold gencoh, sub_args. cbn [sub tr_tm]. fold sub.
  rewrite map_rev, !map_app. reflexivity.
Qed.

Lemma subst_reflT f A t : sub f (reflT A t) = reflT (sub_ty f A) (sub f t).
Proof. unfold reflT. now rewrite refl_hom_substitution, view_substitution, last_gap_substitution. Qed.

Lemma subst_wh f W E Z u p q z :
  sub f (wh W E Z u p q z) = wh (sub f W) (sub f E) (sub f Z) (sub f u) (sub f p) (sub f q) (sub f z).
Proof. reflexivity. Qed.

Local Lemma ren_as_sub f t : ren f t = sub (fun i => var (f i)) t.
Proof. pose proof (ren_ty_as_sub f (maps [] t)) as same. now injection same. Qed.

Lemma subst_wk_ty f n A :
  sub_ty (up_sub n f) (wk_ty n A) = wk_ty n (sub_ty f A).
Proof.
  unfold wk_ty. rewrite !ren_ty_as_sub.
  transitivity (sub_ty (fun i => wk n (f i)) A).
  - apply sub_ty_comp. intro i. apply SourceSubstitution.up_sub_shift.
  - symmetry. apply sub_ty_comp. intro i. symmetry. apply SourceSubstitution.wk_as_sub.
Qed.

Local Lemma path_body_substitution f F :
  sub (up_sub 2 f) (ren (fun n => match n with 0 => 1 | S n => n + 2 end) F) =
  ren (fun n => match n with 0 => 1 | S n => n + 2 end) (sub (up_sub 1 f) F).
Proof.
  set (shift := fun n => match n with 0 => 1 | S n => n + 2 end).
  rewrite !ren_as_sub.
  transitivity (sub (fun i => up_sub 2 f (shift i)) F).
  - apply sub_tm_comp. reflexivity.
  - symmetry. apply sub_tm_comp. intros [|i]; [reflexivity|].
    rewrite <- ren_as_sub.
    change (ren shift (wk 1 (f (i - 0))) = up_sub 2 f (i + 2)).
    rewrite Nat.sub_0_r, (Nat.add_comm i 2), SourceSubstitution.up_sub_shift.
    unfold wk. apply ren_ren. intro j. change (j + 2 = 2 + j). lia.
Qed.

Lemma subst_eq_ f H x y :
  sub_ty f (eq_ H x y) = eq_ (sub_hom f H) (sub f x) (sub f y).
Proof. unfold eq_. rewrite ty_of_substitution. reflexivity. Qed.

Lemma subst_cong f H F flip T u y c :
  sub f (cong H F flip T u y c) =
  cong (sub_hom f H) (sub (up_sub 1 f) F) flip (sub_ty f T) (sub f u) (sub f y) (sub f c).
Proof.
  unfold cong.
  assert (inst : sub f (F[! [u]]) = (sub (up_sub 1 f) F)[! [sub f u]]).
  { exact (SourceSubstitution.subst_instantiated_source f [u] F). }
  destruct flip; unfold path_to, path_from.
  all: cbn [sub tr_tm tr_motive tr_tel motive_tel tel_size]; fold sub_ty sub.
  all: rewrite !subst_eq_, !view_substitution, !last_gap_substitution.
  all: rewrite <- (view_substitution (up_sub 2 f) (wk_ty 2 (ty_of H))).
  all: rewrite !subst_wk_ty, !ty_of_substitution, !refl_hom_substitution, !path_body_substitution,
    !SourceSubstitution.sub_wk_ambient, !inst.
  all: reflexivity.
Qed.

Definition sub_cel f t := Cel (sub_hom f (hom_of t)) (sub f (term t)).

Lemma subst_pre_unary f W u E Z g fs t :
  length fs <= 1 ->
  g <= 1 ->
  sub_cel f (pre W u (Cel (Hom (Some ([E], Z)) g fs) t)) =
  pre (sub f W) (sub f u) (Cel (sub_hom f (Hom (Some ([E], Z)) g fs)) (sub f t)).
Proof.
  destruct fs as [|[[k x] y] [|z fs]]; intros bound gap; try reflexivity.
  - destruct g as [|[|g]]; try reflexivity; lia.
  - cbn [length] in bound. lia.
Qed.

Local Lemma skipn_before_last {A : Type} n (l : list A) d :
  length l = S n -> skipn n l = [last l d].
Proof.
  revert l. induction n as [|n IH]; intros [|x l] len; try discriminate.
  - cbn [length] in len. destruct l; now try discriminate.
  - cbn [length skipn] in *. injection len as len.
    rewrite IH by exact len. destruct l; now try discriminate.
Qed.

Lemma carrier_cone_source self d later σ τ h ones :
  length σ = S (total entry_size later) ->
  length h = S (total mor_size later) ->
  source_map self d (later ++ [carrier]) σ τ h ones
    (of_ty (var (total entry_size later)) (Some 1)) =
  Some ([last σ (var 0)], last h (var 0)).
Proof.
  intros σlen hlen. cbn [source_map].
  rewrite length_app. cbn [length].
  replace (length later + 1 - 1) with (length later) by lia.
  rewrite firstn_app, skipn_app, firstn_all, skipn_all, Nat.sub_diag.
  cbn [firstn skipn app]. rewrite app_nil_r.
  rewrite (skipn_before_last _ σ (var 0) σlen), (skipn_before_last _ h (var 0) hlen).
  assert (lowered : unwk (total entry_size later) (var (total entry_size later)) = var 0).
  { change (var (total entry_size later - total entry_size later) = var 0). now rewrite Nat.sub_diag. }
  rewrite lowered. reflexivity.
Qed.

Lemma along_from_carrier self d later A Z σ τ h ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length σ = S (total entry_size later) ->
  length h = S (total mor_size later) ->
  along self d (later ++ [carrier]) (atom_of A [Some 1]) σ τ h ones x =
  pre (last σ (var 0)) (last h (var 0)) (Cel (view (A[^ τ])) x).
Proof.
  intros base σlen hlen. unfold along, atom_of. cbn [atom_ty sources].
  unfold inputs. rewrite base. cbn [combine map].
  now rewrite carrier_cone_source.
Qed.

Lemma subst_instantiated_type f σ A :
  sub_ty f (A[^ σ]) = (sub_ty (up_sub (length σ) f) A)[^ sub_args f σ].
Proof.
  pose proof (subst_instantiated_source f σ
    (inv false 0 A (var 0) (var 0) (var 0) (var 0) (var 0) (var 0) (var 0))) as same.
  now injection same.
Qed.

Lemma map_last_nonempty {A B : Type} (f : A -> B) xs a b :
  xs <> [] -> last (map f xs) b = f (last xs a).
Proof.
  induction xs as [|x [|y xs] IH]; intros nonempty; [contradiction|reflexivity|].
  change (last (map f (y :: xs)) b = f (last (y :: xs) a)). apply IH. discriminate.
Qed.

Local Lemma substituted_carrier_cone f d later :
  let es := later ++ [carrier] in
  let es' := entries (sub_sg f (Sg d es)) in
  let later' := firstn (length later) es' in
  es' = later' ++ [carrier] /\ total entry_size later' = total entry_size later /\
    total mor_size later' = total mor_size later.
Proof.
  intros es es' later'.
  assert (suffix : skipn (length later) es' = [carrier]).
  { unfold es'. rewrite skipn_substituted_signature. unfold es.
    rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  assert (types := firstn_substituted_signature_measure f d (length later) es entry_size
    (fun g e => entry_size_tr (fun f i => f i) up_sub g e)).
  assert (morphisms := firstn_substituted_signature_measure f d (length later) es mor_size
    (fun g e => mor_size_tr (fun f i => f i) up_sub g e)).
  assert (prefix : firstn (length later) es = later).
  { unfold es. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity. }
  rewrite prefix in types, morphisms. split; [|now split].
  unfold later'. rewrite <- suffix. symmetry. apply firstn_skipn.
Qed.

Definition carrier_pre_substitution (allowed : nat -> nat -> Prop) :=
  forall f W u E Z g fs t, allowed (length fs) g ->
    sub_cel f (pre W u (Cel (Hom (Some ([E],Z)) g fs) t)) =
    pre (sub f W) (sub f u) (Cel (sub_hom f (Hom (Some ([E],Z)) g fs)) (sub f t)).

Local Lemma unary_carrier_pre_substitution :
  carrier_pre_substitution (fun depth gap => depth <= 1 /\ gap <= 1).
Proof. intros f W u E Z g fs t [depth gap]. now apply subst_pre_unary. Qed.

Lemma along_from_carrier_substitution_with (allowed : nat -> nat -> Prop) self f d later A Z σ τ h ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  carrier_pre_substitution allowed ->
  allowed (length (faces (view A))) (gap_of (view A)) ->
  length σ = S (total entry_size later) ->
  length τ = S (total entry_size later) ->
  length h = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let A' := sub_ty (up_sub (S (total entry_size later)) f) A in
  along self d (entries (sub_sg f (Sg d es))) (atom_of A' [Some 1])
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones) (sub f x) =
  sub_cel f (along self d es (atom_of A [Some 1]) σ τ h ones x).
Proof.
  intros base natural depth σlen τlen hlen es A'.
  destruct (substituted_carrier_cone f d later) as (suffix & sizes & mor_sizes).
  assert (split_n : base_of (view A') = Some ([var (total entry_size later)], sub (up_sub (S (total entry_size later)) f) Z)).
  { unfold A'. rewrite view_substitution. unfold sub_hom. cbn [base_of].
    rewrite base. cbn [option_map sub_args map sub tr_tm].
    change (Some ([up_sub (S (total entry_size later)) f (total entry_size later)],
      sub (up_sub (S (total entry_size later)) f) Z) =
      Some ([var (total entry_size later)], sub (up_sub (S (total entry_size later)) f) Z)).
    unfold up_sub. rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)).
    reflexivity. }
  unfold es in suffix |- *. rewrite suffix.
  rewrite (along_from_carrier self d later A Z) by assumption.
  rewrite (along_from_carrier _ _ _ _ (sub (up_sub (S (total entry_size later)) f) Z));
    try solve [rewrite ?sizes, ?mor_sizes, ?split_n; reflexivity];
    try solve [unfold sub_args; rewrite length_map, ?sizes, ?mor_sizes; assumption].
  unfold sub_args at 1 2.
  rewrite (map_last_nonempty (sub f) σ (var 0) (var 0)) by (intros ->; discriminate σlen).
  rewrite (map_last_nonempty (sub f) h (var 0) (var 0)) by (intros ->; discriminate hlen).
  assert (inst : sub_ty f (A[^ τ]) = A'[^ sub_args f τ]).
  { unfold A'. pose proof (subst_instantiated_type f τ A) as same. now rewrite τlen in same. }
  rewrite <- inst, view_substitution.
  assert (view_sub : forall g, base_of (view (sub_ty g A)) = Some (sub_args g [var (total entry_size later)], sub g Z)).
  { intros. rewrite view_substitution. unfold sub_hom. cbn [base_of]. now rewrite base. }
  specialize (view_sub (at_ τ)).
  change (base_of (view (A[^ τ])) = Some ([(var (total entry_size later))[! τ]], Z[! τ])) in view_sub.
  destruct (view (A[^ τ])) as [domain gap fs] eqn:hom. cbn [base_of] in view_sub. subst domain.
  symmetry. apply natural.
  pose proof (view_substitution (at_ τ) A) as same.
  rewrite hom in same.
  change (Hom (Some ([(var (total entry_size later))[!τ]], Z[!τ])) gap fs =
    sub_hom (at_ τ) (view A)) in same.
  assert (len : length fs = length (faces (view A))).
  { change (length (faces (Hom (Some ([(var (total entry_size later))[!τ]], Z[!τ])) gap fs)) =
      length (faces (view A))).
    rewrite same. unfold sub_hom. cbn [faces]. apply length_map. }
  assert (kind_gap : gap = gap_of (view A)).
  { change (gap_of (Hom (Some ([(var (total entry_size later))[!τ]], Z[!τ])) gap fs) = gap_of (view A)).
    now rewrite same. }
  now rewrite len,kind_gap.
Qed.

Lemma along_from_carrier_substitution self f d later A Z σ τ h ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length (faces (view A)) <= 1 ->
  gap_of (view A) <= 1 ->
  length σ = S (total entry_size later) ->
  length τ = S (total entry_size later) ->
  length h = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let A' := sub_ty (up_sub (S (total entry_size later)) f) A in
  along self d (entries (sub_sg f (Sg d es))) (atom_of A' [Some 1])
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones) (sub f x) =
  sub_cel f (along self d es (atom_of A [Some 1]) σ τ h ones x).
Proof.
  intros base depth gap.
  exact (along_from_carrier_substitution_with (fun n g => n <= 1 /\ g <= 1) self f d later A Z σ τ h ones x
    base unary_carrier_pre_substitution (conj depth gap)).
Qed.

Lemma carrier_signature_width last_fields measure :
  total measure (last_fields ++ [carrier]) = total measure last_fields + measure carrier.
Proof.
  induction last_fields as [|e later IH]; [cbn [app total]; lia|].
  cbn [app total]. now rewrite IH, Nat.add_assoc.
Qed.

Local Lemma renamed_carrier_atom n k later A Z :
  total entry_size later < n ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  wk_atom n k (atom_of A [Some 1]) = atom_of (ren_ty (wk_in n k) A) [Some 1].
Proof.
  intros inside base.
  assert (index : wk_in n k (total entry_size later) = total entry_size later).
  { unfold wk_in, up_ren. now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside). }
  unfold wk_atom, atom_of. cbn [atom_ty sources]. unfold inputs at 1.
  rewrite base. cbn [combine map]. fold ren.
  assert (source : ren (wk_in n k) (var (total entry_size later)) = var (total entry_size later)).
  { exact (f_equal var index). }
  cbn [fst snd]. rewrite source.
  unfold inputs. rewrite ren_ty_as_sub, view_substitution.
  unfold sub_hom. cbn [base_of]. rewrite base. cbn [option_map sub_args map sub tr_tm].
  now rewrite index.
Qed.

Lemma subst_vs_local f K start n :
  start + n <= K -> sub_args (up_sub K f) (vs start n) = vs start n.
Proof.
  unfold sub_args, vs. rewrite map_map. intros range. apply map_ext_in.
  intros i inside. apply in_seq in inside as [_ inside].
  change (up_sub K f i = var i). unfold up_sub.
  now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt i K) ltac:(lia)).
Qed.

Local Lemma wk_sg_as_sub k P : wk_sg k P = sub_sg (fun i => var (k + i)) P.
Proof. pose proof (ren_as_sub (Nat.add k) (gen P 0)) as same. now injection same. Qed.

Lemma gen_C_from_carrier_substitution_with (allowed : nat -> nat -> Prop) self f d later A Z σ ones :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  carrier_pre_substitution allowed ->
  allowed (length (faces (view A))) (gap_of (view A)) ->
  length σ = S (total entry_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  let m := total mor_size es in
  let K := n + m in
  sub_ty (up_sub K f) (gen_C self d es (atom_of A [Some 1]) σ ones) =
  gen_C self d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f σ) (sub_args f ones).
Proof.
  intros base natural depth σlen es n m K.
  assert (width_n : n = S (total entry_size later)).
  { unfold n, es. rewrite carrier_signature_width. cbn [entry_size]. lia. }
  assert (width_m : m = S (total mor_size later)).
  { unfold m, es. rewrite carrier_signature_width. cbn [mor_size]. lia. }
  assert (inside_n : total entry_size later < n) by lia.
  assert (inside_K : 0 < K) by (unfold K; lia).
  set (P := Sg d es).
  pose proof (substituted_signature_entry_size f P) as n'.
  pose proof (substituted_signature_mor_size f P) as m'.
  change (total entry_size (entries (sub_sg f P)) = n) in n'.
  change (total mor_size (entries (sub_sg f P)) = m) in m'.
  set (A' := sub_ty (up_sub n f) A).
  set (weakened := ren_ty (wk_in n K) A).
  assert (weakened_base : base_of (view weakened) =
    Some ([var (total entry_size later)], ren (wk_in n K) Z)).
  { unfold weakened. rewrite ren_ty_as_sub, view_substitution.
    unfold sub_hom. cbn [base_of]. rewrite base.
    unfold sub_args. cbn [option_map map sub tr_tm]. fold ren.
    unfold wk_in at 1. unfold up_ren at 1.
    now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside_n), (ren_as_sub (wk_in n K) Z). }
  assert (weakened_depth : allowed (length (faces (view weakened))) (gap_of (view weakened))).
  { unfold weakened. rewrite ren_ty_as_sub, view_substitution. unfold sub_hom.
    cbn [faces gap_of]. now rewrite length_map. }
  destruct (substituted_carrier_cone (fun i => var (K + i)) d later)
    as (weakened_carrier & weakened_n & weakened_m).
  rewrite <- wk_sg_as_sub in weakened_carrier, weakened_n, weakened_m.
  set (later_w := firstn (length later) (entries (wk_sg K P))).
  change (entries (wk_sg K P) = later_w ++ [carrier]) in weakened_carrier.
  change (total entry_size later_w = total entry_size later) in weakened_n.
  change (total mor_size later_w = total mor_size later) in weakened_m.
  set (subP := sub_sg f P).
  destruct (substituted_carrier_cone f d later) as (carrier' & width' & mor_width').
  set (later' := firstn (length later) (entries subP)).
  change (entries subP = later' ++ [carrier]) in carrier'.
  change (total entry_size later' = total entry_size later) in width'.
  assert (base' : base_of (view A') = Some ([var (total entry_size later')], sub (up_sub n f) Z)).
  { unfold A'. rewrite view_substitution. unfold sub_hom. cbn [base_of].
    rewrite base, width'. cbn [option_map sub_args map sub tr_tm].
    change (Some ([up_sub n f (total entry_size later)], sub (up_sub n f) Z) =
      Some ([var (total entry_size later)], sub (up_sub n f) Z)).
    unfold up_sub. now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside_n). }
  change (total entry_size (entries subP) = n) in n'.
  change (total mor_size (entries subP) = m) in m'.
  unfold gen_C. fold es P subP n m K. rewrite n', m'.
  change (n + m) with K. change (Sg d (entries subP)) with subP.
  rewrite (renamed_carrier_atom n K later A Z) by assumption.
  rewrite (renamed_carrier_atom n K later' A' (sub (up_sub n f) Z)) by
    (try assumption; now rewrite width').
  fold weakened.
  assert (σwlen : length (map (wk K) σ) = S (total entry_size later_w)).
  { now rewrite length_map, σlen, weakened_n. }
  assert (τwlen : length (vs m n) = S (total entry_size later_w)).
  { unfold vs. now rewrite length_map, length_seq, width_n, weakened_n. }
  assert (hwlen : length (vs 0 m) = S (total mor_size later_w)).
  { unfold vs. now rewrite length_map, length_seq, width_m, weakened_m. }
  assert (weakened_base' : base_of (view weakened) =
    Some ([var (total entry_size later_w)], ren (wk_in n K) Z)) by now rewrite weakened_n.
  pose proof (along_from_carrier_substitution_with allowed self (up_sub K f) d later_w weakened
    (ren (wk_in n K) Z) (map (wk K) σ) (vs m n) (vs 0 m) (map (wk K) ones) (var 0)
    weakened_base' natural weakened_depth σwlen τwlen hwlen) as along_sub.
  cbn zeta in along_sub.
  rewrite <- weakened_carrier in along_sub.
  assert (weakened_rebuilt : Sg d (entries (wk_sg K P)) = wk_sg K P) by reflexivity.
  rewrite weakened_rebuilt, subst_weakened_signature in along_sub.
  rewrite !subst_wk_args in along_sub.
  rewrite !subst_vs_local in along_sub by (unfold K; lia).
  assert (v0 : sub (up_sub K f) (var 0) = var 0).
  { change (up_sub K f 0 = var 0). unfold up_sub.
    now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside_K). }
  rewrite v0 in along_sub.
  assert (binder : sub_ty (up_sub (S (total entry_size later_w)) (up_sub K f)) weakened =
    ren_ty (wk_in n K) A').
  { unfold weakened, A'. rewrite weakened_n, <- width_n, <- subst_wk_in.
    apply sub_ty_agree_globally. apply up_sub_nested. }
  rewrite binder in along_sub.
  pose proof (f_equal (fun c => ty_of (hom_of c)) along_sub) as aligned.
  cbn beta in aligned. unfold sub_cel in aligned. cbn [hom_of] in aligned.
  rewrite ty_of_substitution in aligned.
  symmetry. exact aligned.
Qed.

Lemma gen_C_from_carrier_substitution self f d later A Z σ ones :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length (faces (view A)) <= 1 ->
  gap_of (view A) <= 1 ->
  length σ = S (total entry_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  let m := total mor_size es in
  let K := n + m in
  sub_ty (up_sub K f) (gen_C self d es (atom_of A [Some 1]) σ ones) =
  gen_C self d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f σ) (sub_args f ones).
Proof.
  intros base depth gap.
  exact (gen_C_from_carrier_substitution_with (fun n g => n <= 1 /\ g <= 1) self f d later A Z σ ones
    base unary_carrier_pre_substitution (conj depth gap)).
Qed.

Lemma point_of_from_carrier_substitution_with (allowed : nat -> nat -> Prop) self f d later A Z σ ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  carrier_pre_substitution allowed ->
  allowed (length (faces (view A))) (gap_of (view A)) ->
  length σ = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (point_of self d es (atom_of A [Some 1]) σ ones x) =
  point_of self d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f σ) (sub_args f ones) (sub f x).
Proof.
  intros base natural depth σlen oneslen es n.
  pose proof (along_from_carrier_substitution_with allowed self f d later A Z σ σ ones ones x
    base natural depth σlen σlen oneslen) as along_sub.
  unfold point_of. symmetry. unfold n, es.
  rewrite carrier_signature_width. cbn [entry_size]. rewrite Nat.add_1_r.
  exact (f_equal term along_sub).
Qed.

Lemma point_of_from_carrier_substitution self f d later A Z σ ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length (faces (view A)) <= 1 ->
  gap_of (view A) <= 1 ->
  length σ = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (point_of self d es (atom_of A [Some 1]) σ ones x) =
  point_of self d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f σ) (sub_args f ones) (sub f x).
Proof.
  intros base depth gap.
  exact (point_of_from_carrier_substitution_with (fun n g => n <= 1 /\ g <= 1) self f d later A Z σ ones x
    base unary_carrier_pre_substitution (conj depth gap)).
Qed.

Lemma one_at_from_carrier_substitution_with (allowed : nat -> nat -> Prop) self f d later A Z σ ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  carrier_pre_substitution allowed ->
  allowed (length (faces (view A))) (gap_of (view A)) ->
  length σ = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (one_at self d es (atom_of A [Some 1]) σ ones x) =
  one_at self d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f σ) (sub_args f ones) (sub f x).
Proof.
  intros base natural depth σlen oneslen es n.
  pose proof (gen_C_from_carrier_substitution_with allowed self f d later A Z σ ones base natural depth σlen) as type_sub.
  pose proof (point_of_from_carrier_substitution_with allowed self f d later A Z σ ones x base natural depth σlen oneslen) as point_sub.
  cbn zeta in type_sub, point_sub.
  unfold one_at. unfold n, es. set (a := atom_of A [Some 1]).
  rewrite <- type_sub, <- point_sub.
  reflexivity.
Qed.

Lemma one_at_from_carrier_substitution self f d later A Z σ ones x :
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length (faces (view A)) <= 1 ->
  gap_of (view A) <= 1 ->
  length σ = S (total entry_size later) ->
  length ones = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let n := total entry_size es in
  sub f (one_at self d es (atom_of A [Some 1]) σ ones x) =
  one_at self d (entries (sub_sg f (Sg d es))) (atom_of (sub_ty (up_sub n f) A) [Some 1])
    (sub_args f σ) (sub_args f ones) (sub f x).
Proof.
  intros base depth gap.
  exact (one_at_from_carrier_substitution_with (fun n g => n <= 1 /\ g <= 1) self f d later A Z σ ones x
    base unary_carrier_pre_substitution (conj depth gap)).
Qed.

(* The cones used by self-pull have one carrier. Every field is a multimap
   from that carrier, or a cell between those unary maps, and records that part. *)
Inductive carrier_cone : list entry -> Prop :=
| carrier_cone_base : carrier_cone [carrier]
| carrier_cone_field later A Z :
    carrier_cone (later ++ [carrier]) ->
    base_of (view A) = Some ([var (total entry_size later)], Z) ->
    length (faces (view A)) <= 1 ->
    gap_of (view A) <= 1 ->
    carrier_cone (field A [Some 1] :: later ++ [carrier]).

Lemma cone_ones_length es σ :
  carrier_cone es -> length σ = total entry_size es -> length (cone_ones es σ) = total mor_size es.
Proof.
  intros cone. revert σ.
  induction cone as [|later A Z cone IH base faces_ gap_]; intros [|x σ] size; try discriminate.
  - reflexivity.
  - cbn [total entry_size] in size. injection size as len.
    cbn [cone_ones length total mor_size]. now rewrite IH.
Qed.

Lemma cone_ones_substitution f d es σ :
  carrier_cone es -> length σ = total entry_size es ->
  sub_args f (cone_ones es σ) = cone_ones (entries (sub_sg f (Sg d es))) (sub_args f σ).
Proof.
  intros cone. revert σ.
  induction cone as [|later A Z cone IH base faces_ gap_]; intros [|x σ] size; try discriminate.
  - reflexivity.
  - set (es := later ++ [carrier]).
    assert (len : length σ = total entry_size es) by now injection size.
    assert (σlen : length σ = S (total entry_size later)).
    { rewrite len. unfold es. rewrite carrier_signature_width. cbn [entry_size]. lia. }
    assert (oneslen : length (cone_ones es σ) = S (total mor_size later)).
    { rewrite cone_ones_length by assumption. unfold es.
      rewrite carrier_signature_width. cbn [mor_size]. lia. }
    change (sub f (one_at no_self Last es (atom_of A [Some 1]) σ (cone_ones es σ) x) ::
      sub_args f (cone_ones es σ) =
      one_at no_self Last (entries (sub_sg f (Sg d es)))
        (atom_of (sub_ty (up_sub (total entry_size es) f) A) [Some 1])
        (sub_args f σ) (cone_ones (entries (sub_sg f (Sg d es))) (sub_args f σ)) (sub f x) ::
      cone_ones (entries (sub_sg f (Sg d es))) (sub_args f σ)).
    unfold es.
    rewrite (one_at_from_carrier_substitution no_self f Last later A Z σ (cone_ones (later ++ [carrier]) σ) x) by assumption.
    rewrite (IH σ len). reflexivity.
Qed.

Lemma pull_signature_carrier_cone E S_ X p u :
  carrier_cone (entries (pull_sg E S_ X p u)).
Proof.
  set (es := entries (pull_sg E S_ X p u)).
  eapply (carrier_cone_field [nth 1 es carrier; nth 2 es carrier]).
  - eapply (carrier_cone_field [nth 2 es carrier]).
    + eapply (carrier_cone_field []); [apply carrier_cone_base|reflexivity|apply Nat.le_0_l|apply Nat.le_0_l].
    + reflexivity.
    + apply Nat.le_0_l.
    + apply Nat.le_0_l.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma pull_signature_tail_carrier_cone E S_ X p u :
  carrier_cone (skipn 1 (entries (pull_sg E S_ X p u))).
Proof.
  assert (tail : forall es, carrier_cone es -> 1 < length es -> carrier_cone (skipn 1 es)).
  { intros es shape bound. destruct shape; [cbn in bound; lia|assumption]. }
  apply tail; [apply pull_signature_carrier_cone|].
  change (1 < 4). lia.
Qed.
