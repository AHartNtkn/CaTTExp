(* Source and target types of the mover over an arbitrary native carrier map. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelCarriedPrefix ConeSubstitution WhiskSubstitution AbsoluteParallelSampleObservation AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta
  AbsoluteTerminalIdentity ReflexivityTemplate
  SimultaneousWhiskDiskSyntax.
Import ListNotations.

Definition absolute_mover_raw_type g k C s := (absolute_parallel_first_ty g k C)[^s].

Definition absolute_mover_raw_hom g k C s := set_gap g (view (absolute_mover_raw_type g k C s)).

Definition absolute_mover_image g k C tau W h x :=
  term (pre W h (Cel (absolute_mover_raw_hom g k C tau) x)).

Definition absolute_mover_image_type g k C tau W h :=
  ty_of (whisk_result_hom [Some ([W],h)] (absolute_mover_raw_hom g k C tau)).

Local Lemma absolute_mover_raw_hom_base g C U :
  absolute_mover_raw_hom g 0 C [U] = Hom (Some ([U],C)) g [].
Proof.
  unfold absolute_mover_raw_hom,absolute_mover_raw_type.
  now rewrite AbsolutePositiveDelta.parallel_first_instance by reflexivity.
Qed.

Local Lemma absolute_mover_raw_hom_succ g k C s x y :
  length s = 1+2*k ->
  absolute_mover_raw_hom g (S k) C (y::x::s) =
    with_face (absolute_mover_raw_hom g k C s) To x y.
Proof.
  intro width. unfold absolute_mover_raw_hom,absolute_mover_raw_type.
  rewrite terminal_pair_type by assumption. reflexivity.
Qed.

Local Lemma absolute_mover_raw_hom_base_data g k C s :
  length s = 1+2*k ->
  base_of (absolute_mover_raw_hom g k C s) = Some ([last s (var 0)],C).
Proof.
  revert s. induction k as [|k IH]; intro s.
  - destruct s as [|U [|a tail]]; try discriminate.
    intros _. now rewrite absolute_mover_raw_hom_base.
  - intros width. destruct s as [|y [|x tail]]; cbn [length] in width; try lia.
    rewrite absolute_mover_raw_hom_succ by lia.
    change (base_of (absolute_mover_raw_hom g k C tail) = Some ([last (y::x::tail) (var 0)],C)).
    rewrite IH by lia. destruct tail; [cbn [length] in width; lia|reflexivity].
Qed.

Local Lemma absolute_mover_raw_hom_is_raw g k C s :
  length s = 1+2*k -> ty_of (absolute_mover_raw_hom g k C s) = absolute_mover_raw_type g k C s.
Proof.
  revert s. induction k as [|k IH]; intro s.
  - destruct s as [|U [|a tail]]; try discriminate.
    intros _. rewrite absolute_mover_raw_hom_base. unfold absolute_mover_raw_type.
    now rewrite AbsolutePositiveDelta.parallel_first_instance by reflexivity.
  - intros width. destruct s as [|y [|x tail]]; cbn [length] in width; try lia.
    rewrite absolute_mover_raw_hom_succ by lia.
    rewrite ReflexivityTemplate.reflexivity_type_add_face, IH by lia.
    unfold absolute_mover_raw_type. rewrite terminal_pair_type by lia. reflexivity.
Qed.

Local Lemma absolute_mover_image_succ g k C s W h a b :
  g <= 1 -> length s = 1+2*k ->
  absolute_mover_image_type g (S k) C (b::a::s) W h =
    cell To g (absolute_mover_image_type g k C s W h)
      (absolute_mover_image g k C s W h a) (absolute_mover_image g k C s W h b).
Proof.
  intros gap width. unfold absolute_mover_image_type at 1.
  rewrite absolute_mover_raw_hom_succ, whisk_result_type_snoc by assumption.
  unfold absolute_mover_image,absolute_mover_image_type,pre.
  set (H := absolute_mover_raw_hom g k C s). fold H.
  assert (native_gap : whisk_result_gap [Some ([W],h)] H = g).
  { pose proof (absolute_mover_raw_hom_base_data g k C s width) as base. fold H in base.
    unfold whisk_result_gap,inputs. rewrite base.
    assert (gf : gap_of H = g) by reflexivity. rewrite gf.
    destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  now rewrite native_gap.
Qed.

Local Lemma absolute_mover_image_base g C U W h :
  absolute_mover_image_type g 0 C [U] W h = maps [W] C.
Proof.
  unfold absolute_mover_image_type. rewrite absolute_mover_raw_hom_base. reflexivity.
Qed.

Definition absolute_mover_observation_gap g k := match k with 0 => 1 | S _ => g end.

Local Lemma absolute_mover_native_positive_view g k C tau :
  0 < k -> length tau = 1 + 2*k ->
  view (absolute_mover_raw_type g k C tau) = absolute_mover_raw_hom g k C tau.
Proof.
  intros pos width. destruct k as [|k]; [lia|].
  destruct tau as [|b [|a tau]]; cbn [length] in width; try lia.
  unfold absolute_mover_raw_hom,absolute_mover_raw_type. rewrite terminal_pair_type by lia.
  reflexivity.
Qed.

Lemma absolute_mover_image_matches_native g k C tau W h x :
  g <= 1 -> length tau = 1+2*k ->
  let z := pre W h (Cel (view (absolute_mover_raw_type g k C tau)) x) in
  ty_of (hom_of z) = absolute_mover_image_type g k C tau W h /\
  term z = absolute_mover_image g k C tau W h x.
Proof.
  intros gap width z.
  destruct k as [|k].
  - destruct tau as [|U [|a tau]]; try discriminate.
    unfold z,absolute_mover_raw_type,absolute_mover_image,absolute_mover_image_type.
    rewrite absolute_mover_raw_hom_base, AbsolutePositiveDelta.parallel_first_instance by reflexivity.
    destruct g as [|[|g]]; [split; reflexivity|split; reflexivity|lia].
  - assert (positive : 0 < S k) by lia.
    unfold z. rewrite absolute_mover_native_positive_view by assumption.
    split; [|reflexivity].
    unfold pre,absolute_mover_image_type.
    destruct (absolute_mover_raw_hom g (S k) C tau) as [[[xs X]|] j fs] eqn:raw.
    + now rewrite whisk_disk_exact by reflexivity.
    + pose proof (absolute_mover_raw_hom_base_data g (S k) C tau width) as base.
      rewrite raw in base. discriminate.
Qed.

Lemma absolute_mover_image_equality g k C tau W h x y :
  g <= 1 -> length tau = 1+2*k ->
  let A := absolute_mover_image_type g k C tau W h in
  eqT A x y = cell Eq (absolute_mover_observation_gap g k) A x y.
Proof.
  intros gap width A. destruct k as [|k].
  - destruct tau as [|U [|a tau]]; try discriminate.
    unfold A. rewrite absolute_mover_image_base. reflexivity.
  - unfold A,absolute_mover_image_type.
    set (H := absolute_mover_raw_hom g (S k) C tau).
    assert (positive : 0 < dim H).
    { unfold H. destruct tau as [|b [|a tau]]; cbn [length] in width; try lia.
      rewrite absolute_mover_raw_hom_succ by lia.
      unfold dim,with_face. cbn [faces]. rewrite length_app. cbn [length]. lia. }
    rewrite AbsoluteParallelSampleObservation.positive_whisk_equality by exact positive.
    assert (base : base_of H = Some ([last tau (var 0)],C)) by now apply absolute_mover_raw_hom_base_data.
    unfold whisk_result_gap,inputs. rewrite base.
    change (gap_of H) with g. destruct g as [|[|g]]; [reflexivity|reflexivity|lia].
Qed.

Local Lemma absolute_mover_raw_type_substitution rho g k C s :
  length s = 1+2*k ->
  sub_ty rho (absolute_mover_raw_type g k C s) =
  absolute_mover_raw_type g k (sub rho C) (map (sub rho) s).
Proof.
  intro width. unfold absolute_mover_raw_type.
  rewrite ConeSubstitution.subst_instantiated_type.
  pose proof (AbsoluteParallelCarriedPrefix.absolute_adjacent_annotation_substitution rho g k C true) as shape.
  change (sub_ty (up_sub (sg_size (parallel_sg g k C)) rho) (absolute_parallel_first_ty g k C)
    = absolute_parallel_first_ty g k (sub rho C)) in shape.
  rewrite AbsoluteParallelTyping.parallel_size in shape. now rewrite width, shape.
Qed.

Local Lemma absolute_mover_hom_substitution rho g k C tau :
  length tau = 1+2*k ->
  sub_hom rho (absolute_mover_raw_hom g k C tau) =
  absolute_mover_raw_hom g k (sub rho C) (map (sub rho) tau).
Proof.
  intro width. unfold absolute_mover_raw_hom.
  rewrite <- absolute_mover_raw_type_substitution by exact width.
  rewrite ConeSubstitution.view_substitution. reflexivity.
Qed.

Lemma absolute_mover_image_substitution rho g k C tau W h x :
  length tau = 1+2*k ->
  sub rho (absolute_mover_image g k C tau W h x) =
  absolute_mover_image g k (sub rho C) (map (sub rho) tau) (sub rho W) (sub rho h) (sub rho x).
Proof.
  intro width. unfold absolute_mover_image,pre.
  set (H := absolute_mover_raw_hom g k C tau).
  assert (base : base_of H <> None) by (unfold H; rewrite absolute_mover_raw_hom_base_data by exact width; discriminate).
  pose proof (whisk_no_post_substitution rho [Some ([W],h)] H x base) as shape.
  apply (f_equal term) in shape. cbn [sub_cel term sub_plugs map] in shape.
  unfold H in shape. now rewrite absolute_mover_hom_substitution in shape.
Qed.

Lemma absolute_mover_image_type_substitution rho g k C tau W h :
  length tau = 1+2*k ->
  sub_ty rho (absolute_mover_image_type g k C tau W h) =
  absolute_mover_image_type g k (sub rho C) (map (sub rho) tau) (sub rho W) (sub rho h).
Proof.
  intro width. unfold absolute_mover_image_type.
  set (H := absolute_mover_raw_hom g k C tau).
  assert (base : base_of H <> None) by (unfold H; rewrite absolute_mover_raw_hom_base_data by exact width; discriminate).
  rewrite <- ConeSubstitution.ty_of_substitution. rewrite whisk_result_hom_substitution by exact base.
  unfold H. now rewrite absolute_mover_hom_substitution.
Qed.
