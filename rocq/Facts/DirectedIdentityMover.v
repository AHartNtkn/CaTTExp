(* Recursively specialize the directed mover from native identity action back to the original disk. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import DirectedMoverCoherence DirectedMoverDisk DirectedMoverSyntax SimultaneousWhiskArguments SimultaneousWhiskDisk ReflexivityEquality ReflexivityTemplate
  CompositionSubstitution ContractionReflexivityTyping ConeSubstitution PasteSubstitution SimultaneousWhiskDiskSyntax SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskTyping
  Substitution SubstitutionJudgment Presupposition WhiskSubstitution.
Import ListNotations.
Local Abbreviation disk := DirectedMoverDisk.mover_disk.

Local Definition unit_mover_hom g depth := set_gap g (view (tyat (disk g depth) 0)).
Local Definition unit_mover_image H t := term (pre (hd (var 0) (inputs H))
  (id_ob (hd (var 0) (inputs H))) (Cel H t)).
Local Definition mover_apply g depth args t :=
  let F := directed_mover g depth in
  coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) (t::args).
Local Definition unit_mover_annotation g depth args :=
  let C := disk g depth in
  let H := unit_mover_hom g depth in
  cell Eq g (tyat C 0)
    (mover_apply g depth (args H) (unit_mover_image H (var 0))) (var 0).
Local Definition unit_mover_comparison_at g depth args H t :=
  coh (disk g depth) (unit_mover_annotation g depth args)
    (t :: whisk_disk_arguments [] H).

Fixpoint identity_mover_arguments g depth H :=
  match depth with
  | 0 => [output H; hd (var 0) (inputs H)]
  | S depth =>
    let lower := upto depth H in
    let '(_,a,b) := nth depth (faces H) (To,var 0,var 0) in
    let prior := identity_mover_arguments g depth in
    [unit_mover_comparison_at g depth prior lower b;
     unit_mover_comparison_at g depth prior lower a;
     b;a;unit_mover_image lower b;unit_mover_image lower a] ++ prior lower
  end.

Definition identity_mover g depth H t :=
  mover_apply g depth (identity_mover_arguments g depth H) t.

Definition identity_mover_roundtrip g depth H t :=
  unit_mover_comparison_at g depth (identity_mover_arguments g depth) H t.

Local Lemma unit_mover_image_substitution f W X g fs t :
  let H := Hom (Some ([W],X)) g fs in
  sub f (unit_mover_image H t) = unit_mover_image (sub_hom f H) (sub f t).
Proof.
  cbv zeta. unfold unit_mover_image at 1. unfold pre.
  transitivity (term (sub_cel f (whisk [Some ([W],id_ob W)] None (Cel (Hom (Some ([W],X)) g fs) t)))).
  { reflexivity. }
  rewrite whisk_no_post_substitution by discriminate.
  cbn [sub_plugs map option_map sub_cel term hom_of inputs base_of hd].
  unfold unit_mover_image,pre.
  now rewrite subst_identity.
Qed.

Local Lemma unit_mover_disk_args_substitution f W X g fs :
  let H := Hom (Some ([W],X)) g fs in
  map (sub f) (whisk_disk_arguments [] H) = whisk_disk_arguments [] (sub_hom f H).
Proof.
  cbv zeta. unfold whisk_disk_arguments.
  cbn [map inputs output base_of plug_ob_args plug_map_args flat_map app].
  rewrite map_rev. f_equal.
  cbn [map]. now rewrite WhiskSubstitution.sub_face_args.
Qed.

Local Lemma unit_mover_comparison_substitution f g depth args W X gap fs t :
  let H := Hom (Some ([W],X)) gap fs in
  sub f (unit_mover_comparison_at g depth args H t) =
  unit_mover_comparison_at g depth args (sub_hom f H) (sub f t).
Proof.
  cbv zeta. unfold unit_mover_comparison_at,sub. cbn [tr_tm map].
  now rewrite unit_mover_disk_args_substitution.
Qed.

Theorem identity_mover_arguments_substitution f g depth W X gap fs :
  depth <= length fs ->
  let H := Hom (Some ([W],X)) gap fs in
  map (sub f) (identity_mover_arguments g depth H) =
  identity_mover_arguments g depth (sub_hom f H).
Proof.
  revert fs. induction depth as [|depth IH]; intros fs sufficient; cbv zeta.
  - reflexivity.
  - assert (inside : depth < length fs) by lia.
    set (H := Hom (Some ([W],X)) gap fs).
    assert (face : nth depth (faces (sub_hom f H)) (To,var 0,var 0) =
      let '(k,a,b) := nth depth fs (To,var 0,var 0) in (k, sub f a, sub f b)).
    { set (F := fun p : (kind * tm * tm)%type => let '(k,a,b) := p in (k,sub f a,sub f b)).
      change (nth depth (map F fs) (To,var 0,var 0) = F (nth depth fs (To,var 0,var 0))).
      rewrite (nth_indep (map F fs) (To,var 0,var 0) (F (To,var 0,var 0))) by (rewrite length_map; exact inside).
      apply map_nth. }
    cbn [identity_mover_arguments]. fold H. rewrite face.
    change (nth depth (faces H) (To,var 0,var 0)) with (nth depth fs (To,var 0,var 0)).
    destruct (nth depth fs (To,var 0,var 0)) as [[k a] b].
    rewrite <- subst_hom_upto.
    cbn [map app].
    change (upto depth H) with (Hom (Some ([W],X)) gap (firstn depth fs)).
    rewrite !unit_mover_comparison_substitution, !unit_mover_image_substitution.
    rewrite IH by (rewrite length_firstn; lia). reflexivity.
Qed.

Local Lemma identity_mover_disk_shape W X g fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  whisk_disk_context [] (Hom (Some ([W],X)) g fs) = disk g (length fs).
Proof.
  induction fs as [|[[k a] b] fs IH] using rev_ind; [reflexivity|].
  intro directed. apply Forall_app in directed as [lower sole].
  pose proof (Forall_inv sole) as shape. cbn in shape. subst k.
  apply IH in lower.
  assert (head : whisk_disk_type [] (Hom (Some ([W],X)) g fs) = DirectedMoverDisk.mover_disk_top g (length fs)).
  { exact (f_equal (hd star) lower). }
  rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
  change (whisk_disk_context [] (with_face (Hom (Some ([W],X)) g fs) To a b) = disk g (S (length fs))).
  rewrite whisk_disk_context_snoc.
  rewrite (Logic.proj2 (DirectedMoverDisk.mover_raw_snoc g (length fs))),
    (Logic.proj1 (DirectedMoverDisk.mover_raw_snoc g (length fs))).
  now rewrite lower,head.
Qed.

Local Lemma identity_mover_raw_instance Sigma Gamma W X g fs t :
  derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) g fs))) ->
  derivable Sigma (j_tm Gamma t (ty_of (Hom (Some ([W],X)) g fs))) ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some ([W],X)) g fs in
  let s := t :: whisk_disk_arguments [] H in
  sub_ty (at_ s) (tyat (disk g (length fs)) 0) = ty_of H.
Proof.
  intros formed typed kinds H s.
  destruct (whisk_disk_arguments_typed Sigma Gamma [W] X g fs [] t formed typed
    (typed_plugs_done Sigma Gamma [W])) as [_ instance].
  rewrite <- identity_mover_disk_shape with (W:=W) (X:=X) (fs:=fs) by exact kinds.
  change (sub_ty (at_ s) (wk_ty 1 (whisk_disk_type [] H)) = ty_of H).
  unfold s. rewrite DirectedMoverSyntax.mover_drop_input. exact instance.
Qed.

Local Lemma identity_mover_hom_instance Sigma Gamma W X g fs t :
  derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) g fs))) ->
  derivable Sigma (j_tm Gamma t (ty_of (Hom (Some ([W],X)) g fs))) ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some ([W],X)) g fs in
  let s := t :: whisk_disk_arguments [] H in
  sub_hom (at_ s) (unit_mover_hom g (length fs)) = H.
Proof.
  intros formed typed kinds H s.
  assert (exact_type : sub_ty (at_ s) (tyat (disk g (length fs)) 0) = ty_of H)
    by exact (identity_mover_raw_instance Sigma Gamma W X g fs t formed typed kinds).
  unfold unit_mover_hom.
  change (set_gap g (sub_hom (at_ s) (view (tyat (disk g (length fs)) 0))) = H).
  rewrite <- view_substitution,exact_type.
  unfold H. destruct fs as [|face fs]; [reflexivity|].
  rewrite (positive_view_ty_of (Hom (Some ([W],X)) g (face::fs))) by (cbn [dim faces length]; lia). reflexivity.
Qed.

Local Lemma identity_mover_viewed_faces A :
  all_to A -> operation_free_ty A ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces (view A)) /\
  Forall operation_free (face_args (view A)).
Proof.
  induction A as [|Xs Z|k g A IH x y]; cbn [all_to]; intros directed free.
  - contradiction.
  - now split; constructor.
  - destruct directed as [-> directed].
    inversion free as [| |? ? ? ? ? afree xfree yfree]; subst.
    destruct (IH directed afree) as [lower args].
    cbn [view faces]. split.
    + apply Forall_app. split; [exact lower|now constructor].
    + unfold face_args in *. cbn [view faces]. rewrite flat_map_app.
      apply Forall_app. split; [exact args|now repeat constructor].
Qed.

Local Lemma unit_mover_hom_profile g depth :
  let C := disk g depth in
  exists fs,
    unit_mover_hom g depth =
      Hom (Some ([var (length C-1)],var (length C-2))) g fs /\
    length fs = depth /\
    Forall (fun f : kind * tm * tm => fst (fst f) = To) fs /\
    Forall operation_free (face_args (unit_mover_hom g depth)).
Proof.
  intro C. set (A := tyat C 0).
  destruct (DirectedMoverDiskValue.mover_disk_ground_profile g depth) as [base [directed shape]].
  cbv zeta in base,directed,shape. fold C A in base,directed,shape.
  assert (free : operation_free_ty A).
  { unfold A,C. change (operation_free_ty (wk_ty 1 (DirectedMoverDisk.mover_disk_top g depth))).
    unfold wk_ty. apply operation_free_type_renaming.
    pose proof (whisk_disk_context_free [var 0] (var 1) g
      (repeat (To,var 0,var 0) depth) []) as ctx.
    exact (Forall_inv ctx). }
  destruct (identity_mover_viewed_faces A directed free) as [kinds args].
  exists (faces (view A)). split.
  - unfold unit_mover_hom. fold C A. unfold set_gap. now rewrite base.
  - assert (dimensions : forall T, length (faces (view T)) = levels T).
    { induction T; cbn [view faces levels]; try reflexivity. rewrite length_app,IHT. cbn [length]. lia. }
    split; [now rewrite dimensions|now split].
Qed.

Local Lemma identity_mover_roundtrip_instance Sigma Gamma W X g fs t :
  derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) g fs))) ->
  derivable Sigma (j_tm Gamma t (ty_of (Hom (Some ([W],X)) g fs))) ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some ([W],X)) g fs in
  let d := length fs in
  let s := t :: whisk_disk_arguments [] H in
  (unit_mover_annotation g d (identity_mover_arguments g d))[^ s] =
    cell Eq g (ty_of H) (identity_mover g d H (unit_mover_image H t)) t.
Proof.
  intros formed typed kinds H d s.
  pose proof (identity_mover_raw_instance Sigma Gamma W X g fs t formed typed kinds) as raw.
  pose proof (identity_mover_hom_instance Sigma Gamma W X g fs t formed typed kinds) as hom.
  cbv zeta in raw,hom. fold d H s in raw,hom.
  unfold unit_mover_annotation.
  change (cell Eq g (sub_ty (at_ s) (tyat (disk g d) 0))
    (sub (at_ s) (mover_apply g d (identity_mover_arguments g d (unit_mover_hom g d))
      (unit_mover_image (unit_mover_hom g d) (var 0)))) t =
    cell Eq g (ty_of H) (identity_mover g d H (unit_mover_image H t)) t).
  rewrite raw.
  destruct (unit_mover_hom_profile g d) as (gs & profile & width & _).
  unfold mover_apply at 1. cbn [sub tr_tm map].
  rewrite profile,unit_mover_image_substitution,identity_mover_arguments_substitution by lia.
  rewrite <- profile,hom. reflexivity.
Qed.

Local Definition unit_mover_image_type H :=
  ty_of (whisk_result_hom [Some ([hd (var 0) (inputs H)],id_ob (hd (var 0) (inputs H)))] H).

Local Lemma unit_mover_image_type_snoc W X g fs a b :
  g <= 1 ->
  let H := Hom (Some ([W],X)) g fs in
  unit_mover_image_type (with_face H To a b) =
  cell To g (unit_mover_image_type H) (unit_mover_image H a) (unit_mover_image H b).
Proof.
  intros gap H. unfold unit_mover_image_type,unit_mover_image,pre.
  change (ty_of (whisk_result_hom [Some ([W],id_ob W)] (with_face H To a b)) =
    cell To g (ty_of (whisk_result_hom [Some ([W],id_ob W)] H))
      (term (whisk [Some ([W],id_ob W)] None (Cel H a)))
      (term (whisk [Some ([W],id_ob W)] None (Cel H b)))).
  rewrite whisk_result_type_snoc.
  assert (side : whisk_result_gap [Some ([W],id_ob W)] H = g).
  { destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  now rewrite side.
Qed.

Local Lemma identity_mover_arguments_snoc W X g fs a b :
  let d := length fs in let H := Hom (Some ([W],X)) g fs in
  identity_mover_arguments g (S d) (with_face H To a b) =
    [identity_mover_roundtrip g d H b; identity_mover_roundtrip g d H a;
     b;a;unit_mover_image H b;unit_mover_image H a] ++ identity_mover_arguments g d H.
Proof.
  intros d H.
  cbn [identity_mover_arguments].
  change (nth d (fs++[(To,a,b)]) (To,var 0,var 0)) with
    (nth d (faces (with_face H To a b)) (To,var 0,var 0)).
  assert (top : nth d (faces (with_face H To a b)) (To,var 0,var 0) = (To,a,b)).
  { unfold H,d,with_face. cbn [faces]. rewrite app_nth2 by lia. now rewrite Nat.sub_diag. }
  assert (prefix : upto d (with_face H To a b) = H).
  { unfold H,d,upto,with_face. cbn [base_of gap_of faces].
    rewrite firstn_app,firstn_all,Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r. }
  now rewrite top,prefix.
Qed.

Theorem identity_mover_argument_types W X g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let d := length fs in let H := Hom (Some ([W],X)) g fs in
  let F := directed_mover g d in let s := identity_mover_arguments g d H in
  (mover_source F)[^ s] = unit_mover_image_type H /\ (mover_target F)[^ s] = ty_of H.
Proof.
  intros gap. induction fs as [|[[k a] b] fs IH] using rev_ind; [now split|].
  intro kinds. apply Forall_app in kinds as [lk hk].
  pose proof (Forall_inv hk) as kind. cbn in kind. subst k.
  destruct (IH lk) as [source target]. cbv zeta in *.
  rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
  set (d := length fs).
  set (H := Hom (Some ([W],X)) g fs).
  set (F := directed_mover g d).
  set (s := identity_mover_arguments g d H).
  fold d H F s in source,target.
  change ((mover_source (directed_mover_extend g F))[^ identity_mover_arguments g (S d) (with_face H To a b)] =
    unit_mover_image_type (with_face H To a b) /\
    (mover_target (directed_mover_extend g F))[^ identity_mover_arguments g (S d) (with_face H To a b)] =
    ty_of (with_face H To a b)).
  pose proof (identity_mover_arguments_snoc W X g fs a b) as args.
  cbv zeta in args. fold d H s in args. rewrite args.
  pose proof (unit_mover_image_type_snoc W X g fs a b gap) as action.
  cbv zeta in action. fold H in action. rewrite action.
  rewrite reflexivity_type_add_face.
  set (P := [identity_mover_roundtrip g d H b;identity_mover_roundtrip g d H a;b;a;
    unit_mover_image H b;unit_mover_image H a]).
  change (cell To g ((wk_ty (length P) (mover_source F))[^ (P++s)])
      (unit_mover_image H a) (unit_mover_image H b) =
      cell To g (unit_mover_image_type H) (unit_mover_image H a) (unit_mover_image H b) /\
    cell To g ((wk_ty (length P) (mover_target F))[^ (P++s)]) a b =
      cell To g (ty_of H) a b).
  now rewrite !reflexivity_substitute_outer,source,target.
Qed.

Local Lemma mover_suffix_lookup prefix s i :
  at_ (prefix++s) (length prefix+i) = at_ s i.
Proof.
  unfold at_. rewrite length_app,app_nth2 by lia.
  now replace (length prefix+i-length prefix) with i by lia;
    replace (length prefix+i-(length prefix+length s)) with (i-length s) by lia.
Qed.

Local Lemma mover_suffix_values prefix s :
  map (sub (at_ (prefix++s))) (vs (length prefix) (length s)) = s.
Proof.
  unfold vs. rewrite map_map.
  set (f := fun i => sub (at_ (prefix++s)) (var i)).
  change (map f (seq (length prefix) (length s)) = s).
  apply nth_ext with (d:=var 0) (d':=var 0).
  - now rewrite length_map,length_seq.
  - intros i bound. rewrite length_map,length_seq in bound.
    rewrite (nth_indep (map f (seq (length prefix) (length s))) (var 0) (f 0))
      by now rewrite length_map,length_seq.
    rewrite map_nth,seq_nth by lia.
    change (at_ (prefix++s) (length prefix+i) = nth i s (var 0)).
    rewrite mover_suffix_lookup.
    unfold at_. apply nth_indep. exact bound.
Qed.

Local Lemma mover_apply_instance F z len prefix s :
  length prefix = len -> length s = length (mover_context F) -> z < len ->
  sub (at_ (prefix++s)) (directed_move_in_frame F (var z) len) =
  coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F))
    (nth z prefix (var 0)::s).
Proof.
  intros <- width inside.
  unfold directed_move_in_frame,sub. rewrite <- width. cbn [tr_tm map].
  rewrite mover_suffix_values.
  change (coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) (at_ (prefix++s) z::s) =
    coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) (nth z prefix (var 0)::s)).
  assert (first : at_ (prefix++s) z = nth z prefix (var 0)).
  { unfold at_. rewrite app_nth1 by exact inside. now apply nth_indep. }
  now rewrite first.
Qed.

Theorem identity_mover_extend_arguments Sigma Gamma W X g fs a b :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let d := length fs in let H := Hom (Some ([W],X)) g fs in
  let F := directed_mover g d in let s := identity_mover_arguments g d H in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  derivable Sigma (j_tm Gamma a (ty_of H)) ->
  derivable Sigma (j_tm Gamma b (ty_of H)) ->
  derivable Sigma (j_tm Gamma (unit_mover_image H a) (unit_mover_image_type H)) ->
  derivable Sigma (j_tm Gamma (unit_mover_image H b) (unit_mover_image_type H)) ->
  derivable Sigma (j_tm Gamma (identity_mover_roundtrip g d H a)
    (cell Eq g (ty_of H) (identity_mover g d H (unit_mover_image H a)) a)) ->
  derivable Sigma (j_tm Gamma (identity_mover_roundtrip g d H b)
    (cell Eq g (ty_of H) (identity_mover g d H (unit_mover_image H b)) b)) ->
  derivable Sigma (j_sub Gamma (identity_mover_arguments g (S d) (with_face H To a b))
    (mover_context (directed_mover g (S d)))).
Proof.
  intros checked gap kinds d H F s typed atype bt wa wb qa qb.
  pose proof (identity_mover_argument_types W X g fs gap kinds) as [source target].
  cbv zeta in source,target. fold d H F s in source,target.
  destruct (directed_mover_formed Sigma g (S d) checked gap) as [formed _].
  apply substitution_iff in typed as [_ typed].
  pose proof (arguments_length _ _ _ _ typed) as width.
  pose proof (identity_mover_arguments_snoc W X g fs a b) as snoc.
  cbv zeta in snoc. fold d H s in snoc. rewrite snoc.
  apply substitution_iff. split.
  - exact (type_context _ _ _ formed).
  - set (A := mover_source F). set (B := mover_target F).
    set (p := cell Eq g (wk_ty 4 B) (directed_move_in_frame F (var 3) 4) (var 1)).
    set (q := cell Eq g (wk_ty 5 B) (directed_move_in_frame F (var 3) 5) (var 1)).
    set (a' := unit_mover_image H a). set (b' := unit_mover_image H b).
    set (alpha := identity_mover_roundtrip g d H a). set (beta := identity_mover_roundtrip g d H b).
    set (P4 := [b;a;b';a']).
    set (P5 := alpha::P4).
    change (derivable Sigma (j_args Gamma (beta::P5++s)
      (q::p::wk_ty 3 B::wk_ty 2 B::wk_ty 1 A::A::mover_context F))).
    assert (p_arg : derivable Sigma (j_tm Gamma alpha (p[^ (P4++s)]))).
    { unfold p. change (derivable Sigma (j_tm Gamma alpha (cell Eq g
        ((wk_ty (length P4) B)[^ (P4++s)])
        (sub (at_ (P4++s)) (directed_move_in_frame F (var 3) 4)) a))).
      unfold B. rewrite reflexivity_substitute_outer,target,mover_apply_instance by (try exact width; reflexivity || lia).
      exact qa. }
    assert (q_arg : derivable Sigma (j_tm Gamma beta (q[^ (P5++s)]))).
    { unfold q. change (derivable Sigma (j_tm Gamma beta (cell Eq g
        ((wk_ty (length P5) B)[^ (P5++s)])
        (sub (at_ (P5++s)) (directed_move_in_frame F (var 3) 5)) b))).
      unfold B. rewrite reflexivity_substitute_outer,target,mover_apply_instance by (try exact width; reflexivity || lia).
      exact qb. }
    apply arguments_ext_iff. split; [|exact q_arg].
    apply arguments_ext_iff. split; [|exact p_arg].
    change (derivable Sigma (j_args Gamma (b::a::b'::a'::s) (wk_ty 3 B::wk_ty 2 B::wk_ty 1 A::A::mover_context F))).
    apply arguments_ext_iff. split.
    + apply arguments_ext_iff. split.
      * apply arguments_ext_iff. split.
        -- apply arguments_ext_iff. split; [exact typed|]. unfold A. now rewrite source.
        -- change (derivable Sigma (j_tm Gamma b' ((wk_ty (length [a']) A)[^ ([a']++s)]))).
           unfold A. now rewrite reflexivity_substitute_outer,source.
      * change (derivable Sigma (j_tm Gamma a ((wk_ty (length [b';a']) B)[^ ([b';a']++s)]))).
        unfold B. now rewrite reflexivity_substitute_outer,target.
    + change (derivable Sigma (j_tm Gamma b ((wk_ty (length [a;b';a']) B)[^ ([a;b';a']++s)]))).
      unfold B. now rewrite reflexivity_substitute_outer,target.
Qed.
