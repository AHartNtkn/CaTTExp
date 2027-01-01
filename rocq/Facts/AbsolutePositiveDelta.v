(* Form the exact raw absolute diagonal into the directed parallel telescope. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping DirectedIdentityTyping NamedTermSubstitution PasteSubstitution ConeSubstitution
  LiftCarrierFormation ProductProjectionTyping ResidualFormation EqualityTelescopeFormation Presupposition ConePartsSubstitution RuleWidths JudgmentPresentations PlacesAmbientSyntax ResultTypeFormation
  ReflexivityTemplate SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Local Lemma pair_arguments Sigma Gamma g k C s x y :
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  derivable Sigma (j_tm Gamma x ((absolute_parallel_first_ty g k C)[^s])) ->
  derivable Sigma (j_tm Gamma y ((absolute_parallel_first_ty g k C)[^s])) ->
  derivable Sigma (j_args Gamma (y::x::s) (sg_ctx (entries (parallel_sg g (S k) C)))).
Proof.
  intros prefix xt yt. rewrite absolute_parallel_entries_step.
  change (derivable Sigma (j_args Gamma (y::x::s)
    (absolute_parallel_second_ty g k C :: absolute_parallel_first_ty g k C ::
      sg_ctx (entries (parallel_sg g k C))))).
  apply arguments_ext_iff. split.
  - now apply arguments_ext_iff.
  - rewrite absolute_parallel_second_level.
    exact (eq_rect _ (fun A => derivable Sigma (j_tm Gamma y A)) yt _
      (eq_sym (ContractionReflexivityTyping.reflexivity_substitute_outer
        (absolute_parallel_first_ty g k C) [x] s))).
Qed.

Local Lemma parallel_first_instance g k C s :
  length s = 1+2*k ->
  (absolute_parallel_first_ty g k C)[^s] =
  level_ty g k (at_ s (2*k)) C
    (fun j => (at_ s (2*k-1-2*j), at_ s (2*k-2-2*j))).
Proof.
  intro width.
  rewrite absolute_parallel_first_level, AbsoluteParallelSyntax.level_type_substitution.
  change (sub (at_ s) (var (2*k))) with (at_ s (2*k)).
  rewrite <- width, SourceSubstitution.subst_args_cancel_wk.
  reflexivity.
Qed.

Local Lemma gen_prefix_length g k C :
  length (absolute_cell_prefix g k C) = 1+2*k.
Proof. unfold absolute_cell_prefix. now rewrite length_map,length_rev,length_seq. Qed.

Local Lemma nth_cell_prefix g k C i :
  i < 1+2*k ->
  at_ (absolute_cell_prefix g k C) i = gen (cell_sg g k C) (2*k-i).
Proof.
  intro inside. unfold absolute_cell_prefix,at_.
  rewrite (nth_indep _ _ (gen (cell_sg g k C) 0)) by
    (now rewrite length_map,length_rev,length_seq).
  rewrite map_nth,rev_nth by (now rewrite length_seq).
  rewrite length_seq,seq_nth by lia.
  f_equal; lia.
Qed.

Local Lemma directed_level_hom g k W C endpoints :
  level_ty g k W C endpoints =
  ty_of (Hom (Some ([W],C)) g
    (map (fun j => (To,fst (endpoints j),snd (endpoints j))) (seq 0 k))).
Proof.
  induction k as [|k IH]; [reflexivity|].
  rewrite seq_S,map_app. cbn [map].
  change (level_ty g (S k) W C endpoints =
    ty_of (with_face (Hom (Some ([W],C)) g
      (map (fun j => (To,fst (endpoints j),snd (endpoints j))) (seq 0 k)))
      To (fst (endpoints k)) (snd (endpoints k)))).
  rewrite ReflexivityTemplate.reflexivity_type_add_face. cbn [level_ty].
  now rewrite <- IH.
Qed.

Local Lemma directed_level_all_to g k W C endpoints :
  all_to (level_ty g k W C endpoints).
Proof. induction k; cbn [level_ty all_to]; auto. Qed.

Local Lemma prefix_at_ends g k C j :
  j < k ->
  (at_ (absolute_cell_prefix g k C) (2*k-1-2*j),
   at_ (absolute_cell_prefix g k C) (2*k-2-2*j)) = ends g k C j.
Proof.
  intro inside. rewrite !nth_cell_prefix by lia. unfold ends.
  replace (2*k-(2*k-1-2*j)) with (2*j+1) by lia.
  now replace (2*k-(2*k-2-2*j)) with (2*j+2) by lia.
Qed.

Local Lemma absolute_cell_prefix_ends g k C :
  absolute_cell_prefix g k C =
  rev (gen (cell_sg g k C) 0 ::
    flat_map (fun j => [fst (ends g k C j);snd (ends g k C j)]) (seq 0 k)).
Proof.
  unfold absolute_cell_prefix. rewrite map_rev. f_equal.
  unfold ends. set (Q := cell_sg g k C).
  replace (1+2*k) with (S (2*k)) by lia. cbn [seq map].
  f_equal. generalize (gen Q) as at_level. clear Q.
  intros at_level. induction k as [|k IH]; [reflexivity|].
  rewrite seq_S, flat_map_app. cbn [flat_map app fst snd].
  cbn [fst snd] in IH. rewrite <- IH.
  assert (size : 2*S k = 2*k+2) by lia. rewrite size.
  rewrite seq_app,map_app. cbn [seq map].
  replace (1+2*k) with (2*k+1) by lia.
  now replace (S (2*k+1)) with (2*k+2) by lia.
Qed.

Local Lemma prefixed_level_instance g k C s x :
  length s = 1+2*k ->
  (absolute_parallel_first_ty g (S k) C)[^x::x::s] =
  cell To g ((absolute_parallel_first_ty g k C)[^s]) x x.
Proof.
  intro width.
  rewrite !parallel_first_instance by (cbn [length]; lia).
  replace (2*S k) with (S (S (2*k))) at 1 by lia.
  change (at_ (x::x::s) (S (S (2*k)))) with (at_ s (2*k)).
  cbn [level_ty].
  assert (last_left : 2*S k-1-2*k = 1) by lia.
  assert (last_right : 2*S k-2-2*k = 0) by lia.
  rewrite last_left,last_right.
  change (at_ (x::x::s) 1) with x.
  change (at_ (x::x::s) 0) with x.
  f_equal. apply absolute_parallel_level_ext. intros j inside.
  replace (2*S k-1-2*j) with (S (S (2*k-1-2*j))) by lia.
  replace (2*S k-2-2*j) with (S (S (2*k-2-2*j))) by lia.
  reflexivity.
Qed.

Local Lemma raw_positive_delta_args Sigma Gamma g k C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let W := cell_object g k C in
  let ev_cell := match k with
    | 0 => Cel (Hom (Some ([C],C)) g []) (id_ob C)
    | S _ => ev g k C end in
  let x := term ev_cell in let i := term (idc ev_cell) in
  let s := match k with 0 => [C] | S _ => absolute_cell_prefix g k C end in
  derivable Sigma (j_args Gamma (i::i::x::x::s) (sg_ctx (entries (parallel_sg g (S (S k)) C)))).
Proof.
  intros checked gap Ct W ev_cell x i s.
  assert (width : length s = 1+2*k).
  { destruct k; [reflexivity|apply gen_prefix_length]. }
  assert (prefix : derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C))))).
  { destruct k.
    - apply arguments_ext_iff. split; [|exact Ct].
      apply arguments_empty_iff. exact (term_context _ _ _ _ Ct).
    - exact (Logic.proj1 (absolute_cell_prefix_and_top Sigma Gamma g _ C checked gap Ct)). }
  assert (x_typed : derivable Sigma (j_tm Gamma x ((absolute_parallel_first_ty g k C)[^s]))).
  { destruct k.
    - rewrite parallel_first_instance by exact width. now apply object_identity_typed.
    - unfold x,ev_cell,ev. cbn [term cell_object].
      replace (2*S k+1) with (S (2*S k)) by lia.
      exact (Logic.proj2 (absolute_cell_prefix_and_top Sigma Gamma g _ C checked gap Ct)). }
  assert (parallel_type : (absolute_parallel_first_ty g k C)[^s] =
    level_ty g k W C (ends g k C)).
  { rewrite parallel_first_instance by exact width.
    destruct k as [|k].
    - reflexivity.
    - assert (at_apex : at_ s (2*S k) = W).
      { unfold s,W,cell_object. rewrite nth_cell_prefix by lia. now replace (2*S k-2*S k) with 0 by lia. }
      rewrite at_apex. apply absolute_parallel_level_ext.
      intros j inside. now apply prefix_at_ends. }
  pose proof x_typed as eval_typed. rewrite parallel_type in eval_typed.
  set (H := Hom (Some ([W],C)) g
    (map (fun j => (To,fst (ends g k C j),snd (ends g k C j))) (seq 0 k))).
  assert (shape : level_ty g k W C (ends g k C) = ty_of H) by apply directed_level_hom.
  assert (H_shape : hom_of ev_cell = H).
  { destruct k; [reflexivity|].
    unfold ev_cell,ev,H. change (view (level_ty g (S k) W C (ends g (S k) C)) = H).
    rewrite shape. apply ReflexivityEquality.positive_view_ty_of.
    unfold H,dim. cbn [faces]. rewrite length_map,length_seq. lia. }
  rewrite shape in eval_typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked eval_typed)) as eval_type.
  assert (directed : all_to (ty_of H)) by (rewrite <- shape; apply directed_level_all_to).
  pose proof (unary_directed_identity_typed Sigma Gamma W C g _ x directed gap eval_type eval_typed) as identity.
  apply pair_arguments.
  - now apply pair_arguments.
  - rewrite prefixed_level_instance by exact width. rewrite parallel_type,shape.
    unfold i,idc. cbn [term]. rewrite H_shape. exact identity.
  - rewrite prefixed_level_instance by exact width. rewrite parallel_type,shape.
    unfold i,idc. cbn [term]. rewrite H_shape. exact identity.
Qed.

Local Lemma parallel_last_from_gen P n :
  sg_size P = S n ->
  nth n (gens P) (var 0) = gen P 0.
Proof.
  intros size.
  assert (length_args : length (gens P) = S n).
  { unfold gens. now rewrite length_map,length_rev,length_seq,size. }
  transitivity (at_ (gens P) n).
  - unfold at_. apply nth_indep. lia.
  - rewrite AbsoluteParallelTyping.nth_gens by lia.
    rewrite size. now replace (S n - 1 - n) with 0 by lia.
Qed.

Local Lemma nth_parallel_last (s : list tm) n :
  length s = S n -> nth n s (var 0) = last s (var 0).
Proof.
  revert n. induction s as [|a s IH]; intros [|n] width; try discriminate.
  - destruct s; [reflexivity|discriminate].
  - destruct s as [|b s]; [discriminate|].
    cbn [nth last]. apply IH. cbn [length] in width |- *. lia.
Qed.

Local Lemma parallel_lift_carrier_typed Sigma Gamma g m C s :
  last_signature_over Sigma Gamma (entries (parallel_sg g m C)) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g m C)))) ->
  derivable Sigma (j_tm Gamma (lft (parallel_sg g m C) s 0)
    (maps [last s (var 0)] (absolute_parallel_apex g m C))).
Proof.
  intros formed args.
  set (P := parallel_sg g m C) in *.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C)
    as [later [shape [width plain]]]. fold P in shape.
  pose proof (arguments_length _ _ _ _ args) as args_length.
  rewrite sg_ctx_length,shape,total_entry_size_app,width in args_length.
  assert (length_args : length s = S (2*m)) by (cbn [total entry_size] in args_length; lia).
  assert (size : sg_size P = S (2*m)) by apply AbsoluteParallelTyping.parallel_size.
  assert (direction : dir_of P = Last) by reflexivity.
  assert (bound : 0 < sg_mor P).
  { unfold sg_mor. rewrite shape.
    clear - later. induction later; cbn [app total mor_size]; lia. }
  assert (target : mor_ty Last (entries P) 0 s (gens P) (lifts P s 0)
    (one_mor Last (entries P) s) = maps [last s (var 0)] (absolute_parallel_apex g m C)).
  { rewrite shape.
    pose proof (morphism_carrier_type Last later [] s (gens P) (lifts P s 0)
      (one_mor Last (later ++ [carrier]) s)) as result.
    cbv zeta in result. cbn [total] in result. rewrite result,width.
    now rewrite (nth_parallel_last s (2*m) length_args), (parallel_last_from_gen P (2*m) size). }
  eapply derive.
  - apply r_tm. cbn [rule_tm]. apply (Logic.proj2 (Nat.ltb_lt _ _)) in bound.
    rewrite bound,direction,target. reflexivity.
  - change (Forall (derivable Sigma)
      ((j_side (s_signature P) :: sg_ok Gamma P) ++ [j_args Gamma s (sg_ctx (entries P))])).
    apply Forall_app. split.
    + change (Forall (derivable Sigma) (j_side (s_signature P) :: sg_ok Gamma P)).
      apply signature_over_iff in formed. exact formed.
    + now constructor.
Qed.

Theorem absolute_positive_delta_typed Sigma Gamma g k C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (delta g (S (S k)) C)
    (maps [cell_object g k C] (absolute_parallel_apex g (S (S k)) C))).
Proof.
  intros checked gap Ct.
  pose proof (raw_positive_delta_args Sigma Gamma g k C checked gap Ct) as args.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g (S (S k)) C checked gap Ct) as formed.
  pose proof (parallel_lift_carrier_typed Sigma Gamma g (S (S k)) C _ formed args) as typed.
  unfold delta. replace (S (S k)-2) with k by lia.
  destruct k as [|k].
  - exact typed.
  - cbv zeta in typed.
    rewrite absolute_cell_prefix_ends in typed.
    cbn [cell_object] in typed.
    cbn [rev] in typed. repeat rewrite app_comm_cons in typed.
    rewrite ConePartsSubstitution.last_app_nonempty in typed by discriminate. cbn [last] in typed.
    change (term (ev g (S k) C)) with (gen (cell_sg g (S k) C) (2*S k+1)) in typed.
    cbn [rev]. rewrite rev_app_distr. cbn [rev app].
    repeat rewrite app_comm_cons.
    exact typed.
Qed.

Theorem absolute_positive_truncation_formed Sigma Gamma g k C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let raw := trunc g (S (S k)) C in
  derivable Sigma (j_ty Gamma (fst raw)) /\
  forall s, derivable Sigma (j_tm Gamma s (fst raw)) ->
    derivable Sigma (j_ty Gamma (snd raw s)).
Proof.
  intros checked gap Ct raw.
  set (W := cell_object g k C).
  set (P := absolute_parallel_apex g (S (S k)) C).
  pose proof (absolute_positive_delta_typed Sigma Gamma g k C checked gap Ct) as dt.
  fold W P in dt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked dt)) as arrow.
  apply maps_formation_iff in arrow as [formed [Pt sources]].
  pose proof (Forall_inv sources) as Wt.
  assert (first : fst raw = maps [P] W).
  { unfold raw,trunc. cbn zeta. now replace (S (S k)-2) with k by lia. }
  rewrite first. split.
  - apply maps_formation_iff. split; [exact formed|]. now split; [exact Wt|constructor].
  - intros s st.
    unfold raw,trunc. cbn zeta. replace (S (S k)-2) with k by lia.
    change (derivable Sigma (j_ty Gamma
      (eqT (maps [P] P) (thenm P W P s (delta g (S (S k)) C)) (id_ob P)))).
    apply equality_type_formation_at_last_gap.
    + apply maps_formation_iff. now split; [exact formed|split; [exact Pt|constructor]].
    + now apply thenm_typed.
    + now apply object_identity_typed.
Qed.

Local Lemma absolute_cell_object_substitution rho g k C :
  sub rho (cell_object g k C) = cell_object g k (sub rho C).
Proof.
  destruct k; [reflexivity|]. change (gen (sub_sg rho (cell_sg g (S k) C)) 0 =
    gen (cell_sg g (S k) (sub rho C)) 0).
  now rewrite absolute_cell_substitution.
Qed.

Local Lemma absolute_ends_substitution rho g k C j :
  let pair := ends g k C j in
  (sub rho (fst pair),sub rho (snd pair)) = ends g k (sub rho C) j.
Proof.
  cbv zeta. unfold ends. cbn [fst snd].
  repeat change (sub rho (gen ?P ?i)) with (gen (sub_sg rho P) i).
  now rewrite !absolute_cell_substitution.
Qed.

Local Lemma absolute_ev_substitution rho g k C :
  sub_cel rho (ev g k C) = ev g k (sub rho C).
Proof.
  destruct k; [now unfold ev,map_cel,sub_cel; cbn [hom_of term]; rewrite subst_identity|].
  unfold ev. change (Cel
    (sub_hom rho (view (level_ty g (S k) (cell_object g (S k) C) C (ends g (S k) C))))
    (gen (sub_sg rho (cell_sg g (S k) C)) (2*S k+1)) =
      Cel (view (level_ty g (S k) (cell_object g (S k) (sub rho C)) (sub rho C) (ends g (S k) (sub rho C))))
        (gen (cell_sg g (S k) (sub rho C)) (2*S k+1))).
  rewrite <- view_substitution, AbsoluteParallelSyntax.level_type_substitution,
    absolute_cell_object_substitution, absolute_cell_substitution.
  f_equal. f_equal. apply absolute_parallel_level_ext.
  intros j inside. apply absolute_ends_substitution.
Qed.

Local Lemma absolute_idc_substitution rho c :
  sub_cel rho (idc c) = idc (sub_cel rho c).
Proof.
  destruct c as [H x]. unfold idc,sub_cel. cbn [hom_of term].
  now rewrite subst_hom_with_face, subst_idt.
Qed.

Theorem absolute_positive_delta_substitution rho g k C :
  sub rho (delta g (S (S k)) C) = delta g (S (S k)) (sub rho C).
Proof.
  unfold delta. replace (S (S k)-2) with k by lia.
  destruct k as [|k].
  - cbn [cell_object seq flat_map app rev term].
    change (sub rho (lft (parallel_sg g 2 C) ?s 0)) with
      (lft (sub_sg rho (parallel_sg g 2 C)) (sub_args rho s) 0).
    rewrite absolute_parallel_substitution. cbn [sub_args map].
    repeat change (sub rho (term ?c)) with (term (sub_cel rho c)).
    rewrite !absolute_idc_substitution. now rewrite !subst_identity.
  - set (W := cell_object g (S k) C).
    set (x := ev g (S k) C).
    set (P := parallel_sg g (S (S (S k))) C).
    change (sub rho (lft P ?args 0)) with (lft (sub_sg rho P) (sub_args rho args) 0).
    unfold P. rewrite absolute_parallel_substitution. f_equal.
    unfold sub_args. rewrite map_rev.
    apply (f_equal (@rev tm)).
    unfold W,x.
    cbn [map]. rewrite absolute_cell_object_substitution, !map_app. cbn [map].
    repeat change (sub rho (term ?c)) with (term (sub_cel rho c)).
    rewrite !absolute_idc_substitution, !absolute_ev_substitution.
    f_equal.
    induction (seq 0 (S k)) as [|j tail IH]; [reflexivity|].
    cbn [flat_map map app].
    pose proof (absolute_ends_substitution rho g (S k) C j) as images.
    cbn [fst snd] in images.
    pose proof (f_equal fst images) as left.
    pose proof (f_equal snd images) as right.
    cbn [fst snd] in left,right.
    now rewrite left,right,IH.
Qed.

Theorem absolute_positive_truncation_substitution rho g k C s :
  let n := S (S k) in
  sub_ty rho (fst (trunc g n C)) = fst (trunc g n (sub rho C)) /\
  sub_ty rho (snd (trunc g n C) s) = snd (trunc g n (sub rho C)) (sub rho s).
Proof.
  intro n. unfold trunc,n. replace (S (S k)-2) with k by lia.
  cbn [fst snd].
  assert (apex_action : sub rho (gen (parallel_sg g (S (S k)) C) 0) =
    gen (parallel_sg g (S (S k)) (sub rho C)) 0).
  { change (gen (sub_sg rho (parallel_sg g (S (S k)) C)) 0 =
      gen (parallel_sg g (S (S k)) (sub rho C)) 0).
    now rewrite absolute_parallel_substitution. }
  split.
  - change (maps [sub rho (gen (parallel_sg g (S (S k)) C) 0)]
      (sub rho (cell_object g k C)) = maps [gen (parallel_sg g (S (S k)) (sub rho C)) 0]
      (cell_object g k (sub rho C))).
    now rewrite apex_action, absolute_cell_object_substitution.
  - rewrite subst_eqT, subst_thenm, subst_identity, absolute_positive_delta_substitution,
      apex_action, absolute_cell_object_substitution.
    change (sub_ty rho (maps [gen (parallel_sg g (S (S k)) C) 0] (gen (parallel_sg g (S (S k)) C) 0))) with
      (maps [sub rho (gen (parallel_sg g (S (S k)) C) 0)] (sub rho (gen (parallel_sg g (S (S k)) C) 0))).
    now rewrite apex_action.
Qed.
