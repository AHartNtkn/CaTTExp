(* Ambient substitution past the protected entries of (mor). *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import Equality RenamingSyntax SourceMap SourceSubstitution.
Import ListNotations.

Lemma over_ctx_ambient_substitution k f t :
  over_ctx k t -> over_ctx k (sub (up_sub k f) t).
Proof.
  intros [u <-]. exists (sub f u). symmetry. apply sub_wk_ambient.
Qed.

Lemma over_last_ambient_substitution k f t :
  over_last k t = true -> over_last k (sub (up_sub k f) t) = true.
Proof.
  unfold over_last. intros fixed. apply eqtm_eq in fixed.
  rewrite <- fixed. rewrite sub_wk_ambient, unwk_wk.
  now apply eqtm_eq.
Qed.

Lemma recorded_ambient_substitution f P t r :
  recorded (entries P) t r ->
  recorded (entries (sub_sg f P)) (sub (up_sub (sg_size P) f) t) r.
Proof.
  destruct P as [d es]. destruct r as [r|].
  - intros [bound [u <-]].
    cbn [recorded entries] in bound |- *.
    rewrite substituted_signature_length. split; [exact bound|].
    rewrite firstn_substituted_signature_measure by apply entry_size_tr.
    set (cutoff := length es - r).
    exists (sub (up_sub (total entry_size (skipn cutoff es)) f) u).
    unfold sg_size. cbn [entries].
    rewrite <- (total_split entry_size cutoff es).
    symmetry. apply sub_wk_across.
  - change (over_last (sg_size (Sg d es)) t = true ->
      over_last (sg_size (sub_sg f (Sg d es))) (sub (up_sub (sg_size (Sg d es)) f) t) = true).
    rewrite substituted_signature_entry_size. apply over_last_ambient_substitution.
Qed.

Local Lemma dummies_substitution n f d es :
  entries (sub_sg f (Sg d (dummies n ++ es))) =
  dummies n ++ entries (sub_sg f (Sg d es)).
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (field star [] :: entries (sub_sg f (Sg d (dummies n ++ es))) =
    field star [] :: (dummies n ++ entries (sub_sg f (Sg d es)))).
  now rewrite IH.
Qed.

Local Lemma dummies_entry_size n es :
  total entry_size (dummies n ++ es) = n + total entry_size es.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (S (total entry_size (dummies n ++ es)) = S (n + total entry_size es)).
  now rewrite IH.
Qed.

Local Lemma naturality_entries_width P :
  total entry_size (dummies (sg_mor P) ++ entries P) = sg_mor P + sg_size P.
Proof. apply dummies_entry_size. Qed.

Local Lemma substituted_naturality_entries f P :
  dummies (sg_mor (sub_sg f P)) ++ entries (sub_sg f P) =
    entries (sub_sg f (Sg (dir_of P) (dummies (sg_mor P) ++ entries P))).
Proof.
  rewrite substituted_signature_mor_size, dummies_substitution.
  now destruct P.
Qed.

Local Lemma substituted_map_base f C :
  of_maps C ->
  of_maps (sub_ty f C) /\
  base_type (sub_ty f C) = (sub_args f (fst (base_type C)), sub f (snd (base_type C))).
Proof.
  induction C as [|Xs Z|k g C IH t u].
  - contradiction.
  - intros _. now split.
  - exact IH.
Qed.

(* Only the target premise needs transport specific to the covariant grammar. *)
Theorem natural_maps_ambient_substitution f P C :
  let k := sg_mor P + sg_size P in
  of_maps C ->
  Forall (over_ctx k) (fst (base_type C)) ->
  cov (dummies (sg_mor (sub_sg f P)) ++ entries (sub_sg f P)) [] None
    (sub (up_sub k f) (snd (base_type C))) ->
  natural (sub_sg f P) (sub_ty (up_sub k f) C) [].
Proof.
  intros k based sources target.
  destruct (substituted_map_base (up_sub k f) C based) as [based' base'].
  apply natural_maps; [exact based'| |now rewrite base'].
  rewrite base'. cbn [fst].
  rewrite naturality_entries_width, substituted_signature_mor_size, substituted_signature_entry_size.
  change (Forall (over_ctx k) (sub_args (up_sub k f) (fst (base_type C)))).
  unfold sub_args. rewrite Forall_map.
  eapply Forall_impl; [|exact sources]. intros t. apply over_ctx_ambient_substitution.
Qed.

(* These are the two covariant cases with no generated nested signature. *)
Theorem covariant_fixed_or_place_ambient_substitution f P t :
  let es := dummies (sg_mor P) ++ entries P in
  let k := sg_mor P + sg_size P in
  over_ctx k t \/ (exists i, t = var i /\ is_place es i) ->
  cov (dummies (sg_mor (sub_sg f P)) ++ entries (sub_sg f P))
    [] None (sub (up_sub k f) t).
Proof.
  intros es k [fixed | (i & -> & place)].
  - apply cov_fixed, fixed_over. rewrite app_nil_r, naturality_entries_width.
    rewrite substituted_signature_mor_size, substituted_signature_entry_size.
    now apply over_ctx_ambient_substitution.
  - assert (inside : i < k).
    { destruct (Nat.lt_ge_cases i k) as [inside|outside]; [exact inside|].
      exfalso. apply place, comp_index_outside. unfold es. now rewrite dummies_entry_size. }
    assert (kept : sub (up_sub k f) (var i) = var i).
    { change (up_sub k f i = var i). unfold up_sub.
      now rewrite (Logic.proj2 (Nat.ltb_lt i k) inside). }
    rewrite kept. apply cov_carrier.
    unfold is_place. rewrite substituted_naturality_entries, comp_index_substituted_signature.
    exact place.
Qed.

Corollary natural_maps_fixed_or_place_ambient_substitution f P C :
  let k := sg_mor P + sg_size P in
  of_maps C -> Forall (over_ctx k) (fst (base_type C)) ->
  (over_ctx k (snd (base_type C)) \/
     exists i, snd (base_type C) = var i /\ is_place (dummies (sg_mor P) ++ entries P) i) ->
  natural (sub_sg f P) (sub_ty (up_sub k f) C) [].
Proof.
  intros k based sources target.
  apply natural_maps_ambient_substitution; try assumption.
  now apply covariant_fixed_or_place_ambient_substitution.
Qed.

(* A fixed family may have either variance. Both its base and all its data
   are transported by the same substitution outside the protected entries. *)
Lemma family_over_ambient_substitution f P N v s G :
  let k := sg_mor P + sg_size P in
  over_ctx k N -> Forall (over_ctx k) G -> length G = fib_size ->
  family_ok (dummies (sg_mor (sub_sg f P)) ++ entries (sub_sg f P)) [] None
    (sub (up_sub k f) N) (Fam v s (sub_args (up_sub k f) G)).
Proof.
  intros k fixed data width.
  apply family_over.
  - rewrite app_nil_r, naturality_entries_width, substituted_signature_mor_size,
      substituted_signature_entry_size. now apply over_ctx_ambient_substitution.
  - rewrite app_nil_r, naturality_entries_width, substituted_signature_mor_size,
      substituted_signature_entry_size.
    unfold sub_args. rewrite Forall_map. eapply Forall_impl; [|exact data].
    intros t. apply over_ctx_ambient_substitution.
  - unfold sub_args. now rewrite length_map.
Qed.

Corollary natural_maps_fixed_or_place_ambient_renaming ρ P C :
  let k := sg_mor P + sg_size P in
  of_maps C -> Forall (over_ctx k) (fst (base_type C)) ->
  (over_ctx k (snd (base_type C)) \/
     exists i, snd (base_type C) = var i /\ is_place (dummies (sg_mor P) ++ entries P) i) ->
  natural (sub_sg (fun i => var (ρ i)) P) (ren_ty (up_ren k ρ) C) [].
Proof.
  intros k based sources target.
  rewrite ren_ty_as_sub.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub k ρ)).
  now apply natural_maps_fixed_or_place_ambient_substitution.
Qed.

Local Lemma fixed_family_itself_value_at_substitution f P N v s G :
  let k := sg_mor P + sg_size P in
  let lifted := up_sub k f in
  over_ctx k N -> Forall (over_ctx k) G -> length G = fib_size ->
  value_at (sub_sg f P) (sub lifted N) (sub lifted (part_of G 0))
    (Some (v,s)) [Fibration (sub lifted N) v s (sub_args lifted G)].
Proof.
  intros k lifted fixed data_fixed width.
  assert (family_width : Forall (fun F => length (data F) = fib_size)
      (value_families (itself N (Fam v s G)))).
  { cbn [value_families family_data data]. now constructor. }
  pose proof (Logic.proj1 (value_projections_substitution lifted _ family_width)) as total.
  change (part_of (sub_args lifted G) 0 = sub lifted (part_of G 0)) in total.
  rewrite <- total.
  apply (value_itself _ (itself (sub lifted N) (Fam v s (sub_args lifted G)))).
  - apply itself_ok. now apply family_over_ambient_substitution.
  - cbn [val_source]. rewrite naturality_entries_width, substituted_signature_mor_size,
      substituted_signature_entry_size. now apply over_ctx_ambient_substitution.
Qed.

Local Lemma equality_cells_substitution f C :
  only_eq C -> of_maps C /\ only_eq (sub_ty f C).
Proof.
  induction C as [|Xs Z|[|] g C IH t u]; try contradiction.
  - now split.
  - exact IH.
Qed.

(* The fixed-family case of (nat) over the family's base, in either variance. *)
Theorem natural_over_fixed_family_ambient_substitution f P C N v s G :
  let k := sg_mor P + sg_size P in
  let lifted := up_sub k f in
  base_type C = ([part_of G 0], N) -> only_eq C ->
  over_ctx k N -> Forall (over_ctx k) G -> length G = fib_size ->
  natural (sub_sg f P) (sub_ty lifted C) [Fibration (sub lifted N) v s (sub_args lifted G)].
Proof.
  intros k lifted base equality fixed data_fixed width.
  destruct (equality_cells_substitution lifted C equality) as [based equality'].
  destruct (substituted_map_base lifted C based) as [_ base'].
  rewrite base in base'.
  eapply natural_over; [exact base'|exact equality'|].
  now apply fixed_family_itself_value_at_substitution.
Qed.

Corollary natural_over_fixed_family_ambient_renaming ρ P C N v s G :
  let k := sg_mor P + sg_size P in
  let lifted := up_ren k ρ in
  base_type C = ([part_of G 0], N) -> only_eq C ->
  over_ctx k N -> Forall (over_ctx k) G -> length G = fib_size ->
  natural (sub_sg (fun i => var (ρ i)) P) (ren_ty lifted C)
    [Fibration (ren lifted N) v s (ren_args lifted G)].
Proof.
  intros k lifted base equality fixed data_fixed width.
  rewrite ren_ty_as_sub, ren_tm_as_sub.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub k ρ)).
  rewrite <- (SourceSubstitution.sub_agree _ _ _ (up_sub_ren_as_sub k ρ)).
  assert (args : ren_args lifted G = sub_args (up_sub k (fun i => var (ρ i))) G).
  {
    unfold ren_args, sub_args. apply map_ext. intros t.
    rewrite ren_tm_as_sub. symmetry.
    apply SourceSubstitution.sub_agree, up_sub_ren_as_sub.
  }
  rewrite args. now apply natural_over_fixed_family_ambient_substitution.
Qed.
