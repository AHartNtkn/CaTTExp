(* Relabel the declaration references when a program is extended by
   insertion. Substitution of local variables commutes with this relabelling. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Side Core.Kernel Core.UniverseDeclarations.
Import ListNotations.

Section RelabelSubstitution.
Context {K L : Type} (label : K -> L).

Lemma relabel_sub_len s : sub_len (relabel_sub label s) = sub_len s.
Proof. induction s; cbn [relabel_sub sub_len]; auto. Qed.

Lemma relabel_sub_lookup s n :
  relabel_tm label (sub_lookup s n) = sub_lookup (relabel_sub label s) n.
Proof.
  induction s as [|s IH t]; cbn [relabel_sub sub_lookup]; [reflexivity|].
  rewrite relabel_sub_len. now destruct (Nat.eqb n (sub_len s)).
Qed.

Theorem relabel_substitution :
  (forall A s, relabel_ty label (subst_ty A s) = subst_ty (relabel_ty label A) (relabel_sub label s)) /\
  (forall t s, relabel_tm label (subst_tm t s) = subst_tm (relabel_tm label t) (relabel_sub label s)) /\
  (forall r s, relabel_sub label (compose r s) = compose (relabel_sub label r) (relabel_sub label s)).
Proof.
  apply syntax_ind; intros;
    cbn [relabel_ty relabel_tm relabel_sub subst_ty subst_tm compose];
    try apply relabel_sub_lookup;
    repeat match goal with IH : forall _, _ = _ |- _ => progress rewrite IH end;
    reflexivity.
Qed.
End RelabelSubstitution.

Local Abbreviation K := (head declaration_name).

Definition declaration_relabel (index : nat -> nat) (k : K) : K :=
  match k with
  | defined (declaration_field n j) => defined (declaration_field (index n) j)
  | _ => k
  end.

Definition fields_relabelled index (older newer : registry) : Prop :=
  forall n j A, field_type older n j = Some A ->
    field_type newer (index n) j = Some (relabel_ty (declaration_relabel index) A).

Lemma declaration_field_relabel index n j :
  relabel_tm (declaration_relabel index) (entry n j) = entry (index n) j.
Proof. reflexivity. Qed.

Lemma available_head_relabel index older newer :
  fields_relabelled index older newer ->
  forall k, available older k = true -> available newer (declaration_relabel index k) = true.
Proof.
  intros fields k. destruct k; try reflexivity. destruct n; [reflexivity|].
  unfold available, declaration_relabel.
  destruct (field_type older declaration field) as [A|] eqn:found; [|discriminate].
  intros _. now rewrite (fields _ _ _ found).
Qed.

Theorem available_relabel index older newer :
  fields_relabelled index older newer ->
  (forall A, available_ty older A = true ->
    available_ty newer (relabel_ty (declaration_relabel index) A) = true) /\
  (forall t, available_tm older t = true ->
    available_tm newer (relabel_tm (declaration_relabel index) t) = true) /\
  (forall G, available_ctx older G = true ->
    available_ctx newer (relabel_ctx (declaration_relabel index) G) = true) /\
  (forall s, available_sub older s = true ->
    available_sub newer (relabel_sub (declaration_relabel index) s) = true) /\
  (forall D, available_data older D = true ->
    available_data newer (relabel_data (declaration_relabel index) D) = true).
Proof.
  intros fields. apply syntax_data_ind; intros;
    cbn [available_ty available_tm available_ctx available_sub available_data
      relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data] in *;
    repeat rewrite andb_true_iff in *; intuition eauto using available_head_relabel.
Qed.

Definition insertion_index position count n :=
  if Nat.ltb n position then n else n + count.

Definition insert_registry position (inserted older : registry) : registry :=
  let retype := map (relabel_ty (declaration_relabel (insertion_index position (length inserted)))) in
  map retype (firstn position older) ++ inserted ++ map retype (skipn position older).

Lemma insertion_index_injective position count :
  forall a b, insertion_index position count a = insertion_index position count b -> a = b.
Proof.
  unfold insertion_index. intros a b.
  destruct (Nat.ltb_spec a position), (Nat.ltb_spec b position); lia.
Qed.

Theorem insert_registry_fields position inserted older :
  fields_relabelled (insertion_index position (length inserted))
    older (insert_registry position inserted older).
Proof.
  intros n j A. unfold field_type, insert_registry, insertion_index.
  destruct (nth_error older n) as [block|] eqn:found; [|discriminate].
  intros entry_found.
  assert (in_older : n < length older) by (apply nth_error_Some; congruence).
  destruct (Nat.ltb_spec n position) as [earlier|later].
  - rewrite nth_error_app1 by (rewrite length_map, length_firstn; lia).
    rewrite nth_error_map, nth_error_firstn by lia.
    rewrite (proj2 (Nat.ltb_lt n position) earlier).
    rewrite found. cbn -[nth_error]. now rewrite nth_error_map, entry_found.
  - rewrite nth_error_app2 by (rewrite length_map, length_firstn; lia).
    rewrite length_map, length_firstn, Nat.min_l by lia.
    rewrite nth_error_app2 by lia.
    replace (n + length inserted - position - length inserted) with (n - position) by lia.
    rewrite nth_error_map, nth_error_skipn.
    replace (position + (n - position)) with n by lia.
    rewrite found. cbn -[nth_error]. now rewrite nth_error_map, entry_found.
Qed.

(* Entries that only refer to the prefix keep their spelling. In particular
   an insertion does not relabel a judgment that precedes it. *)
Theorem prefix_available_relabel_identity position count older :
  let prefix := firstn position older in
  let relabel := declaration_relabel (insertion_index position count) in
  (forall A, available_ty prefix A = true -> relabel_ty relabel A = A) /\
  (forall t, available_tm prefix t = true -> relabel_tm relabel t = t) /\
  (forall G, available_ctx prefix G = true -> relabel_ctx relabel G = G) /\
  (forall s, available_sub prefix s = true -> relabel_sub relabel s = s) /\
  (forall D, available_data prefix D = true -> relabel_data relabel D = D).
Proof.
  cbv zeta.
  assert (fixed : forall k, available (firstn position older) k = true ->
    declaration_relabel (insertion_index position count) k = k).
  { intros k. destruct k; try reflexivity. destruct n; [reflexivity|].
    unfold available, field_type.
    destruct (nth_error (firstn position older) declaration) as [block|] eqn:found;
      [|discriminate].
    intros _.
    assert (before : declaration < position).
    { assert (earlier : declaration < length (firstn position older))
        by (apply nth_error_Some; congruence).
      rewrite length_firstn in earlier. lia. }
    unfold declaration_relabel, insertion_index.
    now rewrite (proj2 (Nat.ltb_lt declaration position) before). }
  apply syntax_data_ind; intros;
    cbn [available_ty available_tm available_ctx available_sub available_data
      relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data] in *;
    repeat rewrite andb_true_iff in *;
    intuition (f_equal; eauto).
Qed.

Lemma declared_row_relabel index older newer n j A :
  fields_relabelled index older newer ->
  declaration_rows older (defined (declaration_field n j)) d_nil =
    Some {| premises := []; arity := empty; result := A |} ->
  declaration_rows newer (defined (declaration_field (index n) j)) d_nil =
    Some {| premises := []; arity := empty;
            result := relabel_ty (declaration_relabel index) A |}.
Proof.
  intros fields. cbn [declaration_rows].
  destruct (field_type older n j) as [B|] eqn:found; cbn [option_map];
    [|discriminate].
  intros eq. injection eq as ->.
  now rewrite (fields _ _ _ found).
Qed.

Lemma same_head_relabel index :
  (forall a b, index a = index b -> a = b) ->
  forall a b,
    same_head declaration_eqb (declaration_relabel index a) (declaration_relabel index b) =
    same_head declaration_eqb a b.
Proof.
  intros injective.
  assert (same : forall a b, (index a =? index b) = (a =? b)).
  { intros a b. destruct (Nat.eqb_spec a b) as [->|different].
    - apply Nat.eqb_refl.
    - apply Nat.eqb_neq. intros eq. apply different, injective, eq. }
  intros a b. destruct a, b;
    repeat match goal with x : declaration_name |- _ => destruct x end;
    cbn [declaration_relabel same_head declaration_eqb];
    now rewrite ?same.
Qed.

Section Equality.
Context {M N : Type} (f : M -> N) (same_M : M -> M -> bool) (same_N : N -> N -> bool).
Hypothesis preserves_names : forall a b, same_N (f a) (f b) = same_M a b.

Theorem relabel_eqb :
  (forall A B, eqb_ty N same_N (relabel_ty f A) (relabel_ty f B) = eqb_ty M same_M A B) /\
  (forall t u, eqb_tm N same_N (relabel_tm f t) (relabel_tm f u) = eqb_tm M same_M t u) /\
  (forall G D, eqb_ctx N same_N (relabel_ctx f G) (relabel_ctx f D) = eqb_ctx M same_M G D) /\
  (forall s r, eqb_sub N same_N (relabel_sub f s) (relabel_sub f r) = eqb_sub M same_M s r) /\
  (forall d e, eqb_data N same_N (relabel_data f d) (relabel_data f e) = eqb_data M same_M d e).
Proof.
  apply syntax_data_ind; intros;
    match goal with
    | |- _ = eqb_ty _ _ _ ?x => destruct x
    | |- _ = eqb_tm _ _ _ ?x => destruct x
    | |- _ = eqb_ctx _ _ _ ?x => destruct x
    | |- _ = eqb_sub _ _ _ ?x => destruct x
    | |- _ = eqb_data _ _ _ ?x => destruct x
    end;
    cbn [relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data eqb_ty eqb_tm eqb_ctx eqb_sub eqb_data];
    try rewrite preserves_names;
    repeat match goal with IH : forall _, _ = _ |- _ => progress rewrite IH end;
    reflexivity.
Qed.
End Equality.

Lemma relabel_len {M N : Type} (f : M -> N) G : len (relabel_ctx f G) = len G.
Proof. induction G; cbn; auto. Qed.

Lemma relabel_lookup {M N : Type} (f : M -> N) G i :
  lookup (relabel_ctx f G) i = option_map (relabel_ty f) (lookup G i).
Proof.
  induction G; cbn [relabel_ctx lookup]; [reflexivity|].
  rewrite relabel_len. now destruct (Nat.eqb i (len G)).
Qed.

Theorem plain_relabel {M N : Type} (f : M -> N) :
  (forall A, plain_ty (relabel_ty f A) = plain_ty A) /\
  (forall t, plain_tm (relabel_tm f t) = plain_tm t) /\
  (forall G, plain_ctx (relabel_ctx f G) = plain_ctx G) /\
  (forall s, plain_sub (relabel_sub f s) = plain_sub s).
Proof.
  pose proof (@syntax_data_ind M
    (fun A => plain_ty (relabel_ty f A) = plain_ty A)
    (fun t => plain_tm (relabel_tm f t) = plain_tm t)
    (fun G => plain_ctx (relabel_ctx f G) = plain_ctx G)
    (fun s => plain_sub (relabel_sub f s) = plain_sub s)
    (fun _ => True)) as structural.
  assert (all : ((forall A, plain_ty (relabel_ty f A) = plain_ty A) /\
    (forall t, plain_tm (relabel_tm f t) = plain_tm t) /\
    (forall G, plain_ctx (relabel_ctx f G) = plain_ctx G) /\
    (forall s, plain_sub (relabel_sub f s) = plain_sub s) /\
    (forall d : Data M, True))).
  { apply structural; intros; try exact I;
      repeat match goal with |- context [arrg _ _ _ ?g] => is_var g; destruct g end;
      cbn [relabel_ty relabel_tm relabel_ctx relabel_sub plain_ty plain_tm plain_ctx plain_sub];
      now f_equal. }
  intuition.
Qed.

Print Assumptions relabel_substitution.
Print Assumptions available_relabel.
Print Assumptions insert_registry_fields.
Print Assumptions prefix_available_relabel_identity.
Print Assumptions declared_row_relabel.
Print Assumptions same_head_relabel.
Print Assumptions relabel_eqb.
Print Assumptions relabel_lookup.
Print Assumptions plain_relabel.
