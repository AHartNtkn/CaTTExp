(* Transport of the live names and the omitted endpoint of a contraction. *)
From CaTTExp.Kernel Require Import Coherence Scope.
From CaTTExp.Facts Require Import ContractionNameSupport ContractionRank RenamingSyntax Substitution.

Definition renames_names (ρ : nat -> nat) (xs ys : list nat) : Prop :=
  Permutation (map ρ xs) ys /\
  (forall x y, In x xs -> In y xs -> ρ x = ρ y -> x = y).

Definition replace_name (ρ : nat -> nat) (z w : nat) :=
  fun x => if x =? z then w else ρ x.

Local Lemma filter_permutation (keep : nat -> bool) xs ys :
  Permutation xs ys -> Permutation (filter keep xs) (filter keep ys).
Proof.
  intros permuted. induction permuted as [|x xs ys _ IH|x y xs|xs ys zs _ first _ second].
  - reflexivity.
  - cbn [filter]. destruct (keep x); [now apply perm_skip|exact IH].
  - cbn [filter]. destruct (keep x), (keep y); try reflexivity. apply perm_swap.
  - exact (Permutation_trans first second).
Qed.

Local Lemma map_nodup_on (f : nat -> nat) xs :
  NoDup xs ->
  (forall a b, In a xs -> In b xs -> f a = f b -> a = b) ->
  NoDup (map f xs).
Proof.
  intros distinct. induction distinct as [|x xs fresh _ IH]; intros injective.
  - constructor.
  - cbn [map]. apply NoDup_cons_iff. split.
    + intros found. apply in_map_iff in found as (a & same & here).
      assert (a = x) by (apply injective; [now right|now left|exact same]).
      now subst a.
    + apply IH. intros a b ha hb same. apply injective; [now right|now right|exact same].
Qed.

Lemma rename_names_without ρ xs ys c y :
  renames_names ρ xs ys -> In c xs -> In y xs ->
  renames_names ρ (without c y xs) (without (ρ c) (ρ y) ys).
Proof.
  intros [permuted injective] c_here y_here. split.
  - assert (mapped : without (ρ c) (ρ y) (map ρ xs) = map ρ (without c y xs)).
    { unfold without. rewrite filter_map_swap. f_equal.
      apply filter_ext_in. intros a a_here.
      assert (compare : forall b, In b xs -> (ρ a =? ρ b) = (a =? b)).
      { intros b b_here. destruct (Nat.eqb_spec a b) as [->|different].
        - apply Nat.eqb_refl.
        - apply Nat.eqb_neq. intros same. apply different. now apply injective. }
      now rewrite (compare c c_here), (compare y y_here). }
    rewrite <- mapped. unfold without. now apply filter_permutation.
  - intros a b a_kept b_kept same.
    apply survives_removal in a_kept as [a_here _].
    apply survives_removal in b_kept as [b_here _].
    now apply injective.
Qed.

Lemma rename_names_without_flip ρ xs ys c y z :
  NoDup xs -> renames_names ρ xs ys -> In c xs -> In y xs -> In z xs ->
  c <> y -> c <> z -> y <> z ->
  renames_names (replace_name ρ z (ρ y)) (without c y xs) (without (ρ c) (ρ z) ys).
Proof.
  intros distinct [permuted injective] c_here y_here z_here different_cy different_cz different_yz.
  assert (new_injective : forall a b, In a (without c y xs) -> In b (without c y xs) ->
    replace_name ρ z (ρ y) a = replace_name ρ z (ρ y) b -> a = b).
  { intros a b a_kept b_kept same.
    apply survives_removal in a_kept as (a_here & _ & a_not_y).
    apply survives_removal in b_kept as (b_here & _ & b_not_y).
    unfold replace_name in same.
    destruct (Nat.eqb_spec a z) as [->|a_not_z], (Nat.eqb_spec b z) as [->|b_not_z].
    - reflexivity.
    - exfalso. apply b_not_y. symmetry. now apply injective.
    - exfalso. apply a_not_y. now apply injective.
    - now apply injective. }
  split; [|exact new_injective].
  apply NoDup_Permutation.
  - apply map_nodup_on; [now apply NoDup_filter|exact new_injective].
  - apply NoDup_filter. eapply Permutation_NoDup; [exact permuted|].
    now apply map_nodup_on.
  - assert (image_kept : forall x, In x xs -> x <> c -> x <> z ->
      In (ρ x) (without (ρ c) (ρ z) ys)).
    { intros x here not_c not_z. apply survives_removal. split.
      - apply (Permutation_in _ permuted), in_map. exact here.
      - split; intros same.
        + apply not_c. now apply injective.
        + apply not_z. now apply injective. }
    intros a. split.
    + intros present. apply in_map_iff in present as (x & <- & kept).
      apply survives_removal in kept as (here & not_c & _).
      unfold replace_name. destruct (Nat.eqb_spec x z) as [->|not_z].
      * apply image_kept; [exact y_here|congruence|exact different_yz].
      * now apply image_kept.
    + intros kept. apply survives_removal in kept as (here & not_c & not_z).
      apply (Permutation_in _ (Permutation_sym permuted)) in here.
      apply in_map_iff in here as (x & <- & here).
      assert (x_not_c : x <> c) by congruence.
      assert (x_not_z : x <> z) by congruence.
      apply in_map_iff. destruct (Nat.eqb_spec x y) as [->|x_not_y].
      * exists z. split.
        -- unfold replace_name. now rewrite Nat.eqb_refl.
        -- apply survives_removal. repeat split; congruence.
      * exists x. split.
        -- unfold replace_name. now rewrite (Logic.proj2 (Nat.eqb_neq x z) x_not_z).
        -- apply survives_removal. now repeat split.
Qed.

Local Definition unskip (y x : nat) : nat := if x <? y then x else Nat.pred x.

Local Lemma skip_unskip y x : x <> y -> skip y (unskip y x) = x.
Proof.
  intros different. unfold unskip, skip.
  destruct (x <? y) eqn:earlier.
  - now rewrite earlier.
  - apply Nat.ltb_ge in earlier.
    assert (later : (Nat.pred x <? y) = false) by (apply Nat.ltb_ge; lia).
    rewrite later. lia.
Qed.

Lemma misses_variable y z : y <> z -> misses y (var z).
Proof.
  intros different. exists (var (unskip y z)).
  change (var (skip y (unskip y z)) = var z). f_equal. apply skip_unskip. congruence.
Qed.

Lemma renamed_misses n ρ xs y u :
  scoped_tm n u -> List.incl (tm_names n u) xs -> In y xs ->
  (forall a b, In a xs -> In b xs -> ρ a = ρ b -> a = b) ->
  misses y u -> misses (ρ y) (ren ρ u).
Proof.
  intros scoped supported y_here injective absent.
  exists (ren (unskip (ρ y)) (ren ρ u)).
  rewrite (ren_ren ρ (unskip (ρ y)) (fun x => unskip (ρ y) (ρ x))) by reflexivity.
  rewrite (ren_ren (fun x => unskip (ρ y) (ρ x)) (skip (ρ y))
    (fun x => skip (ρ y) (unskip (ρ y) (ρ x)))) by reflexivity.
  rewrite !ren_tm_as_sub. apply (substitute_agree_on_tm_names n); [exact scoped|].
  intros x used. f_equal. apply skip_unskip. intros collision.
  assert (same : x = y) by (apply injective; [now apply supported|exact y_here|exact collision]).
  subst x. exact (absent_term_name n y u absent used).
Qed.
