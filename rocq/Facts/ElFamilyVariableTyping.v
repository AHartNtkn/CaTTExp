(* Read the carrier and fibration fields of an ordinary El from a checked signature context. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationSubstitution MorphismPrefixFormation OrderedTensorFamilyRows
  Substitution TypedRenaming.
Import ListNotations.

Local Lemma indexed_family_part k j :
  j < fib_size -> part_of (vs k fib_size) j = var (k+(7-j)).
Proof.
  intros bound. unfold part_of, vs, fib_size in *.
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Local Lemma family_type_lookup earlier v s j :
  j < fib_size ->
  nth_error (sg_ctx (el v s :: carrier :: earlier)) (7-j) =
  Some (fib_ty v s (var j) (var (j-1)) (var (j-2)) j
    (var (j-3)) (var (j-4)) (var (j-5)) (var (j-6)) (var (j-7))).
Proof.
  intro bound. unfold fib_size in bound.
  do 8 (destruct j as [|j]; [reflexivity|]). lia.
Qed.

Local Lemma raised_family_entry_type v s k j :
  j < fib_size ->
  wk_ty (S (k+(7-j))) (fib_ty v s (var j) (var (j-1)) (var (j-2)) j
    (var (j-3)) (var (j-4)) (var (j-5)) (var (j-6)) (var (j-7))) =
  fib_ty_at v s (var (k+fib_size)) (vs k fib_size) j.
Proof.
  intro bound. unfold wk_ty, fib_ty_at.
  rewrite ren_ty_as_sub, fib_ty_substitution.
  cbn [sub tr_tm].
  rewrite !indexed_family_part by (unfold fib_size; lia).
  unfold fib_size in bound |- *.
  destruct j as [|[|[|[|[|[|[|[|j]]]]]]]].
  all: try lia; cbn [Nat.sub].
  all: repeat match goal with
  | |- context[var (S (?base + ?l) + ?r)] =>
      let offset := eval compute in (1+l+r) in
      replace (S (base+l)+r) with (base+offset) by lia
  end.
  all: reflexivity.
Qed.

Theorem ordinary_el_family_typed Σ Γ es i v s G :
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  proj_of es i = None -> el_of es i = Some (Fam v s G) ->
  length G = fib_size /\ derivable Σ (j_tm (sg_ctx es ++ Γ) (var i) star) /\
  Forall (derivable Σ) (families_ok (sg_ctx es ++ Γ) [Fibration (var i) v s G]).
Proof.
  intros context no_proj found.
  destruct (OrderedTensorFamilyRows.ordinary_el_layout es i (Fam v s G) no_proj found)
    as (later & earlier & v0 & s0 & layout & -> & family).
  inversion family; subst v0 s0 G.
  set (k := total entry_size later).
  assert (suffix : skipn k (sg_ctx es) = sg_ctx (el v s :: carrier :: earlier)).
  { rewrite layout. exact (signature_context_suffix later (el v s :: carrier :: earlier)). }
  assert (lookup : forall j A, nth_error (sg_ctx (el v s :: carrier :: earlier)) j = Some A ->
      nth_error (sg_ctx es ++ Γ) (k+j) = Some A).
  { intros j A located. rewrite nth_error_app1.
    - now rewrite <- nth_error_skipn, suffix.
    - apply nth_error_Some. rewrite <- nth_error_skipn, suffix, located. discriminate. }
  split; [unfold vs; now rewrite length_map, length_seq|].
  split.
  - exact (variable_derivable Σ _ (k+fib_size) star context (lookup fib_size star eq_refl)).
  - unfold families_ok. cbn [flat_map base variance its_side data]. rewrite app_nil_r, Forall_map, Forall_forall.
    intros j in_range. apply in_seq in in_range as [_ bound].
    rewrite indexed_family_part by exact bound.
    rewrite <- raised_family_entry_type by exact bound.
    exact (variable_derivable Σ _ (k+(7-j)) _ context (lookup _ _ (family_type_lookup earlier v s j bound))).
Qed.
