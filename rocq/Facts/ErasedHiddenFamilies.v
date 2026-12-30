(* When a detached suffix becomes ambient, its El data remain the same
   terms. Local El lookups above that suffix retain their declaration. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientSyntax RelativePlaceLookup SourceSubstitution.
Import ListNotations.

Lemma erased_suffix_el_data before erased i F :
  detached_prefix before -> el_of (before ++ erased) i = Some F ->
  el_of before i = Some F \/
    exists v s G, F = Fam v s G /\
      over_ctx (total entry_size before) (var i) /\
      Forall (over_ctx (total entry_size before)) G /\ length G = fib_size.
Proof.
  intros detached found.
  destruct (Nat.lt_ge_cases i (total entry_size before)) as [local|outside].
  - left. rewrite el_of_before_suffix in found by exact local. exact found.
  - right.
    pose (width := total entry_size before).
    replace i with (width + (i - width)) in found |- * by (unfold width; lia).
    rewrite el_of_at_detached_suffix in found by exact detached.
    destruct (el_of erased (i - width)) as [G|] eqn:family; [|discriminate].
    destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ family) as (v & s & k & -> & _).
    cbn [option_map] in found. injection found as image. subst F.
    rewrite RelativePlaceLookup.wk_fam_variables.
    exists v, s, (vs (width + k) fib_size).
    split; [reflexivity|]. split.
    + exists (var (i-width)). reflexivity.
    + split; [|unfold vs; now rewrite length_map, length_seq].
      apply Forall_forall. intros t member.
      unfold vs in member. apply in_map_iff in member as (j & <- & range).
      apply in_seq in range. exists (var (j-width)).
      change (var (width + (j-width)) = var j). f_equal. lia.
Qed.

Lemma scope_after_erasing_suffix kept erased t :
  over_ctx (total entry_size (kept ++ erased)) t -> over_ctx (total entry_size kept) t.
Proof.
  intros [u <-]. exists (wk (total entry_size erased) u).
  now rewrite total_entry_size_app, wk_add.
Qed.
