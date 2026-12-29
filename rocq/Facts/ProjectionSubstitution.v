(* A projection found at a carrier keeps its index and acts on its target type. *)
From Stdlib Require Import PeanoNat List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientSyntax SourceSubstitution.
Import ListNotations.

Local Lemma locate_decomposition es later i ls e rs j :
  locate_ later es i = Some (ls, e, rs, j) ->
  rev ls ++ e :: rs = rev later ++ es /\ j < entry_size e.
Proof.
  revert later i. induction es as [|a es IH]; intros later i found; [discriminate|].
  cbn [locate_] in found. destruct (i <? entry_size a) eqn:inside.
  - inversion found; subst. split; [reflexivity|now apply Nat.ltb_lt].
  - destruct (IH (a :: later) _ found) as [decomposition within].
    cbn [rev] in decomposition. rewrite <- app_assoc in decomposition.
    now split.
Qed.

Local Lemma locate_after_prefix before e rs later j :
  j < entry_size e ->
  locate_ later (before ++ e :: rs) (total entry_size before + j) =
  Some (rev before ++ later, e, rs, j).
Proof.
  revert later. induction before as [|a before IH]; intros later within.
  - cbn [app total locate_ Nat.add rev]. apply Nat.ltb_lt in within. now rewrite within.
  - cbn [app total locate_].
    assert ((entry_size a + total entry_size before + j <? entry_size a) = false)
      by (apply Nat.ltb_ge; lia).
    rewrite H. replace (entry_size a + total entry_size before + j - entry_size a)
      with (total entry_size before + j) by lia.
    rewrite IH by exact within. cbn [rev]. now rewrite <- app_assoc.
Qed.

Local Lemma projection_at_carrier before rs B :
  let es := before ++ proj B :: carrier :: rs in
  let i := total entry_size before + 1 in
  proj_of es i = Some (var (i - 1), wk i B).
Proof.
  cbv zeta. unfold proj_of, locate.
  replace (before ++ proj B :: carrier :: rs) with ((before ++ [proj B]) ++ carrier :: rs)
    by now rewrite <- app_assoc.
  replace (total entry_size before + 1) with (total entry_size (before ++ [proj B]) + 0)
    by (rewrite total_entry_size_app; cbn [entry_size total]; lia).
  rewrite locate_after_prefix by (cbn [entry_size]; lia).
  rewrite rev_app_distr. reflexivity.
Qed.

Local Lemma reversed_entry_width es : total entry_size (rev es) = total entry_size es.
Proof.
  induction es as [|e es IH]; [reflexivity|].
  cbn [rev total]. rewrite total_entry_size_app, IH. cbn [total]. lia.
Qed.

Local Lemma projection_decomposition es i p D :
  proj_of es i = Some (p, D) ->
  exists before B rs,
    es = before ++ proj B :: carrier :: rs /\
    i = total entry_size before + 1 /\ p = var (i - 1) /\ D = wk i B.
Proof.
  unfold proj_of, locate.
  destruct (locate_ [] es i) as [[[[ls e] rs] j]|] eqn:found; [|discriminate].
  destruct ls as [|a ls]; [discriminate|]. destruct a, e; try discriminate.
  intros same. injection same as <- <-.
  destruct (locate_decomposition _ _ _ _ _ _ _ found) as [decomposition within].
  pose proof (PlacesAmbientFamilies.locate_width_before _ _ _ _ _ _ _ found) as skipped.
  exists (rev ls), B, rs.
  cbn [rev app] in decomposition. rewrite <- app_assoc in decomposition.
  cbn [app] in decomposition. split; [now symmetry|].
  rewrite reversed_entry_width. cbn [total entry_size] in skipped, within.
  repeat split. lia.
Qed.

Lemma projection_substitution f es i p B :
  proj_of es i = Some (p, B) ->
  let g := up_sub (total entry_size es) f in
  proj_of (substitute_entries f es) i = Some (sub g p, sub g B).
Proof.
  intros found. destruct (projection_decomposition _ _ _ _ found)
    as (before & D & rs & -> & -> & -> & ->).
  cbv zeta. rewrite substitute_entries_app. cbn [total entry_size].
  rewrite !substitute_entries_cons.
  set (j := total entry_size before + 1).
  set (base := up_sub (S (total entry_size rs)) f).
  set (pre := substitute_entries (up_sub (S (S (total entry_size rs))) f) before).
  change (proj_of (pre ++ proj (sub base D) :: carrier :: substitute_entries f rs) j =
    Some (sub (up_sub (total entry_size (before ++ proj D :: carrier :: rs)) f) (var (j - 1)),
      sub (up_sub (total entry_size (before ++ proj D :: carrier :: rs)) f) (wk j D))).
  assert (width : total entry_size pre + 1 = j) by (unfold pre, j; now rewrite substitute_entries_size).
  pose proof (projection_at_carrier pre (substitute_entries f rs) (sub base D)) as projected.
  cbv zeta in projected. rewrite width in projected. rewrite projected.
  rewrite total_entry_size_app. cbn [total entry_size Nat.add].
  assert (width_split : total entry_size before + S (S (total entry_size rs)) =
    j + S (total entry_size rs)) by (unfold j; lia).
  rewrite width_split, sub_wk_across.
  unfold base. change (sub (up_sub (j + S (total entry_size rs)) f) (var (j - 1)))
    with (up_sub (j + S (total entry_size rs)) f (j - 1)).
  rewrite (up_sub_keeps _ _ (j - 1)) by (unfold j; lia).
  reflexivity.
Qed.

Lemma target_projection_substitution f es A p B :
  proj_of es (target_of A) = Some (p, B) ->
  let g := up_sub (total entry_size es) f in
  proj_of (substitute_entries f es) (target_of (sub_ty g A)) = Some (sub g p, sub g B).
Proof.
  intros found. cbv zeta.
  assert (inside : target_of A < total entry_size es).
  { destruct (Nat.lt_ge_cases (target_of A) (total entry_size es)); [assumption|].
    rewrite projection_of_outside in found by assumption. discriminate. }
  assert (positive : target_of A <> 0).
  { intros zero. rewrite zero, projection_of_zero in found. discriminate. }
  assert (same : target_of (sub_ty (up_sub (total entry_size es) f) A) = target_of A).
  { clear found. induction A as [|Xs Z|k g A IH t u]; [reflexivity| |exact (IH inside positive)].
    destruct Z; try (exfalso; apply positive; reflexivity).
    change ((match up_sub (total entry_size es) f n with var j => j | _ => 0 end) = n).
    now rewrite up_sub_keeps by exact inside. }
  now rewrite same, projection_substitution with (p := p) (B := B).
Qed.
