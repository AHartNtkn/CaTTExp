(* The component selected at a recorded prefix is stable under ambient substitution. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Morphisms.
From CaTTExp.Facts Require Import Substitution.
Import ListNotations.

Local Lemma locate_outside later es i :
  total entry_size es <= i -> locate_ later es i = None.
Proof.
  revert later i. induction es as [|e es IH]; intros later i outside.
  - reflexivity.
  - cbn [total locate_] in *. destruct (i <? entry_size e) eqn:inside.
    + apply Nat.ltb_lt in inside. lia.
    + apply IH. lia.
Qed.

Lemma comp_index_outside es i :
  total entry_size es <= i -> comp_index es i = None.
Proof. intros outside. unfold comp_index, locate. now rewrite locate_outside. Qed.

Lemma source_comp_index_substitution es f t :
  source_comp_index es (sub (up_sub (total entry_size es) f) t) =
  source_comp_index es t.
Proof.
  destruct t as [i| | | | | | | | |]; try reflexivity.
  cbn [sub tr_tm]. unfold up_sub.
  destruct (i <? total entry_size es) eqn:local; [reflexivity|].
  apply Nat.ltb_ge in local. cbn [source_comp_index].
  rewrite (comp_index_outside _ _ local).
  destruct (f (i - total entry_size es)) as [j| | | | | | | | |]; try reflexivity.
  change (comp_index es (total entry_size es + j) = None).
  apply comp_index_outside. lia.
Qed.

Local Lemma locate_substituted_signature f d es later later' i :
  total mor_size later' = total mor_size later ->
  match locate_ later' (entries (sub_sg f (Sg d es))) i, locate_ later es i with
  | Some (ls', e', _, j'), Some (ls, e, rs, j) =>
      total mor_size ls' = total mor_size ls /\ e' = sub_entry (up_sub (total entry_size rs) f) e /\ j' = j
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert later later' i. induction es as [|e es IH]; intros later later' i count.
  - exact I.
  - change (match locate_ later'
      (sub_entry (up_sub (total entry_size es) f) e :: entries (sub_sg f (Sg d es))) i,
      locate_ later (e :: es) i with
    | Some (ls', e', _, j'), Some (ls, e, rs, j) =>
        total mor_size ls' = total mor_size ls /\ e' = sub_entry (up_sub (total entry_size rs) f) e /\ j' = j
    | None, None => True
    | _, _ => False
    end).
    cbn [locate_].
    assert (width : entry_size (sub_entry (up_sub (total entry_size es) f) e) = entry_size e)
      by apply entry_size_tr.
    rewrite width. destruct (i <? entry_size e).
    + now repeat split.
    + apply IH. cbn [total].
      assert (parts : mor_size (sub_entry (up_sub (total entry_size es) f) e) = mor_size e)
        by apply mor_size_tr.
      now rewrite parts, count.
Qed.

Lemma comp_index_substituted_signature f P i :
  comp_index (entries (sub_sg f P)) i = comp_index (entries P) i.
Proof.
  destruct P as [d es]. unfold comp_index, locate. cbn [entries].
  pose proof (locate_substituted_signature f d es [] [] i eq_refl) as located.
  destruct (locate_ [] (entries (sub_sg f (Sg d es))) i)
    as [(((ls', e'), rs'), j')|],
    (locate_ [] es i) as [(((ls, e), rs), j)|]; try contradiction; try reflexivity.
  destruct located as (count & -> & ->).
  destruct e; cbn [sub_entry tr_entry]; try reflexivity; now rewrite count.
Qed.

Theorem source_comp_index_substituted_signature f P t :
  source_comp_index (entries (sub_sg f P)) (sub (up_sub (sg_size P) f) t) =
  source_comp_index (entries P) t.
Proof.
  assert (same : forall u,
    source_comp_index (entries (sub_sg f P)) u = source_comp_index (entries P) u).
  { intros [i| | | | | | | | |]; cbn [source_comp_index];
      try reflexivity. apply comp_index_substituted_signature. }
  rewrite same. apply source_comp_index_substitution.
Qed.
