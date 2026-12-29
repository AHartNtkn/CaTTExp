(* The component selected at a recorded prefix is stable under ambient substitution. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Morphisms.
From CaTTExp.Facts Require Import Substitution.
Import ListNotations.

Lemma locate_decomposition es later i ls e rs j :
  locate_ later es i = Some (ls, e, rs, j) ->
  rev ls ++ e :: rs = rev later ++ es /\
  j < entry_size e /\
  total entry_size ls + j = total entry_size later + i.
Proof.
  revert later i. induction es as [|a es IH]; intros later i found; [discriminate|].
  cbn [locate_] in found. destruct (i <? entry_size a) eqn:inside.
  - inversion found; subst. apply Nat.ltb_lt in inside. now repeat split.
  - destruct (IH (a :: later) _ found) as (layout & within & offset).
    cbn [rev] in layout. rewrite <- app_assoc in layout.
    apply Nat.ltb_ge in inside. cbn [total] in offset.
    repeat split; try assumption. lia.
Qed.

Lemma locate_after_prefix before e rs later j :
  j < entry_size e ->
  locate_ later (before ++ e :: rs) (total entry_size before + j) =
  Some (rev before ++ later, e, rs, j).
Proof.
  revert later. induction before as [|a before IH]; intros later within.
  - cbn [app total locate_ Nat.add rev]. apply Nat.ltb_lt in within. now rewrite within.
  - cbn [app total locate_].
    assert (after : (entry_size a + total entry_size before + j <? entry_size a) = false)
      by (apply Nat.ltb_ge; lia).
    rewrite after. replace (entry_size a + total entry_size before + j - entry_size a)
      with (total entry_size before + j) by lia.
    rewrite IH by exact within. cbn [rev]. now rewrite <- app_assoc.
Qed.

Lemma reversed_entry_width es : total entry_size (rev es) = total entry_size es.
Proof.
  assert (app_width : forall before after,
    total entry_size (before ++ after) = total entry_size before + total entry_size after).
  { intros before after. induction before; cbn; lia. }
  induction es as [|e es IH]; [reflexivity|].
  cbn [rev total]. rewrite app_width, IH. cbn [total]. lia.
Qed.

Lemma is_carrier_iff es i : is_carrier es i = true <-> carrier_at es i.
Proof.
  split.
  - unfold is_carrier, locate.
    destruct (locate_ [] es i) as [(((ls, e), rs), j)|] eqn:found; [|discriminate].
    destruct e; try discriminate. intros _.
    destruct (locate_decomposition _ _ _ _ _ _ _ found) as (layout & within & offset).
    cbn [rev app] in layout. cbn [entry_size total] in within, offset.
    replace i with (total entry_size (rev ls)) by (rewrite reversed_entry_width; lia).
    rewrite <- layout. apply carrier_at_prefix.
  - intros [later earlier]. unfold is_carrier, locate.
    replace (total entry_size later) with (total entry_size later + 0) by lia.
    rewrite locate_after_prefix by (cbn [entry_size]; lia). reflexivity.
Qed.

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
