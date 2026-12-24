(* The ordinary last signature of a pullback and its syntactic recognition.
   A pullback over a fixed base may depend on earlier carrier maps on
   either side. Read that dependency without changing the signature rows. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Brep Core.StructureNames.
Import ListNotations.

Section Pullbacks.
Context {K : Type}.
Local Abbreviation v := (@var K).

(* Reversing the comparison cell preserves the two legs. Both orders
   are ordinary last signatures, and duality interchanges them. *)
Definition pullback_signature_at (reverse_comparison : bool) : Ctx K :=
  let ob x y := arr star (v x) (v y) in
  let left := comp (v 5) (v 0) (v 6) (v 1) (v 2) in
  let right := comp (v 5) (v 3) (v 7) (v 1) (v 4) in
  fold_left extend
    [star; star; ob 0 1; star; ob 3 1; star; ob 5 0; ob 5 3;
     if reverse_comparison then eqv (ob 5 1) right left
     else eqv (ob 5 1) left right] empty.

Definition pullback_signature : Ctx K := pullback_signature_at false.

Record pullback_span := {
  reverse_comparison : bool;
  left_object : Tm K;
  base_object : Tm K;
  left_map : Tm K;
  right_object : Tm K;
  right_map : Tm K
}.

Context (st : st_name -> K).

Definition pullback_term (b : pullback_span) : Tm K :=
  at_head st s_form false 5 5 (sig_ix (pullback_signature_at (reverse_comparison b)))
    (subs [left_object b; base_object b; left_map b; right_object b; right_map b]).

Context (same : K -> K -> bool).

Definition span_at dir A P f B g : pullback_span :=
  {| reverse_comparison := dir; left_object := A; base_object := P;
     left_map := f; right_object := B; right_map := g |}.

Definition read_pullback (t : Tm K) : option pullback_span :=
  match t with
  | former h (d_ctx signature [] d_nil)
      (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend
        sub_empty A) P) f) B) g) =>
      if same h (st (mk_st s_form false 5 5)) then
        if eqb_ctx K same signature (pullback_signature_at false) then
          Some (span_at false A P f B g)
        else if eqb_ctx K same signature (pullback_signature_at true) then
          Some (span_at true A P f B g)
        else None
      else None
  | _ => None
  end.

Lemma read_pullback_term (same_refl : forall h, same h h = true) b :
  read_pullback (pullback_term b) = Some b.
Proof.
  destruct b as [dir A P f B g]. unfold read_pullback, pullback_term, at_head, sig_ix.
  cbn [reverse_comparison left_object base_object left_map right_object right_map subs fold_left].
  rewrite same_refl.
  destruct dir.
  - assert (different : eqb_ctx K same (pullback_signature_at true)
        (pullback_signature_at false) = false) by reflexivity.
    rewrite different, (proj1 (proj2 (proj2 (eqb_refl K same same_refl)))).
    reflexivity.
  - rewrite (proj1 (proj2 (proj2 (eqb_refl K same same_refl)))). reflexivity.
Qed.

Lemma read_pullback_sound (same_sound : forall h k, same h k = true -> h = k) t b :
  read_pullback t = Some b -> t = pullback_term b.
Proof.
  unfold read_pullback. destruct t as [|D A s|h ix s]; try discriminate.
  repeat match goal with
  | |- match ?x with _ => _ end = _ -> _ =>
      lazymatch type of x with bool => fail | _ => destruct x; try discriminate end
  end.
  destruct (same h (st (mk_st s_form false 5 5))) eqn:head; [|discriminate].
  apply same_sound in head as ->.
  destruct (eqb_ctx K same c (pullback_signature_at false)) eqn:forward.
  - apply (proj1 (proj2 (proj2 (eqb_sound K same same_sound)))) in forward as ->.
    now intros [= <-].
  - destruct (eqb_ctx K same c (pullback_signature_at true)) eqn:backward; [|discriminate].
    apply (proj1 (proj2 (proj2 (eqb_sound K same same_sound)))) in backward as ->.
    now intros [= <-].
Qed.

Definition carrier_map_entry q (prefix : Ctx K) (A P f : Tm K) : bool :=
  match A, f with
  | var k, var d =>
      sort_at q prefix k && Nat.ltb k d &&
      match lookup prefix d with
      | Some T => eqb_ty K same T (arr star A P)
      | None => false
      end
  | _, _ => false
  end.

Definition fixed_base_leg q (prefix : Ctx K) (A P f : Tm K) : bool :=
  negb (uses_from q A || uses_from q f) || carrier_map_entry q prefix A P f.

(* The caller passes the prefix preceding the entry that uses the source.
   Formation and each term argument are also checked by ordinary typing. *)
Definition fixed_base_pullback q (prefix : Ctx K) (t : Tm K) : bool :=
  match read_pullback t with
  | Some b =>
      tm_in (len prefix) t && negb (uses_from q (base_object b)) &&
      fixed_base_leg q prefix (left_object b) (base_object b) (left_map b) &&
      fixed_base_leg q prefix (right_object b) (base_object b) (right_map b)
  | None => false
  end.

Lemma fixed_base_pullback_scoped q prefix t :
  fixed_base_pullback q prefix t = true -> tm_in (len prefix) t = true.
Proof.
  unfold fixed_base_pullback. destruct (read_pullback t); [|discriminate].
  rewrite !andb_true_iff. tauto.
Qed.

Lemma carrier_map_entry_sound
    (same_sound : forall h k, same h k = true -> h = k) q prefix A P f :
  carrier_map_entry q prefix A P f = true ->
  exists k d, A = v k /\ f = v d /\ sort_at q prefix k = true /\
    k < d /\ lookup prefix d = Some (arr star A P).
Proof.
  destruct A as [k|D B args|h ix args]; try discriminate.
  destruct f as [d|D B args|h ix args]; try discriminate.
  cbn [carrier_map_entry]. rewrite !andb_true_iff.
  intros [[carrier earlier] typed]. apply Nat.ltb_lt in earlier.
  destruct (lookup prefix d) as [T|] eqn:found; [|discriminate].
  apply (proj1 (eqb_sound K same same_sound)) in typed as ->.
  now exists k, d.
Qed.

Lemma fixed_base_pullback_sound
    (same_sound : forall h k, same h k = true -> h = k) q prefix t :
  fixed_base_pullback q prefix t = true ->
  exists b, t = pullback_term b /\ tm_in (len prefix) t = true /\
    uses_from q (base_object b) = false /\
    fixed_base_leg q prefix (left_object b) (base_object b) (left_map b) = true /\
    fixed_base_leg q prefix (right_object b) (base_object b) (right_map b) = true.
Proof.
  unfold fixed_base_pullback.
  destruct (read_pullback t) as [b|] eqn:read; [|discriminate].
  rewrite !andb_true_iff. intros [[[scoped fixed] l] r].
  apply negb_true_iff in fixed. exists b. repeat split; auto.
  now apply read_pullback_sound.
Qed.
(* A classification made at the entry remains valid in a longer
   telescope. In particular appending operations cannot change the map
   entry read for a leg. *)
Lemma carrier_map_entry_extend q prefix A P f B :
  (forall h k, same h k = true -> h = k) ->
  (forall h, same h h = true) ->
  carrier_map_entry q prefix A P f = true ->
  carrier_map_entry q (extend prefix B) A P f = true.
Proof.
  intros sound refl c.
  destruct (carrier_map_entry_sound sound _ _ _ _ _ c)
    as (k & d & -> & -> & carrier & earlier & typed).
  pose proof (lookup_below _ _ _ typed) as bound.
  cbn [carrier_map_entry]. unfold sort_at in carrier |- *.
  cbn [lookup].
  rewrite (proj2 (Nat.eqb_neq k (len prefix))) by lia.
  rewrite (proj2 (Nat.eqb_neq d (len prefix))) by lia.
  rewrite carrier, (proj2 (Nat.ltb_lt k d) earlier), typed,
    (proj1 (eqb_refl K same refl)).
  reflexivity.
Qed.

Lemma fixed_base_leg_extend q prefix A P f B :
  (forall h k, same h k = true -> h = k) ->
  (forall h, same h h = true) ->
  fixed_base_leg q prefix A P f = true ->
  fixed_base_leg q (extend prefix B) A P f = true.
Proof.
  intros sound refl c. unfold fixed_base_leg in *.
  apply orb_true_iff in c as [fixed|carrier]; apply orb_true_iff.
  - now left.
  - right. now apply carrier_map_entry_extend.
Qed.

Lemma fixed_base_pullback_extend q prefix t B :
  (forall h k, same h k = true -> h = k) ->
  (forall h, same h h = true) ->
  fixed_base_pullback q prefix t = true ->
  fixed_base_pullback q (extend prefix B) t = true.
Proof.
  intros sound refl c. unfold fixed_base_pullback in *.
  destruct (read_pullback t) as [b|]; [|discriminate].
  rewrite !andb_true_iff in c |- *.
  destruct c as [[[scoped fixed] l] r].
  repeat split; auto using fixed_base_leg_extend.
  apply (proj1 (proj2 (in_more (len prefix) (len (extend prefix B))
    ltac:(cbn [len]; lia)))).
  exact scoped.
Qed.
End Pullbacks.
