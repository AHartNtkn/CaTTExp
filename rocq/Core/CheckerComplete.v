(* The checker of Core/Typing.v finds every typed judgment. [checks_sound] says that what
   it accepts is typed. Here is the converse, for every table whose test of heads is
   reflexive: a typed term is accepted, with every fuel from some number on. So the
   judgments that the checker accepts are exactly the typed ones ([checks_iff]). The
   fuel counts the depth of premises. For a table with a rank of heads that falls from a
   row to its premises, the fuel is computed from the term, so typing is decidable
   ([decide_iff]). That the kernel's table has such a rank is not proved here. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing.
Import ListNotations.

Section Complete.
Context (K : Type) (T : table K) (name_refl : forall k, same_name K T k k = true).
Local Notation ck := (check_premises K T).
(* From some fuel on *)
Definition eventually (f : nat -> bool) : Prop := exists n, forall m, n <= m -> f m = true.
Lemma always f : (forall m, f m = true) -> eventually f. Proof. intros h. exists 0. auto. Qed.
Lemma both f g : eventually f -> eventually g -> eventually (fun m => f m && g m).
Proof. intros [a ha] [b hb]. exists (a + b). intros m l. rewrite ha, hb by lia. reflexivity. Qed.
Lemma same f g : (forall m, f m = true -> g m = true) -> eventually f -> eventually g.
Proof. intros e [a h]. exists a. auto. Qed.
Lemma later f : eventually f -> eventually (fun m => match m with 0 => false | S m => f m end).
Proof. intros [a h]. exists (S a). intros [|m] l; [lia|]. apply h. lia. Qed.
Definition finds G t A m : bool := is_type K T (infer K T (ck m) G t) A.
Lemma is_type_refl A : is_type K T (Some A) A = true. Proof. apply (proj1 (eqb_refl K (same_name K T) name_refl)). Qed.
Lemma found_type G t A m : finds G t A m = true -> infer K T (ck m) G t = Some A. Proof. apply is_type_sound. Qed.

Fixpoint complete_ctx G (d : ok_ctx K T G) {struct d} : eventually (fun m => check_ctx K T (ck m) G)
with complete_ty G A (d : ok_ty K T G A) {struct d} : eventually (fun m => check_ty K T (ck m) G A)
with complete_tm G t A (d : ok_tm K T G t A) {struct d} : eventually (finds G t A)
with complete_sub G s D (d : ok_sub K T G s D) {struct d} : eventually (fun m => check_sub K T (ck m) G s D)
with complete_premise h (d : ok_premise K T h) {struct d} : eventually (fun m => check_premise K T (ck m) h)
with complete_all hs (d : ok_all K T hs) {struct d} : eventually (fun m => forallb (check_premise K T (ck m)) hs).
Proof.
  - destruct d as [|G A g a]; [now apply always|]. exact (both _ _ (complete_ctx _ g) (complete_ty _ _ a)).
  - destruct d as [G|G A t u h a x y|G A t u a x y|G A t u g h a x y]; [now apply always|..];
      pose proof (both _ _ (complete_ty _ _ a) (both _ _ (complete_tm _ _ _ x) (complete_tm _ _ _ y))) as all;
      revert all; apply same; intros m e; cbn [check_ty]; rewrite ?h; exact e.
  - destruct d as [G i A e|G D A t u s p c y sides ctx_ ty_ sub_|G k ix r s row_ all sub_].
    + apply always. intros m. unfold finds. cbn [infer]. rewrite e. apply is_type_refl.
    + pose proof (both _ _ (complete_ctx _ ctx_) (both _ _ (complete_ty _ _ ty_) (complete_sub _ _ _ sub_))) as h.
      revert h. apply same. intros m e. unfold finds.
      change (infer K T (ck m) G (coh D (arr A t u) s)) with (if pasting K T D && (pure_ctx D && (pure_ty (arr A t u) && ((coherence_case K T D A t u || operation_case K T D A t u) &&
        (check_ctx K T (ck m) D && (check_ty K T (ck m) D (arr A t u) && check_sub K T (ck m) G s D))))) then Some (subst_ty (arr A t u) s) else None).
      rewrite p, c, y, sides, e. apply is_type_refl.
    + pose proof (both _ _ (later _ (complete_all _ all)) (complete_sub _ _ _ sub_)) as h.
      revert h. apply same. intros m e. unfold finds.
      change (infer K T (ck m) G (former k ix s)) with (match term_rows K T k ix with
        | Some r => if ck m (given r) && check_sub K T (ck m) G s (arity r) then Some (subst_ty (result r) s) else None | None => None end).
      rewrite row_.
      apply andb_true_iff in e as [e1 e2]. assert (e3 : ck m (given r) = true) by (destruct m; [discriminate|exact e1]).
      rewrite e3, e2. apply is_type_refl.
  - destruct d as [G|G s D t A a x]; [now apply always|]. exact (both _ _ (complete_sub _ _ _ a) (complete_tm _ _ _ x)).
  - destruct d as [D a|D A a x|D t A a x|D s E a x]; cbn [check_premise].
    + exact (complete_ctx _ a).
    + exact (both _ _ (complete_ctx _ a) (complete_ty _ _ x)).
    + exact (both _ _ (complete_ctx _ a) (complete_tm _ _ _ x)).
    + exact (both _ _ (complete_ctx _ a) (complete_sub _ _ _ x)).
  - destruct d as [|h hs a x]; [now apply always|]. exact (both _ _ (complete_premise _ a) (complete_all _ x)).
Qed.
Theorem checks_complete G t A : ok_ctx K T G -> ok_tm K T G t A -> eventually (fun m => checks K T m G t A).
Proof. intros g d. exact (both _ _ (complete_ctx _ g) (complete_tm _ _ _ d)). Qed.
Theorem checks_iff G t A : (exists m, checks K T m G t A = true) <-> inhabited (ok_ctx K T G * ok_tm K T G t A).
Proof.
  split; [intros [m e]; constructor; exact (checks_sound K T m G t A e)|]. intros [[g d]]. destruct (checks_complete G t A g d) as [n h]. exists n. now apply h.
Qed.
(* A computed bound. Suppose that the table has a rank of heads with their indexes, such
   that every head in the premises, the arity and the result of a typed row has a smaller rank
   than the row's own head. Then the fuel needed is one more than the highest rank in the
   judgment, and typing is decided by one run of the checker. *)
Section Bound.
Context (rank : K -> Data K -> nat).
Fixpoint high_ty (A : Ty K) : nat := match A with star => 0 | arrg B t u _ | eqv B t u => Nat.max (high_ty B) (Nat.max (high_tm t) (high_tm u)) end
with high_tm (t : Tm K) : nat := match t with
  | var _ => 0 | coh D A s => Nat.max (high_ctx D) (Nat.max (high_ty A) (high_sub s)) | former k ix s => Nat.max (rank k ix) (high_sub s) end
with high_ctx (G : Ctx K) : nat := match G with empty => 0 | extend G A => Nat.max (high_ctx G) (high_ty A) end
with high_sub (s : Sub K) : nat := match s with sub_empty => 0 | sub_extend s t => Nat.max (high_sub s) (high_tm t) end.
Definition high_premise (h : premise K) : nat := match h with
  | is_ctx D => high_ctx D | is_ty D A => Nat.max (high_ctx D) (high_ty A)
  | is_tm D t A => Nat.max (high_ctx D) (high_tm t) | is_sub D s E => Nat.max (high_ctx D) (high_sub s) end.
Hypothesis falls : forall k ix r, term_rows K T k ix = Some r -> ok_all K T (given r) -> high_ctx (arity r) < rank k ix /\ high_ty (result r) < rank k ix /\ Forall (fun h => high_premise h < rank k ix) (premises r).

Fixpoint enough_ctx G (d : ok_ctx K T G) {struct d} : forall m, high_ctx G < m -> check_ctx K T (ck m) G = true
with enough_ty G A (d : ok_ty K T G A) {struct d} : forall m, high_ty A < m -> check_ty K T (ck m) G A = true
with enough_tm G t A (d : ok_tm K T G t A) {struct d} : forall m, high_tm t < m -> finds G t A m = true
with enough_sub G s D (d : ok_sub K T G s D) {struct d} : forall m, high_sub s < m -> check_sub K T (ck m) G s D = true
with enough_premise h (d : ok_premise K T h) {struct d} : forall m, high_premise h < m -> check_premise K T (ck m) h = true
with enough_all hs (d : ok_all K T hs) {struct d} : forall m, Forall (fun h => high_premise h < m) hs -> forallb (check_premise K T (ck m)) hs = true.
Proof.
  - destruct d as [|G A g a]; intros m l; [reflexivity|]. cbn [high_ctx] in l. exact (andb_true_intro (conj (enough_ctx _ g m ltac:(lia)) (enough_ty _ _ a m ltac:(lia)))).
  - destruct d as [G|G A t u h a x y|G A t u a x y|G A t u g h a x y]; intros m l; [reflexivity|..]; cbn [high_ty] in l;
      pose proof (andb_true_intro (conj (enough_ty _ _ a m ltac:(lia)) (andb_true_intro (conj (enough_tm _ _ _ x m ltac:(lia)) (enough_tm _ _ _ y m ltac:(lia)))))) as e;
      cbn [check_ty]; rewrite ?h; exact e.
  - destruct d as [G i A e|G D A t u s p c y sides ctx_ ty_ sub_|G k ix r s row_ all sub_]; intros m l.
    + unfold finds. cbn [infer]. rewrite e. apply is_type_refl.
    + change (Nat.max (high_ctx D) (Nat.max (high_ty (arr A t u)) (high_sub s)) < m) in l.
      pose proof (enough_ctx _ ctx_ m ltac:(lia)) as e1. pose proof (enough_ty _ _ ty_ m ltac:(lia)) as e2. pose proof (enough_sub _ _ _ sub_ m ltac:(lia)) as e3. unfold finds.
      change (infer K T (ck m) G (coh D (arr A t u) s)) with (if pasting K T D && (pure_ctx D && (pure_ty (arr A t u) && ((coherence_case K T D A t u || operation_case K T D A t u) &&
        (check_ctx K T (ck m) D && (check_ty K T (ck m) D (arr A t u) && check_sub K T (ck m) G s D))))) then Some (subst_ty (arr A t u) s) else None).
      rewrite p, c, y, sides, e1, e2, e3. apply is_type_refl.
    + cbn [high_tm] in l. destruct (falls k ix r row_ all) as (l1 & l2 & l3). pose proof (enough_sub _ _ _ sub_ m ltac:(lia)) as e2.
      assert (e3 : ck m (given r) = true).
      { destruct m as [|m]; [lia|]. refine (enough_all _ all m _). constructor; [cbn [high_premise]; lia|]. revert l3. apply Forall_impl. intros h. lia. }
      unfold finds. change (infer K T (ck m) G (former k ix s)) with (match term_rows K T k ix with
        | Some r => if ck m (given r) && check_sub K T (ck m) G s (arity r) then Some (subst_ty (result r) s) else None | None => None end).
      rewrite row_, e3, e2. apply is_type_refl.
  - destruct d as [G|G s D t A a x]; intros m l; [reflexivity|]. cbn [high_sub] in l. exact (andb_true_intro (conj (enough_sub _ _ _ a m ltac:(lia)) (enough_tm _ _ _ x m ltac:(lia)))).
  - destruct d as [D a|D A a x|D t A a x|D s E a x]; intros m l; cbn [high_premise] in l; cbn [check_premise].
    + exact (enough_ctx _ a m l).
    + exact (andb_true_intro (conj (enough_ctx _ a m ltac:(lia)) (enough_ty _ _ x m ltac:(lia)))).
    + exact (andb_true_intro (conj (enough_ctx _ a m ltac:(lia)) (enough_tm _ _ _ x m ltac:(lia)))).
    + exact (andb_true_intro (conj (enough_ctx _ a m ltac:(lia)) (enough_sub _ _ _ x m ltac:(lia)))).
  - destruct d as [|h hs a x]; intros m l; [reflexivity|]. inversion l as [|? ? l1 l2]; subst. exact (andb_true_intro (conj (enough_premise _ a m l1) (enough_all _ x m l2))).
Qed.
Definition decide (G : Ctx K) (t : Tm K) (A : Ty K) : bool := checks K T (S (Nat.max (high_ctx G) (high_tm t))) G t A.
Theorem decide_iff G t A : decide G t A = true <-> inhabited (ok_ctx K T G * ok_tm K T G t A).
Proof.
  split; [intros e; constructor; exact (checks_sound K T _ G t A e)|]. intros [[g d]]. unfold decide, checks.
  set (m := S _). exact (andb_true_intro (conj (enough_ctx _ g m ltac:(unfold m; lia)) (enough_tm _ _ _ d m ltac:(unfold m; lia)))).
Qed.
End Bound.
End Complete.
