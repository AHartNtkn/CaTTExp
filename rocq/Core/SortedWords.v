(* Composites of cells of both sorts: arrows, cells of type ≡, and whiskers of cells of
   type ≡ by arrows (notes/surface-faithfulness.md §1).

   The type of an n-cell has n levels. A cell has the sort m when its levels below m are →
   and the others are ≡. So an n-cell of sort n + 1 is an arrow, and one of sort n is a
   cell of type ≡ between arrows. The generic composite of sort m is the composite of
   Surface/Words.v, along the same glued disks, with ≡ at the levels from m on, in the
   context and in its type. For m above both dimensions it is that composite. Otherwise it
   is a term of the coherence rule of Core/Contract.v.

   The kernel accepts these terms in every dimension: SortedTyped.v has the typing, also of [join] for typed cells
   that meet, and SortedForms.v the normal form of words. SortedWordsExamples.v computes the cases up to dimension 4, and checks (i≡) up to dimension 3. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Words.
From CaTTExp Require Surface.Words Core.Dag Syntax.
Import ListNotations.

Section Sorted.
Context {K : Type} (rule : coh_name -> K) (m : nat).
Definition cell_ty j : Ty K -> Tm K -> Tm K -> Ty K := if m <=? j then eqv else (fun A t u => arr A t u).
Fixpoint globe (name : nat -> nat) n : Ty K := match n with
  | 0 => star | S n => cell_ty (S n) (globe name n) (var (name (2 * n))) (var (name (2 * n + 1))) end.
Lemma globe_last name n : last_gaps (globe name n) = true.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [globe]. unfold cell_ty. now destruct (m <=? S n). Qed.
Fixpoint disk n : Ctx K := match n with
  | 0 => extend empty star | S n => extend (extend (disk n) (globe (fun i => i) n)) (globe (fun i => i) (S n)) end.
Lemma disk_last n : last_ctx (disk n) = true.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [disk last_ctx]. now rewrite IH, !globe_last. Qed.
Fixpoint glued_from k p n : Ctx K := match n with
  | 0 => disk p
  | S n => extend (extend (glued_from k p n) (globe (W.right_variable k p) (k + n))) (globe (W.right_variable k p) (S (k + n))) end.
Definition glued k p q := glued_from k p (q - k).
Definition vars (l : list nat) : Sub K := arguments (map var l).
Definition face_sub k p q side : Sub K :=
  let p' := W.first_face p q in let q' := W.second_face p q in
  let top := if p <? q then 2 * p else 2 * p' + side in let top' := if q <? p then 2 * q else 2 * q' + side in
  vars (seq 0 (2 * p') ++ [top] ++ skipn (2 * k + 1) (map (W.right_variable k p) (seq 0 (2 * q') ++ [top']))).
(* The coherence of the type A over the glued disks *)
Definition head k p q A s : Tm K := if m <=? Nat.max p q then coh_ rule (glued k p q) A s else coh (glued k p q) A s.
Fixpoint composite_type fuel k p q : Ty K := match fuel with 0 => star | S fuel =>
  if (p =? S k) && (q =? S k) then cell_ty (S k) (globe (fun i => i) k) (var (2 * k)) (var (W.right_variable k p (2 * k + 1)))
  else let p' := W.first_face p q in let q' := W.second_face p q in let A := composite_type fuel k p' q' in
    let face side := head k p' q' A (face_sub k p q side) in
    cell_ty (Nat.max p q) (subst_ty A (face_sub k p q 0)) (face 0) (face 1) end.
Definition glued_type k p q := composite_type (p + q) k p q.
Definition composite k p q s : Tm K := head k p q (glued_type k p q) s.
End Sorted.

(* ** Words of both sorts over the variables of a context, and their equality.

   This is the kernel form of Surface/TwoSorts.v. The equations are (A), (U) and (D₀) for
   arrows, for cells of type ≡ and for mixed whiskers, (u) |refl_t| = 1_t, and (i≡): |·|
   commutes with composites. As in Surface/Words.v they hold for raw cells, and every word
   in a chain of equations is asked to satisfy [ok], which is typing in the use. *)
Section Words.
Context {K : Type} (rule : coh_name -> K).
Local Abbreviation cell := (@cell K).
(* The sort of a cell of type A *)
Fixpoint sort (A : Ty K) : nat := match A with
  | star => 1 | arrg B _ _ _ => S (S (dim B)) | eqv B _ _ => if has_arrows B then S (dim B) else sort B end.
Definition join k (c d : cell) : cell :=
  let p := cdim c in let q := cdim d in let m := if p <? q then sort (fst d) else sort (fst c) in let s := glue_sub k (tower c) (tower d) in
  (subst_ty (glued_type rule m k p q) s, composite rule m k p q s).
Definition refl_cell (c : cell) : cell := (eqv (fst c) (snd c) (snd c), refl_ rule (fst c) (snd c)).
Definition unit_ (arrow : bool) (c : cell) : cell := if arrow then one c else refl_cell c.
Definition is_eqv (A : Ty K) : bool := match A with eqv _ _ _ => true | _ => false end.
Definition bar (c : cell) : cell := match fst c with eqv B a b => (arr B a b, arrow_of rule B a b (snd c)) | _ => c end.
(* The source or the target of c of dimension k *)
Definition end_ (last : bool) (c : cell) : cell := match fst c with arrg B a b _ | eqv B a b => (B, if last then b else a) | _ => c end.
Definition face last k (c : cell) : cell := Nat.iter (cdim c - k) (end_ last) c.
Definition composable k (c d : cell) := k < cdim c /\ k < cdim d /\ (cdim c = S k \/ cdim d = S k).
(* The words are of the last gap (Cells.v, last_gaps): the composites and units are, and a refl, a bar or a face
   is when its cell is. *)
Lemma composite_last m fuel k p q : last_gaps (composite_type rule m fuel k p q) = true.
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q; [reflexivity|]. cbn [composite_type]. unfold cell_ty.
  destruct (_ && _); cbv zeta; [destruct (m <=? _); cbn [last_gaps Nat.eqb andb]; apply globe_last|].
  destruct (m <=? _); cbn [last_gaps Nat.eqb andb]; now rewrite last_subst.
Qed.
Lemma join_last k c d : last_gaps (fst (join k c d)) = true.
Proof. unfold join. cbv zeta. cbn [fst]. rewrite last_subst. apply composite_last. Qed.
Lemma lift_last (A : Dag.Old.Ty Empty_set) : last_gaps (Dag.lift_ty (K := K) A) = true.
Proof. induction A as [|B IH t u]; [reflexivity|]. exact IH. Qed.
Lemma unit_last u c : last_gaps (fst c) = true -> last_gaps (fst (unit_ u c)) = true.
Proof. destruct u; cbn [unit_]; [intros _; unfold one; cbv zeta; cbn [fst]; rewrite last_subst; apply lift_last|now unfold refl_cell]. Qed.
Lemma bar_last c : last_gaps (fst (bar c)) = last_gaps (fst c).
Proof. destruct c as [[|B a b g|B a b] x]; reflexivity. Qed.
Lemma end_last l c : last_gaps (fst c) = true -> last_gaps (fst (end_ l c)) = true.
Proof. destruct c as [[|B a b g|B a b] x]; cbn [end_ fst last_gaps]; auto. now intros [_ h]%andb_true_iff. Qed.
Lemma face_last l k c : last_gaps (fst c) = true -> last_gaps (fst (face l k c)) = true.
Proof. unfold face. induction (cdim c - k) as [|n IH]; cbn [Nat.iter]; auto. intros h. now apply end_last, IH. Qed.
(* The same with the first or the last gap: where the sphere of a cell is that of a disk *)
Lemma unit_low u c : low_gaps (fst c) = true -> low_gaps (fst (unit_ u c)) = true.
Proof. destruct u; cbn [unit_]; [intros _; unfold one; cbv zeta; cbn [fst]; rewrite low_subst; apply last_low, lift_last|now unfold refl_cell]. Qed.
Lemma bar_low c : low_gaps (fst (bar c)) = low_gaps (fst c).
Proof. destruct c as [[|B a b g|B a b] x]; reflexivity. Qed.
Lemma end_low l c : low_gaps (fst c) = true -> low_gaps (fst (end_ l c)) = true.
Proof. destruct c as [[|B a b g|B a b] x]; cbn [end_ fst low_gaps]; auto. now intros [_ h]%andb_true_iff. Qed.
Lemma face_low l k c : low_gaps (fst c) = true -> low_gaps (fst (face l k c)) = true.
Proof. unfold face. induction (cdim c - k) as [|n IH]; cbn [Nat.iter]; auto. intros h. now apply end_low, IH. Qed.

Inductive law : cell -> cell -> Prop :=
| law_assoc k c d e : composable k c d -> composable k d e -> composable k (join k c d) e -> composable k c (join k d e) ->
    law (join k (join k c d) e) (join k c (join k d e))
| law_unit_left u k c : composable k (unit_ u (face false k c)) c -> law (join k (unit_ u (face false k c)) c) c
| law_unit_right u k c : composable k c (unit_ u (face true k c)) -> law (join k c (unit_ u (face true k c))) c
| law_whisker_right u k c d : last_gaps (fst c) = true -> composable k c d -> composable k (unit_ u c) d -> cdim d <= cdim c -> law (join k (unit_ u c) d) (unit_ u (join k c d))
| law_whisker_left u k c d : last_gaps (fst d) = true -> composable k c d -> composable k c (unit_ u d) -> cdim c <= cdim d -> law (join k c (unit_ u d)) (unit_ u (join k c d))
| law_distribute_left k f a b : 0 < k -> cdim f = 1 -> composable k a b -> law (join 0 f (join k a b)) (join k (join 0 f a) (join 0 f b))
| law_distribute_right k f a b : 0 < k -> cdim f = 1 -> composable k a b -> law (join 0 (join k a b) f) (join k (join 0 a f) (join 0 b f))
(* (u) *)
| law_bar_refl c : last_gaps (fst c) = true -> law (bar (refl_cell c)) (one c)
(* (i≡) *)
| law_bar_join k c d : last_gaps (fst c) = true -> last_gaps (fst d) = true -> composable k c d -> cdim c = cdim d -> law (bar (join k c d)) (join k (bar c) (bar d))
| law_bar_left k c d : last_gaps (fst d) = true -> composable k c d -> cdim c < cdim d -> law (bar (join k c d)) (join k c (bar d))
| law_bar_right k c d : last_gaps (fst c) = true -> composable k c d -> cdim d < cdim c -> law (bar (join k c d)) (join k (bar c) d).

Section Over.
Context (G : Ctx K).
Inductive word : cell -> Prop :=
| word_variable i A : lookup G i = Some A -> word (A, var i)
| word_unit u c : word c -> word (unit_ u c)
| word_bar c : is_eqv (fst c) = true -> word c -> word (bar c)
| word_join k c d : composable k c d -> word c -> word d -> word (join k c d).
Lemma word_last c : last_ctx G = true -> word c -> last_gaps (fst c) = true.
Proof.
  intros lG. induction 1 as [i A h|u c w IH|c e w IH|k c d cd w IH w' IH']; [exact (last_lookup G i A lG h)|now apply unit_last|now rewrite bar_last|apply join_last].
Qed.
Lemma word_low c : (forall i A, lookup G i = Some A -> low_gaps A = true) -> word c -> low_gaps (fst c) = true.
Proof.
  intros lG. induction 1 as [i A h|u c w IH|c e w IH|k c d cd w IH w' IH']; [exact (lG i A h)|now apply unit_low|now rewrite bar_low|apply last_low, join_last].
Qed.
Inductive word_eq (ok : cell -> Prop) : cell -> cell -> Prop :=
| eq_refl_ c : word c -> ok c -> word_eq ok c c
| eq_sym_ c d : word_eq ok c d -> word_eq ok d c
| eq_trans_ c d e : word_eq ok c d -> word_eq ok d e -> word_eq ok c e
| eq_law c d : word c -> word d -> ok c -> ok d -> law c d -> word_eq ok c d
| eq_unit u c d : word_eq ok c d -> ok (unit_ u c) -> ok (unit_ u d) -> word_eq ok (unit_ u c) (unit_ u d)
| eq_bar c d : is_eqv (fst c) = true -> is_eqv (fst d) = true -> word_eq ok c d -> ok (bar c) -> ok (bar d) -> word_eq ok (bar c) (bar d)
| eq_join k c d c' d' : composable k c d -> composable k c' d' -> ok (join k c d) -> ok (join k c' d') ->
    word_eq ok c c' -> word_eq ok d d' -> word_eq ok (join k c d) (join k c' d').
Lemma word_eq_ends ok c d : word_eq ok c d -> (word c /\ ok c) /\ (word d /\ ok d).
Proof. induction 1; intuition (constructor; assumption). Qed.
Lemma word_eq_mono (ok ok' : cell -> Prop) c d : (forall c, ok c -> ok' c) -> word_eq ok c d -> word_eq ok' c d.
Proof.
  intros into. induction 1; [now apply eq_refl_; auto|now apply eq_sym_|eapply eq_trans_; eauto|apply eq_law; auto|apply eq_unit; auto|apply eq_bar; auto|apply eq_join; auto].
Qed.
(* A chain that uses a union of an increasing sequence of conditions uses one of them *)
Lemma word_eq_compact (ok : nat -> cell -> Prop) c d : (forall n m c, n <= m -> ok n c -> ok m c) -> word_eq (fun c => exists n, ok n c) c d -> exists n, word_eq (ok n) c d.
Proof.
  intros up. assert (laters : forall n m a b, n <= m -> word_eq (ok n) a b -> word_eq (ok m) a b) by (intros n m a b le; apply word_eq_mono; eauto).
  induction 1 as [c w [n o]|c d _ [n IH]|c d e _ [n IH] _ [m IH']|c d wc wd [n o] [m o'] l|u c d _ [n IH] [m o] [l o']|c d ec ed _ [n IH] [m o] [l o']
    |k c d c' d' cd cd' [a o] [b o'] _ [n IH] _ [m IH']].
  - exists n. now apply eq_refl_.
  - exists n. now apply eq_sym_.
  - exists (n + m). apply eq_trans_ with d; [apply (laters n)|apply (laters m)]; auto; lia.
  - exists (n + m). apply eq_law; auto; [apply (up n)|apply (up m)]; auto; lia.
  - exists (n + m + l). apply eq_unit; [apply (laters n)|apply (up m)|apply (up l)]; auto; lia.
  - exists (n + m + l). apply eq_bar; auto; [apply (laters n)|apply (up m)|apply (up l)]; auto; lia.
  - exists (n + m + a + b). apply eq_join; auto; [apply (up a)|apply (up b)|apply (laters n)|apply (laters m)]; auto; lia.
Qed.
End Over.
End Words.
