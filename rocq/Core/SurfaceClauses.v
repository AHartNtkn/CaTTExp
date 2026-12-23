(* The clauses of ≈ over the kernel without marks
   (notes/surface-faithfulness.md §1), and the theory T_≈ that they give.

   Clause (ii) makes a coherence u → v the identity when u ≈ v. So its condition uses
   ≈ itself, and ≈ uses T_≈. The use is positive, so the least such relation is built
   in steps: [level 0] is empty, and [level (S n)] has the clauses with ≈ of level n in
   the condition of (ii). [surface] is the union.
   - [surface_fixed]: [surface] satisfies its own definition. It has exactly the
     clauses, with ≈ over [surface] itself in the condition of (ii).
   - [surface_least]: it is contained in every relation that has the clauses.
   - [compact_tm]: a derivation of T_≈ uses finitely many levels.

   The clauses here are
   - (i) two words over a context that are equal by (A), (U) and (D₀) through typed words
     ([Core/Words.v]);
   - (ii) a coherence u → v of T with u ≈ v over its context, and the identity of u;
   - (i′) two pure terms with the same value in V_∞. Its equality is defined in Core/FreeValue.v. Here
     [same_value] is a parameter.
   - (i), (u) and (i≡) for words of both sorts, with refl and |·| ([Core/SortedWords.v]);
   - (i) for unbiased composites over linear pasting contexts, each equal to one bracketing of binary
     composites ([Core/PastingTree.v]);
   - (ii) for the coherence rule over contexts with entries of type ≡, at u → v (then it is
     1) and at u ≡ v (then it is refl), in both forms of the rule. The second form has a
     pattern, and there the ends of the pattern are asked to be related too.
   |coh_{u ≡ v}| ≈ 1 is no clause: it follows from (ii) in the argument of |·|, and (u).
   That is on paper, and not a lemma here.

   Some of this is wider than the note. Each clause is taken with every substitution of
   the right length, where the note takes those typed in T_≈. As in the note, G is a context
   of T_≈ in (i), for words of both kinds. In every form of (ii) the ends are any terms that the rule allows, where
   the note asks for words. For pure ends and the true V_∞ in (i′) this should add
   nothing, but [same_value] is a parameter, so it is not proved. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Words Core.SurfaceTheory Core.Contract Core.ArrowLaws Core.SortedWords Core.PastingTree.
Import ListNotations.

(* ** A larger relation gives a larger theory *)
Section Monotone.
Context (K : Type) (T : table K) (comparable : K -> Data K -> Data K -> Prop) (P Q : Tm K -> Tm K -> Prop) (into : forall t u, P t u -> Q t u).
Lemma step_mono : (forall A B, step_ty K P comparable A B -> step_ty K Q comparable A B) /\ (forall t u, step_tm K P comparable t u -> step_tm K Q comparable t u) /\
  (forall G H, step_ctx K P comparable G H -> step_ctx K Q comparable G H) /\ (forall s r, step_sub K P comparable s r -> step_sub K Q comparable s r) /\
  (forall d e, step_data K P comparable d e -> step_data K Q comparable d e).
Proof.
  apply step_ind; intros; first [apply step_clause; now apply into|apply step_back; now apply into|apply step_former|apply step_coh|apply step_var|constructor]; auto.
Qed.
Fixpoint mono_ctx G (d : sf_ctx K T P comparable G) : sf_ctx K T Q comparable G
with mono_ty G A (d : sf_ty K T P comparable G A) : sf_ty K T Q comparable G A
with mono_tm G t A (d : sf_tm K T P comparable G t A) : sf_tm K T Q comparable G t A
with mono_sub G s D (d : sf_sub K T P comparable G s D) : sf_sub K T Q comparable G s D
with mono_premise h (d : sf_premise K T P comparable h) : sf_premise K T Q comparable h
with mono_all hs (d : sf_all K T P comparable hs) : sf_all K T Q comparable hs.
Proof.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d; [now constructor|apply sf_coh; auto|eapply sf_former; eauto|eapply sf_convert; [eauto|eauto|now apply step_mono]].
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
Defined.
Lemma approx_mono G A t u : approx K T P comparable G A t u -> approx K T Q comparable G A t u.
Proof.
  induction 1 as [t [d]|t u v [d] one rest IH]; [constructor; constructor; now apply mono_tm|].
  apply approx_next with u; [constructor; now apply mono_tm|now apply step_mono|exact IH].
Qed.
End Monotone.

(* ** A derivation over a union of a chain is over one of its members *)
Section Compact.
Context (K : Type) (T : table K) (comparable : K -> Data K -> Data K -> Prop) (chain : nat -> Tm K -> Tm K -> Prop) (up : forall n t u, chain n t u -> chain (S n) t u).
Lemma chain_le n m t u : n <= m -> chain n t u -> chain m t u.
Proof. induction 1; auto. Qed.
Definition union t u := exists n, chain n t u.
Local Abbreviation some X := (exists n, X n).
Lemma step_compact : (forall A B, step_ty K union comparable A B -> exists n, step_ty K (chain n) comparable A B) /\
  (forall t u, step_tm K union comparable t u -> exists n, step_tm K (chain n) comparable t u) /\
  (forall G H, step_ctx K union comparable G H -> exists n, step_ctx K (chain n) comparable G H) /\
  (forall s r, step_sub K union comparable s r -> exists n, step_sub K (chain n) comparable s r) /\
  (forall d e, step_data K union comparable d e -> exists n, step_data K (chain n) comparable d e).
Proof.
  assert (lift : forall n m, n <= m -> forall t u, chain n t u -> chain m t u) by (intros; eapply chain_le; eauto).
  apply step_ind; intros;
    repeat match goal with H : exists n, _ |- _ => destruct H as [? H] end;
    try match goal with H : union _ _ |- _ => destruct H as [n H]; exists n; first [now apply step_clause|now apply step_back] end;
    repeat match goal with a : nat, b : nat |- _ =>
      let m := fresh "m" in set (m := Nat.max a b);
      repeat match goal with H : step_ty K (chain a) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift a m (Nat.le_max_l _ _))) in H
        | H : step_tm K (chain a) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift a m (Nat.le_max_l _ _))) in H
        | H : step_ctx K (chain a) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift a m (Nat.le_max_l _ _))) in H
        | H : step_sub K (chain a) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift a m (Nat.le_max_l _ _))) in H
        | H : step_data K (chain a) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift a m (Nat.le_max_l _ _))) in H
        | H : step_ty K (chain b) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift b m (Nat.le_max_r _ _))) in H
        | H : step_tm K (chain b) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift b m (Nat.le_max_r _ _))) in H
        | H : step_ctx K (chain b) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift b m (Nat.le_max_r _ _))) in H
        | H : step_sub K (chain b) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift b m (Nat.le_max_r _ _))) in H
        | H : step_data K (chain b) _ _ _ |- _ => apply (step_mono K comparable _ _ (lift b m (Nat.le_max_r _ _))) in H end;
      clearbody m; clear a b end;
    try match goal with m : nat |- _ => exists m; first [apply step_former|apply step_coh|constructor]; now auto end;
    exists 0; first [apply step_var|constructor]; auto.
Qed.
Lemma later_ctx n m G : n <= m -> sf_ctx K T (chain n) comparable G -> sf_ctx K T (chain m) comparable G.
Proof. intros le. apply mono_ctx. intros. eapply chain_le; eauto. Qed.
Lemma later_ty n m G A : n <= m -> sf_ty K T (chain n) comparable G A -> sf_ty K T (chain m) comparable G A.
Proof. intros le. apply mono_ty. intros. eapply chain_le; eauto. Qed.
Lemma later_tm n m G t A : n <= m -> sf_tm K T (chain n) comparable G t A -> sf_tm K T (chain m) comparable G t A.
Proof. intros le. apply mono_tm. intros. eapply chain_le; eauto. Qed.
Lemma later_sub n m G s D : n <= m -> sf_sub K T (chain n) comparable G s D -> sf_sub K T (chain m) comparable G s D.
Proof. intros le. apply mono_sub. intros. eapply chain_le; eauto. Qed.
Lemma later_premise n m h : n <= m -> sf_premise K T (chain n) comparable h -> sf_premise K T (chain m) comparable h.
Proof. intros le. apply mono_premise. intros. eapply chain_le; eauto. Qed.
Lemma later_all n m hs : n <= m -> sf_all K T (chain n) comparable hs -> sf_all K T (chain m) comparable hs.
Proof. intros le. apply mono_all. intros. eapply chain_le; eauto. Qed.
Lemma later_step n m A B : n <= m -> step_ty K (chain n) comparable A B -> step_ty K (chain m) comparable A B.
Proof. intros le. apply step_mono. intros. eapply chain_le; eauto. Qed.
Local Ltac later := first [eapply later_ctx|eapply later_ty|eapply later_tm|eapply later_sub|eapply later_premise|eapply later_all|eapply later_step]; [|eassumption]; lia.
Fixpoint compact_ctx G (d : sf_ctx K T union comparable G) : exists n, inhabited (sf_ctx K T (chain n) comparable G)
with compact_ty G A (d : sf_ty K T union comparable G A) : exists n, inhabited (sf_ty K T (chain n) comparable G A)
with compact_tm G t A (d : sf_tm K T union comparable G t A) : exists n, inhabited (sf_tm K T (chain n) comparable G t A)
with compact_sub G s D (d : sf_sub K T union comparable G s D) : exists n, inhabited (sf_sub K T (chain n) comparable G s D)
with compact_premise h (d : sf_premise K T union comparable h) : exists n, inhabited (sf_premise K T (chain n) comparable h)
with compact_all hs (d : sf_all K T union comparable hs) : exists n, inhabited (sf_all K T (chain n) comparable hs).
Proof.
  - destruct d as [|G A w a]; [exists 0; constructor; constructor|]. destruct (compact_ctx G w) as [n [w']], (compact_ty G A a) as [m [a']].
    exists (n + m). constructor. constructor; later.
  - destruct d as [G|G A t u h a x y|G A t u a x y|G A t u g h a x y]; [exists 0; constructor; constructor|..].
    all: destruct (compact_ty G A a) as [n [a']], (compact_tm G t A x) as [m [x']], (compact_tm G u A y) as [l [y']];
      exists (n + m + l); constructor; constructor; first [exact h|later].
  - destruct d as [G i A at_i|G D A t u s p1 p2 p3 p4 wd ty ds|G k ix r s row all ds|G t A B x b ab]; [exists 0; constructor; now constructor|..].
    + destruct (compact_ctx D wd) as [n [wd']], (compact_ty D _ ty) as [m [ty']], (compact_sub _ _ _ ds) as [l [ds']].
      exists (n + m + l). constructor. apply sf_coh; auto; later.
    + destruct (compact_all _ all) as [n [all']], (compact_sub _ _ _ ds) as [m [ds']]. exists (n + m). constructor. eapply sf_former; [exact row|later..].
    + destruct (compact_tm G t A x) as [n [x']], (compact_ty G B b) as [m [b']], (proj1 step_compact A B ab) as [l ab'].
      exists (n + m + l). constructor. apply sf_convert with A; later.
  - destruct d as [G|G s D t A ds x]; [exists 0; constructor; constructor|]. destruct (compact_sub G s D ds) as [n [ds']], (compact_tm G t _ x) as [m [x']].
    exists (n + m). constructor. constructor; later.
  - destruct d as [D w|D A w a|D t A w x|D s E w ds];
      [destruct (compact_ctx D w) as [n [w']]; exists n; constructor; now constructor|destruct (compact_ctx D w) as [n [w']]..].
    + destruct (compact_ty D A a) as [m [a']]. exists (n + m). constructor. constructor; later.
    + destruct (compact_tm D t A x) as [m [x']]. exists (n + m). constructor. constructor; later.
    + destruct (compact_sub D s E ds) as [m [ds']]. exists (n + m). constructor. constructor; later.
  - destruct d as [|h hs x all]; [exists 0; constructor; constructor|]. destruct (compact_premise h x) as [n [x']], (compact_all hs all) as [m [all']].
    exists (n + m). constructor. constructor; later.
Qed.
Lemma approx_compact G A t u : approx K T union comparable G A t u -> exists n, approx K T (chain n) comparable G A t u.
Proof.
  induction 1 as [t [d]|t u v [d] one rest [m IH]]; destruct (compact_tm G t A d) as [n [d']]; [exists n; constructor; now constructor|].
  destruct (proj1 (proj2 step_compact) t u one) as [l one']. exists (n + m + l). apply approx_next with u.
  - constructor. later.
  - revert one'. apply step_mono. intros. eapply chain_le; [|eassumption]. lia.
  - revert IH. apply approx_mono. intros. eapply chain_le; [|eassumption]. lia.
Qed.
End Compact.

(* ** The clauses *)
Section Clauses.
Context (K : Type) (T : table K) (comparable : K -> Data K -> Data K -> Prop) (same_value : Ctx K -> Tm K -> Tm K -> Prop) (rule : coh_name -> K).
Local Abbreviation in_T G t A := (inhabited (ok_tm K T G t A)).
(* Equality of words over the variables of G by (A), (U) and (D₀), through words that satisfy [typed] *)
Definition equal_over (typed : Ctx K -> Tm K -> Ty K -> Prop) G (c d : @cell K) : Prop :=
  W.word_eq (W.variable (in_ctx G)) (fun x => exists c, x = in_cell c /\ typed G (snd c) (fst c)) (in_cell c) (in_cell d).
(* The same for words of both sorts, with refl and |·|, and with (u) and (i≡) *)
Definition sorted_over (typed : Ctx K -> Tm K -> Ty K -> Prop) G (c d : @cell K) : Prop := word_eq rule G (fun c => typed G (snd c) (fst c)) c d.
(* A sphere filled at the type → or ≡, and the trivial filler of (l, l): 1 or refl *)
Definition between (arrow : bool) (A : Ty K) l r : Ty K := if arrow then arr A l r else eqv A l r.
Definition trivial (arrow : bool) (A : Ty K) l s : Tm K := if arrow then subst_tm (snd (one (A, l))) s else refl_ rule (subst_ty A s) (subst_tm l s).
(* A tree of composites over D as a word, with the variables of D at the leaves *)
Fixpoint tree_word (D : Ctx K) (t : tree) : @cell K := match t with
  | Leaf i => (match lookup D i with Some A => A | None => star end, var i) | Join k a b => SortedWords.join rule k (tree_word D a) (tree_word D b) end.
(* The generic term of the coherence rule over D at A: CaTT's rule, or the first form over contexts with entries of type ≡ *)
Definition over D (A : Ty K) (t : Tm K) : Prop := t = coh D A (ids (len D)) \/ exists G0 A0 keep, t = former (rule plain_name) (index D A G0 A0 keep) (ids (len D)).
Inductive clauses (context : Ctx K -> Prop) (typed : Ctx K -> Tm K -> Ty K -> Prop) (rel : Ctx K -> Ty K -> Tm K -> Tm K -> Prop) : Tm K -> Tm K -> Prop :=
(* (i) *)
| clause_word G c d s : context G -> equal_over typed G c d -> sub_len s = len G -> clauses context typed rel (subst_tm (snd c) s) (subst_tm (snd d) s)
(* (ii) *)
| clause_unit D A l r s : in_T D (coh D (arr A l r) (ids (len D))) (arr A l r) -> rel D A l r -> sub_len s = len D ->
    clauses context typed rel (coh D (arr A l r) s) (subst_tm (snd (one (A, l))) s)
(* (i′) *)
| clause_value G A B l r s : pure_ctx G = true -> pure_tm l = true -> pure_tm r = true -> in_T G l A -> in_T G r B -> same_value G l r -> sub_len s = len G ->
    clauses context typed rel (subst_tm l s) (subst_tm r s)
(* (i), (u) and (i≡) for words of both sorts *)
| clause_sorted G c d s : context G -> low_ctx G = true -> sorted_over typed G c d -> sub_len s = len G -> clauses context typed rel (subst_tm (snd c) s) (subst_tm (snd d) s)
(* (i) for unbiased composites. Over a linear pasting context, a coherence is the word of binary composites of the
   top cells, when that word has the type of the coherence. *)
| clause_linear D A t s : linear D = true -> inhabited (ok_ctx K T D) -> over D A t -> in_T D t A ->
    typed D (snd (tree_word D (tree_of (dims D)))) (fst (tree_word D (tree_of (dims D)))) -> typed D (snd (tree_word D (tree_of (dims D)))) A ->
    sub_len s = len D -> clauses context typed rel (subst_tm t s) (subst_tm (snd (tree_word D (tree_of (dims D)))) s)
(* (ii) for the coherence rule over contexts with entries of type ≡, first form. The
   context contracts by κ, so l ≈ r gives l[κ] ≈ r[κ], and the condition on the pattern
   follows from the one on the ends. *)
| clause_plain b D A l r G0 A0 keep s : let k := index D (between b A l r) G0 A0 keep in inhabited (ok_ctx K T D) ->
    in_T D (former (rule plain_name) k (ids (len D))) (between b A l r) -> rel D A l r -> (b = false -> low_gaps A = true) -> sub_len s = len D ->
    clauses context typed rel (former (rule plain_name) k s) (trivial b A l s)
(* (ii) for the second form, through the pattern (P, B). The ends of the pattern are
   asked to be related over P as well. *)
| clause_via b D ls A l r G0 P B l0 r0 p q s : let k := via_ix D ls (between b A l r) G0 P (between b B l0 r0) p q in inhabited (ok_ctx K T D) ->
    in_T D (former (rule (via_name false)) k (ids (len D))) (between b A l r) -> rel D A l r -> rel P B l0 r0 -> (b = false -> low_gaps A = true) -> sub_len s = len D ->
    clauses context typed rel (former (rule (via_name false)) k s) (trivial b A l s).

Definition context_with P G : Prop := inhabited (sf_ctx K T P comparable G).
Definition typed_with P G t A : Prop := inhabited (sf_tm K T P comparable G t A).
Fixpoint level n : Tm K -> Tm K -> Prop := match n with
  | 0 => fun _ _ => False
  | S n => clauses (context_with (level n)) (typed_with (level n)) (approx K T (level n) comparable) end.
Definition surface : Tm K -> Tm K -> Prop := union K level.

Lemma word_eq_mono (atom ok ok' : W.cell -> Prop) c d : (forall c, ok c -> ok' c) -> W.word_eq atom ok c d -> W.word_eq (K := name K) atom ok' c d.
Proof.
  intros into. induction 1; [now apply W.word_refl; auto|now apply W.word_sym|eapply W.word_trans; eauto|apply W.word_law; auto|apply W.word_eq_one; auto|apply W.word_eq_comp; auto].
Qed.
Lemma clauses_mono (context context' : Ctx K -> Prop) (typed typed' : Ctx K -> Tm K -> Ty K -> Prop) (rel rel' : Ctx K -> Ty K -> Tm K -> Tm K -> Prop) t u : (forall G, context G -> context' G) -> (forall G t A, typed G t A -> typed' G t A) -> (forall G A t u, rel G A t u -> rel' G A t u) ->
  clauses context typed rel t u -> clauses context' typed' rel' t u.
Proof.
  intros three one two [G c d s g e size|D A l r s x e size|G A B l r s p pl pr dl dr v size|G c d s g lG e size|D A h s lin wD o x tw tw' size|b D A l r G0 A0 keep s k g x e lA size|b D ls A l r G0 P B l0 r0 p q s k g x e e0 lA size].
  - apply (clause_word _ _ _ G); [auto| |exact size]. revert e. apply word_eq_mono. intros x [c' [ex h]]. exists c'. auto.
  - apply clause_unit; auto.
  - now apply (clause_value _ _ _ G A B).
  - apply (clause_sorted _ _ _ G); [auto|exact lG| |exact size]. revert e. apply SortedWords.word_eq_mono. auto.
  - apply (clause_linear _ _ _ D A); auto.
  - apply clause_plain; auto.
  - apply clause_via; auto.
Qed.
Lemma with_mono (P Q : Tm K -> Tm K -> Prop) t u : (forall t u, P t u -> Q t u) ->
  clauses (context_with P) (typed_with P) (approx K T P comparable) t u -> clauses (context_with Q) (typed_with Q) (approx K T Q comparable) t u.
Proof.
  intros into. apply clauses_mono; [intros G [d]; constructor; revert d; now apply mono_ctx|intros G v A [d]; constructor; revert d; now apply mono_tm|intros G A v w; now apply approx_mono].
Qed.
Lemma level_up n t u : level n t u -> level (S n) t u.
Proof. revert t u. induction n as [|n IH]; intros t u; [intros []|]. apply with_mono. exact IH. Qed.

(* A chain of words is typed at one level *)
Lemma words_compact G c d : W.word_eq (W.variable (in_ctx G)) (fun x => exists c, x = in_cell c /\ typed_with surface G (snd c) (fst c)) c d ->
  exists n, W.word_eq (W.variable (in_ctx G)) (fun x => exists c, x = in_cell c /\ typed_with (level n) G (snd c) (fst c)) c d.
Proof.
  set (at_ := fun n x => exists c, x = in_cell c /\ typed_with (level n) G (snd c) (fst c)).
  assert (some : forall x, (exists c, x = in_cell c /\ typed_with surface G (snd c) (fst c)) -> exists n, at_ n x).
  { intros x [c' [-> [d']]]. destruct (compact_tm K T comparable level level_up G _ _ d') as [n h]. exists n, c'. now split. }
  assert (later : forall n m x, n <= m -> at_ n x -> at_ m x).
  { intros n m x le [c' [e [d']]]. exists c'. split; [exact e|]. constructor. revert d'. now apply (later_tm K T comparable level level_up). }
  assert (laters : forall n m a b, n <= m -> W.word_eq (W.variable (in_ctx G)) (at_ n) a b -> W.word_eq (W.variable (in_ctx G)) (at_ m) a b)
    by (intros n m a b le; apply word_eq_mono; intros; eapply later; eauto).
  induction 1 as [c w o|c d _ [n IH]|c d e _ [n IH] _ [m IH']|c d wc wd oc od l|c d _ [n IH] oc od|k c d c' d' cd cd' oc od _ [n IH] _ [m IH']].
  - destruct (some c o) as [n h]. exists n. now apply W.word_refl.
  - exists n. now apply W.word_sym.
  - exists (n + m). apply W.word_trans with d; [apply (laters n)|apply (laters m)]; auto; lia.
  - destruct (some c oc) as [n h], (some d od) as [m h']. exists (n + m). apply W.word_law; auto; [apply (later n)|apply (later m)]; auto; lia.
  - destruct (some _ oc) as [m h], (some _ od) as [l h']. exists (n + m + l).
    apply W.word_eq_one; [apply (laters n)|apply (later m)|apply (later l)]; auto; lia.
  - destruct (some _ oc) as [a h], (some _ od) as [b h']. exists (n + m + a + b).
    apply W.word_eq_comp; auto; [apply (later a)|apply (later b)|apply (laters n)|apply (laters m)]; auto; lia.
Qed.
(* [surface] has exactly the clauses, with the typing of T_≈ in (i) and ≈ itself in (ii) *)
Theorem surface_fixed t u : surface t u <-> clauses (context_with surface) (typed_with surface) (approx K T surface comparable) t u.
Proof.
  split.
  - intros [[|n] h]; [destruct h|]. revert h. apply with_mono. intros v w at_n. now exists n.
  - intros [G c d s [g] e size|D A l r s x e size|G A B l r s p pl pr dl dr v size|G c d s [g] lG e size|D A h s lin wD o x [tw] [tw'] size|b D A l r G0 A0 keep s k g x e lA size|b D ls A l r G0 P B l0 r0 p q s k g x e e0 lA size].
    + apply words_compact in e as [n e]. apply (compact_ctx K T comparable level level_up) in g as [m [g]]. exists (S (n + m)). apply (clause_word _ _ _ G); [|revert e; apply word_eq_mono|exact size].
      * constructor. revert g. apply (later_ctx K T comparable level level_up). lia.
      * intros x [c' [ex [h]]]. exists c'. split; [exact ex|]. constructor. revert h. apply (later_tm K T comparable level level_up). lia.
    + apply (approx_compact K T comparable level level_up) in e as [n e]. exists (S n). now apply clause_unit.
    + exists 1. now apply (clause_value _ _ _ G A B).
    + assert (h : exists n, sorted_over (typed_with (level n)) G c d).
      { apply (word_eq_compact rule G (fun n c => typed_with (level n) G (snd c) (fst c))).
        - intros n m x le [y]. constructor. revert y. now apply (later_tm K T comparable level level_up).
        - revert e. apply SortedWords.word_eq_mono. intros x [y]. now apply (compact_tm K T comparable level level_up). }
      destruct h as [n h]. apply (compact_ctx K T comparable level level_up) in g as [m [g]]. exists (S (n + m)). apply (clause_sorted _ _ _ G); [|exact lG|revert h; apply SortedWords.word_eq_mono|exact size].
      * constructor. revert g. apply (later_ctx K T comparable level level_up). lia.
      * intros x [y]. constructor. revert y. apply (later_tm K T comparable level level_up). lia.
    + apply (compact_tm K T comparable level level_up) in tw as [n [tw]], tw' as [m [tw']]. exists (S (n + m)).
      apply (clause_linear _ _ _ D A); auto; constructor; [revert tw|revert tw']; apply (later_tm K T comparable level level_up); lia.
    + apply (approx_compact K T comparable level level_up) in e as [n e]. exists (S n). now apply clause_plain.
    + apply (approx_compact K T comparable level level_up) in e as [n e], e0 as [m e0]. exists (S (n + m)).
      apply clause_via; auto; [revert e|revert e0]; apply approx_mono; intros t0 u0; apply (chain_le K level level_up); lia.
Qed.
Theorem surface_least (Q : Tm K -> Tm K -> Prop) : (forall t u, clauses (context_with Q) (typed_with Q) (approx K T Q comparable) t u -> Q t u) -> forall t u, surface t u -> Q t u.
Proof.
  intros closed t u [n h]. revert t u h. induction n as [|n IH]; intros t u h; [destruct h|]. apply closed. revert h. now apply with_mono.
Qed.

(* ** The clauses are stable under substitution *)
Lemma identity_scope n (A : Ty K) l : ty_in n A = true -> tm_in n l = true -> tm_in n (snd (one (A, l))) = true.
Proof.
  intros a b. unfold one, tower. cbn [fst snd tm_in].
  assert (list : forall ts s, sub_in n s = true -> forallb (tm_in n) ts = true -> sub_in n (@of_list K ts s) = true).
  { induction ts as [|t ts IH]; intros s h all; [exact h|]. cbn in all. parts. apply IH; [cbn [sub_in]; now rewrite h|assumption]. }
  apply list; [reflexivity|]. rewrite forallb_app. cbn [forallb]. rewrite b.
  replace (forallb (tm_in n) (boundary A)) with true; [reflexivity|]. symmetry. clear b.
  induction A as [|B IH t u|B IH t u]; cbn [ty_in boundary] in *; auto; parts; rewrite forallb_app; cbn [forallb]; rewrite IH by assumption;
    repeat match goal with H : tm_in _ _ = true |- _ => rewrite H end; reflexivity.
Qed.
Lemma coh_type G D A s B0 : ok_tm K T G (coh D A s) B0 -> ok_ty K T D A.
Proof. intros d. remember (coh D A s) as t eqn:e. destruct d; try discriminate. injection e; intros; subst; assumption. Qed.
Lemma between_scope b D t A l r : inhabited (ok_ctx K T D) -> in_T D t (between b A l r) -> ty_in (len D) A = true /\ tm_in (len D) l = true.
Proof.
  intros [g] [d]. pose proof (ty_scope K T _ _ (typed_type K T D t _ g d)) as sc. destruct b; cbn [between ty_in] in sc; now parts.
Qed.
Lemma between_lists b D t A l r : inhabited (ok_ctx K T D) -> in_T D t (between b A l r) -> lists_at false A = true.
Proof. intros [g] [d]. pose proof (typed_type K T D t _ g d) as ty. destruct b; cbn [between] in ty; inversion ty; subst; eapply typed_lists; eassumption. Qed.
Lemma trivial_subst b (D : Ctx K) (A : Ty K) l r s : lists_at false A = true -> sub_len r = len D -> ty_in (len D) A = true /\ tm_in (len D) l = true ->
  subst_tm (trivial b A l r) s = trivial b A l (compose r s).
Proof.
  intros lA size [a h]. destruct b; cbn [trivial].
  - rewrite (proj1 (proj2 assoc)) by (rewrite size; now apply identity_scope). reflexivity.
  - rewrite refl_subst by (now apply lists_subst). rewrite (proj1 assoc), (proj1 (proj2 assoc)) by now rewrite size. reflexivity.
Qed.
Theorem clauses_subst P t u s : clauses (context_with P) (typed_with P) (approx K T P comparable) t u -> clauses (context_with P) (typed_with P) (approx K T P comparable) (subst_tm t s) (subst_tm u s).
Proof.
  intros [G c d r g e size|D A l q r x e size|G A B l q r p pl pr [dl] [dr] v size|G c d r g lG e size|D A h r lin wD o [x] [tw] tw' size|b D A l q G0 A0 keep r k g x e lA size|b D ls A l q G0 Th B l0 r0 p q0 r k g x e e0 lA size].
  - destruct (W.word_eq_ends _ _ _ _ e) as [[_ [c' [ec [dc]]]] [_ [d' [ed [dd]]]]]. apply in_cell_injective in ec, ed. subst c' d'.
    apply sf_tm_scope in dc, dd. rewrite !(proj1 (proj2 assoc)) by now rewrite size.
    apply (clause_word _ _ _ G); [exact g|exact e|now rewrite compose_len].
  - assert (scope : ty_in (len D) A = true /\ tm_in (len D) l = true).
    { destruct x as [x]. pose proof (ty_scope K T _ _ (coh_type _ _ _ _ _ x)) as sc. cbn [ty_in] in sc. now parts. }
    rewrite (proj1 (proj2 assoc) (snd (one (A, l)))) by (rewrite size; now apply identity_scope). cbn [subst_tm].
    apply clause_unit; [exact x|exact e|now rewrite compose_len].
  - rewrite !(proj1 (proj2 assoc)) by (rewrite size; eapply tm_scope; eassumption).
    apply (clause_value _ _ _ G A B); auto; try (now constructor). now rewrite compose_len.
  - destruct (SortedWords.word_eq_ends _ _ _ _ _ e) as [[_ [dc]] [_ [dd]]].
    apply sf_tm_scope in dc, dd. rewrite !(proj1 (proj2 assoc)) by now rewrite size.
    apply (clause_sorted _ _ _ G); [exact g|exact lG|exact e|now rewrite compose_len].
  - pose proof (sf_tm_scope _ _ _ _ _ _ _ tw) as sc. pose proof (tm_scope _ _ _ _ _ x) as sc'. rewrite !(proj1 (proj2 assoc)) by now rewrite size.
    apply (clause_linear _ _ _ D A); auto; try (now constructor). now rewrite compose_len.
  - rewrite (trivial_subst b D A l r s) by eauto using between_scope, between_lists. apply clause_plain; auto. now rewrite compose_len.
  - rewrite (trivial_subst b D A l r s) by eauto using between_scope, between_lists. apply clause_via; auto. now rewrite compose_len.
Qed.
Theorem surface_subst t u s : surface t u -> surface (subst_tm t s) (subst_tm u s).
Proof. intros h. apply surface_fixed, clauses_subst, surface_fixed, h. Qed.

(* ** Substitution preserves typing in T_≈ *)
Hypothesis comparable_refl : forall k ix, comparable k ix ix.
Corollary surface_tm_subst G D s t A : typed_with surface G t A -> sf_ctx K T surface comparable G -> sf_sub K T surface comparable D s G ->
  typed_with surface D (subst_tm t s) (subst_ty A s).
Proof.
  intros [d] g ds. constructor. exact (sf_tm_subst K T surface comparable surface_subst comparable_refl G D s ds (sf_ctx_scope K T surface comparable G g) t A d).
Qed.
End Clauses.
