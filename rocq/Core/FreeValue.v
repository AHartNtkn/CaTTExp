(* The equality of V_∞ in clause (i′) of ≈, and that it respects values.

   V_∞G is the free algebra on a directed computad G in which (A), (U), (D₀) and (ii) hold,
   and unbiased composites over linear pasting contexts are words (notes/surface-faithfulness.md §3.1, §1). A computad is a context of CaTT, that is, of the table
   [pure] with no formers, with no entry of type ≡. The cells of V_∞G are the terms over G, up to the
   least typed congruence that contains
   - (A), (U) and (D₀) between words over the variables of a computad, at every substitution ([free_word]);
   - (ii): a coherence u → v is 1 if u and v are equal in V_∞ over its context ([free_unit]).
   - an unbiased composite over a linear pasting context is its word of binary composites ([free_linear]).
   (ii) uses the equality that is being defined, so that is built in steps ([free_level]). A term may be typed
   by conversion along the equality, as in T_≈. [free_value G l r] says that l and r are equal in V_∞G.

   - [free_related]: such terms are ≈ in T_≈ over any table with the same coherences, without clause (i′).
   - [free_sound]: they have one value (SurfaceValue.v) in every environment that fits G, at any types
     that they have in T.
   So with this equality clause (i′) relates only terms that the other clauses relate in several steps.

   Not here: larger theories for the pure part. The researchers' V_r may have further equations,
   for example identity padding (reviews/surface-faithfulness-s3-reading-2026-12-23.md, H1). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Words Core.SurfaceTheory Core.Contract Core.ArrowLaws Core.SortedWords Core.SurfaceClauses.
From CaTTExp Require Import Core.ContractDeep Core.ContractOrder Core.SurfaceValue Core.SurfaceSound Core.SurfaceFaithful.
From CaTTExp Require Core.SurfaceWords Core.SortedTyped Core.SortedComposites Core.SurfaceLinear.
From CaTTExp Require Import Core.CellsTyped Core.PastingTree Core.ContractInverse.
Import ListNotations.
Module W := Core.Words.

Section Free.
Context {K : Type} (T : table K).
(* CaTT with the coherences of T, and no formers *)
Definition pure : table K := {| term_rows := fun _ _ => None; same_name := same_name K T; same_name_sound := same_name_sound K T;
  pasting := pasting K T; coherence_case := coherence_case K T; operation_case := operation_case K T; width := width K T; width_subst := width_subst K T; width_former := width_former K T |}.
Local Abbreviation none := (fun (_ : K) (_ _ : Data K) => False).

(* The word of a linear pasting context (S135), as [tree_word], but with the composites of CaTT *)
Fixpoint plain_word (D : Ctx K) (t : tree) : @cell K := match t with
  | Leaf i => (match lookup D i with Some A => A | None => star end, var i) | Join k a b => comp k (plain_word D a) (plain_word D b) end.

(* ** The equality of V_∞ *)
Inductive free_clauses (P : Tm K -> Tm K -> Prop) : Tm K -> Tm K -> Prop :=
| free_word G c d s : pure_ctx G = true -> inhabited (sf_ctx K pure P none G) -> equal_over K (typed_with K pure none P) G c d -> sub_len s = len G ->
    free_clauses P (subst_tm (snd c) s) (subst_tm (snd d) s)
| free_unit D A l r s : inhabited (ok_tm K pure D (coh D (arr A l r) (ids (len D))) (arr A l r)) -> approx K pure P none D A l r -> sub_len s = len D ->
    free_clauses P (coh D (arr A l r) s) (subst_tm (snd (one (A, l))) s)
| free_linear D A s : pure_ctx D = true -> linear D = true -> inhabited (ok_ctx K pure D) -> inhabited (ok_tm K pure D (coh D A (ids (len D))) A) ->
    typed_with K pure none P D (snd (plain_word D (tree_of (dims D)))) (fst (plain_word D (tree_of (dims D)))) -> typed_with K pure none P D (snd (plain_word D (tree_of (dims D)))) A ->
    sub_len s = len D -> free_clauses P (coh D A s) (subst_tm (snd (plain_word D (tree_of (dims D)))) s).
Fixpoint free_level n : Tm K -> Tm K -> Prop := match n with 0 => fun _ _ => False | S n => free_clauses (free_level n) end.
Definition free_value (G : Ctx K) (l r : Tm K) : Prop := pure_ctx G = true /\ inhabited (ok_ctx K pure G) /\ exists n A, approx K pure (free_level n) none G A l r.

(* ** It is contained in T_≈ *)
Fixpoint pure_ok_ctx G (d : ok_ctx K pure G) : ok_ctx K T G
with pure_ok_ty G A (d : ok_ty K pure G A) : ok_ty K T G A
with pure_ok_tm G t A (d : ok_tm K pure G t A) : ok_tm K T G t A
with pure_ok_sub G s D (d : ok_sub K pure G s D) : ok_sub K T G s D.
Proof.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d as [G i A e|G D A t u s p1 p2 p3 p4 wd ty ds|G k ix r s row all ds]; [now constructor|apply ok_coh; auto|discriminate row].
  - destruct d; constructor; auto.
Defined.
Section Into.
Context (comparable : K -> Data K -> Data K -> Prop) (P Q : Tm K -> Tm K -> Prop) (into : forall t u, P t u -> Q t u).
Lemma step_wider : (forall A B, step_ty K P none A B -> step_ty K Q comparable A B) /\ (forall t u, step_tm K P none t u -> step_tm K Q comparable t u) /\
  (forall G H, step_ctx K P none G H -> step_ctx K Q comparable G H) /\ (forall s r, step_sub K P none s r -> step_sub K Q comparable s r) /\
  (forall d e, step_data K P none d e -> step_data K Q comparable d e).
Proof. apply step_ind; intros; first [contradiction|apply step_clause; now apply into|apply step_back; now apply into|apply step_coh|apply step_var|constructor]; auto. Qed.
Fixpoint wider_ctx G (d : sf_ctx K pure P none G) : sf_ctx K T Q comparable G
with wider_ty G A (d : sf_ty K pure P none G A) : sf_ty K T Q comparable G A
with wider_tm G t A (d : sf_tm K pure P none G t A) : sf_tm K T Q comparable G t A
with wider_sub G s D (d : sf_sub K pure P none G s D) : sf_sub K T Q comparable G s D.
Proof.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d as [G i A e|G D A t u s p1 p2 p3 p4 wd ty ds|G k ix r s row all ds|G t A B x b ab]; [now constructor|apply sf_coh; auto|discriminate row|].
    eapply sf_convert; [eauto|eauto|now apply step_wider].
  - destruct d; constructor; auto.
Defined.
Lemma approx_wider G A t u : approx K pure P none G A t u -> approx K T Q comparable G A t u.
Proof.
  induction 1 as [t [d]|t u v [d] one rest IH]; [constructor; constructor; now apply wider_tm|].
  apply approx_next with u; [constructor; now apply wider_tm|now apply step_wider|exact IH].
Qed.
End Into.
Context (comparable : K -> Data K -> Data K -> Prop) (rule : coh_name -> K).
Local Abbreviation nothing := (fun (_ : Ctx K) (_ _ : Tm K) => False).
(* A composite of the kernel form is the one of CaTT on cells of → types *)
Lemma sort_arrows (A : Ty K) : all_arrows A = true -> sort A = S (dim A).
Proof. destruct A as [|B a b [|g]|B a b]; [reflexivity|reflexivity|discriminate|discriminate]. Qed.
Lemma join_comp k (c d : @cell K) : all_arrows (fst c) = true -> all_arrows (fst d) = true -> k < cdim c -> k < cdim d -> SortedWords.join rule k c d = comp k c d.
Proof.
  intros ac ad lt lt'. unfold SortedWords.join, comp. cbv zeta. rewrite !sort_arrows by assumption. change (dim (fst c)) with (cdim c). change (dim (fst d)) with (cdim d).
  replace (if cdim c <? cdim d then S (cdim d) else S (cdim c)) with (S (Nat.max (cdim c) (cdim d))) by (destruct (Nat.ltb_spec (cdim c) (cdim d)); lia).
  assert (e : SortedWords.glued_type rule (S (Nat.max (cdim c) (cdim d))) k (cdim c) (cdim d) = Core.Words.glued_type k (cdim c) (cdim d)).
  { unfold SortedWords.glued_type, Core.Words.glued_type. rewrite (SortedTyped.raised_composite rule) by (auto; lia). apply (SortedComposites.lift_composite rule); auto; lia. }
  f_equal; [now rewrite e|]. unfold SortedWords.composite, SortedWords.head. rewrite e, (proj2 (Nat.leb_gt _ _)) by lia. f_equal. rewrite (SortedTyped.raised_glued rule). apply (SortedComposites.lift_glued rule); auto; lia.
Qed.
Lemma tree_plain D t : pure_ctx D = true -> thin (dims D) t = true -> tree_word K rule D t = plain_word D t /\ all_arrows (fst (plain_word D t)) = true.
Proof.
  intros pD. induction t as [i|k a IHa b IHb]; intros th.
  - split; [reflexivity|]. cbn. destruct (lookup D i) as [A|] eqn:e; [|reflexivity]. pose proof (pure_lookup D i A pD e) as pA. clear e. induction A as [|B IH u v g|B IH u v]; [reflexivity| |discriminate]. destruct g; [|discriminate]. cbn in pA |- *. apply andb_true_iff in pA as [pB _]. auto.
  - cbn [thin] in th. rewrite !andb_true_iff, !Nat.ltb_lt in th. destruct th as ((ta & tb) & la & lb & _). destruct (IHa ta) as [ea aa], (IHb tb) as [eb ab]. cbn [tree_word plain_word]. split; [|apply comp_arrows].
    rewrite ea, eb. apply join_comp; auto; [rewrite <- ea|rewrite <- eb]; now rewrite (SurfaceLinear.tree_dim rule).
Qed.
Lemma free_level_into same_value n t u : free_level n t u -> level K T comparable same_value rule n t u.
Proof.
  revert t u. induction n as [|n IH]; intros t u; [intros []|]. intros [G c d s _ [g] e size|D A l r s [x] e size|D A s pD lin [g] [x] [w] [w'] size].
  - apply (clause_word K T same_value rule _ _ _ G); [constructor; revert g; now apply wider_ctx| |exact size].
    revert e. apply word_eq_mono. intros y [c' [-> [h]]]. exists c'. split; [reflexivity|]. constructor. revert h. now apply wider_tm.
  - apply clause_unit; [constructor; now apply pure_ok_tm| |exact size]. revert e. now apply approx_wider.
  - assert (th : thin (dims D) (tree_of (dims D)) = true) by (unfold linear in lin; now apply andb_true_iff in lin).
    destruct (tree_plain D _ pD th) as [e _]. rewrite <- e in *. replace (coh D A s) with (subst_tm (coh D A (ids (len D))) s) by (cbn; now rewrite <- size, compose_ids).
    apply (clause_linear K T same_value rule _ _ _ D A); auto; [constructor; now apply pure_ok_ctx|now left|constructor; now apply pure_ok_tm|constructor; revert w; now apply wider_tm|constructor; revert w'; now apply wider_tm].
Qed.
Theorem free_related G l r : free_value G l r -> exists A, approx K T (surface K T comparable nothing rule) comparable G A l r.
Proof. intros (_ & _ & n & A & a). exists A. revert a. apply approx_wider. intros t u h. exists n. now apply free_level_into. Qed.

(* ** It respects values *)
Context (rule_name : K -> option bool) (plain_is : rule_name (rule plain_name) = Some true) (via_is : rule_name (rule (via_name false)) = Some false).
Hypothesis rule_rows : forall k b D ms A d r, rule_name k = Some b -> term_rows K T k (d_ctx D ms (d_ty A d)) = Some r -> arity r = D /\ result r = A /\ is_arrow A.
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
(* The values read cells through the sphere of a disk (Core/SurfaceFaithful.v, narrow) *)
Hypothesis narrow : forall t, width K T t <= 1.
Local Abbreviation surface := (surface K T comparable nothing rule).
(* The types of a term have one value *)
Lemma type_value (P : Tm K -> Tm K -> Prop) (clauses : clause_sound rule_name P) G t A e : sf_ctx K T P comparable G -> sf_tm K T P comparable G t A -> fits rule_name G e ->
  exists B, candidate K T G t = Some B /\ ty_value rule_name A e = ty_value rule_name B e.
Proof.
  intros w d f. induction d as [G i A found|G D A t u s p1 p2 p3 p4 wd ty ds|G k ix r s row all ds|G t A B x IH b ab].
  - now exists A.
  - now eexists.
  - eexists. split; [cbn; now rewrite row|reflexivity].
  - destruct (IH w f) as (C & c & v). exists C. split; [exact c|]. rewrite <- v. symmetry.
    pose proof (fits_good rule_name G e f) as g.
    apply (proj2 (proj1 (step_sound rule_name P comparable clauses) A B ab) e g).
    + exact (proj1 (typed_home T rule_name rule_rows P comparable clauses G t A e w x f)).
    + exact (typed_ty T rule_name rule_rows P comparable clauses G B b (sf_ctx_scope K T P comparable G w) (typed_ctx T rule_name rule_rows P comparable clauses G w) e f).
Qed.
Theorem free_sound G A B l r : free_value G l r -> inhabited (ok_tm K T G l A) -> inhabited (ok_tm K T G r B) ->
  inhabited (ok_ctx K T G) /\ forall e, fits rule_name G e -> SurfaceWords.value_of rule_name e (A, l) = SurfaceWords.value_of rule_name e (B, r).
Proof.
  intros v [dl] [dr]. destruct (free_related G l r v) as [C a]. destruct v as (_ & [g] & _). apply pure_ok_ctx in g. split; [now constructor|]. intros e f.
  assert (sound : clause_sound rule_name surface) by (apply (surface_clauses T comparable nothing rule rule_name plain_is via_is rule_rows rows plain name_refl narrow); intros ? ? ? ? ? []).
  pose proof (T_ctx K T surface comparable G g) as w. destruct (approx_typed _ _ _ _ _ _ _ _ a) as [[cl] [cr]].
  assert (one : forall t E, ok_tm K T G t E -> sf_tm K T surface comparable G t C -> ty_value rule_name C e = ty_value rule_name E e).
  { intros t E d d'. destruct (type_value surface sound G t C e w d' f) as (F & c & q). rewrite (ok_candidate K T _ _ _ d) in c. now injection c as <-. }
  unfold SurfaceWords.value_of. cbn [fst snd]. rewrite <- (one l A dl cl), <- (one r B dr cr).
  f_equal. exact (approx_sound T rule_name rule_rows surface comparable sound G C l r e w a f).
Qed.
End Free.
Print Assumptions free_related.
Print Assumptions free_sound.
