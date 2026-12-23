(* Words of both sorts in T_≈ (SurfaceTheory.v), read as kernel terms.

   - [read_typed]: a word of arrows, cells of type ≡ and mixed whiskers is typed in T_≈ when its
     composites meet up to equality of words, and not only literally.
   - [read_equal]: two such words of one sort with the same normal form are related by ≈, and their types
     too ([same_cell]: a chain of steps through cells typed in T_≈).
   The normal form is that of Surface/NormalForm.v, and "typed" and the sorts are those of
   Surface/TwoSorts.v. So the test of the surface, comparing normal forms, accepts only words that are ≈.

   The relation P of one step is any one that is stable under substitution and contains the
   clause for words ([word_clause]), and that G is a context of T_≈ ([G_ok]). The atoms are typed cells that are words, for example variables. Their ends are
   equal to words ([at_faces]).

   The proof is an induction on dimension. The composite of two cells is typed when they meet
   up to ≈ ([join_met]): the source of the second is replaced by the target of the first ([rebase]). Related
   factors give related composites ([join_same]). The end of a whisker is literally the whisker of the end ([end_join]).
   The unit laws need a unit on a literal face, so they are proved for the generic cell, and substituted ([unit_law]).

   The converse, that typed words related by ≈ in T_≈ have one normal form, is in Core/SurfaceFaithful.v, and
   for the kernel's table in Core/KernelFaithful.v. Core/SortedForms.v has it for words typed in T. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.ArrowLaws Core.ContractInduction.
From CaTTExp Require Import Core.InductionEvery Core.ContractInverse Core.ContractDuality Core.ContractDualSide Core.Collapse Core.PairContexts Core.Raise.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.ContractDeep Core.ContractOrder Core.Words Core.SortedWords Core.SortedTyped Core.SurfaceTheory.
From CaTTExp Require Surface.NormalForm Surface.NormalFormSound Surface.TwoSorts Core.SortedForms.
Import ListNotations.
Module TS := CaTTExp.Surface.TwoSorts.
Module NF := CaTTExp.Surface.NormalForm.
Module NS := CaTTExp.Surface.NormalFormSound.
Local Abbreviation id := (fun i : nat => i).

Section Surface.
Context {K : Type} (T : table K) (P : Tm K -> Tm K -> Prop) (comparable : K -> Data K -> Data K -> Prop).
Hypothesis clause_subst : forall t u s, P t u -> P (subst_tm t s) (subst_tm u s).
Hypothesis comparable_refl : forall k ix, comparable k ix ix.
Hypothesis comparable_sym : forall k ix iy, comparable k ix iy -> comparable k iy ix.
Local Abbreviation right := W.right_variable.
Local Abbreviation step_ty := (step_ty K P comparable). Local Abbreviation step_tm := (step_tm K P comparable).
Local Abbreviation sf_ctx := (sf_ctx K T P comparable). Local Abbreviation sf_ty := (sf_ty K T P comparable). Local Abbreviation sf_tm := (sf_tm K T P comparable). Local Abbreviation sf_sub := (sf_sub K T P comparable).
Local Abbreviation cell := (@cell K).
Lemma same_tm t : step_tm t t. Proof. now apply step_refl. Qed.
Lemma back_ty A B : step_ty A B -> step_ty B A. Proof. now apply step_sym. Qed.

(* The generic type at a substitution whose entries are the boundary of A, up to a step *)
Lemma globe_step m name (A : Ty K) s z : sorted m A = true -> (forall i, i < 2 * dim A -> step_tm (sub_lookup s (name i)) (nth i (boundary A) z)) -> step_ty (subst_ty (globe m name (dim A)) s) A.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; try discriminate; [constructor|..]; intros h vals; cbn [dim boundary] in *; pose proof (boundary_len B) as size.
  all: match goal with |- _ _ _ _ _ ?A => destruct (sorted_level m B t u A) as [e hB]; [auto|exact h|] end; rewrite e; cbn [globe]; rewrite cell_ty_subst.
  all: assert (low : step_ty (subst_ty (globe m name (dim B)) s) B) by (apply IH; [exact hB|]; intros i small; specialize (vals i ltac:(lia)); rewrite app_nth1 in vals by lia; exact vals).
  all: pose proof (vals (2 * dim B) ltac:(lia)) as a; pose proof (vals (2 * dim B + 1) ltac:(lia)) as b; rewrite app_nth2 in a, b by lia; rewrite size in a, b.
  all: replace (2 * dim B - 2 * dim B) with 0 in a by lia; replace (2 * dim B + 1 - 2 * dim B) with 1 in b by lia; cbn [nth] in a, b; cbn [subst_tm].
  all: unfold cell_ty; destruct (m <=? S (dim B)); constructor; assumption.
Qed.
Lemma sf_below G A B t u : A = arr B t u \/ A = eqv B t u -> sf_ty G A -> sf_ty G B * sf_tm G t B * sf_tm G u B.
Proof.
  intros shape d. destruct A as [|B' t' u'|B' t' u']; try (exfalso; destruct shape; discriminate).
  all: assert (e : B' = B /\ t' = t /\ u' = u) by (destruct shape as [e|e]; try discriminate; now injection e as -> -> ->); destruct e as [-> [-> ->]]; inversion d; subst; auto.
Qed.
Lemma sf_snoc_cells m G D s name B t u y A : A = arr B t u \/ A = eqv B t u -> sorted m A = true -> sf_sub G s D -> sf_ty G A -> sf_tm G y A ->
  sf_ctx (extend (extend D (globe m name (dim B))) (globe m name (S (dim B)))) ->
  (forall i, i <= 2 * dim B -> name i < sub_len s /\ step_tm (sub_lookup s (name i)) (nth i (tower (B, t)) t)) -> name (2 * dim B + 1) = sub_len s ->
  sf_sub G (sub_extend (sub_extend s u) y) (extend (extend D (globe m name (dim B))) (globe m name (S (dim B)))).
Proof.
  intros shape srt ds dA dy w vals top. destruct (sorted_level m B t u A shape srt) as [e sB]. destruct (sf_below G A B t u shape dA) as [_ du]. pose proof (boundary_len B) as size.
  inversion w as [|? ? w' gA]; subst. inversion w' as [|? ? wD gB]; subst.
  assert (low : step_ty (subst_ty (globe m name (dim B)) s) B).
  { apply (globe_step m name B s t sB). intros i small. destruct (vals i ltac:(lia)) as [_ v]. unfold tower in v. cbn [fst snd] in v. now rewrite app_nth1 in v by lia. }
  assert (ds' : sf_sub G (sub_extend s u) (extend D (globe m name (dim B)))).
  { constructor; [exact ds|]. apply sf_convert with B; [exact du| |now apply back_ty]. apply (sf_ty_subst K T P comparable clause_subst comparable_refl D G s ds); [now apply (sf_ctx_scope K T P comparable)|exact gB]. }
  constructor; [exact ds'|]. apply sf_convert with (cell_ty m (S (dim B)) B t u); [exact dy| |].
  - apply (sf_ty_subst K T P comparable clause_subst comparable_refl _ G _ ds'); [now apply (sf_ctx_scope K T P comparable)|exact gA].
  - apply back_ty. assert (d : dim (cell_ty m (S (dim B)) B t u) = S (dim B)) by (unfold cell_ty; now destruct (_ <=? _)). rewrite <- d at 1. apply (globe_step m name _ _ t srt). rewrite d.
    assert (b : boundary (cell_ty m (S (dim B)) B t u) = boundary B ++ [t; u]) by (unfold cell_ty; now destruct (_ <=? _)). rewrite b.
    intros i small. assert (cases : i <= 2 * dim B \/ i = 2 * dim B + 1) by lia. destruct cases as [old| ->].
    + destruct (vals i old) as [lt v]. rewrite sub_before by exact lt. unfold tower in v. cbn [fst snd] in v. replace (nth i (boundary B ++ [t; u]) t) with (nth i (boundary B ++ [t]) t); [exact v|].
      destruct (Nat.eq_dec i (2 * dim B)) as [->|ne]; [rewrite !app_nth2 by lia; now rewrite size, Nat.sub_diag|]. now rewrite !app_nth1 by lia.
    + rewrite sub_last by exact (eq_sym top). rewrite app_nth2 by lia. rewrite size. replace (2 * dim B + 1 - 2 * dim B) with 1 by lia. apply same_tm.
Qed.
Lemma sf_disk m G A x : sorted m A = true -> sf_ctx (disk m (dim A)) -> sf_ty G A -> sf_tm G x A -> sf_sub G (of_list (tower (A, x)) sub_empty) (disk m (dim A)).
Proof.
  intros srt w. revert x. remember (dim A) as n eqn:size. revert A srt size w. induction n as [|n IH]; intros A srt size w x dA dx.
  - assert (A = star) as -> by (destruct (sorted_cases m A srt) as [e|(B & t & u & [-> | ->] & _)]; [exact e|discriminate..]). cbn. repeat constructor. exact dx.
  - assert (w' : sf_ctx (disk m n)) by (inversion w as [|? ? w1 _]; subst; now inversion w1).
    destruct A as [|B t u [|g]|B t u]; try discriminate; injection size as size; try (cbn [sorted] in srt; discriminate).
    all: match type of dA with SurfaceTheory.sf_ty _ _ _ _ _ ?A => destruct (tower_more A B t u x) as [e _]; [auto|]; destruct (sf_below G A B t u) as [[dB dt] _]; [auto|exact dA|] end.
    all: rewrite e, of_list_app; cbn [of_list]; assert (sB : sorted m B = true) by (cbn [sorted] in srt; now apply andb_true_iff in srt as [_ srt]).
    all: pose proof (tower_len (B, t)) as len_; unfold cdim in len_; cbn [fst] in len_; cbn [disk] in *; subst n.
    all: match type of dA with SurfaceTheory.sf_ty _ _ _ _ _ ?A => apply (sf_snoc_cells m G _ _ id B t u x A) end; [auto|exact srt|now apply IH|exact dA|exact dx|exact w|..].
    all: try (rewrite of_list_len; cbn [sub_len]; cbn beta; lia); intros i small; (split; [rewrite of_list_len; cbn [sub_len]; cbn beta; lia|]); cbn beta; rewrite (of_list_at _ _ t) by lia; apply same_tm.
Qed.
(* The k-target of c is the k-source of d, up to a step in each entry *)
Definition meet_step k (c d : cell) : Prop := forall i z, i <= 2 * k -> step_tm (nth (right k (cdim c) i) (tower c) z) (nth i (tower d) z).
Lemma sf_glue m G k (c d : cell) : sorted m (fst c) = true -> sorted m (fst d) = true -> sf_ctx (glued m k (cdim c) (cdim d)) -> sf_ctx (disk m (cdim c)) -> k < cdim c -> k <= cdim d ->
  sf_ty G (fst c) -> sf_tm G (snd c) (fst c) -> sf_ty G (fst d) -> sf_tm G (snd d) (fst d) -> meet_step k c d ->
  sf_sub G (glue_sub k (tower c) (tower d)) (glued m k (cdim c) (cdim d)) *
  (forall i z, i <= 2 * cdim d -> step_tm (sub_lookup (glue_sub k (tower c) (tower d)) (right k (cdim c) i)) (nth i (tower d) z)).
Proof.
  intros sc sd w wd lt le tc dc. unfold glued in *. remember (cdim d - k) as n eqn:size. revert d size sd le w. induction n as [|n IH]; intros d size sd le w td dd fits.
  - assert (e : cdim d = k) by lia. unfold glue_sub. rewrite skipn_all2 by (rewrite tower_len; lia). rewrite app_nil_r. split.
    + destruct c as [A x]. now apply sf_disk.
    + intros i z small. rewrite (of_list_at _ _ z); [apply fits; lia|]. rewrite tower_len. unfold W.right_variable. destruct (Nat.ltb_spec i (2 * k)); [lia|]. destruct (Nat.eqb_spec i (2 * k)); lia.
  - destruct d as [A y]. cbn [fst snd] in *. assert (found : { B & { t & { u | A = arr B t u \/ A = eqv B t u } } }).
    { destruct A as [|B t u [|g]|B t u]; [unfold cdim in size; cbn in size; lia| |cbn [sorted] in sd; discriminate|]; exists B, t, u; auto. }
    destruct found as (B & t & u & shape). destruct (tower_more A B t u y shape) as [split_ more]. destruct (sf_below G A B t u shape td) as [[tB dt] _]. destruct (sorted_level m B t u A shape sd) as [_ sB].
    assert (dB : cdim (B, t) = k + n) by lia. assert (tlen : length (tower (B, t)) = 2 * (k + n) + 1) by now rewrite tower_len, dB.
    assert (w' : sf_ctx (glued_from m k (cdim c) n)) by (cbn [glued_from] in w; inversion w as [|? ? w1 _]; subst; now inversion w1).
    destruct (IH (B, t) ltac:(lia) sB ltac:(lia) w' tB dt) as [sub vals].
    { intros i z small. specialize (fits i z small). rewrite split_, app_nth1 in fits by lia. exact fits. }
    assert (eq : glue_sub k (tower c) (tower (A, y)) = sub_extend (sub_extend (glue_sub k (tower c) (tower (B, t))) u) y).
    { unfold glue_sub. rewrite split_, skipn_app. replace (2 * k + 1 - length (tower (B, t))) with 0 by lia. cbn [skipn]. now rewrite app_assoc, of_list_app. }
    rewrite eq. set (s := glue_sub k (tower c) (tower (B, t))) in *. set (name := right k (cdim c)) in *.
    assert (slen : sub_len s = 2 * cdim c + 1 + 2 * n) by (unfold s, glue_sub; rewrite of_list_len, length_app, length_skipn, !tower_len, dB; cbn; lia).
    assert (below : forall i, i <= 2 * (k + n) -> name i < sub_len s) by (intros i small; rewrite slen; unfold name, W.right_variable; destruct (Nat.ltb_spec i (2 * k)); [lia|]; destruct (Nat.eqb_spec i (2 * k)); lia).
    assert (name_u : name (2 * (k + n) + 1) = sub_len s) by (rewrite slen; unfold name, W.right_variable; destruct (Nat.ltb_spec (2 * (k + n) + 1) (2 * k)); [lia|]; destruct (Nat.eqb_spec (2 * (k + n) + 1) (2 * k)); lia).
    assert (name_y : name (2 * (k + n) + 2) = S (sub_len s)) by (rewrite slen; unfold name, W.right_variable; destruct (Nat.ltb_spec (2 * (k + n) + 2) (2 * k)); [lia|]; destruct (Nat.eqb_spec (2 * (k + n) + 2) (2 * k)); lia).
    rewrite dB in vals. unfold cdim in dB. cbn [fst] in dB. split.
    + cbn [glued_from] in *. fold name in w |- *. rewrite <- dB in w |- *. apply (sf_snoc_cells m G _ s name B t u y A); auto; rewrite dB; [|exact name_u]. intros i small. split; [now apply below|now apply vals].
    + intros i z small. rewrite more in small. unfold cdim in small. cbn [fst] in small. rewrite dB in small. rewrite split_.
      assert (cases : i <= 2 * (k + n) \/ i = 2 * (k + n) + 1 \/ i = 2 * (k + n) + 2) by lia. destruct cases as [old|[-> | ->]].
      * pose proof (below i old). rewrite !sub_before by (cbn [sub_len]; lia). rewrite app_nth1 by lia. now apply vals.
      * rewrite sub_before by (cbn [sub_len]; lia). rewrite sub_last by exact (eq_sym name_u). rewrite app_nth2 by lia. rewrite tlen, Nat.sub_diag. apply same_tm.
      * rewrite sub_last by exact (eq_sym name_y). rewrite app_nth2 by lia. rewrite tlen. replace (2 * (k + n) + 2 - (2 * (k + n) + 1)) with 1 by lia. apply same_tm.
Qed.

(* ** The composites *)
Context (rule : coh_name -> K).
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis T_pasting : forall D, pasting K T D = is_pasting D.
Hypothesis T_coherence : forall D A t u, coherence_case K T D A t u = gray_coherence D A t u.
Hypothesis T_operation : forall D A t u, operation_case K T D A t u = gray_operation D A t u.
Lemma glued_starts m k p n : ok_ctx K T (glued_from m k p n) -> ok_ctx K T (disk m p).
Proof. induction n as [|n IH]; cbn [glued_from]; intros w; [exact w|]. inversion w as [|? ? w1 _]; subst. inversion w1; subst. auto. Qed.
Lemma composite_at m k p q s : composite rule m k p q s = subst_tm (composite rule m k p q (ids (sub_len s))) s.
Proof.
  unfold composite, head, coh_, coherence. destruct (m <=? Nat.max p q); [destruct (option_map _ (contract _ _ _)) as [[[G0 k0] l]|]|]; cbn [subst_tm]; now rewrite compose_ids.
Qed.
Theorem sf_composite m k p q G s : 0 < m -> k < p -> k < q -> p = S k \/ q = S k -> sf_sub G s (glued m k p q) ->
  sf_tm G (composite rule m k p q s) (subst_ty (glued_type rule m k p q) s).
Proof.
  intros pos lt lt' thin ds. destruct (type_typed rule T rows plain name_refl T_pasting T_coherence T_operation m k p q pos lt lt' thin) as [w dA].
  pose proof (proj2 (sf_sub_scope K T P comparable _ _ _ ds)) as size. rewrite composite_at, size.
  assert (g := composite_typed rule T rows plain name_refl T_pasting T_coherence T_operation m k p q _ _ pos lt lt' thin (ids_into K T _ _ (fun i A h => h) w)). rewrite (proj1 (subst_ids _)) in g.
  apply (sf_tm_subst K T P comparable clause_subst comparable_refl _ G s ds); [exact (ctx_scope K T _ w)|now apply T_tm].
Qed.

(* ** Cells up to ≈, and composites of cells that meet up to ≈ *)
Context (G : Ctx K).
Local Abbreviation approx_ty := (approx_ty K T P comparable G). Local Abbreviation approx := (approx K T P comparable G).
Definition typed_cell (c : cell) : Prop := inhabited (sf_ty G (fst c)) /\ inhabited (sf_tm G (snd c) (fst c)).
Inductive same_cell : cell -> cell -> Prop :=
| cell_refl c : typed_cell c -> same_cell c c
| cell_next c d e : typed_cell c -> step_ty (fst c) (fst d) -> step_tm (snd c) (snd d) -> same_cell d e -> same_cell c e.
Lemma cell_typed c d : same_cell c d -> typed_cell c /\ typed_cell d. Proof. induction 1; intuition. Qed.
Lemma cell_trans c d e : same_cell c d -> same_cell d e -> same_cell c e.
Proof. induction 1; eauto using cell_next. Qed.
Lemma cell_step c d : typed_cell c -> typed_cell d -> step_ty (fst c) (fst d) -> step_tm (snd c) (snd d) -> same_cell c d.
Proof. intros. apply cell_next with d; auto. now constructor. Qed.
Lemma back_tm t u : step_tm t u -> step_tm u t. Proof. now apply step_sym. Qed.
Lemma cell_sym c d : same_cell c d -> same_cell d c.
Proof.
  induction 1 as [c t|c d e t a b r IH]; [now constructor|]. apply (cell_trans _ d); [exact IH|]. apply cell_step; auto using back_ty, back_tm. exact (proj1 (cell_typed _ _ r)).
Qed.
Lemma cell_types c d : same_cell c d -> approx_ty (fst c) (fst d).
Proof. induction 1 as [c [t _]|c d e [t _] a _ _ IH]; [now constructor|]. eapply approx_ty_next; eassumption. Qed.
Lemma cell_terms c d : same_cell c d -> approx (fst c) (snd c) (snd d).
Proof.
  induction 1 as [c [_ t]|c d e [ty t] a b r IH]; [now constructor|]. apply approx_next with (snd d); [exact t|exact b|].
  destruct ty as [ty]. assert (move : forall u v, approx (fst d) u v -> approx (fst c) u v).
  { assert (one : forall u, inhabited (sf_tm G u (fst d)) -> inhabited (sf_tm G u (fst c))) by (intros u [x]; constructor; apply sf_convert with (fst d); auto using back_ty).
    induction 1 as [u x|u v w x st _ IH']; [constructor; auto|apply approx_next with v; auto]. }
  now apply move.
Qed.
Lemma step_dim A B : step_ty A B -> dim A = dim B.
Proof. intros st. induction st; cbn; congruence. Qed.
Lemma step_sorted m A B : step_ty A B -> sorted m A = sorted m B.
Proof. intros st. induction st; cbn [sorted]; try reflexivity; now rewrite IHst, (step_dim _ _ st). Qed.
Lemma cell_dim c d : same_cell c d -> cdim c = cdim d.
Proof. induction 1 as [|c d e _ a _ _ IH]; [reflexivity|]. unfold cdim in *. now rewrite (step_dim _ _ a). Qed.
Lemma cell_sorted m c d : same_cell c d -> sorted m (fst c) = sorted m (fst d).
Proof. induction 1 as [|c d e _ a _ _ IH]; [reflexivity|]. now rewrite (step_sorted m _ _ a). Qed.
Lemma end_typed l c : typed_cell c -> typed_cell (end_ l c).
Proof.
  destruct c as [[|B t u [|g]|B t u] x]; try (intros h; exact h); unfold end_; cbn [fst snd].
  - intros [[a] _]. destruct (sf_below G _ B t u (or_introl eq_refl) a) as [[b1 b2] b3]; destruct l; repeat split; assumption.
  - intros [[a] _]. inversion a as [| | |? ? ? ? ? _ b1 b2 b3]; subst. destruct l; split; constructor; assumption.
  - intros [[a] _]. destruct (sf_below G _ B t u (or_intror eq_refl) a) as [[b1 b2] b3]; destruct l; repeat split; assumption.
Qed.
Lemma end_same l c d : same_cell c d -> same_cell (end_ l c) (end_ l d).
Proof.
  induction 1 as [c t|c d e t a b r IH]; [constructor; now apply end_typed|]. apply cell_next with (end_ l d); [now apply end_typed|..|exact IH].
  - destruct c as [A x], d as [A' x']. cbn [fst snd] in *. destruct a; cbn; try assumption; now constructor.
  - destruct c as [A x], d as [A' x']. cbn [fst snd] in *. destruct a; cbn; try assumption; destruct l; assumption.
Qed.

(* The cell d, with its k-source replaced by the cell b *)
Fixpoint rebase k (b : cell) (A : Ty K) : Ty K := match A with
  | arr B t u => if dim B =? k then arr (fst b) (snd b) u else arr (rebase k b B) t u
  | eqv B t u => if dim B =? k then eqv (fst b) (snd b) u else eqv (rebase k b B) t u
  | _ => A end.
Definition source k (c : cell) : cell := face false k c.
Definition target k (c : cell) : cell := face true k c.
Lemma face_step l k (c : cell) : k < cdim c -> face l k c = face l k (end_ l c).
Proof.
  intros lt. assert (e : cdim (end_ l c) = pred (cdim c)) by (destruct c as [[| |] x]; reflexivity). unfold face. rewrite e. replace (cdim c - k) with (S (pred (cdim c) - k)) by lia. apply Nat.iter_succ_r.
Qed.
Lemma face_here l k (c : cell) : cdim c <= k -> face l k c = c.
Proof. intros le. unfold face. now replace (cdim c - k) with 0 by lia. Qed.
(* Below its ends, a cell has one source and one target *)
Lemma face_across l l' k (c : cell) : S k < cdim c -> face l k (end_ l' c) = face l k c.
Proof.
  intros lt. rewrite (face_step l k c) by lia. assert (e : forall l', cdim (end_ l' c) = pred (cdim c)) by (intros; destruct c as [[| |] x]; reflexivity).
  rewrite !(face_step l k (end_ _ c)) by (rewrite e; lia). destruct c as [[|B t u|B t u] x]; try reflexivity; unfold cdim in lt; cbn [fst dim] in lt; destruct B; cbn [dim] in lt; try lia; reflexivity.
Qed.
Definition level (arrow : bool) (B : Ty K) t u : Ty K := if arrow then arr B t u else eqv B t u.
Lemma step_heads A B : step_ty A B -> has_arrows A = has_arrows B.
Proof. intros st. now destruct st. Qed.
Lemma level_same X B t B' t' u x : same_cell (B, t) (B', t') -> typed_cell (level X B t u, x) -> same_cell (level X B t u, x) (level X B' t' u, x).
Proof.
  intros r. remember (B, t) as c eqn:ec. remember (B', t') as d eqn:ed. revert B t ec. induction r as [c h|c [B1 t1] e h a b r IH]; intros B t ->; intros h'.
  - injection ed as <- <-. now constructor.
  - specialize (IH ed B1 t1 eq_refl). cbn [fst snd] in a, b. assert (st : step_ty (level X B t u) (level X B1 t1 u)) by (destruct X; constructor; auto using same_tm).
    destruct (proj1 (cell_typed _ _ r)) as [[b1] [b2]]. cbn [fst snd] in b1, b2. destruct h' as [[l] [y]]. cbn [fst snd] in l, y. pose proof (step_heads _ _ a) as h1.
    assert (l' : sf_ty G (level X B1 t1 u)).
    { destruct X; inversion l; subst; constructor; auto; try congruence; apply sf_convert with B; auto. }
    assert (h1' : typed_cell (level X B1 t1 u, x)) by (split; constructor; cbn [fst snd]; [exact l'|apply sf_convert with (level X B t u); auto]).
    apply cell_next with (level X B1 t1 u, x); [split; constructor; assumption|exact st|apply same_tm|now apply IH].
Qed.
Lemma rebase_same k b A x : k < dim A -> last_gaps A = true -> typed_cell (A, x) -> same_cell (source k (A, x)) b -> same_cell (A, x) (rebase k b A, x).
Proof.
  revert x. induction A as [|B IH t u [|g]|B IH t u]; cbn [dim last_gaps Nat.eqb andb]; try lia; try discriminate; intros x lt lB h src; cbn [rebase]; unfold source in *; rewrite face_step in src by exact lt; cbn [end_ fst] in src; destruct b as [B' t'].
  all: pose proof (end_typed false _ h) as low; cbn [end_ fst] in low; destruct (Nat.eqb_spec (dim B) k) as [e|ne]; [rewrite face_here in src by (unfold cdim; cbn; lia); cbn [fst snd]|].
  - now apply (level_same true).
  - apply (level_same true); [|exact h]. apply IH; auto. lia.
  - now apply (level_same false).
  - apply (level_same false); [|exact h]. apply IH; auto. lia.
Qed.
Lemma tower_rebase k b (A : Ty K) x : cdim b = k -> k < dim A -> last_gaps A = true -> tower (rebase k b A, x) = tower b ++ skipn (2 * k + 1) (tower (A, x)) /\ dim (rebase k b A) = dim A.
Proof.
  intros db. revert x. induction A as [|B IH t u [|g]|B IH t u]; intros x lt lA; cbn [dim last_gaps Nat.eqb andb] in *; try lia; try discriminate; cbn [rebase]; destruct (Nat.eqb_spec (dim B) k) as [e|ne].
  all: first [rewrite (proj1 (tower_more (arr B t u) B t u x (or_introl eq_refl)))|rewrite (proj1 (tower_more (eqv B t u) B t u x (or_intror eq_refl)))].
  all: pose proof (tower_len (B, t)) as size; unfold cdim in size; cbn [fst] in size; rewrite skipn_app.
  1,3: rewrite skipn_all2 by lia; replace (2 * k + 1 - length (tower (B, t))) with 0 by lia; cbn [skipn app dim]; unfold cdim in db; (split; [|lia]);
    unfold tower; cbn [fst snd boundary]; rewrite <- !app_assoc; reflexivity.
  all: destruct (IH t ltac:(lia) lA) as [a d]; replace (2 * k + 1 - length (tower (B, t))) with 0 by lia; cbn [skipn dim]; rewrite d; (split; [|reflexivity]); rewrite app_assoc, <- a; unfold tower; cbn [fst snd boundary]; now rewrite <- !app_assoc.
Qed.
Lemma tower_target k (c : cell) i z : k < cdim c -> i <= 2 * k -> nth i (tower (target k c)) z = nth (right k (cdim c) i) (tower c) z.
Proof.
  destruct c as [A x]. unfold cdim, target. cbn [fst]. revert x. induction A as [|B IH t u g|B IH t u]; intros x lt small; cbn [dim] in *; try lia; rewrite face_step by exact lt; cbn [end_ fst].
  all: first [rewrite (proj1 (tower_gap (arrg B t u g) B t u x g eq_refl))|rewrite (proj1 (tower_more (eqv B t u) B t u x (or_intror eq_refl)))].
  all: pose proof (tower_len (B, t)) as size; unfold cdim in size; cbn [fst] in size; pose proof (boundary_len B) as size'.
  all: destruct (Nat.eq_dec (dim B) k) as [e|ne].
  1,3: rewrite face_here by (unfold cdim; cbn; lia); unfold W.right_variable, tower; cbn [fst snd]; destruct (Nat.ltb_spec i (2 * k)); [rewrite !app_nth1 by (rewrite ?length_app; cbn; lia); reflexivity|].
  1,2: rewrite (proj2 (Nat.eqb_eq i (2 * k))) by lia; rewrite <- app_assoc, !app_nth2 by lia; rewrite size'; replace (i - 2 * dim B) with 0 by lia; replace (2 * k + 1 - 2 * dim B) with 1 by lia; reflexivity.
  all: rewrite IH by lia; assert (r : right k (S (dim B)) i = right k (dim B) i /\ right k (dim B) i < 2 * dim B) by (unfold W.right_variable; destruct (Nat.ltb_spec i (2 * k)); [lia|]; rewrite (proj2 (Nat.eqb_eq i (2 * k))) by lia; lia); destruct r as [-> r].
  all: unfold tower; cbn [fst snd]; rewrite <- app_assoc, !app_nth1 by lia; reflexivity.
Qed.
Lemma face_dim l k (c : cell) : k <= cdim c -> cdim (face l k c) = k.
Proof.
  unfold face. remember (cdim c - k) as n eqn:e. revert c e. induction n as [|n IH]; intros c e le; [cbn; lia|]. rewrite Nat.iter_succ_r.
  assert (d : cdim (end_ l c) = pred (cdim c)) by (destruct c as [[| |] x]; reflexivity). apply IH; lia.
Qed.
(* c and d meet along dimension k *)
Definition meets k (c d : cell) : Prop := same_cell (target k c) (source k d).
Lemma met k c d m : k < cdim c -> k < cdim d -> meets k c d -> typed_cell d -> sorted m (fst d) = true -> exists d', same_cell d d' /\ snd d' = snd d /\ cdim d' = cdim d /\ sorted m (fst d') = true /\
  (forall i z, i <= 2 * k -> nth (right k (cdim c) i) (tower c) z = nth i (tower d') z) /\ glue_sub k (tower c) (tower d') = glue_sub k (tower c) (tower d).
Proof.
  intros lt lt' fits td sd. destruct d as [A x]. unfold cdim in lt'. cbn [fst] in *. pose proof (face_dim true k c ltac:(lia)) as db. fold (target k c) in db.
  destruct (tower_rebase k _ A x db lt' (sorted_last _ _ sd)) as [t dm]. pose proof (rebase_same k _ A x lt' (sorted_last _ _ sd) td (cell_sym _ _ fits)) as same. exists (rebase k (target k c) A, x).
  split; [exact same|]. split; [reflexivity|]. split; [exact dm|]. split; [rewrite <- sd; symmetry; exact (cell_sorted m _ _ same)|]. pose proof (tower_len (target k c)) as size. rewrite db in size. split.
  - intros i z small. rewrite t, app_nth1 by lia. symmetry. now apply tower_target.
  - unfold glue_sub. rewrite t, skipn_app, skipn_all2 by lia. rewrite size, Nat.sub_diag. reflexivity.
Qed.
Lemma glue_met m k c d : 0 < m -> SortedWords.composable k c d -> sorted m (fst c) = true -> sorted m (fst d) = true -> typed_cell c -> typed_cell d -> meets k c d ->
  inhabited (sf_sub G (glue_sub k (tower c) (tower d)) (glued m k (cdim c) (cdim d))).
Proof.
  intros pos (lt & lt' & thin) sc sd [[tc] [dc]] td fits. destruct (met k c d m lt lt' fits td sd) as (d' & same & e & dm & sd' & lit & glue). destruct (cell_typed _ _ same) as [_ [[td'] [dd']]].
  destruct (type_typed rule T rows plain name_refl T_pasting T_coherence T_operation m k _ _ pos lt lt' thin) as [w _]. rewrite <- glue, <- dm. rewrite <- dm in w. constructor.
  apply sf_glue; auto; [now apply T_ctx|apply T_ctx; exact (glued_starts _ _ _ _ w)|lia|]. intros i z small. rewrite (lit i z small). apply same_tm.
Qed.
(* The composite in the sort m *)
Definition join_at m k (c d : cell) : cell := let s := glue_sub k (tower c) (tower d) in (subst_ty (glued_type rule m k (cdim c) (cdim d)) s, composite rule m k (cdim c) (cdim d) s).
Theorem join_met m k c d : 0 < m -> SortedWords.composable k c d -> sorted m (fst c) = true -> sorted m (fst d) = true -> typed_cell c -> typed_cell d -> meets k c d -> typed_cell (join_at m k c d).
Proof.
  intros pos cd sc sd tc td fits. destruct (glue_met m k c d pos cd sc sd tc td fits) as [ds]. destruct cd as (lt & lt' & thin).
  destruct (type_typed rule T rows plain name_refl T_pasting T_coherence T_operation m k _ _ pos lt lt' thin) as [w dA].
  split; constructor; [|now apply sf_composite]. apply (sf_ty_subst K T P comparable clause_subst comparable_refl _ G _ ds); [exact (ctx_scope K T _ w)|now apply T_ty].
Qed.
Lemma step_list ts us s r : Forall2 step_tm ts us -> step_sub K P comparable s r -> step_sub K P comparable (of_list ts s) (of_list us r).
Proof. intros all. revert s r. induction all as [|t u ts us a all IH]; intros s r h; [exact h|]. apply IH. now constructor. Qed.
Lemma step_boundary A B : step_ty A B -> Forall2 step_tm (boundary A) (boundary B).
Proof. intros st. induction st; cbn [boundary]; try constructor; apply Forall2_app; auto. Qed.
Lemma step_tower c d : step_ty (fst c) (fst d) -> step_tm (snd c) (snd d) -> Forall2 step_tm (tower c) (tower d).
Proof. intros a b. apply Forall2_app; [now apply step_boundary|auto]. Qed.
Lemma step_skip n ts us : Forall2 step_tm ts us -> Forall2 step_tm (skipn n ts) (skipn n us).
Proof. intros all. revert n. induction all; intros [|n]; cbn; auto. Qed.
Lemma join_step m k c d c' d' : 0 < m -> SortedWords.composable k c d -> sorted m (fst c) = true -> sorted m (fst d) = true -> typed_cell c -> typed_cell d -> typed_cell c' -> typed_cell d' -> meets k c d -> meets k c' d' ->
  step_ty (fst c) (fst c') -> step_tm (snd c) (snd c') -> step_ty (fst d) (fst d') -> step_tm (snd d) (snd d') -> same_cell (join_at m k c d) (join_at m k c' d').
Proof.
  intros pos cd sc sd tc td tc' td' fits fits' a b a' b'. assert (e : cdim c = cdim c') by exact (step_dim _ _ a). assert (e' : cdim d = cdim d') by exact (step_dim _ _ a').
  assert (st : step_sub K P comparable (glue_sub k (tower c) (tower d)) (glue_sub k (tower c') (tower d'))) by (apply step_list; [apply Forall2_app; [now apply step_tower|now apply step_skip, step_tower]|constructor]).
  apply cell_step.
  - now apply join_met.
  - apply join_met; auto; [unfold SortedWords.composable in *; now rewrite <- e, <- e'|now rewrite <- (step_sorted m _ _ a)|now rewrite <- (step_sorted m _ _ a')].
  - unfold join_at. cbv zeta. cbn [fst]. rewrite <- e, <- e'. now apply step_into.
  - unfold join_at. cbv zeta. cbn [snd]. rewrite <- e, <- e'. rewrite composite_at, (composite_at _ _ _ _ (glue_sub k (tower c') (tower d'))), <- (step_len K P comparable _ _ st). now apply step_into.
Qed.
Lemma meets_same k c d c' d' : meets k c d -> same_cell c c' -> same_cell d d' -> meets k c' d'.
Proof.
  assert (all : forall l a b, same_cell a b -> same_cell (face l k a) (face l k b)).
  { intros l a b r. unfold face. rewrite <- (cell_dim _ _ r). induction (cdim a - k) as [|n IH]; [exact r|]. exact (end_same l _ _ IH). }
  intros m r r'. apply (cell_trans _ (target k c)); [apply cell_sym; now apply all|]. apply (cell_trans _ (source k d)); [exact m|now apply all].
Qed.
(* Composites of related cells are related *)
Theorem join_same m k c d c' d' : 0 < m -> SortedWords.composable k c d -> sorted m (fst c) = true -> sorted m (fst d) = true -> meets k c d ->
  same_cell c c' -> same_cell d d' -> same_cell (join_at m k c d) (join_at m k c' d').
Proof.
  intros pos cd sc sd fits r r'. apply (cell_trans _ (join_at m k c' d)).
  - pose proof (proj1 (cell_typed _ _ r')) as td. clear r' d'. induction r as [c tc|c c1 c' tc a b r IH]; [constructor; now apply join_met|].
    pose proof (proj1 (cell_typed _ _ r)) as tc1. assert (one : same_cell c c1) by now apply cell_step. assert (fits' : meets k c1 d) by (eapply meets_same; [exact fits|exact one|now constructor]).
    assert (cd' : SortedWords.composable k c1 d) by (unfold SortedWords.composable in *; now rewrite <- (cell_dim _ _ one)). assert (sc1 : sorted m (fst c1) = true) by (now rewrite <- (step_sorted m _ _ a)).
    apply (cell_trans _ (join_at m k c1 d)); [apply join_step; auto using same_tm; apply step_refl; auto|now apply IH].
  - pose proof (proj2 (cell_typed _ _ r)) as tc'. assert (fits0 : meets k c' d) by (eapply meets_same; [exact fits|exact r|constructor; exact (proj1 (cell_typed _ _ r'))]).
    assert (cd0 : SortedWords.composable k c' d) by (unfold SortedWords.composable in *; now rewrite <- (cell_dim _ _ r)). assert (sc0 : sorted m (fst c') = true) by (now rewrite <- (cell_sorted m _ _ r)). clear fits cd sc r c.
    rename c' into c. induction r' as [d td|d d1 d' td a b r IH]; [constructor; now apply join_met|].
    pose proof (proj1 (cell_typed _ _ r)) as td1. assert (one : same_cell d d1) by now apply cell_step. assert (fits' : meets k c d1) by (eapply meets_same; [exact fits0|now constructor|exact one]).
    assert (cd' : SortedWords.composable k c d1) by (unfold SortedWords.composable in *; now rewrite <- (cell_dim _ _ one)). assert (sd1 : sorted m (fst d1) = true) by (now rewrite <- (step_sorted m _ _ a)).
    apply (cell_trans _ (join_at m k c d1)); [apply join_step; auto using same_tm; apply step_refl; auto|now apply IH].
Qed.

(* ** Units and |·| at cells up to ≈ *)
Definition subst_cell (c : cell) (s : Sub K) : cell := (subst_ty (fst c) s, subst_tm (snd c) s).
Definition generic_cell m n : cell := (globe m id n, var (2 * n)).
Lemma disk_ok m n : 0 < m -> ok_ctx K T (disk m n).
Proof.
  intros pos. destruct n as [|n]; [repeat constructor|].
  destruct (type_typed rule T rows plain name_refl T_pasting T_coherence T_operation m n (S n) (S n) pos ltac:(lia) ltac:(lia) ltac:(lia)) as [w _]. exact (glued_starts _ _ _ _ w).
Qed.
Lemma disk_len m n : len (disk (K := K) m n) = 2 * n + 1. Proof. induction n as [|n IH]; cbn [disk len]; [reflexivity|]. rewrite IH. lia. Qed.
Lemma generic_there m n : lookup (disk m n) (2 * n) = Some (globe (K := K) m id n).
Proof. destruct n as [|n]; [reflexivity|]. cbn [disk lookup len]. rewrite disk_len. now replace (2 * S n =? S (2 * n + 1)) with true by (symmetry; apply Nat.eqb_eq; lia). Qed.
Lemma generic_ok m n : 0 < m -> ok_ty K T (disk m n) (globe m id n) * ok_tm K T (disk m n) (var (2 * n)) (globe m id n).
Proof. intros pos. assert (d : ok_tm K T (disk m n) (var (2 * n)) (globe m id n)) by (constructor; apply generic_there). split; [exact (typed_type K T _ _ _ (disk_ok m n pos) d)|exact d]. Qed.
Lemma cell_at m (c : cell) : sorted m (fst c) = true -> subst_cell (generic_cell m (cdim c)) (of_list (tower c) sub_empty) = c.
Proof.
  intros srt. pose proof (tower_len c) as size. pose proof (boundary_len (fst c)) as size'. destruct c as [A x]. unfold subst_cell, generic_cell, cdim in *. cbn [fst snd] in *. f_equal.
  - apply (globe_at m id A _ x srt). intros i small. rewrite (of_list_at _ _ x) by lia. unfold tower. cbn [fst snd]. now rewrite app_nth1 by lia.
  - cbn [subst_tm]. rewrite (of_list_at _ _ x) by lia. unfold tower. cbn [fst snd]. rewrite app_nth2 by lia. now rewrite size', Nat.sub_diag.
Qed.
Lemma cell_arguments m (c : cell) : 0 < m -> sorted m (fst c) = true -> typed_cell c -> inhabited (sf_sub G (of_list (tower c) sub_empty) (disk m (cdim c))).
Proof. intros pos srt [[a] [b]]. constructor. destruct c as [A x]. apply sf_disk; auto. now apply T_ctx, disk_ok. Qed.
Section Unary.
Context (F : cell -> cell) (m n : nat) (pos : 0 < m).
Hypothesis F_subst : forall s, F (subst_cell (generic_cell m n) s) = subst_cell (F (generic_cell m n)) s.
Hypothesis F_typed : ok_ty K T (disk m n) (fst (F (generic_cell m n))) * ok_tm K T (disk m n) (snd (F (generic_cell m n))) (fst (F (generic_cell m n))).
Lemma unary_typed c : cdim c = n -> sorted m (fst c) = true -> typed_cell c -> typed_cell (F c).
Proof.
  intros <- srt tc. destruct (cell_arguments m c pos srt tc) as [ds]. rewrite <- (cell_at m c srt), F_subst. destruct F_typed as [a b]. pose proof (ctx_scope K T _ (disk_ok m (cdim c) pos)) as closed.
  split; constructor; [apply (sf_ty_subst K T P comparable clause_subst comparable_refl _ G _ ds closed); now apply T_ty|apply (sf_tm_subst K T P comparable clause_subst comparable_refl _ G _ ds closed); now apply T_tm].
Qed.
Lemma unary_same c d : cdim c = n -> sorted m (fst c) = true -> same_cell c d -> same_cell (F c) (F d).
Proof.
  intros dc srt r. induction r as [c tc|c d e tc a b r IH]; [constructor; now apply unary_typed|]. pose proof (proj1 (cell_typed _ _ r)) as td.
  assert (dd : cdim d = n) by (rewrite <- dc; symmetry; exact (step_dim _ _ a)). assert (srt' : sorted m (fst d) = true) by now rewrite <- (step_sorted m _ _ a).
  apply cell_next with (F d); [now apply unary_typed| | |now apply IH]; rewrite <- (cell_at m c srt), <- (cell_at m d srt'), dc, dd, !F_subst; cbn [subst_cell fst snd];
    apply step_into; auto; apply step_list; [now apply step_tower|constructor|now apply step_tower|constructor].
Qed.
End Unary.
Lemma globe_arrows m n : n < m -> has_arrows (globe (K := K) m id n) = true. Proof. destruct n; [reflexivity|]. intros lt. cbn [globe]. unfold cell_ty. now rewrite (proj2 (Nat.leb_gt _ _) lt). Qed.
Lemma one_type (c : cell) : all_arrows (fst c) = true -> fst (one c) = arr (fst c) (snd c) (snd c).
Proof.
  intros all. pose proof (in_one c all) as e. pose proof (WT.edge_one false (in_cell c)) as low.
  assert (o : fst (W.one (in_cell c)) = Old.arr (fst (in_cell c)) (snd (in_cell c)) (snd (in_cell c))) by exact (f_equal (fun e => Old.arr (fst e) (snd e) (snd e)) low).
  rewrite <- e in o. assert (x : in_cell (fst (one c), snd c) = in_cell (arr (fst c) (snd c) (snd c), snd c)) by (unfold in_cell in *; cbn [fst snd in_ty] in *; now rewrite o).
  exact (f_equal fst (in_cell_injective _ _ x)).
Qed.
Lemma one_cell (c : cell) s : all_arrows (fst c) = true -> one (subst_cell c s) = subst_cell (one c) s.
Proof.
  intros all. rewrite (surjective_pairing (one (subst_cell c s))). unfold subst_cell at 3. f_equal.
  - rewrite one_type by (cbn [subst_cell fst]; now rewrite subst_arrows). rewrite one_type by exact all. reflexivity.
  - symmetry. destruct c as [A x]. apply one_subst.
Qed.
Lemma refl_cell_at (c : cell) s : lists_at false (fst c) = true -> refl_cell rule (subst_cell c s) = subst_cell (refl_cell rule c) s.
Proof. intros lc. unfold refl_cell, subst_cell. cbn [fst snd subst_ty]. rewrite ArrowLaws.refl_subst by exact lc. reflexivity. Qed.
Lemma bar_cell (c : cell) s : lists_at false (fst c) = true -> bar rule (subst_cell c s) = subst_cell (bar rule c) s.
Proof. intros lc. destruct c as [[|B a b|B a b] x]; try reflexivity. unfold bar, subst_cell. cbn [fst snd subst_ty]. rewrite ArrowLaws.arrow_subst_any by exact lc. reflexivity. Qed.
Lemma globe_all m n : n < m -> all_arrows (globe (K := K) m id n) = true.
Proof. induction n as [|n IH]; [reflexivity|]. intros lt. cbn [globe]. unfold cell_ty. rewrite (proj2 (Nat.leb_gt _ _) lt). apply IH. lia. Qed.
Lemma one_generic m n : n < m -> ok_ty K T (disk m n) (fst (one (generic_cell m n))) * ok_tm K T (disk m n) (snd (one (generic_cell m n))) (fst (one (generic_cell m n))).
Proof.
  intros lt. destruct (generic_ok m n ltac:(lia)) as [a b]. assert (d := one_ok T T_pasting T_coherence T_operation (disk m n) (generic_cell m n) (globe_arrows m n lt) a b). split; [|exact d]. exact (typed_type K T _ _ _ (disk_ok m n ltac:(lia)) d).
Qed.
Lemma refl_generic m n : 0 < m -> ok_ty K T (disk m n) (fst (refl_cell rule (generic_cell m n))) * ok_tm K T (disk m n) (snd (refl_cell rule (generic_cell m n))) (fst (refl_cell rule (generic_cell m n))).
Proof.
  intros pos. destruct (generic_ok m n pos) as [a b]. split; cbn [refl_cell fst snd generic_cell]; [now constructor|]. apply (InductionEvery.refl_ok rule T rows name_refl); auto; [now apply disk_ok|apply globe_last].
Qed.
Lemma bar_generic n : ok_ty K T (disk (S n) (S n)) (fst (bar rule (generic_cell (S n) (S n)))) * ok_tm K T (disk (S n) (S n)) (snd (bar rule (generic_cell (S n) (S n)))) (fst (bar rule (generic_cell (S n) (S n)))).
Proof.
  destruct (generic_ok (S n) (S n) ltac:(lia)) as [a b]. unfold generic_cell, bar in *. cbn [globe] in *. unfold cell_ty in *. rewrite Nat.leb_refl in *. cbn [fst snd].
  pose proof (globe_arrows (S n) n ltac:(lia)) as h. inversion a; subst. split; [now constructor|]. apply (arrow_ok rule T rows name_refl); auto; [|now apply disk_ok; lia].
  apply (shape_refl _ _ (shapes rule T rows name_refl)). apply proper_arrows, globe_all. lia.
Qed.
Lemma one_typed c : typed_cell c -> all_arrows (fst c) = true -> typed_cell (one c).
Proof.
  intros tc all. apply (unary_typed one (S (cdim c)) (cdim c)); auto; [lia| |apply one_generic; lia|apply sorted_more; [exact all|unfold cdim; lia]]. intros s. apply one_cell, globe_all. lia.
Qed.
Lemma one_same c d : all_arrows (fst c) = true -> same_cell c d -> same_cell (one c) (one d).
Proof.
  intros all. apply (unary_same one (S (cdim c)) (cdim c)); auto; [lia| |apply one_generic; lia|apply sorted_more; [exact all|unfold cdim; lia]]. intros s. apply one_cell, globe_all. lia.
Qed.
Lemma refl_same m c d : 0 < m -> sorted m (fst c) = true -> same_cell c d -> same_cell (refl_cell rule c) (refl_cell rule d).
Proof. intros pos srt. apply (unary_same (refl_cell rule) m (cdim c)); auto; [intros s; apply refl_cell_at, (typed_lists T (disk m (cdim c))), (fst (generic_ok m (cdim c) pos))|now apply refl_generic]. Qed.
Lemma bar_same c d : 0 < cdim c -> sorted (cdim c) (fst c) = true -> same_cell c d -> same_cell (bar rule c) (bar rule d).
Proof.
  intros pos srt. apply (unary_same (bar rule) (cdim c) (cdim c)); auto; [intros s; apply bar_cell, (typed_lists T (disk (cdim c) (cdim c))), (fst (generic_ok (cdim c) (cdim c) pos))|]. destruct (cdim c) as [|n]; [lia|]. apply bar_generic.
Qed.

(* ** The faces of a composite *)
Lemma end_unit l u c : all_arrows (fst c) = true \/ u = false -> end_ l (unit_ rule u c) = c.
Proof.
  destruct c as [A x], u; cbn [unit_ refl_cell fst snd]; intros [all|e]; try discriminate; try (destruct l; reflexivity).
  rewrite (surjective_pairing (one (A, x))), one_type by exact all. now destruct l.
Qed.
Lemma end_bar l c : end_ l (bar rule c) = end_ l c. Proof. now destruct c as [[| |] x]. Qed.
Lemma compose_list l s : compose (K := K) (vars l) s = of_list (map (sub_lookup s) l) sub_empty.
Proof. unfold vars, arguments. rewrite <- of_list_arguments, of_list_compose, map_map. reflexivity. Qed.
Lemma glue_first k (xs ys : list (Tm K)) i z : i < length xs -> sub_lookup (glue_sub k xs ys) i = nth i xs z.
Proof. intros lt. unfold glue_sub. rewrite (of_list_at _ _ z) by (rewrite length_app; lia). now apply app_nth1. Qed.
Lemma glue_second k (c : cell) ys i z : k < cdim c -> 2 * k < i -> i < length ys -> sub_lookup (glue_sub k (tower c) ys) (right k (cdim c) i) = nth i ys z.
Proof.
  intros lt big small. unfold glue_sub, W.right_variable. destruct (Nat.ltb_spec i (2 * k)); [lia|]. destruct (Nat.eqb_spec i (2 * k)); [lia|]. pose proof (tower_len c) as size.
  rewrite (of_list_at _ _ z) by (rewrite length_app, length_skipn; lia). rewrite app_nth2 by lia. rewrite nth_skipn. f_equal. lia.
Qed.
Lemma tower_end l (c : cell) z : 0 < cdim c -> tower (end_ l c) = firstn (2 * (cdim c - 1)) (tower c) ++ [nth (2 * (cdim c - 1) + (if l then 1 else 0)) (tower c) z].
Proof.
  destruct c as [A x]. unfold cdim. cbn [fst]. destruct A as [|B t u|B t u]; cbn [dim]; try lia; intros _; pose proof (boundary_len B) as size; replace (S (dim B) - 1) with (dim B) by lia; unfold tower; cbn [end_ fst snd boundary]; rewrite <- app_assoc, firstn_app, firstn_all2 by lia.
  all: rewrite size, Nat.sub_diag, app_nil_r; f_equal; destruct l; cbn [fst snd]; rewrite app_nth2 by lia; rewrite size; f_equal.
  1,3: now replace (2 * dim B + 1 - 2 * dim B) with 1 by lia. all: now replace (2 * dim B + 0 - 2 * dim B) with 0 by lia.
Qed.
Lemma list_seq (f : nat -> Tm K) (ys : list (Tm K)) a n z : a + n <= length ys -> (forall i, a <= i -> i < a + n -> f i = nth i ys z) -> map f (seq a n) = firstn n (skipn a ys).
Proof.
  intros big same. apply (nth_ext _ _ z z); [rewrite length_map, length_seq, length_firstn, length_skipn; lia|]. intros i lt. rewrite length_map, length_seq in lt.
  rewrite (nth_indep _ z (f 0)) by (rewrite length_map, length_seq; lia). rewrite map_nth, seq_nth by lia. rewrite nth_firstn, (proj2 (Nat.ltb_lt _ _) lt), nth_skipn. apply same; lia.
Qed.
Lemma tower_whole (c : cell) z : tower c = firstn (2 * cdim c) (tower c) ++ [nth (2 * cdim c) (tower c) z].
Proof. unfold tower. pose proof (boundary_len (fst c)) as size. fold (cdim c) in size. rewrite firstn_app, firstn_all2 by lia. rewrite size, Nat.sub_diag, app_nil_r, app_nth2 by lia. now rewrite size, Nat.sub_diag. Qed.
(* The arguments of a face are the boundaries of the factors, with one of them cut *)
Lemma face_arguments k (c d : cell) side z : k < cdim c -> k < cdim d -> (cdim c = S k \/ cdim d = S k) -> cdim c <> cdim d -> side <= 1 ->
  let p' := W.first_face (cdim c) (cdim d) in let q' := W.second_face (cdim c) (cdim d) in
  let top := if cdim c <? cdim d then 2 * cdim c else 2 * p' + side in let top' := if cdim d <? cdim c then 2 * cdim d else 2 * q' + side in
  compose (SortedWords.face_sub k (cdim c) (cdim d) side) (glue_sub k (tower c) (tower d)) =
  glue_sub k (firstn (2 * p') (tower c) ++ [nth top (tower c) z]) (firstn (2 * q') (tower d) ++ [nth top' (tower d) z]).
Proof.
  intros lt lt' thin ne small p' q' top top'. pose proof (tower_len c) as size. pose proof (tower_len d) as size'.
  assert (bounds : k < p' /\ k < q' /\ p' <= cdim c /\ q' <= cdim d /\ top <= 2 * cdim c /\ 2 * p' <= top /\ top' <= 2 * cdim d /\ 2 * q' <= top').
  { unfold top, top', p', q', W.first_face, W.second_face. destruct (Nat.ltb_spec (cdim c) (cdim d)), (Nat.ltb_spec (cdim d) (cdim c)); lia. }
  destruct bounds as (b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8). unfold SortedWords.face_sub. cbv zeta. fold p' q' top top'. rewrite compose_list. unfold glue_sub at 2. f_equal. rewrite app_assoc, map_app. f_equal.
  - rewrite map_app. f_equal; [|cbn [map]; f_equal; apply glue_first; lia]. rewrite <- (skipn_O (tower c)) at 2. apply (list_seq _ _ _ _ z); [lia|]. intros i _ h. apply glue_first. lia.
  - assert (cut : skipn (2 * k + 1) (seq 0 (2 * q') ++ [top']) = seq (2 * k + 1) (2 * q' - (2 * k + 1)) ++ [top']) by (rewrite skipn_app, skipn_seq, length_seq; now replace (2 * k + 1 - 2 * q') with 0 by lia).
    rewrite skipn_map, cut, map_map, map_app. rewrite skipn_app, length_firstn, skipn_firstn_comm. replace (2 * k + 1 - Nat.min (2 * q') (length (tower d))) with 0 by lia. cbn [skipn map]. f_equal; [|f_equal; apply glue_second; lia].
    apply (list_seq _ _ _ _ z); [lia|]. intros i h h'. apply glue_second; lia.
Qed.
Lemma head_at m k p q A r s : subst_tm (head rule m k p q A r) s = head rule m k p q A (compose r s).
Proof. unfold head, coh_. destruct (_ <=? _); [apply ContractInduction.coherence_subst|reflexivity]. Qed.
Lemma glued_len m k p q : k <= q -> len (glued (K := K) m k p q) = 2 * p + 1 + 2 * (q - k).
Proof. intros le. unfold glued. induction (q - k) as [|n IH]; cbn [glued_from len]; [rewrite disk_len; lia|]. rewrite IH. lia. Qed.
Lemma face_len k p q side : k < p -> k < q -> p <> q -> sub_len (SortedWords.face_sub (K := K) k p q side) = 2 * W.first_face p q + 1 + 2 * (W.second_face p q - k).
Proof.
  intros lt lt' ne. unfold SortedWords.face_sub. cbv zeta. unfold vars, arguments. rewrite <- of_list_arguments, of_list_len. cbn [sub_len]. rewrite !length_map, !length_app, length_skipn, length_map, length_app, !length_seq. cbn [length].
  unfold W.first_face, W.second_face. destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia.
Qed.
Lemma sides m fuel k p q : k < W.first_face p q -> k < W.second_face p q -> p = S k \/ q = S k -> W.first_face p q + W.second_face p q <= fuel ->
  let A := composite_type rule m fuel k (W.first_face p q) (W.second_face p q) in subst_ty A (SortedWords.face_sub k p q 0) = subst_ty A (SortedWords.face_sub k p q 1).
Proof.
  intros low low' thin enough. cbv zeta. rewrite raised_composite, !(raised_face rule m), <- !(proj1 (up_subst rule m)) by assumption. f_equal.
  apply (Composites.faces_parallel (K := Empty_set) (fun _ => unit) (fun _ _ _ => unit) (fun _ _ _ => unit) (fun _ _ => tt) (fun _ _ _ _ _ => tt) (fun _ _ => tt) (fun _ _ _ _ _ _ _ => tt)); assumption.
Qed.
Lemma whole (d : cell) z : firstn (2 * cdim d) (tower d) ++ [nth (2 * cdim d) (tower d) z] = tower d. Proof. symmetry. apply tower_whole. Qed.
(* The end of a whisker is the whisker of the end *)
Lemma end_join l m k (c d : cell) : 0 < m -> SortedWords.composable k c d -> cdim c <> cdim d ->
  end_ l (join_at m k c d) = if cdim c <? cdim d then join_at m k c (end_ l d) else join_at m k (end_ l c) d.
Proof.
  intros pos (lt & lt' & thin) ne. set (z := var (K := K) 0). set (side := if l then 1 else 0). assert (small : side <= 1) by (unfold side; destruct l; lia).
  pose proof (face_arguments k c d side z lt lt' thin ne small) as args. cbv zeta in args.
  set (p := cdim c) in *. set (q := cdim d) in *. set (p' := W.first_face p q) in *. set (q' := W.second_face p q) in *.
  assert (low : k < p' /\ k < q' /\ p + q = S (p' + q') /\ (p' = S k \/ q' = S k)) by (unfold p', q', W.first_face, W.second_face; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia). destruct low as (l1 & l2 & drop & thin').
  set (s := glue_sub k (tower c) (tower d)) in *. set (A := composite_type rule m (p' + q') k p' q').
  assert (left_ : end_ l (join_at m k c d) = (subst_ty (subst_ty A (SortedWords.face_sub k p q 0)) s, subst_tm (head rule m k p' q' A (SortedWords.face_sub k p q side)) s)).
  { unfold join_at, glued_type. cbv zeta. fold p q s. rewrite drop. cbn [composite_type]. assert (no : (p =? S k) && (q =? S k) = false) by (apply andb_false_iff; rewrite !Nat.eqb_neq; lia). rewrite no. cbv zeta. fold p' q' A.
    unfold cell_ty. unfold side. destruct (_ <=? _), l; reflexivity. }
  rewrite left_. assert (same : subst_ty A (SortedWords.face_sub k p q 0) = subst_ty A (SortedWords.face_sub k p q side)) by (unfold side; destruct l; [|reflexivity]; now apply sides). rewrite same, head_at.
  destruct (type_typed rule T rows plain name_refl T_pasting T_coherence T_operation m k p' q' pos l1 l2 thin') as [_ dA]. pose proof (ty_scope K T _ _ dA) as inside. change (glued_type rule m k p' q') with A in inside.
  rewrite glued_len in inside by lia. rewrite (proj1 assoc) by (rewrite face_len by assumption; exact inside). rewrite args. unfold join_at. cbv zeta.
  assert (ends : forall c : cell, cdim (end_ l c) = pred (cdim c)) by (intros [[| |] x]; reflexivity).
  destruct (Nat.ltb_spec p q) as [a|a].
  - assert (ep : p' = p) by (unfold p', W.first_face; now rewrite (proj2 (Nat.ltb_lt _ _) a)). assert (eq : q' = q - 1) by (unfold q', W.second_face; now rewrite (proj2 (Nat.ltb_ge q p)) by lia).
    rewrite (proj2 (Nat.ltb_ge q p)) by lia. rewrite ends. fold p q. unfold side. replace (pred q) with q' by lia. rewrite (tower_end l d z) by lia. fold q. rewrite <- eq. unfold A, composite, glued_type. rewrite ep. pose proof (whole c z) as wc; fold p in wc; rewrite wc. reflexivity.
  - assert (ep : q' = q) by (unfold q', W.second_face; now rewrite (proj2 (Nat.ltb_lt q p)) by lia). assert (eq : p' = p - 1) by (unfold p', W.first_face; now rewrite (proj2 (Nat.ltb_ge p q)) by lia).
    rewrite (proj2 (Nat.ltb_lt q p)) by lia. rewrite ends. fold p q. unfold side. replace (pred p) with p' by lia. rewrite (tower_end l c z) by lia. fold p. rewrite <- eq. unfold A, composite, glued_type. rewrite ep. pose proof (whole d z) as wc; fold q in wc; rewrite wc. reflexivity.
Qed.
Lemma sorted_low m (c : cell) l : sorted m (fst c) = true -> sorted m (fst (end_ l c)) = true.
Proof. destruct c as [[|B t u [|g]|B t u] x]; cbn [end_ fst sorted]; auto; try discriminate; intros h; now apply andb_true_iff in h as [_ h]. Qed.
Lemma end_both m k (c d : cell) : sorted m (fst c) = true -> k < cdim c -> cdim c = S k -> cdim d = S k ->
  end_ false (join_at m k c d) = end_ false c /\ end_ true (join_at m k c d) = (fst (end_ false c), snd (end_ true d)).
Proof.
  intros srt lt ec ed. set (z := var (K := K) 0). unfold join_at, glued_type. cbv zeta. rewrite ec, ed. change (S k + S k) with (S (k + S k)). cbn [composite_type]. rewrite !Nat.eqb_refl. cbn [andb]. set (s := glue_sub k (tower c) (tower d)).
  assert (low : subst_ty (globe m id k) s = fst (end_ false c)).
  { assert (dl : dim (fst (end_ false c)) = k) by (assert (e : cdim (end_ false c) = pred (cdim c)) by (destruct c as [[| |] x]; reflexivity); unfold cdim in *; lia). rewrite <- dl at 1.
    apply (globe_at m id _ s z (sorted_low m c false srt)). intros i small. rewrite dl in small. pose proof (tower_len c) as size. unfold s. rewrite (glue_first _ _ _ _ z) by lia.
    pose proof (tower_end false c z ltac:(lia)) as t. rewrite ec in t. replace (S k - 1) with k in t by lia. pose proof (boundary_len (fst (end_ false c))) as size'. rewrite dl in size'.
    assert (a : nth i (tower (end_ false c)) z = nth i (tower c) z) by (rewrite t, app_nth1 by (rewrite length_firstn; lia); now rewrite nth_firstn, (proj2 (Nat.ltb_lt _ _) small)).
    rewrite <- a. unfold tower at 1. now rewrite app_nth1 by lia. }
  assert (a : sub_lookup s (2 * k) = snd (end_ false c) /\ sub_lookup s (right k (S k) (2 * k + 1)) = snd (end_ true d)).
  { pose proof (tower_len c) as size. pose proof (tower_len d) as size'. rewrite <- ec. split; unfold s; [rewrite (glue_first _ _ _ _ z) by lia|rewrite (glue_second _ _ _ _ z) by lia].
    - destruct c as [[|B t u|B t u] x]; try discriminate; unfold cdim in *; cbn [fst dim] in *; pose proof (boundary_len B); unfold tower; cbn [fst snd boundary end_]; rewrite <- app_assoc, app_nth2 by lia; now replace (2 * k - length (boundary B)) with 0 by lia.
    - destruct d as [[|B t u|B t u] x]; try discriminate; unfold cdim in *; cbn [fst dim] in *; pose proof (boundary_len B); unfold tower; cbn [fst snd boundary end_]; rewrite <- app_assoc, app_nth2 by lia; now replace (2 * k + 1 - length (boundary B)) with 1 by lia. }
  destruct a as [a b]. rewrite <- low. unfold cell_ty. destruct (_ <=? _); cbn [fst snd subst_ty subst_tm end_]; rewrite a, b; (split; [|reflexivity]); rewrite low; symmetry; apply surjective_pairing.
Qed.
Lemma cell_retype B B' t u u' : same_cell (B, u) (B', u') -> typed_cell (B, t) -> same_cell (B, t) (B', t).
Proof.
  intros r. remember (B, u) as c eqn:ec. remember (B', u') as d eqn:ed. revert B u ec. induction r as [c h|c [B1 u1] e h a b r IH]; intros B u -> tb; [injection ed as <- <-; now constructor|].
  cbn [fst snd] in *. apply cell_next with (B1, t); auto using same_tm. apply (IH ed B1 u1 eq_refl). destruct (proj1 (cell_typed _ _ r)) as [[b1] _], tb as [_ [y]]. split; constructor; cbn [fst snd] in *; [exact b1|now apply sf_convert with B].
Qed.
Lemma level_target X B t u u' x : same_cell (B, u) (B, u') -> typed_cell (B, t) -> typed_cell (level X B t u, x) -> same_cell (level X B t u, x) (level X B t u', x).
Proof.
  intros r tt h. pose proof (cell_terms _ _ r) as chain. cbn [fst snd] in chain. clear r. induction chain as [u _|u v w tu st rest IH]; [now constructor|].
  destruct (approx_typed K T P comparable G B v w rest) as [[tv] _]. destruct h as [[l] [y]]. cbn [fst snd] in l, y. assert (st' : step_ty (level X B t u) (level X B t v)) by (destruct X; constructor; auto using same_tm; apply step_refl; auto).
  assert (l' : sf_ty G (level X B t v)) by (destruct X; inversion l; subst; now constructor).
  assert (h' : typed_cell (level X B t v, x)) by (split; constructor; cbn [fst snd]; [exact l'|now apply sf_convert with (level X B t u)]). apply cell_next with (level X B t v, x); [split; constructor; assumption|exact st'|apply same_tm|now apply IH].
Qed.
(* Two cells with related ends, and terms one step apart *)
Lemma from_ends m c d : sorted m (fst c) = true -> sorted m (fst d) = true -> cdim c = cdim d -> typed_cell c -> typed_cell d -> (0 < cdim c -> forall l, same_cell (end_ l c) (end_ l d)) -> step_tm (snd c) (snd d) -> same_cell c d.
Proof.
  intros sc sd dims tc td ends st. destruct c as [A x], d as [A' y]. unfold cdim in *. cbn [fst snd] in *.
  assert (shapes : A = star /\ A' = star \/ exists X B t u B' t' u', A = level X B t u /\ A' = level X B' t' u').
  { destruct (sorted_cases m A sc) as [->|(B & t & u & sh & _)]; destruct (sorted_cases m A' sd) as [->|(B' & t' & u' & sh' & _)]; [now left|destruct sh' as [-> | ->]; discriminate|destruct sh as [-> | ->]; discriminate|].
    right. exists (negb (m <=? S (dim B))), B, t, u, B', t', u'. destruct (sorted_level m B t u A sh sc) as [e _], (sorted_level m B' t' u' A' sh' sd) as [e' _]. assert (e0 : dim B = dim B') by (destruct sh as [-> | ->], sh' as [-> | ->]; cbn [dim] in dims; lia).
    rewrite <- e0 in e'. unfold cell_ty, level in *. destruct (m <=? S (dim B)); now split. }
  destruct shapes as [[-> ->]|(X & B & t & u & B' & t' & u' & -> & ->)]; [apply cell_step; auto; constructor|].
  assert (pos : 0 < dim (level X B t u)) by (destruct X; cbn; lia). pose proof (ends pos false) as low. pose proof (ends pos true) as high. pose proof (end_typed true _ tc) as tu. pose proof (end_typed false _ td) as tt'.
  assert (e1 : end_ false (level X B t u, x) = (B, t) /\ end_ true (level X B t u, x) = (B, u) /\ end_ false (level X B' t' u', y) = (B', t') /\ end_ true (level X B' t' u', y) = (B', u')) by (destruct X; repeat split).
  destruct e1 as (e1 & e2 & e3 & e4). rewrite e1, e3 in low. rewrite e2, e4 in high. rewrite e2 in tu. rewrite e3 in tt'.
  pose proof (level_same X B t B' t' u x low tc) as one_. pose proof (proj2 (cell_typed _ _ one_)) as t1.
  assert (mid : same_cell (B', u) (B', u')) by (apply (cell_trans _ (B, u)); [apply cell_sym; exact (cell_retype _ _ _ _ _ low tu)|exact high]).
  pose proof (level_target X B' t' u u' x mid tt' t1) as two. pose proof (proj2 (cell_typed _ _ two)) as t2.
  apply (cell_trans _ _ _ one_), (cell_trans _ _ _ two). apply cell_step; auto. apply step_refl; auto.
Qed.

(* ** Sorts of composites *)
Lemma sort_of m (A : Ty K) : sorted m A = true -> 1 <= m <= S (dim A) -> sort A = m.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; cbn [sorted sort dim]; try discriminate; intros h b; [lia|..]; apply andb_true_iff in h as [h srt].
  - apply Nat.ltb_lt in h. lia.
  - apply Nat.leb_le in h. destruct (has_arrows B) eqn:a; [|apply IH; [exact srt|lia]]. destruct (Nat.eq_dec m (S (dim B))) as [->|ne]; [reflexivity|]. exfalso.
    destruct B as [|C v w [|gg]|C v w]; cbn [sorted dim has_arrows] in *; try discriminate; [lia|]. apply andb_true_iff in srt as [srt _]. apply Nat.ltb_lt in srt. lia.
Qed.
Lemma sorted_same m m' (A : Ty K) : (forall j, 1 <= j <= dim A -> (m <=? j) = (m' <=? j)) -> sorted m A = sorted m' A.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; cbn [sorted dim]; auto; intros same; rewrite IH by (intros; apply same; lia); f_equal; [|apply same; lia].
  pose proof (same (S (dim B)) ltac:(lia)) as e. rewrite !Nat.ltb_antisym. now rewrite e.
Qed.
Lemma low_sort m n j : j <= n -> (Nat.min m (S n) <=? j) = (m <=? j).
Proof. intros le. destruct (Nat.leb_spec (Nat.min m (S n)) j), (Nat.leb_spec m j); auto; lia. Qed.
Lemma sorted_min m n (A : Ty K) : dim A <= n -> sorted (Nat.min m (S n)) A = sorted m A.
Proof. intros le. apply sorted_same. intros j b. apply low_sort. lia. Qed.
Section Levels.
Context (m m' : nat).
Lemma globe_levels name n : (forall j, 1 <= j <= n -> (m <=? j) = (m' <=? j)) -> globe (K := K) m name n = globe m' name n.
Proof. induction n as [|n IH]; [reflexivity|]. intros same. cbn [globe]. unfold cell_ty. rewrite IH by (intros; apply same; lia). now rewrite same by lia. Qed.
Lemma glued_levels k p q : k <= q -> (forall j, 1 <= j <= Nat.max p q -> (m <=? j) = (m' <=? j)) -> glued (K := K) m k p q = glued m' k p q.
Proof.
  intros le same. unfold glued. assert (all : forall n, k + n <= q -> glued_from (K := K) m k p n = glued_from m' k p n).
  { induction n as [|n IH]; intros b; cbn [glued_from].
    - clear b. assert (d : forall n, n <= p -> disk (K := K) m n = disk m' n) by (induction n as [|n IH]; intros b; [reflexivity|]; cbn [disk]; rewrite IH, !globe_levels by (intros; try apply same; lia); reflexivity). now apply d.
    - rewrite IH, !globe_levels by (intros; try apply same; lia). reflexivity. }
  apply all. lia.
Qed.
Lemma head_levels k p q A s : k < p -> k < q -> (forall j, 1 <= j <= Nat.max p q -> (m <=? j) = (m' <=? j)) -> head rule m k p q A s = head rule m' k p q A s.
Proof. intros lt lt' same. unfold head. rewrite (glued_levels k p q) by (auto; lia). now rewrite same by lia. Qed.
Lemma composite_levels fuel k p q : k < p -> k < q -> p + q <= fuel -> (forall j, 1 <= j <= Nat.max p q -> (m <=? j) = (m' <=? j)) -> composite_type rule m fuel k p q = composite_type rule m' fuel k p q.
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q lt lt' enough same; [reflexivity|]. cbn [composite_type]. destruct ((p =? S k) && (q =? S k)) eqn:e.
  - unfold cell_ty. rewrite globe_levels by (intros; apply same; lia). now rewrite same by lia.
  - assert (low : k < W.first_face p q /\ k < W.second_face p q /\ W.first_face p q + W.second_face p q <= fuel /\ Nat.max (W.first_face p q) (W.second_face p q) <= Nat.max p q).
    { apply andb_false_iff in e. rewrite !Nat.eqb_neq in e. unfold W.first_face, W.second_face. destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia. }
    destruct low as (l1 & l2 & l3 & l4). cbv zeta. unfold cell_ty. rewrite IH, !head_levels by (auto; intros; apply same; lia). now rewrite same by lia.
Qed.
Lemma join_levels k (c d : cell) : k < cdim c -> k < cdim d -> (forall j, 1 <= j <= Nat.max (cdim c) (cdim d) -> (m <=? j) = (m' <=? j)) -> join_at m k c d = join_at m' k c d.
Proof. intros lt lt' same. unfold join_at, composite, glued_type. cbv zeta. now rewrite composite_levels, head_levels by auto. Qed.
End Levels.
Lemma cell_ty_sorted m (B : Ty K) t u : sorted m B = true -> sorted m (cell_ty m (S (dim B)) B t u) = true.
Proof. intros h. unfold cell_ty. destruct (Nat.leb_spec m (S (dim B))) as [le|gt]; cbn [sorted]; rewrite h, andb_true_r; [now apply Nat.leb_le|now apply Nat.ltb_lt]. Qed.
Lemma sorted_subst m (A : Ty K) s : sorted m (subst_ty A s) = sorted m A.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn [subst_ty sorted]; auto; now rewrite IH, dim_subst. Qed.
Lemma globe_dim m f n : dim (globe (K := K) m f n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [globe]. unfold cell_ty. destruct (m <=? S n); cbn [dim]; now rewrite IH. Qed.
Lemma globe_sorted m f n : sorted m (globe (K := K) m f n) = true.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [globe]. pose proof (cell_ty_sorted m _ (var (f (2 * n))) (var (f (2 * n + 1))) IH) as h. now rewrite globe_dim in h. Qed.
Lemma composite_sorted m fuel k p q : k < p -> k < q -> p + q <= fuel -> sorted m (composite_type rule m fuel k p q) = true /\ dim (composite_type rule m fuel k p q) = Nat.max p q.
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q lt lt' enough; [lia|]. cbn [composite_type]. destruct ((p =? S k) && (q =? S k)) eqn:e.
  - apply andb_true_iff in e as [e1 e2]. apply Nat.eqb_eq in e1, e2. subst. pose proof (cell_ty_sorted m _ (var (2 * k)) (var (right k (S k) (2 * k + 1))) (globe_sorted m id k)) as h. rewrite globe_dim in h. split; [exact h|]. unfold cell_ty. destruct (_ <=? _); cbn [dim]; rewrite globe_dim; lia.
  - assert (low : k < W.first_face p q /\ k < W.second_face p q /\ W.first_face p q + W.second_face p q <= fuel /\ S (Nat.max (W.first_face p q) (W.second_face p q)) = Nat.max p q).
    { apply andb_false_iff in e. rewrite !Nat.eqb_neq in e. unfold W.first_face, W.second_face. destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia. }
    destruct low as (l1 & l2 & l3 & l4). destruct (IH _ _ l1 l2 l3) as [a b]. cbv zeta. set (A := composite_type rule m fuel k _ _) in *.
    assert (b' : dim (subst_ty A (SortedWords.face_sub k p q 0)) = Nat.max (W.first_face p q) (W.second_face p q)) by exact (eq_trans (dim_subst _ _) b).
    rewrite <- l4, <- b'. split; [apply cell_ty_sorted; now rewrite sorted_subst|]. unfold cell_ty. now destruct (_ <=? _).
Qed.
Lemma join_at_sorted m k (c d : cell) : k < cdim c -> k < cdim d -> sorted m (fst (join_at m k c d)) = true /\ cdim (join_at m k c d) = Nat.max (cdim c) (cdim d).
Proof. intros lt lt'. destruct (composite_sorted m (cdim c + cdim d) k (cdim c) (cdim d) lt lt' (le_n _)) as [a b]. split; [unfold join_at; cbv zeta; cbn [fst]; now rewrite sorted_subst|exact (eq_trans (dim_subst _ _) b)]. Qed.

(* ** The unit laws at any cell, from the generic one *)
Lemma tower_source k (c : cell) i z : k <= cdim c -> i <= 2 * k -> nth i (tower (source k c)) z = nth i (tower c) z.
Proof.
  destruct c as [A x]. unfold cdim, source. cbn [fst]. revert x. induction A as [|B IH t u g|B IH t u]; intros x lt small; cbn [dim] in *.
  1: rewrite face_here by (unfold cdim; cbn; lia); reflexivity.
  all: destruct (Nat.eq_dec k (S (dim B))) as [->|ne]; [rewrite face_here by (unfold cdim; cbn; lia); reflexivity|]; rewrite face_step by (unfold cdim; cbn; lia); cbn [end_ fst]; rewrite IH by lia.
  all: first [rewrite (proj1 (tower_gap (arrg B t u g) B t u x g eq_refl))|rewrite (proj1 (tower_more (eqv B t u) B t u x (or_intror eq_refl)))].
  all: pose proof (tower_len (B, t)) as size; unfold cdim in size; cbn [fst] in size; now rewrite app_nth1 by lia.
Qed.
Lemma tower_subst (c : cell) s : tower (subst_cell c s) = map (fun t => subst_tm t s) (tower c).
Proof. unfold tower, subst_cell. cbn [fst snd]. now rewrite map_app, <- boundary_subst. Qed.
Lemma subst_dim (c : cell) s : cdim (subst_cell c s) = cdim c. Proof. apply dim_subst. Qed.
Lemma end_subst l (c : cell) s : end_ l (subst_cell c s) = subst_cell (end_ l c) s.
Proof. destruct c as [[|B t u|B t u] x], l; reflexivity. Qed.
Lemma face_subst l k (c : cell) s : face l k (subst_cell c s) = subst_cell (face l k c) s.
Proof. unfold face. rewrite subst_dim. induction (cdim c - k) as [|n IH]; [reflexivity|]. change (end_ l (Nat.iter n (end_ l) (subst_cell c s)) = subst_cell (end_ l (Nat.iter n (end_ l) c)) s). now rewrite IH, end_subst. Qed.
Lemma join_subst m k (c d : cell) s : snd (join_at m k (subst_cell c s) (subst_cell d s)) = subst_tm (snd (join_at m k c d)) s.
Proof.
  unfold join_at. cbv zeta. cbn [snd]. unfold composite. rewrite head_at, !subst_dim, !tower_subst. f_equal. unfold glue_sub. now rewrite of_list_compose, map_app, skipn_map.
Qed.
Lemma disk_there m n j : j <= n -> lookup (disk (K := K) m n) (2 * j) = Some (globe m id j) /\ (j < n -> lookup (disk (K := K) m n) (2 * j + 1) = Some (globe m id j)).
Proof.
  induction n as [|n IH]; intros le; [replace j with 0 by lia; split; [reflexivity|lia]|]. destruct (Nat.eq_dec j (S n)) as [->|ne]; [split; [apply generic_there|lia]|]. destruct (IH ltac:(lia)) as [a b].
  cbn [disk lookup len]. rewrite disk_len. rewrite (proj2 (Nat.eqb_neq (2 * j) (S (2 * n + 1)))), (proj2 (Nat.eqb_neq (2 * j) (2 * n + 1))) by lia. split; [exact a|]. intros _.
  rewrite (proj2 (Nat.eqb_neq (2 * j + 1) (S (2 * n + 1)))) by lia. destruct (Nat.eqb_spec (2 * j + 1) (2 * n + 1)) as [e|e]; [now replace j with n by lia|]. apply b. lia.
Qed.
Lemma generic_face l m n k : k <= n -> face l k (generic_cell m n) = (globe m id k, var (if l then (if k <? n then 2 * k + 1 else 2 * n) else 2 * k)).
Proof.
  intros le. assert (dn : forall n i, cdim (globe (K := K) m id n, var i) = n) by (intros; unfold cdim; apply globe_dim). unfold generic_cell.
  assert (all : forall j i, k <= j -> face l k (globe (K := K) m id j, var i) = (globe m id k, var (if k <? j then (if l then 2 * k + 1 else 2 * k) else i))).
  { induction j as [|j IH]; intros i h; [rewrite face_here by (rewrite dn; lia); now replace k with 0 by lia|]. destruct (Nat.eq_dec k (S j)) as [->|ne]; [rewrite face_here by (rewrite dn; lia); now rewrite Nat.ltb_irrefl|].
    rewrite face_step by (rewrite dn; lia). rewrite (proj2 (Nat.ltb_lt k (S j))) by lia. assert (e : end_ l (globe (K := K) m id (S j), var i) = (globe m id j, var (if l then 2 * j + 1 else 2 * j))) by (cbn [globe]; unfold cell_ty; destruct (_ <=? _), l; reflexivity).
    rewrite e, IH by lia. destruct (Nat.ltb_spec k j); [reflexivity|]. replace k with j by lia. reflexivity. }
  rewrite all by exact le. destruct (Nat.ltb_spec k n), l; try reflexivity. now replace k with n by lia.
Qed.
Section UnitLaw.
Hypothesis word_clause : forall D c d s, inhabited (SurfaceTheory.sf_ctx K T P comparable D) -> low_ctx D = true -> word_eq rule D (fun c => inhabited (SurfaceTheory.sf_tm K T P comparable D (snd c) (fst c))) c d -> sub_len s = len D -> P (subst_tm (snd c) s) (subst_tm (snd d) s).
Context (l : bool) (m k : nat) (u : bool).
Definition with_unit (c : cell) : cell := let e := unit_ rule u (face l k c) in if l then join_at m k c e else join_at m k e c.
Lemma unit_law c : sorted m (fst c) = true -> k < cdim c -> 1 <= m <= S (cdim c) -> (if u then S (S k) <= m else m <= S k) -> step_tm (snd (with_unit c)) (snd c).
Proof.
  intros srt lt bd su. set (n := cdim c) in *. set (c0 := generic_cell m n). set (s := of_list (tower c) sub_empty). set (f := face l k c0). set (e := unit_ rule u f).
  assert (at_c : subst_cell c0 s = c) by (apply cell_at; exact srt). assert (d0 : cdim c0 = n) by apply globe_dim.
  assert (ef : f = (globe m id k, var (if l then 2 * k + 1 else 2 * k))) by (unfold f, c0; rewrite generic_face by lia; now rewrite (proj2 (Nat.ltb_lt _ _) lt)).
  assert (df : cdim f = k) by (rewrite ef; apply globe_dim). pose proof (disk_ok m n ltac:(lia)) as wD. destruct (generic_ok m n ltac:(lia)) as [c1 c2].
  assert (lf : lookup (disk m n) (if l then 2 * k + 1 else 2 * k) = Some (globe m id k)) by (destruct (disk_there m n k ltac:(lia)) as [a b]; destruct l; auto).
  assert (f2 : ok_tm K T (disk m n) (snd f) (fst f)) by (rewrite ef; now constructor). assert (f1 : ok_ty K T (disk m n) (fst f)) by exact (typed_type K T _ _ _ wD f2).
  assert (sf : sorted m (fst f) = true) by (rewrite ef; apply globe_sorted).
  assert (all : u = true -> all_arrows (fst f) = true) by (intros ->; rewrite ef; apply globe_all; lia).
  assert (e2 : ok_tm K T (disk m n) (snd e) (fst e)).
  { unfold e. destruct u; cbn [unit_]; [apply (one_ok T T_pasting T_coherence T_operation); auto; rewrite ef; apply globe_arrows; lia|]. apply (InductionEvery.refl_ok rule T rows name_refl); auto; exact (sorted_last _ _ sf). }
  assert (e1 : ok_ty K T (disk m n) (fst e)) by exact (typed_type K T _ _ _ wD e2).
  assert (te : fst e = (if u then arr_last else eqv) (fst f) (snd f) (snd f)) by (unfold e; destruct u; cbn [unit_]; [now apply one_type, all|reflexivity]).
  assert (de : cdim e = S k) by (unfold cdim in *; rewrite te; destruct u; cbn [dim]; lia).
  assert (se : sorted m (fst e) = true) by (rewrite te; unfold cdim in df; destruct u; cbn [sorted]; rewrite sf, df, andb_true_r; [apply Nat.ltb_lt|apply Nat.leb_le]; lia).
  assert (ends_e : forall l', face l' k e = f).
  { intros l'. rewrite face_step by lia. unfold e. rewrite end_unit; [apply face_here; lia|]. destruct u; [left; now apply all|now right]. }
  assert (sc : sorted m (fst c0) = true) by apply globe_sorted.
  assert (sort_c : sort (fst c0) = m) by (apply sort_of; [exact sc|unfold cdim in d0; lia]). assert (sort_e : n = S k -> sort (fst e) = m) by (intros h; apply sort_of; [exact se|unfold cdim in de; lia]).
  assert (wc : word rule (disk m n) c0) by (apply word_variable, generic_there). assert (we : word rule (disk m n) e) by (apply word_unit; rewrite ef; now apply word_variable).
  assert (typ : forall x : cell, ok_tm K T (disk m n) (snd x) (fst x) -> inhabited (SurfaceTheory.sf_tm K T P comparable (disk m n) (snd x) (fst x))) by (intros x h; constructor; now apply T_tm).
  assert (len_ : sub_len s = len (disk (K := K) m n)) by (unfold s; rewrite of_list_len, tower_len, disk_len; cbn [sub_len]; fold n; lia).
  assert (move : subst_cell e s = unit_ rule u (face l k c)).
  { rewrite <- at_c at 1. rewrite face_subst. fold f. unfold e. destruct u; cbn [unit_]; [symmetry; now apply one_cell, all|symmetry; apply refl_cell_at, low_lists, last_low, (sorted_last m); assumption]. }
  apply step_clause. unfold with_unit. cbv zeta. rewrite <- move. destruct l.
  - assert (j : join rule k c0 e = join_at m k c0 e). { unfold join, join_at. cbv zeta. rewrite d0, de. rewrite (proj2 (Nat.ltb_ge _ _)) by lia. now rewrite sort_c. }
    assert (js : join_sort c0 e = m) by (unfold join_sort; rewrite d0, de, (proj2 (Nat.ltb_ge _ _)) by lia; exact sort_c).
    assert (cd : SortedWords.composable k c0 e) by (repeat split; lia).
    pose proof (word_clause (disk m n) (join rule k c0 e) c0 s) as h. rewrite j in h. rewrite <- join_subst, at_c in h. replace (subst_tm (snd c0) s) with (snd c) in h by (rewrite <- at_c at 1; reflexivity). apply h; [constructor; now apply T_ctx|apply last_ctx_low, disk_last| |exact len_]. clear h. rewrite <- j.
    apply eq_law; [now apply word_join|exact wc| |now apply typ|unfold e, f; apply law_unit_right; exact cd].
    apply typ. apply (join_typed rule T rows plain name_refl T_pasting T_coherence T_operation); auto; rewrite ?js; auto.
    intros i z small. rewrite <- tower_target by lia. unfold target. fold f. rewrite <- (ends_e false). symmetry. apply tower_source; lia.
  - assert (js : join_sort e c0 = m) by (unfold join_sort; rewrite d0, de; destruct (Nat.ltb_spec (S k) n); [exact sort_c|apply sort_e; lia]).
    assert (j : join rule k e c0 = join_at m k e c0) by (unfold join, join_at; cbv zeta; fold (join_sort e c0); now rewrite js).
    assert (cd : SortedWords.composable k e c0) by (repeat split; lia).
    pose proof (word_clause (disk m n) (join rule k e c0) c0 s) as h. rewrite j in h. rewrite <- join_subst, at_c in h. replace (subst_tm (snd c0) s) with (snd c) in h by (rewrite <- at_c at 1; reflexivity). apply h; [constructor; now apply T_ctx|apply last_ctx_low, disk_last| |exact len_]. clear h. rewrite <- j.
    apply eq_law; [now apply word_join|exact wc| |now apply typ|unfold e, f; apply law_unit_left; exact cd].
    apply typ. apply (join_typed rule T rows plain name_refl T_pasting T_coherence T_operation); auto; rewrite ?js; auto.
    intros i z small. rewrite <- tower_target by lia. unfold target. rewrite ends_e. unfold f. symmetry. apply tower_source; lia.
Qed.
End UnitLaw.

(* ** Words of one sort with one normal form are equal *)
Section Words.
(* The clause of T_≈ for words: a pair of words over D, related by the laws through typed words, at any arguments *)
Hypothesis word_clause : forall D c d s, inhabited (SurfaceTheory.sf_ctx K T P comparable D) -> low_ctx D = true -> word_eq rule D (fun c => inhabited (SurfaceTheory.sf_tm K T P comparable D (snd c) (fst c))) c d -> sub_len s = len D -> P (subst_tm (snd c) s) (subst_tm (snd d) s).
Hypothesis G_ok : inhabited (SurfaceTheory.sf_ctx K T P comparable G).
(* refl and |·| are read in the first and last gaps (Core/SurfaceClauses.v, clause_sorted) *)
Hypothesis G_low : low_ctx G = true.
Context {Atom : Type} (at_ : Atom -> cell) (asort : Atom -> nat) (aface : bool -> Atom -> TS.word (Atom := Atom)).
Definition adim x := cdim (at_ x).
Hypothesis at_word : forall x, word rule G (at_ x).
Hypothesis at_typed : forall x, typed_cell (at_ x).
Hypothesis at_sorted : forall x, sorted (asort x) (fst (at_ x)) = true.
Hypothesis asort_bounds : forall x, 1 <= asort x <= S (adim x).
Local Abbreviation wdim := (TS.wdim adim). Local Abbreviation wsorted := (TS.sorted adim asort). Local Abbreviation typed := (TS.typed adim asort aface).
Local Abbreviation eface := (TS.eface aface). Local Abbreviation nf w := (NF.nf adim (TS.erase w)). Local Abbreviation etyped := (NS.typed adim eface).
Hypothesis aface_sorted : forall l x, 1 <= adim x -> wsorted (Nat.min (asort x) (adim x)) (aface l x).
Hypothesis eface_dim : forall l x, NF.edim adim (eface l x) = pred (adim x).
Hypothesis eface_typed : forall l x, 1 <= adim x -> etyped (eface l x).
Hypothesis eface_globular : forall l x, 2 <= adim x -> NF.nf adim (NF.face adim eface l (eface true x)) = NF.nf adim (NF.face adim eface l (eface false x)).
Fixpoint read (w : TS.word (Atom := Atom)) : cell := match w with
  | TS.WLeaf x => at_ x | TS.WOne e => one (read e) | TS.WRefl e => refl_cell rule (read e) | TS.WBar e => bar rule (read e)
  | TS.WComp a b => join rule (pred (Nat.min (cdim (read a)) (cdim (read b)))) (read a) (read b) end.
Hypothesis at_faces : forall l x, 1 <= adim x -> same_cell (end_ l (at_ x)) (read (aface l x)).
Definition good m w : Prop := typed_cell (read w) /\ sorted m (fst (read w)) = true.
Lemma read_last w : last_gaps (fst (read w)) = true.
Proof.
  induction w as [x|w IH|w IH|a IHa b IHb|w IH]; cbn [read].
  - exact (sorted_last _ _ (at_sorted x)).
  - exact (unit_last rule true _ IH).
  - exact (unit_last rule false _ IH).
  - apply join_last.
  - now rewrite bar_last.
Qed.
Definition ends_right m w : Prop := 1 <= wdim w -> forall l v, typed (Nat.min m (wdim w)) v -> nf v = NF.nf adim (NF.face adim eface l (TS.erase w)) -> same_cell (end_ l (read w)) (read v).

Lemma bar_dim (c : cell) : cdim (bar rule c) = cdim c. Proof. now destruct c as [[| |] x]. Qed.
Lemma read_dim w : NS.composites adim (TS.erase w) -> cdim (read w) = wdim w.
Proof.
  unfold TS.wdim. induction w as [x|w IH|w IH|a IHa b IHb|w IH]; cbn [TS.erase read NS.composites NF.edim]; intros cp.
  - reflexivity.
  - rewrite <- (IH cp). unfold one, cdim. cbv zeta. cbn [fst]. rewrite dim_subst. unfold W.unit_type. cbn [Dag.lift_ty dim]. f_equal. generalize (dim (fst (read w))). clear. induction n as [|n IH]; [reflexivity|]. cbn [W.globe Dag.lift_ty dim]. now rewrite IH.
  - rewrite <- (IH cp). reflexivity.
  - destruct cp as (ca & cb & pa & pb). specialize (IHa ca). specialize (IHb cb). rewrite (SortedForms.join_dim rule T rows plain name_refl) by lia. now rewrite IHa, IHb.
  - rewrite bar_dim. auto.
Qed.
Lemma typed_dim m w : typed m w -> cdim (read w) = wdim w.
Proof. intros [_ t]. apply read_dim. now apply (NS.typed_composites adim eface). Qed.
Lemma bounds m w : typed m w -> 1 <= m <= S (wdim w).
Proof. intros [s _]. apply (TS.sortable_bounds adim asort asort_bounds). now apply TS.sorted_sortable. Qed.
(* A typed word with a given erasure *)
Lemma lift_word m e : TS.sortable adim asort m e -> etyped e -> exists v, typed m v /\ TS.erase v = e.
Proof. intros s t. exists (TS.reify adim asort m e). split; [now apply TS.reify_typed|apply TS.erase_reify]. Qed.
Lemma face_word m w l : typed m w -> 1 <= wdim w -> exists v, typed (Nat.min m (wdim w)) v /\ TS.erase v = NF.face adim eface l (TS.erase w).
Proof.
  intros [s t] pos. apply lift_word; [|now apply (NS.faces_of_typed adim eface eface_dim eface_typed eface_globular)].
  apply (TS.face_sortable adim asort asort_bounds aface aface_sorted eface_dim); auto. now apply TS.sorted_sortable.
Qed.
Lemma read_join m a b : typed m (TS.WComp a b) -> good (Nat.min m (S (wdim a))) a -> good (Nat.min m (S (wdim b))) b ->
  let k := pred (Nat.min (wdim a) (wdim b)) in read (TS.WComp a b) = join_at m k (read a) (read b) /\ SortedWords.composable k (read a) (read b) /\ sorted m (fst (read a)) = true /\ sorted m (fst (read b)) = true.
Proof.
  intros [s t] [_ sa] [_ sb]. cbn [TS.sorted] in s. destruct s as (le & wa & wb). cbn [TS.erase NS.typed] in t. destruct t as (ta & tb & pa & pb & _).
  pose proof (typed_dim _ _ (conj wa ta)) as da. pose proof (typed_dim _ _ (conj wb tb)) as db. pose proof (bounds _ _ (conj wa ta)) as ba. pose proof (bounds _ _ (conj wb tb)) as bb. cbv zeta.
  fold (wdim a) in pa. fold (wdim b) in pb. rewrite sorted_min in sa by (unfold cdim in da; lia). rewrite sorted_min in sb by (unfold cdim in db; lia).
  split; [|split; [unfold SortedWords.composable; lia|now split]]. cbn [read]. rewrite da, db. unfold join, join_at. cbv zeta. rewrite da, db.
  assert (e : (if wdim a <? wdim b then sort (fst (read b)) else sort (fst (read a))) = m); [|now rewrite e].
  destruct (Nat.ltb_spec (wdim a) (wdim b)); apply sort_of; auto; unfold cdim in da, db; lia.
Qed.
Lemma all_sorted (c : cell) : sorted (S (cdim c)) (fst c) = true -> all_arrows (fst c) = true.
Proof.
  destruct c as [A x]. unfold cdim. cbn [fst]. intros h. assert (all : forall n (A : Ty K), dim A < n -> sorted n A = true -> all_arrows A = true); [|apply (all (S (dim A))); [apply Nat.lt_succ_diag_r|exact h]].
  clear. intros n A. induction A as [|B IH t u [|g]|B IH t u]; cbn [dim sorted all_arrows]; auto; try discriminate; intros lt h; apply andb_true_iff in h as [a b]; [apply IH; [lia|exact b]|apply Nat.leb_le in a; lia].
Qed.
Lemma one_good e : typed (S (wdim e)) e -> good (S (wdim e)) e -> good (S (S (wdim e))) (TS.WOne e) /\ all_arrows (fst (read e)) = true.
Proof.
  intros t [g srt]. pose proof (typed_dim _ _ t) as d. assert (all : all_arrows (fst (read e)) = true) by (apply all_sorted; now rewrite d). split; [|exact all].
  split; cbn [read]; [now apply one_typed|]. rewrite one_type by exact all. cbn [sorted]. rewrite andb_true_iff. split; [apply Nat.ltb_lt; unfold cdim in d; lia|]. apply sorted_more; [exact all|unfold cdim in d; lia].
Qed.
Lemma refl_good m e : typed m e -> good m e -> good m (TS.WRefl e).
Proof.
  intros t [g srt]. pose proof (typed_dim _ _ t) as d. pose proof (bounds _ _ t). split; cbn [read].
  - apply (proj1 (cell_typed _ _ (refl_same m (read e) (read e) ltac:(lia) srt (cell_refl _ g)))).
  - cbn [refl_cell fst sorted]. rewrite srt, andb_true_r. apply Nat.leb_le. unfold cdim in d. lia.
Qed.
Lemma bar_good e : typed (wdim e) e -> good (wdim e) e -> good (S (wdim e)) (TS.WBar e).
Proof.
  intros t [g srt]. pose proof (typed_dim _ _ t) as d. pose proof (bounds _ _ t) as b. split; cbn [read].
  - apply (proj1 (cell_typed _ _ (bar_same (read e) (read e) ltac:(lia) ltac:(now rewrite d) (cell_refl _ g)))).
  - destruct (read e) as [A x]. unfold cdim in d. cbn [fst] in *. destruct A as [|B t0 u [|gg]|B t0 u]; cbn [bar fst sorted dim] in *; try discriminate; [lia| |].
    + apply andb_true_iff in srt as [a _]. apply Nat.ltb_lt in a. lia.
    + apply andb_true_iff in srt as [_ srt]. rewrite andb_true_iff. split; [apply Nat.ltb_lt; lia|]. rewrite <- srt, <- d. apply sorted_same. intros j h.
      destruct (Nat.leb_spec (S (S (dim B))) j), (Nat.leb_spec (S (dim B)) j); auto; lia.
Qed.

(* What is known below dimension d *)
Definition known d := (forall m w, wdim w < d -> typed m w -> good m w /\ ends_right m w) /\
  (forall m a b, wdim a < d -> typed m a -> typed m b -> nf a = nf b -> same_cell (read a) (read b)).
Section Step.
Context (d : nat) (below : known d).
Lemma iterated_ends w m l n : wdim w <= d -> typed m w -> good m w -> ends_right m w -> S n <= wdim w -> forall v, typed (Nat.min m (S (wdim w - S n))) v -> nf v = NF.nf adim (NF.faces adim eface l (S n) (TS.erase w)) ->
  same_cell (Nat.iter (S n) (end_ l) (read w)) (read v).
Proof.
  intros le t g er. induction n as [|n IH]; intros small v tv same.
  - apply er; [lia| |exact same]. now replace (S (wdim w - 1)) with (wdim w) in tv by lia.
  - pose proof t as [s te]. destruct (lift_word (Nat.min m (S (wdim w - S n))) (NF.faces adim eface l (S n) (TS.erase w))) as [v1 [t1 e1]].
    { apply (TS.faces_sortable adim asort asort_bounds aface aface_sorted eface_dim eface_typed eface_globular); [exact te|unfold TS.wdim in *; lia|now apply TS.sorted_sortable]. }
    { apply (TS.faces_ok adim aface eface_dim eface_typed eface_globular); [exact te|unfold TS.wdim in *; lia]. }
    specialize (IH ltac:(lia) v1 t1 ltac:(now rewrite e1)). change (Nat.iter (S (S n)) (end_ l) (read w)) with (end_ l (Nat.iter (S n) (end_ l) (read w))). apply (cell_trans _ (end_ l (read v1))); [now apply end_same|].
    assert (d1 : wdim v1 = wdim w - S n).
    { rewrite <- (typed_dim _ _ t1), <- (cell_dim _ _ IH), <- (typed_dim _ _ t). clear. generalize (S n). intros k. generalize (read w). induction k as [|k IH]; intros c; [cbn; lia|]. rewrite Nat.iter_succ_r, IH. destruct c as [[| |] x]; unfold cdim; cbn; lia. }
    destruct (proj1 below _ v1 ltac:(lia) t1) as [_ er1]. apply er1; [lia| |].
    + rewrite d1. replace (Nat.min (Nat.min m (S (wdim w - S n))) (wdim w - S n)) with (Nat.min m (S (wdim w - S (S n)))) by lia. exact tv.
    + rewrite e1, same, NS.faces_last. reflexivity.
Qed.
Lemma words_meet m a b : typed m (TS.WComp a b) -> wdim a <= d -> wdim b <= d -> good (Nat.min m (S (wdim a))) a -> ends_right (Nat.min m (S (wdim a))) a -> good (Nat.min m (S (wdim b))) b -> ends_right (Nat.min m (S (wdim b))) b ->
  meets (pred (Nat.min (wdim a) (wdim b))) (read a) (read b).
Proof.
  intros [s t] la lb ga ea gb eb. cbn [TS.sorted] in s. destruct s as (le & wa & wb). cbn [TS.erase NS.typed] in t. destruct t as (ta & tb & pa & pb & fits). fold (wdim a) in pa. fold (wdim b) in pb. fold (wdim a) (wdim b) in fits.
  set (k := pred (Nat.min (wdim a) (wdim b))). set (na := wdim a - wdim b) in *. set (nb := wdim b - wdim a) in *.
  destruct (lift_word (Nat.min (Nat.min m (S (wdim a))) (S (wdim a - S na))) (NF.faces adim eface true (S na) (TS.erase a))) as [va [tva eva]].
  { apply (TS.faces_sortable adim asort asort_bounds aface aface_sorted eface_dim eface_typed eface_globular); [exact ta|unfold TS.wdim in *; lia|now apply TS.sorted_sortable]. }
  { apply (TS.faces_ok adim aface eface_dim eface_typed eface_globular); [exact ta|unfold TS.wdim in *; lia]. }
  pose proof (iterated_ends a _ true na la (conj wa ta) ga ea ltac:(lia) va tva ltac:(now rewrite eva)) as one_.
  assert (tvb : typed (Nat.min (Nat.min m (S (wdim b))) (S (wdim b - S nb))) va) by (replace (Nat.min (Nat.min m (S (wdim b))) (S (wdim b - S nb))) with (Nat.min (Nat.min m (S (wdim a))) (S (wdim a - S na))) by lia; exact tva).
  pose proof (iterated_ends b _ false nb lb (conj wb tb) gb eb ltac:(lia) va tvb ltac:(now rewrite eva, fits)) as two.
  unfold meets, target, source, face. rewrite (typed_dim _ _ (conj wa ta)), (typed_dim _ _ (conj wb tb)). replace (wdim a - k) with (S na) by lia. replace (wdim b - k) with (S nb) by lia. apply (cell_trans _ _ _ one_). now apply cell_sym.
Qed.
Lemma comp_ends m a b : typed m (TS.WComp a b) -> wdim a <= d -> wdim b <= d -> good (Nat.min m (S (wdim a))) a -> ends_right (Nat.min m (S (wdim a))) a -> good (Nat.min m (S (wdim b))) b -> ends_right (Nat.min m (S (wdim b))) b ->
  good m (TS.WComp a b) /\ ends_right m (TS.WComp a b).
Proof.
  intros t la lb ga ea gb eb. destruct (read_join m a b t ga gb) as (e & cd & sa & sb). cbv zeta in e, cd. pose proof (words_meet m a b t la lb ga ea gb eb) as fits. set (k := pred (Nat.min (wdim a) (wdim b))) in *.
  pose proof (bounds _ _ t) as bd. pose proof t as [s te]. cbn [TS.sorted] in s. destruct s as (le & wa & wb). cbn [TS.erase NS.typed] in te. destruct te as (ta & tb & pa & pb & same_). fold (wdim a) in pa. fold (wdim b) in pb. fold (wdim a) (wdim b) in same_.
  pose proof (typed_dim _ _ (conj wa ta)) as da. pose proof (typed_dim _ _ (conj wb tb)) as db. destruct cd as (lt & lt' & thin).
  assert (g : typed_cell (join_at m k (read a) (read b))) by (apply join_met; [lia|repeat split; auto|auto..]; [apply ga|apply gb]).
  split; [split; rewrite e; [exact g|now apply join_at_sorted]|]. intros pos l v tv nv. rewrite e. change (wdim (TS.WComp a b)) with (Nat.max (wdim a) (wdim b)) in tv, pos.
  destruct (Nat.lt_trichotomy (wdim a) (wdim b)) as [h|[h|h]].
  - rewrite end_join by (try lia; repeat split; auto). rewrite da, db, (proj2 (Nat.ltb_lt _ _) h). cbn [TS.erase] in nv. rewrite NS.face_right in nv by exact h.
    destruct (face_word _ b l (conj wb tb) pb) as [v' [tv' ev']]. pose proof (eb pb l v' tv' ltac:(now rewrite ev')) as end_b. pose proof (typed_dim _ _ tv') as dv. rewrite <- (cell_dim _ _ end_b) in dv.
    assert (dv' : wdim v' = pred (wdim b)) by (rewrite <- dv, <- db; destruct (read b) as [[| |] x]; reflexivity).
    assert (tw : typed (Nat.min m (wdim b)) (TS.WComp a v')).
    { split; [cbn [TS.sorted]; rewrite dv'; repeat split; [lia| |]|].
      - replace (Nat.min (Nat.min m (wdim b)) (S (wdim a))) with (Nat.min m (S (wdim a))) by lia. exact wa.
      - replace (Nat.min (Nat.min m (wdim b)) (S (pred (wdim b)))) with (Nat.min (Nat.min m (S (wdim b))) (wdim b)) by lia. exact (proj1 tv').
      - cbn [TS.erase]. rewrite ev', <- (NS.face_right adim eface l) by exact h. apply (NS.faces_of_typed adim eface eface_dim eface_typed eface_globular); [exact (proj2 t)|]. cbn [NF.edim]. unfold TS.wdim in *. lia. }
    destruct (proj1 below _ v' ltac:(lia) tv') as [gv' _]. destruct (read_join _ a v' tw) as (e' & _ & _ & sv').
    { replace (Nat.min (Nat.min m (wdim b)) (S (wdim a))) with (Nat.min m (S (wdim a))) by lia. exact ga. }
    { rewrite dv'. replace (Nat.min (Nat.min m (wdim b)) (S (pred (wdim b)))) with (Nat.min (Nat.min m (S (wdim b))) (wdim b)) by lia. exact gv'. }
    apply (cell_trans _ (read (TS.WComp a v'))).
    + rewrite e', dv'. replace (pred (Nat.min (wdim a) (pred (wdim b)))) with k by lia. assert (dr : cdim (read v') = pred (wdim b)) by (rewrite <- dv'; now apply (typed_dim _ _ tv')).
      rewrite <- (join_levels m (Nat.min m (wdim b))) by (rewrite ?dr, ?da; try lia; intros j h'; replace (wdim b) with (S (pred (wdim b))) by lia; symmetry; apply low_sort; lia).
      apply join_same; [lia|repeat split; rewrite ?dv, ?dv', ?da; lia|exact sa|now apply sorted_low| |constructor; apply ga|exact end_b].
      unfold meets, source in *. rewrite face_across by lia. exact fits.
    + apply (proj2 below (Nat.min m (wdim b))); [change (Nat.max (wdim a) (wdim v') < d); lia|exact tw|now replace (Nat.max (wdim a) (wdim b)) with (wdim b) in tv by lia|]. cbn [TS.erase]. rewrite ev'. now symmetry.
  - destruct (end_both m k (read a) (read b) sa lt ltac:(lia) ltac:(lia)) as [low high]. cbn [TS.erase] in nv. rewrite NS.face_same in nv by exact h. destruct l.
    + rewrite high. assert (mt : same_cell (end_ true (read a)) (end_ false (read b))).
      { unfold meets, target, source in fits. rewrite (face_step true k (read a)), (face_step false k (read b)) in fits by lia. rewrite (face_here true k), (face_here false k) in fits; [exact fits|destruct (read b) as [[| |] x]|destruct (read a) as [[| |] x]]; unfold cdim in *; cbn in *; lia. }
      assert (tb' : typed_cell (end_ true (read b))) by (apply end_typed, gb). assert (ta' : typed_cell (end_ false (read a))) by (apply end_typed, ga).
      apply (cell_trans _ (end_ true (read b))); [|apply eb; [exact pb| |exact nv]; replace (Nat.min (Nat.min m (S (wdim b))) (wdim b)) with (Nat.min m (Nat.max (wdim a) (wdim b))) by lia; exact tv].
      assert (types : fst (end_ true (read a)) = fst (end_ false (read a)) /\ fst (end_ true (read b)) = fst (end_ false (read b))) by (destruct (read a) as [[| |] x], (read b) as [[| |] y]; split; reflexivity). destruct types as [t1 t2].
      destruct (end_ true (read a)) as [A1 x1], (end_ false (read a)) as [A0 x0], (end_ true (read b)) as [B1 y1], (end_ false (read b)) as [B0 y0]. cbn [fst snd] in *. subst A1 B1. apply cell_sym. apply (cell_retype _ _ _ _ _ (cell_sym _ _ mt) tb').
    + rewrite low. apply ea; [exact pa| |exact nv]. replace (Nat.min (Nat.min m (S (wdim a))) (wdim a)) with (Nat.min m (Nat.max (wdim a) (wdim b))) by lia. exact tv.
  - rewrite end_join by (try lia; repeat split; auto). rewrite da, db, (proj2 (Nat.ltb_ge _ _)) by lia. cbn [TS.erase] in nv. rewrite NS.face_left in nv by exact h.
    destruct (face_word _ a l (conj wa ta) pa) as [v' [tv' ev']]. pose proof (ea pa l v' tv' ltac:(now rewrite ev')) as end_a. pose proof (typed_dim _ _ tv') as dv. rewrite <- (cell_dim _ _ end_a) in dv.
    assert (dv' : wdim v' = pred (wdim a)) by (rewrite <- dv, <- da; destruct (read a) as [[| |] x]; reflexivity).
    assert (tw : typed (Nat.min m (wdim a)) (TS.WComp v' b)).
    { split; [cbn [TS.sorted]; rewrite dv'; repeat split; [lia| |]|].
      - replace (Nat.min (Nat.min m (wdim a)) (S (pred (wdim a)))) with (Nat.min (Nat.min m (S (wdim a))) (wdim a)) by lia. exact (proj1 tv').
      - replace (Nat.min (Nat.min m (wdim a)) (S (wdim b))) with (Nat.min m (S (wdim b))) by lia. exact wb.
      - cbn [TS.erase]. rewrite ev', <- (NS.face_left adim eface l) by exact h. apply (NS.faces_of_typed adim eface eface_dim eface_typed eface_globular); [exact (proj2 t)|]. cbn [NF.edim]. unfold TS.wdim in *. lia. }
    destruct (proj1 below _ v' ltac:(lia) tv') as [gv' _]. destruct (read_join _ v' b tw) as (e' & _ & sv' & _).
    { rewrite dv'. replace (Nat.min (Nat.min m (wdim a)) (S (pred (wdim a)))) with (Nat.min (Nat.min m (S (wdim a))) (wdim a)) by lia. exact gv'. }
    { replace (Nat.min (Nat.min m (wdim a)) (S (wdim b))) with (Nat.min m (S (wdim b))) by lia. exact gb. }
    apply (cell_trans _ (read (TS.WComp v' b))).
    + rewrite e', dv'. replace (pred (Nat.min (pred (wdim a)) (wdim b))) with k by lia. assert (dr : cdim (read v') = pred (wdim a)) by (rewrite <- dv'; now apply (typed_dim _ _ tv')).
      rewrite <- (join_levels m (Nat.min m (wdim a))) by (rewrite ?dr, ?db; try lia; intros j h'; replace (wdim a) with (S (pred (wdim a))) by lia; symmetry; apply low_sort; lia).
      apply join_same; [lia|repeat split; rewrite ?dv, ?dv', ?db; lia|now apply sorted_low|exact sb| |exact end_a|constructor; apply gb].
      unfold meets, target in *. rewrite face_across by lia. exact fits.
    + apply (proj2 below (Nat.min m (wdim a))); [change (Nat.max (wdim v') (wdim b) < d); lia|exact tw|now replace (Nat.max (wdim a) (wdim b)) with (wdim a) in tv by lia|]. cbn [TS.erase]. rewrite ev'. now symmetry.
Qed.
Lemma every_word w : forall m, wdim w <= d -> typed m w -> good m w /\ ends_right m w.
Proof.
  induction w as [x|e IH|e IH|a IHa b IHb|e IH]; intros m le [s t]; cbn [TS.sorted] in s.
  - subst m. split; [split; [apply at_typed|apply at_sorted]|]. intros pos l v tv nv. change (wdim (TS.WLeaf x)) with (adim x) in *. apply (cell_trans _ (read (aface l x))); [now apply at_faces|].
    assert (ta : typed (Nat.min (asort x) (adim x)) (aface l x)) by (split; [now apply aface_sorted|now apply eface_typed]).
    assert (low : wdim (aface l x) < d) by (pose proof (eface_dim l x) as e; unfold TS.eface in e; unfold TS.wdim; lia). apply (proj2 below _ _ _ low ta tv). symmetry. exact nv.
  - destruct s as [-> s]. change (wdim (TS.WOne e)) with (S (wdim e)) in *. destruct (IH _ ltac:(lia) (conj s t)) as [g _]. destruct (one_good e (conj s t) g) as [g' all]. split; [exact g'|]. intros _ l v tv nv. change (wdim (TS.WOne e)) with (S (wdim e)) in tv. cbn [read].
    change (one (read e)) with (unit_ rule true (read e)). rewrite end_unit by now left. replace (Nat.min (S (S (wdim e))) (S (wdim e))) with (S (wdim e)) in tv by lia. apply (proj2 below _ e v ltac:(lia) (conj s t) tv). symmetry. exact nv.
  - change (wdim (TS.WRefl e)) with (S (wdim e)) in *. pose proof (bounds _ _ (conj s t)) as b. destruct (IH m ltac:(lia) (conj s t)) as [g _]. split; [now apply refl_good|]. intros _ l v tv nv. cbn [read].
    change (refl_cell rule (read e)) with (unit_ rule false (read e)). rewrite end_unit by now right. change (wdim (TS.WRefl e)) with (S (wdim e)) in tv. replace (Nat.min m (S (wdim e))) with m in tv by lia. apply (proj2 below _ e v ltac:(lia) (conj s t) tv). symmetry. exact nv.
  - pose proof t as (ta & tb & _). destruct s as (l & wa & wb). change (wdim (TS.WComp a b)) with (Nat.max (wdim a) (wdim b)) in *. destruct (IHa _ ltac:(lia) (conj wa ta)) as [ga ea], (IHb _ ltac:(lia) (conj wb tb)) as [gb eb]. apply comp_ends; auto; [|lia|lia]. split; [now repeat split|exact t].
  - destruct s as [-> s]. change (wdim (TS.WBar e)) with (wdim e) in *. destruct (IH _ le (conj s t)) as [g er]. split; [now apply (bar_good e (conj s t))|]. intros pos l v tv nv. change (wdim (TS.WBar e)) with (wdim e) in *. cbn [read]. rewrite end_bar. apply er; [exact pos| |exact nv].
    now replace (Nat.min (S (wdim e)) (wdim e)) with (Nat.min (wdim e) (wdim e)) in tv by lia.
Qed.
Lemma read_word w : forall m, wdim w <= d -> typed m w -> word rule G (read w).
Proof.
  induction w as [x|e IH|e IH|a IHa b IHb|e IH]; intros m le [s t]; cbn [TS.sorted] in s; cbn [read].
  - apply at_word.
  - destruct s as [-> s]. apply (word_unit rule G true). apply (IH (S (wdim e))); [change (S (wdim e) <= d) in le; lia|now split].
  - apply (word_unit rule G false). apply (IH m); [change (S (wdim e) <= d) in le; lia|now split].
  - pose proof t as (ta & tb & pa & pb & _). destruct s as (_ & wa & wb). change (Nat.max (wdim a) (wdim b) <= d) in le. fold (wdim a) in pa. fold (wdim b) in pb.
    apply word_join; [|eapply IHa; [lia|split; eassumption]|eapply IHb; [lia|split; eassumption]]. rewrite (typed_dim _ _ (conj wa ta)), (typed_dim _ _ (conj wb tb)). unfold SortedWords.composable. rewrite (typed_dim _ _ (conj wa ta)), (typed_dim _ _ (conj wb tb)). lia.
  - destruct s as [-> s]. change (wdim e <= d) in le. apply word_bar; [|now apply (IH (wdim e)); [|split]]. destruct (every_word e _ le (conj s t)) as [[_ srt] _]. pose proof (typed_dim _ _ (conj s t)) as de. pose proof (bounds _ _ (conj s t)) as b.
    destruct (read e) as [[|B t0 u [|gg]|B t0 u] x]; unfold cdim in de; cbn [fst dim sorted is_eqv] in *; try reflexivity; try discriminate; [lia|]. apply andb_true_iff in srt as [a _]. apply Nat.ltb_lt in a. lia.
Qed.
Lemma words_step m a b : wdim a <= d -> wdim b <= d -> typed m a -> typed m b -> SortedWords.law rule (read a) (read b) -> step_tm (snd (read a)) (snd (read b)).
Proof.
  intros la lb ta tb l. destruct (every_word a m la ta) as [[[_ [x]] _] _], (every_word b m lb tb) as [[[_ [y]] _] _]. apply step_clause.
  rewrite <- (proj1 (proj2 (subst_ids (len G))) (snd (read a))), <- (proj1 (proj2 (subst_ids (len G))) (snd (read b))). apply (word_clause G); [exact G_ok|exact G_low| |apply ids_len].
  apply eq_law; [exact (read_word a m la ta)|exact (read_word b m lb tb)|now constructor|now constructor|exact l].
Qed.
Lemma comp_parts m a b : typed m (TS.WComp a b) -> let k := pred (Nat.min (wdim a) (wdim b)) in exists ma mb, typed ma a /\ typed mb b /\ 1 <= wdim a /\ 1 <= wdim b /\
  cdim (read a) = wdim a /\ cdim (read b) = wdim b /\ read (TS.WComp a b) = join rule k (read a) (read b) /\ SortedWords.composable k (read a) (read b) /\ cdim (join rule k (read a) (read b)) = Nat.max (wdim a) (wdim b).
Proof.
  intros t. pose proof t as [s te]. cbn [TS.sorted] in s. destruct s as (le & wa & wb). pose proof te as (ta & tb & pa & pb & _). fold (wdim a) in pa. fold (wdim b) in pb. cbv zeta. eexists _, _.
  split; [exact (conj wa ta)|]. split; [exact (conj wb tb)|]. pose proof (typed_dim _ _ (conj wa ta)) as da. pose proof (typed_dim _ _ (conj wb tb)) as db. pose proof (typed_dim _ _ t) as dc. change (wdim (TS.WComp a b)) with (Nat.max (wdim a) (wdim b)) in dc.
  cbn [read] in *. rewrite da, db in *. repeat split; auto; unfold SortedWords.composable; lia.
Qed.
Lemma unit_read u e : read (TS.unit_ u e) = unit_ rule u (read e). Proof. now destruct u. Qed.
Lemma unit_wdim u (e : TS.word (Atom := Atom)) : wdim (TS.unit_ u e) = S (wdim e). Proof. now destruct u. Qed.
Lemma unit_erase u (e : TS.word (Atom := Atom)) : TS.erase (TS.unit_ u e) = NF.One (TS.erase e). Proof. now destruct u. Qed.
Lemma unit_part m u e : typed m (TS.unit_ u e) -> (exists m', typed m' e /\ (wdim e < d -> good m' e)) /\ (if u then S (S (wdim e)) = m else m <= S (wdim e)).
Proof.
  destruct u; cbn [TS.unit_]; intros t; pose proof (bounds _ _ t) as b; destruct t as [s t]; cbn [TS.sorted] in s; [destruct s as [-> s]|].
  - split; [|reflexivity]. exists (S (wdim e)). split; [now split|]. intros lt. now apply (every_word e _ ltac:(lia) (conj s t)).
  - split; [exists m; split; [now split|]; intros lt; now apply (every_word e _ ltac:(lia) (conj s t))|]. exact (proj2 (bounds _ _ (conj s t))).
Qed.
Lemma unit_same m u c e : 1 <= m -> sorted m (fst c) = true -> (u = true -> all_arrows (fst c) = true) -> same_cell c e -> same_cell (unit_ rule u c) (unit_ rule u e).
Proof. intros b srt all r. destruct u; cbn [unit_]; [apply one_same; auto|now apply (refl_same m)]. Qed.
(* A unit on a word that is equal to a face of c is a unit on that face *)
Lemma unit_join (l : bool) m u e c : let w := if l then TS.WComp c (TS.unit_ u e) else TS.WComp (TS.unit_ u e) c in
  wdim w <= d -> typed m w -> typed m c -> S (wdim e) <= wdim c -> nf w = nf c -> same_cell (read w) (read c).
Proof.
  intros w le t tc small tn. destruct (every_word w m le t) as [gw ew]. assert (dw : wdim w = wdim c) by (unfold w, TS.wdim in *; destruct l, u; cbn [TS.erase TS.unit_ NF.edim]; lia). assert (lc : wdim c <= d) by lia.
  destruct (every_word c m lc tc) as [gc ec]. pose proof (typed_dim _ _ tc) as dc. pose proof (bounds _ _ tc) as bc. set (k := wdim e).
  assert (parts : exists mu, typed mu (TS.unit_ u e) /\ read w = (if l then join_at m k (read c) (read (TS.unit_ u e)) else join_at m k (read (TS.unit_ u e)) (read c)) /\ sorted m (fst (read (TS.unit_ u e))) = true /\ mu = Nat.min m (S (S k)) /\
    meets k (if l then read c else read (TS.unit_ u e)) (if l then read (TS.unit_ u e) else read c) /\ nf e = NF.nf adim (NF.faces adim eface l (S (wdim c - S k)) (TS.erase c))).
  { pose proof t as [s te]. unfold w in *. destruct l; cbn [TS.sorted] in s; destruct s as (_ & s1 & s2); cbn [TS.erase NS.typed] in te; destruct te as (t1 & t2 & p1 & p2 & same_); rewrite ?unit_wdim in *.
    - destruct (every_word c _ lc (conj s1 t1)) as [g1 e1]. assert (lu : wdim (TS.unit_ u e) <= d) by (rewrite unit_wdim; lia). assert (tu : typed (Nat.min m (S (S (wdim e)))) (TS.unit_ u e)) by now split. destruct (every_word _ _ lu tu) as [g2 e2]. rewrite <- (unit_wdim u e) in g2, e2.
      destruct (read_join m c (TS.unit_ u e) t g1 g2) as (r & _ & _ & su). pose proof (words_meet m c (TS.unit_ u e) t lc lu g1 e1 g2 e2) as mt. cbv zeta in r. rewrite unit_wdim in r, mt. replace (pred (Nat.min (wdim c) (S (wdim e)))) with k in r, mt by (unfold k; lia).
      exists (Nat.min m (S (S k))). repeat split; auto; try apply tu. rewrite unit_erase in same_. unfold k. unfold TS.wdim in *. cbn [NF.edim] in same_. replace (S (NF.edim adim (TS.erase e)) - NF.edim adim (TS.erase c)) with 0 in same_ by lia. symmetry. exact same_.
    - destruct (every_word c _ lc (conj s2 t2)) as [g1 e1]. assert (lu : wdim (TS.unit_ u e) <= d) by (rewrite unit_wdim; lia). assert (tu : typed (Nat.min m (S (S (wdim e)))) (TS.unit_ u e)) by now split. destruct (every_word _ _ lu tu) as [g2 e2]. rewrite <- (unit_wdim u e) in g2, e2.
      destruct (read_join m (TS.unit_ u e) c t g2 g1) as (r & _ & su & _). pose proof (words_meet m (TS.unit_ u e) c t lu lc g2 e2 g1 e1) as mt. cbv zeta in r. rewrite unit_wdim in r, mt. replace (pred (Nat.min (S (wdim e)) (wdim c))) with k in r, mt by (unfold k; lia).
      exists (Nat.min m (S (S k))). repeat split; auto; try apply tu. rewrite unit_erase in same_. unfold k. unfold TS.wdim in *. cbn [NF.edim] in same_. replace (S (NF.edim adim (TS.erase e)) - NF.edim adim (TS.erase c)) with 0 in same_ by lia. exact same_. }
  destruct parts as (mu & tu & r & su & emu & mt & nfe). rewrite unit_read in *. destruct (unit_part _ _ _ tu) as [[me [te ge]] shape]. fold k in shape. pose proof (bounds _ _ te) as be. specialize (ge ltac:(lia)). pose proof (typed_dim _ _ te) as de. fold k in de.
  assert (te' : typed (Nat.min m (S (wdim c - S (wdim c - S k)))) e).
  { replace (Nat.min m (S (wdim c - S (wdim c - S k)))) with (Nat.min m (S k)) by (unfold k; lia). split; [|exact (proj2 te)]. destruct tu as [ts _]. destruct u; cbn [TS.unit_ TS.sorted] in ts; [destruct ts as [q ts]; fold k in q, ts; now replace (Nat.min m (S k)) with (S k) by lia|]. fold k in shape. now replace (Nat.min m (S k)) with mu by lia. }
  pose proof (iterated_ends c m l (wdim c - S k) lc tc gc ec ltac:(unfold k; lia) e te' nfe) as fe.
  assert (fc : same_cell (face l k (read c)) (read e)) by (unfold face; rewrite dc; replace (wdim c - k) with (S (wdim c - S k)) by (unfold k; lia); exact fe).
  assert (dcu : k < cdim (read c)) by (rewrite dc; unfold k; lia). assert (sf : sorted m (fst (face l k (read c))) = true) by (unfold face; induction (cdim (read c) - k) as [|n IH]; [apply gc|now apply sorted_low]).
  assert (allf : u = true -> all_arrows (fst (face l k (read c))) = true).
  { intros ->. apply all_sorted. assert (df : cdim (face l k (read c)) = k) by (rewrite (cell_dim _ _ fc); exact de). rewrite df, <- sf. apply sorted_same. unfold cdim in df. rewrite df. intros j h. rewrite !(proj2 (Nat.leb_gt _ _)) by lia. reflexivity. }
  assert (us : same_cell (unit_ rule u (read e)) (unit_ rule u (face l k (read c)))).
  { apply cell_sym, (unit_same m); auto. lia. }
  assert (dU : cdim (unit_ rule u (read e)) = S k) by (rewrite <- unit_read, (typed_dim _ _ tu); apply unit_wdim).
  set (X := with_unit l m k u (read c)).
  assert (LX : same_cell (read w) X).
  { rewrite r. unfold X, with_unit. cbv zeta. destruct l; (apply join_same; [lia|repeat split; lia|first [exact su|apply gc]|first [exact su|apply gc]|exact mt|first [exact us|constructor; apply gc]|first [exact us|constructor; apply gc]]). }
  apply (cell_trans _ _ _ LX). pose proof (cell_typed _ _ LX) as [_ tX]. apply (from_ends m).
  - rewrite <- (cell_sorted m _ _ LX). apply gw.
  - apply gc.
  - rewrite <- (cell_dim _ _ LX), dc, <- dw. exact (typed_dim _ _ t).
  - exact tX.
  - apply gc.
  - intros pos l'. apply (cell_trans _ (end_ l' (read w))); [apply cell_sym; now apply end_same|]. destruct (face_word m c l' tc ltac:(lia)) as [v [tv ev]]. apply (cell_trans _ (read v)); [|apply cell_sym; apply ec; [lia|exact tv|now rewrite ev]].
    apply ew; [lia|now rewrite dw|]. rewrite ev. symmetry.
    apply (NS.equal_iff_nf adim eface eface_dim eface_typed eface_globular); [apply (NS.faces_of_typed adim eface eface_dim eface_typed eface_globular); [apply t|unfold TS.wdim in *; lia]|apply (NS.faces_of_typed adim eface eface_dim eface_typed eface_globular); [apply tc|unfold TS.wdim in *; lia]|].
    apply (NS.equal_face adim eface eface_dim eface_typed eface_globular); [apply t|apply tc|unfold TS.wdim in *; lia|]. now apply (NS.equal_iff_nf adim eface eface_dim eface_typed eface_globular); [apply t|apply tc|].
  - apply unit_law; auto; [apply gc|rewrite dc; lia|]. destruct u; lia.
Qed.
Lemma same_ends m a b : wdim a <= d -> typed m a -> typed m b -> nf a = nf b -> step_tm (snd (read a)) (snd (read b)) -> same_cell (read a) (read b).
Proof.
  intros la ta tb same st. assert (dims : wdim a = wdim b) by (apply (NS.same_dim adim eface); [apply ta|apply tb|exact same]). destruct (every_word a m la ta) as [ga ea], (every_word b m ltac:(lia) tb) as [gb eb].
  pose proof (typed_dim _ _ ta) as da. pose proof (typed_dim _ _ tb) as db. apply (from_ends m); [apply ga|apply gb|lia|apply ga|apply gb| |exact st].
  intros pos l. destruct (face_word m a l ta ltac:(lia)) as [v [tv ev]]. apply (cell_trans _ (read v)); [apply ea; [lia|exact tv|now rewrite ev]|]. apply cell_sym, eb; [lia|now rewrite <- dims|]. rewrite ev.
  apply (NS.equal_iff_nf adim eface eface_dim eface_typed eface_globular); [apply (NS.faces_of_typed adim eface eface_dim eface_typed eface_globular); [apply ta|unfold TS.wdim in *; lia]|apply (NS.faces_of_typed adim eface eface_dim eface_typed eface_globular); [apply tb|unfold TS.wdim in *; lia]|].
  apply (NS.equal_face adim eface eface_dim eface_typed eface_globular); [apply ta|apply tb|unfold TS.wdim in *; lia|]. now apply (NS.equal_iff_nf adim eface eface_dim eface_typed eface_globular); [apply ta|apply tb|].
Qed.
Lemma join_wdim k (c e : cell) : k < cdim c -> k < cdim e -> cdim (join rule k c e) = Nat.max (cdim c) (cdim e).
Proof. exact (SortedForms.join_dim rule T rows plain name_refl k c e). Qed.
Lemma laws_hold m a b : wdim a <= d -> typed m a -> typed m b -> nf a = nf b -> TS.law adim asort aface a b -> same_cell (read a) (read b).
Proof.
  intros la ta tb same l. assert (dims : wdim a = wdim b) by (apply (NS.same_dim adim eface); [apply ta|apply tb|exact same]).
  destruct l as [a b c th|u e c le|u e c le|u c e le|u c e le|f a b one_ pa pb|f a b one_ pa pb|e|a b eq|a b lt|a b lt].
  - apply (same_ends m); auto. apply (words_step m); auto; [lia|]. destruct th as [n al]. unfold NF.along in al. fold (wdim a) (wdim b) (wdim c) in al.
    destruct (comp_parts _ _ _ ta) as (m1 & m2 & t1 & t2 & p1 & p2 & d1 & d2 & r1 & c1 & _). destruct (comp_parts _ _ _ t1) as (m3 & m4 & t3 & t4 & p3 & p4 & d3 & d4 & r3 & c3 & _).
    destruct (comp_parts _ _ _ tb) as (m5 & m6 & t5 & t6 & p5 & p6 & d5 & d6 & r5 & c5 & _). destruct (comp_parts _ _ _ t6) as (m7 & m8 & t7 & t8 & p7 & p8 & d7 & d8 & r7 & c7 & _).
    change (wdim (TS.WComp a b)) with (Nat.max (wdim a) (wdim b)) in *. change (wdim (TS.WComp b c)) with (Nat.max (wdim b) (wdim c)) in *. rewrite r3 in r1, c1. rewrite r7 in r5, c5. rewrite r1, r5.
    replace (pred (Nat.min (wdim a) (wdim b))) with (pred n) in * by lia. replace (pred (Nat.min (Nat.max (wdim a) (wdim b)) (wdim c))) with (pred n) in * by lia. replace (pred (Nat.min (wdim a) (Nat.max (wdim b) (wdim c)))) with (pred n) in * by lia. replace (pred (Nat.min (wdim b) (wdim c))) with (pred n) in * by lia.
    now apply law_assoc.
  - exact (unit_join false m u e c la ta tb le same).
  - exact (unit_join true m u e c la ta tb le same).
  - apply (same_ends m); auto. apply (words_step m); auto; [lia|]. destruct (comp_parts _ _ _ ta) as (m1 & m2 & t1 & t2 & p1 & p2 & d1 & d2 & r1 & c1 & _). rewrite unit_wdim in *. destruct (unit_part _ _ _ tb) as [[m0 [t0 _]] _].
    destruct (comp_parts _ _ _ t0) as (m3 & m4 & t3 & t4 & p3 & p4 & d3 & d4 & r3 & c3 & _). rewrite unit_read in *. rewrite r1, r3. replace (pred (Nat.min (S (wdim c)) (wdim e))) with (pred (Nat.min (wdim c) (wdim e))) in * by lia. apply law_whisker_right; auto using read_last. lia.
  - apply (same_ends m); auto. apply (words_step m); auto; [lia|]. destruct (comp_parts _ _ _ ta) as (m1 & m2 & t1 & t2 & p1 & p2 & d1 & d2 & r1 & c1 & _). rewrite unit_wdim in *. destruct (unit_part _ _ _ tb) as [[m0 [t0 _]] _].
    destruct (comp_parts _ _ _ t0) as (m3 & m4 & t3 & t4 & p3 & p4 & d3 & d4 & r3 & c3 & _). rewrite unit_read in *. rewrite r1, r3. replace (pred (Nat.min (wdim c) (S (wdim e)))) with (pred (Nat.min (wdim c) (wdim e))) in * by lia. apply law_whisker_left; auto using read_last. lia.
  - apply (same_ends m); auto. apply (words_step m); auto; [lia|]. destruct (comp_parts _ _ _ ta) as (m1 & m2 & t1 & t2 & p1 & p2 & d1 & d2 & r1 & c1 & _). destruct (comp_parts _ _ _ t2) as (m3 & m4 & t3 & t4 & p3 & p4 & d3 & d4 & r3 & c3 & _).
    destruct (comp_parts _ _ _ tb) as (m5 & m6 & t5 & t6 & p5 & p6 & d5 & d6 & r5 & c5 & _). destruct (comp_parts _ _ _ t5) as (m7 & m8 & t7 & t8 & p7 & p8 & d7 & d8 & r7 & c7 & _). destruct (comp_parts _ _ _ t6) as (m9 & m10 & t9 & t10 & p9 & p10 & d9 & d10 & r9 & c9 & _).
    change (wdim (TS.WComp a b)) with (Nat.max (wdim a) (wdim b)) in *. change (wdim (TS.WComp f a)) with (Nat.max (wdim f) (wdim a)) in *. change (wdim (TS.WComp f b)) with (Nat.max (wdim f) (wdim b)) in *. rewrite r3 in r1. rewrite r7, r9 in r5. rewrite r1, r5.
    replace (pred (Nat.min (wdim f) (Nat.max (wdim a) (wdim b)))) with 0 by lia. replace (pred (Nat.min (wdim f) (wdim a))) with 0 by lia. replace (pred (Nat.min (wdim f) (wdim b))) with 0 by lia. replace (pred (Nat.min (Nat.max (wdim f) (wdim a)) (Nat.max (wdim f) (wdim b)))) with (pred (Nat.min (wdim a) (wdim b))) by lia.
    apply law_distribute_left; auto; lia.
  - apply (same_ends m); auto. apply (words_step m); auto; [lia|]. destruct (comp_parts _ _ _ ta) as (m1 & m2 & t1 & t2 & p1 & p2 & d1 & d2 & r1 & c1 & _). destruct (comp_parts _ _ _ t1) as (m3 & m4 & t3 & t4 & p3 & p4 & d3 & d4 & r3 & c3 & _).
    destruct (comp_parts _ _ _ tb) as (m5 & m6 & t5 & t6 & p5 & p6 & d5 & d6 & r5 & c5 & _). destruct (comp_parts _ _ _ t5) as (m7 & m8 & t7 & t8 & p7 & p8 & d7 & d8 & r7 & c7 & _). destruct (comp_parts _ _ _ t6) as (m9 & m10 & t9 & t10 & p9 & p10 & d9 & d10 & r9 & c9 & _).
    change (wdim (TS.WComp a b)) with (Nat.max (wdim a) (wdim b)) in *. change (wdim (TS.WComp a f)) with (Nat.max (wdim a) (wdim f)) in *. change (wdim (TS.WComp b f)) with (Nat.max (wdim b) (wdim f)) in *. rewrite r3 in r1. rewrite r7, r9 in r5. rewrite r1, r5.
    replace (pred (Nat.min (Nat.max (wdim a) (wdim b)) (wdim f))) with 0 by lia. replace (pred (Nat.min (wdim a) (wdim f))) with 0 by lia. replace (pred (Nat.min (wdim b) (wdim f))) with 0 by lia. replace (pred (Nat.min (Nat.max (wdim a) (wdim f)) (Nat.max (wdim b) (wdim f)))) with (pred (Nat.min (wdim a) (wdim b))) by lia.
    apply law_distribute_right; auto; lia.
  - apply (same_ends m); auto. apply (words_step m); auto. cbn [read]. apply law_bar_refl, read_last.
  - apply (same_ends m); auto. apply (words_step m); auto. assert (t : typed (wdim (TS.WComp a b)) (TS.WComp a b)) by (destruct ta as [[_ s] t]; now split). destruct (comp_parts _ _ _ t) as (m1 & m2 & t1 & t2 & p1 & p2 & d1 & d2 & r1 & c1 & _).
    change (read (TS.WBar (TS.WComp a b))) with (bar rule (read (TS.WComp a b))). rewrite r1. cbn [read]. rewrite !bar_dim, d1, d2. apply law_bar_join; [apply read_last..|exact c1|lia].
  - apply (same_ends m); auto. apply (words_step m); auto. assert (t : typed (wdim (TS.WComp a b)) (TS.WComp a b)) by (destruct ta as [[_ s] t]; now split). destruct (comp_parts _ _ _ t) as (m1 & m2 & t1 & t2 & p1 & p2 & d1 & d2 & r1 & c1 & _).
    change (read (TS.WBar (TS.WComp a b))) with (bar rule (read (TS.WComp a b))). rewrite r1. cbn [read]. rewrite !bar_dim, d1, d2. apply law_bar_left; [apply read_last..|exact c1|lia].
  - apply (same_ends m); auto. apply (words_step m); auto. assert (t : typed (wdim (TS.WComp a b)) (TS.WComp a b)) by (destruct ta as [[_ s] t]; now split). destruct (comp_parts _ _ _ t) as (m1 & m2 & t1 & t2 & p1 & p2 & d1 & d2 & r1 & c1 & _).
    change (read (TS.WBar (TS.WComp a b))) with (bar rule (read (TS.WComp a b))). rewrite r1. cbn [read]. rewrite !bar_dim, d1, d2. apply law_bar_right; [apply read_last..|exact c1|lia].
Qed.
Lemma equal_words_here m a b : TS.equal adim asort aface m a b -> wdim a <= d -> same_cell (read a) (read b).
Proof.
  assert (facts : forall m a b, TS.equal adim asort aface m a b -> typed m a /\ typed m b /\ nf a = nf b /\ wdim a = wdim b).
  { intros m0 a0 b0 e. destruct (TS.equal_nf adim asort aface eface_dim eface_typed eface_globular m0 a0 b0 e) as (x & y & z). repeat split; try apply x; try apply y; auto. apply (NS.same_dim adim eface); [apply x|apply y|exact z]. }
  intros e. induction e as [m a t|m a b e IH|m a b c e IH e' IH'|m a b ta tb l|a b e IH|m a b e IH|a b e IH|m a b a' b' t t' e IH e' IH']; intros le.
  - constructor. now apply (every_word a m le t).
  - apply cell_sym, IH. destruct (facts _ _ _ e) as (_ & _ & _ & x). lia.
  - apply (cell_trans _ (read b)); [now apply IH|]. apply IH'. destruct (facts _ _ _ e) as (_ & _ & _ & x). lia.
  - apply (laws_hold m); auto. exact (proj1 (proj2 (proj2 (facts _ _ _ (TS.w_law _ _ _ _ _ _ ta tb l))))).
  - change (S (wdim a) <= d) in le. destruct (facts _ _ _ e) as (x & _ & _ & _). destruct (every_word a _ ltac:(lia) x) as [g _]. cbn [read]. apply one_same; [exact (proj2 (one_good a x g))|apply IH; lia].
  - change (S (wdim a) <= d) in le. destruct (facts _ _ _ e) as (x & _ & _ & _). destruct (every_word a _ ltac:(lia) x) as [g _]. cbn [read]. pose proof (bounds _ _ x). apply (refl_same m); [lia|apply g|apply IH; lia].
  - change (wdim a <= d) in le. destruct (facts _ _ _ e) as (x & _ & _ & _). destruct (every_word a _ le x) as [g _]. cbn [read]. pose proof (bounds _ _ x). pose proof (typed_dim _ _ x) as dx. apply bar_same; [lia|rewrite dx; apply g|now apply IH].
  - change (Nat.max (wdim a) (wdim b) <= d) in le. destruct (facts _ _ _ e) as (x & x' & _ & dx), (facts _ _ _ e') as (y & y' & _ & dy). destruct (every_word a _ ltac:(lia) x) as [ga ea], (every_word b _ ltac:(lia) y) as [gb eb].
    pose proof t as [ts te]. rewrite dx in x'. rewrite dy in y'. destruct (every_word a' _ ltac:(lia) x') as [ga' _], (every_word b' _ ltac:(lia) y') as [gb' _].
    destruct (read_join m a b t ga gb) as (r & cd & sa & sb), (read_join m a' b' t' ga' gb') as (r' & _). cbv zeta in *. rewrite r, r', <- dx, <- dy. apply join_same; [pose proof (bounds _ _ t); lia|exact cd|exact sa|exact sb| |apply IH; lia|apply IH'; lia].
    apply (words_meet m); auto; lia.
Qed.
End Step.
Theorem all_known d : known d.
Proof.
  induction d as [|d IH]; [split; intros; lia|]. split.
  - intros m w lt t. apply (every_word d IH); [lia|exact t].
  - intros m a b lt ta tb same. apply (equal_words_here d IH m); [|lia]. now apply (TS.equal_iff adim asort asort_bounds aface aface_sorted eface_dim eface_typed eface_globular).
Qed.
(* Every word whose composites meet up to equality of words is typed in T_≈ *)
Theorem read_typed m w : typed m w -> typed_cell (read w).
Proof. intros t. exact (proj1 (proj1 (proj1 (all_known (S (wdim w))) m w (Nat.lt_succ_diag_r _) t))). Qed.
(* and words of one sort with one normal form are related: their types by ≈, and so are the terms at each of the types *)
Theorem read_equal m a b : typed m a -> typed m b -> nf a = nf b -> same_cell (read a) (read b).
Proof. intros ta tb. exact (proj2 (all_known (S (wdim a))) m a b (Nat.lt_succ_diag_r _) ta tb). Qed.
End Words.
End Surface.
