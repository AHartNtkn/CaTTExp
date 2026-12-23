From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Weakening Subst TypingWith GraySupport DerivedWithBase Kernel.Worlds Kernel.Rules Kernel.Marks Kernel.Typing Kernel.Substitution Surface.Words Surface.Composites Surface.CompositesTyped.
From CaTTExp Require DesArity DesIdentity.
Import ListNotations.

(* The words of NormalForm.v as the raw terms of Words.v.

   An atom is read as a given cell. A face of a word is read as the face of the raw
   cell, literally ([raw_face]). So a word is typed exactly when its composites meet
   literally ([words_wf] over a signature, [words_ok] in the kernel of Kernel/Typing.v, the
   older one with marks). The words are composites of arrows only. Here a word is
   one whose composites have factors of dimension ≥ 1 ([composites]).

   Over a context whose types are words, two words that are equal by (A), (U) and
   (D₀), through typed words, have the same normal form ([equal_words],
   [equal_words_ok]). There every atom is a variable. The converse is not claimed for literal typing: replacing a factor
   by an equal word can change a face, and then the composite is typed only in T_≈.
   NormalFormSound.v proves the converse for words that meet up to normal form. *)

(* ** The faces of a raw composite *)
Section Faces.
Context {K : Type}.
Local Abbreviation Sub := (Sub K).
Local Abbreviation cell := (@cell K).
Local Abbreviation id := (fun i : nat => i).

Implicit Types (c d : cell).
(* The source or target of a cell, one dimension down *)
Definition edge (last : bool) (c : cell) : cell := match fst c with arr B t u => (B, if last then u else t) | star => c end.
Fixpoint edges last n (c : cell) : cell := match n with 0 => c | S n => edges last n (edge last c) end.
Lemma edge_dim l c : cdim (edge l c) = pred (cdim c).
Proof. destruct c as [[|B t u] x]; reflexivity. Qed.
Lemma edges_dim l n c : cdim (edges l n c) = cdim c - n.
Proof. revert c. induction n as [|n IH]; intros c; cbn [edges]; [lia|]. rewrite IH, edge_dim. lia. Qed.
Lemma edge_edge l c : 2 <= cdim c -> edge l (edge true c) = edge l (edge false c).
Proof. destruct c as [[|[|C v w] t u] x]; cbn; [lia|lia|reflexivity]. Qed.
Lemma edges_edge l n c : 1 <= n -> S n <= cdim c -> edges l n (edge true c) = edges l n (edge false c).
Proof. destruct n as [|n]; [lia|]. intros _ le. cbn [edges]. rewrite edge_edge by lia. reflexivity. Qed.
Lemma tower_edge l (c : cell) i (z : Tm K) : 1 <= cdim c -> i < 2 * cdim c -> nth i (tower (edge l c)) z = if Nat.eqb i (2 * cdim c - 2) then nth (if l then 2 * cdim c - 1 else 2 * cdim c - 2) (tower c) z else if Nat.ltb i (2 * cdim c - 2) then nth i (tower c) z else z.
Proof.
  destruct c as [[|B t u] x]; intros pos lt; [cbn in pos; lia|]. unfold cdim in *. cbn [fst dim] in *. unfold tower, edge. cbn [fst snd boundary].
  replace (2 * S (dim K B) - 2) with (2 * dim K B) in * by lia. replace (2 * S (dim K B) - 1) with (2 * dim K B + 1) in * by lia. pose proof (boundary_length B) as size.
  rewrite <- app_assoc. destruct (Nat.eqb_spec i (2 * dim K B)) as [->|ne].
  - rewrite app_nth2 by lia. rewrite size, Nat.sub_diag. destruct l; rewrite app_nth2 by lia; rewrite size.
    + replace (2 * dim K B + 1 - 2 * dim K B) with 1 by lia. reflexivity.
    + rewrite Nat.sub_diag. reflexivity.
  - destruct (Nat.ltb_spec i (2 * dim K B)); [rewrite !app_nth1 by lia; reflexivity|]. apply nth_overflow. rewrite length_app, size. cbn. lia.
Qed.
Lemma tower_edges l n (c : cell) i (z : Tm K) : n <= cdim c -> i <= 2 * (cdim c - n) ->
  nth i (tower (edges l n c)) z = nth (if Nat.eqb i (2 * (cdim c - n)) && (l && negb (Nat.eqb n 0)) then S i else i) (tower c) z.
Proof.
  revert c. induction n as [|n IH]; intros c le small; cbn [edges].
  - rewrite !andb_false_r. reflexivity.
  - rewrite IH by (rewrite edge_dim; lia). rewrite edge_dim. replace (pred (cdim c) - n) with (cdim c - S n) by lia. cbn [Nat.eqb negb]. rewrite andb_true_r.
    destruct (Nat.eqb_spec i (2 * (cdim c - S n))) as [ei|ne]; cbn [andb].
    + destruct l; cbn [andb].
      * destruct n as [|n]; cbn [Nat.eqb negb]; rewrite tower_edge by lia.
        -- replace (i =? 2 * cdim c - 2) with true by (symmetry; apply Nat.eqb_eq; lia). f_equal. lia.
        -- destruct (Nat.eqb_spec (S i) (2 * cdim c - 2)); [lia|]. destruct (Nat.ltb_spec (S i) (2 * cdim c - 2)); [reflexivity|lia].
      * rewrite tower_edge by lia. destruct (Nat.eqb_spec i (2 * cdim c - 2)) as [e|]; [now rewrite e|]. destruct (Nat.ltb_spec i (2 * cdim c - 2)); [reflexivity|lia].
    + rewrite tower_edge by lia. destruct (Nat.eqb_spec i (2 * cdim c - 2)); [lia|]. destruct (Nat.ltb_spec i (2 * cdim c - 2)); [reflexivity|lia].
Qed.
Lemma tower_injective c d : cdim c = cdim d -> (forall i z, i <= 2 * cdim c -> nth i (tower c) z = nth i (tower d) z) -> c = d.
Proof.
  intros same all. assert (e : tower c = tower d).
  { apply (nth_ext _ _ (snd c) (snd c)); [rewrite !tower_length; lia|]. intros i lt. rewrite tower_length in lt. apply all. lia. }
  destruct c as [A x], d as [B y]. unfold tower in e. cbn [fst snd] in e. apply app_inj_tail in e as [e ->]. f_equal. clear all. unfold cdim in same. cbn [fst] in same.
  revert B same e. induction A as [|A IH t u]; intros [|B t' u'] same e; cbn [dim boundary] in *; try discriminate; [reflexivity|]. injection same as same.
  change [t; u] with ([t] ++ [u]) in e. change [t'; u'] with ([t'] ++ [u']) in e. rewrite !app_assoc in e. apply app_inj_tail in e as [e ->]. apply app_inj_tail in e as [e ->]. f_equal. now apply IH.
Qed.
(* Two cells meet when the k-target of the first is the k-source of the second. *)
Lemma meet_edges k c d : k < cdim c -> k < cdim d -> meet k c d <-> edges true (cdim c - k) c = edges false (cdim d - k) d.
Proof.
  intros lc ld.
  assert (right_ : forall i z, i <= 2 * k -> nth i (tower (edges false (cdim d - k) d)) z = nth i (tower d) z).
  { intros i z le. rewrite tower_edges by lia. rewrite andb_false_l, andb_false_r. reflexivity. }
  assert (left_ : forall i z, i <= 2 * k -> nth i (tower (edges true (cdim c - k) c)) z = nth (right_variable k (cdim c) i) (tower c) z).
  { intros i z le. rewrite tower_edges by lia. replace (cdim c - (cdim c - k)) with k by lia. unfold right_variable. destruct (Nat.eqb_spec (cdim c - k) 0); [lia|]. cbn [negb andb]. rewrite andb_true_r.
    destruct (Nat.eqb_spec i (2 * k)); destruct (Nat.ltb_spec i (2 * k)); try lia; f_equal; lia. }
  split.
  - intros m. apply tower_injective; rewrite !edges_dim; [lia|]. intros i z le. rewrite left_, right_ by lia. symmetry. apply m. lia.
  - intros e i z le. rewrite <- left_, <- right_ by exact le. now rewrite e.
Qed.

Lemma glue_left k c d i z : i <= 2 * cdim c -> sub_lookup K (glue_sub k (tower c) (tower d)) i = nth i (tower c) z.
Proof. intros le. unfold glue_sub. rewrite of_list_at with (z := z) by (rewrite length_app, tower_length; lia). apply app_nth1. rewrite tower_length. lia. Qed.
Lemma glue_right k c d i z : k < cdim c -> 2 * k < i <= 2 * cdim d -> sub_lookup K (glue_sub k (tower c) (tower d)) (right_variable k (cdim c) i) = nth i (tower d) z.
Proof.
  intros lt le. rewrite name_high by lia. unfold glue_sub. rewrite of_list_at with (z := z) by (rewrite length_app, length_skipn, !tower_length; lia).
  rewrite app_nth2; rewrite tower_length; [|lia]. rewrite nth_skipn. f_equal. lia.
Qed.
Lemma glue_vals k c d i z : k < cdim c -> meet k c d -> i <= 2 * cdim d -> sub_lookup K (glue_sub k (tower c) (tower d)) (right_variable k (cdim c) i) = nth i (tower d) z.
Proof.
  intros lt m le. destruct (Nat.le_gt_cases i (2 * k)) as [small|big]; [|now apply glue_right].
  rewrite (glue_left _ _ _ _ z) by (unfold right_variable; destruct (Nat.ltb_spec i (2 * k)); [lia|]; destruct (Nat.eqb_spec i (2 * k)); lia). symmetry. now apply m.
Qed.
(* A cell from the values at the variables of a globe *)
Lemma globe_cell name (c : cell) v s : (forall i z, i < 2 * cdim c -> sub_lookup K s (name i) = nth i (tower c) z) -> sub_lookup K s v = snd c ->
  subst_cell (globe name (cdim c), var v) s = c.
Proof.
  intros all top. destruct c as [A x]. unfold subst_cell. cbn [fst snd subst_tm] in *. rewrite top. f_equal. apply globe_subst with (z := x). intros i lt.
  rewrite (all i x) by exact lt. apply tower_nth. exact lt.
Qed.
Lemma edge_top l c z : 1 <= cdim c -> snd (edge l c) = nth (2 * pred (cdim c) + (if l then 1 else 0)) (tower c) z.
Proof.
  intros pos. rewrite <- (tower_nth_top (edge l c) z), edge_dim, tower_edge by lia. replace (2 * pred (cdim c) =? 2 * cdim c - 2) with true by (symmetry; apply Nat.eqb_eq; lia). f_equal. destruct l; lia.
Qed.
Lemma edge_low l c i z : i < 2 * pred (cdim c) -> nth i (tower (edge l c)) z = nth i (tower c) z.
Proof. intros lt. rewrite tower_edge by lia. destruct (Nat.eqb_spec i (2 * cdim c - 2)); [lia|]. destruct (Nat.ltb_spec i (2 * cdim c - 2)); [reflexivity|lia]. Qed.

Lemma edge_comp_same l k c d : cdim c = S k -> cdim d = S k -> meet k c d -> edge l (comp k c d) = if l then edge true d else edge false c.
Proof.
  intros ec ed m. unfold comp, edge at 1, glued_type. cbn [fst]. rewrite ec, ed. change (S k + S k) with (S (k + S k)). cbn [composite_type]. rewrite !Nat.eqb_refl. cbn [andb subst_ty subst_tm].
  set (s := glue_sub k (tower c) (tower d)).
  assert (left_ : subst_cell (globe id (cdim (edge false c)), var (2 * k)) s = edge false c).
  { apply globe_cell; rewrite ?edge_dim, ?ec; cbn [pred]; intros.
    - rewrite edge_low by (rewrite ec; cbn; lia). apply glue_left. lia.
    - rewrite (edge_top _ _ (var 0)), ec by lia. cbn [pred]. rewrite Nat.add_0_r. apply glue_left. lia. }
  assert (right_ : subst_cell (globe (right_variable k (S k)) (cdim (edge true d)), var (right_variable k (S k) (2 * k + 1))) s = edge true d).
  { apply globe_cell; rewrite ?edge_dim, ?ed; cbn [pred]; intros; unfold s; rewrite <- ec.
    - rewrite edge_low by (rewrite ed; cbn; lia). apply glue_vals; [lia|exact m|lia].
    - rewrite (edge_top _ _ (var 0)), ed by lia. cbn [pred]. apply glue_vals; [lia|exact m|lia]. }
  rewrite edge_dim, ec in left_. rewrite edge_dim, ed in right_. cbn [pred] in left_, right_. rewrite globe_low in right_ by lia. destruct l; [exact right_|exact left_].
Qed.
Lemma edge_comp_step l k c d c' d' : composable k c d -> let p := cdim c in let q := cdim d in let s := glue_sub k (tower c) (tower d) in let r := if l : bool then 1 else 0 in
  k < first_face p q -> k < second_face p q -> subst_cell (first_cell p q r) s = c' -> subst_cell (second_cell k p q r) s = d' -> edge l (comp k c d) = comp k c' d'.
Proof.
  intros (lc & ld & thin) p q s r low low' <- <-. pose proof (first_face_below p q). pose proof (second_face_below p q).
  assert (drop : p + q = S (first_face p q + second_face p q)) by (unfold first_face, second_face in *; fold p q in thin, lc, ld; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia).
  unfold comp at 1, glued_type, edge. cbn [fst]. fold p q s. rewrite drop. set (n := first_face p q + second_face p q).
  destruct (composite_type_step (K := K) n k p q lc ld) as [(ep & eq & _)|(_ & _ & ->)]; [exfalso; unfold first_face in low; rewrite ep, eq, Nat.ltb_irrefl in low; lia|].
  unfold faces_type. cbn [subst_ty subst_tm]. unfold comp. rewrite !cdim_subst, first_dim, second_dim, !tower_subst, <- glue_sub_subst, <- face_sub_cells. unfold glued_type. fold n.
  set (A := composite_type n k (first_face p q) (second_face p q)).
  assert (sc : forall r, scoped_ty (sub_len K (face_sub (K := K) k p q r)) A) by (intros x; rewrite face_sub_len by lia; now apply composite_scoped).
  assert (same : subst_ty A (face_sub k p q 0) = subst_ty A (face_sub k p q r)) by (unfold r; destruct l; [|reflexivity]; apply (faces_parallel (fun _ => unit) (fun _ _ _ => unit) (fun _ _ _ => unit) (fun _ _ => tt) (fun _ _ _ _ _ => tt) (fun _ _ => tt) (fun _ _ _ _ _ _ _ => tt)); assumption).
  rewrite same, subst_ty_assoc by apply sc. unfold r. now destruct l.
Qed.
Lemma edge_comp_right l k c d : composable k c d -> cdim c < cdim d -> meet k c d -> edge l (comp k c d) = comp k c (edge l d).
Proof.
  intros cd lt m. pose proof cd as (lc & ld & thin). assert (f : first_face (cdim c) (cdim d) = cdim c) by (unfold first_face; now rewrite (proj2 (Nat.ltb_lt _ _) lt)).
  assert (n : (cdim d <? cdim c) = false) by (apply Nat.ltb_ge; lia). assert (g : second_face (cdim c) (cdim d) = cdim d - 1) by (unfold second_face; now rewrite n).
  apply edge_comp_step; [exact cd|rewrite f; lia|rewrite g; lia|..].
  - unfold first_cell. rewrite f, (proj2 (Nat.ltb_lt _ _) lt). apply globe_cell; intros.
    + apply glue_left. lia.
    + rewrite (glue_left _ _ _ _ (var 0)) by lia. apply tower_nth_top.
  - unfold second_cell. rewrite n, g. replace (cdim d - 1) with (cdim (edge l d)) by (rewrite edge_dim; lia). apply globe_cell; rewrite ?edge_dim; intros.
    + rewrite edge_low by lia. apply glue_vals; [lia|exact m|lia].
    + rewrite (edge_top _ _ (var 0)) by lia. replace (if l then 1 else 0) with (if l then 1 else 0) by reflexivity. apply glue_vals; [lia|exact m|destruct l; lia].
Qed.
Lemma edge_comp_left l k c d : composable k c d -> cdim d < cdim c -> meet k c d -> edge l (comp k c d) = comp k (edge l c) d.
Proof.
  intros cd lt m. pose proof cd as (lc & ld & thin). assert (f : second_face (cdim c) (cdim d) = cdim d) by (unfold second_face; now rewrite (proj2 (Nat.ltb_lt _ _) lt)).
  assert (n : (cdim c <? cdim d) = false) by (apply Nat.ltb_ge; lia). assert (g : first_face (cdim c) (cdim d) = cdim c - 1) by (unfold first_face; now rewrite n).
  apply edge_comp_step; [exact cd|rewrite g; lia|rewrite f; lia|..].
  - unfold first_cell. rewrite n, g. replace (cdim c - 1) with (cdim (edge l c)) by (rewrite edge_dim; lia). apply globe_cell; rewrite ?edge_dim; intros.
    + rewrite edge_low by lia. apply glue_left. lia.
    + rewrite (edge_top _ _ (var 0)) by lia. apply glue_left. destruct l; lia.
  - unfold second_cell. rewrite f, (proj2 (Nat.ltb_lt _ _) lt). apply globe_cell; intros.
    + apply glue_vals; [lia|exact m|lia].
    + rewrite (glue_vals _ _ _ _ (var 0)) by (try exact m; lia). apply tower_nth_top.
Qed.
Lemma edge_one l c : edge l (one c) = c.
Proof.
  unfold one, edge, unit_type. cbn [fst subst_ty subst_tm].
  assert (e : subst_cell (globe id (cdim c), var (2 * cdim c)) (of_list (tower c) sub_empty) = c).
  { apply globe_cell; intros; [apply of_list_at; rewrite tower_length; lia|]. rewrite (of_list_at _ _ (var 0)) by (rewrite tower_length; lia). apply tower_nth_top. }
  destruct l; exact e.
Qed.
End Faces.

(* ** Different composites are different terms *)
Section Injective.
Context {K : Type}.
Local Abbreviation cell := (@cell K).
Implicit Types (c d : cell).
Definition entry_dim (G : Ctx K) i : option nat := option_map (dim K) (lookup G i).
Lemma glued_injective k p q k' p' q' : k < p -> k < q -> k' < p' -> k' < q' -> glued (K := K) k p q = glued k' p' q' -> k = k' /\ p = p' /\ q = q'.
Proof.
  intros a b a' b' same.
  assert (low : forall k p q j, k < p -> j < p -> entry_dim (glued k p q) (2 * j + 1) = Some j).
  { intros k0 p0 q0 j _ jp. unfold entry_dim, glued. rewrite (glued_first _ _ _ _ _ (disk_lookup p0 j 1 jp ltac:(lia))). cbn. now rewrite dim_globe. }
  assert (next : forall k p q, k < p -> k < q -> entry_dim (glued k p q) (2 * p + 1) = Some k).
  { intros k0 p0 q0 kp kq. unfold entry_dim, glued. replace (2 * p0 + 1) with (right_variable k0 p0 (2 * k0 + 1)) by (rewrite name_high; lia).
    rewrite glued_second by lia. cbn. now rewrite dim_globe. }
  assert (size : len (glued (K := K) k p q) = len (glued (K := K) k' p' q')) by now rewrite same. unfold glued in size. rewrite !glued_len in size.
  destruct (Nat.lt_trichotomy p p') as [lt|[->|lt]].
  - pose proof (next k p q a b) as n. rewrite same, low in n by assumption. injection n as n. lia.
  - pose proof (next k p' q a b) as n. rewrite same, next in n by assumption. injection n as ->. lia.
  - pose proof (next k' p' q' a' b') as n. rewrite <- same, low in n by assumption. injection n as n. lia.
Qed.
Lemma list_values ts us z : of_list ts sub_empty = of_list us (sub_empty : Sub K) -> length ts = length us -> forall i, i < length ts -> nth i ts z = nth i us z.
Proof. intros same size i lt. rewrite <- !(of_list_at _ _ z) by lia. now rewrite same. Qed.
Lemma coh_parts (D D' : Ctx K) A A' s s' : coh D A s = coh D' A' s' -> D = D' /\ A = A' /\ s = s'.
Proof. intros [= -> -> ->]. auto. Qed.
Lemma one_injective c d : snd (one c) = snd (one d) -> c = d.
Proof.
  unfold one. cbn [snd]. intros e. apply coh_parts in e as (e1 & _ & e2). apply (f_equal len) in e1. rewrite !disk_len in e1. assert (dims : cdim c = cdim d) by lia.
  apply tower_injective; [exact dims|]. intros i z le. apply list_values; [exact e2|rewrite !tower_length; lia|rewrite tower_length; lia].
Qed.
Lemma comp_injective k k' c d c' d' : k < cdim c -> k < cdim d -> k' < cdim c' -> k' < cdim d' -> snd (comp k c d) = snd (comp k' c' d') ->
  k = k' /\ c = c' /\ cdim d = cdim d' /\ snd d = snd d'.
Proof.
  intros a b a' b' e. unfold comp in e. cbn [snd] in e. apply coh_parts in e as (e1 & _ & e2). apply glued_injective in e1 as [<- [ec ed]]; try assumption.
  split; [reflexivity|]. split; [|split; [exact ed|]].
  - apply tower_injective; [exact ec|]. intros i z le. rewrite <- (glue_left k c d i z), e2 by lia. apply glue_left. lia.
  - rewrite <- (tower_nth_top d (var 0)), <- (tower_nth_top d' (var 0)). rewrite <- (glue_right k c d) by lia. rewrite e2, ec, ed. apply glue_right; lia.
Qed.
Lemma one_comp k c d e : k < cdim c -> k < cdim d -> snd (one e) <> snd (comp k c d).
Proof.
  intros a b same. unfold one, comp in same. cbn [snd] in same. apply coh_parts in same as (e1 & e2 & _). apply (f_equal len) in e1. unfold glued in e1. rewrite disk_len, glued_len in e1.
  apply (f_equal (dim K)) in e2. unfold glued_type in e2. rewrite dim_composite in e2 by lia. unfold unit_type in e2. cbn [dim] in e2. rewrite dim_globe in e2. lia.
Qed.
Lemma dim_face_type (A : Ty K) n : dim K (face_type A n) = dim K A - n.
Proof. revert A. induction n as [|n IH]; intros [|B t u]; cbn; auto. Qed.
Lemma face_edges last k c : k < cdim c -> face last k c = edges last (cdim c - k) c.
Proof.
  destruct c as [A x]. unfold face, cdim. cbn [fst]. intros lt. remember (dim K A - S k) as n eqn:e. replace (dim K A - k) with (S n) by lia.
  revert A x lt e. induction n as [|n IH]; intros [|B t u] x lt e; cbn [dim] in *; try lia; cbn [face_type edges]; [reflexivity|].
  pose proof (IH B (if last then u else t) ltac:(lia) ltac:(lia)) as ih. cbn [fst] in ih.
  change (match face_type B n with arr C v w => (C, if last then w else v) | star => (arr B t u, x) end = edges last (S n) (B, if last then u else t)). rewrite <- ih. pose proof (dim_face_type B n) as dm. destruct (face_type B n); [cbn in dm; lia|reflexivity].
Qed.
End Injective.

(* ** Words as raw cells

   NormalForm.v is imported only here, since its [app_assoc] and [face] hide those of lists and of Words.v. *)
From CaTTExp Require Import Surface.NormalForm Surface.NormalFormSound.
Section Raw.
Context {K Atom : Type} (at_ : Atom -> @cell K) (aface : bool -> Atom -> @expr Atom).
Local Abbreviation cell := (@cell K).
Local Abbreviation expr := (@expr Atom).
Definition adim (x : Atom) := cdim (at_ x).
Local Abbreviation edim := (edim adim).
Local Abbreviation face := (NormalForm.face adim aface).
Local Abbreviation faces := (NormalForm.faces adim aface).
Local Abbreviation composites := (composites adim).
Fixpoint raw (e : expr) : cell := match e with
  | Leaf x => at_ x | One e => one (raw e) | Comp a b => comp (pred (Nat.min (edim a) (edim b))) (raw a) (raw b) end.
(* The composites meet literally. In NormalFormSound.v they meet up to normal form. *)
Fixpoint exact (e : expr) : Prop := match e with
  | Leaf _ => True | One e => exact e
  | Comp a b => exact a /\ exact b /\ 1 <= edim a /\ 1 <= edim b /\ edges true (S (edim a - edim b)) (raw a) = edges false (S (edim b - edim a)) (raw b) end.
Lemma exact_composites e : exact e -> composites e.
Proof. induction e; cbn; tauto. Qed.
Lemma raw_dim e : composites e -> cdim (raw e) = edim e.
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn [raw NormalFormSound.composites NormalForm.edim]; [reflexivity|intros c; rewrite cdim_one; now rewrite IH|].
  intros (ca & cb & pa & pb). rewrite cdim_comp by (rewrite ?IHa, ?IHb by assumption; lia). now rewrite IHa, IHb.
Qed.
Lemma raw_composable a b : composites (Comp a b) -> composable (pred (Nat.min (edim a) (edim b))) (raw a) (raw b).
Proof. cbn. intros (ca & cb & pa & pb). unfold composable. rewrite !raw_dim by assumption. lia. Qed.
Lemma raw_meet a b : composites (Comp a b) -> meet (pred (Nat.min (edim a) (edim b))) (raw a) (raw b) <-> edges true (S (edim a - edim b)) (raw a) = edges false (S (edim b - edim a)) (raw b).
Proof.
  cbn. intros (ca & cb & pa & pb). rewrite meet_edges by (rewrite raw_dim by assumption; lia). rewrite !raw_dim by assumption.
  replace (edim a - pred (Nat.min (edim a) (edim b))) with (S (edim a - edim b)) by lia. replace (edim b - pred (Nat.min (edim a) (edim b))) with (S (edim b - edim a)) by lia. reflexivity.
Qed.

(* The faces of the atoms are words. A point is its own face, as in [edge]. *)
Hypothesis aface_raw : forall l x, exact (aface l x) /\ raw (aface l x) = edge l (at_ x).
Theorem raw_face l e : exact e -> 1 <= edim e -> exact (face l e) /\ raw (face l e) = edge l (raw e).
Proof.
  revert l. induction e as [x|e IH|a IHa b IHb]; intros l ex pos.
  - now apply aface_raw.
  - cbn [NormalForm.face raw]. rewrite edge_one. now split.
  - pose proof (raw_composable a b (exact_composites _ ex)) as cp. pose proof (raw_meet a b (exact_composites _ ex)) as mt. cbn [exact] in ex. destruct ex as (ea & eb & pa & pb & m). apply mt in m as m'.
    pose proof (raw_dim a (exact_composites _ ea)) as da. pose proof (raw_dim b (exact_composites _ eb)) as db.
    assert (fdim : forall l e, exact (face l e) -> raw (face l e) = edge l (raw e) -> cdim (raw e) = edim e -> edim (face l e) = pred (edim e)).
    { intros l0 e0 x r d0. rewrite <- raw_dim by (now apply exact_composites). now rewrite r, edge_dim, d0. }
    destruct (Nat.lt_trichotomy (edim a) (edim b)) as [lt|[eq|gt]].
    + rewrite face_right by exact lt. destruct (IHb l eb pb) as [fe fr]. pose proof (fdim l b fe fr db) as fd. split.
      * cbn [exact]. rewrite fd. repeat split; auto; try lia. rewrite fr. replace (edim a - pred (edim b)) with (edim a - edim b) by lia. rewrite m.
        replace (S (edim b - edim a)) with (S (S (pred (edim b) - edim a))) by lia. set (n := S (pred (edim b) - edim a)). cbn [edges]. destruct l; [|reflexivity]. symmetry. apply edges_edge; unfold n; lia.
      * cbn [raw]. rewrite fd, fr. symmetry. replace (Nat.min (edim a) (pred (edim b))) with (Nat.min (edim a) (edim b)) by lia. apply edge_comp_right; [exact cp|lia|exact m'].
    + rewrite face_same by exact eq. cbn [raw]. rewrite edge_comp_same; [destruct l; [now apply IHb|now apply IHa]|rewrite da; lia|rewrite db; lia|exact m'].
    + rewrite face_left by exact gt. destruct (IHa l ea pa) as [fe fr]. pose proof (fdim l a fe fr da) as fd. split.
      * cbn [exact]. rewrite fd. repeat split; auto; try lia. rewrite fr. replace (edim b - pred (edim a)) with (edim b - edim a) by lia. rewrite <- m.
        replace (S (edim a - edim b)) with (S (S (pred (edim a) - edim b))) by lia. set (n := S (pred (edim a) - edim b)). cbn [edges]. destruct l; [reflexivity|]. symmetry. apply edges_edge; unfold n; lia.
      * cbn [raw]. rewrite fd, fr. symmetry. replace (Nat.min (pred (edim a)) (edim b)) with (Nat.min (edim a) (edim b)) by lia. apply edge_comp_left; [exact cp|lia|exact m'].
Qed.
Lemma raw_faces l n e : exact e -> n <= edim e -> exact (faces l n e) /\ raw (faces l n e) = edges l n (raw e).
Proof.
  revert e. induction n as [|n IH]; intros e ex le; [now split|]. cbn [NormalForm.faces edges]. destruct (raw_face l e ex ltac:(lia)) as [fe fr]. rewrite <- fr. apply IH; [exact fe|].
  rewrite <- raw_dim by (now apply exact_composites). rewrite fr, edge_dim, raw_dim by (now apply exact_composites). lia.
Qed.

(* ** A word is typed exactly when its composites meet literally *)
Section Typing.
Context (is_tm : Ctx K -> Tm K -> Ty K -> Type) (G : Ctx K).
Local Abbreviation typed := (typed_cell is_tm G).
Hypothesis comp_typed_ : forall k c d, composable k c d -> typed c -> typed d -> meet k c d -> is_tm G (snd (comp k c d)) (fst (comp k c d)).
Hypothesis one_typed : forall c, typed c -> is_tm G (snd (one c)) (fst (one c)).
Hypothesis atoms_typed : forall x, is_tm G (snd (at_ x)) (fst (at_ x)).
Lemma typed_edges c : (1 <= cdim c -> forall l, typed (edge l c)) -> is_tm G (snd c) (fst c) -> typed c.
Proof. destruct c as [[|B t u] x]; intros low top; cbn in *; [now split|]. pose proof (low ltac:(unfold cdim; cbn; lia) false) as [b1 b2]. pose proof (low ltac:(unfold cdim; cbn; lia) true) as [_ b3]. cbn in *. repeat split; auto. Qed.
Theorem raw_typed e : exact e -> typed (raw e).
Proof.
  enough (all : forall n e, edim e < n -> exact e -> typed (raw e)) by exact (all _ e (Nat.lt_succ_diag_r _)). clear e.
  induction n as [|n IHn]; intros e; [lia|].
  assert (low : exact e -> edim e < S n -> 1 <= cdim (raw e) -> forall l, typed (edge l (raw e))).
  { intros ex lt pos l. rewrite raw_dim in pos by (now apply exact_composites). destruct (raw_face l e ex pos) as [fe fr]. rewrite <- fr. apply IHn; [|exact fe].
    rewrite <- raw_dim by (now apply exact_composites). rewrite fr, edge_dim, raw_dim by (now apply exact_composites). lia. }
  revert low. induction e as [x|e IH|a IHa b IHb]; intros low lt ex; (apply typed_edges; [now apply low|]).
  - apply atoms_typed.
  - apply (one_typed (raw e)). cbn in lt, ex. rewrite <- (edge_one false (raw e)). apply (low ex lt). cbn [raw]. rewrite cdim_one. lia.
  - pose proof (raw_composable a b (exact_composites _ ex)) as cp. pose proof (raw_meet a b (exact_composites _ ex)) as mt. cbn [exact NormalForm.edim] in ex, lt. destruct ex as (ea & eb & pa & pb & m).
    assert (sub : forall e, exact e -> edim e < S n -> 1 <= cdim (raw e) -> forall l, typed (edge l (raw e))).
    { intros e0 ex0 lt0 pos l. rewrite raw_dim in pos by (now apply exact_composites). destruct (raw_face l e0 ex0 pos) as [fe fr]. rewrite <- fr. apply IHn; [|exact fe].
      rewrite <- raw_dim by (now apply exact_composites). rewrite fr, edge_dim, raw_dim by (now apply exact_composites). lia. }
    apply comp_typed_; [exact cp|apply IHa; auto; lia|apply IHb; auto; lia|now apply mt].
Qed.

(* Conversely, the substitution of a typed composite makes its factors meet. *)
Hypothesis unique : forall t A B, is_tm G t A -> is_tm G t B -> A = B.
Hypothesis coh_type : forall D A s T, is_tm G (coh D A s) T -> T = subst_ty A s.
Hypothesis coh_sub : forall D A s T i C, is_tm G (coh D A s) T -> lookup D i = Some C -> is_tm G (sub_lookup K s i) (subst_ty C s).
Theorem typed_exact e T : composites e -> is_tm G (snd (raw e)) T -> exact e /\ T = fst (raw e).
Proof.
  revert T. induction e as [x|e IH|a IHa b IHb]; intros T cp ty.
  - split; [exact I|]. exact (unique _ _ _ ty (atoms_typed x)).
  - split; [|exact (coh_type _ _ _ _ ty)]. cbn [exact]. cbn [raw] in ty. unfold one in ty. cbn [snd] in ty. pose proof (coh_sub _ _ _ _ _ _ ty (disk_lookup_top (cdim (raw e)))) as t.
    assert (v : sub_lookup K (of_list (tower (raw e)) sub_empty) (2 * cdim (raw e)) = snd (raw e)) by (rewrite (of_list_at _ _ (var 0)) by (rewrite tower_length; lia); apply tower_nth_top). rewrite v in t. exact (proj1 (IH _ cp t)).
  - split; [|exact (coh_type _ _ _ _ ty)]. pose proof (raw_composable a b cp) as (lc & ld & _). pose proof (raw_meet a b cp) as mt. cbn [raw] in ty. unfold comp in ty. cbn [snd] in ty. cbn in cp. destruct cp as (ca & cb & pa & pb).
    set (k := pred (Nat.min (edim a) (edim b))) in *. set (c := raw a) in *. set (d := raw b) in *. set (s := glue_sub k (tower c) (tower d)) in *.
    pose proof (coh_sub _ _ _ _ _ _ ty (glued_first k (cdim c) (cdim d - k) _ _ (disk_lookup_top (cdim c)))) as t1.
    assert (at2 : lookup (glued (K := K) k (cdim c) (cdim d)) (right_variable k (cdim c) (2 * cdim d)) = Some (globe (right_variable k (cdim c)) (cdim d))).
    { rewrite <- (Nat.add_0_r (2 * cdim d)). apply glued_second; lia. }
    pose proof (coh_sub _ _ _ _ _ _ ty at2) as t2. unfold s in t1, t2. rewrite (glue_left _ _ _ _ (var 0)), tower_nth_top in t1 by lia. rewrite (glue_right _ _ _ _ (var 0)), tower_nth_top in t2 by lia. fold s in t1, t2.
    destruct (IHa _ ca t1) as [ea _]. destruct (IHb _ cb t2) as [eb fd]. cbn [exact]. repeat split; auto. apply mt. intros i z le.
    rewrite <- (glue_left k c d) by (unfold right_variable; destruct (Nat.ltb_spec i (2 * k)); [lia|]; destruct (Nat.eqb_spec i (2 * k)); lia). fold s.
    rewrite tower_nth by lia. fold d in fd. rewrite <- fd, boundary_subst, boundary_globe, map_map.
    rewrite nth_indep with (d' := subst_tm K (var (right_variable k (cdim c) 0)) s) by (rewrite length_map, length_seq; lia).
    rewrite (map_nth (fun i => subst_tm K (var (right_variable k (cdim c) i)) s)), seq_nth by lia. reflexivity.
Qed.
End Typing.

(* ** Words that are equal in T have the same normal form

   The term of an atom is no composite and no identity, for example a variable. *)
Hypothesis atom_injective : forall x y, snd (at_ x) = snd (at_ y) -> x = y.
Hypothesis atom_one : forall x c, snd (at_ x) <> snd (one c).
Hypothesis atom_comp : forall x k c d, k < cdim c -> k < cdim d -> snd (at_ x) <> snd (comp k c d).
Lemma split_one e c : composites e -> snd (raw e) = snd (one c) -> exists e', e = One e' /\ raw e' = c.
Proof.
  destruct e as [x|e|a b]; intros cp same; [now apply atom_one in same|exists e; split; [reflexivity|now apply one_injective]|].
  pose proof (raw_composable a b cp) as (lc & ld & _). symmetry in same. now apply one_comp in same.
Qed.
Lemma split_comp e k c d : composites e -> k < cdim c -> k < cdim d -> snd (raw e) = snd (comp k c d) ->
  exists a b, e = Comp a b /\ composites a /\ composites b /\ k = pred (Nat.min (edim a) (edim b)) /\ raw a = c /\ edim b = cdim d /\ snd (raw b) = snd d.
Proof.
  destruct e as [x|e|a b]; intros cp lc ld same; [now apply atom_comp in same|now apply one_comp in same|].
  pose proof (raw_composable a b cp) as (lc' & ld' & _). cbn [raw] in same. apply comp_injective in same as (ek & ec & ed & es); auto. destruct cp as (ca & cb & _).
  exists a, b. repeat split; auto. now rewrite <- raw_dim.
Qed.
Lemma raw_injective a b : composites a -> composites b -> snd (raw a) = snd (raw b) -> a = b.
Proof.
  revert b. induction a as [x|a IH|a IHa a' IHa']; intros b ca cb same.
  - destruct b as [y|b|b b']; [f_equal; now apply atom_injective|now apply atom_one in same|]. pose proof (raw_composable b b' cb) as (lc & ld & _). now apply atom_comp in same.
  - symmetry in same. apply split_one in same as (e & -> & r); [|exact cb]. f_equal. apply IH; [exact ca|exact cb|now rewrite r].
  - pose proof (raw_composable a a' ca) as (lc & ld & _). symmetry in same. apply split_comp in same as (e & e' & -> & ce & ce' & _ & r & _ & r'); auto. destruct ca as (ca & ca' & _). f_equal.
    + apply IHa; auto. now rewrite r.
    + apply IHa'; auto.
Qed.
Lemma exact_typed e : exact e -> NormalFormSound.typed adim aface e.
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn [exact NormalFormSound.typed]; auto. intros (ea & eb & pa & pb & m). repeat split; auto. f_equal.
  destruct (raw_faces true (S (edim a - edim b)) a ea ltac:(lia)) as [xa ra]. destruct (raw_faces false (S (edim b - edim a)) b eb ltac:(lia)) as [xb rb].
  apply raw_injective; [now apply exact_composites|now apply exact_composites|]. now rewrite ra, rb, m.
Qed.

Lemma aface_dim l x : edim (aface l x) = pred (adim x).
Proof. destruct (aface_raw l x) as [e r]. rewrite <- raw_dim by (now apply exact_composites). now rewrite r, edge_dim. Qed.

(* The laws of Words.v between typed words are the laws of NormalForm.v. *)
Lemma exact_fits e : exact e -> fits adim aface e.
Proof. intros x. now apply (typed_fits adim aface), exact_typed. Qed.
Lemma faces_fit l n e : exact e -> n <= edim e -> fits adim aface (faces l n e).
Proof. intros x le. apply exact_fits. now apply raw_faces. Qed.
Lemma same_word a b : exact a -> exact b -> snd (raw a) = snd (raw b) -> a = b.
Proof. intros xa xb. apply raw_injective; now apply exact_composites. Qed.
Lemma unit_face l k e e1 : exact e -> exact e1 -> k < cdim (raw e) -> raw e1 = Words.face l k (raw e) -> e1 = faces l (S (edim e - S k)) e.
Proof.
  intros ex x1 lt r. rewrite raw_dim in lt by (now apply exact_composites). destruct (raw_faces l (S (edim e - S k)) e ex ltac:(lia)) as [xf rf].
  apply same_word; auto. rewrite r, rf, face_edges by (now rewrite raw_dim by (now apply exact_composites)). rewrite raw_dim by (now apply exact_composites). do 2 f_equal. lia.
Qed.
Ltac word_dims := repeat match goal with H : exact ?e |- _ => lazymatch goal with _ : cdim (raw e) = _ |- _ => fail | _ => pose proof (raw_dim e (exact_composites e H)) end end.
Lemma law_word A B : Words.law A B -> forall a b, exact a -> exact b -> raw a = A -> raw b = B -> nf adim a = nf adim b.
Proof.
  intros l a b xa xb ea eb. enough (h : law adim aface a b) by (apply (nf_law adim aface aface_dim); auto using exact_fits).
  pose proof (exact_composites _ xa) as ca. pose proof (exact_composites _ xb) as cb.
  destruct l as [k c d e cd de l r|k c ok|k c ok|k c d cd ok le|k c d cd ok le|k f u v pos one_ uv|k f u v pos one_ uv].
  - pose proof cd as (? & ? & _). pose proof de as (? & ? & _). pose proof l as (? & ? & _). pose proof r as (? & ? & _).
    destruct (split_comp a k (comp k c d) e) as (a1 & a2 & -> & c1 & c2 & k1 & r1 & d1 & s1); auto; [now rewrite ea|].
    destruct (split_comp a1 k c d) as (a11 & a12 & -> & c11 & c12 & k11 & r11 & d11 & s11); auto; [now rewrite r1|].
    destruct (split_comp b k c (comp k d e)) as (b1 & b2 & -> & c1' & c2' & k1' & r1' & d1' & s1'); auto; [now rewrite eb|].
    destruct (split_comp b2 k d e) as (b21 & b22 & -> & c21 & c22 & k21 & r21 & d21 & s21); auto.
    assert (b1 = a11) as -> by (apply raw_injective; auto; congruence). assert (b21 = a12) as -> by (apply raw_injective; auto; congruence). assert (b22 = a2) as -> by (apply raw_injective; auto; congruence).
    apply assoc. exists (S k). assert (q : cdim c = edim a11) by (rewrite <- r11; now apply raw_dim). unfold composable in cd, de, l, r. rewrite cdim_comp in l, r by assumption. unfold along.
    clear - cd de l r q d11 d1. rewrite d11, d1, <- q. lia.
  - pose proof ok as (? & ? & ?). destruct (split_comp a k (one (Words.face false k c)) c) as (a1 & a2 & -> & c1 & c2 & k1 & r1 & d1 & s1); auto; [now rewrite ea|]. subst c.
    assert (a2 = b) as -> by (apply raw_injective; auto). destruct (split_one a1 _ c1 (f_equal snd r1)) as (a0 & -> & r0). cbn [exact] in xa. destruct xa as (x0 & _).
    rewrite (unit_face false k b a0) by auto. rewrite raw_dim in * by assumption. apply unit_left; [lia|]. intros i le. apply faces_fit; [exact xb|lia].
  - pose proof ok as (? & ? & ?). destruct (split_comp a k c (one (Words.face true k c))) as (a1 & a2 & -> & c1 & c2 & k1 & r1 & d1 & s1); auto; [now rewrite ea|]. subst c.
    assert (a1 = b) as -> by (apply raw_injective; auto; congruence). destruct (split_one a2 _ c2 s1) as (a0 & -> & r0). cbn [exact] in xa. destruct xa as (_ & x0 & _).
    rewrite (unit_face true k b a0) by auto. rewrite raw_dim in * by assumption. apply unit_right; [lia|]. intros i le. apply faces_fit; [exact xb|lia].
  - pose proof cd as (? & ? & ?). pose proof ok as (? & ? & ?). destruct (split_comp a k (one c) d) as (a1 & a2 & -> & c1 & c2 & k1 & r1 & d1 & s1); auto; [now rewrite ea|].
    destruct (split_one a1 _ c1 (f_equal snd r1)) as (a0 & -> & r0). destruct (split_one b (comp k c d) cb) as (b0 & -> & rb); [now rewrite eb|].
    destruct (split_comp b0 k c d) as (b1 & b2 & -> & c1' & c2' & k1' & r1' & d1' & s1'); auto; [now rewrite rb|].
    assert (b1 = a0) as -> by (apply raw_injective; auto; congruence). assert (b2 = a2) as -> by (apply raw_injective; auto; congruence).
    apply whisker_right. pose proof (raw_dim a0 c1') as q. rewrite r0 in q. lia.
  - pose proof cd as (? & ? & ?). pose proof ok as (? & ? & ?). destruct (split_comp a k c (one d)) as (a1 & a2 & -> & c1 & c2 & k1 & r1 & d1 & s1); auto; [now rewrite ea|].
    destruct (split_one a2 _ c2 s1) as (a0 & -> & r0). destruct (split_one b (comp k c d) cb) as (b0 & -> & rb); [now rewrite eb|].
    destruct (split_comp b0 k c d) as (b1 & b2 & -> & c1' & c2' & k1' & r1' & d1' & s1'); auto; [now rewrite rb|].
    assert (b1 = a1) as -> by (apply raw_injective; auto; congruence). assert (b2 = a0) as -> by (apply raw_injective; auto; congruence).
    apply whisker_left. pose proof (raw_dim a1 c1) as q. rewrite r1 in q. lia.
  - pose proof uv as (H & H0 & ?). assert (0 < cdim (comp k u v)) by (rewrite cdim_comp; lia). assert (cdim (comp 0 f u) = cdim u) by (rewrite cdim_comp; lia). assert (cdim (comp 0 f v) = cdim v) by (rewrite cdim_comp; lia).
    destruct (split_comp a 0 f (comp k u v)) as (a1 & a2 & -> & c1 & c2 & k1 & r1 & d1 & s1); auto; [lia|now rewrite ea|].
    destruct (split_comp a2 k u v) as (a21 & a22 & -> & c21 & c22 & k21 & r21 & d21 & s21); auto.
    destruct (split_comp b k (comp 0 f u) (comp 0 f v)) as (b1 & b2 & -> & c1' & c2' & k1' & r1' & d1' & s1'); auto; [lia|lia|now rewrite eb|].
    destruct (split_comp b1 0 f u) as (b11 & b12 & -> & c11 & c12 & k11 & r11 & d11 & s11); auto; [lia|lia|now rewrite r1'|].
    destruct (split_comp b2 0 f v) as (b21 & b22 & -> & c21' & c22' & k21' & r21' & d21' & s21'); auto; [lia|lia|].
    assert (b11 = a1) as -> by (apply raw_injective; auto; congruence). assert (b21 = a1) as -> by (apply raw_injective; auto; congruence).
    assert (b12 = a21) as -> by (apply raw_injective; auto; congruence). assert (b22 = a22) as -> by (apply raw_injective; auto; congruence).
    pose proof (raw_dim a1 c1) as q1. pose proof (raw_dim a21 c21) as q2. rewrite r1 in q1. rewrite r21 in q2. clear - q1 q2 d21 one_ pos H H0. apply distribute_left; lia.
  - pose proof uv as (H & H0 & ?). assert (0 < cdim (comp k u v)) by (rewrite cdim_comp; lia). assert (cdim (comp 0 u f) = cdim u) by (rewrite cdim_comp; lia). assert (cdim (comp 0 v f) = cdim v) by (rewrite cdim_comp; lia).
    destruct (split_comp a 0 (comp k u v) f) as (a1 & a2 & -> & c1 & c2 & k1 & r1 & d1 & s1); auto; [lia|now rewrite ea|].
    destruct (split_comp a1 k u v) as (a11 & a12 & -> & c11 & c12 & k11 & r11 & d11 & s11); auto; [now rewrite r1|].
    destruct (split_comp b k (comp 0 u f) (comp 0 v f)) as (b1 & b2 & -> & c1' & c2' & k1' & r1' & d1' & s1'); auto; [lia|lia|now rewrite eb|].
    destruct (split_comp b1 0 u f) as (b11 & b12 & -> & c11' & c12' & k11' & r11' & d11' & s11'); auto; [lia|lia|now rewrite r1'|].
    destruct (split_comp b2 0 v f) as (b21 & b22 & -> & c21' & c22' & k21' & r21' & d21' & s21'); auto; [lia|lia|].
    assert (b11 = a11) as -> by (apply raw_injective; auto; congruence). assert (b21 = a12) as -> by (apply raw_injective; auto; congruence).
    assert (b12 = a2) as -> by (apply raw_injective; auto; congruence). assert (b22 = a2) as -> by (apply raw_injective; auto; congruence).
    pose proof (raw_dim a11 c11) as q1. rewrite r11 in q1. clear - q1 d1 d11 one_ pos H H0. apply distribute_right; lia.
Qed.

(* ** Words over a context *)
Context (G : Ctx K) (ok : cell -> Prop).
Hypothesis variables : forall i A, lookup G i = Some A -> exists x, at_ x = (A, var i).
Hypothesis ok_exact : forall e, composites e -> ok (raw e) -> exact e.
Lemma word_raw c : word G c -> exists e, composites e /\ raw e = c.
Proof.
  induction 1 as [i A here|c _ [e [ce re]]|k c d cd _ [e [ce re]] _ [e' [ce' re']]].
  - destruct (variables i A here) as [x e]. now exists (Leaf x).
  - exists (One e). cbn [NormalFormSound.composites raw]. now rewrite re.
  - exists (Comp e e'). destruct cd as (lc & ld & thin). rewrite <- re, <- re' in *. rewrite !raw_dim in * by assumption. cbn [NormalFormSound.composites raw]. split; [repeat split; auto; lia|].
    f_equal. lia.
Qed.
Theorem word_eq_nf c d : word_eq G ok c d -> forall a b, composites a -> composites b -> raw a = c -> raw b = d -> nf adim a = nf adim b.
Proof.
  induction 1 as [c w o|c d _ IH|c d e cd IH de IH'|c d wc wd oc od l|c d cd IH oc od|k c d c' d' lcd lcd' oc od cc IH dd IH']; intros a b ca cb ra rb.
  - f_equal. apply raw_injective; auto; congruence.
  - symmetry. now apply IH.
  - destruct (word_eq_ends _ _ _ _ cd) as [_ [wd _]]. destruct (word_raw _ wd) as [m [cm rm]]. rewrite (IH a m) by auto. now apply IH'.
  - eapply law_word; eauto; apply ok_exact; auto; congruence.
  - destruct (split_one a c ca (f_equal snd ra)) as (a0 & -> & r). destruct (split_one b d cb (f_equal snd rb)) as (b0 & -> & r'). cbn [nf]. f_equal. now apply IH.
  - pose proof lcd as (? & ? & _). pose proof lcd' as (? & ? & _).
    destruct (split_comp a k c d) as (a1 & a2 & -> & c1 & c2 & _ & r1 & _ & s1); auto; [now rewrite ra|].
    destruct (split_comp b k c' d') as (b1 & b2 & -> & c1' & c2' & _ & r1' & _ & s1'); auto; [now rewrite rb|].
    destruct (word_eq_ends _ _ _ _ dd) as [[wd _] [wd' _]]. destruct (word_raw _ wd) as [m [cm rm]]. destruct (word_raw _ wd') as [m' [cm' rm']].
    assert (a2 = m) as -> by (apply raw_injective; auto; congruence). assert (b2 = m') as -> by (apply raw_injective; auto; congruence).
    cbn [nf]. f_equal; [now apply IH|now apply IH'].
Qed.
End Raw.

(* ** Over a signature, and in the kernel *)
Section Units.
Context {K : Type}.
Lemma disk_same n : Words.disk (K := K) n = DesArity.disk n /\ globe (K := K) (fun i => i) n = DesArity.disk_ty n.
Proof.
  induction n as [|n [e1 e2]]; [split; reflexivity|]. cbn [Words.disk globe DesArity.disk DesArity.disk_ty]. rewrite e1, e2.
  replace (2 * n) with (n + n) by lia. replace (n + n + 1) with (S (n + n)) by lia. split; reflexivity.
Qed.
Lemma unit_side n : gray_side (Words.disk (K := K) n) (globe (fun i => i) n) (var (2 * n)) (var (2 * n)) = true.
Proof. destruct (disk_same n) as [-> ->]. replace (2 * n) with (n + n) by lia. apply DesIdentity.disk_identity_side. Qed.
End Units.

(* A context whose types are words: each variable is an atom, once, and the faces of
   its type are words. *)
Record word_context {K Atom : Type} (G : Ctx K) (at_ : Atom -> @cell K) (aface : bool -> Atom -> @expr Atom) : Type := {
  atom_var : forall x, { i | snd (at_ x) = var i /\ lookup G i = Some (fst (at_ x)) };
  every_var : forall i A, lookup G i = Some A -> exists x, at_ x = (A, var i);
  once : forall x y, snd (at_ x) = snd (at_ y) -> x = y;
  word_faces : forall l x, exact at_ (aface l x) /\ raw at_ (aface l x) = edge l (at_ x) }.

Section Signature.
Context (sig : Signature) (scoped : forall k, scoped_ty 0 (const_ty sig k)) (typed : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k)).
Local Abbreviation K := (constants sig).
Local Abbreviation tm := (wf_tm sig gray_side).
Lemma one_wf G (c : @cell K) : wf_ctx sig gray_side G -> typed_cell tm G c -> tm G (snd (one c)) (fst (one c)).
Proof.
  intros w tc. pose proof (disk_sub (wf_ctx sig gray_side) tm (wf_sub sig gray_side) (wf_sub_empty sig gray_side) (wf_sub_extend sig gray_side) G c w tc) as sub.
  unfold one, unit_type. cbn [fst snd]. assert (wd : wf_ctx sig gray_side (Words.disk (K := K) (cdim c))) by (apply pasting_wf; auto using disk_pasting).
  assert (top : tm (Words.disk (cdim c)) (var (2 * cdim c)) (globe (fun i => i) (cdim c))) by (apply wf_var; [exact wd|apply disk_lookup_top]).
  apply wf_coh; [apply disk_pasting|exact wd|now apply wf_arr|apply unit_side|exact sub].
Qed.
Context {Atom : Type} (at_ : Atom -> @cell K) (aface : bool -> Atom -> @expr Atom) (G : Ctx K) (w : wf_ctx sig gray_side G).
Definition in_sig (c : @cell K) : Prop := inhabited (tm G (snd c) (fst c)).
Theorem words_wf (faces : forall l x, exact at_ (aface l x) /\ raw at_ (aface l x) = edge l (at_ x)) (atoms : forall x, tm G (snd (at_ x)) (fst (at_ x))) e :
  composites (adim at_) e -> in_sig (raw at_ e) <-> exact at_ e.
Proof.
  intros cp. split.
  - intros [d]. refine (proj1 (typed_exact at_ tm G atoms (type_unique sig gray_side G) _ _ e _ cp d)).
    + intros D A s T c. now inversion c.
    + intros D A s T i C c found. inversion c; subst. eapply typed_sub_lookup; eassumption.
  - intros ex. constructor. refine (snd (raw_typed at_ aface faces tm G _ _ atoms e ex)).
    + intros k c d. now apply comp_wf.
    + intros c. now apply one_wf.
Qed.
Theorem equal_words (words : word_context G at_ aface) a b : composites (adim at_) a -> composites (adim at_) b ->
  word_eq G in_sig (raw at_ a) (raw at_ b) -> nf (adim at_) a = nf (adim at_) b.
Proof.
  intros ca cb e. destruct words as [av ev on fc].
  assert (atoms : forall x, tm G (snd (at_ x)) (fst (at_ x))) by (intros x; destruct (av x) as [i [v found]]; rewrite v; now apply wf_var).
  assert (one_ : forall x c, snd (at_ x) <> snd (one c)) by (intros x c0; destruct (av x) as [i [v _]]; rewrite v; discriminate).
  assert (comp_ : forall x k c d, k < cdim c -> k < cdim d -> snd (at_ x) <> snd (comp k c d)) by (intros x k c0 d0 _ _; destruct (av x) as [i [v _]]; rewrite v; discriminate).
  assert (ex : forall e, composites (adim at_) e -> in_sig (raw at_ e) -> exact at_ e) by (intros e0 cp; now apply words_wf).
  exact (word_eq_nf at_ aface fc on one_ comp_ G in_sig ev ex _ _ e a b ca cb eq_refl eq_refl).
Qed.
End Signature.

Section Kernel.
Context (sig : Signature) (kit : formers (constants sig)).
Local Abbreviation K := (constants sig).
Local Abbreviation okctx := (ok_ctx sig kit). Local Abbreviation oktm := (ok_tm sig kit).
Lemma bare_disk n : bare_ctx (Words.disk (K := K) n).
Proof. induction n as [|n IH]; cbn [Words.disk bare_ctx]; repeat split; auto using bare_globe. Qed.
Lemma one_ok w G (c : @cell K) : okctx w G -> typed_cell (oktm w) G c -> oktm w G (snd (one c)) (fst (one c)).
Proof.
  intros wf tc. assert (nil : forall w G, okctx w G -> ok_sub sig kit w G sub_empty empty []) by (intros; now apply ok_nil).
  assert (snoc : forall w G s D t A, ok_sub sig kit w G s D [] -> oktm w G t (subst_ty A s) -> ok_sub sig kit w G (sub_extend s t) (extend D A) [])
    by (intros; now apply ok_snoc).
  pose proof (disk_sub (okctx w) (oktm w) (fun G s D => ok_sub sig kit w G s D []) (nil w) (snoc w) G c wf tc) as sub.
  unfold one, unit_type. cbn [fst snd]. assert (wd : forall w, okctx w (Words.disk (K := K) (cdim c))) by (intros; apply pasting_ok, disk_pasting).
  assert (top : forall w, oktm w (Words.disk (cdim c)) (var (2 * cdim c)) (globe (fun i => i) (cdim c))) by (intros; apply ok_var; [apply wd|apply disk_lookup_top]).
  apply ok_coh; [apply disk_pasting|apply wd|now apply ok_arr| |exact sub].
  rewrite bare_side; [apply unit_side|apply bare_disk|]. cbn. auto using bare_globe.
Qed.
Context {Atom : Type} (at_ : Atom -> @cell K) (aface : bool -> Atom -> @expr Atom) (w : world K) (G : Ctx K) (wf : okctx w G).
Definition in_kernel (c : @cell K) : Prop := inhabited (oktm w G (snd c) (fst c)).
Theorem words_ok (faces : forall l x, exact at_ (aface l x) /\ raw at_ (aface l x) = edge l (at_ x)) (atoms : forall x, oktm w G (snd (at_ x)) (fst (at_ x))) e :
  composites (adim at_) e -> in_kernel (raw at_ e) <-> exact at_ e.
Proof.
  intros cp. split.
  - intros [d]. refine (proj1 (typed_exact at_ (oktm w) G atoms (fun t A B => ok_unique sig kit w w G t A B) _ _ e _ cp d)).
    + intros D A s T c. now inversion c.
    + intros D A s T i C c found. inversion c; subst. eapply ok_lookup_sub; [eassumption| |exact found]. eapply ok_ctx_closed. eassumption.
  - intros ex. constructor. refine (snd (raw_typed at_ aface faces (oktm w) G _ _ atoms e ex)).
    + intros k c d. now apply comp_ok.
    + intros c. now apply one_ok.
Qed.
Theorem equal_words_ok (words : word_context G at_ aface) a b : composites (adim at_) a -> composites (adim at_) b ->
  word_eq G in_kernel (raw at_ a) (raw at_ b) -> nf (adim at_) a = nf (adim at_) b.
Proof.
  intros ca cb e. destruct words as [av ev on fc].
  assert (atoms : forall x, oktm w G (snd (at_ x)) (fst (at_ x))) by (intros x; destruct (av x) as [i [v found]]; rewrite v; now apply ok_var).
  assert (one_ : forall x c, snd (at_ x) <> snd (one c)) by (intros x c0; destruct (av x) as [i [v _]]; rewrite v; discriminate).
  assert (comp_ : forall x k c d, k < cdim c -> k < cdim d -> snd (at_ x) <> snd (comp k c d)) by (intros x k c0 d0 _ _; destruct (av x) as [i [v _]]; rewrite v; discriminate).
  assert (ex : forall e, composites (adim at_) e -> in_kernel (raw at_ e) -> exact at_ e) by (intros e0 cp; now apply words_ok).
  exact (word_eq_nf at_ aface fc on one_ comp_ G in_kernel ev ex _ _ e a b ca cb eq_refl eq_refl).
Qed.
End Kernel.
