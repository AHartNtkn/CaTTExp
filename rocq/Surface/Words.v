From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Weakening Subst.
Import ListNotations.

(* Composites, whiskers and identities as raw terms, and the equations (A), (U)
   and (D₀) of notes/surface-faithfulness.md §1.

   A cell is a term with its type. The composite of a p-cell c and a q-cell d
   along their common k-boundary (k < p, q) is one coherence over two disks
   glued along a k-cell. When p and q differ, it is a whiskering. *)
Section Words.
Context {K : Type}.
Local Abbreviation Ty := (Ty K). Local Abbreviation Tm := (Tm K).
Local Abbreviation Sub := (Sub K). Local Abbreviation Ctx := (Ctx K).

Definition cell : Type := Ty * Tm.
Definition cdim (c : cell) := dim K (fst c).

(* The boundary of a cell, from below: source and target in each dimension *)
Fixpoint boundary (A : Ty) : list Tm :=
  match A with star => [] | arr B t u => boundary B ++ [t; u] end.
Definition tower (c : cell) : list Tm := boundary (fst c) ++ [snd c].
Fixpoint of_list (ts : list Tm) (s : Sub) : Sub :=
  match ts with [] => s | t :: ts => of_list ts (sub_extend s t) end.

(* ** Two disks glued along a k-cell

   The variables of the first disk come first: 2i and 2i+1 are its i-source and
   i-target, and 2p is its top cell. The second disk shares the variables below
   dimension k, and its k-source is the k-target of the first. The list below
   gives the i-sources, i-targets and the top cell of the second disk. *)
Definition right_variable k p i := if Nat.ltb i (2 * k) then i
  else if Nat.eqb i (2 * k) then 2 * k + 1 else 2 * p + (i - 2 * k).

(* The type of a cell of dimension n whose boundary is given by a naming *)
Fixpoint globe (name : nat -> nat) n : Ty :=
  match n with
  | 0 => star
  | S n => arr (globe name n) (var (name (2 * n))) (var (name (2 * n + 1)))
  end.

Fixpoint disk n : Ctx :=
  match n with
  | 0 => extend empty star
  | S n => extend (extend (disk n) (globe (fun i => i) n)) (globe (fun i => i) (S n))
  end.

(* The first disk, then the cells of the second one of dimension > k with the
   k-target below them: t_k, s_(k+1), t_(k+1), …, top *)
Fixpoint glued_from k p n : Ctx :=
  match n with
  | 0 => disk p
  | S n => extend (extend (glued_from k p n) (globe (right_variable k p) (k + n)))
                  (globe (right_variable k p) (S (k + n)))
  end.
Definition glued k p q := glued_from k p (q - k).

Definition disk_names n (top : nat) : list Tm := map var (seq 0 (2 * n) ++ [top]).
Definition glue_sub k (xs ys : list Tm) : Sub := of_list (xs ++ skipn (2 * k + 1) ys) sub_empty.

(* The faces of the longer cells of the two. Side 0 is the source, 1 the target. *)
Definition first_face p q := if Nat.ltb p q then p else p - 1.
Definition second_face p q := if Nat.ltb q p then q else q - 1.
Definition face_sub k p q side : Sub :=
  let p' := first_face p q in let q' := second_face p q in
  let top' := if Nat.ltb p q then 2 * p else 2 * p' + side in
  let top'' := if Nat.ltb q p then 2 * q else 2 * q' + side in
  glue_sub k (disk_names p' top')
    (map (fun i => var (right_variable k p i)) (seq 0 (2 * q') ++ [top''])).

(* The type of the composite, by recursion on p + q *)
Fixpoint composite_type fuel k p q : Ty :=
  match fuel with
  | 0 => star
  | S fuel =>
      if Nat.eqb p (S k) && Nat.eqb q (S k)
      then arr (globe (fun i => i) k) (var (2 * k)) (var (right_variable k p (2 * k + 1)))
      else let p' := first_face p q in let q' := second_face p q in
        let A := composite_type fuel k p' q' in
        let face side := coh (glued k p' q') A (face_sub k p q side) in
        arr (subst_ty A (face_sub k p q 0)) (face 0) (face 1)
  end.
Definition glued_type k p q := composite_type (p + q) k p q.

Definition comp k (c d : cell) : cell :=
  let s := glue_sub k (tower c) (tower d) in
  let A := glued_type k (cdim c) (cdim d) in
  (subst_ty A s, coh (glued k (cdim c) (cdim d)) A s).

(* The identity on a cell *)
Definition unit_type n : Ty := arr (globe (fun i => i) n) (var (2 * n)) (var (2 * n)).
Definition one (c : cell) : cell :=
  let s := of_list (tower c) sub_empty in
  (subst_ty (unit_type (cdim c)) s, coh (disk (cdim c)) (unit_type (cdim c)) s).

(* The k-dimensional source and target of a cell of higher dimension *)
Fixpoint face_type (A : Ty) n : Ty :=
  match n, A with S n, arr B _ _ => face_type B n | _, _ => A end.
Definition face (last : bool) k (c : cell) : cell :=
  match face_type (fst c) (cdim c - S k) with
  | arr B t u => (B, if last then u else t)
  | star => c
  end.

(* ** Substitution *)
Definition subst_cell (c : cell) (s : Sub) : cell := (subst_ty (fst c) s, subst_tm K (snd c) s).

Lemma dim_subst A s : dim K (subst_ty A s) = dim K A.
Proof. induction A as [|A IH t u]; cbn; congruence. Qed.
Lemma cdim_subst c s : cdim (subst_cell c s) = cdim c.
Proof. apply dim_subst. Qed.

Lemma boundary_subst A s : boundary (subst_ty A s) = map (fun t => subst_tm K t s) (boundary A).
Proof. induction A as [|A IH t u]; [reflexivity|]. cbn. now rewrite IH, map_app. Qed.
Lemma tower_subst c s : tower (subst_cell c s) = map (fun t => subst_tm K t s) (tower c).
Proof. unfold tower. cbn. now rewrite boundary_subst, map_app. Qed.

Lemma of_list_compose ts r s :
  compose K (of_list ts r) s = of_list (map (fun t => subst_tm K t s) ts) (compose K r s).
Proof. revert r. induction ts as [|t ts IH]; intros r; [reflexivity|]. cbn. now rewrite IH. Qed.

Lemma of_list_len ts r : sub_len K (of_list ts r) = length ts + sub_len K r.
Proof. revert r. induction ts as [|t ts IH]; intros r; [reflexivity|]. cbn. rewrite IH. cbn. lia. Qed.

Lemma glue_sub_subst k xs ys s :
  compose K (glue_sub k xs ys) s =
  glue_sub k (map (fun t => subst_tm K t s) xs) (map (fun t => subst_tm K t s) ys).
Proof. unfold glue_sub. now rewrite of_list_compose, map_app, skipn_map. Qed.

Lemma boundary_length A : length (boundary A) = 2 * dim K A.
Proof. induction A as [|A IH t u]; [reflexivity|]. cbn. rewrite length_app, IH. cbn. lia. Qed.
Lemma tower_length c : length (tower c) = 2 * cdim c + 1.
Proof. unfold tower. rewrite length_app, boundary_length. reflexivity. Qed.

(* ** The composite and the identity commute with substitution *)
Lemma globe_scoped name N n : (forall i, i < 2 * n -> name i < N) -> scoped_ty N (globe name n).
Proof.
  induction n as [|n IH]; intros below; cbn [globe scoped_ty scoped_tm]; [exact I|].
  split; [apply IH; intros; apply below; lia|]. split; apply below; lia.
Qed.

Lemma of_list_scoped N ts r :
  Forall (scoped_tm N) ts -> scoped_sub N r -> scoped_sub N (of_list ts r).
Proof.
  intros all. revert r. induction all as [|t ts here all IH]; intros r ok; [exact ok|].
  cbn. apply IH. split; assumption.
Qed.

Lemma glue_sub_len k xs ys : sub_len K (glue_sub k xs ys) = length xs + (length ys - (2 * k + 1)).
Proof. unfold glue_sub. rewrite of_list_len, length_app, length_skipn. cbn [sub_len]. lia. Qed.

Lemma right_variable_below k p q i :
  k < p -> k < q -> i <= 2 * q -> right_variable k p i < 2 * p + 1 + 2 * (q - k).
Proof.
  intros kp kq bound. unfold right_variable.
  destruct (Nat.ltb_spec i (2 * k)); [lia|]. destruct (Nat.eqb_spec i (2 * k)); lia.
Qed.

Lemma Forall_skipn {X} (P : X -> Prop) n xs : Forall P xs -> Forall P (skipn n xs).
Proof.
  rewrite !Forall_forall. intros all x here. apply all.
  rewrite <- (firstn_skipn n xs). apply in_app_iff. now right.
Qed.

Lemma first_face_below p q : first_face p q <= p.
Proof. unfold first_face. destruct (Nat.ltb p q); lia. Qed.
Lemma second_face_below p q : second_face p q <= q.
Proof. unfold second_face. destruct (Nat.ltb q p); lia. Qed.

Lemma face_sub_scoped k p q side : k < p -> k < q -> side < 2 ->
  scoped_sub (2 * p + 1 + 2 * (q - k)) (face_sub k p q side).
Proof.
  intros kp kq two. unfold face_sub, glue_sub. apply of_list_scoped; [|exact I].
  pose proof (first_face_below p q) as below. pose proof (second_face_below p q) as below'.
  apply Forall_app. split.
  - unfold disk_names. rewrite Forall_map, Forall_app. split.
    + apply Forall_forall. intros i here. apply in_seq in here. cbn [scoped_tm]. lia.
    + constructor; [|constructor]. cbn [scoped_tm]. unfold first_face.
      destruct (Nat.ltb p q); lia.
  - apply Forall_skipn. rewrite Forall_map, Forall_app. split.
    + apply Forall_forall. intros i here. apply in_seq in here. cbn [scoped_tm].
      apply right_variable_below; lia.
    + constructor; [|constructor]. cbn [scoped_tm]. apply right_variable_below; [lia|lia|].
      unfold second_face. destruct (Nat.ltb q p); lia.
Qed.

Lemma face_sub_len k p q side : k < p -> k < q -> k < first_face p q -> k < second_face p q ->
  sub_len K (face_sub k p q side) = 2 * first_face p q + 1 + 2 * (second_face p q - k).
Proof.
  intros. unfold face_sub, disk_names. rewrite glue_sub_len, !length_map, !length_app, !length_seq.
  cbn [length]. lia.
Qed.

(* One step of the recursion on composite types *)
Definition stacked_type k p : Ty :=
  arr (globe (fun i => i) k) (var (2 * k)) (var (right_variable k p (2 * k + 1))).
Definition faces_type fuel k p q : Ty :=
  let A := composite_type fuel k (first_face p q) (second_face p q) in
  let face side := coh (glued k (first_face p q) (second_face p q)) A (face_sub k p q side) in
  arr (subst_ty A (face_sub k p q 0)) (face 0) (face 1).

Lemma composite_type_step fuel k p q : k < p -> k < q ->
  p = S k /\ q = S k /\ composite_type (S fuel) k p q = stacked_type k p \/
  k < first_face p q /\ k < second_face p q /\ composite_type (S fuel) k p q = faces_type fuel k p q.
Proof.
  intros kp kq. cbn [composite_type].
  destruct (Nat.eqb_spec p (S k)) as [ep|np]; destruct (Nat.eqb_spec q (S k)) as [eq|nq];
    cbn [andb]; [left; repeat split; assumption|right..];
    (split; [unfold first_face; destruct (Nat.ltb_spec p q); lia|]);
    (split; [unfold second_face; destruct (Nat.ltb_spec q p); lia|reflexivity]).
Qed.

Lemma composite_scoped fuel k p q : k < p -> k < q ->
  scoped_ty (2 * p + 1 + 2 * (q - k)) (composite_type fuel k p q).
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q kp kq; [exact I|].
  destruct (composite_type_step fuel k p q kp kq) as [(-> & -> & ->)|(one & two & ->)].
  - cbn [stacked_type scoped_ty scoped_tm]. split; [apply globe_scoped; intros; lia|].
    split; [lia|apply right_variable_below; lia].
  - cbn [faces_type scoped_ty scoped_tm]. split; [|split; apply face_sub_scoped; lia].
    apply (proj1 (subst_scoped _ _ (face_sub_scoped k p q 0 kp kq ltac:(lia)))).
    rewrite face_sub_len by lia. now apply IH.
Qed.

(* The dimension of a composite, an identity and a face *)
Lemma dim_globe name n : dim K (globe name n) = n.
Proof. induction n; cbn; congruence. Qed.

Lemma dim_composite fuel k p q : k < p -> k < q -> p + q <= fuel ->
  dim K (composite_type fuel k p q) = Nat.max p q.
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q kp kq enough; [lia|].
  destruct (composite_type_step fuel k p q kp kq) as [(-> & -> & ->)|(one & two & ->)].
  - cbn [stacked_type dim]. rewrite dim_globe. lia.
  - cbn [faces_type dim]. rewrite dim_subst. revert one two. unfold first_face, second_face.
    destruct (Nat.ltb_spec p q); destruct (Nat.ltb_spec q p); intros; rewrite IH by lia; lia.
Qed.

Lemma cdim_comp k c d : k < cdim c -> k < cdim d -> cdim (comp k c d) = Nat.max (cdim c) (cdim d).
Proof.
  intros. unfold comp, cdim at 1. cbn [fst]. rewrite dim_subst. now apply dim_composite.
Qed.
Lemma cdim_one c : cdim (one c) = S (cdim c).
Proof. unfold one, cdim at 1. cbn [fst]. rewrite dim_subst. cbn. now rewrite dim_globe. Qed.

Lemma comp_subst k c d s : k < cdim c -> k < cdim d ->
  subst_cell (comp k c d) s = comp k (subst_cell c s) (subst_cell d s).
Proof.
  intros kp kq. unfold subst_cell at 1, comp. cbn [fst snd]. cbn [subst_tm].
  rewrite !cdim_subst, !tower_subst, <- glue_sub_subst. f_equal. apply subst_ty_assoc.
  rewrite glue_sub_len, !tower_length.
  replace (2 * cdim d + 1 - (2 * k + 1)) with (2 * (cdim d - k)) by lia. now apply composite_scoped.
Qed.

Lemma one_subst c s : subst_cell (one c) s = one (subst_cell c s).
Proof.
  unfold subst_cell at 1, one. cbn [fst snd]. cbn [subst_tm].
  rewrite !cdim_subst, tower_subst. change sub_empty with (compose K sub_empty s) at 3 4.
  rewrite <- of_list_compose. f_equal. apply subst_ty_assoc.
  rewrite of_list_len, tower_length. cbn [sub_len unit_type scoped_ty scoped_tm].
  split; [apply globe_scoped; intros|split]; lia.
Qed.

Lemma face_type_subst A s n : face_type (subst_ty A s) n = subst_ty (face_type A n) s.
Proof. revert A. induction n as [|n IH]; intros [|A t u]; cbn; auto. Qed.

Lemma face_subst last k c s : subst_cell (face last k c) s = face last k (subst_cell c s).
Proof.
  unfold face. rewrite cdim_subst. cbn [fst subst_cell]. rewrite face_type_subst.
  destruct (face_type (fst c) _); cbn; [reflexivity|]. now destruct last.
Qed.

(* ** The equations

   A word has two kinds of composites along dimension k: of two (k+1)-cells, and
   of a (k+1)-cell with a cell of higher dimension, which is a whiskering. T has
   no coherence for the horizontal composite of two cells of dimension ≥ 2 along a
   0-cell. Its other composites of two higher cells are not words of the note. *)
Definition composable k (c d : cell) :=
  k < cdim c /\ k < cdim d /\ (cdim c = S k \/ cdim d = S k).

Lemma composable_subst k c d s : composable k (subst_cell c s) (subst_cell d s) <-> composable k c d.
Proof. unfold composable. now rewrite !cdim_subst. Qed.

(* The laws hold as they stand for raw cells. Whether the composites are defined,
   that is, whether the boundaries fit, is a matter of typing. *)
Inductive law : cell -> cell -> Prop :=
(* (A), for every k and all dimensions above k *)
| law_assoc k c d e :
    composable k c d -> composable k d e -> composable k (comp k c d) e -> composable k c (comp k d e) ->
    law (comp k (comp k c d) e) (comp k c (comp k d e))
(* (U): 1 ∗ₖ x = x = x ∗ₖ 1, for the identity on the k-face of x *)
| law_unit_left k c : composable k (one (face false k c)) c -> law (comp k (one (face false k c)) c) c
| law_unit_right k c : composable k c (one (face true k c)) -> law (comp k c (one (face true k c))) c
(* (U): a whiskered identity is an identity *)
| law_whisker_right k c d : composable k c d -> composable k (one c) d -> cdim d <= cdim c ->
    law (comp k (one c) d) (one (comp k c d))
| law_whisker_left k c d : composable k c d -> composable k c (one d) -> cdim c <= cdim d ->
    law (comp k c (one d)) (one (comp k c d))
(* (D₀), for a 1-cell f and k ≥ 1, and its mirror image *)
| law_distribute_left k f a b : 0 < k -> cdim f = 1 -> composable k a b ->
    law (comp 0 f (comp k a b)) (comp k (comp 0 f a) (comp 0 f b))
| law_distribute_right k f a b : 0 < k -> cdim f = 1 -> composable k a b ->
    law (comp 0 (comp k a b) f) (comp k (comp 0 a f) (comp 0 b f)).

Lemma law_subst c d s : law c d -> law (subst_cell c s) (subst_cell d s).
Proof.
  intros l. destruct l as [k c d e cd de l r|k c ok|k c ok|k c d cd ok le|k c d cd ok le
    |k f a b pos one ab|k f a b pos one ab].
  - pose proof cd as (? & ? & _). pose proof de as (? & ? & _).
    pose proof l as (? & ? & _). pose proof r as (? & ? & _).
    rewrite !comp_subst by assumption. constructor; rewrite <- ?comp_subst by assumption;
      now apply composable_subst.
  - pose proof ok as (? & ? & _). rewrite comp_subst, one_subst, face_subst by assumption.
    constructor. rewrite <- face_subst, <- one_subst. now apply composable_subst.
  - pose proof ok as (? & ? & _). rewrite comp_subst, one_subst, face_subst by assumption.
    constructor. rewrite <- face_subst, <- one_subst. now apply composable_subst.
  - pose proof cd as (? & ? & _). pose proof ok as (? & ? & _).
    rewrite comp_subst, !one_subst, comp_subst by assumption.
    constructor; rewrite <- ?one_subst, ?cdim_subst; try apply composable_subst; assumption.
  - pose proof cd as (? & ? & _). pose proof ok as (? & ? & _).
    rewrite comp_subst, !one_subst, comp_subst by assumption.
    constructor; rewrite <- ?one_subst, ?cdim_subst; try apply composable_subst; assumption.
  - pose proof ab as (? & ? & _).
    assert (0 < cdim (comp k a b)) by (rewrite cdim_comp; lia).
    assert (k < cdim (comp 0 f a)) by (rewrite cdim_comp; lia).
    assert (k < cdim (comp 0 f b)) by (rewrite cdim_comp; lia).
    rewrite !comp_subst by lia. constructor; rewrite ?cdim_subst; try apply composable_subst; assumption.
  - pose proof ab as (? & ? & _).
    assert (0 < cdim (comp k a b)) by (rewrite cdim_comp; lia).
    assert (k < cdim (comp 0 a f)) by (rewrite cdim_comp; lia).
    assert (k < cdim (comp 0 b f)) by (rewrite cdim_comp; lia).
    rewrite !comp_subst by lia. constructor; rewrite ?cdim_subst; try apply composable_subst; assumption.
Qed.

(* ** Words over given atoms, and their equality *)
Definition variable (G : Ctx) (c : cell) : Prop := exists i, snd c = var i /\ lookup G i = Some (fst c).
Section Atoms.
Context (atom : cell -> Prop).
Inductive word : cell -> Prop :=
| word_atom c : atom c -> word c
| word_one c : word c -> word (one c)
| word_comp k c d : composable k c d -> word c -> word d -> word (comp k c d).

(* Words equal by (A), (U) and (D₀). Every word in a chain is required to satisfy
   ok, which is typing in T in the use below. *)
Inductive word_eq (ok : cell -> Prop) : cell -> cell -> Prop :=
| word_refl c : word c -> ok c -> word_eq ok c c
| word_sym c d : word_eq ok c d -> word_eq ok d c
| word_trans c d e : word_eq ok c d -> word_eq ok d e -> word_eq ok c e
| word_law c d : word c -> word d -> ok c -> ok d -> law c d -> word_eq ok c d
| word_eq_one c d : word_eq ok c d -> ok (one c) -> ok (one d) -> word_eq ok (one c) (one d)
| word_eq_comp k c d c' d' : composable k c d -> composable k c' d' ->
    ok (comp k c d) -> ok (comp k c' d') ->
    word_eq ok c c' -> word_eq ok d d' -> word_eq ok (comp k c d) (comp k c' d').

Lemma word_eq_ends ok c d : word_eq ok c d -> (word c /\ ok c) /\ (word d /\ ok d).
Proof. induction 1; intuition (constructor; assumption). Qed.
End Atoms.
End Words.
