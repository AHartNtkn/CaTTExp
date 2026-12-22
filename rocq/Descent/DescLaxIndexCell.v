(** * DESC₀ over an unmarked (lax) index 2-cell: the finite shadow

    Port of [src/CaTTExp/Descent/DescLaxIndexCell.agda] (spec §9.2,
    ledger S59 (E); [notes/desc-by-construction.md];
    [notes/archive/reviews/desc-lax-index-cell-check-2026-12-22.md];
    found in the r4 answer, [notes/archive/conjectures/answered/invertibility-cores-definability-r4-analysis-2026-12-22.md]).

    The index is the walking 2-cell [v : f ⇒ g : x → y], nothing marked,
    γ constant at ⊤, so [S = D²]. Take [E_x = I] (the walking arrow) and
    [E_y = D²]: objects 0, 1, parallel arrows [r, s : 0 → 1], one 2-cell
    [β : r ⇒ s]. A datum is a square in [D²]: top [E_g], bottom [E_f],
    the two sides (the components of [E_v] at the ends of [I]), and a
    filler [bottom ∘ left ⇒ right ∘ top] (the naturality cell at the
    arrow of [I]).

    - The old clause (any lax cell over γ(v)) accepts every square with a
      filler: the maps [I ⊗ I → D²], 14 of them.
    - The new clause ([E_v : D¹ × E_x → E_y]) accepts the squares with an
      invertible filler: the maps [I × I → D²], 10 of them. These are the
      commuting squares, because [D²] has no non-identity invertible
      2-cell.
    - A restriction of a fibration over [D²] has a natural (so commuting)
      square, modelled as a square with a proof that it commutes.

    Proved: [count_lax], [count_pseudo], [count_all], [complete],
    [pseudo_is_commuting], [bad_old], [bad_not_new], [restr_new],
    [inv_arrow_id], [no_glue], [no_glue_ends].

    Scope (not hidden): a shadow of the rule at one index, γ = ⊤, in a
    finite strict fibre; the restriction is modelled by hand; "isomorphic
    data are equal" (framed poles, [inv_arrow_id], [inv_fill]) is argued
    and not formalized, so [no_glue] is stated with equality and
    [no_glue_ends] with the ends only. The general [Fib(S) ≃ Desc^μ] is
    on paper. *)

From Stdlib Require Import Bool List.
Import ListNotations.

Inductive Ob := o0 | o1.

(** Arrows of [D²]: the identities [i], [j] and the parallel arrows [r], [s]. *)
Inductive Arr := i | j | r | s.

Definition src (a : Arr) : Ob := match a with j => o1 | _ => o0 end.
Definition tgt (a : Arr) : Ob := match a with i => o0 | _ => o1 end.

Definition eqO (x y : Ob) : bool :=
  match x, y with o0, o0 | o1, o1 => true | _, _ => false end.

Definition eqA (a b : Arr) : bool :=
  match a, b with i, i | j, j | r, r | s, s => true | _, _ => false end.

(** [comp after before], for composable arrows: identities are units, and
    no two non-identity arrows are composable. *)
Definition comp (a b : Arr) : Arr :=
  match a, b with
  | _, i | _, j => a
  | i, _ | j, _ => b
  | _, _ => a
  end.

(** 2-cells between parallel arrows: identities, and [β : r ⇒ s]. *)
Definition fill (a b : Arr) : bool :=
  match a, b with i, i | j, j | r, r | s, s | r, s => true | _, _ => false end.

(** A 2-cell is invertible iff there is one back ([D²] is locally posetal). *)
Lemma inv_fill a b : (fill a b && fill b a) = eqA a b.
Proof. destruct a, b; reflexivity. Qed.

Record Sq := sq { top : Arr; bottom : Arr; left : Arr; right : Arr }.

Definition ends (q : Sq) : bool :=
  eqO (src (left q)) (src (top q)) && eqO (tgt (left q)) (src (bottom q))
  && eqO (src (right q)) (tgt (top q)) && eqO (tgt (right q)) (tgt (bottom q)).

Definition srcCell (q : Sq) := comp (bottom q) (left q).
Definition tgtCell (q : Sq) := comp (right q) (top q).

(** Old clause: any filler in the given direction (a lax cell). *)
Definition lax (q : Sq) : bool := ends q && fill (srcCell q) (tgtCell q).

(** New clause: a map [D¹ × I → D²], i.e. an invertible filler. *)
Definition pseudo (q : Sq) : bool :=
  ends q && (fill (srcCell q) (tgtCell q) && fill (tgtCell q) (srcCell q)).

Definition commutes (q : Sq) : bool := ends q && eqA (srcCell q) (tgtCell q).

Lemma pseudo_is_commuting q : pseudo q = commutes q.
Proof. unfold pseudo, commutes. now rewrite inv_fill. Qed.

Definition arrs := [i; j; r; s].

Definition allSq : list Sq :=
  flat_map (fun t => flat_map (fun b => flat_map (fun l =>
    map (fun ρ => sq t b l ρ) arrs) arrs) arrs) arrs.

Definition eqSq (q q' : Sq) : bool :=
  eqA (top q) (top q') && eqA (bottom q) (bottom q')
  && eqA (left q) (left q') && eqA (right q) (right q').

(** Every square occurs in the enumeration, so the counts are of all squares. *)
Lemma complete t b l ρ : existsb (eqSq (sq t b l ρ)) allSq = true.
Proof. destruct t, b, l, ρ; vm_compute; reflexivity. Qed.

(** No duplicates: each square occurs exactly once. *)
Lemma unique t b l ρ : length (filter (eqSq (sq t b l ρ)) allSq) = 1.
Proof. destruct t, b, l, ρ; vm_compute; reflexivity. Qed.

Lemma count_all : length allSq = 256.
Proof. vm_compute; reflexivity. Qed.

Lemma count_lax : length (filter lax allSq) = 14.
Proof. vm_compute; reflexivity. Qed.

Lemma count_pseudo : length (filter pseudo allSq) = 10.
Proof. vm_compute; reflexivity. Qed.

(** The bad datum: [E_g = top = s], [E_f = bottom = r], identity sides,
    filler [β]. *)
Definition bad := sq s r i j.

Lemma bad_old : lax bad = true.
Proof. reflexivity. Qed.

Lemma bad_not_new : pseudo bad = false.
Proof. reflexivity. Qed.

(** A restriction: [E_v] is transport along the base 2-cell, a functor in
    the fibre, so its square is natural, here commuting. *)
Record Restr := { square : Sq; natural : commutes square = true }.

Lemma restr_new (t : Restr) : pseudo (square t) = true.
Proof. rewrite pseudo_is_commuting. apply natural. Qed.

(** Invertible arrows of [D²] are identities. *)
Definition idAt (o : Ob) : Arr := match o with o0 => i | o1 => j end.

Definition invArr (a : Arr) : Prop :=
  exists b, eqA (comp b a) (idAt (src a)) = true
         /\ eqA (comp a b) (idAt (tgt a)) = true
         /\ eqO (tgt a) (src b) = true /\ eqO (tgt b) (src a) = true.

Definition isId (a : Arr) : bool := match a with i | j => true | _ => false end.

Lemma inv_arrow_id a : invArr a -> isId a = true.
Proof.
  intros [b [h1 [h2 [h3 h4]]]].
  destruct a, b; try reflexivity; discriminate.
Qed.

Lemma no_glue (t : Restr) : square t <> bad.
Proof.
  intro e. pose proof (restr_new t) as h. rewrite e in h. discriminate.
Qed.

Lemma no_glue_ends (t : Restr) : ~ (top (square t) = s /\ bottom (square t) = r).
Proof.
  destruct t as [[tp bt l ρ] nat]; simpl. intros [-> ->].
  destruct l, ρ; discriminate nat.
Qed.
