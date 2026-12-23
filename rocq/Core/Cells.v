(* The rules for t ≡ u as rows of a table (notes/kernel-without-marks.md §1.1):
   refl, induction on ≡ with its computation cell, and (path) with its
   comparison cell, for the two witnesses that the core has: inverse data, and
   "t is a coherence in the coherence case". Nothing computes.
   Core/CellsTyped.v states each rule for any context, with the usual premises. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst.
Import ListNotations.

(* [data] is the witness by inverse data, [cohs] the one by the coherence case.
   [co] marks the comparison cell. *)
Inductive cell_name := refl_name | ind_name (co : bool) | data_name (co : bool) | cohs_name (co : bool).
Definition cell_name_eqb a b := match a, b with
  | refl_name, refl_name => true
  | ind_name a, ind_name b | data_name a, data_name b | cohs_name a, cohs_name b => Bool.eqb a b
  | _, _ => false end.
Lemma cell_name_eqb_sound a b : cell_name_eqb a b = true -> a = b.
Proof. destruct a as [|[]|[]|[]], b as [|[]|[]|[]]; cbn; intros e; congruence. Qed.

Section Cells.
Context {K : Type} (cell : cell_name -> K).

(* The generic type of A's shape, over its generic boundary, and A's boundary as a substitution *)
Fixpoint sphere (A : Ty K) : Ctx K * Ty K * Sub K := match A with
  | star | tformer _ _ _ => (empty, star, sub_empty)
  | arr B t u => let '(P, G, s) := sphere B in
      (extend (extend P G) G, arr G (var (len P)) (var (S (len P))), sub_extend (sub_extend s t) u)
  | eqv B t u => let '(P, G, s) := sphere B in
      (extend (extend P G) G, eqv G (var (len P)) (var (S (len P))), sub_extend (sub_extend s t) u) end.
Definition poles A := fst (fst (sphere A)).
Definition generic A := snd (fst (sphere A)).
Definition boundary A := snd (sphere A).

Definition refl (A : Ty K) (a : Tm K) : Tm K := former (cell refl_name) (d_ty (generic A) d_nil) (sub_extend (boundary A) a).

(* Θ, b : B, c : a ≡ b *)
Definition motive_ctx (P : Ctx K) (B : Ty K) (a : Tm K) : Ctx K := extend (extend P B) (eqv B a (var (len P))).
Definition ind_ix P B a A : Data K := d_ctx P [] (d_ty B (d_tm a (d_ty A d_nil))).
Definition at_base (P : Ctx K) (B : Ty K) (a : Tm K) (A : Ty K) : Ty K :=
  subst_ty A (sub_extend (sub_extend (ids (len P)) a) (refl B a)).
Definition ind P B a A (s : Sub K) (d b c : Tm K) : Tm K :=
  former (cell (ind_name false)) (ind_ix P B a A) (sub_extend (sub_extend (sub_extend s d) b) c).
Definition ind_comp P B a A (s : Sub K) (d : Tm K) : Tm K := former (cell (ind_name true)) (ind_ix P B a A) (sub_extend s d).

(* p ; q for p : x → y and q : y → z, and 1_x, as coherences over the shape of A *)
Definition then_ctx (A : Ty K) : Ctx K := let G := generic A in let n := len (poles A) in
  extend (extend (extend (extend (extend (poles A) G) G) (arr G (var n) (var (S n)))) G) (arr G (var (S n)) (var (n + 3))).
Definition then_ (A : Ty K) (x y z p q : Tm K) : Tm K := let n := len (poles A) in
  coh (then_ctx A) (arr (generic A) (var n) (var (n + 3)))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary A) x) y) p) z) q).
Definition unit_ (A : Ty K) (x : Tm K) : Tm K := let n := len (poles A) in
  coh (extend (poles A) (generic A)) (arr (generic A) (var n) (var n)) (sub_extend (boundary A) x).

(* |c| : a → b for c : a ≡_A b, by induction *)
Definition bar (A : Ty K) (a b c : Tm K) : Tm K := let G := generic A in let n := len (poles A) in
  ind (extend (poles A) G) G (var n) (arr G (var n) (var (S n))) (sub_extend (boundary A) a) (unit_ A a) b c.

(* a b : A, t : a → b, s s' : b → a, l : s ; t ≡ 1_b, r : t ; s' ≡ 1_a *)
Definition data_ctx (G : Ty K) : Ctx K := let n := len (poles G) in
  let a := var n in let b := var (n + 1) in let t := var (n + 2) in
  extend (extend (extend (extend (extend (extend (extend (poles G) G) G) (arr G a b)) (arr G b a)) (arr G b a))
    (eqv (arr G b b) (then_ G b a b (var (n + 3)) t) (unit_ G b))) (eqv (arr G a a) (then_ G a b a t (var (n + 4))) (unit_ G a)).
Definition data_sub A (a b t s s' l r : Tm K) : Sub K :=
  sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary A) a) b) t) s) s') l) r.
Definition path A a b t s s' l r : Tm K := former (cell (data_name false)) (d_ty (generic A) d_nil) (data_sub A a b t s s' l r).
Definition path_co A a b t s s' l r : Tm K := former (cell (data_name true)) (d_ty (generic A) d_nil) (data_sub A a b t s s' l r).
Definition coh_path D A (s : Sub K) : Tm K := former (cell (cohs_name false)) (d_ctx D [] (d_ty A d_nil)) s.
Definition coh_path_co D A (s : Sub K) : Tm K := former (cell (cohs_name true)) (d_ctx D [] (d_ty A d_nil)) s.

Definition is_star (A : Ty K) := match A with star => true | _ => false end.
Context (eq_name : K -> K -> bool) (coherence_case : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Definition cell_rows (k : cell_name) (ix : Data K) : option (row K) := match k, ix with
  | refl_name, d_ty G d_nil => if eqb_ty K eq_name (generic G) G then
      Some {| premises := [is_ty (poles G) G]; arity := extend (poles G) G; result := eqv G (var (len (poles G))) (var (len (poles G))) |}
      else None
  | ind_name co, d_ctx P [] (d_ty B (d_tm a (d_ty A d_nil))) => let p := len P in
      let given := [is_ty P B; is_tm P a B; is_ty (motive_ctx P B a) A] in
      if is_star A || negb (of_cells B) then None else
      if co then if of_cells A then
        Some {| premises := given; arity := extend P (at_base P B a A);
          result := eqv (at_base P B a A) (ind P B a A (ids p) (var p) a (refl B a)) (var p) |} else None
      else Some {| premises := given; arity := extend (extend (extend P (at_base P B a A)) B) (eqv B a (var (p + 1)));
          result := subst_ty A (sub_extend (sub_extend (ids p) (var (p + 1))) (var (p + 2))) |}
  | data_name co, d_ty G d_nil => let n := len (poles G) in let a := var n in let b := var (n + 1) in
      if eqb_ty K eq_name (generic G) G && has_arrows G then
        Some {| premises := [is_ty (poles G) G]; arity := data_ctx G;
          result := if co then eqv (arr G a b) (bar G a b (former (cell (data_name false)) (d_ty G d_nil) (ids (n + 7)))) (var (n + 2))
                    else eqv G a b |}
      else None
  | cohs_name co, d_ctx D [] (d_ty (arr B t u) d_nil) =>
      if coherence_case D B t u then
        Some {| premises := [is_ty D B; is_tm D (coh D (arr B t u) (ids (len D))) (arr B t u)]; arity := D;
          result := if co then eqv (arr B t u) (bar B t u (coh_path D (arr B t u) (ids (len D)))) (coh D (arr B t u) (ids (len D)))
                    else eqv B t u |}
      else None
  | _, _ => None end.
End Cells.
