(* Two tools for maps into a last structure (spec/kernel-summary.md §6), in the kernel without marks.

   [natural]: let σ, τ be structures of a last signature E over a frame G, h : σ → τ a
   morphism, and Φ a construction that sends a structure to a map from its carrier to a fixed
   U. Then h ; Φ(τ) ≡ Φ(σ). It is one use of (nat), at C := (h ; Φ(τ) ≡ Φ(σ)), from the unit
   coherence 1 ; Φ(σ) ≡ Φ(σ). Nothing is said about the entries of E. With h the lift of σ to
   the last structure υ it computes [σ] ; Φ(υ), so a composite of two lifts is one lift.
   The frame is needed because Φ may use parameters that E does not have.

   [change]: a lift does not change, up to ≡, when its last entries k : f₁ → f₂ and
   r : M ≡ y ; k are replaced by k′ and r′ along κ : k ≡ k′ and ρ : (r, then κ) ≡ r′. It is
   the second form of the coherence rule, used twice.

   These are programs that write terms. The kernel's table checks the terms where they are used
   (Core/CocartesianEquiv.v, Core/InvertibleLiftEquiv.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.CocartesianForm.
Import ListNotations.

Section Lifts.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
(* The table's test of equal heads, which (unit) reads through the signature check *)
Context (same : K -> K -> bool) (mm : Multimap.mm_name -> K).
Local Notation Tm := (Tm K). Local Notation Ty := (Ty K). Local Notation Ctx := (Ctx K). Local Notation v := (@var K).
Local Notation under := (FibData.under cell).
Definition list_sub (l : list Tm) : Sub K := fold_left sub_extend l sub_empty.
Definition unit_l (a b x : Tm) : Tm := under [star; star; ob 0 1] (ob 0 1) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2)) (v 2) [a; b; x].
(* (nat) at C := (h ; Φ τ ≡ Φ σ), for a signature E with one carrier over its first q entries,
   where Φ sends a structure over the frame G to a map from its carrier to U. *)
Section Natural.
Context (q : nat) (E G : Ctx) (g : Sub K) (U : Tm) (Phi : list Tm -> Tm).
Let p := len G. Let m := len E - q.
Definition natural_C : Ty := eqv (hom (v p) U) (comp (v p) (v (p + m)) (v (p + m + m)) U (Phi (map v (seq (p + m) m)))) (Phi (map v (seq p m))).
Definition natural (sg ta h : list Tm) : Tm :=
  let s := list_sub (map v (seq 0 p) ++ sg) in
  former (st (mk_st s_nat true q 0)) (d_ctx E [] (d_ctx G [] (d_sub g (d_ty natural_C d_nil))))
    (list_sub (map v (seq 0 p) ++ sg ++ ta ++ h ++ [unit_l (nth 0 sg (v 0)) U (Phi sg)])).
End Natural.
(* The last structure and the lift to it with its cells, as lists of entries *)
Definition last_all (q : nat) (E : Ctx) (g : list Tm) : list Tm :=
  map (fun j => at_head st (if Nat.eqb j q then s_form else s_gen) false q j (sig_ix E) (list_sub g)) (seq q (len E - q)).
Definition last_lift (q : nat) (E : Ctx) (g sg : list Tm) : Tm := at_head st s_lift false q q (sig_ix E) (list_sub (g ++ sg)).
Definition last_lifts (q : nat) (E : Ctx) (g sg : list Tm) : list Tm :=
  map (fun j => at_head st (if Nat.eqb j q then s_lift else s_lift_cell) false q j (sig_ix E) (list_sub (g ++ sg))) (seq q (len E - q)).

(* x ≡ x′ gives y ; x ≡ y ; x′ *)
Definition cong_r (a b f g h y x x' q : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; cl 0 1 3 5; eqv (cl 0 1 3 5) (var 6) (var 7)]
    (cl 0 1 2 5) (cc 0 1 2 3 4 5 6) (cc 0 1 2 3 4 5 7) [a; b; f; g; y; h; x; x'; q].
(* r ≡ (r, then y ; refl) *)
Definition moved_r (a b f g h y x M r : Tm) : Tm :=
  let D := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; cl 0 1 2 5; eqv (cl 0 1 2 5) (v 7) (cc 0 1 2 3 4 5 6)] in
  under D (eqv (cl 0 1 2 5) (v 7) (cc 0 1 2 3 4 5 6)) (v 8)
    (trans_ cell (v 0) (v 1) (v 2) (v 5) (v 7) (cc 0 1 2 3 4 5 6) (cc 0 1 2 3 4 5 6) (v 8)
       (cong_r (v 0) (v 1) (v 2) (v 3) (v 5) (v 4) (v 6) (v 6) (refl_ cell (cl 0 1 3 5) (v 6)))) [a; b; f; g; y; h; x; M; r].

(* A last structure whose last two entries are k : f₁ → f₂ and r : M ≡ y ; k, both between maps
   W → X. P is its generic structure over a frame, with k at n and r at n + 1, and Psi k r the lift. *)
Section Change.
Context (P : Ctx) (Psi : Tm -> Tm -> Tm) (H : Ty) (W X f0 f1 f2 y M : Tm).
Let n := len P - 2. Let N := len P.
Let Bk := arr (hom W X) f1 f2.
Let Br (k : Tm) := eqv (arr (hom W X) f0 f2) M (comp2 W X f0 f1 y f2 k).
Definition with_k (k' kap : Tm) : Tm :=
  trans_ cell W X f0 f2 M (comp2 W X f0 f1 y f2 (v n)) (comp2 W X f0 f1 y f2 k') (v (S n)) (cong_r W X f0 f1 f2 y (v n) k' kap).
(* over P: r′ and ρ : r ≡ r′ give Psi k r ≡ Psi k r′ *)
Definition change_r (args : list Tm) (r' rho : Tm) : Tm :=
  let s := list_sub args in
  ind cell P (Br (v n)) (v (S n)) (eqv H (Psi (v n) (v (S n))) (Psi (v n) (v N))) false
    (list_sub (args ++ [r'; rho; subst_tm (refl_ cell H (Psi (v n) (v (S n)))) s])).
(* over P: k′ and κ : k ≡ k′ give Psi k r ≡ Psi k′ (r, then κ) *)
Definition change_k (k' kap : Tm) : Tm :=
  let rk := refl_ cell Bk (v n) in
  ind cell P Bk (v n) (eqv H (Psi (v n) (v (S n))) (Psi (v N) (with_k (v N) (v (S N))))) false
    (list_sub (map v (seq 0 N) ++ [k'; kap; change_r (map v (seq 0 N)) (with_k (v n) rk) (moved_r W X f0 f1 f2 y (v n) M (v (S n)))])).
(* both *)
Definition change (k' kap r' rho : Tm) : Tm :=
  let A := with_k k' kap in
  match H with
  | arr star a b => trans_eq cell a b (Psi (v n) (v (S n))) (Psi k' A) (Psi k' r') (change_k k' kap)
      (change_r (map v (seq 0 n) ++ [k'; A]) r' rho)
  | _ => v 0 end.
End Change.
(* x ≡ y, z ≡ y and z ≡ w give x ≡ w *)
Definition join (a b x y z w p q r : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 4) (v 3); eqv (ob 0 1) (v 4) (v 5)] (ob 0 1) (v 2) (v 5) [a; b; x; y; z; w; p; q; r].
(* υ as a lift is the identity *)
Definition last_unit (q : nat) (E : Ctx) (g : list Tm) : Tm := usual_unit_at st cell same mm false q q (sig_ix E) (list_sub g).
(* An element of a ≡ b from t : a → b with inverse data, and the cell |·| ≡ t *)
Definition inverse_of (a b t s l r : Tm) : Tm := eqv_of cell star (list_sub [a; b; t; s; s; l; r]).
Definition inverse_arrow (a b t s l r : Tm) : Tm := eqv_arrow cell star (list_sub [a; b; t; s; s; l; r]).
End Lifts.
