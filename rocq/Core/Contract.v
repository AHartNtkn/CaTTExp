(* The coherence rule over contexts with invertible cells
   (notes/invertible-cells-by-coherence.md §2): contraction, step (E) only.
   For c : u ≡_B y, or c : y ≡_B u, with y a variable of the context on which
   u does not depend, put y := u and c := refl_u. What is left is Γ₀, with
   κ : Δ's variables → terms over Γ₀.
   Contraction is a function, so it is decidable. Each step is checked: the
   remaining entries must stay in order (Γ₀ is scoped), and every term of κ
   must mention only variables of Γ₀. When a check fails the context does not
   contract (None), and the rule refuses it.
   The note lets entries be permuted when no dependency is broken. Here the
   order of Δ is kept, so x, z, h, y, f, g, c : f ; g ≡ h is refused, and the
   same context with h after g is accepted. Nothing is lost, since Δ can be
   written in that order. No theorem here says that Γ₀ and κ are typed: the
   rows of Core/Coherence.v ask Γ₀ ⊢ κ : Δ as a premise. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells.
Import ListNotations.

Section Contract.
Context {K : Type}.

(* Free variables *)
Fixpoint fv_tm (t : Tm K) : list nat := match t with
  | var i => [i] | coh _ _ s | former _ _ s => fv_sub s end
with fv_sub (s : Sub K) : list nat := match s with
  | sub_empty => [] | sub_extend s t => fv_sub s ++ fv_tm t end.
Fixpoint fv_ty (A : Ty K) : list nat := match A with
  | star => [] | arr B t u | eqv B t u => fv_ty B ++ fv_tm t ++ fv_tm u
  | tformer _ _ s => fv_sub s end.

Definition mem (x : nat) (xs : list nat) : bool := existsb (Nat.eqb x) xs.

(* The state: the entries kept so far (original level, type over original
   levels), and the variables put to a term. *)
Record state := { kept : list (nat * Ty K); put : list (nat * Tm K) }.

Fixpoint find_put (qs : list (nat * Tm K)) (j : nat) : option (Tm K) := match qs with
  | [] => None | (i, t) :: qs => if Nat.eqb i j then Some t else find_put qs j end.
(* The substitution of the state, on the first n levels *)
Fixpoint state_sub (qs : list (nat * Tm K)) (n : nat) : Sub K := match n with
  | 0 => sub_empty
  | S m => sub_extend (state_sub qs m) (match find_put qs m with Some t => t | None => var m end) end.
(* y := u, on n levels *)
Fixpoint point (y : nat) (u : Tm K) (n : nat) : Sub K := match n with
  | 0 => sub_empty | S m => sub_extend (point y u m) (if Nat.eqb m y then u else var m) end.

(* The variables that vs depend on, through the kept entries *)
Definition closure (ks : list (nat * Ty K)) (vs : list nat) : list nat :=
  fold_right (fun '(i, T) acc => if mem i acc then fv_ty T ++ acc else acc) vs ks.
Definition is_kept (ks : list (nat * Ty K)) (y : nat) : bool := existsb (fun '(i, _) => Nat.eqb i y) ks.
(* y is free for u: a kept variable on which u does not depend *)
Definition free_for (ks : list (nat * Ty K)) (t u : Tm K) : bool := match t with
  | var y => is_kept ks y && negb (mem y (closure ks (fv_tm u)))
  | _ => false end.
Definition level (t : Tm K) : nat := match t with var y => y | _ => 0 end.

(* refl_u at B: a coherence of the rule over the generic cell of B's shape *)
Context (mcoh : Ctx K -> Ty K -> Sub K -> Tm K).
Definition refl_at (B : Ty K) (u : Tm K) : Tm K := let n := len (poles B) in
  mcoh (extend (poles B) (generic B)) (eqv (generic B) (var n) (var n)) (sub_extend (boundary B) u).

(* One entry i : T (T already moved by the state) *)
Definition step (n : nat) (st : state) (i : nat) (T : Ty K) : state :=
  let keep := {| kept := kept st ++ [(i, T)]; put := put st |} in
  match T with
  | eqv B a b =>
      let '(a, b) := if free_for (kept st) a b && (negb (free_for (kept st) b a) || Nat.ltb (level b) (level a))
                     then (b, a) else (a, b) in
      if free_for (kept st) b a then
        let y := level b in let p := point y a n in
        {| kept := map (fun '(j, U) => (j, subst_ty U p)) (filter (fun '(j, _) => negb (Nat.eqb j y)) (kept st));
           put := map (fun '(j, t) => (j, subst_tm t p)) (put st) ++ [(y, a); (i, refl_at (subst_ty B p) a)] |}
      else keep
  | _ => keep end.

Fixpoint entries (G : Ctx K) : list (nat * Ty K) := match G with
  | empty => [] | extend G A => entries G ++ [(len G, A)] end.

Definition run (G : Ctx K) : state :=
  let n := len G in
  fold_left (fun st '(i, T) => step n st i (subst_ty T (state_sub (put st) n))) (entries G)
    {| kept := []; put := [] |}.

(* Renumbering: the j-th kept entry becomes variable j *)
Fixpoint position (ks : list (nat * Ty K)) (y : nat) : option nat := match ks with
  | [] => None | (i, _) :: ks => if Nat.eqb i y then Some 0 else option_map S (position ks y) end.
Definition rename (ks : list (nat * Ty K)) (n : nat) : Sub K :=
  (fix go m := match m with 0 => sub_empty | S m => sub_extend (go m)
     (match position ks m with Some p => var p | None => var m end) end) n.
(* Contract G: Γ₀, κ, and the original levels that Γ₀ keeps, in order *)
Definition contract (G : Ctx K) : option (Ctx K * Sub K * list nat) :=
  let n := len G in let st := run G in let ks := kept st in let r := rename ks n in
  let G0 := fold_left (fun G '(_, T) => extend G (subst_ty T r)) ks empty in
  let kappa := (fix go m := match m with 0 => sub_empty | S m => sub_extend (go m)
     (match position ks m with Some p => var p | None =>
        match find_put (put st) m with Some t => subst_tm t r | None => var m end end) end) n in
  let inside := forallb (fun '(_, T) => forallb (is_kept ks) (fv_ty T)) ks &&
                forallb (fun '(_, t) => forallb (is_kept ks) (fv_tm t)) (put st) in
  if inside && ctx_in G0 then Some (G0, kappa, map fst ks) else None.

End Contract.
