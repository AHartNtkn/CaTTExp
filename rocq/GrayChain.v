(* The side condition of (coh!) (sheet §4, notes/three-simplifications.md §1): a type over a
   pasting context has a coherence when the free structure on the context has exactly one cell
   of that type. Here for t → u with values given as chains: [one_chain G x y n s u] is the chain
   of generators of dimension n + 1 between the objects x and y with boundary u − s, when there
   is exactly one. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.
From CaTTExp Require Import Syntax GrayBasis.
Import ListNotations.
Local Open Scope Z_scope.

(* Chains with coefficients *)
Definition signed_chain := list (tuple * Z).
Fixpoint add (z : Z) (a : tuple) (r : signed_chain) : signed_chain := match r with
  | [] => [(a, z)] | (b, y) :: r => if tuple_eqb a b then (b, z + y) :: r else (b, y) :: add z a r end.
Fixpoint coef (r : signed_chain) (a : tuple) : Z := match r with [] => 0 | (b, y) :: r => if tuple_eqb a b then y else coef r a end.
Definition add_all z (xs : support) r := fold_right (add z) r xs.
Definition is_zero (r : signed_chain) := forallb (fun p => Z.eqb (snd p) 0) r.

(* [search gs r]: gs are the generators that are left, each with its targets and sources, and r
   is the boundary that is still wanted. It leaves a branch when a face of the generator just
   decided has a coefficient that no later generator can change in the right direction. It stops
   at two chains. In the order of StrictOrder.v, last generators first, few branches are open: a
   generator that is taken needs a later one for each of its targets that is not wanted. The
   order is only for speed: [search_one] (OneCellSearch.v) holds for the generators in any order. *)
(* A generator with its targets and its sources *)
Record gen := { gen_name : tuple; targets : support; sources : support }.
Definition reaches (gs : list gen) (z : Z) (a : tuple) : bool := match z with
  | 0 => true | Zpos _ => existsb (fun g => tuple_member a (targets g)) gs | Zneg _ => existsb (fun g => tuple_member a (sources g)) gs end.
Definition open_ gs (g : gen) (r : signed_chain) := forallb (fun a => reaches gs (coef r a) a) (targets g ++ sources g).
Definition minus (g : gen) r := add_all (-1) (targets g) (add_all 1 (sources g) r).
Fixpoint search (gs : list gen) (r : signed_chain) : list (list gen) := match gs with
  | [] => if is_zero r then [[]] else []
  | g :: gs =>
      let without := if open_ gs g r then search gs r else [] in
      match without with
      | _ :: _ :: _ => without
      | _ => let r' := minus g r in without ++ (if open_ gs g r' then map (cons g) (search gs r') else []) end end.

Local Close Scope Z_scope.

Section Generators.
Context {K : Type} (G : Ctx K).

(* The variables with their first and last object and their dimension in the hom *)
Definition steps : list (nat * (nat * nat * nat)) :=
  flat_map (fun v => match variable_endpoints G v with Some (a, b) => [(v, (a, b, hom_degree G v))] | None => [] end) (seq 0 (len G)).
(* The generators of dimension k from x to y *)
Fixpoint tuples (ss : list (nat * (nat * nat * nat))) (fuel x y k : nat) : list tuple := match fuel with
  | 0 => []
  | S fuel => (if Nat.eqb x y && Nat.eqb k 0 then [[]] else []) ++
      flat_map (fun '(v, (a, b, d)) => if Nat.eqb a x && Nat.leb d k then map (cons v) (tuples ss fuel b y (k - d)) else []) ss end.
Definition generators x y k := tuples steps (S (len G)) x y k.

(* The order of StrictOrder.v: each pair (y, f : x → y) goes in just after x, as f, y *)
Fixpoint insert_after (x : nat) (new l : list nat) : list nat := match l with
  | [] => new | z :: l => if Nat.eqb x z then z :: new ++ l else z :: insert_after x new l end.
Fixpoint in_order (D : Ctx K) : list nat := match D with
  | empty => [] | extend empty _ => [0]
  | extend (extend D A) (arr _ (var x) _) => insert_after x [S (len D); len D] (in_order D)
  | extend D _ => in_order D end.
Definition ranks : list nat := let l := in_order G in map (fun v => match position v l with Some i => i | None => 0 end) (seq 0 (len G)).
Fixpoint later (rs : list nat) (up : bool) (xs ys : tuple) : bool := match xs, ys with
  | x :: xs, y :: ys => if Nat.eqb x y then later rs (flip (hom_degree G x) up) xs ys
      else let l := Nat.ltb (nth y rs 0) (nth x rs 0) in if up then l else negb l
  | _, _ => false end.
Fixpoint insert rs (w : tuple) (l : list tuple) : list tuple := match l with [] => [w] | v :: l' => if later rs true w v then w :: l else v :: insert rs w l' end.
Definition last_first (l : list tuple) : list tuple := let rs := ranks in fold_right (insert rs) [] l.

Definition gen_of (w : tuple) : gen := {| gen_name := w; targets := tensor_boundary G true w; sources := tensor_boundary G false w |}.
(* As sets: the value of a typed term has each generator once. *)
Definition difference (u s : support) : signed_chain := add_all 1 (dedup u) (add_all (-1) (dedup s) []).
Definition one_chain x y n (s u : support) : option support :=
  match search (map gen_of (last_first (generators x y (S n)))) (difference u s) with [c] => Some (map gen_name c) | _ => None end.
(* ** The side condition
   The cell of t → u over G, if there is exactly one, from the values of t and u. Between
   objects it is a path of arrows, and in a higher dimension a chain with boundary ⟦u⟧ − ⟦t⟧. *)
Definition only_cell (A : Ty K) (t u : Tm K) (st su : support) : option support := match A with
  | star => match t, u with var x, var y => match generators x y 0 with [w] => Some [w] | _ => None end | _, _ => None end
  | _ => match endpoints A with Some (var x, var y) => one_chain x y (dim K A - 1) st su | _ => None end end.
(* t and u have the same value *)
Definition same_cell (A : Ty K) (t u : Tm K) (st su : support) : bool := match A with
  | star => match t, u with var x, var y => Nat.eqb x y | _, _ => false end
  | _ => is_zero (difference su st) end.
End Generators.

