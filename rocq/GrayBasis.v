(* The generators of the free structure on a pasting context (the Gray tensor of its homs): a
   generator is a tuple of variables, one for each hom, and a chain is a list of generators. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax.
Import ListNotations.

Definition tuple := list nat.
Definition support := list tuple.

Fixpoint tuple_eqb (xs ys : tuple) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => Nat.eqb x y && tuple_eqb xs' ys'
  | _, _ => false
  end.

Definition tuple_member x := existsb (tuple_eqb x).
Definition support_subset xs ys := forallb (fun x => tuple_member x ys) xs.
Definition support_eqb xs ys := support_subset xs ys && support_subset ys xs.
Definition product_cell (xs : list nat) (ys : support) : support :=
  flat_map (fun x => map (cons x) ys) xs.
Definition product_support (xs ys : support) : support :=
  flat_map (fun x => map (app x) ys) xs.

Section Context.
Context {K : Type}.

Fixpoint endpoints (A : Ty K) : option (Tm K * Tm K) :=
  match A with
  | star => None
  | arr star s t => Some (s, t)
  | arr (arr _ _ _ as B) _ _ => endpoints B
  end.

Fixpoint entries (G : Ctx K) : list (nat * Ty K) :=
  match G with
  | empty => []
  | extend G' A => entries G' ++ [(len G', A)]
  end.

Definition objects (G : Ctx K) : list nat :=
  map fst (filter (fun e => match snd e with star => true | _ => false end) (entries G)).

Fixpoint position (n : nat) (xs : list nat) : option nat :=
  match xs with
  | [] => None
  | x :: rest => if Nat.eqb n x then Some 0 else option_map S (position n rest)
  end.

Record cell := {
  level : nat;
  hom_index : nat;
  hom_dim : nat;
  cell_src : nat;
  cell_tgt : nat
}.

Definition cell_boundary (A : Ty K) : nat * nat :=
  match A with arr (arr _ _ _) (var s) (var t) => (s, t) | _ => (0, 0) end.

Definition entry_cell (os : list nat) (e : nat * Ty K) : list cell :=
  let '(v, A) := e in
  match endpoints A with
  | Some (_, var b) =>
      match position b os with
      | Some k =>
          let '(s,t) := cell_boundary A in
          [{| level := v; hom_index := k; hom_dim := dim K A - 1;
              cell_src := s; cell_tgt := t |}]
      | None => []
      end
  | _ => []
  end.

Definition cells (G : Ctx K) := flat_map (entry_cell (objects G)) (entries G).

Record hom := { hom_height : nat; hom_cells : list cell }.

Definition homs (G : Ctx K) : list hom :=
  let cs := cells G in
  map (fun k =>
    let hcs := filter (fun c => Nat.eqb (hom_index c) k) cs in
    {| hom_height := fold_right (fun c => Nat.max (hom_dim c)) 0 hcs;
       hom_cells := hcs |})
    (seq 1 (length (objects G) - 1)).

Definition tensor_dim (hs : list hom) : nat :=
  fold_right (fun h n => hom_height h + n) 0 hs.

(* [positive = true] selects the target chain. A cell is removed if
   it occurs on the opposite face of a cell one dimension higher. *)
Definition hits_face (i : nat) (positive : bool) (c w : cell) : bool :=
  Nat.eqb (hom_dim w) (S i) &&
  Nat.eqb (if positive then cell_src w else cell_tgt w) (level c).

Definition piece (h : hom) (i : nat) (positive : bool) : list nat :=
  if Nat.eqb i (hom_height h) then
    map level (filter (fun c => Nat.eqb (hom_dim c) i) (hom_cells h))
  else if Nat.ltb i (hom_height h) then
    map level (filter (fun c => Nat.eqb (hom_dim c) i &&
                               negb (existsb (hits_face i positive c) (hom_cells h)))
                      (hom_cells h))
  else [].

Fixpoint chain (positive : bool) (k : nat) (hs : list hom) {struct hs} : support :=
  match hs with
  | [] => if Nat.eqb k 0 then [[]] else []
  | h :: rest =>
      flat_map (fun i => product_cell (piece h i positive)
        (chain (if Nat.odd i then negb positive else positive) (k - i) rest))
        (seq 0 (S k))
  end.

Fixpoint lower_chains (k : nat) (hs : list hom) : support :=
  match k with
  | 0 => []
  | S d => lower_chains d hs ++ chain false d hs ++ chain true d hs
  end.

Fixpoint maximal_chain (positive : bool) (hs : list hom) : support :=
  match hs with
  | [] => [[]]
  | h :: rest =>
      let i := hom_height h in
      product_cell (piece h i positive)
        (maximal_chain (if Nat.odd i then negb positive else positive) rest)
  end.

Definition top_chain hs := maximal_chain true hs.
Definition boundary positive hs :=
  let k := tensor_dim hs - 1 in lower_chains k hs ++ chain positive k hs.

Definition entry_faces (cs : list cell) (v : nat) : list nat :=
  match find (fun c => Nat.eqb (level c) v) cs with
  | Some c => if Nat.eqb (hom_dim c) 0 then [] else [cell_src c; cell_tgt c]
  | None => []
  end.

Fixpoint tuple_faces (cs : list cell) (xs : tuple) : support :=
  match xs with
  | [] => []
  | v :: vs =>
      map (fun u => u :: vs) (entry_faces cs v) ++ map (cons v) (tuple_faces cs vs)
  end.

Fixpoint dedup (xs : support) : support :=
  match xs with
  | [] => []
  | x :: rest => if tuple_member x rest then dedup rest else x :: dedup rest
  end.

Fixpoint close_faces (fuel : nat) (cs : list cell) (xs : support) : support :=
  match fuel with
  | 0 => xs
  | S fuel' => close_faces fuel' cs (dedup (xs ++ flat_map (tuple_faces cs) xs))
  end.

Definition down (G : Ctx K) (xs : support) :=
  close_faces (tensor_dim (homs G)) (cells G) (dedup xs).

Fixpoint image_tuple (tops : list support) (xs : tuple) : support :=
  match xs with
  | [] => [[]]
  | v :: vs => product_support (nth v tops []) (image_tuple tops vs)
  end.

Definition image_support tops := flat_map (image_tuple tops).

Definition var_at (t : Tm K) (i : nat) : bool :=
  match t with var j => Nat.eqb j i | _ => false end.

Definition ends_ok (G : Ctx K) (A : Ty K) : bool :=
  match endpoints A with
  | Some (s, t) =>
      let os := objects G in var_at s (hd 0 os) && var_at t (last os 0)
  | None => false
  end.

Definition uses_variable (v : nat) (xs : support) :=
  existsb (existsb (Nat.eqb v)) xs.

Definition variable_full (G : Ctx K) (closed_support : support) :=
  let os := objects G in
  forallb (fun v => existsb (Nat.eqb v) os || uses_variable v closed_support)
    (seq 0 (Nat.max 1 (len G))).

(* Gray.CcV. Its caller excludes [star]. Reuse the closures for both
   equality and the separate variable-fullness tests. *)
Definition coherence_case (G : Ctx K) (A : Ty K) (st su : support) : bool :=
  ends_ok G A &&
  let st' := down G st in
  let su' := down G su in
  support_eqb st' su' && (variable_full G st' && variable_full G su').

End Context.

(* ** The boundary of a generator in the tensor of the homs *)
Section Boundary.
Context {K : Type} (G : Ctx K).

Definition hom_degree v :=
  match lookup G v with Some A => dim K A - 1 | None => 0 end.

Fixpoint degree (xs : tuple) :=
  match xs with [] => 0 | v :: rest => hom_degree v + degree rest end.

Fixpoint flip n sign :=
  match n with 0 => sign | S k => negb (flip k sign) end.

Definition variable_endpoints v :=
  match lookup G v with
  | Some A =>
      match endpoints A with Some (var a, var b) => Some (a, b) | _ => None end
  | None => None
  end.

Definition coordinate_face (sign : bool) v (tail : tuple) : support :=
  match lookup G v with
  | Some (arr (arr _ _ _) (var s) (var t)) => [(if sign then t else s) :: tail]
  | _ => []
  end.

Fixpoint tensor_boundary sign (xs : tuple) : support :=
  match xs with
  | [] => []
  | v :: rest =>
      coordinate_face sign v rest ++ map (cons v) (tensor_boundary (flip (hom_degree v) sign) rest)
  end.

End Boundary.
