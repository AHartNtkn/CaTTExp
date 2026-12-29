(* The side condition of the coherence rule (spec/kernel-summary.md §§2, 4, 5): pasting contexts, contraction of cells of
   type ≡, generators of the free structure 𝔉(T) of a tree, values, and SC. Decide.v implements the test checker's procedures.

   A context Θ with cells of type ≡ is contracted in place: κ gives a term over the variables that remain for every
   variable of Θ, and the variables that remain keep their names. So a pasting context is a lookup function on names
   with a tree that uses each remaining name once. *)
From CaTTExp.Kernel Require Export Named.
From Stdlib Require Export Sorting.Permutation.

Definition tyat (D : list ty) (x : nat) : ty := match nth_error D x with Some A => wk_ty (S x) A | None => star end.
Definition look := nat -> ty.                    (* a type lookup, used with a domain of available names *)

(* ** Pasting contexts. A globular one is a sequence x₀ (P₁) x₁ (P₂) x₂ … with a globular context of cells xᵢ₋₁ → xᵢ between
   neighbours. It is what (pss), (pse), (psd) and (ps) generate, and it is stated for cells of any type A. *)
Inductive globe := Glob (x : nat) (Ps : list (globe * nat)).
Fixpoint globe_vars (P : globe) : list nat := match P with Glob x Ps =>
  x :: (fix go Ps := match Ps with [] => [] | (P, y) :: Ps => globe_vars P ++ y :: go Ps end) Ps end.
Inductive globular (D : look) (g : nat) : ty -> globe -> Prop :=
| pss A x Ps : D x = A -> globulars D g A x Ps -> globular D g A (Glob x Ps)
with globulars (D : look) (g : nat) : ty -> nat -> list (globe * nat) -> Prop :=
| ps_nil A x : globulars D g A x []
| ps_cons A x P y Ps : globular D g (cell To g A (var x) (var y)) P -> D y = A -> globulars D g A y Ps -> globulars D g A x ((P, y) :: Ps).

(* A planar tree: its edges are objects, and a vertex has its children as inputs and its cells in the gap g *)
Inductive tree := Edge (X : nat) | Vertex (P : globe) (g : nat) (Y : nat) (Ts : list tree).
Definition root (T : tree) : nat := match T with Edge X => X | Vertex _ _ Y _ => Y end.
Fixpoint tree_vars (T : tree) : list nat := match T with
  | Edge X => [X] | Vertex P _ Y Ts => Y :: globe_vars P ++ flat_map tree_vars Ts end.
Inductive planar (D : look) : tree -> Prop :=
| planar_edge X : D X = star -> planar D (Edge X)
| planar_vertex P g Y Ts : D Y = star -> g <= length Ts -> globular D g (maps (map (fun T => var (root T)) Ts) (var Y)) P ->
    Forall (planar D) Ts -> planar D (Vertex P g Y Ts).
(* the variables xs, with the types D, are a pasting context: each is used once *)
Definition pasting (D : look) (xs : list nat) : Prop := exists T, planar D T /\ Permutation (tree_vars T) xs.

(* ** Contraction, Θ ⊢ct Θ₀ by κ (Def 9) *)
Fixpoint levels (A : ty) : nat := match A with cell _ _ A _ _ => S (levels A) | _ => 0 end.

(* Contraction compares ambient dimensions. A multimap is an arrow, with
   dimension one, although it is in degree zero in its hom. *)
Fixpoint contraction_dimension (A : ty) : nat :=
  match A with
  | star => 0
  | maps _ _ => 1
  | cell _ _ A _ _ => S (contraction_dimension A)
  end.
Definition is_eq (A : ty) : Prop := match A with cell Eq _ _ _ _ => True | _ => False end.
(* u does not mention y: it comes from the variables without y *)
Definition skip (y n : nat) : nat := if n <? y then n else S n.
Definition misses (y : nat) (u : tm) : Prop := exists u', ren (skip y) u' = u.
Definition without (c y : nat) (R : list nat) : list nat := filter (fun x => negb ((x =? c) || (x =? y))) R.
Record state := State { kappa : nat -> tm; rest : list nat }.
Definition now (D : list ty) (st : state) : look := fun x => sub_ty (kappa st) (tyat D x).
(* refl(u) at c : l ≡ r of type B in the gap g *)
Definition refl_at (g : nat) (B : ty) (u : tm) : tm := refl (match faces (view B) with [] => set_gap g (view B) | _ => view B end) u.
Inductive step (D : list ty) : state -> state -> Prop :=
| step_at st c y u g B l r : In c (rest st) -> In y (rest st) ->
    now D st c = cell Eq g B l r -> (l = u /\ r = var y) \/ (l = var y /\ r = u) -> misses y u ->
    (forall c', In c' (rest st) -> is_eq (now D st c') -> contraction_dimension (now D st c') <= contraction_dimension (now D st c)) ->
    (forall z, u = var z -> y < z) ->                                  (* of two variables the later one is removed *)
    step D st (State (fun x => sub (fun n => if n =? y then u else if n =? c then refl_at g B u else var n) (kappa st x)) (without c y (rest st))).
Inductive steps (D : list ty) : state -> state -> Prop :=
| steps_none st : steps D st st | steps_one st st' st'' : step D st st' -> steps D st' st'' -> steps D st st''.
Definition contracts (D : list ty) (st : state) : Prop :=
  steps D (State var (seq 0 (length D))) st /\ forall x, In x (rest st) -> ~ is_eq (now D st x).
(* Θ ⊢ct Θ₀, with Θ₀ on the names that remain *)
Definition ct (D : list ty) (st : state) : Prop := contracts D st /\ pasting (now D st) (rest st).

(* ** Generators of the free structure (Def 6). A cell of dimension k in the gap g over the multimaps (X₁, …, Xₙ ▸ Z) is a list of generators
   (Steiner: a cell of νK is its boundary with a positive chain on top, so between given ends it is a chain z ≥ 0 with
   ∂z = u − t). A generator is a connected part of the tree with a generator of λΘ_v at each vertex v. In the piece of the gap g
   the vertices that do not stand in the gap g have a 0-cell. A map is a generator of degree 0, and a list with nothing
   in it is an identity. *)
Inductive gcell := GE (X : nat) | GN (c : nat) (Gs : list gcell).
Section Free.
Context (D : look) (xs : list nat).
Fixpoint all_to (A : ty) : Prop := match A with cell k _ A _ _ => k = To /\ all_to A | star => False | maps _ _ => True end.
Inductive piece : gcell -> list nat -> nat -> Prop :=
| piece_edge X : In X xs -> D X = star -> piece (GE X) [X] X
| piece_vertex c Xs Y Gs ins : In c xs -> In Y xs -> base_of (view (D c)) = Some (map var Xs, var Y) ->
    all_to (D c) -> pieces Gs ins Xs -> piece (GN c Gs) ins Y
with pieces : list gcell -> list nat -> list nat -> Prop :=
| pieces_nil : pieces [] [] []
| pieces_cons G Gs ins ins' X Xs : piece G ins X -> pieces Gs ins' Xs -> pieces (G :: Gs) (ins ++ ins') (X :: Xs).
Fixpoint degree (G : gcell) : nat := match G with GE _ => 0 | GN c Gs => levels (D c) + fold_right (fun G n => degree G + n) 0 Gs end.
Fixpoint leaves (G : gcell) : nat := match G with GE _ => 1 | GN _ Gs => fold_right (fun G n => leaves G + n) 0 Gs end.
Definition sum (f : gcell -> nat) (Gs : list gcell) : nat := fold_right (fun G n => f G + n) 0 Gs.
(* the cells of positive dimension all stand after g inputs, if o inputs come before G *)
Fixpoint stands (g o : nat) (G : gcell) : Prop := match G with GE _ => True | GN c Gs =>
  let h := gap_of (view (D c)) in (levels (D c) = 0 \/ o + sum leaves (firstn h Gs) = g) /\
  (fix go o Gs := match Gs with [] => True | G :: Gs => stands g o G /\ go (o + leaves G) Gs end) o Gs end.
(* d(a ⊗ b) = da ⊗ b + (−1)^{|a|} a ⊗ db, in the order of the input word. The sign − is true *)
Fixpoint boundary (G : gcell) : list (bool * gcell) := match G with GE _ => [] | GN c Gs =>
  let H := view (D c) in let h := gap_of H in let d := dim H in
  match rev (faces H) with
  | (_, var a, var b) :: _ => let q := Nat.odd (sum degree (firstn h Gs)) in [(q, GN b Gs); (negb q, GN a Gs)] | _ => [] end ++
  (fix go i before p Gs := match Gs with [] => [] | G :: Gs =>
     map (fun '(b, G') => (xorb b (Nat.odd (if i <? h then p else p + d)), GN c (before ++ G' :: Gs))) (boundary G)
     ++ go (S i) (before ++ [G]) (p + degree G) Gs end) 0 [] 0 Gs end.
Definition part (s : bool) (z : list gcell) : list gcell :=
  flat_map (fun G => map snd (filter (fun p => eqb (fst p) s) (boundary G))) z.
Definition is_map (Xs : list nat) (Z : nat) (z : list gcell) : Prop := exists G, z = [G] /\ piece G Xs Z /\ degree G = 0.
Definition is_cell (g : nat) (Xs : list nat) (Z n : nat) (a b z : list gcell) : Prop :=
  Forall (fun X => In X xs) Xs /\ In Z xs /\ Forall (fun G => piece G Xs Z /\ degree G = n /\ stands g 0 G) z /\
  Permutation (part false z ++ a) (part true z ++ b).
End Free.
Definition exactly_one (P : list gcell -> Prop) (z : list gcell) : Prop := P z /\ forall z', P z' -> Permutation z z'.

(* The image of a chain under a substitution: the values of the arguments are grafted *)
Fixpoint graft (G : gcell) (Ks : list gcell) : gcell * list gcell := match G with
  | GE X => match Ks with K :: Ks => (K, Ks) | [] => (GE X, []) end
  | GN c Gs => let '(Gs, Ks) := (fix go Gs Ks := match Gs with [] => ([], Ks) | G :: Gs =>
      let '(G, Ks) := graft G Ks in let '(Gs, Ks) := go Gs Ks in (G :: Gs, Ks) end) Gs Ks in (GN c Gs, Ks) end.
Fixpoint image (v : nat -> list gcell) (G : gcell) : list gcell := match G with GE X => v X | GN c Gs =>
  let args := fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]] (map (image v) Gs) in
  flat_map (fun H => map (fun Ks => fst (graft H Ks)) args) (v c) end.

(* Values (Def 7) and unique cells (Def 8). A cell of type ≡, and its arrow, has the value of an identity. *)
Inductive value_of : look -> list nat -> tm -> list gcell -> Prop :=
| value_ob D xs X : In X xs -> D X = star -> value_of D xs (var X) [GE X]
| value_var D xs c Xs Y : In c xs -> Forall (fun X => In X xs) Xs -> In Y xs ->
    base_of (view (D c)) = Some (map var Xs, var Y) -> all_to (D c) -> value_of D xs (var c) [GN c (map GE Xs)]
| value_coh D xs Θ A s st z v : ct Θ st -> the_cell (now Θ st) (rest st) (sub_ty (kappa st) A) z ->
    (forall x, In x (rest st) -> value_of D xs (nth x s (var 0)) (v x)) -> value_of D xs (coh Θ A s) (flat_map (image v) z)
with the_cell : look -> list nat -> ty -> list gcell -> Prop :=
| one_map D xs Xs Z z : exactly_one (is_map D xs Xs Z) z -> the_cell D xs (maps (map var Xs) (var Z)) z
| one_cell D xs g A t u Xs Z a b z : base_of (view A) = Some (map var Xs, var Z) -> value_of D xs t a -> value_of D xs u b ->
    exactly_one (is_cell D xs g Xs Z (S (levels A)) a b) z -> the_cell D xs (cell To g A t u) z
| one_eq D xs g A t u a b : value_of D xs t a -> value_of D xs u b -> Permutation a b -> the_cell D xs (cell Eq g A t u) [].
(* SC(Θ₀, A) *)
Definition SC (D : look) (xs : list nat) (A : ty) : Prop := exists z, the_cell D xs A z.

(* Built from variables and coherences only, at every depth *)
Inductive operation_free : tm -> Prop :=
| free_var x : operation_free (var x)
| free_coh Θ A s : Forall operation_free_ty Θ -> operation_free_ty A -> Forall operation_free s -> operation_free (coh Θ A s)
with operation_free_ty : ty -> Prop :=
| free_star : operation_free_ty star
| free_maps Xs Z : Forall operation_free Xs -> operation_free Z -> operation_free_ty (maps Xs Z)
| free_cell k g A t u : operation_free_ty A -> operation_free t -> operation_free u -> operation_free_ty (cell k g A t u).

(* The side condition of (coh) (Def 10). *)
Definition coherent (Θ : list ty) (A : ty) : Prop :=
  A <> star /\ Forall operation_free_ty Θ /\ operation_free_ty A /\ exists st, ct Θ st /\ SC (now Θ st) (rest st) (sub_ty (kappa st) A).
