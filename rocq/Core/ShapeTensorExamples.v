(* The context Ξ of (tensor) (spec/kernel-summary.md §11, "Cells and shapes as inputs")
   at the assumed cases (D¹, Dʲ): one entry e_(a,b) for each entry a of D¹
   and b of Dʲ. It is the cylinder on Dʲ (Core/Cylinders.v, Naturality/ on the
   earlier syntax): the two copies of Dʲ are the entries (x, b) and (y, b), and
   the cells over f : x → y are the entries (f, b), of dimension 1 + dim b.
   The Core checker accepts Ξ at j = 1, 2, 3.
   The rule itself, Inv([a ⊗ b] : ⟦Ξ⟧ → ⟦D¹⟧ ⊗ ⟦Dʲ⟧), waits on free objects
   ⟦Θ⟧ and the tensor ⊗, which need structures in multimaps (thread "Settle
   chapter 8's multimap judgment", step 2). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.StructuresExamples Core.Cylinders.
Import ListNotations.

Definition D1 := ctx [star; star; ar 0 1].
Definition D2 := ctx [star; star; ar 0 1; ar 0 1; arr (ar 0 1) (var 2) (var 3)].
Definition D3 := ctx [star; star; ar 0 1; ar 0 1; arr (ar 0 1) (var 2) (var 3); arr (ar 0 1) (var 2) (var 3);
  arr (arr (ar 0 1) (var 2) (var 3)) (var 4) (var 5)].
(* Ξ(D¹, Θ): the cylinder on Θ, every entry selected *)
Definition xi (Θ : Ctx name) : Ctx name := cylinder Θ Θ (repeat true (len Θ)).
Definition ctx_ok G := check_ctx name T (check_premises name T 60) G.
Definition dims (G : Ctx name) := map (fun i => match lookup G i with Some A => dim A | None => 0 end) (seq 0 (len G)).
(* one entry per pair, and Ξ is a context *)
Example xi_sizes : map (fun Θ => (len (xi Θ), 3 * len Θ, ctx_ok (xi Θ))) [D1; D2; D3]
  = [(9, 9, true); (15, 15, true); (21, 21, true)].
Proof. vm_compute. reflexivity. Qed.
(* the dimensions of the entries are dim a + dim b, pair by pair *)
Example xi_dims : (dims (xi D1), dims (xi D2)) =
  ([0; 0; 1; 0; 0; 1; 1; 1; 2], [0; 0; 1; 0; 0; 1; 1; 1; 2; 1; 1; 2; 2; 2; 3]).
Proof. vm_compute. reflexivity. Qed.
(* the same pattern at D¹, D², D³: each entry a of Θ gives three entries of dimensions dim a, dim a, dim a + 1
   (a paired with the two points and with the cell of D¹) *)
Definition triples (l : list nat) := flat_map (fun k => [k; k; S k]) l.
Example xi_dims_pattern : map (fun Θ => (dims (xi Θ), triples (dims Θ))) [D1; D2; D3]
  = map (fun Θ => (triples (dims Θ), triples (dims Θ))) [D1; D2; D3].
Proof. vm_compute. reflexivity. Qed.

