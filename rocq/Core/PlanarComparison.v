(* The comparison of notes/comparing-translations.md §§2 and 4 at multimaps, in the kernel's table.
   Every object x has a second one x′ and x̂ : x ≡ x′. T transports a multimap (X₁, …, Xₙ ▸ Z) along
   the comparisons of its objects ([carry]). The comparison of a planar composite with the composite
   of the second copies is one coherence of the first form, at objects of any place ([composites]). *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree.
Import ListNotations.
Local Notation v := (@var pname). Local Notation Tm := (Tm pname). Local Notation Ty := (Ty pname).
Definition ctx (l : list Ty) := fold_left (@extend pname) l empty. Definition subs (l : list Tm) := fold_left (@sub_extend pname) l sub_empty.
Definition checks G t A := Typing.checks pname tree_table 60 G t A. Definition ctx_ok G := check_ctx pname tree_table (check_premises pname tree_table 60) G.
Definition src (ts : list Tm) : Tm := match ts with [] => former (mmh mm_nil) d_nil sub_empty | [t] => t | _ => former (mmh (mm_list (length ts - 2))) d_nil (subs ts) end.
Definition mor (ts : list Tm) (z : Tm) : Ty := arr star (src ts) z.
Definition c_ G A (s : list Tm) : Tm := coh_ rule G A (subs s).
Definition accepted G A := checks G (coh_ rule G A (ids (len G))) A.
Definition typed G A := check_ty pname tree_table (check_premises pname tree_table 60) G A && ctx_ok G.
(* n objects with their comparisons: x_i = 3i, x′_i = 3i + 1, x̂_i = 3i + 2 *)
Definition obs (n : nat) : list Ty := flat_map (fun i => [star; star; eqv star (v (3 * i)) (v (3 * i + 1))]) (seq 0 n).
Definition x i := v (3 * i). Definition x' i := v (3 * i + 1). Definition x_ i := v (3 * i + 2).
Definition triple i := [x i; x' i; x_ i].
(* T at (X₁, …, Xₙ ▸ Z), where Z is the last object *)
Definition Carry n := ctx (obs (S n) ++ [mor (map x (seq 0 n)) (x n)]).
Definition carry (js : list nat) (z : nat) (m : Tm) : Tm :=
  let n := length js in c_ (Carry n) (mor (map x' (seq 0 n)) (x' n)) (flat_map triple (js ++ [z]) ++ [m]).
Example carry_ok : map (fun n => accepted (Carry n) (mor (map x' (seq 0 n)) (x' n))) (seq 0 5) = repeat true 5.
Proof. vm_compute. reflexivity. Qed.
Example carry_order : let A := mor [x' 1; x' 0] (x' 2) in (typed (Carry 2) A, accepted (Carry 2) A) = (true, false).
Proof. vm_compute. reflexivity. Qed.

(* T at refl is 1 *)
Definition One n := ctx (repeat star (S n) ++ [mor (map v (seq 0 n)) (v n)]).
Definition at_one n m := c_ (Carry n) (mor (map x' (seq 0 n)) (x' n)) (flat_map (fun i => [v i; v i; refl_ rule star (v i)]) (seq 0 (S n)) ++ [m]).
Example carry_one : map (fun n => accepted (One n) (eqv (mor (map v (seq 0 n)) (v n)) (at_one n (v (S n))) (v (S n)))) (seq 0 5) = repeat true 5.
Proof. vm_compute. reflexivity. Qed.

(* A composite: g : (Φ ▸ X) into the place X of f : (L₁, X, L₂ ▸ Z) *)
Record shape := { inputs : nat; into : nat; inner : nat }. (* the inputs of f, the place of X, the inputs of g *)
Section Composite.
Variable s : shape.
Let n := inputs s. Let b := inner s.
Let Z := n. Let phi := seq (S n) b.
Let result (y : nat -> Tm) : list Tm := map y (seq 0 (into s) ++ phi ++ seq (S (into s)) (n - S (into s))).
Let objects := S n + b.
Let F := 3 * objects.
(* f, f′, f̂, g, g′, ĝ *)
Definition Copies := ctx (obs objects ++ [mor (map x (seq 0 n)) (x Z); mor (map x' (seq 0 n)) (x' Z); eqv (mor (map x' (seq 0 n)) (x' Z)) (carry (seq 0 n) Z (v F)) (v (F + 1));
  mor (map x phi) (x (into s)); mor (map x' phi) (x' (into s)); eqv (mor (map x' phi) (x' (into s))) (carry phi (into s) (v (F + 3))) (v (F + 4))]).
Definition Tree := ctx (repeat star objects ++ [mor (map v (seq 0 n)) (v Z); mor (map v phi) (v (into s))]).
Definition comp_at (y : nat -> Tm) f g : Tm := c_ Tree (mor (result v) (v Z)) (map y (seq 0 objects) ++ [f; g]).
Definition hat := let js := seq 0 (into s) ++ phi ++ seq (S (into s)) (n - S (into s)) in
  eqv (mor (result x') (x' Z)) (carry js Z (comp_at x (v F) (v (F + 3)))) (comp_at x' (v (F + 1)) (v (F + 4))).
End Composite.
Definition shapes := [ {| inputs := 1; into := 0; inner := 1 |}; {| inputs := 2; into := 0; inner := 1 |}; {| inputs := 2; into := 1; inner := 2 |};
  {| inputs := 2; into := 0; inner := 0 |}; {| inputs := 3; into := 1; inner := 2 |}; {| inputs := 3; into := 1; inner := 0 |} ].
Example composites : map (fun s => accepted (Copies s) (hat s)) shapes = repeat true 6.
Proof. vm_compute. reflexivity. Qed.

(* What the rule must refuse, at well-typed types. Reading a coherence at its contraction leaves out the
   arguments of type ≡, so these are the types that differ from a valid one only there or in one map. *)
Definition refused G A : bool * bool := (typed G A, accepted G A).
(* two maps with nothing between them *)
Example two_maps : let G := ctx (obs 3 ++ [mor [x 0; x 1] (x 2); mor [x 0; x 1] (x 2)]) in
  refused G (eqv (mor [x' 0; x' 1] (x' 2)) (carry [0; 1] 2 (v 9)) (carry [0; 1] 2 (v 10))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* one map, transported along two comparisons x̂, ŷ : x ≡ x′ of its target: they need not agree *)
Example two_comparisons : let G := ctx (obs 2 ++ [mor [x 0] (x 1); eqv star (x 1) (x' 1)]) in
  let T c := c_ (Carry 1) (mor [x' 0] (x' 1)) [x 0; x' 0; x_ 0; x 1; x' 1; c; v 6] in
  refused G (eqv (mor [x' 0] (x' 1)) (T (x_ 1)) (T (v 7))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* f : x → x, and T(f) at refl against f ∘ f *)
Example square_of_f : let G := ctx [star; mor [v 0] (v 0)] in
  let twice := c_ (ctx [star; star; star; mor [v 0] (v 1); mor [v 1] (v 2)]) (mor [v 0] (v 2)) [v 0; v 0; v 0; v 1; v 1] in
  let T := c_ (Carry 1) (mor [x' 0] (x' 1)) [v 0; v 0; refl_ rule star (v 0); v 0; v 0; refl_ rule star (v 0); v 1] in
  refused G (eqv (mor [v 0] (v 0)) T twice) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* the comparison ĝ is left out: T(f ∘ g) against f′ ∘ g′ with no cell between T(g) and g′ *)
Example without_comparison : let G := ctx (obs 3 ++ [mor [x 0] (x 1); mor [x 1] (x 2); mor [x' 0] (x' 1); mor [x' 1] (x' 2)]) in
  let Two := ctx [star; star; star; mor [v 0] (v 1); mor [v 1] (v 2)] in
  let comp a b c f g := c_ Two (mor [v 0] (v 2)) [a; b; c; f; g] in
  refused G (eqv (mor [x' 0] (x' 2)) (carry [0] 2 (comp (x 0) (x 1) (x 2) (v 9) (v 10))) (comp (x' 0) (x' 1) (x' 2) (v 11) (v 12))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
