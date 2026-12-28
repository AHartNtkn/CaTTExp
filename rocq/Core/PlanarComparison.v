(* The comparison of notes/comparing-translations.md §§2 and 4 at multimaps, in the kernel's table.
   Every object x has a second one x′ and x̂ : x ≡ x′. T transports a multimap (X₁, …, Xₙ ▸ Z) along
   the comparisons of its objects ([carry]). The comparison of a planar composite with the composite
   of the second copies is one coherence of the first form, at objects of any place ([composites]).
   The same for cells between multimaps: T of a cell, and T of a vertical composite ([cells_vertical]). *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree.
From CaTTExp Require Core.PlanarTreeExamples.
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

(* What the rule must refuse, at well-typed types. The next four and [two_cells] below are refused because of
   their contexts: two parallel maps or cells, a loop, or no contraction. Over these contexts the rule refuses
   every coherence, also T(m) ≡ T(m), so they say nothing about how the terms are read. The refusals that do
   are [carry_order] and [transported_square], where another type over the same context is accepted.
   (Found by "Review the Rocq port".) *)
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

(* Cells between multimaps, over the same comparisons. T(α) : T(m) → T(m′) for α : m → m′, and
   T(β ∘ α) ≡ T(β) ∘ T(α) *)
Section Cells.
Variable n : nat.
Let M := mor (map x (seq 0 n)) (x n). Let M' := mor (map x' (seq 0 n)) (x' n). Let N := mor (map v (seq 0 n)) (v n).
Let T := carry (seq 0 n) n.
Let a := 3 * n + 3.
Definition Cell := ctx (obs (S n) ++ [M; M; arr M (v a) (v (a + 1))]).
Definition carried := arr M' (T (v a)) (T (v (a + 1))).
Definition carry_cell f g c := c_ Cell carried (flat_map triple (seq 0 (S n)) ++ [f; g; c]).
(* α : m → m′ and β : m′ → m″ *)
Definition Two := ctx (obs (S n) ++ [M; M; arr M (v a) (v (a + 1)); M; arr M (v (a + 1)) (v (a + 3))]).
Definition Two0 := let b := S n in ctx (repeat star b ++ [N; N; arr N (v b) (v (b + 1)); N; arr N (v (b + 1)) (v (b + 3))]).
Definition vertical (y : nat -> Tm) l := let b := S n in c_ Two0 (arr N (v b) (v (b + 3))) (map y (seq 0 b) ++ l).
Definition cells_hat := eqv (arr M' (T (v a)) (T (v (a + 3))))
  (carry_cell (v a) (v (a + 3)) (vertical x [v a; v (a + 1); v (a + 2); v (a + 3); v (a + 4)]))
  (vertical x' [T (v a); T (v (a + 1)); carry_cell (v a) (v (a + 1)) (v (a + 2)); T (v (a + 3)); carry_cell (v (a + 1)) (v (a + 3)) (v (a + 4))]).
(* two cells α, α₁ : m → m′ with nothing between them *)
Definition Pair := ctx (obs (S n) ++ [M; M; arr M (v a) (v (a + 1)); arr M (v a) (v (a + 1))]).
Definition pair_hat := eqv carried (carry_cell (v a) (v (a + 1)) (v (a + 2))) (carry_cell (v a) (v (a + 1)) (v (a + 3))).
End Cells.
Example cells_carried : map (fun n => accepted (Cell n) (carried n)) (seq 0 4) = repeat true 4.
Proof. vm_compute. reflexivity. Qed.
Example cells_vertical : map (fun n => accepted (Two n) (cells_hat n)) (seq 0 4) = repeat true 4.
Proof. vm_compute. reflexivity. Qed.
Example two_cells : map (fun n => refused (Pair n) (pair_hat n)) (seq 0 4) = repeat (true, false) 4.
Proof. vm_compute. reflexivity. Qed.

(* Every coherence of a type replaced by its transport: its context gets a copy n of the target t and a cell
   t ≡ n, and the arguments there are t and refl. So each term in the type is read at a contraction.
   (By "Review the Rocq port", who used it to test the rule on more shapes.) *)
Fixpoint transport_ty (A : Ty) : Ty := match A with
  | star => star | arrg B t u g => arrg (transport_ty B) (transport_tm t) (transport_tm u) g | eqv B t u => eqv (transport_ty B) (transport_tm t) (transport_tm u) end
with transport_tm (t : Tm) : Tm := match t with
  | var i => var i | coh D A s => coh D A (transport_sub s)
  | former k ix s => match k, ix with
     | rule plain_name, d_ctx D _ (d_ty A _) => let D := transport_ctx D in let A := transport_ty A in let s := transport_sub s in let n := var (len D) in
        let given B t := sub_extend (sub_extend s (subst_tm t s)) (refl_ rule (subst_ty B s) (subst_tm t s)) in
        match A with
        | star => former k ix s
        | arrg B a t g => coh_ rule (extend (extend D B) (eqv B t n)) (arrg B a n g) (given B t)
        | eqv B a t => coh_ rule (extend (extend D B) (eqv B t n)) (eqv B a n) (given B t) end
     | _, _ => former k ix (transport_sub s) end end
with transport_sub (s : Sub pname) : Sub pname := match s with sub_empty => sub_empty | sub_extend s t => sub_extend (transport_sub s) (transport_tm t) end
with transport_ctx (G : Ctx pname) : Ctx pname := match G with empty => empty | extend G A => extend (transport_ctx G) (transport_ty A) end.
(* Cells α and β at two vertices of a tree, whiskered in the two orders: the interchanger goes one way only, and it is no ≡ *)
Example transported_square : let G := PlanarTreeExamples.Sq in let q A := refused G (transport_ty A) in
  (q PlanarTreeExamples.square, q PlanarTreeExamples.square_back, q PlanarTreeExamples.square_eqv) = ((true, true), (true, false), (true, false)).
Proof. vm_compute. reflexivity. Qed.
