(* Checks of Core/ContractDualPlanar.v: D at the planar rules of Core/PlanarTree.v.
   Every pattern that PlanarTreeExamples.v accepts is sent to a typed term at the
   dual type, in the dual context. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Core.PlanarComparison.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.Maps Core.ContractDual Core.ContractDualPlanar Core.ContractDualPlanarCases Core.PlanarTreeExamples.
Import ListNotations.

Local Abbreviation K := pname.
Definition name_of (k : K) : option coh_name := match k with rule c => Some c | _ => None end.
(* A multimap head goes to itself at the mapped index *)
Definition mm_terms (k : K) (ix0 ix : Data K) : option (nat * Tm K) := match k with
  | mmh m => option_map (fun r => (len (arity r), former k ix (ids (len (arity r))))) (mm_rows mmh m ix)
  | _ => None end.
Definition D := planar_dual rule tree_table view name_of mm_terms.
Definition dual_accepts G t A := accepts (map_ctx D G) (map_tm D t) (map_ty D A).

Example composite_dual : dual_accepts fg (c_ fg (hom [0] 2)) (hom [0] 2) = true. Proof. vm_compute. reflexivity. Qed.
Example identity_dual : dual_accepts (stars 1) (c_ (stars 1) (hom [0] 0)) (hom [0] 0) = true. Proof. vm_compute. reflexivity. Qed.
Example binary_composite_dual : dual_accepts bin (c_ bin (hom [3; 1] 2)) (hom [3; 1] 2) = true. Proof. vm_compute. reflexivity. Qed.
Example left_dual : dual_accepts three left (hom [0] 3) = true. Proof. vm_compute. reflexivity. Qed.
Example associativity_dual : dual_accepts three (c_ three assoc) assoc = true. Proof. vm_compute. reflexivity. Qed.
Example associativity_eqv_dual : dual_accepts three (c_ three (eqv (hom [0] 3) left right)) (eqv (hom [0] 3) left right) = true. Proof. vm_compute. reflexivity. Qed.
Example right_unit_dual : dual_accepts f_only (c_ f_only unit_law) unit_law = true. Proof. vm_compute. reflexivity. Qed.
Example g_first_dual : dual_accepts P g_first (hom [3; 4] 2) = true. Proof. vm_compute. reflexivity. Qed.
Example interchange_dual : dual_accepts P (c_ P interchange) interchange = true. Proof. vm_compute. reflexivity. Qed.
(* cells at one vertex: [cell_case] and the input word at one vertex *)
Example whisker_dual : dual_accepts W (c_ W whisker) whisker = true. Proof. vm_compute. reflexivity. Qed.
Example vertical_whisker_dual : dual_accepts V (c_ V vwhisker) vwhisker = true. Proof. vm_compute. reflexivity. Qed.
Example nullary_composite_dual : dual_accepts cf (c_ cf (hom [] 1)) (hom [] 1) = true. Proof. vm_compute. reflexivity. Qed.
Example nullary_in_left_slot_dual : dual_accepts cl (c_ cl (hom [1] 2)) (hom [1] 2) = true. Proof. vm_compute. reflexivity. Qed.
Example cell3_whisker_dual : dual_accepts H (c_ H hwhisker) hwhisker = true. Proof. vm_compute. reflexivity. Qed.
(* shapes at the leaves of one vertex: the input word *)
Example cell_at_left_leaf_dual : dual_accepts Dl (c_ Dl Tl) Tl = true. Proof. vm_compute. reflexivity. Qed.
Example cell_at_right_leaf_dual : dual_accepts Dr (c_ Dr Tr) Tr = true. Proof. vm_compute. reflexivity. Qed.
(* the total cell of D¹ ⊗ D¹ goes to the total cell of D(D¹) ⊗ D(D¹), in the same order *)
Example total_cell_dual : dual_accepts Sq (c_ Sq square) square = true. Proof. vm_compute. reflexivity. Qed.
Example cell_at_leaf_under_root_dual : dual_accepts Da (c_ Da Ta) Ta = true. Proof. vm_compute. reflexivity. Qed.
Example cell_at_root_over_leaf_dual : dual_accepts Dal (c_ Dal Tal) Tal = true. Proof. vm_compute. reflexivity. Qed.
Example root_and_leaf_dual : dual_accepts RL (c_ RL root_leaf) root_leaf = true. Proof. vm_compute. reflexivity. Qed.

(* Without the permutation, in place: the 9 patterns that are read as a CaTT
   context (W, V, H, Dl, Dr, Sq, Da, Dal, RL) are accepted too, since the reading
   of the input word (PlanarTree.v, word_reading) puts Θ′ in its pasting order
   itself. Before it did, 3 of them (H, Sq, RL) were read in the wrong order and refused. *)
Definition unordered (k : K) (ix0 ix : Data K) : option (nat * Tm K) := match k with
  | rule plain_name => match ix0, ix with
      | d_ctx _ _ (d_ty _ (d_ctx G0 _ _)), d_ctx D' _ (d_ty A' _) =>
          if mixed_ctx rule pname_eqb G0 then planar_image rule tree_table view name_of mm_terms k ix0 ix
          else Some (len D', coh_ rule D' A' (ids (len D')))
      | _, _ => None end
  | _ => planar_image rule tree_table view name_of mm_terms k ix0 ix end.
Definition D0 := DualCoh.dual_map unordered.
Definition unordered_accepts G t A := accepts (map_ctx D0 G) (map_tm D0 t) (map_ty D0 A).
Example unordered_accepted :
  [unordered_accepts W (c_ W whisker) whisker; unordered_accepts V (c_ V vwhisker) vwhisker; unordered_accepts H (c_ H hwhisker) hwhisker;
   unordered_accepts Dl (c_ Dl Tl) Tl; unordered_accepts Dr (c_ Dr Tr) Tr; unordered_accepts Sq (c_ Sq square) square;
   unordered_accepts Da (c_ Da Ta) Ta; unordered_accepts Dal (c_ Dal Tal) Tal; unordered_accepts RL (c_ RL root_leaf) root_leaf]
  = [true; true; true; true; true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

(* The hypotheses of Core/ContractDualPlanarCases.v hold at this table, so its
   theorems apply here: D keeps the operation case and the coherence case. *)
Lemma tree_view_sound k p : view k = Some p -> k = mmh p. Proof. destruct k; cbn; [discriminate|now intros [= ->]]. Qed.
Lemma tree_unnamed k m : view k = Some m -> name_of k = None. Proof. now destruct k. Qed.
Lemma tree_self k m r : view k = Some m -> term_rows K tree_table k d_nil = Some r -> mm_terms k d_nil d_nil = Some (len (arity r), former k d_nil (ids (len (arity r)))).
Proof. destruct k; [discriminate|]. intros [= ->] row. unfold mm_terms. change (term_rows K tree_table (mmh m) d_nil) with (mm_rows mmh m d_nil) in row. now rewrite row. Qed.
Lemma tree_refl k : same_name K tree_table k k = true. Proof. destruct k as [[|[]|[]]|m]; cbn; [reflexivity..|apply mm_eqb_refl]. Qed.
Definition tree_op_side := dual_op_side rule tree_table view name_of mm_terms mmh tree_view_sound (fun _ _ => eq_refl) tree_unnamed tree_self.
Definition tree_coh_side := dual_coh_side rule tree_table view name_of mm_terms mmh tree_view_sound (fun _ _ => eq_refl) tree_unnamed tree_self
  (fun _ => eq_refl) tree_extra tree_accept (fun _ _ => eq_refl) tree_refl.
Definition tree_cell_side := dual_cell_side rule tree_table view name_of mm_terms mmh tree_view_sound (fun _ _ => eq_refl) tree_unnamed tree_self
  (fun _ => eq_refl) tree_extra tree_accept (fun _ _ => eq_refl) tree_refl.

(* Contexts Δ with only coherence heads out of pasting order. The planar rule
   reads them in any order (a 1-cell between variables is a node with one
   input), and globular_accept refuses Δ itself; but the pattern Γ₀ of the
   coherence is the contraction of Δ, put in pasting order since it is pure
   (arranged), which the globular rule accepts. D sends the terms, and a globular ≡ with one of them
   in its type, to accepted terms (notes/open-issues.md S129). *)
Definition pattern_of (t : Tm K) : option (Ctx K * Ty K) := match t with former _ (d_ctx _ _ (d_ty _ (d_ctx G0 _ (d_ty A0 _)))) _ => Some (G0, A0) | _ => None end.
Definition pattern_globular (t : Tm K) : bool := match pattern_of t with Some (G0, A0) => globular_accept G0 A0 | None => false end.
Definition h1 (a b : nat) : Ty K := arr star (var a) (var b).
(* x, y, z, f : x → y, g : y → z *)
Definition G1 : Ctx K := extend (extend (stars 3) (h1 0 1)) (h1 1 2).
Example out_of_order_composite : (accepts G1 (c_ G1 (h1 0 2)) (h1 0 2), globular_accept G1 (h1 0 2), pattern_globular (c_ G1 (h1 0 2)), dual_accepts G1 (c_ G1 (h1 0 2)) (h1 0 2)) = (true, false, true, true).
Proof. vm_compute. reflexivity. Qed.
(* x, y, f g h : x → y, a : f ⇒ g, b : g ⇒ h *)
Definition G3 : Ctx K := extend (extend (extend (extend (extend (stars 2) (h1 0 1)) (h1 0 1)) (h1 0 1)) (arr (h1 0 1) (var 2) (var 3))) (arr (h1 0 1) (var 3) (var 4)).
Definition C3 : Ty K := arr (h1 0 1) (var 2) (var 4).
Example out_of_order_cells : (accepts G3 (c_ G3 C3) C3, globular_accept G3 C3, pattern_globular (c_ G3 C3), dual_accepts G3 (c_ G3 C3) C3) = (true, false, true, true).
Proof. vm_compute. reflexivity. Qed.
(* The same cells in pasting order: x, y, f, g, a, h, b; the globular ≡ between
   the planar composite over G3 and the globular composite *)
Definition P3 : Ctx K := extend (extend (extend (extend (extend (stars 2) (h1 0 1)) (h1 0 1)) (arr (h1 0 1) (var 2) (var 3))) (h1 0 1)) (arr (h1 0 1) (var 3) (var 5)).
Definition C1 : Ty K := arr (h1 0 1) (var 2) (var 5).
Definition planar_comp : Tm K := cs G3 C3 [var 0; var 1; var 2; var 3; var 5; var 4; var 6].
Definition E1 : Ty K := eqv C1 planar_comp (c_ P3 C1).
Example nested_planar : (accepts P3 planar_comp C1, globular_accept P3 E1, accepts P3 (c_ P3 E1) E1, dual_accepts P3 (c_ P3 E1) E1) = (true, true, true, true).
Proof. vm_compute. reflexivity. Qed.

(* The accepted types of Core/PlanarComparison.v, whose terms are read at their contractions, and the transports of
   the patterns of Core/PlanarTreeExamples.v: D(t) is typed at D(A), and D(D(t)) at D(D(A)). (By "Review the Rocq port".) *)
Definition dual_twice G A := let t := c_ G A in (accepts G t A, check_ctx K tree_table (check_premises K tree_table 40) (map_ctx D G), dual_accepts G t A,
  accepts G (map_tm D (map_tm D t)) (map_ty D (map_ty D A))).
Definition yes := (true, true, true, true).
Module PC := PlanarComparison.
Example comparisons_dual : let ns := seq 0 4 in
  (map (fun n => dual_twice (PC.Carry n) (PC.mor (map PC.x' (seq 0 n)) (PC.x' n))) ns,
   map (fun n => dual_twice (PC.One n) (eqv (PC.mor (map var (seq 0 n)) (var n)) (PC.at_one n (var (S n))) (var (S n)))) ns,
   map (fun s => dual_twice (PC.Copies s) (PC.hat s)) PC.shapes, map (fun n => dual_twice (PC.Cell n) (PC.carried n)) ns, map (fun n => dual_twice (PC.Two n) (PC.cells_hat n)) ns)
  = (repeat yes 4, repeat yes 4, repeat yes 6, repeat yes 4, repeat yes 4).
Proof. vm_compute. reflexivity. Qed.
Example transported_dual : map (fun '(G, A) => dual_twice G (PC.transport_ty A))
  [(W, whisker); (V, vwhisker); (H, hwhisker); (Dl, Tl); (Dr, Tr); (Sq, square); (Da, Ta); (Dal, Tal); (RL, root_leaf); (P, interchange); (three, assoc)] = repeat yes 11.
Proof. vm_compute. reflexivity. Qed.
