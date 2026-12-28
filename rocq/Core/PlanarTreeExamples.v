(* Checks of Core/PlanarTree.v: composition of multimaps as a coherence *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree.
Import ListNotations.

Local Abbreviation K := pname.
Local Abbreviation T := tree_table.
Definition accepts G t A := checks K T 40 G t A.
Definition ctx_ok G := check_ctx K T (check_premises K T 40) G.
Definition ty_ok G A := andb (ctx_ok G) (check_ty K T (check_premises K T 40) G A).
Definition sl (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition c_ D A := coh_ rule D A (ids (len D)).
Definition cs D A ts := coh_ rule D A (sl ts).
Definition hom vs z : Ty K := arr star (objlist mmh vs) (var z).

(* The composite of f : x → y and g : y → z is a coherence over the tree (x, y, z, f, g) *)
Definition fg : Ctx K := extend (extend (stars 3) (hom [0] 1)) (hom [1] 2).
Example composite : accepts fg (c_ fg (hom [0] 2)) (hom [0] 2) = true.
Proof. vm_compute. reflexivity. Qed.
(* The identity is the tree with no vertex *)
Example identity : accepts (stars 1) (c_ (stars 1) (hom [0] 0)) (hom [0] 0) = true.
Proof. vm_compute. reflexivity. Qed.
(* Not the reverse, and not with an unused object *)
Example reverse_refused : accepts fg (c_ fg (hom [2] 0)) (hom [2] 0) = false.
Proof. vm_compute. reflexivity. Qed.
Definition fg' : Ctx K := extend fg star.
Example unused_control : ty_ok fg' (hom [0] 2) = true.
Proof. vm_compute. reflexivity. Qed.
Example unused_refused : accepts fg' (c_ fg' (hom [0] 2)) (hom [0] 2) = false.
Proof. vm_compute. reflexivity. Qed.

(* Two inputs: f : (x, y ▸ z), g : (w ▸ x) compose to (w, y ▸ z) *)
Definition bin : Ctx K := extend (extend (stars 4) (hom [0; 1] 2)) (hom [3] 0).
Example binary_composite : accepts bin (c_ bin (hom [3; 1] 2)) (hom [3; 1] 2) = true.
Proof. vm_compute. reflexivity. Qed.
Example binary_wrong_order_control : ty_ok bin (hom [1; 3] 2) = true.
Proof. vm_compute. reflexivity. Qed.
Example binary_wrong_order_refused : accepts bin (c_ bin (hom [1; 3] 2)) (hom [1; 3] 2) = false.
Proof. vm_compute. reflexivity. Qed.

(* Associativity, with every composite a coherence. a b c d = 0 … 3,
   f : a → b (4), g : b → c (5), h : c → d (6) *)
Definition three : Ctx K := extend (extend (extend (stars 4) (hom [0] 1)) (hom [1] 2)) (hom [2] 3).
Definition comp x y z f g := cs fg (hom [0] 2) [var x; var y; var z; f; g].
Definition gf := comp 0 1 2 (var 4) (var 5).
Definition hg := comp 1 2 3 (var 5) (var 6).
Definition left := comp 0 2 3 gf (var 6).
Definition right := comp 0 1 3 (var 4) hg.
Example left_typed : accepts three left (hom [0] 3) = true.
Proof. vm_compute. reflexivity. Qed.
Definition assoc : Ty K := arr (hom [0] 3) left right.
Example associativity : accepts three (c_ three assoc) assoc = true.
Proof. vm_compute. reflexivity. Qed.
Example associativity_eqv : accepts three (c_ three (eqv (hom [0] 3) left right)) (eqv (hom [0] 3) left right) = true.
Proof. vm_compute. reflexivity. Qed.
(* A unit law: f ; 1 ⇒ f *)
Definition idt x := cs (stars 1) (hom [0] 0) [var x].
Definition unit_law : Ty K := arr (hom [0] 1) (comp 0 1 1 (var 2) (idt 1)) (var 2).
Definition f_only : Ctx K := extend (stars 2) (hom [0] 1).
Example right_unit : accepts f_only (c_ f_only unit_law) unit_law = true.
Proof. vm_compute. reflexivity. Qed.
(* Two different composites are not joined: g ∘ f against h ∘ f with g ≠ h *)
Definition two_g : Ctx K := extend (extend (extend (stars 3) (hom [0] 1)) (hom [1] 2)) (hom [1] 2).
Definition bad : Ty K := arr (hom [0] 2) (comp 0 1 2 (var 3) (var 4)) (comp 0 1 2 (var 3) (var 5)).
Example distinct_control : ty_ok two_g bad = true.
Proof. vm_compute. reflexivity. Qed.
Example distinct_refused : accepts two_g (c_ two_g bad) bad = false.
Proof. vm_compute. reflexivity. Qed.

(* The one-input cases above are also the ordinary rule. The tree reading
   decides them on its own too: *)
Example associativity_by_trees : tree_side three assoc = true.
Proof. vm_compute. reflexivity. Qed.
Example distinct_by_trees : tree_side two_g bad = false.
Proof. vm_compute. reflexivity. Qed.

(* Interchange of disjoint slots, with both composites written as coherences
   of two-vertex trees. X Y Z A B = 0 … 4, f : ⟪X, Y⟫ → Z (5), g : A → X (6),
   h : B → Y (7). [in_left] composes into the first input, [in_right] into
   the second. *)
Definition P : Ctx K := extend (extend (extend (stars 5) (hom [0; 1] 2)) (hom [3] 0)) (hom [4] 1).
(* trees: x y z w, f : (x, y ▸ z), g : (w ▸ x)  and  x y z w, f : (x, y ▸ z), g : (w ▸ y) *)
Definition binR : Ctx K := extend (extend (stars 4) (hom [0; 1] 2)) (hom [3] 1).
Definition in_left x y z w f g := cs bin (hom [3; 1] 2) [var x; var y; var z; var w; f; g].
Definition in_right x y z w f g := cs binR (hom [0; 3] 2) [var x; var y; var z; var w; f; g].
Definition g_first := in_right 3 1 2 4 (in_left 0 1 2 3 (var 5) (var 6)) (var 7).
Definition h_first := in_left 0 4 2 3 (in_right 0 1 2 4 (var 5) (var 7)) (var 6).
Example g_first_typed : accepts P g_first (hom [3; 4] 2) = true.
Proof. vm_compute. reflexivity. Qed.
Definition interchange : Ty K := arr (hom [3; 4] 2) g_first h_first.
Example interchange_as_coherences : accepts P (c_ P interchange) interchange = true.
Proof. vm_compute. reflexivity. Qed.

(* Cells at one vertex. x y z w = 0 … 3, f f' : (x, y ▸ z) (4, 5),
   α : f ⇒ f' (6), g : (w ▸ x) (7): whiskering α by g. *)
Definition W : Ctx K := extend (extend (extend (extend (stars 4) (hom [0; 1] 2)) (hom [0; 1] 2)) (arr (hom [0; 1] 2) (var 4) (var 5))) (hom [3] 0).
Definition whisker : Ty K := arr (hom [3; 1] 2) (in_left 0 1 2 3 (var 4) (var 7)) (in_left 0 1 2 3 (var 5) (var 7)).
Example whisker_accepted : accepts W (c_ W whisker) whisker = true.
Proof. vm_compute. reflexivity. Qed.
Definition backwards : Ty K := arr (hom [3; 1] 2) (in_left 0 1 2 3 (var 5) (var 7)) (in_left 0 1 2 3 (var 4) (var 7)).
Example backwards_control : ty_ok W backwards = true.
Proof. vm_compute. reflexivity. Qed.
Example backwards_refused : accepts W (c_ W backwards) backwards = false.
Proof. vm_compute. reflexivity. Qed.
(* Without α: the two ends are equal, and the identity is the one cell between them *)
Definition lost : Ty K := arr (hom [3; 1] 2) (in_left 0 1 2 3 (var 4) (var 7)) (in_left 0 1 2 3 (var 4) (var 7)).
Example lost_control : ty_ok W lost = true.
Proof. vm_compute. reflexivity. Qed.
Example lost_accepted : accepts W (c_ W lost) lost = true.
Proof. vm_compute. reflexivity. Qed.
(* A vertical pair α : f ⇒ f', β : f' ⇒ f'' at one vertex, whiskered by g *)
Definition V : Ctx K := extend (extend (extend (extend (extend (extend (stars 4) (hom [0; 1] 2)) (hom [0; 1] 2)) (arr (hom [0; 1] 2) (var 4) (var 5))) (hom [0; 1] 2)) (arr (hom [0; 1] 2) (var 5) (var 7))) (hom [3] 0).
Definition vwhisker : Ty K := arr (hom [3; 1] 2) (in_left 0 1 2 3 (var 4) (var 9)) (in_left 0 1 2 3 (var 7) (var 9)).
Example vertical_whisker : accepts V (c_ V vwhisker) vwhisker = true.
Proof. vm_compute. reflexivity. Qed.
Definition vhalf : Ty K := arr (hom [3; 1] 2) (in_left 0 1 2 3 (var 4) (var 9)) (in_left 0 1 2 3 (var 5) (var 9)).
Example vertical_half_control : ty_ok V vhalf = true.
Proof. vm_compute. reflexivity. Qed.
Example vertical_half_refused : accepts V (c_ V vhalf) vhalf = true.
Proof. vm_compute. reflexivity. Qed.
(* An unused cell is refused: α : f ⇒ f, and f ⇒ f *)
Definition loop : Ctx K := extend (extend (stars 2) (hom [0] 1)) (arr (hom [0] 1) (var 2) (var 2)).
Definition ff : Ty K := arr (hom [0] 1) (var 2) (var 2).
Example loop_control : ty_ok loop ff = true.
Proof. vm_compute. reflexivity. Qed.
Example loop_refused : accepts loop (c_ loop ff) ff = false.
Proof. vm_compute. reflexivity. Qed.

(* Nullary multimaps ( ▸ z), a term of type ⟪⟫ → z. x y = 0, 1; c : ( ▸ x) (2), f : (x ▸ y) (3):
   the composite f ∘ c : ( ▸ y), a closed tree *)
Definition cf : Ctx K := extend (extend (stars 2) (hom [] 0)) (hom [0] 1).
Example nullary_formed : ty_ok cf (hom [] 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example nullary_composite : accepts cf (c_ cf (hom [] 1)) (hom [] 1) = true.
Proof. vm_compute. reflexivity. Qed.
(* f : (x, y ▸ z) with c : ( ▸ x) filled in on the left gives (y ▸ z) *)
Definition cl : Ctx K := extend (extend (stars 3) (hom [0; 1] 2)) (hom [] 0).
Example nullary_in_left_slot : accepts cl (c_ cl (hom [1] 2)) (hom [1] 2) = true.
Proof. vm_compute. reflexivity. Qed.
(* Not with c's input kept: (x, y ▸ z) is not what the tree pastes to *)
Example nullary_slot_kept_refused : accepts cl (c_ cl (hom [0; 1] 2)) (hom [0; 1] 2) = false.
Proof. vm_compute. reflexivity. Qed.

(* Higher cells at one vertex (the input word). x y z w = 0 … 3, f f' : (x, y ▸ z) (4, 5),
   α β : f ⇒ f' (6, 7), Γ : α ⇛ β (8), g : (w ▸ x) (9): Γ whiskered by g, between the
   whiskerings of α and β, which are themselves coherences of the tree W above *)
Definition H : Ctx K := extend (extend (extend (extend (extend (extend (stars 4) (hom [0; 1] 2)) (hom [0; 1] 2))
  (arr (hom [0; 1] 2) (var 4) (var 5))) (arr (hom [0; 1] 2) (var 4) (var 5)))
  (arr (arr (hom [0; 1] 2) (var 4) (var 5)) (var 6) (var 7))) (hom [3] 0).
Definition wh (a : nat) := cs W whisker [var 0; var 1; var 2; var 3; var 4; var 5; var a; var 9].
Definition fg_ty : Ty K := arr (hom [3; 1] 2) (in_left 0 1 2 3 (var 4) (var 9)) (in_left 0 1 2 3 (var 5) (var 9)).
Definition hwhisker : Ty K := arr fg_ty (wh 6) (wh 7).
Example cell3_whisker_control : ty_ok H hwhisker = true.
Proof. vm_compute. reflexivity. Qed.
Example cell3_whisker : accepts H (c_ H hwhisker) hwhisker = true.
Proof. vm_compute. reflexivity. Qed.
(* not backwards *)
Definition hback : Ty K := arr fg_ty (wh 7) (wh 6).
Example cell3_back_control : ty_ok H hback = true.
Proof. vm_compute. reflexivity. Qed.
Example cell3_back_refused : accepts H (c_ H hback) hback = false.
Proof. vm_compute. reflexivity. Qed.
(* Γ unused: α ⇛ α *)
Definition hloop : Ty K := arr fg_ty (wh 6) (wh 6).
Example cell3_unused_refused : accepts H (c_ H hloop) hloop = true.
Proof. vm_compute. reflexivity. Qed.
(* the type of Γ as ≡ is a different cell: Γ : α ⇛ β does not give α ≡ β *)
Definition heqv : Ty K := eqv fg_ty (wh 6) (wh 7).
Example cell3_eqv_refused : accepts H (c_ H heqv) heqv = false.
Proof. vm_compute. reflexivity. Qed.
(* A cell at each of two vertices, α : f ⇒ f' in the last gap of f and γ : g ⇒ g' in
   the last gap of g, which is below the first input of f: the word is w, ⟦γ⟧, y, ⟦α⟧,
   the shapes do not stand together, so refused *)
Definition TwoV : Ctx K := extend (extend (extend (extend (extend (stars 4) (hom [0; 1] 2)) (hom [0; 1] 2))
  (arr (hom [0; 1] 2) (var 4) (var 5))) (hom [3] 0)) (hom [3] 0).
Definition TwoV' : Ctx K := extend TwoV (arr (hom [3] 0) (var 7) (var 8)).
Definition both : Ty K := arr (hom [3; 1] 2) (in_left 0 1 2 3 (var 4) (var 7)) (in_left 0 1 2 3 (var 5) (var 8)).
Example two_vertices_control : ty_ok TwoV' both = true.
Proof. vm_compute. reflexivity. Qed.
Example two_vertices_refused : accepts TwoV' (c_ TwoV' both) both = false.
Proof. vm_compute. reflexivity. Qed.

(* Shapes standing together at the leaves of one vertex (the input word): the total
   cell of D¹ ⊗ D¹. X Y T = 0 1 2, m : (X, Y ▸ T) (3), p p' : ( ▸ X) (4, 5),
   a : p ⇒ p' (6), q q' : ( ▸ Y) (7, 8), b : q ⇒ q' (9). *)
Definition Dpq : Ctx K := extend (extend (extend (stars 3) (hom [0; 1] 2)) (hom [] 0)) (hom [] 1).
Definition pq x y := cs Dpq (hom [] 2) [var 0; var 1; var 2; var 3; var x; var y].
Definition Dl : Ctx K := extend (extend (extend (extend (extend (stars 3) (hom [0; 1] 2)) (hom [] 0)) (hom [] 0)) (arr (hom [] 0) (var 4) (var 5))) (hom [] 1).
Definition Tl : Ty K := arr (hom [] 2) (pq 4 7) (pq 5 7).
Definition al x x' a y := cs Dl Tl [var 0; var 1; var 2; var 3; var x; var x'; var a; var y].
Definition Dr : Ctx K := extend (extend (extend (extend (extend (stars 3) (hom [0; 1] 2)) (hom [] 0)) (hom [] 1)) (hom [] 1)) (arr (hom [] 1) (var 5) (var 6)).
Definition Tr : Ty K := arr (hom [] 2) (pq 4 5) (pq 4 6).
Definition br x y y' b := cs Dr Tr [var 0; var 1; var 2; var 3; var x; var y; var y'; var b].
Example cell_at_left_leaf : accepts Dl (c_ Dl Tl) Tl = true.
Proof. vm_compute. reflexivity. Qed.
Example cell_at_right_leaf : accepts Dr (c_ Dr Tr) Tr = true.
Proof. vm_compute. reflexivity. Qed.
Definition Sq : Ctx K := extend (extend (extend (extend (extend (extend (extend (stars 3) (hom [0; 1] 2))
  (hom [] 0)) (hom [] 0)) (arr (hom [] 0) (var 4) (var 5))) (hom [] 1)) (hom [] 1)) (arr (hom [] 1) (var 7) (var 8)).
Definition sq_base : Ty K := arr (hom [] 2) (pq 4 7) (pq 5 8).
(* (m ∘ ⟪p, b⟫) ; (m ∘ ⟪a, q′⟫)  ⇛  (m ∘ ⟪a, q⟫) ; (m ∘ ⟪p′, b⟫) *)
Definition way2 := then_ (hom [] 2) (pq 4 7) (pq 4 8) (pq 5 8) (br 4 7 8 9) (al 4 5 6 8).
Definition way1 := then_ (hom [] 2) (pq 4 7) (pq 5 7) (pq 5 8) (al 4 5 6 7) (br 5 7 8 9).
Definition square : Ty K := arr sq_base way2 way1.
Example square_control : ty_ok Sq square = true.
Proof. vm_compute. reflexivity. Qed.
Example total_cell_D1_D1 : accepts Sq (c_ Sq square) square = true.
Proof. vm_compute. reflexivity. Qed.
(* lax, not pseudo: not the other way, and not as ≡ *)
Definition square_back : Ty K := arr sq_base way1 way2.
Example square_back_refused : accepts Sq (c_ Sq square_back) square_back = false.
Proof. vm_compute. reflexivity. Qed.
Definition square_eqv : Ty K := eqv sq_base way2 way1.
Example square_eqv_refused : accepts Sq (c_ Sq square_eqv) square_eqv = false.
Proof. vm_compute. reflexivity. Qed.

(* A cell at each of two vertices, the root and a nullary leaf below it
   (the input word). X Z = 0 1, m m' : (X ▸ Z) (2, 3),
   α : m ⇒ m' (4), p p' : ( ▸ X) (5, 6), a : p ⇒ p' (7). Curried, Θ′ is
   u →p,p'→ X →m̂,m̂'→ Z with a and α, a globular context; with directed cells
   the two whiskered composites are joined by the interchanger, one way. *)
Definition Dmp : Ctx K := extend (extend (stars 2) (hom [0] 1)) (hom [] 0).
Definition mp x y := cs Dmp (hom [] 1) [var 0; var 1; var x; var y].
(* a ▹ m : m ∘ p ⇒ m ∘ p' *)
Definition Da : Ctx K := extend (extend (extend (extend (stars 2) (hom [0] 1)) (hom [] 0)) (hom [] 0)) (arr (hom [] 0) (var 3) (var 4)).
Definition Ta : Ty K := arr (hom [] 1) (mp 2 3) (mp 2 4).
Definition wa m x x' a := cs Da Ta [var 0; var 1; var m; var x; var x'; var a].
(* p ◃ α : m ∘ p ⇒ m' ∘ p *)
Definition Dal : Ctx K := extend (extend (extend (extend (stars 2) (hom [0] 1)) (hom [0] 1)) (arr (hom [0] 1) (var 2) (var 3))) (hom [] 0).
Definition Tal : Ty K := arr (hom [] 1) (mp 2 5) (mp 3 5).
Definition wal m m' al x := cs Dal Tal [var 0; var 1; var m; var m'; var al; var x].
Example cell_at_leaf_under_root : accepts Da (c_ Da Ta) Ta = true.
Proof. vm_compute. reflexivity. Qed.
Example cell_at_root_over_leaf : accepts Dal (c_ Dal Tal) Tal = true.
Proof. vm_compute. reflexivity. Qed.
Definition RL : Ctx K := extend (extend (extend (extend (extend (extend (stars 2) (hom [0] 1)) (hom [0] 1))
  (arr (hom [0] 1) (var 2) (var 3))) (hom [] 0)) (hom [] 0)) (arr (hom [] 0) (var 5) (var 6)).
Definition rl_base : Ty K := arr (hom [] 1) (mp 2 5) (mp 3 6).
(* (p ◃ α) ; (a ▹ m')  ⇛  (a ▹ m) ; (p' ◃ α) *)
Definition rl_way2 := then_ (hom [] 1) (mp 2 5) (mp 3 5) (mp 3 6) (wal 2 3 4 5) (wa 3 5 6 7).
Definition rl_way1 := then_ (hom [] 1) (mp 2 5) (mp 2 6) (mp 3 6) (wa 2 5 6 7) (wal 2 3 4 6).
Definition root_leaf : Ty K := arr rl_base rl_way2 rl_way1.
Example root_leaf_control : ty_ok RL root_leaf = true.
Proof. vm_compute. reflexivity. Qed.
Example root_and_leaf : accepts RL (c_ RL root_leaf) root_leaf = true.
Proof. vm_compute. reflexivity. Qed.
(* lax: not the other way, not as ≡, and no single cell m ∘ p ⇒ m' ∘ p' *)
Definition root_leaf_back : Ty K := arr rl_base rl_way1 rl_way2.
Example root_leaf_back_refused : accepts RL (c_ RL root_leaf_back) root_leaf_back = false.
Proof. vm_compute. reflexivity. Qed.
Definition root_leaf_eqv : Ty K := eqv rl_base rl_way2 rl_way1.
Example root_leaf_eqv_refused : accepts RL (c_ RL root_leaf_eqv) root_leaf_eqv = false.
Proof. vm_compute. reflexivity. Qed.
Example root_leaf_composite_refused : accepts RL (c_ RL rl_base) rl_base = false.
Proof. vm_compute. reflexivity. Qed.
(* Cells at several vertices in other gaps, with open inputs: Core/PlanarWordExamples.v. *)

(* A cell of dimension 2 between maps at the root over a cell at a nullary leaf.
   X Z = 0 1, m m' : (X ▸ Z) (2, 3), α β : m ⇒ m' (4, 5), Γ : α ⇛ β (6),
   p p' : ( ▸ X) (7, 8), a : p ⇒ p' (9). Γ ◃ p : (p ◃ α) ⇛ (p ◃ β) is the input word
   with Γ's globe at the root, one way only. *)
Definition GR : Ctx K := extend (extend (extend (extend (extend (extend (stars 2) (hom [0] 1)) (hom [0] 1))
  (arr (hom [0] 1) (var 2) (var 3))) (arr (hom [0] 1) (var 2) (var 3))) (arr (arr (hom [0] 1) (var 2) (var 3)) (var 4) (var 5))) (hom [] 0).
Definition gamma_p : Ty K := arr (arr (hom [] 1) (mp 2 7) (mp 3 7)) (wal 2 3 4 7) (wal 2 3 5 7).
Example gamma_whisker : accepts GR (c_ GR gamma_p) gamma_p = true.
Proof. vm_compute. reflexivity. Qed.
Definition gamma_p_back : Ty K := arr (arr (hom [] 1) (mp 2 7) (mp 3 7)) (wal 2 3 5 7) (wal 2 3 4 7).
Example gamma_whisker_back_refused : accepts GR (c_ GR gamma_p_back) gamma_p_back = false.
Proof. vm_compute. reflexivity. Qed.
(* With a at the leaf: (Γ ◃ p) ; (a ▹ m′), from (p ◃ α) ; (a ▹ m′) to (p ◃ β) ; (a ▹ m′),
   at the level of then_. It is the whiskering of Γ ◃ p by a ▹ m′, a CaTT coherence over
   the two ([gamma_then]). As one coherence over the whole context it is refused: the
   input word reads Θ′ = u →p,p′→ X →m,m′→ Z with a, α, β, Γ, curried the Gray tensor
   D¹ ⊗ D² of dimension 3 in the hom, and the globular rule takes operations of the
   full dimension only, while this cell has dimension 2 there; in the Gray tensor it
   is a composite, not a generator, as the term shows. *)
Definition GRa' : Ctx K := extend (extend GR (hom [] 0)) (arr (hom [] 0) (var 7) (var 8)).
Definition via al := then_ (hom [] 1) (mp 2 7) (mp 3 7) (mp 3 8) (wal 2 3 al 7) (wa 3 7 8 9).
Definition gamma_then : Ty K := arr (arr (hom [] 1) (mp 2 7) (mp 3 8)) (via 4) (via 5).
Example gamma_then_control : ty_ok GRa' gamma_then = true.
Proof. vm_compute. reflexivity. Qed.
Example gamma_then_one_coherence_refused : accepts GRa' (c_ GRa' gamma_then) gamma_then = false.
Proof. vm_compute. reflexivity. Qed.
Definition o01 : Ty K := arr star (var 0) (var 1).
Definition W3 : Ctx K := extend (extend (extend (extend (extend (extend (extend (stars 2) o01) o01) o01) (arr o01 (var 2) (var 3))) (arr o01 (var 2) (var 3))) (arr (arr o01 (var 2) (var 3)) (var 5) (var 6))) (arr o01 (var 3) (var 4)).
Definition T3 : Ty K := arr (arr o01 (var 2) (var 4)) (then_ o01 (var 2) (var 3) (var 4) (var 5) (var 8)) (then_ o01 (var 2) (var 3) (var 4) (var 6) (var 8)).
Definition gamma_then_tm : Tm K :=
  coh_ rule W3 T3 (sl [objlist mmh []; var 1; mp 2 7; mp 3 7; mp 3 8; wal 2 3 4 7; wal 2 3 5 7; c_ GR gamma_p; wa 3 7 8 9]).
Example gamma_then_composite : accepts GRa' gamma_then_tm gamma_then = true.
Proof. vm_compute. reflexivity. Qed.
