(* The input word of Core/PlanarTree.v (word_case) on the table of
   notes/reviews/coherence-rule-mirror-second-reading-2026-12-23.md §2: of two cells
   at different vertices standing together in the word, the one later in the word is
   first in the source of the interchanger, and there is none the other way. Each row
   gives the two whiskered composites, the square from the later-first one to the
   other (accepted), and its reverse (refused). The cells carry their gaps
   (Core/Syntax.v, arrg: 0 the last gap, 1 the first, k + 2 the gap with k + 1
   inputs after it). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree.
Import ListNotations.

Local Abbreviation K := pname.
Local Abbreviation T := tree_table.
Definition accepts G t A := checks K T 40 G t A.
Definition ctx_ok G := check_ctx K T (check_premises K T 40) G.
Definition ty_ok G A := andb (ctx_ok G) (check_ty K T (check_premises K T 40) G A).
Definition sl (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition cx (As : list (Ty K)) : Ctx K := fold_left (@extend K) As empty.
Definition cs D A ts := coh_ rule D A (sl ts).
Definition c_ D A := coh_ rule D A (ids (len D)).
Definition hom vs z : Ty K := arr star (objlist mmh vs) (var z).
Definition v : nat -> Tm K := var.
Definition vs l : list (Tm K) := map var l.
Definition st n : list (Ty K) := repeat star n.

(* p ; q for cells p : f ⇒ m, q : m ⇒ h between maps with n inputs, in the gap g:
   a coherence over one vertex *)
Definition VC n g := cx (st (S n) ++ [hom (seq 0 n) n; hom (seq 0 n) n; hom (seq 0 n) n;
  arrg (hom (seq 0 n) n) (v (S n)) (v (n + 2)) g; arrg (hom (seq 0 n) n) (v (n + 2)) (v (n + 3)) g]).
Definition VT n g := arrg (hom (seq 0 n) n) (v (S n)) (v (n + 3)) g.
Definition vthen n g (objs : list (Tm K)) f m h p q := cs (VC n g) (VT n g) (objs ++ [f; m; h; p; q]).
Example vthen_middle : accepts (VC 2 2) (c_ (VC 2 2) (VT 2 2)) (VT 2 2) = true. Proof. vm_compute. reflexivity. Qed.

(* Rows 1 and 2: one input, f ; g with f f' : X → Y, α : f ⇒ f' and g g' : Y → Z,
   β : g ⇒ g', both in the gap gp. X Y Z = 0 1 2, f f' α = 3 4 5, g g' β = 6 7 8. *)
Definition R1 gp := cx (st 3 ++ [hom [0] 1; hom [0] 1; arrg (hom [0] 1) (v 3) (v 4) gp; hom [1] 2; hom [1] 2; arrg (hom [1] 2) (v 6) (v 7) gp]).
Definition FG := cx (st 3 ++ [hom [0] 1; hom [1] 2]).
Definition comp1 x y := cs FG (hom [0] 2) (vs [0; 1; 2; x; y]).
Definition Da1 gp := cx (st 3 ++ [hom [0] 1; hom [0] 1; arrg (hom [0] 1) (v 3) (v 4) gp; hom [1] 2]).
Definition aw1 gp f f' a y := cs (Da1 gp) (arrg (hom [0] 2) (comp1 3 6) (comp1 4 6) gp) (vs [0; 1; 2; f; f'; a; y]).
Definition Db1 gp := cx (st 3 ++ [hom [0] 1; hom [1] 2; hom [1] 2; arrg (hom [1] 2) (v 4) (v 5) gp]).
Definition bw1 gp x y y' b := cs (Db1 gp) (arrg (hom [0] 2) (comp1 3 4) (comp1 3 5) gp) (vs [0; 1; 2; x; y; y'; b]).
Definition a_first1 gp := vthen 1 gp (vs [0; 2]) (comp1 3 6) (comp1 4 6) (comp1 4 7) (aw1 gp 3 4 5 6) (bw1 gp 4 6 7 8).
Definition b_first1 gp := vthen 1 gp (vs [0; 2]) (comp1 3 6) (comp1 3 7) (comp1 4 7) (bw1 gp 3 6 7 8) (aw1 gp 3 4 5 7).
Definition sq1 gp s t := arrg (arrg (hom [0] 2) (comp1 3 6) (comp1 4 7) gp) s t gp.

(* Row 4: h : (A, B ▸ Z), a a' : X → A with α in its last gap, b b' : Y → B with β in
   its first gap. Word X, ⟦α⟧, ⟦β⟧, Y: the block has one input after it (gap 2).
   X Y A B Z = 0 … 4, h = 5, a a' α = 6 7 8, b b' β = 9 10 11. *)
Definition R4 := cx (st 5 ++ [hom [2; 3] 4; hom [0] 2; hom [0] 2; arr (hom [0] 2) (v 6) (v 7); hom [1] 3; hom [1] 3; arrg (hom [1] 3) (v 9) (v 10) 1]).
Definition H4 := cx (st 5 ++ [hom [2; 3] 4; hom [0] 2; hom [1] 3]).
Definition comp4 x y := cs H4 (hom [0; 1] 4) (vs [0; 1; 2; 3; 4; 5; x; y]).
Definition Da4 := cx (st 5 ++ [hom [2; 3] 4; hom [0] 2; hom [0] 2; arr (hom [0] 2) (v 6) (v 7); hom [1] 3]).
Definition aw4 a a' al b := cs Da4 (arrg (hom [0; 1] 4) (comp4 6 9) (comp4 7 9) 2) (vs [0; 1; 2; 3; 4; 5; a; a'; al; b]).
Definition Db4 := cx (st 5 ++ [hom [2; 3] 4; hom [0] 2; hom [1] 3; hom [1] 3; arrg (hom [1] 3) (v 7) (v 8) 1]).
Definition bw4 a b b' be := cs Db4 (arrg (hom [0; 1] 4) (comp4 6 7) (comp4 6 8) 2) (vs [0; 1; 2; 3; 4; 5; a; b; b'; be]).
Definition a_first4 := vthen 2 2 (vs [0; 1; 4]) (comp4 6 9) (comp4 7 9) (comp4 7 10) (aw4 6 7 8 9) (bw4 7 9 10 11).
Definition b_first4 := vthen 2 2 (vs [0; 1; 4]) (comp4 6 9) (comp4 6 10) (comp4 7 10) (bw4 6 9 10 11) (aw4 6 7 8 10).
Definition sq4 s t := arrg (arrg (hom [0; 1] 4) (comp4 6 9) (comp4 7 10) 2) s t 2.

(* Row 5: h h' : (A, B ▸ Z) with ω in the middle gap, a a' : X → A with α in its
   last gap, B open. Word X, ⟦α⟧, ⟦ω⟧, B (gap 2).
   X A B Z = 0 … 3, h h' ω = 4 5 6, a a' α = 7 8 9. *)
Definition R5 := cx (st 4 ++ [hom [1; 2] 3; hom [1; 2] 3; arrg (hom [1; 2] 3) (v 4) (v 5) 2; hom [0] 1; hom [0] 1; arr (hom [0] 1) (v 7) (v 8)]).
Definition H5 := cx (st 4 ++ [hom [1; 2] 3; hom [0] 1]).
Definition comp5 hh x := cs H5 (hom [0; 2] 3) (vs [0; 1; 2; 3; hh; x]).
Definition Dw5 := cx (st 4 ++ [hom [1; 2] 3; hom [1; 2] 3; arrg (hom [1; 2] 3) (v 4) (v 5) 2; hom [0] 1]).
Definition ww5 hh hh' w x := cs Dw5 (arrg (hom [0; 2] 3) (comp5 4 7) (comp5 5 7) 2) (vs [0; 1; 2; 3; hh; hh'; w; x]).
Definition Da5 := cx (st 4 ++ [hom [1; 2] 3; hom [0] 1; hom [0] 1; arr (hom [0] 1) (v 5) (v 6)]).
Definition aw5 hh x x' al := cs Da5 (arrg (hom [0; 2] 3) (comp5 4 5) (comp5 4 6) 2) (vs [0; 1; 2; 3; hh; x; x'; al]).
Definition w_first5 := vthen 2 2 (vs [0; 2; 3]) (comp5 4 7) (comp5 5 7) (comp5 5 8) (ww5 4 5 6 7) (aw5 5 7 8 9).
Definition a_first5 := vthen 2 2 (vs [0; 2; 3]) (comp5 4 7) (comp5 4 8) (comp5 5 8) (aw5 4 7 8 9) (ww5 4 5 6 8).
Definition sq5 s t := arrg (arrg (hom [0; 2] 3) (comp5 4 7) (comp5 5 8) 2) s t 2.

(* Row 6: h h' : (A, B ▸ Z) with ω in the middle gap, b b' : Y → B with β in its first
   gap, A open. Word A, ⟦ω⟧, ⟦β⟧, Y (gap 2).
   A Y B Z = 0 … 3, h h' ω = 4 5 6, b b' β = 7 8 9. *)
Definition R6 := cx (st 4 ++ [hom [0; 2] 3; hom [0; 2] 3; arrg (hom [0; 2] 3) (v 4) (v 5) 2; hom [1] 2; hom [1] 2; arrg (hom [1] 2) (v 7) (v 8) 1]).
Definition H6 := cx (st 4 ++ [hom [0; 2] 3; hom [1] 2]).
Definition comp6 hh y := cs H6 (hom [0; 1] 3) (vs [0; 1; 2; 3; hh; y]).
Definition Dw6 := cx (st 4 ++ [hom [0; 2] 3; hom [0; 2] 3; arrg (hom [0; 2] 3) (v 4) (v 5) 2; hom [1] 2]).
Definition ww6 hh hh' w y := cs Dw6 (arrg (hom [0; 1] 3) (comp6 4 7) (comp6 5 7) 2) (vs [0; 1; 2; 3; hh; hh'; w; y]).
Definition Db6 := cx (st 4 ++ [hom [0; 2] 3; hom [1] 2; hom [1] 2; arrg (hom [1] 2) (v 5) (v 6) 1]).
Definition bw6 hh y y' be := cs Db6 (arrg (hom [0; 1] 3) (comp6 4 5) (comp6 4 6) 2) (vs [0; 1; 2; 3; hh; y; y'; be]).
Definition w_first6 := vthen 2 2 (vs [0; 1; 3]) (comp6 4 7) (comp6 5 7) (comp6 5 8) (ww6 4 5 6 7) (bw6 5 7 8 9).
Definition b_first6 := vthen 2 2 (vs [0; 1; 3]) (comp6 4 7) (comp6 4 8) (comp6 5 8) (bw6 4 7 8 9) (ww6 4 5 6 8).
Definition sq6 s t := arrg (arrg (hom [0; 1] 3) (comp6 4 7) (comp6 5 8) 2) s t 2.

(* Row 7: h h' : (D, C ▸ Z) with ω in the first gap, k k' : (A, B ▸ D) with α in the
   first gap, C open. Word ⟦ω⟧, ⟦α⟧, A, B, C (gap 1).
   A B C D Z = 0 … 4, h h' ω = 5 6 7, k k' α = 8 9 10. *)
Definition R7 := cx (st 5 ++ [hom [3; 2] 4; hom [3; 2] 4; arrg (hom [3; 2] 4) (v 5) (v 6) 1; hom [0; 1] 3; hom [0; 1] 3; arrg (hom [0; 1] 3) (v 8) (v 9) 1]).
Definition H7 := cx (st 5 ++ [hom [3; 2] 4; hom [0; 1] 3]).
Definition comp7 hh kk := cs H7 (hom [0; 1; 2] 4) (vs [0; 1; 2; 3; 4; hh; kk]).
Definition Dw7 := cx (st 5 ++ [hom [3; 2] 4; hom [3; 2] 4; arrg (hom [3; 2] 4) (v 5) (v 6) 1; hom [0; 1] 3]).
Definition ww7 hh hh' w kk := cs Dw7 (arrg (hom [0; 1; 2] 4) (comp7 5 8) (comp7 6 8) 1) (vs [0; 1; 2; 3; 4; hh; hh'; w; kk]).
Definition Da7 := cx (st 5 ++ [hom [3; 2] 4; hom [0; 1] 3; hom [0; 1] 3; arrg (hom [0; 1] 3) (v 6) (v 7) 1]).
Definition aw7 hh kk kk' al := cs Da7 (arrg (hom [0; 1; 2] 4) (comp7 5 6) (comp7 5 7) 1) (vs [0; 1; 2; 3; 4; hh; kk; kk'; al]).
Definition a_first7 := vthen 3 1 (vs [0; 1; 2; 4]) (comp7 5 8) (comp7 5 9) (comp7 6 9) (aw7 5 8 9 10) (ww7 5 6 7 9).
Definition w_first7 := vthen 3 1 (vs [0; 1; 2; 4]) (comp7 5 8) (comp7 6 8) (comp7 6 9) (ww7 5 6 7 8) (aw7 6 8 9 10).
Definition sq7 s t := arrg (arrg (hom [0; 1; 2] 4) (comp7 5 8) (comp7 6 9) 1) s t 1.

(* A square and whether it is a coherence: (well formed, accepted) *)
Definition chk G A := (ty_ok G A, accepts G (c_ G A) A).

(* Row 1: both in the last gap. Word X, ⟦α⟧, ⟦β⟧: β ⇒ α *)
Example row1 : [chk (R1 0) (sq1 0 (b_first1 0) (a_first1 0)); chk (R1 0) (sq1 0 (a_first1 0) (b_first1 0))] = [(true, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.
(* Row 2, the mirror of row 1: both in the first gap. Word ⟦β⟧, ⟦α⟧, X: α ⇒ β, that way only *)
Example row2 : [chk (R1 1) (sq1 1 (a_first1 1) (b_first1 1)); chk (R1 1) (sq1 1 (b_first1 1) (a_first1 1))] = [(true, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.

(* Row 3: α in the last gap of f, β in the first gap of g. Word ⟦β⟧, X, ⟦α⟧: they do
   not stand together. Each whiskered cell is accepted in its own gap and refused in
   the other, so they do not compose, and no square is a coherence, in either
   direction or gap. *)
Definition R3 := cx (st 3 ++ [hom [0] 1; hom [0] 1; arr (hom [0] 1) (v 3) (v 4); hom [1] 2; hom [1] 2; arrg (hom [1] 2) (v 6) (v 7) 1]).
Example row3_whiskers :
  [accepts R3 (aw1 0 3 4 5 6) (arr (hom [0] 2) (comp1 3 6) (comp1 4 6)); accepts R3 (bw1 1 3 6 7 8) (arrg (hom [0] 2) (comp1 3 6) (comp1 3 7) 1);
   accepts R3 (aw1 0 3 4 5 6) (arrg (hom [0] 2) (comp1 3 6) (comp1 4 6) 1); accepts R3 (bw1 1 3 6 7 8) (arr (hom [0] 2) (comp1 3 6) (comp1 3 7))]
  = [true; true; false; false].
Proof. vm_compute. reflexivity. Qed.
Example row3_no_interchanger : map (fun gp =>
  (accepts R3 (c_ R3 (sq1 gp (b_first1 gp) (a_first1 gp))) (sq1 gp (b_first1 gp) (a_first1 gp)),
   accepts R3 (c_ R3 (sq1 gp (a_first1 gp) (b_first1 gp))) (sq1 gp (a_first1 gp) (b_first1 gp)),
   accepts R3 (c_ R3 (arrg (hom [0] 2) (comp1 3 6) (comp1 4 7) gp)) (arrg (hom [0] 2) (comp1 3 6) (comp1 4 7) gp))) [0; 1]
  = [(false, false, false); (false, false, false)].
Proof. vm_compute. reflexivity. Qed.

(* Row 4: X, ⟦α⟧, ⟦β⟧, Y: β ⇒ α *)
Example row4 : [chk R4 (sq4 b_first4 a_first4); chk R4 (sq4 a_first4 b_first4)] = [(true, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.
(* lax: not as ≡ *)
Example row4_eqv_refused : accepts R4 (c_ R4 (eqv (arrg (hom [0; 1] 4) (comp4 6 9) (comp4 7 10) 2) b_first4 a_first4))
  (eqv (arrg (hom [0; 1] 4) (comp4 6 9) (comp4 7 10) 2) b_first4 a_first4) = false.
Proof. vm_compute. reflexivity. Qed.
(* Row 5: X, ⟦α⟧, ⟦ω⟧, B: ω ⇒ α *)
Example row5 : [chk R5 (sq5 w_first5 a_first5); chk R5 (sq5 a_first5 w_first5)] = [(true, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.
(* Row 6: A, ⟦ω⟧, ⟦β⟧, Y: β ⇒ ω *)
Example row6 : [chk R6 (sq6 b_first6 w_first6); chk R6 (sq6 w_first6 b_first6)] = [(true, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.
(* Row 7: ⟦ω⟧, ⟦α⟧, A, B, C: α ⇒ ω *)
Example row7 : [chk R7 (sq7 a_first7 w_first7); chk R7 (sq7 w_first7 a_first7)] = [(true, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.

(* With no inputs, the gap codes 0 and 1 name the same gap (Core/Syntax.v). Both are
   well formed, and a whiskered cell is accepted under both names, whichever its cell
   carries. They are two types, but the unary coherence over a cell is accepted at
   either name, so each cell has the other name too, and cells a : p ⇒ p′ named 0
   and b : p′ ⇒ p″ named 1 between maps ( ▸ X) compose once a is renamed
   ([rename_then]); they do not compose as they are ([empty_names_do_not_compose]). X Z = 0 1, m : X → Z (2),
   p p′ : ( ▸ X) (3, 4), a (5) in gap ga. *)
Definition E0 ga := cx (st 2 ++ [hom [0] 1; hom [] 0; hom [] 0; arrg (hom [] 0) (v 3) (v 4) ga]).
Definition MP := cx (st 2 ++ [hom [0] 1; hom [] 0]).
Definition mp x := cs MP (hom [] 1) (vs [0; 1; 2; x]).
Example empty_two_names : map (fun '(ga, gb) => chk (E0 ga) (arrg (hom [] 1) (mp 3) (mp 4) gb)) [(0, 0); (0, 1); (1, 0); (1, 1)]
  = [(true, true); (true, true); (true, true); (true, true)].
Proof. vm_compute. reflexivity. Qed.
Example empty_no_third_name : ty_ok (E0 2) (arrg (hom [] 1) (mp 3) (mp 4) 0) = false.
Proof. vm_compute. reflexivity. Qed.
Definition E1 := cx (st 1 ++ [hom [] 0; hom [] 0; hom [] 0; arr (hom [] 0) (v 1) (v 2); arrg (hom [] 0) (v 2) (v 3) 1]).
Example empty_names_do_not_compose : (ctx_ok E1, map (fun gp => accepts E1 (vthen 0 gp (vs [0]) (v 1) (v 2) (v 3) (v 4) (v 5)) (arrg (hom [] 0) (v 1) (v 3) gp)) [0; 1])
  = (true, [false; false]).
Proof. vm_compute. reflexivity. Qed.
(* The unary coherence over a cell named ga, at the name gb: accepted for every pair *)
Definition Dc ga : Ctx K := cx (st 1 ++ [hom [] 0; hom [] 0; arrg (hom [] 0) (v 1) (v 2) ga]).
Example rename_cell : map (fun '(ga, gb) => chk (Dc ga) (arrg (hom [] 0) (v 1) (v 2) gb)) [(0, 1); (1, 0); (0, 0); (1, 1)]
  = [(true, true); (true, true); (true, true); (true, true)].
Proof. vm_compute. reflexivity. Qed.
Definition rename01 := cs (Dc 0) (arrg (hom [] 0) (v 1) (v 2) 1) (vs [0; 1; 2; 4]).
Example rename_then : accepts E1 (vthen 0 1 (vs [0]) (v 1) (v 2) (v 3) rename01 (v 5)) (arrg (hom [] 0) (v 1) (v 3) 1) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- S136: every node of every vertex is read. A vertex outside the columns of
   the reading has one node; before the repair the rule read the first node of
   each vertex only, and typed f ; g ⇒ f' ; g' from α : f ⇒ f' for any parallel
   g, g'. The cases of checker/vignettes/73-s136-first-node.ktt: the whiskers that
   exist are accepted, and every other version is refused, after, before and
   between the cell, with one input, two inputs and the inner gap. ---- *)
Definition t136 D A := accepts D (c_ D A) A.
(* one input: X Y Z 0 1 2, f f' α 3 4 5, g g' 6 7, β 8. Over both cells, α whiskered by g' is accepted: it is
   the only cell of its type, and β is not used. *)
Definition Tails := cx (st 3 ++ [hom [0] 1; hom [0] 1; arr (hom [0] 1) (v 3) (v 4); hom [1] 2; hom [1] 2]).
Definition one x y x' y' := arr (hom [0] 2) (comp1 x y) (comp1 x' y').
Example s136_one_input : (t136 (Da1 0) (one 3 6 4 6), t136 Tails (one 3 6 4 7),
  t136 (R1 0) (one 3 7 4 6), t136 (R1 0) (one 3 7 4 7), t136 (R1 0) (one 4 6 3 7), t136 (R1 0) (one 3 6 4 7))
  = (true, false, false, true, false, false).
Proof. vm_compute. reflexivity. Qed.
(* two inputs, then one: A B C D 0 … 3, f f' : (A, B ▸ C) and α 4 5 6, g g' : (C ▸ D) 7 8, β 9 *)
Definition H2 := cx (st 4 ++ [hom [0; 1] 2; hom [2] 3]).
Definition comp2 x y := cs H2 (hom [0; 1] 3) (vs [0; 1; 2; 3; x; y]).
Definition M2 (g2 b : bool) : Ctx K := cx (st 4 ++ [hom [0; 1] 2; hom [0; 1] 2; arr (hom [0; 1] 2) (v 4) (v 5); hom [2] 3] ++
  (if g2 then [hom [2] 3] else []) ++ (if b then [arr (hom [2] 3) (v 7) (v 8)] else [])).
Definition two x y x' y' := arr (hom [0; 1] 3) (comp2 x y) (comp2 x' y').
Example s136_two_inputs : (t136 (M2 false false) (two 4 7 5 7), t136 (M2 true false) (two 4 7 5 8),
  t136 (M2 true true) (two 4 8 5 7), t136 (M2 true true) (two 4 8 5 8), t136 (M2 true true) (two 4 7 5 8))
  = (true, false, false, true, false).
Proof. vm_compute. reflexivity. Qed.
(* the inner gap: f f' : (A ▸ B) and α 4 5 6, g g' : (B, C ▸ D) 7 8, β 9; g ∘ (f, C) : (A, C ▸ D),
   whose cell from α stands with one input after it (gap 2). With β as well, the input C stands between
   the two cells, and the context has no reading *)
Definition H3 := cx (st 4 ++ [hom [0] 1; hom [1; 2] 3]).
Definition comp3 x y := cs H3 (hom [0; 2] 3) (vs [0; 1; 2; 3; x; y]).
Definition I3 (g2 b : bool) : Ctx K := cx (st 4 ++ [hom [0] 1; hom [0] 1; arr (hom [0] 1) (v 4) (v 5); hom [1; 2] 3] ++
  (if g2 then [hom [1; 2] 3] else []) ++ (if b then [arr (hom [1; 2] 3) (v 7) (v 8)] else [])).
Definition three g x y x' y' := arrg (hom [0; 2] 3) (comp3 x y) (comp3 x' y') g.
Example s136_inner_gap : map (fun g => (t136 (I3 false false) (three g 4 7 5 7), t136 (I3 true false) (three g 4 7 5 8),
  t136 (I3 true true) (three g 4 8 5 7), t136 (I3 true true) (three g 5 7 4 8), t136 (I3 true true) (three g 4 8 5 8))) [0; 1; 2]
  = [(false, false, false, false, false); (false, false, false, false, false); (true, false, false, false, false)].
Proof. vm_compute. reflexivity. Qed.
(* before and between: W X Y Z 0 … 3 and chains of three maps. Two free parallel maps e e' are not in a pasting context *)
Definition CH := cx (st 4 ++ [hom [0] 1; hom [1] 2; hom [2] 3]).
Definition c3 x y z := cs CH (hom [0] 3) (vs [0; 1; 2; 3; x; y; z]).
(* e 4; f f' α 5 6 7; g 8: the whisker e ◃ α ▹ g *)
Definition Bef1 := cx (st 4 ++ [hom [0] 1; hom [1] 2; hom [1] 2; arr (hom [1] 2) (v 5) (v 6); hom [2] 3]).
(* e e' 4 5 free before the cell, f f' α 6 7 8, g 9 *)
Definition Bef := cx (st 4 ++ [hom [0] 1; hom [0] 1; hom [1] 2; hom [1] 2; arr (hom [1] 2) (v 6) (v 7); hom [2] 3]).
(* f f' α 4 5 6, g g' 7 8 free between two cells, h h' β 9 10 11 *)
Definition Btw := cx (st 4 ++ [hom [0] 1; hom [0] 1; arr (hom [0] 1) (v 4) (v 5); hom [1] 2; hom [1] 2; hom [2] 3; hom [2] 3; arr (hom [2] 3) (v 9) (v 10)]).
Example s136_before_between : (t136 Bef1 (arr (hom [0] 3) (c3 4 5 8) (c3 4 6 8)), t136 Bef (arr (hom [0] 3) (c3 4 6 9) (c3 5 7 9)),
  t136 Bef (arr (hom [0] 3) (c3 4 6 9) (c3 4 7 9)), t136 Btw (arr (hom [0] 3) (c3 4 7 9) (c3 5 8 10))) = (true, false, false, false).
Proof. vm_compute. reflexivity. Qed.
