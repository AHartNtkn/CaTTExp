(* A defect of the table in Core/Kernel.v, found 2026-12-23 (S127): the types of
   cells between multimaps do not record the gap in which the cell stands, and
   for a multimap m : (X, Y ▸ T) the interchange square of a directed cell at X
   and one at Y is a term in both directions. In the models it goes one way only
   (spec/kernel-summary.md §5), so the table is unsound for them.

   Let a : p → p′ in ( ▸ X) and b : q → q′ in ( ▸ Y).
     [total]    m⟨p, b⟩ ; m⟨a, q′⟩  →  m⟨a, q⟩ ; m⟨p′, b⟩
   is the total cell of D¹ ⊗ D¹, by PlanarTree.v's input word ([word_case]). For the other
   direction, m⟨a, −⟩ : m⟨p, −⟩ → m⟨p′, −⟩ is a cell between multimaps (Y ▸ T).
   It stands in the gap before Y, but its type is the type of a cell in the gap
   after Y, so the interchange of cells between maps ⊤ → Y → T applies to it and
   to b, and gives
     [reversed] (q ; m⟨a, −⟩) ; (b ; m⟨p′, −⟩)  →  (b ; m⟨p, −⟩) ; (q′ ; m⟨a, −⟩).
   [reversed] is typed with the composites as written here. The cells of type ≡
   from q ; m⟨p, −⟩ to m⟨p, q⟩, and so on, which would put it at the boundary of
   [total], are not written out.

   Repaired (S127): the type of a cell records its gap ([arrg], Core/Syntax.v), and
   the planar rule reads the input word, so a cell's type must name the gap it
   stands in. m⟨a, −⟩ stands in the first gap of (Y ▸ T), gap code 1: it is refused
   at the last gap ([open_input_refused]) and accepted at gap 1 ([open_input_first]).
   The interchange of cells between maps ⊤ → Y → T takes cells in the last gap, so
   neither reading of m⟨a, −⟩ gives [reversed] ([reversed_refused]); [total] is still
   accepted, and its reverse still refused. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.Kernel Core.Mix Core.KernelPlanarExamples.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation rl := (@rule Empty_set).
Definition top : Tm K := objlist (@multimap Empty_set) [].

(* X Y T = 0 1 2, m : (X, Y ▸ T) (3), p p′ : ( ▸ X) (4, 5), a : p → p′ (6),
   q q′ : ( ▸ Y) (7, 8), b : q → q′ (9) *)
Definition G0 : Ctx K := extend (extend (extend (extend (stars 3) (hom [0; 1] 2)) (hom [] 0)) (hom [] 0)) (arr (hom [] 0) (var 4) (var 5)).
Definition G1 : Ctx K := extend (extend (extend G0 (hom [] 1)) (hom [] 1)) (arr (hom [] 1) (var 7) (var 8)).
Example context_ok : ctx_ok G1 = true. Proof. vm_compute. reflexivity. Qed.

(* m⟨p, −⟩ : (Y ▸ T), and the cell m⟨a, −⟩ *)
Definition at_p x := cs (extend (extend (stars 3) (hom [0; 1] 2)) (hom [] 0)) (hom [1] 2) [var 0; var 1; var 2; var 3; var x].
Definition at_a : Tm K := c_ G0 (arr (hom [1] 2) (at_p 4) (at_p 5)).
Example open_input_refused : accepts G1 at_a (arr (hom [1] 2) (at_p 4) (at_p 5)) = false. Proof. vm_compute. reflexivity. Qed.
Definition at_a1 : Tm K := c_ G0 (arrg (hom [1] 2) (at_p 4) (at_p 5) 1).
Example open_input_first : accepts G1 at_a1 (arrg (hom [1] 2) (at_p 4) (at_p 5) 1) = true. Proof. vm_compute. reflexivity. Qed.

(* The interchange of b : q → q′ : ⊤ → Y with m⟨a, −⟩ : Y → T *)
Definition reversed : Tm K := gray rl top (var 1) (var 7) (var 8) (var 9) (var 2) (at_p 4) (at_p 5) at_a.
Definition then_p q x : Tm K := Mix.comp2 top (var 1) (var 2) (var q) (at_p x).
Definition a_after q : Tm K := right_of top (var 1) (var q) (var 2) (at_p 4) (at_p 5) at_a.
Definition b_before x : Tm K := left_of top (var 1) (var 7) (var 8) (var 9) (var 2) (at_p x).
Definition T0 : Ty K := hom [] 2.
Definition a_first := then_ T0 (then_p 7 4) (then_p 7 5) (then_p 8 5) (a_after 7) (b_before 5).
Definition b_first := then_ T0 (then_p 7 4) (then_p 8 4) (then_p 8 5) (b_before 4) (a_after 8).
Example reversed_refused : accepts G1 reversed (arr (arr T0 (then_p 7 4) (then_p 8 5)) a_first b_first) = false.
Proof. vm_compute. reflexivity. Qed.
Definition reversed1 : Tm K := gray rl top (var 1) (var 7) (var 8) (var 9) (var 2) (at_p 4) (at_p 5) at_a1.
Example reversed_first_refused : accepts G1 reversed1 (arr (arr T0 (then_p 7 4) (then_p 8 5)) a_first b_first) = false.
Proof. vm_compute. reflexivity. Qed.

(* The total cell, b first → a first, and its reverse, which is refused as one coherence *)
Definition pq x y := cs (extend (extend (extend (stars 3) (hom [0; 1] 2)) (hom [] 0)) (hom [] 1)) (hom [] 2) [var 0; var 1; var 2; var 3; var x; var y].
Definition a_at y := cs (extend G0 (hom [] 1)) (arr (hom [] 2) (pq 4 7) (pq 5 7)) [var 0; var 1; var 2; var 3; var 4; var 5; var 6; var y].
Definition b_at x := cs (extend (extend (extend (extend (extend (stars 3) (hom [0; 1] 2)) (hom [] 0)) (hom [] 1)) (hom [] 1)) (arr (hom [] 1) (var 5) (var 6)))
  (arr (hom [] 2) (pq 4 5) (pq 4 6)) [var 0; var 1; var 2; var 3; var x; var 7; var 8; var 9].
Definition a_first' := then_ T0 (pq 4 7) (pq 5 7) (pq 5 8) (a_at 7) (b_at 5).
Definition b_first' := then_ T0 (pq 4 7) (pq 4 8) (pq 5 8) (b_at 4) (a_at 8).
Definition total : Ty K := arr (arr T0 (pq 4 7) (pq 5 8)) b_first' a_first'.
Definition total_back : Ty K := arr (arr T0 (pq 4 7) (pq 5 8)) a_first' b_first'.
Example total_accepted : accepts G1 (c_ G1 total) total = true. Proof. vm_compute. reflexivity. Qed.
Example total_back_type : ty_ok G1 total_back = true. Proof. vm_compute. reflexivity. Qed.
Example total_back_refused : accepts G1 (c_ G1 total_back) total_back = false. Proof. vm_compute. reflexivity. Qed.
