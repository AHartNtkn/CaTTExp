(* Checks of Core/Mix.v: the square □^{A|B}_t and mix(A|B) = Inv(□) are well
   typed, in a table with the coherence rule over planar trees, the list
   heads, the first-or-last rows (for ⟦D¹⟧) and the cones on a list. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.StructureNames Core.Structures Core.ShapeInputs Core.ConeLists Core.Mix.
Import ListNotations.

Inductive hd := h_rule (c : coh_name) | h_st (b : st_name) | h_mm (m : mm_name) | h_cl (b : cl_name).
Definition hd_eqb a b := match a, b with
  | h_rule c, h_rule d => coh_name_eqb c d | h_st c, h_st d => st_eqb c d | h_mm c, h_mm d => mm_eqb c d
  | h_cl c, h_cl d => cl_eqb c d | _, _ => false end.
Lemma hd_eqb_sound a b : hd_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, st_eqb_sound, mm_eqb_sound, cl_eqb_sound. Qed.
Definition hview (k : hd) : option mm_name := match k with h_mm m => Some m | _ => None end.
Definition hrows (k : hd) (ix : Data hd) : option (row hd) := match k with
  | h_rule c => coh_rows_with h_rule hd_eqb (Generic.tree_extra hview) (Generic.tree_accept h_rule hd_eqb hview) c ix
  | h_st b => st_rows h_st h_rule hd_eqb h_mm b ix
  | h_mm m => mm_rows h_mm m ix
  | h_cl b => cl_rows h_mm hview h_rule h_cl b ix end.
Definition T : table hd := {|
  term_rows := hrows; same_name := hd_eqb; same_name_sound := hd_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := fun _ h => False_ind _ (Nat.nle_succ_diag_l 1 h) |}.
Local Abbreviation K := hd.
Definition checks G t A := Typing.checks K T 80 G t A.
Definition ctx_ok G := check_ctx K T (check_premises K T 80) G.
Definition ctx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition mh vs z : Ty K := arr star (objlist h_mm vs) (var z).
Definition box_ Ls Rs A B Z t := box h_st h_mm h_rule h_cl Ls Rs A B Z t.

(* t : (A, B ▸ Z): A B Z = 0 1 2, t = 3 *)
Definition G1 := ctx [star; star; star; mh [0; 1] 2].
Definition b1 := box_ [] [] (var 0) (var 1) (var 2) (var 3).
Example square_typed : checks G1 (sq b1) (sq_type b1) = true.
Proof. vm_compute. reflexivity. Qed.
(* it is a directed cell, so not the other way *)
Example square_one_way : checks G1 (sq b1) (arr (sq_cell_ty b1) (sq_tgt b1) (sq_src b1)) = false.
Proof. vm_compute. reflexivity. Qed.
(* mix(A|B) for t: the context with Inv(□) is well formed *)
Example mix_context : ctx_ok (ctx ([star; star; star; mh [0; 1] 2] ++ mix_entries b1 4)) = true.
Proof. vm_compute. reflexivity. Qed.
(* With inputs beside the blocks: t : (X, A, B, Y ▸ Z): X A B Y Z = 0 … 4, t = 5 *)
Definition G2 := ctx [star; star; star; star; star; mh [0; 1; 2; 3] 4].
Definition b2 := box_ [var 0] [var 3] (var 1) (var 2) (var 4) (var 5).
Example square_with_sides : checks G2 (sq b2) (sq_type b2) = true.
Proof. vm_compute. reflexivity. Qed.
Example mix_with_sides : ctx_ok (ctx ([star; star; star; star; star; mh [0; 1; 2; 3] 4] ++ mix_entries b2 6)) = true.
Proof. vm_compute. reflexivity. Qed.
(* With t : (B, A ▸ Z) the same blocks are not its inputs in order: not typed *)
Definition G1' := ctx [star; star; star; mh [1; 0] 2].
Example square_wrong_order_refused : checks G1' (sq b1) (sq_type b1) = false.
Proof. vm_compute. reflexivity. Qed.
