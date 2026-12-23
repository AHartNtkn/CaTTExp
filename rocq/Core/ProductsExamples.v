(* Checks of Core/Products.v, in a table with the coherence rule over planar
   trees, the multimap list heads, the first-or-last rows and (prod). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.StructureNames Core.Structures Core.Products.
Import ListNotations.

Inductive name := n_rule (c : coh_name) | n_st (b : st_name) | n_mm (m : mm_name) | n_pr (p : prod_name).
Definition name_eqb a b := match a, b with
  | n_rule c, n_rule d => coh_name_eqb c d | n_st c, n_st d => st_eqb c d
  | n_mm c, n_mm d => mm_eqb c d | n_pr c, n_pr d => prod_eqb c d | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, st_eqb_sound, mm_eqb_sound, prod_eqb_sound. Qed.
Definition view (k : name) : option mm_name := match k with n_mm m => Some m | _ => None end.
Definition rows (k : name) (ix : Data name) : option (row name) := match k with
  | n_rule c => coh_rows_with n_rule name_eqb (Generic.tree_extra view) (Generic.tree_accept n_rule name_eqb view) c ix
  | n_st b => st_rows n_st n_rule b ix
  | n_mm m => mm_rows n_mm m ix
  | n_pr p => prod_rows n_pr n_st n_rule n_mm p ix end.
Definition T : table name := {|
  term_rows := rows; same_name := name_eqb; same_name_sound := name_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _ |}.
Definition checks G t A := Typing.checks name T 60 G t A.
Definition typed G t := infer name T (check_premises name T 60) G t.

Definition I := unit_obj n_st n_mm.
Definition Top := top_obj (K := name) n_st.
Definition bang := to_top n_st n_mm.
(* the parts: the unit and ⊤ are objects, and ! : I → ⊤ *)
Example parts_typed : (checks empty I star, checks empty Top star, checks empty bang (arr star I Top)) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
(* (A1): e : I ≡ ⊤ and d : |e| ≡ ! *)
Definition e0 := former (n_pr (pr_eqv 0)) d_nil sub_empty.
Definition d0 := former (n_pr (pr_cell 0)) d_nil sub_empty.
Example a1_typed : (checks empty e0 (eqv star I Top),
  checks empty d0 (eqv (arr star I Top) (arrow_of n_rule star I Top e0) bang)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* refused: other n, until mix(P|Q) is in *)
Example other_n_refused : (typed empty (former (n_pr (pr_eqv 2)) d_nil sub_empty), typed empty (former (n_pr (pr_cell 1)) d_nil sub_empty)) = (None, None).
Proof. vm_compute. reflexivity. Qed.
(* refused: the flipped values. e at ⊤ ≡ I, ! the other way, and d with the wrong ends *)
Example flips_refused : (checks empty e0 (eqv star Top I), checks empty bang (arr star Top I),
  checks empty d0 (eqv (arr star I Top) bang (arrow_of n_rule star I Top e0))) = (false, false, false).
Proof. vm_compute. reflexivity. Qed.
