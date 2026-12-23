(* Checks of Core/Arrow.v, (arrow) at j = 1, in a table with the kernel's
   formers (the coherence rule over planar trees, the multimap heads, the
   first-or-last rows, (shape)) and the rows of Arrow.v. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Brep Core.Multimap Core.PlanarRule Core.PlanarTree Core.StructureNames Core.Structures Core.StructuresGrpd Core.ShapeInputs Core.Arrow.
Import ListNotations.

Inductive name := n_rule (c : coh_name) | n_mm (m : mm_name) | n_st (b : st_name) | n_sh (b : sh_name) | n_ar (b : ar_name).
Definition name_eqb a b := match a, b with
  | n_rule c, n_rule d => coh_name_eqb c d | n_mm c, n_mm d => mm_eqb c d | n_st c, n_st d => st_eqb c d
  | n_sh c, n_sh d => sh_eqb c d | n_ar c, n_ar d => ar_eqb c d | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, mm_eqb_sound, st_eqb_sound, sh_eqb_sound, ar_eqb_sound. Qed.
Definition view (k : name) : option mm_name := match k with n_mm m => Some m | _ => None end.
Definition rows (k : name) (ix : Data name) : option (row name) := match k with
  | n_rule c => coh_rows_with n_rule name_eqb (Generic.tree_extra view) (Generic.tree_accept n_rule name_eqb view) c ix
  | n_mm m => mm_rows n_mm m ix
  | n_st b => grpd_rows n_st n_rule name_eqb b ix
  | n_sh b => sh_rows n_st n_mm n_rule n_sh b ix
  | n_ar b => ar_rows n_ar n_st n_mm n_rule name_eqb b ix end.
Definition T : table name := {|
  term_rows := rows; same_name := name_eqb; same_name_sound := name_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _ |}.
Definition checks G t A := Typing.checks name T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx name T G * ok_tm name T G t A.
Proof. apply checks_sound. Qed.
Definition ctx_ok G := check_ctx name T (check_premises name T 60) G.

Definition Sq a c := square n_st n_mm n_rule a c.
Definition G a c := ar_ctx n_st n_mm n_rule a c (Sq a c).
Definition L a c := lift_ar n_ar n_st n_mm n_rule a c (Sq a c).
Definition s a c : Tm name := var (a + c + 1).
Definition t a c : Tm name := var (a + c + 2).
Definition FI a c := Arrow.FI n_st n_mm a c.
Definition M a c := Arrow.M n_mm a c.
Definition rs a c f e := Arrow.rs n_st n_mm n_rule a c f e.
Definition cell_ a c e := former (n_ar (ar_cell a c e)) (d_ty (Sq a c) d_nil) (ids (len (G a c))).
Definition at_ a c f g h e := at_point n_st n_mm n_rule a c f g h e.

(* The arity is a context: s, t, p : s[0] → t[0], q : s[1] → t[1], r : D with D the square s[i] ; q → p ; t[i] *)
Example arity_ok : map (fun '(a, c) => ctx_ok (G a c)) [(0, 0); (1, 0); (0, 1); (1, 1)] = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* [p, q, r] : s → t *)
Example lift_typed : map (fun '(a, c) => checks (G a c) (L a c) (arr (FI a c) (s a c) (t a c))) [(0, 0); (1, 0); (0, 1); (1, 1)]
  = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* [p, q, r][0] ≡ p and [p, q, r][1] ≡ q *)
Definition cell_ty a c e := eqv (arr (M a c) (rs a c (s a c) e) (rs a c (t a c) e)) (at_ a c (s a c) (t a c) (L a c) e) (var (a + c + 3 + e)).
Example ends_typed : map (fun '(a, c, e) => checks (G a c) (cell_ a c e) (cell_ty a c e))
  [(0, 0, 0); (0, 0, 1); (1, 1, 0); (1, 1, 1)] = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* c[e] is a coherence for every cell c : s → t, here at the lift itself *)
Example at_point_typed : checks (G 0 0) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 0) (arr (M 0 0) (rs 0 0 (s 0 0) 0) (rs 0 0 (t 0 0) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused: the lift the other way, the cells with p and q swapped, the cell at i (not yet), and a square the wrong way *)
Example lift_back_refused : checks (G 0 0) (L 0 0) (arr (FI 0 0) (t 0 0) (s 0 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example ends_swapped_refused : (checks (G 0 0) (cell_ 0 0 0) (eqv (arr (M 0 0) (rs 0 0 (s 0 0) 0) (rs 0 0 (t 0 0) 0)) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 0) (var 4)),
  checks (G 0 0) (cell_ 0 0 1) (eqv (arr (M 0 0) (rs 0 0 (s 0 0) 1) (rs 0 0 (t 0 0) 1)) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 1) (var 3))) = (false, false).
Proof. vm_compute. reflexivity. Qed.
Example cell_i_not_yet : infer name T (check_premises name T 60) (G 0 0) (cell_ 0 0 2) = None.
Proof. vm_compute. reflexivity. Qed.
(* A displayed D other than the square is refused: here the square the other way, s[i] ; q → p ; t[i]
   (the sheet's square for the gap before I, which Core does not read), though D is a type there *)
Definition back a c : Ty name :=
  let n := a + c in let s := var (n + 1) in let t := var (n + 2) in
  arr (arr (M a c) (rs a c s 0) (rs a c t 1))
      (then_ (M a c) (rs a c s 0) (rs a c s 1) (rs a c t 1) (rs a c s 2) (var (n + 4)))
      (then_ (M a c) (rs a c s 0) (rs a c t 0) (rs a c t 1) (var (n + 3)) (rs a c t 2)).
Definition G' := ar_ctx n_st n_mm n_rule 0 0 (back 0 0).
Example square_back_control : ctx_ok G' = true.
Proof. vm_compute. reflexivity. Qed.
Example square_back_refused : checks G' (lift_ar n_ar n_st n_mm n_rule 0 0 (back 0 0)) (arr (FI 0 0) (var 1) (var 2)) = false.
Proof. vm_compute. reflexivity. Qed.
(* nor without the display *)
Example undisplayed_refused : checks (G 0 0) (former (n_ar (ar_lift 0 0)) d_nil (ids 6)) (arr (FI 0 0) (var 1) (var 2)) = false.
Proof. vm_compute. reflexivity. Qed.
