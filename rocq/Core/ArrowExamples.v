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
  | n_st b => grpd_rows n_st n_rule name_eqb n_mm b ix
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

(* The arity is a context: s, t, p : s[0] → t[0], q : s[1] → t[1], r : D with D the square p ; t[i] → s[i] ; q *)
Example arity_ok : map (fun '(a, c) => ctx_ok (G a c)) [(0, 0); (1, 0); (2, 0)] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* With inputs after I (c ≥ 1), p and q are cells in the last gap with I before Y⃗,
   which the types now refuse (S127): the arity is stated only at c = 0 until the
   rows take the gap after X⃗ *)
Example arity_inputs_after_refused : map (fun '(a, c) => ctx_ok (G a c)) [(0, 1); (1, 1)] = [false; false].
Proof. vm_compute. reflexivity. Qed.
(* [p, q, r] : s → t *)
Example lift_typed : map (fun '(a, c) => checks (G a c) (L a c) (arr (FI a c) (s a c) (t a c))) [(0, 0); (1, 0); (2, 0)]
  = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* and so refused with inputs after I (c ≥ 1) *)
Example inputs_after_refused : map (fun '(a, c) => checks (G a c) (L a c) (arr (FI a c) (s a c) (t a c))) [(0, 1); (1, 1)]
  = [false; false].
Proof. vm_compute. reflexivity. Qed.
(* [p, q, r][0] ≡ p and [p, q, r][1] ≡ q *)
Definition cell_ty a c e := eqv (arr (M a c) (rs a c (s a c) e) (rs a c (t a c) e)) (at_ a c (s a c) (t a c) (L a c) e) (var (a + c + 3 + e)).
Example ends_typed : map (fun '(a, c, e) => checks (G a c) (cell_ a c e) (cell_ty a c e))
  [(0, 0, 0); (0, 0, 1); (1, 0, 0); (1, 0, 1)] = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* c[e] is a coherence for every cell c : s → t, here at the lift itself *)
Example at_point_typed : checks (G 0 0) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 0) (arr (M 0 0) (rs 0 0 (s 0 0) 0) (rs 0 0 (t 0 0) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* c[i] at the generic cell: the interchanger, with c[0] ; t[i] → s[i] ; c[1] *)
Definition gen_ctx := cx [star; FI 0 0; FI 0 0; arr (FI 0 0) (var 1) (var 2)].
Definition ci_ty : Ty name :=
  arr (arr (M 0 0) (rs 0 0 (var 1) 0) (rs 0 0 (var 2) 1))
      (then_ (M 0 0) (rs 0 0 (var 1) 0) (rs 0 0 (var 2) 0) (rs 0 0 (var 2) 1) (at_ 0 0 (var 1) (var 2) (var 3) 0) (rs 0 0 (var 2) 2))
      (then_ (M 0 0) (rs 0 0 (var 1) 0) (rs 0 0 (var 1) 1) (rs 0 0 (var 2) 1) (rs 0 0 (var 1) 2) (at_ 0 0 (var 1) (var 2) (var 3) 1)).
Definition ci := at_arrow n_st n_mm n_rule 0 0 (var 1) (var 2) (var 3).
Example at_arrow_typed : checks gen_ctx ci ci_ty = true.
Proof. vm_compute. reflexivity. Qed.
(* and not at the opposite square c[i] : s[i] ; c[1] → c[0] ; t[i] *)
Definition ci_back : Ty name :=
  arr (arr (M 0 0) (rs 0 0 (var 1) 0) (rs 0 0 (var 2) 1))
      (then_ (M 0 0) (rs 0 0 (var 1) 0) (rs 0 0 (var 1) 1) (rs 0 0 (var 2) 1) (rs 0 0 (var 1) 2) (at_ 0 0 (var 1) (var 2) (var 3) 1))
      (then_ (M 0 0) (rs 0 0 (var 1) 0) (rs 0 0 (var 2) 0) (rs 0 0 (var 2) 1) (at_ 0 0 (var 1) (var 2) (var 3) 0) (rs 0 0 (var 2) 2)).
Example at_arrow_back_refused : checks gen_ctx ci ci_back = false.
Proof. vm_compute. reflexivity. Qed.
Definition rl_back : Ty name :=
  (arr (arr (restr_ty n_mm 0 0) (point_of n_mm n_rule 0 0 (var 2) (var 5)) (point_of n_mm n_rule 0 0 (var 3) (var 6)))
       (then_ (restr_ty n_mm 0 0) (point_of n_mm n_rule 0 0 (var 2) (var 5)) (point_of n_mm n_rule 0 0 (var 2) (var 6)) (point_of n_mm n_rule 0 0 (var 3) (var 6)) (whisk_ar n_mm n_rule 0 0 (var 2) (var 5) (var 6) (var 7)) (whisk_pt n_mm n_rule 0 0 (var 2) (var 3) (var 4) (var 6)))
       (then_ (restr_ty n_mm 0 0) (point_of n_mm n_rule 0 0 (var 2) (var 5)) (point_of n_mm n_rule 0 0 (var 3) (var 5)) (point_of n_mm n_rule 0 0 (var 3) (var 6)) (whisk_pt n_mm n_rule 0 0 (var 2) (var 3) (var 4) (var 5)) (whisk_ar n_mm n_rule 0 0 (var 3) (var 5) (var 6) (var 7)))).
Definition ci_back_coh := coh_ n_rule (rl_ctx n_mm 0 0) rl_back (ids 8).
Example rl_back_control : check_ty name T (check_premises name T 60) (rl_ctx n_mm 0 0) rl_back = true.
Proof. vm_compute. reflexivity. Qed.

(* the tree coherence over its own tree context: accepted one way and refused the other *)
Example tree_coherence_directed :
  (match infer name T (check_premises name T 60) (rl_ctx n_mm 0 0) (coh_ n_rule (rl_ctx n_mm 0 0) (rl_ty n_mm n_rule 0 0) (ids 8)) with Some _ => true | None => false end,
   match infer name T (check_premises name T 60) (rl_ctx n_mm 0 0) ci_back_coh with Some _ => true | None => false end) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* [p, q, r][i] ≡ r, the left side moved along [p, q, r][0] ≡ p and [p, q, r][1] ≡ q *)
Example cell_i_typed : map (fun '(a, c) => match infer name T (check_premises name T 60) (G a c) (cell_ a c 2) with
  | Some (eqv A _ r) => andb (eqb_ty name name_eqb A (Sq a c)) (eqb_tm name name_eqb r (var (a + c + 5))) | _ => false end)
  [(0, 0); (1, 0)] = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example cell_3_refused : infer name T (check_premises name T 60) (G 0 0) (cell_ 0 0 3) = None.
Proof. vm_compute. reflexivity. Qed.
(* Refused: the lift the other way, the cells with p and q swapped, and a square the wrong way *)
Example lift_back_refused : checks (G 0 0) (L 0 0) (arr (FI 0 0) (t 0 0) (s 0 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example ends_swapped_refused : (checks (G 0 0) (cell_ 0 0 0) (eqv (arr (M 0 0) (rs 0 0 (s 0 0) 0) (rs 0 0 (t 0 0) 0)) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 0) (var 4)),
  checks (G 0 0) (cell_ 0 0 1) (eqv (arr (M 0 0) (rs 0 0 (s 0 0) 1) (rs 0 0 (t 0 0) 1)) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 1) (var 3))) = (false, false).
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

(* (unit) at C := γ ≡ [p, q, r]: any γ : s → t with cells κ₀, κ₁, κᵢ is ≡ [p, q, r] *)
Definition U a := unit_ctx n_st n_mm n_rule a 0 (Sq a 0).
Definition Cu a : Ty name := eqv (arr (FI a 0) (s a 0) (t a 0)) (var (a + 6)) (L a 0).
Definition ls a := lift_sub n_ar n_st n_mm n_rule a 0 (Sq a 0).
Definition C1 a := subst_ty (Cu a) (ls a).
Definition uix a := d_ty (Sq a 0) (d_ty (Cu a) d_nil).
Example unit_ctx_ok : map (fun a => ctx_ok (U a)) [0; 1] = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example unique_lift : map (fun a => checks (extend (U a) (C1 a)) (former (n_ar (ar_unit a 0)) (uix a) (ids (S (len (U a))))) (Cu a)) [0; 1]
  = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example unit_beta_typed : map (fun a => let m := len (G a 0) in
  checks (extend (G a 0) (C1 a)) (former (n_ar (ar_unit_beta a 0)) (uix a) (ids (S m)))
    (eqv (C1 a) (former (n_ar (ar_unit a 0)) (uix a) (sub_extend (ls a) (var m))) (var m))) [0; 1] = [true; true].
Proof. vm_compute. reflexivity. Qed.
(* refused: (unit) at a C that is not a type over the context *)
Example unit_bad_C_refused : checks (extend (U 0) (C1 0)) (former (n_ar (ar_unit 0 0)) (d_ty (Sq 0 0) (d_ty (eqv star (var 11) (var 0)) d_nil)) (ids 11)) (eqv star (var 11) (var 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(* j = 0: [p, q, r] : (X⃗, I ▸ A) for r : p → q, the rows of (shape) at k = 1 under the names of (arrow) *)
Definition zsh (n : sh_name) := n_ar (ar_zero n).
Definition z a c b := former (zsh b) d_nil (ids (len (alpha_ctx n_mm 1 a c))).
Definition z_lift a := z a 0 (sh_lift 1 a 0).
Example zero_lift_typed : map (fun a => checks (alpha_ctx n_mm 1 a 0) (z_lift a) (fmap n_st n_mm 1 a 0)) [0; 1] = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example zero_cells_typed : map (fun '(a, e) => checks (alpha_ctx n_mm 1 a 0) (z a 0 (sh_cell 1 a 0 e))
  (kappa_ty n_st n_mm n_rule 1 a 0 (z_lift a) e (map (fun i => z a 0 (sh_cell 1 a 0 i)) (seq 0 e)))) [(0, 0); (0, 1); (0, 2); (1, 0); (1, 1); (1, 2)]
  = [true; true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* (unit) and (unit-β) at C := f ≡ [p, q, r] *)
Definition zC a : Ty name := eqv (fmap n_st n_mm 1 a 0) (var (len (alpha_ctx n_mm 1 a 0))) (z_lift a).
Definition zls a := ShapeInputs.lift_sub n_mm zsh 1 a 0.
Example zero_unit_typed : map (fun a =>
  let U := ShapeInputs.unit_ctx n_st n_mm n_rule 1 a 0 in let C1 := subst_ty (zC a) (zls a) in let m := len (alpha_ctx n_mm 1 a 0) in
  checks (extend U C1) (former (zsh (sh_unit 1 a 0)) (d_ty (zC a) d_nil) (ids (S (len U)))) (zC a) &&
  checks (extend (alpha_ctx n_mm 1 a 0) C1) (former (zsh (sh_unit_beta 1 a 0)) (d_ty (zC a) d_nil) (ids (S m)))
    (eqv C1 (former (zsh (sh_unit 1 a 0)) (d_ty (zC a) d_nil) (sub_extend (zls a) (var m))) (var m))) [0; 1] = [true; true].
Proof. vm_compute. reflexivity. Qed.
(* refused: k = 2 (the disk D² is not the free arrow), and inputs after I (c = 1), until the gap is in the type (S127) *)
Example zero_other_k_refused : infer name T (check_premises name T 60) (alpha_ctx n_mm 2 0 0) (former (zsh (sh_lift 2 0 0)) d_nil (ids (len (alpha_ctx n_mm 2 0 0)))) = None.
Proof. vm_compute. reflexivity. Qed.
Example zero_inputs_after_refused : infer name T (check_premises name T 60) (alpha_ctx n_mm 1 1 1) (former (zsh (sh_lift 1 1 1)) d_nil (ids (len (alpha_ctx n_mm 1 1 1)))) = None.
Proof. vm_compute. reflexivity. Qed.
