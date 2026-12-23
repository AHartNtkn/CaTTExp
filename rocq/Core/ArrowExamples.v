(* Checks of Core/Arrow.v, (arrow) at j = 1, in a table with the kernel's
   formers (the coherence rule over planar trees, the multimap heads, the
   first-or-last rows, (shape)) and the rows of Arrow.v. The width of a map's
   source is read from its list of inputs (Multimap.v's mm_width, as in
   Core/Kernel.v), so the gaps of maps with several inputs are types. *)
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
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := mm_width view; width_subst := mm_width_subst view; width_former := mm_width_former view |}.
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

Definition g1 a c := Arrow.g1 a c.
Definition g0 a c := Arrow.g0 a c.
Definition Ms a c := arrg (FI a c) (s a c) (t a c) (g1 a c).

(* The arity is a context: s, t, p : s[0] → t[0], q : s[1] → t[1], r : D with D the square s[i] ; q → p ; t[i] *)
Example arity_ok : map (fun '(a, c) => ctx_ok (G a c)) [(0, 0); (1, 0); (2, 0)] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* With inputs after I, s, t, p, q in the gap after X⃗ form a context too *)
Example base_inputs_after : map (fun '(a, c) => ctx_ok (ar_base n_st n_mm n_rule a c)) [(0, 1); (1, 1); (2, 1); (1, 2)] = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* [p, q, r] : s → t, in the gap before I *)
Example lift_typed : map (fun '(a, c) => checks (G a c) (L a c) (Ms a c)) [(0, 0); (1, 0); (2, 0)]
  = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
Example lift_gaps : map (fun '(a, c) => g1 a c) [(0, 0); (1, 0); (2, 0)] = [1; 2; 2].
Proof. reflexivity. Qed.
(* and not in the last gap, after I *)
Example lift_last_gap_refused : map (fun '(a, c) => checks (G a c) (L a c) (arr (FI a c) (s a c) (t a c))) [(0, 0); (1, 0)]
  = [false; false].
Proof. vm_compute. reflexivity. Qed.
(* With inputs after I the rows are accepted when I is the first input (a = 0: the
   cells of ∂ᵢ are in the first gap), and when p, q stand in a middle gap (a, c ≥ 1,
   middle_gap_typed below) *)
Definition infers a c t := match infer name T (check_premises name T 60) (G a c) t with Some _ => true | None => false end.
Example first_input_typed : map (fun '(a, c) => (ctx_ok (G a c), checks (G a c) (L a c) (Ms a c), forallb (fun e => infers a c (cell_ a c e)) [0; 1; 2])) [(0, 1); (0, 2)]
  = [(true, true, true); (true, true, true)].
Proof. vm_compute. reflexivity. Qed.
(* With inputs on both sides of I, g0 is a middle gap: the move's contraction puts refl at
   a cell there, which the middle-gap reading types (Core/Cells.v, sphere_at; S127 (i)) *)
Example middle_gap_typed : map (fun '(a, c) => (ctx_ok (G a c), checks (G a c) (L a c) (Ms a c), forallb (fun e => infers a c (cell_ a c e)) [0; 1; 2]))
  [(1, 1); (2, 1); (1, 2)] = [(true, true, true); (true, true, true); (true, true, true)].
Proof. vm_compute. reflexivity. Qed.
(* [p, q, r][0] ≡ p and [p, q, r][1] ≡ q *)
Definition cell_ty a c e := eqv (arrg (M a c) (rs a c (s a c) e) (rs a c (t a c) e) (g0 a c)) (at_ a c (s a c) (t a c) (L a c) e) (var (a + c + 3 + e)).
Example ends_typed : map (fun '(a, c, e) => checks (G a c) (cell_ a c e) (cell_ty a c e))
  [(0, 0, 0); (0, 0, 1); (1, 0, 0); (1, 0, 1)] = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* c[e] is a coherence for every cell c : s → t, here at the lift itself *)
Example at_point_typed : checks (G 0 0) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 0) (arr (M 0 0) (rs 0 0 (s 0 0) 0) (rs 0 0 (t 0 0) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* c[i] at the generic cell c : s → t in the gap before I: the interchanger, with s[i] ; c[1] → c[0] ; t[i] *)
Definition gen_ctx a := cx (repeat star (S a) ++ [FI a 0; FI a 0; arrg (FI a 0) (var (S a)) (var (a + 2)) (g1 a 0)]).
Definition ci_ty (dir : bool) a : Ty name :=
  let f := var (S a) in let g := var (a + 2) in let ga := var (a + 3) in
  let th := thn n_mm n_rule a 0 (aobjs a) in
  let L := th (rs a 0 f 0) (rs a 0 f 1) (rs a 0 g 1) (rs a 0 f 2) (at_ a 0 f g ga 1) in
  let R := th (rs a 0 f 0) (rs a 0 g 0) (rs a 0 g 1) (at_ a 0 f g ga 0) (rs a 0 g 2) in
  arr (arr (M a 0) (rs a 0 f 0) (rs a 0 g 1)) (if dir then L else R) (if dir then R else L).
Definition ci a := at_arrow n_st n_mm n_rule a 0 (var (S a)) (var (a + 2)) (var (a + 3)).
Example at_arrow_typed : map (fun a => checks (gen_ctx a) (ci a) (ci_ty true a)) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* and not at the transposed square c[i] : c[0] ; t[i] → s[i] ; c[1], which is a type there *)
Example at_arrow_back_control : map (fun a => check_ty name T (check_premises name T 60) (gen_ctx a) (ci_ty false a)) [0; 1] = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example at_arrow_back_refused : map (fun a => checks (gen_ctx a) (ci a) (ci_ty false a)) [0; 1] = [false; false].
Proof. vm_compute. reflexivity. Qed.
(* the tree coherence over its own tree context: accepted one way and refused the other *)
Definition rl_back a c : Ty name :=
  let m := a + c + 1 in let f := var (S m) in let g := var (S (S m)) in let ga := var (m + 3) in
  let x := var (m + 4) in let y := var (m + 5) in let i := var (m + 6) in let R := restr_ty n_mm a c in
  let po := point_of n_mm n_rule a c in let Gp := g0 a c in
  let th := thn n_mm n_rule (a + c) Gp (map var (t_objs a c ++ [a + c + 1])) in
  arrg (arrg R (po f x) (po g y) Gp)
      (th (po f x) (po g x) (po g y) (whisk_pt n_mm n_rule a c f g ga x) (whisk_ar n_mm n_rule a c g x y i))
      (th (po f x) (po f y) (po g y) (whisk_ar n_mm n_rule a c f x y i) (whisk_pt n_mm n_rule a c f g ga y)) Gp.
Definition coh_ok a c A := match infer name T (check_premises name T 60) (rl_ctx n_mm a c) (coh_ n_rule (rl_ctx n_mm a c) A (ids (len (rl_ctx n_mm a c)))) with Some _ => true | None => false end.
Example tree_coherence_directed : map (fun a => (coh_ok a 0 (rl_ty n_mm n_rule a 0), coh_ok a 0 (rl_back a 0))) [0; 1] = [(true, false); (true, false)].
Proof. vm_compute. reflexivity. Qed.
(* [p, q, r][i] ≡ r, the left side moved along [p, q, r][0] ≡ p and [p, q, r][1] ≡ q *)
Example cell_i_typed : map (fun '(a, c) => match infer name T (check_premises name T 60) (G a c) (cell_ a c 2) with
  | Some (eqv A _ r) => andb (eqb_ty name name_eqb A (Sq a c)) (eqb_tm name name_eqb r (var (a + c + 5))) | _ => false end)
  [(0, 0); (1, 0)] = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example cell_3_refused : infer name T (check_premises name T 60) (G 0 0) (cell_ 0 0 3) = None.
Proof. vm_compute. reflexivity. Qed.
(* Refused: the lift the other way, and the cells with p and q swapped *)
Example lift_back_refused : checks (G 0 0) (L 0 0) (arrg (FI 0 0) (t 0 0) (s 0 0) (g1 0 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example ends_swapped_refused : (checks (G 0 0) (cell_ 0 0 0) (eqv (arr (M 0 0) (rs 0 0 (s 0 0) 0) (rs 0 0 (t 0 0) 0)) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 0) (var 4)),
  checks (G 0 0) (cell_ 0 0 1) (eqv (arr (M 0 0) (rs 0 0 (s 0 0) 1) (rs 0 0 (t 0 0) 1)) (at_ 0 0 (s 0 0) (t 0 0) (L 0 0) 1) (var 3))) = (false, false).
Proof. vm_compute. reflexivity. Qed.
(* A displayed D other than the square is refused: here the transposed square p ; t[i] → s[i] ; q
   (the square of the other side of I, sheet §11, which is derived), though D is a type there *)
Definition back a c : Ty name :=
  let n := a + c in let s := var (n + 1) in let t := var (n + 2) in let G := g0 a c in
  arrg (arrg (M a c) (rs a c s 0) (rs a c t 1) G)
      (thn n_mm n_rule n G (aobjs n) (rs a c s 0) (rs a c t 0) (rs a c t 1) (var (n + 3)) (rs a c t 2))
      (thn n_mm n_rule n G (aobjs n) (rs a c s 0) (rs a c s 1) (rs a c t 1) (rs a c s 2) (var (n + 4))) G.
Definition G' := ar_ctx n_st n_mm n_rule 0 0 (back 0 0).
Example square_back_control : ctx_ok G' = true.
Proof. vm_compute. reflexivity. Qed.
Example square_back_refused : checks G' (lift_ar n_ar n_st n_mm n_rule 0 0 (back 0 0)) (Ms 0 0) = false.
Proof. vm_compute. reflexivity. Qed.
(* and with I the first input and an input after it *)
Example square_back_first_input : (ctx_ok (ar_ctx n_st n_mm n_rule 0 1 (back 0 1)),
  checks (ar_ctx n_st n_mm n_rule 0 1 (back 0 1)) (lift_ar n_ar n_st n_mm n_rule 0 1 (back 0 1)) (Ms 0 1)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* and in a middle gap *)
Example square_back_middle : (ctx_ok (ar_ctx n_st n_mm n_rule 1 1 (back 1 1)),
  checks (ar_ctx n_st n_mm n_rule 1 1 (back 1 1)) (lift_ar n_ar n_st n_mm n_rule 1 1 (back 1 1)) (Ms 1 1)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* nor without the display *)
Example undisplayed_refused : checks (G 0 0) (former (n_ar (ar_lift 0 0)) d_nil (ids 6)) (Ms 0 0) = false.
Proof. vm_compute. reflexivity. Qed.

(* (unit) at C := γ ≡ [p, q, r]: any γ : s → t with cells κ₀, κ₁, κᵢ is ≡ [p, q, r] *)
Definition U a := unit_ctx n_st n_mm n_rule a 0 (Sq a 0).
Definition Cu a : Ty name := eqv (Ms a 0) (var (a + 6)) (L a 0).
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
(* and with I the first input and inputs after it *)
Definition Uc a c := unit_ctx n_st n_mm n_rule a c (Sq a c).
Definition Cuc a c : Ty name := eqv (Ms a c) (var (a + c + 6)) (L a c).
Definition lsc a c := lift_sub n_ar n_st n_mm n_rule a c (Sq a c).
Definition uixc a c := d_ty (Sq a c) (d_ty (Cuc a c) d_nil).
Example unit_first_input : map (fun c => let C1 := subst_ty (Cuc 0 c) (lsc 0 c) in let m := len (G 0 c) in
  (checks (extend (Uc 0 c) C1) (former (n_ar (ar_unit 0 c)) (uixc 0 c) (ids (S (len (Uc 0 c))))) (Cuc 0 c),
   checks (extend (G 0 c) C1) (former (n_ar (ar_unit_beta 0 c)) (uixc 0 c) (ids (S m)))
     (eqv C1 (former (n_ar (ar_unit 0 c)) (uixc 0 c) (sub_extend (lsc 0 c) (var m))) (var m)))) [1; 2] = [(true, true); (true, true)].
Proof. vm_compute. reflexivity. Qed.
(* and with inputs on both sides of I, in the middle gap *)
Example unit_middle_gap : map (fun '(a, c) => let C1 := subst_ty (Cuc a c) (lsc a c) in let m := len (G a c) in
  (checks (extend (Uc a c) C1) (former (n_ar (ar_unit a c)) (uixc a c) (ids (S (len (Uc a c))))) (Cuc a c),
   checks (extend (G a c) C1) (former (n_ar (ar_unit_beta a c)) (uixc a c) (ids (S m)))
     (eqv C1 (former (n_ar (ar_unit a c)) (uixc a c) (sub_extend (lsc a c) (var m))) (var m)))) [(1, 1); (2, 1); (1, 2)] = [(true, true); (true, true); (true, true)].
Proof. vm_compute. reflexivity. Qed.
(* refused: (unit) at a C that is not a type over the context *)
Example unit_bad_C_refused : checks (extend (U 0) (C1 0)) (former (n_ar (ar_unit 0 0)) (d_ty (Sq 0 0) (d_ty (eqv star (var 11) (var 0)) d_nil)) (ids 11)) (eqv star (var 11) (var 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(* In every gap, also a middle one, c[0] and the interchanger c[i] are coherences, for
   the generic γ : f → g before I and x, ι in ( ▸ I), and c[i] only in the sheet's
   direction *)
Definition vt_ok a c := match infer name T (check_premises name T 60) (vt_ctx n_mm a c) (coh_ n_rule (vt_ctx n_mm a c) (vt_ty n_mm n_rule a c) (ids (len (vt_ctx n_mm a c)))) with Some _ => true | None => false end.
Example points_inputs_after : map (fun '(a, c) => vt_ok a c) [(0, 1); (1, 1); (2, 1); (1, 2)] = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
Example interchange_inputs_after : map (fun '(a, c) => (coh_ok a c (rl_ty n_mm n_rule a c), coh_ok a c (rl_back a c))) [(0, 1); (1, 1); (2, 1); (1, 2)]
  = [(true, false); (true, false); (true, false); (true, false)].
Proof. vm_compute. reflexivity. Qed.

(* j = 0: [p, q, r] : (X⃗, I, Y⃗ ▸ A) for r : p → q in the gap after X⃗, the rows of (shape) at k = 1 under the names of (arrow), at every c *)
Definition zsh (n : sh_name) := n_ar (ar_zero n).
Definition z a c b := former (zsh b) d_nil (ids (len (alpha_ctx n_mm 1 a c))).
Definition z_lift a c := z a c (sh_lift 1 a c).
Definition zcases := [(0, 0); (1, 0); (0, 1); (1, 1); (2, 1); (1, 2)].
Example zero_lift_typed : map (fun '(a, c) => checks (alpha_ctx n_mm 1 a c) (z_lift a c) (fmap n_st n_mm 1 a c)) zcases = [true; true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
Example zero_cells_typed : map (fun '(a, c) => forallb (fun e => checks (alpha_ctx n_mm 1 a c) (z a c (sh_cell 1 a c e))
  (kappa_ty n_st n_mm n_rule 1 a c (z_lift a c) e (map (fun i => z a c (sh_cell 1 a c i)) (seq 0 e)))) [0; 1; 2]) zcases
  = [true; true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* (unit) and (unit-β) at C := f ≡ [p, q, r] *)
Definition zC a c : Ty name := eqv (fmap n_st n_mm 1 a c) (var (len (alpha_ctx n_mm 1 a c))) (z_lift a c).
Definition zls a c := ShapeInputs.lift_sub n_mm zsh 1 a c.
Example zero_unit_typed : map (fun '(a, c) =>
  let U := ShapeInputs.unit_ctx n_st n_mm n_rule 1 a c in let C1 := subst_ty (zC a c) (zls a c) in let m := len (alpha_ctx n_mm 1 a c) in
  checks (extend U C1) (former (zsh (sh_unit 1 a c)) (d_ty (zC a c) d_nil) (ids (S (len U)))) (zC a c) &&
  checks (extend (alpha_ctx n_mm 1 a c) C1) (former (zsh (sh_unit_beta 1 a c)) (d_ty (zC a c) d_nil) (ids (S m)))
    (eqv C1 (former (zsh (sh_unit 1 a c)) (d_ty (zC a c) d_nil) (sub_extend (zls a c) (var m))) (var m))) zcases = [true; true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* refused: k = 2 (the disk D² is not the free arrow) *)
Example zero_other_k_refused : infer name T (check_premises name T 60) (alpha_ctx n_mm 2 0 0) (former (zsh (sh_lift 2 0 0)) d_nil (ids (len (alpha_ctx n_mm 2 0 0)))) = None.
Proof. vm_compute. reflexivity. Qed.
