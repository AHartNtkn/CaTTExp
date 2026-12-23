(* Checks of Core/ConeLists.v, in a table with the coherence rule over planar
   trees, the list heads and the cone-on-a-list heads: the residuals C/A and
   A\C, currying, ⊤ with its point, and (unit). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.ConeLists.
Import ListNotations.

Inductive hd := h_rule (c : coh_name) | h_mm (m : mm_name) | h_cl (b : cl_name).
Definition hd_eqb a b := match a, b with
  | h_rule c, h_rule d => coh_name_eqb c d | h_mm c, h_mm d => mm_eqb c d | h_cl c, h_cl d => cl_eqb c d | _, _ => false end.
Lemma hd_eqb_sound a b : hd_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, mm_eqb_sound, cl_eqb_sound. Qed.
Definition hview (k : hd) : option mm_name := match k with h_mm m => Some m | _ => None end.
Definition hrows (k : hd) (ix : Data hd) : option (row hd) := match k with
  | h_rule c => coh_rows_with h_rule hd_eqb (Generic.tree_extra hview) (Generic.tree_accept h_rule hd_eqb hview) c ix
  | h_mm m => mm_rows h_mm m ix
  | h_cl b => cl_rows h_mm hview h_rule h_cl b ix end.
Definition T : table hd := {|
  term_rows := hrows; same_name := hd_eqb; same_name_sound := hd_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := fun _ h => False_ind _ (Nat.nle_succ_diag_l 1 h) |}.

Local Abbreviation K := hd.
Definition checks G t A := Typing.checks K T 60 G t A.
Definition ctx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition subs (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition ls vs : Tm K := objlist h_mm vs.
Definition mh vs z : Ty K := arr star (ls vs) (var z).
Definition at_ b E s : Tm K := former (h_cl b) (d_ctx E [] d_nil) s.
Definition tl_ := lst h_mm.

(* ---- C/A := ∀(e : (W, A ▸ C)), over Γ = (A, C) ---- *)
Definition Eres := ctx [star; star; star; mh [2; 0] 1].
Definition G2 := ctx [star; star].
Definition CA := at_ (cl_form 2) Eres (ids 2).
Definition ev := at_ (cl_gen 2 0) Eres (ids 2).
Example residual_formed : checks G2 CA star = true.
Proof. vm_compute. reflexivity. Qed.
(* evaluation ev : (C/A, A ▸ C) *)
Example evaluation : checks G2 ev (arr star (tl_ [CA; var 0]) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* Currying on a list of two: f : (X, Y, A ▸ C) gives [f] : (X, Y ▸ C/A).
   Context A, C, X, Y, f (0 … 4). *)
Definition Gc := ctx [star; star; star; star; mh [2; 3; 0] 1].
Definition curry := at_ (cl_lift 2 2) Eres (ids 5).
Example curry_typed : checks Gc curry (arr star (ls [2; 3]) CA) = true.
Proof. vm_compute. reflexivity. Qed.
(* its cell: ev ∘ ⟪[f], A⟫ ≡ f, with the composite a coherence over the tree *)
Example curry_cell : checks Gc (at_ (cl_cell 2 2 0) Eres (ids 5))
  (eqv (mh [2; 3; 0] 1) (after h_mm h_rule 2 [var 2; var 3] [] [var 0] CA (var 1) curry ev) (var 4)) = true.
Proof. vm_compute. reflexivity. Qed.
(* n = 0: a multimap ( , A ▸ C), that is A → C, gives a point ( ▸ C/A) *)
Definition G0c := ctx [star; star; mh [0] 1].
Example name_of_map : checks G0c (at_ (cl_lift 2 0) Eres (ids 3)) (arr star (ls []) CA) = true.
Proof. vm_compute. reflexivity. Qed.
(* The lift is on the list, in order: not (Y, X ▸ C/A) *)
Example curry_order_refused : checks Gc curry (arr star (ls [3; 2]) CA) = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- A\C := ∀(e : (A, W ▸ C)) ---- *)
Definition Eres' := ctx [star; star; star; mh [0; 2] 1].
Example left_residual : checks G2 (at_ (cl_gen 2 0) Eres' (ids 2)) (arr star (tl_ [var 0; at_ (cl_form 2) Eres' (ids 2)]) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* A carrier twice in a source is not a cone of this kind *)
Definition Ebad := ctx [star; star; star; mh [2; 2] 1].
Example twice_refused : checks G2 (at_ (cl_form 2) Ebad (ids 2)) star = false.
Proof. vm_compute. reflexivity. Qed.
(* Nor a target that is the carrier *)
Definition Ebad' := ctx [star; star; star; mh [0] 2].
Example target_refused : checks G2 (at_ (cl_form 2) Ebad' (ids 2)) star = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- ⊤ := ∀(), with its point ( ▸ ⊤) ---- *)
Definition Etop := ctx [star].
Definition top := at_ (cl_form 0) Etop sub_empty.
Example top_point : checks empty (at_ (cl_lift 0 0) Etop sub_empty) (arr star (ls []) top) = true.
Proof. vm_compute. reflexivity. Qed.
(* and the map from any list to it *)
Example top_map : checks (ctx [star; star]) (at_ (cl_lift 0 2) Etop (ids 2)) (arr star (ls [0; 1]) top) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- (unit) and (unit-β) at C/A, n = 2, with C := g ≡ [f]: any g with
   κ : ev ∘ ⟪g, A⟫ ≡ f is ≡ the curried f. Context: A C X Y f (0 … 4), g (5), κ (6). ---- *)
Definition Cu : Ty K := eqv (arr star (ls [2; 3]) CA) (var 5) curry.
Definition lsub := subs (map var [0; 1; 2; 3; 4] ++ [curry; at_ (cl_cell 2 2 0) Eres (ids 5)]).
Definition ucx := ctx [star; star; star; star; mh [2; 3; 0] 1; arr star (ls [2; 3]) CA;
  eqv (mh [2; 3; 0] 1) (after h_mm h_rule 2 [var 2; var 3] [] [var 0] CA (var 1) (var 5) ev) (var 4)].
Definition unit_at := former (h_cl (cl_unit 2 2)) (d_ctx Eres [] (d_ty Cu d_nil)).
Example unique_curry : checks (extend ucx (subst_ty Cu lsub)) (unit_at (ids 8)) Cu = true.
Proof. vm_compute. reflexivity. Qed.
Example unique_curry_beta : checks (extend Gc (subst_ty Cu lsub))
  (former (h_cl (cl_unit_beta 2 2)) (d_ctx Eres [] (d_ty Cu d_nil)) (ids 6))
  (eqv (subst_ty Cu lsub) (unit_at (sub_extend lsub (var 5))) (var 5)) = true.
Proof. vm_compute. reflexivity. Qed.
