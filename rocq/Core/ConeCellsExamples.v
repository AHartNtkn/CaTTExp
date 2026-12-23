(* Examples for Core/ConeCells.v: (lift) at 1-cells and 2-cells of cones, at the
   cone of an arrow of A, U = [I, A] (the disk pairs (1, 1) and (2, 1) of
   notes/reviews/cells-of-structures-ch8-uses-2026-12-23.md §4). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.Structures Core.ConeCells Core.Multimap.
Import ListNotations.

(* n_mm: the multimap heads, which Structures.v reads in list sources; they have no rows here *)
Inductive name := n_cell (c : coh_name) | n_st (b : st_name) | n_cc (b : cc_name) | n_mm (m : mm_name).
Definition name_eqb a b :=
  match a, b with
  | n_cell c, n_cell d => coh_name_eqb c d
  | n_st p, n_st q => st_eqb p q
  | n_cc p, n_cc q => cc_eqb p q
  | n_mm p, n_mm q => mm_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal.
  - now apply coh_name_eqb_sound.
  - now apply st_eqb_sound.
  - now apply cc_eqb_sound.
  - now apply mm_eqb_sound.
Qed.
Definition rows (k : name) (ix : Data name) : option (row name) :=
  match k with
  | n_cell c => coh_rows n_cell name_eqb c ix
  | n_st b => st_rows n_st n_cell name_eqb n_mm b ix
  | n_cc b => cc_rows n_st n_cell n_cc b ix
  | n_mm _ => None
  end.
Definition T : table name :=
  {| term_rows := rows; same_name := name_eqb; same_name_sound := name_eqb_sound;
     pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := fun _ h => False_ind _ (Nat.nle_succ_diag_l 1 h) |}.
Definition checks (G : Ctx name) t A := Typing.checks name T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx name T G * ok_tm name T G t A.
Proof. apply checks_sound. Qed.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Definition ar (x y : nat) : Ty name := arr star (var x) (var y).

(* The cone (A; W, a b : W → A, r : a → b) *)
Definition E : Ctx name := ctx [star; star; ar 1 0; ar 1 0; arr (ar 1 0) (var 2) (var 3)].
Definition U := U_of n_st 1 E.
Definition l := lift_at n_st 1 E (ids 5).
Definition l' := lift_at n_st 1 E (block_sub 1 E 1).
Definition lift1 := former (n_cc (mk_cc 1 1 0)) (cc_ix E) (ids (len (ctx1 1 E))).
Definition lift2 := former (n_cc (mk_cc 2 1 0)) (cc_ix E) (ids (len (ctx2 n_cell 1 E))).

(* (1, 1): k_a, k_b, and the filled square k_r : r ; k_b ⇛ k_a ; r′ give [k] : [c] ⇒ [c′] *)
Example square_ctx : ctx1 1 E = ctx [star; star; ar 1 0; ar 1 0; arr (ar 1 0) (var 2) (var 3);
  ar 1 0; ar 1 0; arr (ar 1 0) (var 5) (var 6);
  arr (ar 1 0) (var 2) (var 5); arr (ar 1 0) (var 3) (var 6);
  arr (arr (ar 1 0) (var 2) (var 6)) (then_ (ar 1 0) (var 2) (var 3) (var 6) (var 4) (var 9)) (then_ (ar 1 0) (var 2) (var 5) (var 6) (var 8) (var 7))].
Proof. reflexivity. Qed.
Example lift_one_cell : checks (ctx1 1 E) lift1 (arr (arr star (var 1) U) l l') = true.
Proof. vm_compute. reflexivity. Qed.
Example lift_one_cell_reversed : checks (ctx1 1 E) lift1 (arr (arr star (var 1) U) l' l) = false.
Proof. vm_compute. reflexivity. Qed.

(* (2, 1): K_a, K_b, and K_r : (r ◃ K_b) ; k′_r ⇛ k_r ; (K_a ▹ r′) give [K] : [k] ⇛ [k′] *)
Definition h := former (n_cc (mk_cc 1 1 0)) (cc_ix E) (cc1_sub 1 E 2).
Definition h' := former (n_cc (mk_cc 1 1 0)) (cc_ix E) (cc1_sub 1 E 3).
Example lift_two_cell : checks (ctx2 n_cell 1 E) lift2 (arr (arr (arr star (var 1) U) l l') h h') = true.
Proof. vm_compute. reflexivity. Qed.
Example lift_two_cell_reversed : checks (ctx2 n_cell 1 E) lift2 (arr (arr (arr star (var 1) U) l l') h' h) = false.
Proof. vm_compute. reflexivity. Qed.

(* Two cells r s : a → b: one square for each *)
Definition E2 : Ctx name := ctx [star; star; ar 1 0; ar 1 0; arr (ar 1 0) (var 2) (var 3); arr (ar 1 0) (var 2) (var 3)].
Example two_cells : checks (ctx1 1 E2) (former (n_cc (mk_cc 1 1 0)) (cc_ix E2) (ids (len (ctx1 1 E2))))
  (arr (arr star (var 1) (U_of n_st 1 E2)) (lift_at n_st 1 E2 (ids 6)) (lift_at n_st 1 E2 (block_sub 1 E2 1))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused: not a cone (an operation into the carrier), and k = 3 *)
Definition Enot : Ctx name := ctx [star; star; ar 1 0; ar 1 1].
Example not_a_cone : rows (n_cc (mk_cc 1 1 0)) (cc_ix Enot) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_three : rows (n_cc (mk_cc 3 1 0)) (cc_ix E) = None.
Proof. vm_compute. reflexivity. Qed.

(* υ ∘ [k] ≡ k at the operations a and b; not at the cell r, and not at the carrier *)
Definition pa := at_head n_st s_gen false 1 2 (sig_ix E) (ids 1).
Definition beta_at j := former (n_cc (mk_cc 1 1 j)) (cc_ix E) (ids (len (ctx1 1 E))).
Definition lc j s := at_head n_st s_lift_cell false 1 j (sig_ix E) s.
(* (β₁) is withdrawn with morphisms by contraction (Core/ConeCells.v) *)
Example beta_a_withdrawn : rows (n_cc (mk_cc 1 1 2)) (cc_ix E) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_beta_at_cell : rows (n_cc (mk_cc 1 1 4)) (cc_ix E) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_beta_at_carrier : rows (n_cc (mk_cc 1 1 1)) (cc_ix E) = None.
Proof. vm_compute. reflexivity. Qed.

(* The clause of the sheet (§6) is narrower than the general rule. Refused:
   an operation whose source is not the carrier alone. AX stands for A × X: any
   term built from A and X, here a former applied to both. *)
Definition AX : Tm name := former (n_st (mk_st s_form false 2 1)) (d_ctx (ctx [star; star]) [] d_nil) (subs [var 0; var 1]).
Definition Eprod : Ctx name := ctx [star; star; arr star AX (var 0)].
Example no_source_A_times_X : rows (n_cc (mk_cc 1 1 0)) (cc_ix Eprod) = None.
Proof. vm_compute. reflexivity. Qed.
(* a cell entry between maps out of a source other than X *)
Definition Ecellsrc : Ctx name := ctx [star; star; ar 1 0; arr star AX (var 0); arr star AX (var 0); arr (arr star AX (var 0)) (var 3) (var 4)].
Example no_cell_from_A_times_X : rows (n_cc (mk_cc 1 1 0)) (cc_ix Ecellsrc) = None.
Proof. vm_compute. reflexivity. Qed.
(* an operation out of a parameter, with no source in the carrier *)
Definition Eparam : Ctx name := ctx [star; star; ar 1 0; ar 0 0].
Example no_source_parameter : rows (n_cc (mk_cc 1 1 0)) (cc_ix Eparam) = None.
Proof. vm_compute. reflexivity. Qed.
(* a groupoid datum on the carrier: an entry into the carrier, as s : C₁X → X would be *)
Definition Egrpd : Ctx name := ctx [star; star; ar 1 0; ar 1 1].
Example no_carrier_datum : rows (n_cc (mk_cc 2 1 0)) (cc_ix Egrpd) = None.
Proof. vm_compute. reflexivity. Qed.
