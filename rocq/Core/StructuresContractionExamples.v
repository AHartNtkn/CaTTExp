(* Examples for Core/StructuresContraction.v: morphisms of structures by contraction *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.StructuresContraction.
Import ListNotations.

Inductive name := n_cell (c : coh_name) | n_st (b : st_name).
Definition name_eqb a b :=
  match a, b with
  | n_cell c, n_cell d => coh_name_eqb c d
  | n_st p, n_st q => st_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal.
  - now apply coh_name_eqb_sound.
  - now apply st_eqb_sound.
Qed.
Definition rows (k : name) (ix : Data name) : option (row name) :=
  match k with
  | n_cell c => coh_rows n_cell name_eqb c ix
  | n_st b => ct_rows n_st n_cell b ix
  end.
Definition T : table name :=
  {| term_rows := rows; type_rows := fun _ _ => None; same_name := name_eqb; same_name_sound := name_eqb_sound;
     pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition checks (G : Ctx name) t A := Typing.checks name T 80 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx name T G * ok_tm name T G t A.
Proof. apply checks_sound. Qed.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Abbreviation comp := (@comp name).
Definition ar (x y : nat) : Ty name := arr star (var x) (var y).
Definition at_row (k : name) (ix : Data name) (G : Ctx name) (s : Sub name) : bool :=
  match rows k ix with Some r => checks G (former k ix s) (subst_ty (result r) s) | None => false end.
Definition ctx_ok (G : Ctx name) : bool := checks G (unit_ star (var 0)) (arr star (var 0) (var 0)).
Definition sig (E : Ctx name) : Data name := d_ctx E [] d_nil.
Definition ncx := @ncx name n_st n_cell.
Definition lc first q i (E : Ctx name) := n_st (mk_st s_lift_cell first q i).

(* ℕ over P: (P | X, z : P → X, s : X → X) *)
Definition Enat := ctx [star; star; ar 0 1; ar 1 1].
Definition nat_ncx := ncx 1 Enat 4.
Example nat_context_ok : ctx_ok nat_ncx = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_lift_z : at_row (lc true 1 2 Enat) (sig Enat) Enat (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_lift_s : at_row (lc true 1 3 Enat) (sig Enat) Enat (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.

(* Dimension 2 with composite ends: (P | X, f g : X → X, r : f ; g ⇒ g ; f) *)
Definition fg := comp (var 1) (var 1) (var 2) (var 1) (var 3).
Definition gf := comp (var 1) (var 1) (var 3) (var 1) (var 2).
Definition Er := ctx [star; star; ar 1 1; ar 1 1; arr (ar 1 1) fg gf].
Example r_sig_ok : ctx_ok Er = true.
Proof. vm_compute. reflexivity. Qed.
Example r_context_ok : ctx_ok (ncx 1 Er 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example r_lift_r : at_row (lc true 1 4 Er) (sig Er) Er (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Definition at_arity (k : name) (ix : Data name) : bool :=
  match rows k ix with Some r => checks (arity r) (former k ix (ids (len (arity r)))) (result r) | None => false end.
Definition natb q := n_st (mk_st s_nat_beta true q 0).
Definition nat_ q := n_st (mk_st s_nat true q 0).
Definition cix (E : Ctx name) C : Data name := d_ctx E [] (d_ty C d_nil).
(* C := P → B over ℕ's (nat) context: p : P → X gives p⟨h⟩ : P → B *)
Example nat_rule_PB : at_arity (nat_ 1) (cix Enat (arr star (var 0) (var 4))) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_beta_PB : at_arity (natb 1) (cix Enat (arr star (var 0) (var 4))) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: the source moves *)
Example refused_moving_source : rows (nat_ 1) (cix Enat (arr star (var 4) (var 4))) = None.
Proof. vm_compute. reflexivity. Qed.
(* at r of Er: C := h ; (τ_f ; τ_g) ⇒ h ; (τ_g ; τ_f) *)
Example nat_rule_r : at_arity (nat_ 1) (nat_head n_cell 1 Er 4 (arr (ar 1 1) fg gf)) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_beta_r : at_arity (natb 1) (nat_head n_cell 1 Er 4 (arr (ar 1 1) fg gf)) = true.
Proof. vm_compute. reflexivity. Qed.
(* Dimension 3 with a horizontal composite in the ends: (P | X, f g, α : f ⇒ f, β : g ⇒ g,
   G : α ⋆ β ⇛ α ⋆ β), where α ⋆ β := (α ▹ g) · (f ◃ β), since the table is Gray *)
Definition ab := comp2 (var 1) (var 1) fg fg (whiskR n_cell true (var 1) (var 1) (var 2) (var 2) (var 4) (var 1) (var 3)) fg
                   (whiskL n_cell true (var 1) (var 1) (var 2) (var 1) (var 3) (var 3) (var 5)).
Definition EG := ctx [star; star; ar 1 1; ar 1 1; arr (ar 1 1) (var 2) (var 2); arr (ar 1 1) (var 3) (var 3);
                      arr (arr (ar 1 1) fg fg) ab ab].
Example G_sig_ok : ctx_ok EG = true.
Proof. vm_compute. reflexivity. Qed.
Example G_context_ok : ctx_ok (ncx 1 EG 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example G_lift_G : at_row (lc true 1 6 EG) (sig EG) EG (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example G_lift_alpha : at_row (lc true 1 4 EG) (sig EG) EG (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
(* Fib(X)'s Q, a last signature over E, X, p, T, g, f, φ: (W, t, e, a : t ; g → e,
   k : t ; f → e ; p, r : a ▹ p ≡ (path along φ, then k)), from Core/FibData.v *)
From CaTTExp Require Core.FibData.
Definition Q : Ctx name := FibData.below_sig (K := name).
Definition rQ : Ty name := match lookup Q 12 with Some A => A | None => star end.
Example Q_sig_ok : ctx_ok Q = true.
Proof. vm_compute. reflexivity. Qed.
Example Q_context_ok : ctx_ok (ncx 7 Q 13) = true.
Proof. vm_compute. reflexivity. Qed.
Example Q_lift_cells : map (fun i => at_row (lc false 7 i Q) (sig Q) Q (ids 13)) [8; 9; 10; 11; 12] = [true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
Example Q_nat_beta_r : at_arity (natb 7) (nat_head n_cell 7 Q 12 rQ) = true.
Proof. vm_compute. reflexivity. Qed.
Example Q_nat_r : at_arity (nat_ 7) (nat_head n_cell 7 Q 12 rQ) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refusals: each component type is read literally *)
Definition swap (A : Ty name) : Ty name := match A with eqv B t u => eqv B u t | A => A end.
Example r_lift_swapped : match rows (lc true 1 4 Er) (sig Er) with
  | Some r => checks Er (former (lc true 1 4 Er) (sig Er) (ids 5)) (swap (result r)) = false | None => False end.
Proof. vm_compute. reflexivity. Qed.
Example Q_lift_r_swapped : match rows (lc false 7 12 Q) (sig Q) with
  | Some r => checks Q (former (lc false 7 12 Q) (sig Q) (ids 13)) (swap (result r)) = false | None => False end.
Proof. vm_compute. reflexivity. Qed.
(* the (nat-β) cell at a different p *)
Example nat_beta_wrong_p : match rows (natb 1) (cix Enat (arr star (var 0) (var 4))) with
  | Some r => checks (arity r) (former (natb 1) (cix Enat (arr star (var 0) (var 4))) (ids 5))
                (match result r with eqv B t _ => eqv B t (var 2) | A => A end) = false | None => False end.
Proof. vm_compute. reflexivity. Qed.
(* a first signature with a target over Γ and no base *)
Example refused_first_constant_target : rows (n_st (mk_st s_form true 1 1)) (sig (ctx [star; star; ar 1 0])) = None.
Proof. vm_compute. reflexivity. Qed.
