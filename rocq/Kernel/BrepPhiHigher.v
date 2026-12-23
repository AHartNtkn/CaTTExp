From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Syntax GrayMarks Kernel.Names Kernel.Marks Kernel.Brep Kernel.Cones Kernel.BrepPhi Naturality.Glue Naturality.Cells.
Import ListNotations.

(* β above dimension 1, in the kernel: the diagram of a 2-cell
   Θ = (x, y, f, g : x → y, α : f ⇒ g), whose limit is the object of 2-cells.
   The component of the precomposite at α is a boundary correction q_α over
   PC(Θ), built here from coherences over pasting contexts (it is the datum
   in β's index). Evaluated checks: the build fails if any changes. *)
Local Notation K := kernel_name.
Definition ctx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition subs (ts : list (Tm K)) := fold_left (@sub_extend K) ts sub_empty.
Definition obs x y : Ty K := arr star (var x) (var y).
Definition cell := cell_over K.
Definition ctx_cell (D : Ctx K) i : cell := (var i, match lookup D i with Some A => A | None => star end).
Definition along k (cs : list cell) : cell := match cs with [] => (var 0, star) | c :: rest => fold_left (cc k) rest c end.
(* The coherence s ⇛ t over a pasting context Q, at the arguments args *)
Definition cohc (Q : Ctx K) (s t : cell) (args : list (Tm K)) : cell :=
  let B := arr (snd s) (fst s) (fst t) in let g := of_list sub_empty args in (coh Q B g, subst_ty B g).
Definition from (k : cell) := match snd k with arr _ a _ => a | _ => var 0 end.
Definition to (k : cell) := match snd k with arr _ _ b => b | _ => var 0 end.

Definition cellΘ := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3)].

(* PC(Θ): Θ, c (5), p_x p_y p_f p_g p_α (6–10), c′ (11), L : c′ → c (12) *)
Definition PC := precomp_ctx kernel_name_eqb [] cellΘ.
Definition v := ctx_cell PC.
Definition L := v 12. Definition px := v 6. Definition py := v 7. Definition pf := v 8.
Definition pg := v 9. Definition pα := v 10. Definition f := v 2. Definition g := v 3. Definition α := v 4.
Definition c' : Tm K := var 11. Definition c : Tm K := var 5. Definition x : Tm K := var 0. Definition y : Tm K := var 1.

(* u ∗ (v ∗ w) ⇒ (u ∗ v) ∗ w, BrepPhi's assoc *)
Definition Q3 := ctx [star; star; obs 0 1; star; obs 1 3; star; obs 3 5].
Definition q3 := ctx_cell Q3.
Definition assoc (a b c d : Tm K) (u w x : cell) : cell :=
  cohc Q3 (cc 0 (q3 2) (cc 0 (q3 4) (q3 6))) (cc 0 (cc 0 (q3 2) (q3 4)) (q3 6)) [a; b; fst u; c; fst w; d; fst x].
Definition Af := assoc c' c x y L px f. Definition Ag := assoc c' c x y L px g.
(* the precomposite at the objects and arrows, as β computes it *)
Definition qx := cc 0 L px.
Definition qf := cc 1 (cc 0 L pf) Af. Definition qg := cc 1 (cc 0 L pg) Ag.

(* L ∗ (φ ∗₁ ψ) ⇛ (L ∗ φ) ∗₁ (L ∗ ψ), at φ = p_f and ψ = p_x ∗ α *)
Definition Qi := ctx [star; star; obs 0 1; star; obs 1 3; obs 1 3; arr (obs 1 3) (var 4) (var 5); obs 1 3;
  arr (obs 1 3) (var 5) (var 7)].
Definition qi := ctx_cell Qi.
Definition I : cell := cohc Qi (cc 0 (qi 2) (cc 1 (qi 6) (qi 8))) (cc 1 (cc 0 (qi 2) (qi 6)) (cc 0 (qi 2) (qi 8)))
  [c'; c; fst L; y; fst py; fst (cc 0 px f); fst pf; fst (cc 0 px g); fst (cc 0 px α)].
(* assoc is natural in α: (L ∗ (p_x ∗ α)) ∗₁ A_g ⇛ A_f ∗₁ ((L ∗ p_x) ∗ α) *)
Definition Qn := ctx [star; star; obs 0 1; star; obs 1 3; star; obs 3 5; obs 3 5; arr (obs 3 5) (var 6) (var 7)].
Definition qn := ctx_cell Qn.
Definition An u := assoc (var 0) (var 1) (var 3) (var 5) (qn 2) (qn 4) (qn u).
Definition N : cell := cohc Qn (cc 1 (cc 0 (qn 2) (cc 0 (qn 4) (qn 8))) (An 7)) (cc 1 (An 6) (cc 0 (cc 0 (qn 2) (qn 4)) (qn 8)))
  [c'; c; fst L; x; fst px; y; fst f; fst g; fst α].
(* rebracketing three 2-cells *)
Definition Qr := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); obs 0 1;
  arr (obs 0 1) (var 3) (var 5); obs 0 1; arr (obs 0 1) (var 5) (var 7)].
Definition qr := ctx_cell Qr.
Definition reassoc (left : bool) (a b d : cell) : cell :=
  let s := cc 1 (cc 1 (qr 4) (qr 6)) (qr 8) in let t := cc 1 (qr 4) (cc 1 (qr 6) (qr 8)) in
  let args := [c'; y; from a; to a; fst a; to b; fst b; to d; fst d] in
  if left then cohc Qr s t args else cohc Qr t s args.
Definition Lφ := cc 0 L pf. Definition Lψ := cc 0 L (cc 0 px α).
(* q_α : q_g ⇛ q_f ∗₁ (q_x ∗₀ α) *)
Definition qα : cell :=
  along 2 [cc 1 (cc 0 L pα) Ag; cc 1 I Ag; reassoc true Lφ Lψ Ag; cc 1 Lφ N; reassoc false Lφ Af (cc 0 qx α)].

Definition infer_at G t := infer_term 80 no_definitions [] G t.
Definition has G (k : cell) := match infer_at G (fst k) with Some A => eqb_ty K kernel_name_eqb A (snd k) | None => false end.
Example correction_typed :
  has PC qα && eqb_ty K kernel_name_eqb (snd qα) (arr (snd qg) (fst qg) (fst (cc 1 qf (cc 0 qx α)))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Λ and β at the cone (c_x, c_y, c_f, c_g, c_α) with apex W: the parameter
   context is Cone(Θ; W) itself. *)
Definition P := cone_ctx kernel_name_eqb [] cellΘ.
Definition idΘ := id_sub_n K 5.
Definition ixL : Data K :=
  d_ctx P [] (d_ctx cellΘ [] (d_ctx cellΘ [] (d_sub idΘ (d_sub idΘ (d_tm (var 5)
    (d_sub (subs [var 6; var 7; var 8; var 9; var 10]) d_nil)))))).
Definition lim : Tm K := former (brep_phi (mk_phi g_all 0 5 0))
  (d_ctx cellΘ [] (d_ctx cellΘ [] (d_sub idΘ d_nil))) idΘ.
Definition lam : Tm K := former (brep_phi (mk_phi g_lam 11 5 0)) ixL (id_sub_n K 11).
Definition beta_with (qs : Sub K) j : Tm K := former (brep_phi (mk_phi g_beta 11 5 j)) (d_sub qs ixL) (id_sub_n K 11).
Definition beta := beta_with (subs [fst qα]).

Example lam_typed : infer_at P lam = Some (arr star (var 5) lim).
Proof. vm_compute. reflexivity. Qed.
Definition typed t := match infer_at P t with Some _ => true | None => false end.
Example beta_typed : forallb (fun j => typed (beta j)) (seq 0 5) = true.
Proof. vm_compute. reflexivity. Qed.
(* β at α is a 4-cell between 3-cells: its minus end is q_α at the cone *)
Definition dim_of t := match infer_at P t with Some A => dim K A | None => 0 end.
Example beta_dims : map (fun j => dim_of (beta j)) (seq 0 5) = [2; 2; 3; 3; 4].
Proof. vm_compute. reflexivity. Qed.
(* and it is inv *)
Example beta_inv : forallb (fun j => jinv (judge_term no_definitions [] P (beta j))) (seq 0 5) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refusals: no correction, and a correction of the wrong type. *)
Example beta_needs_correction : typed (beta_with sub_empty 4) = false.
Proof. vm_compute. reflexivity. Qed.
Example beta_wrong_correction : typed (beta_with (subs [fst (cc 0 L pα)]) 4) = false.
Proof. vm_compute. reflexivity. Qed.
(* The datum check itself: the identity of q_g has no p_α. *)
Example identity_not_correction :
  corrects kernel_name_eqb [] cellΘ (fst (cc 1 (cc 0 L pα) Ag)) 4 = true /\
  corrects kernel_name_eqb [] cellΘ (coh (ctx [star; star; obs 0 1]) (arr (obs 0 1) (var 2) (var 2)) (subs [c'; y; fst qg])) 4 = false.
Proof. split; vm_compute; reflexivity. Qed.

(* Where β stops: at D³ = (x, y, f, g, α, α′, γ : α ⇛ α′) the cylinder of the
   cone needs a filler that TopFillerCore.v builds from an opposite, which
   BrepPhi passes as junk, so the context of β's cells contains junk and β is
   refused there (open, ledger S86). *)
Definition D3 := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); arr (obs 0 1) (var 2) (var 3);
  arr (arr (obs 0 1) (var 2) (var 3)) (var 4) (var 5)].
Definition C2 := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); obs 0 1; arr (obs 0 1) (var 3) (var 5)].
Fixpoint has_junk_tm (t : Tm K) : bool :=
  match t with
  | coh empty star sub_empty => true
  | coh G A s => has_junk_ctx G || has_junk_ty A || has_junk_sub s
  | _ => false
  end
with has_junk_ty (A : Ty K) : bool := match A with star => false | arr B a b => has_junk_ty B || has_junk_tm a || has_junk_tm b end
with has_junk_ctx (G : Ctx K) : bool := match G with empty => false | extend G A => has_junk_ctx G || has_junk_ty A end
with has_junk_sub (s : Sub K) : bool := match s with sub_empty => false | sub_extend s t => has_junk_sub s || has_junk_tm t end.
Example cylinders_covered :
  (has_junk_ctx (beta_cyl kernel_name_eqb [] cellΘ), has_junk_ctx (beta_cyl kernel_name_eqb [] C2),
   has_junk_ctx (beta_cyl kernel_name_eqb [] D3)) = (false, false, true).
Proof. vm_compute. reflexivity. Qed.

