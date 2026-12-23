(* BREP at a general Φ in the kernel without marks (Core/BrepPhi.v): the
   checker on accepted and refused terms. Evaluated checks: the build fails if
   any changes. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Cones Core.BrepPhi.
Import ListNotations.

Inductive name := nc (c : cell_name) | np (p : phi_name).
Definition name_eqb a b := match a, b with
  | nc a, nc b => cell_name_eqb a b | np a, np b => phi_eqb a b | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate; intros e.
  - now rewrite (cell_name_eqb_sound _ _ e). - now rewrite (phi_eqb_sound _ _ e).
Qed.
Definition rows (k : name) (ix : Data name) : option (row name) := match k with
  | nc c => cell_rows nc name_eqb gray_coherence c ix
  | np b => phi_rows np nc name_eqb b ix end.
Definition kernel : table name := {|
  term_rows := rows; type_rows := fun _ _ => None;
  same_name := name_eqb; same_name_sound := name_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition accepts := checks name kernel 12.
Definition typed G t := match infer name kernel (check_premises name kernel 12) G t with Some A => Some A | None => None end.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Definition subs (ts : list (Tm name)) := fold_left (@sub_extend name) ts sub_empty.
Definition obs x y : Ty name := arr star (var x) (var y).

(* ---- The object of arrows of C: the limit of id_C : C → C over the diagram
   x → y (q = 1, over Cx = (C)); its two end legs and its universal cell.
   This is C₁C of notes/grpd-k-cotensor.md. *)
Definition Cx := ctx [star].
Definition arrowΘ := ctx [star; star; obs 0 1].
Definition idx : Tm name := coh (ctx [star]) (obs 0 0) (subs [var 0]).
Definition θ1 := subs [var 0; var 0; idx].
Definition C1 := all_phi np Cx [] arrowΘ [] θ1 d_nil 1 (subs [var 0]).
Definition leg1 j := leg_phi np Cx [] arrowΘ [] θ1 d_nil 1 j (subs [var 0]).
Example cotensor_formed : accepts Cx C1 star = true.
Proof. vm_compute. reflexivity. Qed.
Example ends_typed : (accepts Cx (leg1 0) (arr star C1 (var 0)), accepts Cx (leg1 1) (arr star C1 (var 0))) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example universal_cell : option_map (@dim name) (typed Cx (leg1 2)) = Some 2.
Proof. vm_compute. reflexivity. Qed.
(* there is no fourth leg *)
Example no_fourth_leg : typed Cx (leg1 3) = None.
Proof. vm_compute. reflexivity. Qed.

(* The degenerate arrow d := Λ(id, id, λ) : C → C₁C, from the cone with apex C,
   components 1_C, 1_C and the unitor λ : 1_C ⇒ 1_C ∗₀ 1_C. *)
Definition wh00 (a b : Tm name) := whisker 0 0 (obs 0 0) a (obs 0 0) b.
Definition lunit : Tm name := coh (ctx [star]) (arr (obs 0 0) idx (wh00 idx idx)) (subs [var 0]).
Definition lam_ix c : Data name :=
  d_ctx Cx [] (d_ctx Cx [] (d_ctx arrowΘ [] (d_sub θ1 (d_sub (subs [var 0]) (d_tm (var 0) (d_sub c d_nil)))))).
Definition d1 c := former (np (mk_phi g_lam 1 1 0)) (lam_ix c) (subs [var 0]).
Example degenerate_typed : accepts Cx (d1 (subs [idx; idx; lunit])) (arr star (var 0) C1) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: a cone with a component missing, and one whose cell has the wrong type *)
Example degenerate_refused :
  (accepts Cx (d1 (subs [idx; idx])) (arr star (var 0) C1),
   option_map (fun _ => true) (typed Cx (d1 (subs [idx; idx; idx])))) = (false, None).
Proof. vm_compute. reflexivity. Qed.

(* ---- Labels: the same diagram with f labelled inv. The cone of the limit is
   then pseudo at f: its cell u : p_y ⇒ p_x ∗₀ id is invertible, and the cone
   context has e_f : p_y ≡ p_x ∗₀ id and d_f : |e_f| ≡ u. The legs 3 and 4 are
   these ≡-cells. This is the object of invertible arrows of C. *)
Definition finv : labels := [(2, inv)].
Definition C1i := all_phi np Cx [] arrowΘ finv θ1 d_nil 1 (subs [var 0]).
Definition leg1i j := leg_phi np Cx [] arrowΘ finv θ1 d_nil 1 j (subs [var 0]).
Definition is_eqv (o : option (Ty name)) := match o with Some (eqv _ _ _) => true | _ => false end.
Example labelled_formed : accepts Cx C1i star = true.
Proof. vm_compute. reflexivity. Qed.
Example labelled_legs : (is_eqv (typed Cx (leg1i 3)), is_eqv (typed Cx (leg1i 4)), typed Cx (leg1i 5)) = (true, true, None).
Proof. vm_compute. reflexivity. Qed.
(* refused labels: inv on an object, a label other than inv, a label twice *)
Definition all_with tm := all_phi np Cx [] arrowΘ tm θ1 d_nil 1 (subs [var 0]).
Example bad_labels :
  (accepts Cx (all_with [(0, inv)]) star, accepts Cx (all_with [(2, ps)]) star,
   accepts Cx (all_with [(2, inv); (2, inv)]) star) = (false, false, false).
Proof. vm_compute. reflexivity. Qed.

(* Λ into the labelled limit asks for Inv of the cone's cell. The unitor λ is a
   coherence in the coherence case, so (path) with the witness coh gives it. *)
Definition lam_ix_i c : Data name :=
  d_ctx Cx [] (d_ctx Cx [] (d_ctx arrowΘ finv (d_sub θ1 (d_sub (subs [var 0]) (d_tm (var 0) (d_sub c d_nil)))))).
Definition d1i c := former (np (mk_phi g_lam 1 1 0)) (lam_ix_i c) (subs [var 0]).
Definition lunit_ty : Ty name := arr (obs 0 0) idx (wh00 idx idx).
Definition e_lunit := coh_path nc (ctx [star]) lunit_ty (subs [var 0]).
Definition d_lunit := coh_path_co nc (ctx [star]) lunit_ty (subs [var 0]).
Example labelled_lam : accepts Cx (d1i (subs [idx; idx; lunit; e_lunit; d_lunit])) (arr star (var 0) C1i) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused without the Inv data, and with the data of another cell *)
Example labelled_lam_refused :
  (accepts Cx (d1i (subs [idx; idx; lunit])) (arr star (var 0) C1i),
   accepts Cx (d1i (subs [idx; idx; lunit; e_lunit; e_lunit])) (arr star (var 0) C1i)) = (false, false).
Proof. vm_compute. reflexivity. Qed.

(* ⊤ *)
Example top_formed : accepts empty (top_tm np) star = true.
Proof. vm_compute. reflexivity. Qed.
