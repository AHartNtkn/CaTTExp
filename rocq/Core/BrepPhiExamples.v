(* Limits over a cone given as a context (Core/BrepPhi.v): the
   checker on accepted and refused terms. Evaluated checks: the build fails if
   any changes. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cones Core.BrepPhi.
Import ListNotations.

Inductive name := nc (c : coh_name) | np (p : phi_name).
Definition name_eqb a b := match a, b with
  | nc a, nc b => coh_name_eqb a b | np a, np b => phi_eqb a b | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate; intros e.
  - now rewrite (coh_name_eqb_sound _ _ e). - now rewrite (phi_eqb_sound _ _ e).
Qed.
Definition rows (k : name) (ix : Data name) : option (row name) := match k with
  | nc c => coh_rows nc name_eqb c ix
  | np b => cell_rows_phi np nc name_eqb b ix end.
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
Definition C1 := all_phi np Cx [] arrowΘ [] θ1 d_nil (subs [var 0]).
Definition leg1 j := leg_phi np Cx [] arrowΘ [] θ1 d_nil j (subs [var 0]).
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
Definition d1 c := former (np (mk_phi g_lam 1 0)) (lam_ix c) (subs [var 0]).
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
Definition C1i := all_phi np Cx [] arrowΘ finv θ1 d_nil (subs [var 0]).
Definition leg1i j := leg_phi np Cx [] arrowΘ finv θ1 d_nil j (subs [var 0]).
Definition is_eqv (o : option (Ty name)) := match o with Some (eqv _ _ _) => true | _ => false end.
Example labelled_formed : accepts Cx C1i star = true.
Proof. vm_compute. reflexivity. Qed.
Example labelled_legs : (is_eqv (typed Cx (leg1i 3)), is_eqv (typed Cx (leg1i 4)), typed Cx (leg1i 5)) = (true, true, None).
Proof. vm_compute. reflexivity. Qed.
(* refused labels: inv on an object, a label other than inv, a label twice *)
Definition all_with tm := all_phi np Cx [] arrowΘ tm θ1 d_nil (subs [var 0]).
Example bad_labels :
  (accepts Cx (all_with [(0, inv)]) star, accepts Cx (all_with [(2, ps)]) star,
   accepts Cx (all_with [(2, inv); (2, inv)]) star) = (false, false, false).
Proof. vm_compute. reflexivity. Qed.

(* Λ into the labelled limit asks for Inv of the cone's cell. The unitor λ is a
   coherence, and so are its Inv data, by the one coherence rule. *)
Definition lam_ix_i c : Data name :=
  d_ctx Cx [] (d_ctx Cx [] (d_ctx arrowΘ finv (d_sub θ1 (d_sub (subs [var 0]) (d_tm (var 0) (d_sub c d_nil)))))).
Definition d1i c := former (np (mk_phi g_lam 1 0)) (lam_ix_i c) (subs [var 0]).
Definition lunit_ty : Ty name := arr (obs 0 0) idx (wh00 idx idx).
(* Inv(λ) by the one coherence rule: e : 1 ≡ 1 ∗₀ 1 and d : |e| ≡ λ *)
Definition e_lunit := coh_ nc (ctx [star]) (eqv (obs 0 0) idx (wh00 idx idx)) (subs [var 0]).
Definition d_lunit := coh_ nc (ctx [star])
  (eqv lunit_ty (arrow_of nc (obs 0 0) idx (wh00 idx idx) (coh_ nc (ctx [star]) (eqv (obs 0 0) idx (wh00 idx idx)) (ids 1))) lunit)
  (subs [var 0]).
Example labelled_lam : accepts Cx (d1i (subs [idx; idx; lunit; e_lunit; d_lunit])) (arr star (var 0) C1i) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused without the Inv data, and with the data of another cell *)
Example labelled_lam_refused :
  (accepts Cx (d1i (subs [idx; idx; lunit])) (arr star (var 0) C1i),
   accepts Cx (d1i (subs [idx; idx; lunit; e_lunit; e_lunit])) (arr star (var 0) C1i)) = (false, false).
Proof. vm_compute. reflexivity. Qed.

(* ---- β: π ∘ Λc ≡ c, one cell of type ≡ per entry of Θ. At the degenerate
   arrow, ζ := β₀ : d ∗₀ r ≡ 1_C (notes/grpd-k-cotensor.md). *)
Definition c1 := subs [idx; idx; lunit].
Definition beta1 j := former (np (mk_phi g_beta 1 j)) (d_sub sub_empty (lam_ix c1)) (subs [var 0]).
Example zeta_typed :
  accepts Cx (beta1 0) (eqv (obs 0 0) (whisker 0 0 (arr star (var 0) C1) (d1 c1) (arr star C1 (var 0)) (leg1 0)) idx) = true.
Proof. vm_compute. reflexivity. Qed.
Example beta_dims : map (fun j => option_map (@dim name) (typed Cx (beta1 j))) [0; 1; 2; 3] = [Some 2; Some 2; Some 3; None].
Proof. vm_compute. reflexivity. Qed.
(* refused: a correction where none is due *)
Example beta_no_correction :
  typed Cx (former (np (mk_phi g_beta 1 0)) (d_sub (subs [idx]) (lam_ix c1)) (subs [var 0])) = None.
Proof. vm_compute. reflexivity. Qed.
(* the cell component β₂ sees |β₀| and |β₁|, and has type ≡ *)
Definition arrow_beta j := arrow_of nc (obs 0 0) (whisker 0 0 (arr star (var 0) C1) (d1 c1) (arr star C1 (var 0)) (leg1 j)) idx (beta1 j).
Fixpoint occ_ty (t : Tm name) (A : Ty name) : bool := match A with
  | star => false | arr B x y | eqv B x y => occ_ty t B || occ_tm t x || occ_tm t y | tformer _ ix s => occ_data t ix || occ_sub t s end
with occ_tm t (u : Tm name) : bool := eqb_tm name name_eqb t u || match u with
  | var _ => false | coh G B s => occ_ctx t G || occ_ty t B || occ_sub t s | former _ ix s => occ_data t ix || occ_sub t s end
with occ_ctx t (G : Ctx name) : bool := match G with empty => false | extend G B => occ_ctx t G || occ_ty t B end
with occ_sub t (s : Sub name) : bool := match s with sub_empty => false | sub_extend s u => occ_sub t s || occ_tm t u end
with occ_data t (d : Data name) : bool := match d with
  | d_nil => false | d_ctx G _ d => occ_ctx t G || occ_data t d | d_ty B d => occ_ty t B || occ_data t d
  | d_tm u d => occ_tm t u || occ_data t d | d_sub s d => occ_sub t s || occ_data t d end.
Definition sees j (A : option (Ty name)) := match A with Some B => occ_ty (arrow_beta j) B | None => false end.
Example beta_cell_sees : (is_eqv (typed Cx (beta1 2)), sees 0 (typed Cx (beta1 2)), sees 1 (typed Cx (beta1 2)),
  sees 0 (typed Cx (beta1 1))) = (true, true, true, false).
Proof. vm_compute. reflexivity. Qed.
(* and the types of the β are well formed: |β₀| and |β₁| in β₂'s type are typed *)
Definition type_ok G (A : option (Ty name)) := match A with Some B => check_ty name kernel (check_premises name kernel 12) G B | None => false end.
Example beta_types_ok : map (fun j => type_ok Cx (typed Cx (beta1 j))) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* β at the labelled limit: the same cells, from the cone with its Inv data *)
Definition beta1i j := former (np (mk_phi g_beta 1 j))
  (d_sub sub_empty (lam_ix_i (subs [idx; idx; lunit; e_lunit; d_lunit]))) (subs [var 0]).
Example labelled_beta : map (fun j => option_map (@dim name) (typed Cx (beta1i j))) [0; 1; 2] = [Some 2; Some 2; Some 3].
Proof. vm_compute. reflexivity. Qed.

(* ---- Products, and η : Λ(π ∘ f) ≡ f, uniqueness of the maps into a limit.
   Over P = (A, B, W, f : W → A × B): Λ(f ∗₀ π₀, f ∗₀ π₁) ≡ f. *)
Definition AB := ctx [star; star].
Definition two := ctx [star; star].
Definition prod a b := all_phi np AB [] two [] (subs [var 0; var 1]) d_nil (subs [a; b]).
Definition PW := ctx [star; star; star; obs 2 0; obs 2 1].
Definition lam_gen P E Θ θ v W c := former (np (mk_phi g_lam (len P) 0))
  (d_ctx P [] (d_ctx E [] (d_ctx Θ [] (d_sub θ (d_sub v (d_tm W (d_sub c d_nil))))))) (ids (len P)).
Definition pairing := lam_gen PW AB two (subs [var 0; var 1]) (subs [var 0; var 1]) (var 2) (subs [var 3; var 4]).
Definition prodU := prod (var 0) (var 1).
Example pairing_typed : accepts PW pairing (arr star (var 2) prodU) = true.
Proof. vm_compute. reflexivity. Qed.
Definition eta_gen P E Θ tm θ v W f qs := former (np (mk_phi g_eta (len P) 0))
  (d_sub qs (d_ctx P [] (d_ctx E [] (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_tm f d_nil)))))))) (ids (len P)).
Definition Pf := ctx [star; star; star; arr star (var 2) prodU].
Definition eta_prod := eta_gen Pf AB two [] (subs [var 0; var 1]) (subs [var 0; var 1]) (var 2) (var 3) sub_empty.
Definition legP j := leg_phi np AB [] two [] (subs [var 0; var 1]) d_nil j (subs [var 0; var 1]).
Definition pi_f j := whisker 0 0 (arr star (var 2) prodU) (var 3) (arr star prodU (var j)) (legP j).
Example eta_prod_typed :
  accepts Pf eta_prod (eqv (arr star (var 2) prodU)
    (lam_gen Pf AB two (subs [var 0; var 1]) (subs [var 0; var 1]) (var 2) (subs [pi_f 0; pi_f 1])) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
(* η at C₁C, whose cone has a cell: over (C, W, f : W → C₁C) *)
Definition Pc := ctx [star; star; arr star (var 1) C1].
Definition eta_c1 tm := eta_gen Pc Cx arrowΘ tm θ1 (subs [var 0]) (var 1) (var 2) sub_empty.
Example eta_c1_typed : is_eqv (typed Pc (eta_c1 [])) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: labels on Θ; f into another object; a correction where none is due *)
Example eta_refused :
  (typed Pc (eta_c1 finv),
   typed Pf (eta_gen Pf AB two [] (subs [var 0; var 1]) (subs [var 1; var 0]) (var 2) (var 3) sub_empty),
   typed Pf (eta_gen Pf AB two [] (subs [var 0; var 1]) (subs [var 0; var 1]) (var 2) (var 3) (subs [var 0])))
  = (None, None, None).
Proof. vm_compute. reflexivity. Qed.

(* ---- C₂C: the object of 2-cells of C, the limit of 1_{1_C} over the 2-cell
   diagram (x, y, f, g, α : f ⇒ g); its legs have dimensions 1, 1, 2, 2, 3. *)
Definition cellΘ := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3)].
Definition id1 : Tm name := coh (ctx [star; star; obs 0 1]) (arr (obs 0 1) (var 2) (var 2)) (subs [var 0; var 0; idx]).
Definition θ2 := subs [var 0; var 0; idx; idx; id1].
Definition C2 := all_phi np Cx [] cellΘ [] θ2 d_nil (subs [var 0]).
Example cotensor2_formed : accepts Cx C2 star = true.
Proof. vm_compute. reflexivity. Qed.
Example cotensor2_legs :
  map (fun j => option_map (@dim name) (typed Cx (leg_phi np Cx [] cellΘ [] θ2 d_nil j (subs [var 0])))) [0; 1; 2; 3; 4; 5] =
  [Some 1; Some 1; Some 2; Some 2; Some 3; None].
Proof. vm_compute. reflexivity. Qed.

(* The degenerate map d₂ : C₁C → C₂C, by Λ at the cone (r₁, t₁, u₁, u₁, κ)
   with apex C₁C, where κ : u₁ ⇛ u₁ ∗₁ (r₁ ∗₀ 1_{1_C}) is the component at α.
   κ is a term over G = (C, W, r, t : W → C, u : t ⇒ r ∗₀ 1_C), found by
   tools/rc_oracle.py (untrusted; the kernel checks it), then substituted. *)
Definition h0 : Ty name := (arr (arr (arr star (var 0) (var 1)) (var 2) (var 3)) (var 4) (var 5)).
Definition h1 : Ty name := (arr (arr (arr star (var 0) (var 1)) (var 2) (var 3)) (var 5) (var 7)).
Definition k2 : Ctx name := (ctx [star; star; (arr star (var 0) (var 1)); (arr star (var 0) (var 1)); (arr (arr star (var 0) (var 1)) (var 2) (var 3)); (arr (arr star (var 0) (var 1)) (var 2) (var 3)); h0; (arr (arr star (var 0) (var 1)) (var 2) (var 3)); h1]).
Definition h3 : Ty name := (arr (arr (arr star (var 0) (var 1)) (var 2) (var 3)) (var 4) (var 7)).
Definition k4 : Ctx name := (ctx [star; star; (arr star (var 0) (var 1)); star; (arr star (var 1) (var 3))]).
Definition k5 : Ctx name := (ctx [star]).
Definition g6 : Tm name := (coh k4 (arr star (var 0) (var 3)) (subs [(var 1); (var 0); (var 2); (var 0); (coh k5 (arr star (var 0) (var 0)) (subs [(var 0)]))])).
Definition k7 : Ctx name := (ctx [star; star; (arr star (var 0) (var 1)); (arr star (var 0) (var 1)); (arr (arr star (var 0) (var 1)) (var 2) (var 3)); (arr star (var 0) (var 1)); (arr (arr star (var 0) (var 1)) (var 3) (var 5))]).
Definition k8 : Ctx name := (ctx [star; star; (arr star (var 0) (var 1))]).
Definition g9 : Tm name := (coh k7 (arr (arr star (var 0) (var 1)) (var 2) (var 5)) (subs [(var 1); (var 0); (var 3); g6; (var 4); g6; (coh k8 (arr (arr star (var 0) (var 1)) (var 2) (var 2)) (subs [(var 1); (var 0); g6]))])).
Definition k10 : Ctx name := (ctx [star; star; (arr star (var 0) (var 1)); (arr star (var 0) (var 1)); (arr (arr star (var 0) (var 1)) (var 2) (var 3))]).
Definition g11 : Tm name := (coh k7 (arr (arr star (var 0) (var 1)) (var 2) (var 5)) (subs [(var 0); (var 1); (var 2); (var 3); (var 4); (var 3); (coh k8 (arr (arr star (var 0) (var 1)) (var 2) (var 2)) (subs [(var 0); (var 1); (var 3)]))])).
Definition h12 : Ty name := (arr (arr (arr star (var 0) (var 1)) (var 2) (var 3)) (var 4) g11).
Definition k13 : Ctx name := (ctx [star; star; (arr star (var 0) (var 1)); star; (arr star (var 1) (var 3)); (arr star (var 1) (var 3)); (arr (arr star (var 1) (var 3)) (var 4) (var 5))]).
Definition h14 : Ty name := (arr (arr star (var 0) (var 3)) (coh k4 (arr star (var 0) (var 3)) (subs [(var 0); (var 1); (var 2); (var 3); (var 4)])) (coh k4 (arr star (var 0) (var 3)) (subs [(var 0); (var 1); (var 2); (var 3); (var 5)]))).
Definition g15 : Tm name := (coh k8 (arr (arr star (var 0) (var 1)) (var 2) (var 2)) (subs [(var 0); (var 0); (coh k5 (arr star (var 0) (var 0)) (subs [(var 0)]))])).
Definition g16 : Tm name := (coh k13 h14 (subs [(var 1); (var 0); (var 2); (var 0); (coh k5 (arr star (var 0) (var 0)) (subs [(var 0)])); (coh k5 (arr star (var 0) (var 0)) (subs [(var 0)])); g15])).
Definition h17 : Ty name := (arr (arr (arr star (var 0) (var 1)) (var 3) (var 5)) (var 6) (var 7)).
Definition k18 : Ctx name := (ctx [star; star; (arr star (var 0) (var 1)); (arr star (var 0) (var 1)); (arr (arr star (var 0) (var 1)) (var 2) (var 3)); (arr star (var 0) (var 1)); (arr (arr star (var 0) (var 1)) (var 3) (var 5)); (arr (arr star (var 0) (var 1)) (var 3) (var 5)); h17]).
Definition g19 : Tm name := (coh k7 (arr (arr star (var 0) (var 1)) (var 2) (var 5)) (subs [(var 0); (var 1); (var 2); (var 3); (var 4); (var 5); (var 6)])).
Definition g20 : Tm name := (coh k7 (arr (arr star (var 0) (var 1)) (var 2) (var 5)) (subs [(var 0); (var 1); (var 2); (var 3); (var 4); (var 5); (var 7)])).
Definition h21 : Ty name := (arr (arr (arr star (var 0) (var 1)) (var 2) (var 5)) g19 g20).
Definition g22 : Tm name := (coh k4 (arr star (var 0) (var 3)) (subs [(var 0); (var 1); (var 2); (var 1); (coh k5 (arr star (var 0) (var 0)) (subs [(var 1)]))])).
Definition g23 : Tm name := (coh k4 (arr star (var 0) (var 3)) (subs [(var 0); (var 1); (var 2); (var 1); (coh k5 (arr star (var 0) (var 0)) (subs [(var 1)]))])).
Definition g24 : Tm name := (coh k4 (arr star (var 0) (var 3)) (subs [(var 0); (var 1); (var 2); (var 1); (coh k5 (arr star (var 0) (var 0)) (subs [(var 1)]))])).
Definition g25 : Tm name := (coh k8 (arr (arr star (var 0) (var 1)) (var 2) (var 2)) (subs [(var 1); (var 1); (coh k5 (arr star (var 0) (var 0)) (subs [(var 1)]))])).
Definition g26 : Tm name := (coh k13 h14 (subs [(var 0); (var 1); (var 2); (var 1); (coh k5 (arr star (var 0) (var 0)) (subs [(var 1)])); (coh k5 (arr star (var 0) (var 0)) (subs [(var 1)])); g25])).
Definition h27 : Ty name := (arr (arr (arr star (var 0) (var 1)) g22 g23) (coh k8 (arr (arr star (var 0) (var 1)) (var 2) (var 2)) (subs [(var 0); (var 1); g24])) g26).
Definition g28 : Tm name := (coh k18 h21 (subs [(var 1); (var 0); (var 3); g6; (var 4); g6; (coh k8 (arr (arr star (var 0) (var 1)) (var 2) (var 2)) (subs [(var 1); (var 0); g6])); g16; (coh k8 h27 (subs [(var 1); (var 0); (var 2)]))])).
Definition g29 : Tm name := (coh k2 h3 (subs [(var 1); (var 0); (var 3); g6; (var 4); g9; (coh k10 h12 (subs [(var 1); (var 0); (var 3); g6; (var 4)])); (coh k7 (arr (arr star (var 0) (var 1)) (var 2) (var 5)) (subs [(var 1); (var 0); (var 3); g6; (var 4); g6; g16])); g28])).
Definition pα2 : Tm name := g29.

Definition κ2 := subst_tm pα2 (subs [var 0; C1; leg1 0; leg1 1; leg1 2]).
Definition cone2 := subs [leg1 0; leg1 1; leg1 2; leg1 2; κ2].
Definition lam2_ix c : Data name :=
  d_ctx Cx [] (d_ctx Cx [] (d_ctx cellΘ [] (d_sub θ2 (d_sub (subs [var 0]) (d_tm C1 (d_sub c d_nil)))))).
Definition d2 := former (np (mk_phi g_lam 1 0)) (lam2_ix cone2) (subs [var 0]).
Example degenerate2_typed : accepts Cx d2 (arr star C1 C2) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: 1_{u₁}-shaped data in place of κ (the wrong type) *)
Example degenerate2_refused : typed Cx (former (np (mk_phi g_lam 1 0)) (lam2_ix (subs [leg1 0; leg1 1; leg1 2; leg1 2; leg1 2])) (subs [var 0])) = None.
Proof. vm_compute. reflexivity. Qed.

(* ⊤ *)
Example top_formed : accepts empty (top_tm np) star = true.
Proof. vm_compute. reflexivity. Qed.
