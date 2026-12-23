From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Brep Kernel.Cones Kernel.BrepPhi.
Import ListNotations.

(* BREP at a general cone target beside (DES) and BREP at a sort. *)
Inductive name := n_des (p : des_name) | n_brep (b : brep_name) | n_phi (b : phi_name).

Definition name_eqb a b :=
  match a, b with
  | n_des p, n_des q => des_eqb p q
  | n_brep p, n_brep q => brep_eqb p q
  | n_phi p, n_phi q => phi_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal.
  - now apply des_eqb_sound.
  - now apply brep_eqb_sound.
  - now apply phi_eqb_sound.
Qed.

Definition names : Signature :=
  {| constants := name; eqb_const := name_eqb; eqb_const_sound := name_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Definition rules (k : name) (ix : Data name) : option (rule name) :=
  match k, ix with
  | n_des p, d_nil => Some (des_rule n_des p)
  | n_brep b, ix => brep_rule n_brep name_eqb b ix
  | n_phi b, ix => phi_rule n_phi name_eqb b ix
  | _, _ => None
  end.

Definition kit : formers name := {| rule_of := rules; hook := None; evidence := no_evidence |}.
Definition here ms (G : Ctx name) := top names ms (len G).
Definition infer ms G t := infer_kernel names kit 40 (here ms G) G t.
Definition checks ms (G : Ctx name) t A :=
  match infer ms G t with Some B => eqb_ty name name_eqb A B | None => false end.
Definition rejected ms (G : Ctx name) t A := refuted names kit 40 (here ms G) G t A = true.
Lemma rejected_sound ms G t A : rejected ms G t A -> ok_tm names kit (here ms G) G t A -> False.
Proof. apply refuted_sound. intros [p|b|b]; [apply des_eqb_refl|apply brep_eqb_refl|apply phi_eqb_refl]. Qed.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Definition subs (ts : list (Tm name)) := fold_left (@sub_extend name) ts sub_empty.
Definition obs x y : Ty name := arr star (var x) (var y).

Definition ix E Θ θ : Data name := d_ctx E [] (d_ctx Θ [] (d_sub θ d_nil)).
Definition all_ E Θ θ q s := former (n_phi (mk_phi g_all 0 q 0)) (ix E Θ θ) s.
Definition leg_ E Θ θ q j s := former (n_phi (mk_phi g_leg 0 q j)) (ix E Θ θ) s.
Definition lam_ P E Θ θ q v W c s :=
  former (n_phi (mk_phi g_lam (len P) q 0))
    (d_ctx P [] (d_ctx E [] (d_ctx Θ [] (d_sub θ (d_sub v (d_tm W (d_sub c d_nil))))))) s.

(* ⊤ = the limit of the empty diagram over the empty declaration. *)
Definition top_obj : Tm name := all_ empty empty sub_empty 0 sub_empty.
Example top_formed : checks [] empty top_obj star = true.
Proof. vm_compute. reflexivity. Qed.
Definition to_top (P : Ctx name) (W : Tm name) :=
  lam_ P empty empty sub_empty 0 sub_empty W sub_empty (id_sub_n name (len P)).
Example top_is_generic : top_obj = top_tm n_phi. Proof. reflexivity. Qed.
Example to_top_is_generic P W : to_top P W = to_top_tm n_phi P [] W. Proof. reflexivity. Qed.
Example to_top_typed : checks [] (ctx [star]) (to_top (ctx [star]) (var 0)) (arr star (var 0) top_obj) = true.
Proof. vm_compute. reflexivity. Qed.

(* A × B: E = (A, B), q = 2, Θ = (x, y), θ = (A, B). *)
Definition AB := ctx [star; star].
Definition two := ctx [star; star].
Definition prod a b := all_ AB two (subs [var 0; var 1]) 2 (subs [a; b]).
Example prod_formed : checks [] AB (prod (var 0) (var 1)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example fst_typed : checks [] AB (leg_ AB two (subs [var 0; var 1]) 2 0 (subs [var 0; var 1]))
  (arr star (prod (var 0) (var 1)) (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example snd_typed : checks [] AB (leg_ AB two (subs [var 0; var 1]) 2 1 (subs [var 0; var 1]))
  (arr star (prod (var 0) (var 1)) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* ⟨f, g⟩ : W → A × B over (A, B, W, f : W → A, g : W → B) *)
Definition PW := ctx [star; star; star; obs 2 0; obs 2 1].
Definition pairing := lam_ PW AB two (subs [var 0; var 1]) 2 (subs [var 0; var 1]) (var 2)
  (subs [var 3; var 4]) (id_sub_n name 5).
Example pairing_typed : checks [] PW pairing (arr star (var 2) (prod (var 0) (var 1))) = true.
Proof. vm_compute. reflexivity. Qed.
(* control: the components swapped do not form a cone *)
Definition swapped := lam_ PW AB two (subs [var 0; var 1]) 2 (subs [var 0; var 1]) (var 2)
  (subs [var 4; var 3]) (id_sub_n name 5).
Example swapped_rejected : rejected [] PW swapped (arr star (var 2) (prod (var 0) (var 1))).
Proof. vm_compute. reflexivity. Qed.

(* The limit of an arrow h : A → B, Θ = (x, y, f : x → y). Its third leg is
   the cone cell π_y ⇒ π_x ∗₀ h. *)
Definition Ah := ctx [star; star; obs 0 1].
Definition arrowΘ := ctx [star; star; obs 0 1].
Definition idθ := subs [var 0; var 1; var 2].
Definition Lh := all_ Ah arrowΘ idθ 3 (id_sub_n name 3).
Example arrow_limit_formed : checks [] Ah Lh star = true.
Proof. vm_compute. reflexivity. Qed.
Definition px := leg_ Ah arrowΘ idθ 3 0 (id_sub_n name 3).
Definition py := leg_ Ah arrowΘ idθ 3 1 (id_sub_n name 3).
Example arrow_cone_cell :
  checks [] Ah (leg_ Ah arrowΘ idθ 3 2 (id_sub_n name 3))
    (arr (arr star Lh (var 1)) py (@whisker name 0 0 (arr star Lh (var 0)) px (obs 0 1) (var 2))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Precomposition at the arrow x -h-> y: q_h := (f ∗₀ p_h) ∗₁ assoc. *)
Definition wh := @whisker name.
Definition Q3 := ctx [star; star; obs 0 1; star; obs 1 3; star; obs 3 5].
(* g1 ∗ (g2 ∗ g3) ⇒ (g1 ∗ g2) ∗ g3 in Q3 *)
Definition c01 := wh 0 0 (obs 0 1) (var 2) (obs 1 3) (var 4).
Definition c12 := wh 0 0 (obs 1 3) (var 4) (obs 3 5) (var 6).
Definition assoc_ty : Ty name :=
  arr (obs 0 5) (wh 0 0 (obs 0 1) (var 2) (obs 1 5) c12) (wh 0 0 (obs 0 3) c01 (obs 3 5) (var 6)).
Definition PCa := precomp_ctx name_eqb [] arrowΘ.
Definition fph := wh 0 1 (obs 7 3) (var 8) (ty_of PCa (var 6)) (var 6).
Definition assoc_at := coh Q3 assoc_ty (subs [var 7; var 3; var 8; var 0; var 4; var 1; var 2]).
Definition qh := wh 1 0 (ty_of PCa fph) fph (ty_of PCa assoc_at) assoc_at.
Definition qsub := precomp_sub name_eqb [] arrowΘ [qh].
Definition cone_a := cone_ctx name_eqb [] arrowΘ.
(* every component of the precomposite has the type its cone entry asks for *)
Definition entry_ok G s C k :=
  match lookup C k with Some A => checks [] G (sub_lookup name s k) (subst_ty A s) | None => false end.
Example precomposite_is_cone :
  forallb (entry_ok PCa qsub cone_a) (seq 0 7) = true.
Proof. vm_compute. reflexivity. Qed.
(* control: without the associator the component has the wrong type *)
Example precomposite_needs_assoc :
  entry_ok PCa (precomp_sub name_eqb [] arrowΘ [fph]) cone_a 6 = false.
Proof. vm_compute. reflexivity. Qed.

(* A composite boundary (spec §5.4.2): Θ = (x, y, z, f, g, h, τ : f ∗₀ g ⇒ h).
   The coherence f ∗₀ g is coh_{Q,B}[f, g] with Q = (a, b, u, c, v) and
   B = a → c, so the cone needs the filler Π(Q, B) over Cone(Q; c), of type
   p_c ⇒ p_a ∗₀ (u ∗₀ v): Π = p_v ∗₁ (p_u ∗₀ v) ∗₁ assoc⁻¹. *)
Definition Qc := @wh_ctx_of name 0 0.
Definition Bc := @wh_ty name 0 0.
Definition CQ := cone_ctx name_eqb [] Qc.
Definition tyQ t := match infer [] CQ t with Some A => A | None => star end.
(* in CQ: a 0, b 1, u 2, c 3, v 4, apex 5, p_a 6, p_b 7, p_u 8, p_c 9, p_v 10 *)
(* right whiskering α ∗₀ v over (a, b, u, u', α : u ⇒ u', c, v) *)
Definition RW := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); star; obs 1 5].
Definition rw_ty : Ty name :=
  arr (obs 0 5) (wh 0 0 (obs 0 1) (var 2) (obs 1 5) (var 6)) (wh 0 0 (obs 0 1) (var 3) (obs 1 5) (var 6)).
Definition puv := coh RW rw_ty (subs [var 5; var 1; var 7; wh 0 0 (obs 5 0) (var 6) (obs 0 1) (var 2); var 8; var 3; var 4]).
(* (g1 ∗ g2) ∗ g3 ⇒ g1 ∗ (g2 ∗ g3) in Q3 *)
Definition assoc_inv_ty : Ty name :=
  arr (obs 0 5) (wh 0 0 (obs 0 3) c01 (obs 3 5) (var 6)) (wh 0 0 (obs 0 1) (var 2) (obs 1 5) c12).
Definition ainv := coh Q3 assoc_inv_ty (subs [var 5; var 0; var 6; var 1; var 2; var 3; var 4]).
Definition Πc :=
  let s1 := wh 1 0 (tyQ (var 10)) (var 10) (tyQ puv) puv in
  wh 1 0 (tyQ s1) s1 (tyQ ainv) ainv.
Example filler_typed : match infer [] CQ Πc with Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Definition fg := wh 0 0 (obs 0 1) (var 3) (obs 1 2) (var 4).
Definition τΘ := ctx [star; star; star; obs 0 1; obs 1 2; obs 0 2; arr (obs 0 2) fg (var 5)].
Definition fτ : Data name := d_ctx Qc [] (d_ty Bc (d_tm Πc d_nil)).
Definition ixf E Θ θ fsd : Data name := d_ctx E [] (d_ctx Θ [] (d_sub θ fsd)).
Definition allf fsd := former (n_phi (mk_phi g_all 0 7 0)) (ixf τΘ τΘ (id_sub_n name 7) fsd) (id_sub_n name 7).
Definition legf fsd j := former (n_phi (mk_phi g_leg 0 7 j)) (ixf τΘ τΘ (id_sub_n name 7) fsd) (id_sub_n name 7).
Example composite_limit_formed : checks [] τΘ (allf fτ) star = true.
Proof. vm_compute. reflexivity. Qed.
(* the τ-leg: p_h ⇒ p_x ∗₀ ... at the composite, through the filler *)
Example composite_leg_typed : match infer [] τΘ (legf fτ 6) with Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
(* control: the same diagram without the filler *)
Example composite_needs_filler : rejected [] τΘ (allf d_nil) star.
Proof. vm_compute. reflexivity. Qed.
(* control: a filler of the wrong type (p_v : p_c ⇒ p_b ∗₀ v) *)
Example composite_wrong_filler : rejected [] τΘ (allf (d_ctx Qc [] (d_ty Bc (d_tm (var 10) d_nil)))) star.
Proof. vm_compute. reflexivity. Qed.

(* The clauses of (FIL) (spec §5.4.2). A table must have exactly the heads that
   occur. Controls: the right entry twice, and the right entry beside one for a
   coherence that τΘ does not have (the entry itself is typed, below). *)
Definition entry Q B Π rest : Data name := d_ctx Q [] (d_ty B (d_tm Π rest)).
Example repeated_entry : rejected [] τΘ (allf (entry Qc Bc Πc fτ)) star.
Proof. vm_compute. reflexivity. Qed.
(* the identity of an object, coh (x) (x → x), with p_x ⇒ p_x ∗₀ 1_x *)
Definition Q1 := ctx [star].
Definition B1 := arr (@star name) (var 0) (var 0).
Definition C1 := cone_ctx name_eqb [] Q1.
Definition unit_inv := coh (ctx [star; star; obs 0 1])
  (arr (obs 0 1) (var 2) (wh 0 0 (obs 0 1) (var 2) (obs 1 1) (coh Q1 B1 (subs [var 1])))) (subs [var 1; var 0; var 2]).
Example unit_entry_typed : checks [] C1 unit_inv (filler_ty name_eqb [] Q1 B1) = true.
Proof. vm_compute. reflexivity. Qed.
Example unused_entry : rejected [] τΘ (allf (entry Q1 B1 unit_inv fτ)) star.
Proof. vm_compute. reflexivity. Qed.
(* it is accepted where the identity occurs: Θ = (x, h : x → x, τ : 1_x ⇒ h) *)
Definition ιΘ := ctx [star; obs 0 0; arr (obs 0 0) (coh Q1 B1 (subs [var 0])) (var 1)].
Definition alli fsd := former (n_phi (mk_phi g_all 0 3 0)) (ixf ιΘ ιΘ (id_sub_n name 3) fsd) (id_sub_n name 3).
Example unit_limit_formed : checks [] ιΘ (alli (entry Q1 B1 unit_inv d_nil)) star = true.
Proof. vm_compute. reflexivity. Qed.

(* Purity: with the inverse of the associator from (DES) in place of the coherence,
   the entry has the right type but contains a former. *)
Definition assoc_a := coh Q3 assoc_ty (subs [var 5; var 0; var 6; var 1; var 2; var 3; var 4]).
Definition Πd :=
  let s1 := wh 1 0 (tyQ (var 10)) (var 10) (tyQ puv) puv in
  let α := match tyQ assoc_a with
    | arr _ s t => former (n_des (Build_des_name left_inverse 1)) d_nil (subs [var 5; var 3; s; t; assoc_a])
    | star => var 0 end in
  wh 1 0 (tyQ s1) s1 (tyQ ainv) α.
Example impure_entry_typed : checks [] CQ Πd (filler_ty name_eqb [] Qc Bc) = true.
Proof. vm_compute. reflexivity. Qed.
Example impure_entry : rejected [] τΘ (allf (entry Qc Bc Πd d_nil)) star.
Proof. vm_compute. reflexivity. Qed.

(* Typing: an entry is checked over Cone(Q; c), not only where it is used. Over
   the loop Θ = (x, f, h : x → x, τ : f ∗₀ f ⇒ h) the legs at the three objects of
   Q are one leg, so an entry that takes p_a for p_b gives the same cone as Πc. *)
Definition loopΘ := ctx [star; obs 0 0; obs 0 0; arr (obs 0 0) (wh 0 0 (obs 0 0) (var 1) (obs 0 0) (var 1)) (var 2)].
Definition alll fsd := former (n_phi (mk_phi g_all 0 4 0)) (ixf loopΘ loopΘ (id_sub_n name 4) fsd) (id_sub_n name 4).
Definition puv_wrong := coh RW rw_ty (subs [var 5; var 1; var 6; wh 0 0 (obs 5 0) (var 6) (obs 0 1) (var 2); var 8; var 3; var 4]).
Definition Πw :=
  let s1 q := wh 1 0 (tyQ (var 10)) (var 10) (tyQ puv) q in
  wh 1 0 (tyQ (s1 puv)) (s1 puv_wrong) (tyQ ainv) ainv.
Example loop_limit_formed : checks [] loopΘ (alll fτ) star = true.
Proof. vm_compute. reflexivity. Qed.
Example wrong_entry_same_cone :
  eqb_ctx name name_eqb (cone_ctx name_eqb [(Qc, Bc, Πw)] loopΘ) (cone_ctx name_eqb [(Qc, Bc, Πc)] loopΘ) = true.
Proof. vm_compute. reflexivity. Qed.
Example wrong_entry : rejected [] loopΘ (alll (entry Qc Bc Πw d_nil)) star.
Proof. vm_compute. reflexivity. Qed.

(* A 2-cell diagram Θ = (x, y, f, g, α : f ⇒ g); its last leg is a 3-cell. *)
Definition cellΘ := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3)].
Definition allc := all_ cellΘ cellΘ (id_sub_n name 5) 5 (id_sub_n name 5).
Example cell_limit_formed : checks [] cellΘ allc star = true.
Proof. vm_compute. reflexivity. Qed.
Example cell_leg_typed :
  match infer [] cellΘ (leg_ cellΘ cellΘ (id_sub_n name 5) 5 4 (id_sub_n name 5)) with
  | Some (arr (arr (arr _ _ _) _ _) _ _) => true | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

(* A declaration with a sort: E = (A | X, a : A → X), q = 1, so Δ = (X, a).
   The diagram (x, y, f : x → y) goes to (A, X, a): x to the parameter A,
   y to the sort X. *)
Definition AXa := ctx [star; star; obs 0 1].
Definition allx := all_ AXa arrowΘ (subs [var 0; var 1; var 2]) 1 (subs [var 0]).
Example sort_limit_formed : checks [] (ctx [star]) allx star = true.
Proof. vm_compute. reflexivity. Qed.

(* β at a general Φ: the cell of cones π ∘ Λc ⇛ c. *)
Definition beta_q P E Θ θ q v W c qs j :=
  former (n_phi (mk_phi g_beta (len P) q j))
    (d_sub qs (d_ctx P [] (d_ctx E [] (d_ctx Θ [] (d_sub θ (d_sub v (d_tm W (d_sub c d_nil))))))))
    (id_sub_n name (len (instantiate P q v E))).
Definition beta_ P E Θ θ q v W c j := beta_q P E Θ θ q v W c sub_empty j.
Definition typed G t := match infer [] G t with Some _ => true | None => false end.
Definition tyof G t := match infer [] G t with Some A => A | None => star end.
(* at the product: β_0 : L ∗₀ π_A ⇒ f and β_1 : L ∗₀ π_B ⇒ g *)
Definition pβ j := beta_ PW AB two (subs [var 0; var 1]) 2 (subs [var 0; var 1]) (var 2) (subs [var 3; var 4]) j.
Example product_beta_typed : (typed PW (pβ 0), typed PW (pβ 1)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Definition prodU := prod (var 0) (var 1).
Definition fstl := leg_ AB two (subs [var 0; var 1]) 2 0 (model PW 2 (subs [var 0; var 1]) AB).
Example product_beta_0 :
  checks [] PW (pβ 0) (arr (obs 2 0) (wh 0 0 (arr star (var 2) prodU) pairing (arr star prodU (var 0)) fstl) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
(* control: no β past the last entry *)
Example product_no_beta_2 : typed PW (pβ 2) = false.
Proof. vm_compute. reflexivity. Qed.
(* at the arrow limit: P = (A, B, h, W, f : W → A, g : W → B, α : g ⇒ f ∗₀ h) *)
Definition Pα := ctx [star; star; obs 0 1; star; obs 3 0; obs 3 1;
  arr (obs 3 1) (var 5) (@whisker name 0 0 (obs 3 0) (var 4) (obs 0 1) (var 2))].
Definition aβ j := beta_ Pα Ah arrowΘ idθ 3 (subs [var 0; var 1; var 2]) (var 3) (subs [var 4; var 5; var 6]) j.
Definition aL := lam_ Pα Ah arrowΘ idθ 3 (subs [var 0; var 1; var 2]) (var 3) (subs [var 4; var 5; var 6]) (id_sub_n name 7).
Example arrow_lam_typed : typed Pα aL = true.
Proof. vm_compute. reflexivity. Qed.
Example arrow_beta_typed : (typed Pα (aβ 0), typed Pα (aβ 1), typed Pα (aβ 2)) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
(* control: at a cone that is not one (components swapped), no β *)
Example swapped_no_beta :
  typed PW (beta_ PW AB two (subs [var 0; var 1]) 2 (subs [var 0; var 1]) (var 2) (subs [var 4; var 3]) 0) = false.
Proof. vm_compute. reflexivity. Qed.
(* the 2-cell diagram is not of dimension ≤ 1: β there takes corrections (BrepPhiHigher.v) *)
Example cell_not_low : low_dim cellΘ = false.
Proof. reflexivity. Qed.

(* the plus end of the arrow component β_2 is β_1 ∗₁ α *)
Definition ends_of (A : Ty name) := match A with arr _ a b => (a, b) | _ => (var 0, var 0) end.
Example arrow_beta_plus :
  match ends_of (tyof Pα (aβ 2)) with
  | (_, coh _ _ (sub_extend (sub_extend (sub_extend _ b1) _) α)) => (Syntax.eqb_tm name name_eqb b1 (aβ 1), Syntax.eqb_tm name name_eqb α (var 6))
  | _ => (false, false) end = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* control: a cell α : g ⇒ g is not a cone over the arrow, so neither Λ nor β *)
Definition Pbad := ctx [star; star; obs 0 1; star; obs 3 0; obs 3 1; arr (obs 3 1) (var 5) (var 5)].
Example arrow_bad_cone :
  (typed Pbad (lam_ Pbad Ah arrowΘ idθ 3 (subs [var 0; var 1; var 2]) (var 3) (subs [var 4; var 5; var 6]) (id_sub_n name 7)),
   typed Pbad (beta_ Pbad Ah arrowΘ idθ 3 (subs [var 0; var 1; var 2]) (var 3) (subs [var 4; var 5; var 6]) 2)) = (false, false).
Proof. vm_compute. reflexivity. Qed.
(* Δ nonempty: P = (A, W, f : W → A), E = (A | X, z : A → X), θ = (A, X, z),
   the cone (f, f ∗₀ z, id). β is over D = (A, W, f, X, z). *)
Definition PΔ := ctx [star; star; obs 1 0].
Definition cΔ := subs [var 2; wh 0 0 (obs 1 0) (var 2) (obs 0 3) (var 4);
  coh (ctx [star; star; obs 0 1]) (arr (obs 0 1) (var 2) (var 2)) (subs [var 1; var 3; wh 0 0 (obs 1 0) (var 2) (obs 0 3) (var 4)])].
Definition DΔ := instantiate PΔ 1 (subs [var 0]) AXa.
Definition Δβ j := beta_ PΔ AXa arrowΘ (subs [var 0; var 1; var 2]) 1 (subs [var 0]) (var 1) cΔ j.
Example delta_beta_typed : (typed DΔ (Δβ 0), typed DΔ (Δβ 1), typed DΔ (Δβ 2)) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.

(* Λ on cells at a general Φ: a cell of cones α : f ; π ⇛ g ; π gives
   Λα : f ⇒ g. At the product, with f = g = ⟨f, g⟩ and α the identities. *)
Definition lamc_q P E Θ θ q v W f g a qs :=
  former (n_phi (mk_phi g_lam_cell (len P) q (len Θ)))
    (d_sub qs (d_ctx P [] (d_ctx E [] (d_ctx Θ [] (d_sub θ (d_sub v (d_tm W (d_tm f (d_tm g (d_sub a d_nil))))))))))
    (id_sub_n name (len P)).
Definition lamc_ P E Θ θ q v W f g a := lamc_q P E Θ θ q v W f g a sub_empty.
Definition sndl := leg_ AB two (subs [var 0; var 1]) 2 1 (model PW 2 (subs [var 0; var 1]) AB).
Definition idcell (X Y u : Tm name) := coh (ctx [star; star; obs 0 1]) (arr (obs 0 1) (var 2) (var 2)) (subs [X; Y; u]).
Definition pfst := wh 0 0 (arr star (var 2) prodU) pairing (arr star prodU (var 0)) fstl.
Definition psnd := wh 0 0 (arr star (var 2) prodU) pairing (arr star prodU (var 1)) sndl.
Definition ids := subs [idcell (var 2) (var 0) pfst; idcell (var 2) (var 1) psnd].
Definition lamid := lamc_ PW AB two (subs [var 0; var 1]) 2 (subs [var 0; var 1]) (var 2) pairing pairing ids.
Example lam_cell_typed : checks [] PW lamid (arr (arr star (var 2) prodU) pairing pairing) = true.
Proof. vm_compute. reflexivity. Qed.
(* Λ on cells is not marked inv ((LAM-inv) at a general Φ is not encoded) *)
Example lam_cell_not_inv : jinv (kernel_judge names kit (here [] PW) PW lamid) = false.
Proof. vm_compute. reflexivity. Qed.
(* control: the components in the wrong order are not a cell of cones *)
Definition lamswap := lamc_ PW AB two (subs [var 0; var 1]) 2 (subs [var 0; var 1]) (var 2) pairing pairing
  (subs [idcell (var 2) (var 1) psnd; idcell (var 2) (var 0) pfst]).
Example lam_cell_swapped : typed PW lamswap = false.
Proof. vm_compute. reflexivity. Qed.

(* In the kernel itself (Kernel/Names.v): ⊤ and the map to it, with the fuel
   computed from the term. *)
From CaTTExp Require Kernel.Names.
Example kernel_top :
  Names.infer_term (Names.kernel_fuel empty (top_tm Names.brep_phi)) Names.no_definitions [] empty (top_tm Names.brep_phi)
  = Some star.
Proof. vm_compute. reflexivity. Qed.
Example kernel_to_top :
  let P := extend empty star in
  Names.infer_term (Names.kernel_fuel P (to_top_tm Names.brep_phi P [] (var 0))) Names.no_definitions [] P
    (to_top_tm Names.brep_phi P [] (var 0))
  = Some (arr star (var 0) (top_tm Names.brep_phi)).
Proof. vm_compute. reflexivity. Qed.

(* Completeness up to a bound, by computation: every finite globular diagram
   context with at most 4 entries (objects, then cells between parallel
   cells, loops included; 62 contexts) has its limit formed and every leg
   typed, so the cone premises are met. The general statement is open
   (ledger S86). *)
Definition steps (G : Ctx name) : list (Ctx name) :=
  let n := len G in
  extend G star ::
  flat_map (fun i => flat_map (fun j =>
     match lookup G i, lookup G j with
     | Some A, Some B => if Syntax.eqb_ty name name_eqb A B then [extend G (arr A (var i) (var j))] else []
     | _, _ => [] end) (seq 0 n)) (seq 0 n).
Fixpoint globular (k : nat) : list (Ctx name) :=
  match k with
  | 0 => [empty]
  | S k' => let prev := globular k' in prev ++ flat_map steps (filter (fun G => Nat.eqb (len G) k') prev)
  end.
Definition cone_ok (Θ : Ctx name) : bool :=
  let n := len Θ in
  checks [] Θ (all_ Θ Θ (id_sub_n name n) n (id_sub_n name n)) star
  && forallb (fun j => typed Θ (leg_ Θ Θ (id_sub_n name n) n j (id_sub_n name n))) (seq 0 n).
Example cones_complete_4 : (length (globular 4), forallb cone_ok (globular 4)) = (62, true).
Proof. vm_compute. reflexivity. Qed.
