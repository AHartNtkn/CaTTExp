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
  | n_brep b, ix => brep_rule n_brep b ix
  | n_phi b, ix => phi_rule n_phi name_eqb b ix
  | _, _ => None
  end.

Definition kit : formers name := {| rule_of := rules; hook := None |}.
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
