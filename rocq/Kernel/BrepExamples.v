From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Brep.
From CaTTExp Require Kernel.Multimap Kernel.Names Kernel.BrepDerived.
Import ListNotations.

(* BREP at a sort beside (DES), in a kernel of their names alone. These are
   the prototype's examples (rocq/Design/HeadExamples.v) on the kernel's
   syntax and judgment. *)
Inductive name := n_des (p : des_name) | n_brep (b : brep_name).

Definition name_eqb a b :=
  match a, b with
  | n_des p, n_des q => des_eqb p q
  | n_brep p, n_brep q => brep_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal.
  - now apply des_eqb_sound.
  - now apply brep_eqb_sound.
Qed.

Definition names : Signature :=
  {| constants := name; eqb_const := name_eqb; eqb_const_sound := name_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Definition rules (k : name) (ix : Data name) : option (rule name) :=
  match k, ix with
  | n_des p, d_nil => Some (des_rule n_des p)
  | n_brep b, ix => brep_rule n_brep name_eqb b ix
  | _, _ => None
  end.

Definition kit : formers name := {| rule_of := rules; hook := None; evidence := no_evidence |}.
Definition here ms (G : Ctx name) := top names ms (len G).

Definition infer ms G t := infer_kernel names kit 40 (here ms G) G t.
Definition checks ms (G : Ctx name) t A :=
  match infer ms G t with Some B => eqb_ty name name_eqb A B | None => false end.
Definition judge ms G t := kernel_judge names kit (here ms G) G t.
(* A rejection is stated with the sound refutation: a proof that no derivation exists. *)
Definition rejected ms (G : Ctx name) t A := refuted names kit 40 (here ms G) G t A = true.
Lemma rejected_sound ms G t A : rejected ms G t A -> ok_tm names kit (here ms G) G t A -> False.
Proof. apply refuted_sound. intros [p|b]; [apply des_eqb_refl|apply brep_eqb_refl]. Qed.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Abbreviation obs := (@obs name).
Abbreviation comp := (@comp name).
Abbreviation subs := (@subs name).
Definition all_ E ms q i s := forall_at n_brep E ms q i s.
Definition leg E ms q i s := leg_at n_brep E ms q i s.
Definition lam p q i ix s := former (n_brep (mk_brep b_lam p q i)) ix s.
Definition beta p q i ix s := former (n_brep (mk_brep b_beta p q i)) ix s.
Definition lam_ix P ns E ms v W c : Data name := d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm c d_nil)))).
Definition cell_ix P ns E ms v W f g al : Data name :=
  d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm f (d_tm g (d_tm al d_nil)))))).
Definition ident (x : Tm name) := coh (extend empty star) (obs 0 0) (subs [x]).

(* ℕ with its zero out of a parameter A *)
Definition nat_sig := ctx [star; star; obs 0 1; obs 1 1].
Definition N a := all_ nat_sig [] 1 1 (subs [a]).
Definition ga := ctx [star].
Example nat_formed : checks [] ga (N (var 0)) star = true.
Proof. vm_compute. reflexivity. Qed.

Definition zero a := lam 1 1 1 (lam_ix ga [] nat_sig [] (id_sub_n name 1) (var 0) (var 2)) (subs [a]).
Example zero_typed : checks [] ga (zero (var 0)) (arr star (var 0) (N (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition succ_body := comp (N (var 0)) (var 1) (leg nat_sig [] 1 1 (id_sub_n name 4)) (var 1) (var 3).
Definition succ a := lam 1 1 1 (lam_ix ga [] nat_sig [] (id_sub_n name 1) (N (var 0)) succ_body) (subs [a]).
Example succ_typed : checks [] ga (succ (var 0)) (arr star (N (var 0)) (N (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Example zero_is_not_succ : rejected [] ga (zero (var 0)) (arr star (N (var 0)) (N (var 0))).
Proof. vm_compute. reflexivity. Qed.
(* An operation out of an unbased sort into A: the sort's ⊤ has no map to A.
   (Right after the sort, X → A is the structure map of a sort based over A,
   which is accepted; see the based sorts below.) *)
Example reversed_target_rejected :
  rejected [] ga (all_ (ctx [star; star; obs 1 1; obs 1 0]) [] 1 1 (id_sub_n name 1)) star.
Proof. vm_compute. reflexivity. Qed.
Example reversed_target_reason : declaration name_eqb 1 1 (ctx [star; star; obs 1 1; obs 1 0]) [] = false.
Proof. vm_compute. reflexivity. Qed.
(* No example tests that the parameters avoid the sorts: parameters are the entries
   before q, so a well-scoped E cannot mention a sort in them, and every rule checks E.
   The has_ctx P premise of Λ, β and their cell forms cannot be isolated either: the
   premise after it checks P again. It stays because the design asks for it. *)

(* The composite that S79's first closed encoding rejected: β and an inverse β
   whose bodies mention the same nested ∀, one over (A, X), one over (A, W, X). *)
Definition u_sig := ctx [star; star; obs 0 1].
Definition U x := all_ u_sig [] 1 1 (subs [x]).
Definition t_sig := ctx [star; star; star; obs 0 2].
Definition into_u a x m :=             (* Λ(m ; y) : a → U x *)
  lam 3 1 1 (lam_ix (ctx [star; star; obs 0 1]) [] u_sig [] (subs [var 1]) (var 0)
    (comp (var 0) (var 1) (var 2) (var 3) (var 4))) (subs [a; x; m]).
Definition through_u a x m :=
  comp a (U x) (into_u a x m) x (leg u_sig [] 1 1 (subs [x; x; ident x])).
Definition c1 := through_u (var 0) (var 1) (var 2).
Definition c2 := through_u (var 0) (var 2) (var 3).
Definition S0 a := U a.
Definition lift1 a := lam 1 1 1 (lam_ix ga [] u_sig [] (id_sub_n name 1) (var 0) c1) (subs [a]).
Definition T0 a := all_ t_sig [] 1 2 (subs [a]).
Definition lift2 a := lam 1 1 2 (lam_ix ga [] t_sig [] (id_sub_n name 1) (var 0) c2) (subs [a]).
Definition a0 : Tm name := var 0.
Definition model1 := subs [a0; S0 a0; lift1 a0].
Definition model2 := subs [a0; S0 a0; S0 a0; lift1 a0].
Definition beta1 := beta 1 1 1 (lam_ix ga [] u_sig [] (id_sub_n name 1) (var 0) c1) model1.
Definition beta2 := beta 1 1 2 (lam_ix ga [] t_sig [] (id_sub_n name 1) (var 0) c2) model2.
Definition from1 := comp a0 (S0 a0) (lift1 a0) (S0 a0) (leg u_sig [] 1 1 model1).
Definition from2 := comp a0 (T0 a0) (lift2 a0) (S0 a0) (leg t_sig [] 1 2 model2).
Definition middle := through_u a0 (S0 a0) (lift1 a0).
Example bodies_meet : subst_tm name c1 model1 = subst_tm name c2 model2.
Proof. vm_compute. reflexivity. Qed.
Definition inverse2 := apply_des n_des (Build_des_name left_inverse 1) (subs [a0; S0 a0; from2; middle; beta2]).
Definition vert_ctx := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3);
  obs 0 1; arr (obs 0 1) (var 3) (var 5)].
Definition vert a b f g al h be := coh vert_ctx (arr (obs 0 1) (var 2) (var 5)) (subs [a; b; f; g; al; h; be]).
Definition composite := vert a0 (S0 a0) from1 middle beta1 from2 inverse2.
Example composite_accepted : checks [] ga composite (arr (arr star a0 (S0 a0)) from1 from2) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_inv : jinv (judge [] ga composite) = true.
Proof. vm_compute. reflexivity. Qed.
Example wrong_end_rejected : rejected [] ga composite (arr (arr star a0 (S0 a0)) from2 from1).
Proof. vm_compute. reflexivity. Qed.

(* η is Λ on cells at β, and it is inv because β is *)
Definition pf := ctx [star; star; arr star (var 1) (U (var 0))].
Definition gen := model (K:=name) pf 1 (id_sub_n name 1) u_sig.
Definition restricted := comp (var 1) (U (var 0)) (var 2) (var 3) (leg u_sig [] 1 1 gen).
Definition recover_ix := lam_ix pf [] u_sig [] (id_sub_n name 1) (var 1) restricted.
Definition recover := lam 3 1 1 recover_ix (id_sub_n name 3).
Definition eta := former (n_brep (mk_brep b_lam_cell 3 1 1))
  (cell_ix pf [] u_sig [] (id_sub_n name 1) (var 1) recover (var 2) (beta 3 1 1 recover_ix (id_sub_n name 5)))
  (id_sub_n name 3).
Example eta_typed : checks [] pf eta (arr (arr star (var 1) (U (var 0))) recover (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example eta_inv : jinv (judge [] pf eta) = true.
Proof. vm_compute. reflexivity. Qed.

(* A lift takes its mark from the arguments of the occurrence *)
Definition pc := ctx [star; star; arr star (var 1) (U (var 0)); arr star (var 1) (U (var 0));
  arr (arr star (var 1) (U (var 0))) (var 2) (var 3)].
Definition gen5 := model (K:=name) pc 1 (id_sub_n name 1) u_sig.
Definition lifted := former (n_brep (mk_brep b_lam_cell 5 1 1))
  (cell_ix pc [] u_sig [] (id_sub_n name 1) (var 1) (var 2) (var 3)
    (whisker (var 1) (U (var 0)) (var 2) (var 3) (var 4) (var 5) (leg u_sig [] 1 1 gen5))) (id_sub_n name 5).
Example lifted_typed : checks [] pc lifted (arr (arr star (var 1) (U (var 0))) (var 2) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
Example lifted_not_inv : jinv (judge [] pc lifted) = false.
Proof. vm_compute. reflexivity. Qed.
Example lifted_inv : jinv (judge [(4, inv)] pc lifted) = true.
Proof. vm_compute. reflexivity. Qed.

(* Λ on cells at every level (b_lam_hi). Its whiskering is composition at
   level 1 and the whisker at level 2, so at level 1 it agrees with b_lam_cell. *)
Example whisk1_comp W U f X h : whisk (K:=name) 1 W U (subs [f; f]) f X h = comp W U f X h.
Proof. reflexivity. Qed.
Example whisk2_whisker W U f g a X h : whisk (K:=name) 2 W U (subs [f; g; a; a]) a X h = whisker W U f g a X h.
Proof. reflexivity. Qed.
Definition hi_ix P ns E ms v W bnds al : Data name := d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_sub bnds (d_tm al d_nil))))).
Definition lifted_hi := former (n_brep (mk_brep b_lam_hi 5 1 1))
  (hi_ix pc [] u_sig [] (id_sub_n name 1) (var 1) (subs [var 2; var 3])
    (whisker (var 1) (U (var 0)) (var 2) (var 3) (var 4) (var 5) (leg u_sig [] 1 1 gen5))) (id_sub_n name 5).
Example lifted_hi_typed : checks [] pc lifted_hi (arr (arr star (var 1) (U (var 0))) (var 2) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
Example lifted_hi_inv : jinv (judge [(4, inv)] pc lifted_hi) = true /\ jinv (judge [] pc lifted_hi) = false.
Proof. vm_compute. split; reflexivity. Qed.
(* Level 2: a 3-cell Γ : β₁ ⇛ β₂ between 2-cells f ⇒ g : W → ∀ *)
Definition WU := arr star (var 1) (U (var 0)).
Definition pc2 := ctx [star; star; WU; WU; arr WU (var 2) (var 3); arr WU (var 2) (var 3);
  arr (arr WU (var 2) (var 3)) (var 4) (var 5)].
Definition gen7 := model (K:=name) pc2 1 (id_sub_n name 1) u_sig.
Definition b2 := subs [var 2; var 3; var 4; var 5].
Definition lifted2 := former (n_brep (mk_brep b_lam_hi 7 1 1))
  (hi_ix pc2 [] u_sig [] (id_sub_n name 1) (var 1) b2
    (whisk 3 (var 1) (U (var 0)) b2 (var 6) (var 7) (leg u_sig [] 1 1 gen7))) (id_sub_n name 7).
Example lifted2_typed : checks [] pc2 lifted2 (arr (arr WU (var 2) (var 3)) (var 4) (var 5)) = true.
Proof. vm_compute. reflexivity. Qed.
Example lifted2_inv : jinv (judge [(6, inv)] pc2 lifted2) = true /\ jinv (judge [] pc2 lifted2) = false.
Proof. vm_compute. split; reflexivity. Qed.
Definition beta_lifted2 := former (n_brep (mk_brep b_beta_hi 7 1 1))
  (hi_ix pc2 [] u_sig [] (id_sub_n name 1) (var 1) b2
    (whisk 3 (var 1) (U (var 0)) b2 (var 6) (var 7) (leg u_sig [] 1 1 gen7))) (id_sub_n name 9).
(* β: Λ(body) ▹ leg ⇛ body, as a 4-cell over the extended context *)
Example beta2_typed : match infer [] (instantiate pc2 1 (id_sub_n name 1) u_sig) beta_lifted2 with
  | Some (arr base src tgt) =>
      base = whisk_ty 3 (var 1) (U (var 0)) b2 lifted2 (var 7) (leg u_sig [] 1 1 gen7) /\
      src = whisk 3 (var 1) (U (var 0)) b2 lifted2 (var 7) (leg u_sig [] 1 1 gen7) /\
      tgt = whisk 3 (var 1) (U (var 0)) b2 (var 6) (var 7) (leg u_sig [] 1 1 gen7)
  | _ => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example beta2_inv : jinv (judge [] (instantiate pc2 1 (id_sub_n name 1) u_sig) beta_lifted2) = true.
Proof. vm_compute. reflexivity. Qed.
(* A body not whiskered by the leg (β₁ ⇛ β₂ instead of β₁ ▹ π ⇛ β₂ ▹ π) is refused *)
Example lifted2_wrong_body : rejected [] pc2 (former (n_brep (mk_brep b_lam_hi 7 1 1))
  (hi_ix pc2 [] u_sig [] (id_sub_n name 1) (var 1) b2 (var 6)) (id_sub_n name 7))
  (arr (arr WU (var 2) (var 3)) (var 4) (var 5)).
Proof. vm_compute. reflexivity. Qed.
(* The same Λ with a boundary of odd length, an empty boundary (level 0), or a
   boundary whose last entry is not a 1-cell f ⇒ g, is refused *)
Definition lam2_at bnds := former (n_brep (mk_brep b_lam_hi 7 1 1))
  (hi_ix pc2 [] u_sig [] (id_sub_n name 1) (var 1) bnds
    (whisk 3 (var 1) (U (var 0)) b2 (var 6) (var 7) (leg u_sig [] 1 1 gen7))) (id_sub_n name 7).
Example lam2_at_b2 : lam2_at b2 = lifted2. Proof. reflexivity. Qed.
Example lifted2_odd_rejected : rejected [] pc2 (lam2_at (subs [var 2; var 3; var 4]))
  (arr (arr WU (var 2) (var 3)) (var 4) (var 5)).
Proof. vm_compute. reflexivity. Qed.
Example lifted2_empty_rejected : rejected [] pc2 (lam2_at sub_empty) (arr (arr WU (var 2) (var 3)) (var 4) (var 5)).
Proof. vm_compute. reflexivity. Qed.
Example lifted2_bad_boundary_rejected : rejected [] pc2 (lam2_at (subs [var 2; var 3; var 4; var 2]))
  (arr (arr WU (var 2) (var 3)) (var 4) (var 2)).
Proof. vm_compute. reflexivity. Qed.
(* and that boundary fails its own premise: its last entry, the 1-cell f, is not a 2-cell β₁ ⇒ ? *)
Example bad_boundary_reason :
  checks [] pc2 (var 2) (cell_ty (var 1) (U (var 0)) (subs [var 2; var 3; var 4; var 2]) 1) = false.
Proof. vm_compute. reflexivity. Qed.

(* (BREP-mark): the generic model's operation at an inv entry is inv *)
Definition e1 := ctx [star; obs 0 0].
Definition op_d ms := former (n_brep (mk_brep b_op 0 0 1)) (d_ctx empty [] (d_ctx e1 ms (d_sub sub_empty d_nil))) sub_empty.
Definition all1 ms := all_ e1 ms 0 0 sub_empty.
Example op_typed : checks [] empty (op_d [(1, inv)]) (arr star (all1 [(1, inv)]) (all1 [(1, inv)])) = true.
Proof. vm_compute. reflexivity. Qed.
Example op_inv : jinv (judge [] empty (op_d [(1, inv)])) = true.
Proof. vm_compute. reflexivity. Qed.
Example op_unmarked_not_inv : jinv (judge [] empty (op_d [])) = false.
Proof. vm_compute. reflexivity. Qed.
Example mark_on_sort_rejected :        (* inv is allowed only on an operation here *)
  rejected [] empty (all_ e1 [(0, inv)] 0 0 sub_empty) star.
Proof. vm_compute. reflexivity. Qed.
Example mark_on_sort_reason : marks_ok 0 e1 [(0, inv)] = false /\ marks_ok 0 e1 [] = true.
Proof. vm_compute. split; reflexivity. Qed.
Definition op_beta ms := former (n_brep (mk_brep b_op_beta 0 0 1))
  (d_ctx empty [] (d_ctx e1 ms (d_sub sub_empty d_nil))) (subs [var 0; var 1]).
Example op_beta_typed :
  checks [(1, inv)] e1 (op_beta [(1, inv)])
    (arr (arr star (all1 [(1, inv)]) (var 0))
       (comp (all1 [(1, inv)]) (all1 [(1, inv)]) (op_d [(1, inv)]) (var 0) (leg e1 [(1, inv)] 0 0 (subs [var 0; var 1])))
       (comp (all1 [(1, inv)]) (var 0) (leg e1 [(1, inv)] 0 0 (subs [var 0; var 1])) (var 0) (var 1))) = true.
Proof. vm_compute. reflexivity. Qed.

(* (CELL) entries: a point b out of a parameter A and a loop on it *)
Definition loop_sig := ctx [star; star; obs 0 1; arr (obs 0 1) (var 2) (var 2)].
Example loop_formed : checks [] ga (all_ loop_sig [] 1 1 (subs [var 0])) star = true.
Proof. vm_compute. reflexivity. Qed.
Example loop_inv_formed : checks [] ga (all_ loop_sig [(3, inv)] 1 1 (subs [var 0])) star = true.
Proof. vm_compute. reflexivity. Qed.
Example loop_lam :
  checks [] ga (lam 1 1 1 (lam_ix ga [] loop_sig [] (id_sub_n name 1) (var 0) (var 2)) (subs [var 0]))
    (arr star (var 0) (all_ loop_sig [] 1 1 (subs [var 0]))) = true.
Proof. vm_compute. reflexivity. Qed.

(* inv on an operation out of a fixed object is refused: its base part A → ⊤
   is not inv (spec 09 §9.3, "What is excluded") *)
Definition pt_sig := ctx [star; star; obs 0 1].
Example inv_from_fixed_rejected : rejected [] ga (all_ pt_sig [(2, inv)] 1 1 (subs [var 0])) star.
Proof. vm_compute. reflexivity. Qed.
Example inv_from_fixed_reason : marks_ok 1 pt_sig [(2, inv)] = false /\ declaration name_eqb 1 1 pt_sig [] = true.
Proof. vm_compute. split; reflexivity. Qed.

(* A cell into a fixed object between two parameters (not operations of the
   declaration) is not covered: covered cells into a fixed object or a based
   sort lie between operations with companions (below).
   Parameters A, f, g : A → A, a sort X, and the cell f ⇒ g into A. *)
Definition fixed_cell_sig := ctx [star; obs 0 0; obs 0 0; star; arr (obs 0 0) (var 1) (var 2)].
Example cell_into_fixed_refused : declaration name_eqb 3 3 fixed_cell_sig [] = false.
Proof. vm_compute. reflexivity. Qed.
Example cell_into_fixed_reason : declaration name_eqb 3 3 (ctx [star; obs 0 0; obs 0 0; star]) [] = true.
Proof. vm_compute. reflexivity. Qed.

(* Based sorts (spec 09 §9.3). Parameters A, B, f : A → B; a sort X over B
   (p : X → B, the entry right after X); a constructor c : A → X over f, with
   its companion c° : c;p ≅ f, marked inv. *)
Definition fam_pars := ctx [star; star; obs 0 1].
Definition fam_comp := arr (obs 0 1) (comp (var 0) (var 3) (var 5) (var 1) (var 4)) (var 2).
Definition fam_sig := ctx [star; star; obs 0 1; star; obs 3 1; obs 0 3; fam_comp].
Example fam_declared : declaration name_eqb 3 3 fam_sig [(6, inv)] = true.
Proof. vm_compute. reflexivity. Qed.
Example fam_formed : checks [] fam_pars (all_ fam_sig [(6, inv)] 3 3 (id_sub_n name 3)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example fam_leg : checks [(6, inv)] fam_sig (leg fam_sig [(6, inv)] 3 3 (id_sub_n name 7))
  (arr star (all_ fam_sig [(6, inv)] 3 3 (id_sub_n name 3)) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
Example fam_unmarked_companion : declaration name_eqb 3 3 fam_sig [] = false.
Proof. vm_compute. reflexivity. Qed.
Example fam_no_companion : declaration name_eqb 3 3 (ctx [star; star; obs 0 1; star; obs 3 1; obs 0 3]) [] = false.
Proof. vm_compute. reflexivity. Qed.
(* The base part is read off the companion, so any term over the parameters
   passes positivity; the context premise then checks that it is a map A → B.
   Here it is the object A, and formation is refused. *)
Definition fam_wrong := arr (obs 0 1) (comp (var 0) (var 3) (var 5) (var 1) (var 4)) (var 0).
Definition fam_wrong_sig := ctx [star; star; obs 0 1; star; obs 3 1; obs 0 3; fam_wrong].
Example fam_wrong_declared : declaration name_eqb 3 3 fam_wrong_sig [(6, inv)] = true.
Proof. vm_compute. reflexivity. Qed.
Example fam_wrong_rejected : rejected [] fam_pars (all_ fam_wrong_sig [(6, inv)] 3 3 (id_sub_n name 3)) star.
Proof. vm_compute. reflexivity. Qed.
(* The base part is any map over the parameters: here a second map g : A → B *)
Definition fam2_pars := ctx [star; star; obs 0 1; obs 0 1].
Definition fam2_comp := arr (obs 0 1) (comp (var 0) (var 4) (var 6) (var 1) (var 5)) (var 3).
Definition fam2_sig := ctx [star; star; obs 0 1; obs 0 1; star; obs 4 1; obs 0 4; fam2_comp].
Example fam2_formed : checks [] fam2_pars (all_ fam2_sig [(7, inv)] 4 4 (id_sub_n name 4)) star = true.
Proof. vm_compute. reflexivity. Qed.

Definition fms := [(6, inv)].
Definition fam_all := all_ fam_sig fms 3 3 (id_sub_n name 3).
(* Λ and β at the based sort: the constructor c as a map A → ∀ *)
Definition fam_lam := lam 3 3 3 (lam_ix fam_pars [] fam_sig fms (id_sub_n name 3) (var 0) (var 5)) (id_sub_n name 3).
Example fam_lam_typed : checks [] fam_pars fam_lam (arr star (var 0) fam_all) = true.
Proof. vm_compute. reflexivity. Qed.
Definition fam_beta := beta 3 3 3 (lam_ix fam_pars [] fam_sig fms (id_sub_n name 3) (var 0) (var 5)) (id_sub_n name 7).
Example fam_beta_typed : checks fms fam_sig fam_beta
  (arr (arr star (var 0) (var 3))
     (comp (var 0) fam_all fam_lam (var 3) (leg fam_sig fms 3 3 (id_sub_n name 7))) (var 5)) = true.
Proof. vm_compute. reflexivity. Qed.
Example fam_beta_inv : jinv (judge fms fam_sig fam_beta) = true.
Proof. vm_compute. reflexivity. Qed.
(* The generic model's operation at the structure map p : X → B, an entry
   into a fixed object: p_∀ : ∀ → B, with β : p_∀ ≅ π ; p, inv *)
Definition fix_ix : Data name := d_ctx fam_pars [] (d_ctx fam_sig fms (d_sub (id_sub_n name 3) d_nil)).
Definition fam_p := former (n_brep (mk_brep b_op_fix 3 3 4)) fix_ix (id_sub_n name 3).
Example fam_p_typed : checks [] fam_pars fam_p (arr star fam_all (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Definition fam_p_beta := former (n_brep (mk_brep b_op_fix_beta 3 3 4)) fix_ix (id_sub_n name 7).
Example fam_p_beta_typed : checks fms fam_sig fam_p_beta
  (arr (arr star fam_all (var 1)) fam_p (comp fam_all (var 3) (leg fam_sig fms 3 3 (id_sub_n name 7)) (var 1) (var 4))) = true.
Proof. vm_compute. reflexivity. Qed.
Example fam_p_beta_inv : jinv (judge fms fam_sig fam_p_beta) = true.
Proof. vm_compute. reflexivity. Qed.
(* At a parameter (here f, i < q) there is no such operation *)
Definition fam_c_fix := former (n_brep (mk_brep b_op_fix 3 3 2)) fix_ix (id_sub_n name 3).
Example fam_fix_at_param : rejected [] fam_pars fam_c_fix (arr star (var 0) (var 1)).
Proof. vm_compute. reflexivity. Qed.
(* An unbased sort Y and an operation from the based X into it, needing no companion *)
Definition fam_y := ctx [star; star; obs 0 1; star; obs 3 1; obs 0 3; fam_comp; star; obs 3 7].
Example fam_into_unbased : declaration name_eqb 3 3 fam_y [(6, inv)] = true.
Proof. vm_compute. reflexivity. Qed.
Example fam_into_unbased_inv : declaration name_eqb 3 3 fam_y [(6, inv); (8, inv)] = false.
Proof. vm_compute. reflexivity. Qed.
Example fam_out_of_unbased :
  declaration name_eqb 3 3 (ctx [star; star; obs 0 1; star; obs 3 1; obs 0 3; fam_comp; star; obs 7 3]) [(6, inv)] = false.
Proof. vm_compute. reflexivity. Qed.

(* An endomorphism e : X → X over g : B → B, with companion e;p ≅ p;g. Marking e
   inv needs its base part g to be inv: a premise of the formation rule. *)
Definition endo_pars := ctx [star; obs 0 0].
Definition endo_comp := arr (obs 2 0) (comp (var 2) (var 2) (var 4) (var 0) (var 3)) (comp (var 2) (var 0) (var 3) (var 0) (var 1)).
Definition endo_sig := ctx [star; obs 0 0; star; obs 2 0; obs 2 2; endo_comp].
Example endo_formed : checks [] endo_pars (all_ endo_sig [(5, inv)] 2 2 (id_sub_n name 2)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example endo_inv_formed :
  checks [(1, inv)] endo_pars (all_ endo_sig [(1, inv); (4, inv); (5, inv)] 2 2 (id_sub_n name 2)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example endo_inv_needs_base :
  rejected [] endo_pars (all_ endo_sig [(4, inv); (5, inv)] 2 2 (id_sub_n name 2)) star.
Proof. vm_compute. reflexivity. Qed.
Example endo_inv_declared : declaration name_eqb 2 2 endo_sig [(4, inv); (5, inv)] = true.
Proof. vm_compute. reflexivity. Qed.

(* 2-cells into a based sort (spec §9.3's (CELL) with r°). Parameters A, B,
   a♭, b♭ : A → B and β♭ : a♭ ⇒ b♭; a sort X over B; operations a, b : A → X
   over a♭, b♭ with their companions; a cell r : a ⇒ b and its companion
   r° : (r ▹ p) ∗ b° ≅ a° ∗ β♭, marked inv. Marking r inv needs β♭ inv
   (the spec's premise, not the stricter refusal of every inv cell). *)
Definition cfa := comp (var 0) (var 5) (var 7) (var 1) (var 6).
Definition cfb := comp (var 0) (var 5) (var 9) (var 1) (var 6).
Definition rcomp := arr (arr (obs 0 1) cfa (var 3))
  ((@comp2 name) (var 0) (var 1) cfa cfb (whisker (var 0) (var 5) (var 7) (var 9) (var 11) (var 1) (var 6)) (var 3) (var 10))
  ((@comp2 name) (var 0) (var 1) cfa (var 2) (var 8) (var 3) (var 4)).
Definition cpars := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3)].
Definition csig := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3);
  star; obs 5 1; obs 0 5; arr (obs 0 1) cfa (var 2); obs 0 5; arr (obs 0 1) cfb (var 3);
  arr (obs 0 5) (var 7) (var 9); rcomp].
Definition cms := [(8, inv); (10, inv); (12, inv)].
Example c_declared : declaration name_eqb 5 5 csig cms = true.
Proof. vm_compute. reflexivity. Qed.
Example c_formed : checks [] cpars (all_ csig cms 5 5 (id_sub_n name 5)) star = true.
Proof. vm_compute. reflexivity. Qed.
(* Without r°, the cell into X is refused *)
Example c_no_comp : declaration name_eqb 5 5 (ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3);
  star; obs 5 1; obs 0 5; arr (obs 0 1) cfa (var 2); obs 0 5; arr (obs 0 1) cfb (var 3);
  arr (obs 0 5) (var 7) (var 9)]) [(8, inv); (10, inv)] = false.
Proof. vm_compute. reflexivity. Qed.
(* r inv, with β♭ inv among the parameters *)
Example c_inv_formed : checks [(4, inv)] cpars (all_ csig ((4, inv) :: (11, inv) :: cms) 5 5 (id_sub_n name 5)) star = true.
Proof. vm_compute. reflexivity. Qed.
(* r inv over a β♭ that is not inv: refused *)
Example c_inv_needs_base : rejected [] cpars (all_ csig ((11, inv) :: cms) 5 5 (id_sub_n name 5)) star.
Proof. vm_compute. reflexivity. Qed.
(* A companion whose base part mentions its own entry r: refused *)
Example c_comp_own_entry : declaration name_eqb 5 5 (ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3);
  star; obs 5 1; obs 0 5; arr (obs 0 1) cfa (var 2); obs 0 5; arr (obs 0 1) cfb (var 3);
  arr (obs 0 5) (var 7) (var 9);
  arr (arr (obs 0 1) cfa (var 3))
    ((@comp2 name) (var 0) (var 1) cfa cfb (whisker (var 0) (var 5) (var 7) (var 9) (var 11) (var 1) (var 6)) (var 3) (var 10))
    ((@comp2 name) (var 0) (var 1) cfa (var 2) (var 8) (var 3) (var 11))]) cms = false.
Proof. vm_compute. reflexivity. Qed.
(* A mark on the based sort itself: refused *)
Example c_mark_on_based_sort : marks_ok 5 csig ((5, inv) :: cms) = false.
Proof. vm_compute. reflexivity. Qed.
(* The generic model's constructor at r (BrepDerived.cell_ctor): Λ on cells
   between the operations at a and b, unchanged for a based target; inv when
   r is, with β♭ inv *)
Definition c_ctor := BrepDerived.cell_ctor n_des n_brep cpars [] 5 (id_sub_n name 5) csig cms 11.
Definition c_ix : Data name := d_ctx cpars [] (d_ctx csig cms (d_sub (id_sub_n name 5) d_nil)).
Definition c_op d := former (n_brep (mk_brep b_op 5 5 d)) c_ix (id_sub_n name 5).
Definition c_all := all_ csig cms 5 5 (id_sub_n name 5).
Example c_ctor_typed : match c_ctor with
  | Some t => checks [] cpars t (arr (arr star (var 0) c_all) (c_op 7) (c_op 9))
  | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Example c_ctor_inv : match BrepDerived.cell_ctor n_des n_brep cpars [(4, inv)] 5 (id_sub_n name 5) csig ((4, inv) :: (11, inv) :: cms) 11 with
  | Some t => jinv (judge [(4, inv)] cpars t) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
(* The same into a fixed object A (T(!) is the identity): parameters C, A,
   a♭, b♭ : C → A, β♭; operations a, b : C → A with a° : a ≅ a♭, b° : b ≅ b♭;
   r : a ⇒ b with r° : r ∗ b° ≅ a° ∗ β♭. (X is an unused sort.) *)
Definition xcomp := arr (arr (obs 0 1) (var 6) (var 3))
  ((@comp2 name) (var 0) (var 1) (var 6) (var 8) (var 10) (var 3) (var 9))
  ((@comp2 name) (var 0) (var 1) (var 6) (var 2) (var 7) (var 3) (var 4)).
Definition xsig := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3);
  star; obs 0 1; arr (obs 0 1) (var 6) (var 2); obs 0 1; arr (obs 0 1) (var 8) (var 3);
  arr (obs 0 1) (var 6) (var 8); xcomp].
Example x_formed : checks [] cpars (all_ xsig [(7, inv); (9, inv); (11, inv)] 5 5 (id_sub_n name 5)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example x_inv_formed :
  checks [(4, inv)] cpars (all_ xsig [(4, inv); (7, inv); (9, inv); (10, inv); (11, inv)] 5 5 (id_sub_n name 5)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example x_inv_needs_base : rejected [] cpars (all_ xsig [(7, inv); (9, inv); (10, inv); (11, inv)] 5 5 (id_sub_n name 5)) star.
Proof. vm_compute. reflexivity. Qed.
(* Out of a based sort: a cell between operations X → A, X a sort over C
   (p : X → C). Parameters C, A, a♭, b♭ : C → A, β♭ : a♭ ⇒ b♭; operations
   a, b : X → A with a° : a ≅ p ; a♭ and b° : b ≅ p ; b♭; r : a ⇒ b with
   r° : r ∗ b° ≅ a° ∗ (p ◃ β♭). *)
Definition bpa := comp (var 5) (var 0) (var 6) (var 1) (var 2).
Definition bpb := comp (var 5) (var 0) (var 6) (var 1) (var 3).
Definition bcomp (be : Tm name) := arr (arr (obs 5 1) (var 7) bpb)
  ((@comp2 name) (var 5) (var 1) (var 7) (var 9) (var 11) bpb (var 10))
  ((@comp2 name) (var 5) (var 1) (var 7) bpa (var 8) bpb be).
Definition bwhisk := (@lwhisker name) (var 5) (var 0) (var 6) (var 1) (var 2) (var 3) (var 4).
Definition bsig_with (be : Tm name) := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3);
  star; obs 5 0; obs 5 1; arr (obs 5 1) (var 7) bpa; obs 5 1; arr (obs 5 1) (var 9) bpb;
  arr (obs 5 1) (var 7) (var 9); bcomp be].
Definition bsig := bsig_with bwhisk.
Definition bms := [(8, inv); (10, inv); (12, inv)].
Example b_declared : declaration name_eqb 5 5 bsig bms = true.
Proof. vm_compute. reflexivity. Qed.
Example b_formed : checks [] cpars (all_ bsig bms 5 5 (id_sub_n name 5)) star = true.
Proof. vm_compute. reflexivity. Qed.
(* r inv, with β♭ inv: its premise is a cell of C → A *)
Example b_inv_formed : checks [(4, inv)] cpars (all_ bsig ((4, inv) :: (11, inv) :: bms) 5 5 (id_sub_n name 5)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example b_inv_needs_base : rejected [] cpars (all_ bsig ((11, inv) :: bms) 5 5 (id_sub_n name 5)) star.
Proof. vm_compute. reflexivity. Qed.
(* β♭ itself in place of p ◃ β♭ is ill-typed (a cell of C → A, not X → A):
   refused by positivity *)
Example b_unwhiskered : declaration name_eqb 5 5 (bsig_with (var 4)) bms = false.
Proof. vm_compute. reflexivity. Qed.
(* Out of a based sort into a based sort: X over C, Y over A (q : Y → A),
   a, b : X → Y with a° : a ; q ≅ p ; a♭, b° likewise, r : a ⇒ b with
   r° : (r ▹ q) ∗ b° ≅ a° ∗ (p ◃ β♭) *)
Definition yfa := comp (var 5) (var 7) (var 9) (var 1) (var 8).
Definition yfb := comp (var 5) (var 7) (var 11) (var 1) (var 8).
Definition ycomp := arr (arr (obs 5 1) yfa bpb)
  ((@comp2 name) (var 5) (var 1) yfa yfb (whisker (var 5) (var 7) (var 9) (var 11) (var 13) (var 1) (var 8)) bpb (var 12))
  ((@comp2 name) (var 5) (var 1) yfa bpa (var 10) bpb bwhisk).
Definition ysig := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3);
  star; obs 5 0; star; obs 7 1; obs 5 7; arr (obs 5 1) yfa bpa; obs 5 7; arr (obs 5 1) yfb bpb;
  arr (obs 5 7) (var 9) (var 11); ycomp].
Definition yms := [(10, inv); (12, inv); (14, inv)].
Example y_declared : declaration name_eqb 5 5 ysig yms = true.
Proof. vm_compute. reflexivity. Qed.
Example y_formed : checks [] cpars (all_ ysig yms 5 5 (id_sub_n name 5)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example y_inv_formed : checks [(4, inv)] cpars (all_ ysig ((4, inv) :: (13, inv) :: yms) 5 5 (id_sub_n name 5)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example y_inv_needs_base : rejected [] cpars (all_ ysig ((13, inv) :: yms) 5 5 (id_sub_n name 5)) star.
Proof. vm_compute. reflexivity. Qed.
(* The generic model's constructor at r out of the based sort X
   (BrepDerived.cell_ctor, r whiskered by the leg at X): typed, and inv when r
   and β♭ are. At bsig's cell into the fixed object A it gives nothing
   (b_c_ctor_none): cell_data needs a sort target. *)
Definition y_ix : Data name := d_ctx cpars [] (d_ctx ysig yms (d_sub (id_sub_n name 5) d_nil)).
Definition y_op d := former (n_brep (mk_brep b_op 5 5 d)) y_ix (id_sub_n name 5).
Example y_ctor_typed : match BrepDerived.cell_ctor n_des n_brep cpars [] 5 (id_sub_n name 5) ysig yms 13 with
  | Some t => checks [] cpars t
      (arr (arr star (all_ ysig yms 5 5 (id_sub_n name 5)) (all_ ysig yms 5 7 (id_sub_n name 5))) (y_op 9) (y_op 11))
  | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Example y_ctor_inv : match BrepDerived.cell_ctor n_des n_brep cpars [(4, inv)] 5 (id_sub_n name 5) ysig ((4, inv) :: (13, inv) :: yms) 13 with
  | Some t => jinv (judge [(4, inv)] cpars t) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Example b_c_ctor_none : BrepDerived.cell_ctor n_des n_brep cpars [] 5 (id_sub_n name 5) bsig bms 11 = None.
Proof. vm_compute. reflexivity. Qed.

(* The same declarations in the kernel itself (Kernel/Names.v), decided with
   the fuel computed from the term. *)
Module InKernel.
Import Kernel.Multimap Kernel.Names.
Definition kctx (As : list (Ty kernel_name)) := fold_left (@extend kernel_name) As empty.
Definition kobs x y : Ty kernel_name := arr star (var x) (var y).
Definition knat := kctx [star; star; kobs 0 1; kobs 1 1].
Definition kN a := forall_at brep knat [] 1 1 (Brep.subs (K:=kernel_name) [a]).
Definition kzero a := former (brep (mk_brep b_lam 1 1 1))
  (d_ctx (kctx [star]) [] (d_ctx knat [] (d_sub (id_sub_n kernel_name 1) (d_tm (var 0) (d_tm (var 2) d_nil)))))
  (Brep.subs (K:=kernel_name) [a]).
Definition kchecks G t A := infer_term (kernel_fuel G t) no_definitions [] G t = Some A.
Example kernel_nat : kchecks (kctx [star]) (kN (var 0)) star.
Proof. vm_compute. reflexivity. Qed.
Example kernel_zero : kchecks (kctx [star]) (kzero (var 0)) (arr star (var 0) (kN (var 0))).
Proof. vm_compute. reflexivity. Qed.
Example kernel_zero_fuel : kernel_fuel (kctx [star]) (kzero (var 0)) = 2.
Proof. vm_compute. reflexivity. Qed.
Example kernel_zero_typed : kernel_typed no_definitions [] (kctx [star]) (kzero (var 0)) (arr star (var 0) (kN (var 0))).
Proof. apply (snd (kernel_typed_decided _ _ _ _ _)). vm_compute. reflexivity. Qed.

(* μ(X, m : ⟪U, V⟫ → X): an operation out of the list former, a sort-free
   source, so the declaration is in the present fragment *)
Definition pair (u v : Tm kernel_name) := former (multimap (mm_list 0)) d_nil (Brep.subs (K:=kernel_name) [u; v]).
Definition tensor_sig := kctx [star; star; star; arr star (pair (var 0) (var 1)) (var 2)].
Definition kT u v := forall_at brep tensor_sig [] 2 2 (Brep.subs (K:=kernel_name) [u; v]).
Definition kuv := kctx [star; star].
Example kernel_tensor : kchecks kuv (kT (var 0) (var 1)) star.
Proof. vm_compute. reflexivity. Qed.
Definition kin := former (brep (mk_brep b_lam 2 2 2))
  (d_ctx kuv [] (d_ctx tensor_sig [] (d_sub (id_sub_n kernel_name 2) (d_tm (pair (var 0) (var 1)) (d_tm (var 3) d_nil)))))
  (id_sub_n kernel_name 2).
Example kernel_tensor_in : kchecks kuv kin (arr star (pair (var 0) (var 1)) (kT (var 0) (var 1))).
Proof. vm_compute. reflexivity. Qed.

(* The generic model's constructor at a cell entry, as a derived term: the
   loop l : b ⇒ b of μ(X, b : A → X, l : b ⇒ b) at the generic model is Λ on
   cells of β_b ; l ; β_b⁻¹ between the generic b and itself. *)
Definition ksubs := Brep.subs (K:=kernel_name).
Definition kloop := kctx [star; star; arr star (var 0) (var 1); arr (arr star (var 0) (var 1)) (var 2) (var 2)].
Definition kA := kctx [star].
Definition op_ix ms := d_ctx kA [] (d_ctx kloop ms (d_sub (id_sub_n kernel_name 1) d_nil)).
Definition kU ms := forall_at brep kloop ms 1 1 (id_sub_n kernel_name 1).
Definition kb ms := former (brep (mk_brep b_op 1 1 2)) (op_ix ms) (id_sub_n kernel_name 1).
Definition kleg ms := leg_at brep kloop ms 1 1 (model kA 1 (id_sub_n kernel_name 1) kloop).
Definition kf0 ms := Brep.comp (var 0) (kU ms) (kb ms) (var 1) (kleg ms).
Definition kbeta ms := former (brep (mk_brep b_op_beta 1 1 2)) (op_ix ms) (id_sub_n kernel_name 4).
Definition kbeta_inv ms := apply_des primitive {| des_operation := left_inverse; des_dimension := 1 |}
  (ksubs [var 0; var 1; kf0 ms; var 2; kbeta ms]).
Definition kbody ms := composition 1 (ksubs [var 0; var 1]) (kf0 ms) (var 2)
  (composition 1 (ksubs [var 0; var 1]) (kf0 ms) (var 2) (kbeta ms) (var 2) (var 3)) (kf0 ms) (kbeta_inv ms).
Definition kloop_ctor ms := former (brep (mk_brep b_lam_cell 1 1 1))
  (d_ctx kA [] (d_ctx kloop ms (d_sub (id_sub_n kernel_name 1)
     (d_tm (var 0) (d_tm (kb ms) (d_tm (kb ms) (d_tm (kbody ms) d_nil)))))))
  (id_sub_n kernel_name 1).
Example kernel_loop_body : kchecks (instantiate kA 1 (id_sub_n kernel_name 1) kloop) (kbody [])
  (arr (arr star (var 0) (var 1)) (kf0 []) (kf0 [])).
Proof. vm_compute. reflexivity. Qed.
Example kernel_loop_ctor : kchecks kA (kloop_ctor []) (arr (arr star (var 0) (kU [])) (kb []) (kb [])).
Proof. vm_compute. reflexivity. Qed.
Example kernel_loop_ctor_not_inv : jinv (judge_term no_definitions [] kA (kloop_ctor [])) = false.
Proof. vm_compute. reflexivity. Qed.
Example kernel_loop_ctor_inv_typed : kchecks kA (kloop_ctor [(3, inv)])
  (arr (arr star (var 0) (kU [(3, inv)])) (kb [(3, inv)]) (kb [(3, inv)])).
Proof. vm_compute. reflexivity. Qed.
Example kernel_loop_ctor_inv : jinv (judge_term no_definitions [] kA (kloop_ctor [(3, inv)])) = true.
Proof. vm_compute. reflexivity. Qed.
Example kernel_loop_ctor_derived ms :
  BrepDerived.cell_ctor primitive brep kA [] 1 (id_sub_n kernel_name 1) kloop ms 3 = Some (kloop_ctor ms).
Proof. reflexivity. Qed.
(* A loop between two different points a, b : A → X *)
Definition kpath := kctx [star; star; arr star (var 0) (var 1); arr star (var 0) (var 1);
  arr (arr star (var 0) (var 1)) (var 2) (var 3)].
Example kernel_path_ctor : match BrepDerived.cell_ctor primitive brep kA [] 1 (id_sub_n kernel_name 1) kpath [] 4 with
  | Some t => kchecks kA t (arr (arr star (var 0) (forall_at brep kpath [] 1 1 (id_sub_n kernel_name 1)))
      (former (brep (mk_brep b_op 1 1 2)) (BrepDerived.op_ix kA [] kpath [] (id_sub_n kernel_name 1)) (id_sub_n kernel_name 1))
      (former (brep (mk_brep b_op 1 1 3)) (BrepDerived.op_ix kA [] kpath [] (id_sub_n kernel_name 1)) (id_sub_n kernel_name 1)))
  | None => False end.
Proof. vm_compute. reflexivity. Qed.
(* A cell r : s ⇒ t between operations s, t : X → X out of the sort *)
Definition ksort_cell := kctx [star; star; arr star (var 0) (var 1); arr star (var 1) (var 1);
  arr star (var 1) (var 1); arr (arr star (var 1) (var 1)) (var 3) (var 4)].
Definition ksU := forall_at brep ksort_cell [] 1 1 (id_sub_n kernel_name 1).
Definition ksop x := former (brep (mk_brep b_op 1 1 x)) (BrepDerived.op_ix kA [] ksort_cell [] (id_sub_n kernel_name 1)) (id_sub_n kernel_name 1).
Example sort_source_cell_ctor : match BrepDerived.cell_ctor primitive brep kA [] 1 (id_sub_n kernel_name 1) ksort_cell [] 5 with
  | Some t => kchecks kA t (arr (arr star ksU ksU) (ksop 3) (ksop 4))
  | None => False end.
Proof. vm_compute. reflexivity. Qed.
(* The constructor at a cell entry of any level (BrepDerived.cell_ctor_any).
   A 3-cell e : d ⇛ d' between two loops d, d' on b, by Λ on cells at level 2 *)
Definition k3 := kctx [star; star; arr star (var 0) (var 1); arr (arr star (var 0) (var 1)) (var 2) (var 2);
  arr (arr star (var 0) (var 1)) (var 2) (var 2);
  arr (arr (arr star (var 0) (var 1)) (var 2) (var 2)) (var 3) (var 4)].
Definition k3_cell ms d := BrepDerived.cell_ctor primitive brep kA [] 1 (id_sub_n kernel_name 1) k3 ms d.
Definition k3_op := former (brep (mk_brep b_op 1 1 2)) (BrepDerived.op_ix kA [] k3 [] (id_sub_n kernel_name 1))
  (id_sub_n kernel_name 1).
Definition k3U := arr star (var 0) (forall_at brep k3 [] 1 1 (id_sub_n kernel_name 1)).
Example kernel_3cell_ctor :
  match BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) k3 [] 5, k3_cell [] 3, k3_cell [] 4 with
  | Some t, Some l3, Some l4 => kchecks kA t (arr (arr k3U k3_op k3_op) l3 l4)
  | _, _, _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example kernel_3cell_inv : forall ms, ms = [(5, inv)] \/ ms = [] ->
  match BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) k3 ms 5 with
  | Some t => (exists A, kchecks kA t A) /\
              jinv (judge_term no_definitions [] kA t) = match ms with [] => false | _ => true end
  | None => False end.
Proof. intros ms [-> | ->]; vm_compute; (split; [eexists; reflexivity|reflexivity]). Qed.
(* At a sort source: e : r ⇛ r' between cells r, r' : s ⇒ t, s, t : X → X,
   whiskered by the leg *)
Definition ks3 := kctx [star; star; arr star (var 0) (var 1); arr star (var 1) (var 1);
  arr star (var 1) (var 1); arr (arr star (var 1) (var 1)) (var 3) (var 4);
  arr (arr star (var 1) (var 1)) (var 3) (var 4);
  arr (arr (arr star (var 1) (var 1)) (var 3) (var 4)) (var 5) (var 6)].
Definition ks3U := forall_at brep ks3 [] 1 1 (id_sub_n kernel_name 1).
Example sort_source_3cell_ctor :
  match BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) ks3 [] 7,
        BrepDerived.cell_ctor primitive brep kA [] 1 (id_sub_n kernel_name 1) ks3 [] 5,
        BrepDerived.cell_ctor primitive brep kA [] 1 (id_sub_n kernel_name 1) ks3 [] 6 with
  | Some t, Some l5, Some l6 => kchecks kA t (arr (arr (arr star ks3U ks3U)
      (former (brep (mk_brep b_op 1 1 3)) (BrepDerived.op_ix kA [] ks3 [] (id_sub_n kernel_name 1)) (id_sub_n kernel_name 1))
      (former (brep (mk_brep b_op 1 1 4)) (BrepDerived.op_ix kA [] ks3 [] (id_sub_n kernel_name 1)) (id_sub_n kernel_name 1)))
      l5 l6)
  | _, _, _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example sort_source_3cell_inv : forall ms, ms = [(7, inv)] \/ ms = [] ->
  match BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) ks3 ms 7 with
  | Some t => (exists A, kchecks kA t A) /\
              jinv (judge_term no_definitions [] kA t) = match ms with [] => false | _ => true end
  | None => False end.
Proof. intros ms [-> | ->]; vm_compute; (split; [eexists; reflexivity|reflexivity]). Qed.
(* At level 1 it is the 2-cell constructor *)
Example any_level1 : BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) kpath [] 4 =
  BrepDerived.cell_ctor primitive brep kA [] 1 (id_sub_n kernel_name 1) kpath [] 4.
Proof. vm_compute. reflexivity. Qed.
Example any_level1_sort : BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) ksort_cell [] 5 =
  BrepDerived.cell_ctor primitive brep kA [] 1 (id_sub_n kernel_name 1) ksort_cell [] 5.
Proof. vm_compute. reflexivity. Qed.
(* Levels 3 and 4: a tower a, d, d' : a ⇒ a, e, e' : d ⇛ d', z, z' : e ⇛ e', y : z ⇛ z' *)
Definition A1 : Ty kernel_name := arr star (var 0) (var 1).
Definition A2 : Ty kernel_name := arr A1 (var 2) (var 2).
Definition A3 : Ty kernel_name := arr A2 (var 3) (var 4).
Definition A4 : Ty kernel_name := arr A3 (var 5) (var 6).
Definition k5 := kctx [star; star; A1; A2; A2; A3; A3; A4; A4; arr A4 (var 7) (var 8)].
Definition any5 ms x := BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) k5 ms x.
Definition k5op := former (brep (mk_brep b_op 1 1 2)) (BrepDerived.op_ix kA [] k5 [] (id_sub_n kernel_name 1))
  (id_sub_n kernel_name 1).
Example kernel_level3_ctor : match any5 [] 7, any5 [] 5, any5 [] 6, any5 [] 3, any5 [] 4 with
  | Some t, Some e, Some e', Some d, Some d' =>
      kchecks kA t (arr (arr (arr (arr star (var 0) (forall_at brep k5 [] 1 1 (id_sub_n kernel_name 1)))
        k5op k5op) d d') e e')
  | _, _, _, _, _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example kernel_level4_ctor : match any5 [] 9, any5 [] 7, any5 [] 8, any5 [] 5, any5 [] 6, any5 [] 3, any5 [] 4 with
  | Some t, Some z, Some z', Some e, Some e', Some d, Some d' =>
      kchecks kA t (arr (arr (arr (arr (arr star (var 0) (forall_at brep k5 [] 1 1 (id_sub_n kernel_name 1)))
        k5op k5op) d d') e e') z z')
  | _, _, _, _, _, _, _ => False end.
Proof. vm_compute. reflexivity. Qed.
(* Level 3 at a sort source, inv exactly when the entry is marked (only the
   boundary z ⇛ z' of the type is pinned here) *)
Definition S1 : Ty kernel_name := arr star (var 1) (var 1).
Definition S2 : Ty kernel_name := arr S1 (var 3) (var 4).
Definition S3 : Ty kernel_name := arr S2 (var 5) (var 6).
Definition ks5 := kctx [star; star; arr star (var 0) (var 1); S1; S1; S2; S2; S3; S3; arr S3 (var 7) (var 8)].
Example sort_source_level3_ctor : forall ms, ms = [(9, inv)] \/ ms = [] ->
  match BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) ks5 ms 9,
        BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) ks5 ms 7,
        BrepDerived.cell_ctor_any primitive brep kA [] 1 (id_sub_n kernel_name 1) ks5 ms 8 with
  | Some t, Some z, Some z' => (exists B, kchecks kA t (arr B z z')) /\
      jinv (judge_term no_definitions [] kA t) = match ms with [] => false | _ => true end
  | _, _, _ => False end.
Proof. intros ms [-> | ->]; vm_compute; (split; [eexists; reflexivity|reflexivity]). Qed.
(* A sort based over B, with a constructor over f : A → B and its inv companion *)
Definition kfam_pars := kctx [star; star; kobs 0 1].
Definition kfam_sig := kctx [star; star; kobs 0 1; star; kobs 3 1; kobs 0 3;
  arr (kobs 0 1) (Brep.comp (K:=kernel_name) (var 0) (var 3) (var 5) (var 1) (var 4)) (var 2)].
Definition kfam := forall_at brep kfam_sig [(6, inv)] 3 3 (id_sub_n kernel_name 3).
Example kernel_family : kchecks kfam_pars kfam star.
Proof. vm_compute. reflexivity. Qed.
Example kernel_family_unmarked : kchecks kfam_pars (forall_at brep kfam_sig [] 3 3 (id_sub_n kernel_name 3)) star -> False.
Proof. vm_compute. discriminate. Qed.
End InKernel.
