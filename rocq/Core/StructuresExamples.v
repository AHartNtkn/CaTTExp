(* Examples for Core/Structures.v: the first and the last structure, with
   naturality, beside the coherence rule for ≡, in the kernel's table. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractInduction Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Kernel.
Import ListNotations.

(* The kernel's table, with no definitions *)
Abbreviation name := (head Empty_set).
Abbreviation n_cell := rule.
Abbreviation n_st := structure.
Definition T : table name := bare_kernel.
Local Abbreviation rows := (term_rows name T).
Definition checks (G : Ctx name) t A := Typing.checks name T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx name T G * ok_tm name T G t A.
Proof. apply checks_sound. Qed.
Lemma no_row G k ix s A : rows k ix = None -> ok_tm name T G (former k ix s) A -> False.
Proof. intros none d. inversion d. cbn in *. congruence. Qed.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Abbreviation comp := (@comp name).
Abbreviation subs := (@subs name).
Definition ar (x y : nat) : Ty name := arr star (var x) (var y).
Definition hd k first q i E s : Tm name := former (n_st (mk_st k first q i)) (d_ctx E [] d_nil) s.
Definition one (a : Tm name) : Tm name := unit_ star a.

(* The first structure of (X, z : P → X, s : X → X) over a parameter P: P ⊗ ℕ, which is ℕ at P = ⊤ *)
Definition Enat := ctx [star; star; ar 0 1; ar 1 1].
Definition P1 := ctx [star].
Definition U := hd s_form true 1 1 Enat (ids 1).
Definition zero := hd s_gen true 1 2 Enat (ids 1).
Definition succ := hd s_gen true 1 3 Enat (ids 1).
Example nat_formed : checks P1 U star = true.
Proof. vm_compute. reflexivity. Qed.
Example zero_typed : checks P1 zero (arr star (var 0) U) = true.
Proof. vm_compute. reflexivity. Qed.
Example succ_typed : checks P1 succ (arr star U U) = true.
Proof. vm_compute. reflexivity. Qed.
(* The lift at a model (P, X, z, s), and its cells: zero ; [σ] ≡ z and succ ; [σ] ≡ [σ] ; s *)
Definition lift := hd s_lift true 1 1 Enat (ids 4).
Example lift_typed : checks Enat lift (arr star U (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Example lift_zero : checks Enat (hd s_lift_cell true 1 2 Enat (ids 4))
  (eqv (arr star (var 0) (var 1)) (comp (var 0) U zero (var 1) lift) (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example lift_succ : checks Enat (hd s_lift_cell true 1 3 Enat (ids 4))
  (eqv (arr star U (var 1)) (comp U U succ (var 1) lift) (comp U (var 1) lift (var 1) (var 3))) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit): the lift at the universal structure is the identity *)
Definition gens := subs [var 0; U; zero; succ].
Example unit_typed : checks P1 (hd s_unit true 1 1 Enat (ids 1))
  (eqv (arr star U U) (hd s_lift true 1 1 Enat gens) (one U)) = true.
Proof. vm_compute. reflexivity. Qed.

(* The second form of the coherence rule at a type with terms of a structure in it:
   over y : P → U and c : zero ≡ y, the cell zero ; succ ≡ y ; succ, by induction
   on c from refl. An arrow c : zero ⇒ y does not do. *)
Definition over (c : Ty name -> Tm name -> Tm name -> Ty name) := ctx [star; arr star (var 0) U; c (arr star (var 0) U) zero (var 1)].
Definition after t := comp (var 0) U t U succ.
Definition moved := eqv (arr star (var 0) U) (after zero) (after (var 1)).
Definition whisker := ind n_cell P1 (arr star (var 0) U) zero moved false (subs [var 0; var 1; var 2; refl_ n_cell (arr star (var 0) U) (after zero)]).
Example whisker_typed : checks (over eqv) whisker moved = true.
Proof. vm_compute. reflexivity. Qed.
Example whisker_arrow : checks (over arr) (var 1) (arr star (var 0) U) && negb (checks (over arr) whisker moved) = true.
Proof. vm_compute. reflexivity. Qed.

(* (nat) at Σ = (X, z : P → X, s : X → X) with c := s, the case c := s of the
   determination lemma, with z beside it. Context: P, X, z, s, then τ = (X', z', s'), then
   h_X : X → X', h_z : z ; h_X ≡ z', h_s : s ; h_X ≡ h_X ; s'. *)
Definition Nctx := ctx [star; star; ar 0 1; ar 1 1; star; ar 0 4; ar 4 4; ar 1 4;
  eqv (ar 0 4) (comp (var 0) (var 1) (var 2) (var 4) (var 7)) (var 5);
  eqv (ar 1 4) (comp (var 1) (var 1) (var 3) (var 4) (var 7)) (comp (var 1) (var 4) (var 7) (var 4) (var 6))].
Definition nat_ix c := d_ctx Enat [] (d_tm (var 1) (d_tm (var 1) (d_tm c d_nil))).
Definition nat_s := former (n_st (mk_st s_nat true 1 0)) (nat_ix (var 3)) (ids 10).
Example nat_s_typed : checks Nctx nat_s
  (eqv (ar 1 4) (comp (var 1) (var 1) (var 3) (var 4) (var 7)) (comp (var 1) (var 4) (var 7) (var 4) (var 6))) = true.
Proof. vm_compute. reflexivity. Qed.
(* (nat) at a composite c := s ; s, which is not an entry *)
Definition ss := comp (var 1) (var 1) (var 3) (var 1) (var 3).
Definition ss' := comp (var 4) (var 4) (var 6) (var 4) (var 6).
Example nat_ss_typed : checks Nctx (former (n_st (mk_st s_nat true 1 0)) (nat_ix ss) (ids 10))
  (eqv (ar 1 4) (comp (var 1) (var 1) ss (var 4) (var 7)) (comp (var 1) (var 4) (var 7) (var 4) ss')) = true.
Proof. vm_compute. reflexivity. Qed.
(* (nat-β) at c := s: nat_s at the identity morphism is the coherence s ; 1 ≡ 1 ; s *)
Definition id_args := subs [var 0; var 1; var 2; var 3; var 1; var 2; var 3; one (var 1);
  coh_ n_cell (ctx [star; star; ar 0 1]) (eqv (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (one (var 1))) (var 2))
    (subs [var 0; var 1; var 2]);
  coh_ n_cell (ctx [star; star; ar 0 1])
    (eqv (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (one (var 1))) (comp (var 0) (var 0) (one (var 0)) (var 1) (var 2)))
    (subs [var 1; var 1; var 3])].
Example nat_beta_typed : checks Enat (former (n_st (mk_st s_nat_beta true 1 0)) (nat_ix (var 3)) (ids 4))
  (eqv (eqv (ar 1 1) (comp (var 1) (var 1) (var 3) (var 1) (one (var 1))) (comp (var 1) (var 1) (one (var 1)) (var 1) (var 3)))
     (former (n_st (mk_st s_nat true 1 0)) (nat_ix (var 3)) id_args)
     (coh_ n_cell (ctx [star; star; ar 0 1])
        (eqv (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (one (var 1))) (comp (var 0) (var 0) (one (var 0)) (var 1) (var 2)))
        (subs [var 1; var 1; var 3]))) = true.
Proof. vm_compute. reflexivity. Qed.

(* A × B, the last structure of (X, p : X → A, p' : X → B) over parameters A, B *)
Definition Eprod := ctx [star; star; star; ar 2 0; ar 2 1].
Definition AB := ctx [star; star].
Definition Pr := hd s_form false 2 2 Eprod (ids 2).
Definition fst_ := hd s_gen false 2 3 Eprod (ids 2).
Definition pair := hd s_lift false 2 2 Eprod (ids 5).
Example prod_formed : checks AB Pr star = true.
Proof. vm_compute. reflexivity. Qed.
Example fst_typed : checks AB fst_ (arr star Pr (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example pair_typed : checks Eprod pair (arr star (var 2) Pr) = true.
Proof. vm_compute. reflexivity. Qed.
(* p ≡ ⟨p, p'⟩ ; fst *)
Example pair_fst : checks Eprod (hd s_lift_cell false 2 3 Eprod (ids 5))
  (eqv (arr star (var 2) (var 0)) (var 3) (comp (var 2) Pr pair (var 0) fst_)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refusals. The last direction asks for sorts as sources: (X, z : P → X) has no last structure here. *)
Example no_last_from_constant : rows (n_st (mk_st s_form false 1 1)) (d_ctx (ctx [star; star; ar 0 1]) [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Lemma no_last_term G s A : ok_tm name T G (hd s_form false 1 1 (ctx [star; star; ar 0 1]) s) A -> False.
Proof. apply no_row. exact no_last_from_constant. Qed.
(* (form) is at sorts only, and (gen) at operations only *)
Example form_not_at_op : rows (n_st (mk_st s_form true 1 2)) (d_ctx Enat [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example gen_not_at_sort : rows (n_st (mk_st s_gen true 1 1)) (d_ctx Enat [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* (nat) needs c to have the type it is stated at *)
Example nat_wrong_type : checks Nctx (former (n_st (mk_st s_nat true 1 0)) (nat_ix (var 2)) (ids 10))
  (eqv (ar 1 4) (comp (var 1) (var 1) (var 2) (var 4) (var 7)) (comp (var 1) (var 4) (var 7) (var 4) (var 6))) = false.
Proof. vm_compute. reflexivity. Qed.

(* The conditions of notes/reviews/sheet-section-6-draft-check-2026-12-23.md §1.
   First, with a target over Γ: (X, z : P → X, p : X → A) has no first
   structure without its base, so it is refused without one (with one, see based_formed). *)
Definition Ebase := ctx [star; star; star; ar 0 2; ar 2 1].
Example no_first_without_base : rows (n_st (mk_st s_form true 2 2)) (d_ctx Ebase [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_first_gen_without_base : rows (n_st (mk_st s_gen true 2 4)) (d_ctx Ebase [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* Covariance is a grammar: a source that is any other term in a carrier, here
   U at the parameter X, is refused in both directions (and by (nat)). *)
Definition Egram := ctx [star; star; arr star (hd s_form true 1 1 Enat (subs [var 1])) (var 1)].
Example no_first_outside_grammar : rows (n_st (mk_st s_form true 1 1)) (d_ctx Egram [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_last_outside_grammar : rows (n_st (mk_st s_form false 1 1)) (d_ctx Egram [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_nat_outside_grammar : rows (n_st (mk_st s_nat true 1 0))
  (d_ctx Egram [] (d_tm (var 1) (d_tm (var 1) (d_tm (unit_ star (var 1)) d_nil)))) = None.
Proof. vm_compute. reflexivity. Qed.
(* Last, with several sources: the fragment has operations with one source only,
   so (X, m : (X, X ▸ A)) cannot be written here; it waits for multimap entries. *)

(* (nat) is for every signature of the fragment, with no first or last
   structure: (X, p : X → A) is not first, and nat_p is typed. *)
Definition Ep := ctx [star; star; ar 1 0].
Definition Pctx := ctx [star; star; ar 1 0; star; ar 3 0; ar 1 3;
  eqv (ar 1 0) (var 2) (comp (var 1) (var 3) (var 5) (var 0) (var 4))].
Example nat_p_typed : checks Pctx (former (n_st (mk_st s_nat true 1 0)) (d_ctx Ep [] (d_tm (var 1) (d_tm (var 0) (d_tm (var 2) d_nil)))) (ids 7))
  (eqv (ar 1 0) (var 2) (comp (var 1) (var 3) (var 5) (var 0) (var 4))) = true.
Proof. vm_compute. reflexivity. Qed.
Example no_first_p : rows (n_st (mk_st s_form true 1 1)) (d_ctx Ep [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* (nat) has one name: the flag is `first` *)
Example nat_one_name : rows (n_st (mk_st s_nat false 1 0)) (nat_ix (var 3)) = None.
Proof. vm_compute. reflexivity. Qed.
(* The sides of the lift cell are ordered: zero ; [σ] ≡ z, not z ≡ zero ; [σ] *)
Example lift_cell_sides_ordered : checks Enat (hd s_lift_cell true 1 2 Enat (ids 4))
  (eqv (arr star (var 0) (var 1)) (var 2) (comp (var 0) U zero (var 1) lift)) = false.
Proof. vm_compute. reflexivity. Qed.

(* Cell entries. First: the interval over P, (X, a b : P → X, r : a ⇒ b), which is P ⊗ ⟦D¹⟧. *)
Definition Er := ctx [star; star; ar 0 1; ar 0 1; arr (ar 0 1) (var 2) (var 3)].
Definition Ui := hd s_form true 1 1 Er (ids 1).
Definition ua := hd s_gen true 1 2 Er (ids 1).
Definition ub := hd s_gen true 1 3 Er (ids 1).
Definition ur := hd s_gen true 1 4 Er (ids 1).
Example interval_formed : checks P1 Ui star = true.
Proof. vm_compute. reflexivity. Qed.
Example interval_cell_typed : checks P1 ur (arr (arr star (var 0) Ui) ua ub) = true.
Proof. vm_compute. reflexivity. Qed.
(* The lift cell at r: mv(υ_r ▹ [σ]; [σ]_a, [σ]_b) ≡ r *)
Definition ilift := hd s_lift true 1 1 Er (ids 5).
Definition ilc d := hd s_lift_cell true 1 d Er (ids 5).
Example interval_lift_r : checks Er (ilc 4)
  (eqv (arr (arr star (var 0) (var 1)) (var 2) (var 3))
     (mv n_cell true (var 0) (var 1) (comp (var 0) Ui ua (var 1) ilift) (var 2) (ilc 2)
        (comp (var 0) Ui ub (var 1) ilift) (var 3) (ilc 3) (whiskR n_cell true (var 0) Ui ua ub ur (var 1) ilift))
     (var 4)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (nat) at the cell entry r. The context of (nat), by hand: E, then X' a' b' r', then h_X, h_a, h_b and
   h_r : mv(r ▹ h_X; h_a, h_b) ≡ r'. *)
Definition NrCtx := ctx [star; star; ar 0 1; ar 0 1; arr (ar 0 1) (var 2) (var 3);
  star; ar 0 5; ar 0 5; arr (ar 0 5) (var 6) (var 7);
  ar 1 5;
  eqv (ar 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 9)) (var 6);
  eqv (ar 0 5) (comp (var 0) (var 1) (var 3) (var 5) (var 9)) (var 7);
  eqv (arr (ar 0 5) (var 6) (var 7))
    (mv n_cell true (var 0) (var 5) (comp (var 0) (var 1) (var 2) (var 5) (var 9)) (var 6) (var 10)
       (comp (var 0) (var 1) (var 3) (var 5) (var 9)) (var 7) (var 11)
       (whiskR n_cell true (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 9)))
    (var 8)].
Example nat_ctx_r : nat_ctx n_cell 1 Er = NrCtx.
Proof. vm_compute. reflexivity. Qed.
Definition rty := arr (ar 0 1) (var 2) (var 3).
Definition nat_r_ix := d_ctx Er [] (d_ty rty (d_tm (var 4) d_nil)).
Example nat_r_typed : checks NrCtx (former (n_st (mk_st s_nat true 1 0)) nat_r_ix (ids 13))
  (eqv (arr (ar 0 5) (var 6) (var 7))
    (mv n_cell true (var 0) (var 5) (comp (var 0) (var 1) (var 2) (var 5) (var 9)) (var 6) (var 10)
       (comp (var 0) (var 1) (var 3) (var 5) (var 9)) (var 7) (var 11)
       (whiskR n_cell true (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 9)))
    (var 8)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (nat-β) at r: nat_r at the identity morphism is the unit cell, one coherence *)
Definition nat_beta_r := former (n_st (mk_st s_nat_beta true 1 0)) nat_r_ix (ids 5).
Definition r_at_1 := mtype n_cell 1 Er rty (ids 5) (ids 5) (fun k => one (var k)) (id_entry n_cell 1 Er) (var 4) (var 4).
Example nat_beta_r_typed : checks Er nat_beta_r
  (eqv r_at_1 (former (n_st (mk_st s_nat true 1 0)) nat_r_ix (Structures.id_args n_cell 1 Er))
     (unit_cell2 n_cell true false true (var 0) (var 1) (var 2) (var 3) (var 4))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Last, with a cell of type ≡: the path object of A, (W, a b : W → A, r : a ≡ b) *)
Definition Ep2 := ctx [star; star; ar 1 0; ar 1 0; eqv (ar 1 0) (var 2) (var 3)].
Definition Pa := hd s_form false 1 1 Ep2 (ids 1).
Definition pa := hd s_gen false 1 2 Ep2 (ids 1).
Definition pb := hd s_gen false 1 3 Ep2 (ids 1).
Definition pr := hd s_gen false 1 4 Ep2 (ids 1).
Definition plift := hd s_lift false 1 1 Ep2 (ids 5).
Definition plc d := hd s_lift_cell false 1 d Ep2 (ids 5).
Example path_cell_typed : checks P1 pr (eqv (arr star Pa (var 0)) pa pb) = true.
Proof. vm_compute. reflexivity. Qed.
(* mv(r; [σ]_a, [σ]_b) ≡ [σ] ◃ υ_r *)
Example path_lift_r : checks Ep2 (plc 4)
  (eqv (eqv (arr star (var 1) (var 0)) (comp (var 1) Pa plift (var 0) pa) (comp (var 1) Pa plift (var 0) pb))
     (mv n_cell false (var 1) (var 0) (var 2) (comp (var 1) Pa plift (var 0) pa) (plc 2)
        (var 3) (comp (var 1) Pa plift (var 0) pb) (plc 3) (var 4))
     (whiskL n_cell false (var 1) Pa plift (var 0) pa pb pr)) = true.
Proof. vm_compute. reflexivity. Qed.
Definition p_ix := d_ctx Ep2 [] (d_ty (eqv (ar 1 0) (var 2) (var 3)) (d_tm (var 4) d_nil)).
Example nat_p_cell_typed : checks (nat_ctx n_cell 1 Ep2) (former (n_st (mk_st s_nat true 1 0)) p_ix (ids 13))
  (mtype n_cell 1 Ep2 (eqv (ar 1 0) (var 2) (var 3)) (ids 5) (tau_sub 1 Ep2) (h_at 1 Ep2) (h_at 1 Ep2) (var 4) (var 8)) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_beta_p_cell_typed : checks Ep2 (former (n_st (mk_st s_nat_beta true 1 0)) p_ix (ids 5))
  (eqv (mtype n_cell 1 Ep2 (eqv (ar 1 0) (var 2) (var 3)) (ids 5) (ids 5) (fun k => one (var k)) (id_entry n_cell 1 Ep2) (var 4) (var 4))
     (former (n_st (mk_st s_nat true 1 0)) p_ix (Structures.id_args n_cell 1 Ep2))
     (unit_cell2 n_cell false true false (var 1) (var 0) (var 2) (var 3) (var 4))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused for now: a cell entry with an end that is a coherence other than a binary composite,
   here 1_X ⇒ s, which needs nat_u(h) or the clause at coherences *)
Definition Eunit := ctx [star; star; ar 0 1; ar 1 1; arr (ar 1 1) (one (var 1)) (var 3)].
Example no_coherence_end : rows (n_st (mk_st s_form true 1 1)) (d_ctx Eunit [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.

(* Composite ends. A former term at its row's own result: the premises, the arity and
   that the result is a type are all checked. *)
Definition at_row (k : name) (ix : Data name) (G : Ctx name) (s : Sub name) : bool :=
  match rows k ix with Some r => checks G (former k ix s) (subst_ty (result r) s) | None => false end.
(* First: (X, z : P → X, s : X → X, r : z ; s ⇒ z) *)
Definition Ec := ctx [star; star; ar 0 1; ar 1 1; arr (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (var 3)) (var 2)].
Definition rEc := arr (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (var 3)) (var 2).
Example composite_end_lift_cell : at_row (n_st (mk_st s_lift_cell true 1 4)) (d_ctx Ec [] d_nil) Ec (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_end_nat : at_row (n_st (mk_st s_nat true 1 0)) (d_ctx Ec [] (d_ty rEc (d_tm (var 4) d_nil)))
  (nat_ctx n_cell 1 Ec) (ids 13) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_end_nat_beta : at_row (n_st (mk_st s_nat_beta true 1 0)) (d_ctx Ec [] (d_ty rEc (d_tm (var 4) d_nil))) Ec (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
(* Last: the lax comma of p : E → X, (W, a : W → E, b : W → X, r : a ; p ⇒ b) over E, X, p *)
Definition El := ctx [star; star; ar 0 1; star; ar 3 0; ar 3 1; arr (ar 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5)].
Definition rEl := arr (ar 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5).
Example comma_formed : at_row (n_st (mk_st s_form false 3 3)) (d_ctx El [] d_nil) (ctx [star; star; ar 0 1]) (ids 3) = true.
Proof. vm_compute. reflexivity. Qed.
Example comma_lift_cell : at_row (n_st (mk_st s_lift_cell false 3 6)) (d_ctx El [] d_nil) El (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example comma_nat_r : at_row (n_st (mk_st s_nat true 3 0)) (d_ctx El [] (d_ty rEl (d_tm (var 6) d_nil))) (nat_ctx n_cell 3 El) (ids 15) = true.
Proof. vm_compute. reflexivity. Qed.
Example comma_nat_beta_r : at_row (n_st (mk_st s_nat_beta true 3 0)) (d_ctx El [] (d_ty rEl (d_tm (var 6) d_nil))) El (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
(* (nat-β) at a map over a signature with a composite end: the identity morphism has the unit cell at r *)
Example comma_nat_beta_a : at_row (n_st (mk_st s_nat_beta true 3 0)) (d_ctx El [] (d_tm (var 3) (d_tm (var 0) (d_tm (var 4) d_nil)))) El (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.

(* Cells between cells. First: (X, a b : P → X, r r' : a ⇒ b, G : r ⇛ r'), which is P ⊗ ⟦D³⟧'s
   generating 3-cell over a 2-globe *)
Definition r2 := arr (ar 0 1) (var 2) (var 3).
Definition E3 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; arr r2 (var 4) (var 5)].
Definition G3 := arr r2 (var 4) (var 5).
Example globe_formed : at_row (n_st (mk_st s_form true 1 1)) (d_ctx E3 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_gen_G : at_row (n_st (mk_st s_gen true 1 6)) (d_ctx E3 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
(* The lift cell at G: mv(υ_G ▹ [σ]; [σ]_a, [σ]_b, [σ]_r, [σ]_r') ≡ G *)
Example globe_lift_G : at_row (n_st (mk_st s_lift_cell true 1 6)) (d_ctx E3 [] d_nil) E3 (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_nat_G : at_row (n_st (mk_st s_nat true 1 0)) (d_ctx E3 [] (d_ty G3 (d_tm (var 6) d_nil))) (nat_ctx n_cell 1 E3) (ids 19) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_nat_beta_G : at_row (n_st (mk_st s_nat_beta true 1 0)) (d_ctx E3 [] (d_ty G3 (d_tm (var 6) d_nil))) E3 (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
(* The type of the component at G, by hand *)
Example globe_nat_G_type : match rows (n_st (mk_st s_nat true 1 0)) (d_ctx E3 [] (d_ty G3 (d_tm (var 6) d_nil))) with
  | Some r => result r = mcell3 n_cell true true (var 0) (var 0) (var 1) (var 7) None (Some (var 13)) (var 2) (var 3) (var 8) (var 9)
                (var 14) (var 15) (var 4) (var 5) (var 6) (var 10) (var 11) (var 12) (var 16) (var 17)
  | None => False end.
Proof. vm_compute. reflexivity. Qed.
(* Last, all of type ≡: (W, a b : W → A, r r' : a ≡ b, G : r ≡ r') over A *)
Definition p2 := eqv (ar 1 0) (var 2) (var 3).
Definition Ep3 := ctx [star; star; ar 1 0; ar 1 0; p2; p2; eqv p2 (var 4) (var 5)].
Example pglobe_formed : at_row (n_st (mk_st s_form false 1 1)) (d_ctx Ep3 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe_lift_G : at_row (n_st (mk_st s_lift_cell false 1 6)) (d_ctx Ep3 [] d_nil) Ep3 (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe_nat_G : at_row (n_st (mk_st s_nat true 1 0)) (d_ctx Ep3 [] (d_ty (eqv p2 (var 4) (var 5)) (d_tm (var 6) d_nil))) (nat_ctx n_cell 1 Ep3) (ids 19) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe_nat_beta_G : at_row (n_st (mk_st s_nat_beta true 1 0)) (d_ctx Ep3 [] (d_ty (eqv p2 (var 4) (var 5)) (d_tm (var 6) d_nil))) Ep3 (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
(* Refused: an end of G that is not a cell entry, here G : r ⇛ 1_a with r : a ⇒ a *)
Definition Eid := ctx [star; star; ar 0 1; arr (ar 0 1) (var 2) (var 2); arr (arr (ar 0 1) (var 2) (var 2)) (var 3) (unit_ (ar 0 1) (var 2))].
Example no_non_entry_end : rows (n_st (mk_st s_form true 1 1)) (d_ctx Eid [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* The component at G with its sides exchanged is refused *)
Definition swap_sides (A : Ty name) : Ty name := match A with eqv B t u => eqv B u t | A => A end.
Example globe_nat_G_sides : match rows (n_st (mk_st s_nat true 1 0)) (d_ctx E3 [] (d_ty G3 (d_tm (var 6) d_nil))) with
  | Some r => checks (nat_ctx n_cell 1 E3) (former (n_st (mk_st s_nat true 1 0)) (d_ctx E3 [] (d_ty G3 (d_tm (var 6) d_nil))) (ids 19)) (swap_sides (result r)) = false
  | None => False end.
Proof. vm_compute. reflexivity. Qed.
(* A first signature with a base: the disks D of spec §6 without their cell c, over
   Γ = (P, N, zero : P → N, suc : N → N): μ(X; p : X → N; a : P → X; s, t : N → X)
   with base (N; 1; zero; suc, suc). The cell c : p ; s ⇒ p ; t needs the entry of !
   at c, a cell of type ≡ between 2-cells whose ends are the coherences mv(…) and
   S(!) ◃ c_t, not entries; cells between cells are in only with entries as ends. *)
Definition Gd := ctx [star; star; ar 0 1; ar 1 1].
Definition Ed := ctx [star; star; ar 0 1; ar 1 1; star; ar 4 1; ar 0 4; ar 1 4; ar 1 4].
Definition one1 := one (var 1).
Definition base_d := subs [var 0; var 1; var 2; var 3; var 1; one1; var 2; var 3; var 3].
Definition dix := d_ctx Ed [] (d_sub base_d d_nil).
Definition Ebd := based n_cell 4 Ed base_d.
Example disks_formed : at_row (n_st (mk_st s_form true 4 4)) dix Gd (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_gen_s : at_row (n_st (mk_st s_gen true 4 7)) dix Gd (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
(* The entries of ! are entries of the universal structure too: its map to N, and a ; ! ≡ zero *)
Example disks_bang_map : at_row (n_st (mk_st s_gen true 4 9)) dix Gd (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_bang_a : at_row (n_st (mk_st s_gen true 4 11)) dix Gd (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_lift : at_row (n_st (mk_st s_lift true 4 4)) dix Ebd (ids 14) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_lift_cell_s : at_row (n_st (mk_st s_lift_cell true 4 7)) dix Ebd (ids 14) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_lift_cell_bang : at_row (n_st (mk_st s_lift_cell true 4 11)) dix Ebd (ids 14) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_unit : at_row (n_st (mk_st s_unit true 4 4)) dix Gd (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_bang_X : lookup Ebd 9 = Some (ar 4 1).
Proof. vm_compute. reflexivity. Qed.
Example disks_bang_a_ty : lookup Ebd 11 = Some (eqv (ar 0 1) (comp (var 0) (var 4) (var 6) (var 1) (var 9)) (var 2)).
Proof. vm_compute. reflexivity. Qed.
(* (X, z : P → X, p : X → A) over (P, A, f : P → A): refused without a base, accepted with one *)
Definition base_e := subs [var 0; var 1; var 2; var 0; unit_ star (var 0); var 2].
Definition Gb := ctx [star; star; ar 0 1].
Definition Eb := ctx [star; star; ar 0 1; star; ar 0 3; ar 3 1].
Example no_first_Eb : rows (n_st (mk_st s_form true 3 3)) (d_ctx Eb [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example based_formed : at_row (n_st (mk_st s_form true 3 3)) (d_ctx Eb [] (d_sub base_e d_nil)) Gb (ids 3) = true.
Proof. vm_compute. reflexivity. Qed.
(* A base is for the first direction only, and must be over Γ and fix the parameters *)
Example no_last_base : rows (n_st (mk_st s_form false 3 3)) (d_ctx Eb [] (d_sub base_e d_nil)) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_base_moving_parameters : rows (n_st (mk_st s_form true 3 3)) (d_ctx Eb [] (d_sub (subs [var 1; var 1; var 2; var 0; unit_ star (var 0); var 2]) d_nil)) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_base_with_entries : rows (n_st (mk_st s_form true 3 3)) (d_ctx Eb [] (d_sub (subs [var 0; var 1; var 2; var 3; var 4; var 5]) d_nil)) = None.
Proof. vm_compute. reflexivity. Qed.
