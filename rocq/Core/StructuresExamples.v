(* Examples for Core/Structures.v: the first and the last structure, with
   naturality, beside the coherence rule for ≡, in a table of their names. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.Structures.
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
  | n_st b => st_rows n_st n_cell b ix
  end.
Definition T : table name :=
  {| term_rows := rows; type_rows := fun _ _ => None; same_name := name_eqb; same_name_sound := name_eqb_sound;
     pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.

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

(* The three conditions of notes/reviews/sheet-section-6-draft-check-2026-12-23.md §1.
   First, with a target over Γ: (X, z : P → X, p : X → A) has no first
   structure without its base, which is not encoded, so it is refused. *)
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
(* The lift cell of a first structure does not have the type of the last direction *)
Example lift_zero_not_last : checks Enat (hd s_lift_cell true 1 2 Enat (ids 4))
  (eqv (arr star (var 0) (var 1)) (var 2) (comp (var 0) U zero (var 1) lift)) = false.
Proof. vm_compute. reflexivity. Qed.
