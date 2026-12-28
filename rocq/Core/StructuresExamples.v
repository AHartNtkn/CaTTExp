(* Examples for Core/Structures.v: the first and the last structure, with
   naturality by contraction, beside the coherence rule for ≡, in the kernel's table. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractInduction Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Kernel.
From CaTTExp Require Core.FibData.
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
(* A former at its row's own result, and at its row's own arity *)
Definition at_row (k : name) (ix : Data name) (G : Ctx name) (s : Sub name) : bool :=
  match rows k ix with Some r => checks G (former k ix s) (subst_ty (result r) s) | None => false end.
Definition at_arity (k : name) (ix : Data name) : bool :=
  match rows k ix with Some r => checks (arity r) (former k ix (ids (len (arity r)))) (result r) | None => false end.
Definition ctx_ok (G : Ctx name) : bool := checks G (unit_ star (var 0)) (arr star (var 0) (var 0)).
Definition sig (E : Ctx name) : Data name := d_ctx E [] d_nil.
Definition cix (E : Ctx name) C : Data name := d_ctx E [] (d_ty C d_nil).
Definition lc first q i : name := n_st (mk_st s_lift_cell first q i).
Definition nat_ q : name := n_st (mk_st s_nat true q 0).
Definition natb q : name := n_st (mk_st s_nat_beta true q 0).
Definition ncx := ncx (K := name) n_st n_cell bare_same Kernel.multimap.
Definition nat_head := nat_head (K := name) n_st n_cell bare_same Kernel.multimap.
Definition swap (A : Ty name) : Ty name := match A with eqv B t u => eqv B u t | A => A end.
Definition swapped (k : name) (ix : Data name) (G : Ctx name) : Prop :=
  match rows k ix with Some r => checks G (former k ix (ids (len G))) (swap (result r)) = false | None => False end.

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
(* The lift cell at z : P → X, by hand: (ι_z)⟨[σ]⟩ ≡ z, with ⟨[σ]⟩ (nat) over the prefix
   (P, X) at C_z = P → B *)
Example lift_zero : checks Enat (hd s_lift_cell true 1 2 Enat (ids 4))
  (eqv (arr star (var 0) (var 1))
     (former (nat_ 1) (cix (ctx [star; star]) (arr star (var 0) (var 2))) (subs [var 0; U; var 1; lift; zero]))
     (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
(* At s : X → X: (1 ; ι_s)⟨[σ]⟩ ≡ [σ] ; s *)
Example lift_succ : at_row (lc true 1 3) (sig Enat) Enat (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit): the lift at the universal structure is the identity, as (unit) at
   C := ([τ]_X ≡ h_X) with p := refl, at h := 1_υ *)
Definition gens := subs [var 0; U; zero; succ].
Definition uunit := usual_unit (K := name) n_st n_cell bare_same Kernel.multimap.
Example unit_typed : checks P1 (uunit true 1 1 (sig Enat))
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
Example whisker_arrow : checks (over arr_last) (var 1) (arr star (var 0) U) && negb (checks (over arr_last) whisker moved) = true.
Proof. vm_compute. reflexivity. Qed.

(* The context of (nat) at ℕ: P, σ, τ, h with h_z : σ_z⟨h⟩ ≡ τ_z and
   h_s : (1 ; σ_s)⟨h⟩ ≡ h ; τ_s *)
Example nat_context : ctx_ok (ncx 1 Enat 4) = true.
Proof. vm_compute. reflexivity. Qed.
(* (nat) and (nat-β) at C := P → B: p : P → X gives p⟨h⟩ : P → B, and p⟨1⟩ ≡ p *)
Definition CPB : Ty name := arr star (var 0) (var 4).
Example nat_PB : at_arity (nat_ 1) (cix Enat CPB) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_beta_PB : at_arity (natb 1) (cix Enat CPB) = true.
Proof. vm_compute. reflexivity. Qed.
(* The (nat-β) cell is p⟨1⟩ ≡ p, not ≡ another map of the same type *)
Example nat_beta_wrong_p : match rows (natb 1) (cix Enat CPB) with
  | Some r => checks (arity r) (former (natb 1) (cix Enat CPB) (ids 5))
                (match result r with eqv B t _ => eqv B t (var 2) | A => A end) = false | None => False end.
Proof. vm_compute. reflexivity. Qed.
(* Refused: a source that moves, and a target that is an operation of τ or h_X *)
Example nat_moving_source : rows (nat_ 1) (cix Enat (arr star (var 4) (var 4))) = None.
Proof. vm_compute. reflexivity. Qed.
Example nat_target_operation : rows (nat_ 1) (cix Enat (arr star (var 0) (var 5))) = None.
Proof. vm_compute. reflexivity. Qed.
(* A target built from B by a former at an open parameter is covariant: here ℕ over B, the
   former U of Enat at its parameter, which occurs only in the source of z. A former at a
   parameter that is not open, which is where a flipped polarity as at C := (⊤ ▸ B\A) would
   come from, is refused: below, the parameter P of Epar is in the type of the parameter e.
   (The argument at e is then not over Γ either, which alone would refuse it: an argument
   over Γ cannot be given at a parameter typed by P once B stands at P.) *)
Example nat_target_former : at_arity (nat_ 1) (cix Enat (arr star (var 0) (hd s_form true 1 1 Enat (subs [var 4])))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition Epar := ctx [star; ar 0 0; star; ar 0 2].
Example nat_target_fixed_place : rows (nat_ 1) (cix Enat (arr star (var 0) (hd s_form true 2 2 Epar (subs [var 4; one (var 4)])))) = None.
Proof. vm_compute. reflexivity. Qed.
(* (nat) over a frame G = (P, Q) → Γ = (P): p : Q → X gives p⟨h⟩ : Q → B, though Q is not a
   parameter of ℕ. Refused: a source that moves, and a frame that is not a map to Γ *)
Definition framed_ix (g : list (Tm name)) (C : Ty name) : Data name := d_ctx Enat [] (d_ctx (ctx [star; star]) [] (d_sub (subs g) (d_ty C d_nil))).
Example nat_framed : at_arity (nat_ 1) (framed_ix [var 0] (arr star (var 1) (var 5))) && at_arity (natb 1) (framed_ix [var 0] (arr star (var 1) (var 5))) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_framed_moving_source : rows (nat_ 1) (framed_ix [var 0] (arr star (var 5) (var 5))) = None.
Proof. vm_compute. reflexivity. Qed.
Example nat_wrong_frame : at_arity (nat_ 1) (framed_ix [unit_ star (var 0)] (arr star (var 1) (var 5))) = false.
Proof. vm_compute. reflexivity. Qed.
(* A frame (Y) with fewer entries than Γ = (P, P′), at g = (Y, Y): both carriers of τ may be the
   target of C *)
Example nat_small_frame : map (fun i => at_arity (nat_ 2) (d_ctx (ctx [star; star; star; star]) [] (d_ctx (ctx [star]) [] (d_sub (subs [var 0; var 0]) (d_ty (arr star (var i) (var (i + 2))) d_nil))))) [1; 2] = [true; true].
Proof. vm_compute. reflexivity. Qed.
(* (nat) has one name: the flag is `first` *)
Example nat_one_name : rows (n_st (mk_st s_nat false 1 0)) (cix Enat CPB) = None.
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
(* p ≡ ⟨p, p'⟩ ; fst, now (1 ; p)⟨⟨p, p'⟩⟩ ≡ ⟨p, p'⟩ ; fst *)
Example pair_fst : at_row (lc false 2 3) (sig Eprod) Eprod (ids 5) = true.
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
(* The conditions of notes/reviews/sheet-section-6-draft-check-2026-12-23.md §1.
   First, with a target over Γ: (X, z : P → X, p : X → A) has no first
   structure without its base, so it is refused without one (with one, see based_formed). *)
Definition Ebase := ctx [star; star; star; ar 0 2; ar 2 1].
Example no_first_without_base : rows (n_st (mk_st s_form true 2 2)) (d_ctx Ebase [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_first_gen_without_base : rows (n_st (mk_st s_gen true 2 4)) (d_ctx Ebase [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* Covariance is a grammar. A source that is a former at the carrier in an open place, here
   ℕ over X (U at the parameter of Enat), is in it, F ::= μΔ′: a first entry may start from it,
   and (nat) accepts the signature. A last entry may not, as it is not X × K. *)
Definition Egram := ctx [star; star; arr star (hd s_form true 1 1 Enat (subs [var 1])) (var 1)].
Example first_from_former : at_arity (n_st (mk_st s_form true 1 1)) (d_ctx Egram [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Example no_last_from_former : rows (n_st (mk_st s_form false 1 1)) (d_ctx Egram [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example nat_from_former : at_arity (nat_ 1) (cix Egram (arr star (var 0) (var 3))) = true.
Proof. vm_compute. reflexivity. Qed.
(* The argument at a parameter may be an earlier entry: the former of Epar at X and e : X → X *)
Definition Egram' := ctx [star; star; ar 1 1; arr star (hd s_form true 2 2 Epar (subs [var 1; var 2])) (var 1)].
Example first_from_former_at_entry : at_arity (n_st (mk_st s_form true 1 1)) (d_ctx Egram' [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_from_former_at_entry : at_arity (nat_ 1) (cix Egram' (arr star (var 0) (var 4))) = true.
Proof. vm_compute. reflexivity. Qed.
Example no_last_from_former_at_entry : rows (n_st (mk_st s_form false 1 1)) (d_ctx Egram' [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* Outside the grammar: X in a place that is not open. ∀(Z ; e : ⟪Z, P⟫ → K) is formed, and it is a
   nested signature: X may stand at K, in a target of the last signature, and at P, in a source,
   X is refused in both directions and by (nat) *)
Definition Ehom := ctx [star; star; star; arr star (former (Kernel.multimap (Multimap.mm_list 0)) d_nil (subs [var 2; var 0])) (var 1)].
Example hom_formed : at_arity (n_st (mk_st s_form false 2 2)) (d_ctx Ehom [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Definition from_hom (P V : nat) := ctx [star; star; arr star (hd s_form false 2 2 Ehom (subs [var P; var V])) (var 1)].
Example first_from_hom_at_values : at_arity (n_st (mk_st s_form true 1 1)) (d_ctx (from_hom 0 1) [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Definition Eexp := from_hom 1 0.
Example exp_context : ctx_ok Eexp = true.
Proof. vm_compute. reflexivity. Qed.
Example no_first_outside_grammar : rows (n_st (mk_st s_form true 1 1)) (d_ctx Eexp [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_last_outside_grammar : rows (n_st (mk_st s_form false 1 1)) (d_ctx Eexp [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_nat_outside_grammar : rows (nat_ 1) (cix Eexp (arr star (var 0) (var 3))) = None.
Proof. vm_compute. reflexivity. Qed.
Definition Ep := ctx [star; star; ar 1 0].
Example no_first_p : rows (n_st (mk_st s_form true 1 1)) (d_ctx Ep [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* The sides of the lift cells are ordered *)
Example lift_zero_sides : swapped (lc true 1 2) (sig Enat) Enat.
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
Example interval_lift_r : at_row (lc true 1 4) (sig Er) Er (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example interval_nat_context : ctx_ok (ncx 1 Er 5) = true.
Proof. vm_compute. reflexivity. Qed.
(* (nat) and (nat-β) at C_r = h ; a[τ] ⇒ h ; b[τ] *)
Definition rty := arr (ar 0 1) (var 2) (var 3).
Example interval_nat_r : at_arity (nat_ 1) (nat_head 1 Er 4 rty) = true.
Proof. vm_compute. reflexivity. Qed.
Example interval_nat_beta_r : at_arity (natb 1) (nat_head 1 Er 4 rty) = true.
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
Example path_lift_r : at_row (lc false 1 4) (sig Ep2) Ep2 (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example path_lift_r_sides : swapped (lc false 1 4) (sig Ep2) Ep2.
Proof. vm_compute. reflexivity. Qed.

(* Ends are any terms. An identity: (X, z : P → X, s : X → X, r : 1_X ⇒ s) *)
Definition Eunit := ctx [star; star; ar 0 1; ar 1 1; arr (ar 1 1) (one (var 1)) (var 3)].
Example unit_end_formed : at_row (n_st (mk_st s_form true 1 1)) (sig Eunit) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_end_lift_r : at_row (lc true 1 4) (sig Eunit) Eunit (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_end_nat_beta : at_arity (natb 1) (nat_head 1 Eunit 4 (arr (ar 1 1) (one (var 1)) (var 3))) = true.
Proof. vm_compute. reflexivity. Qed.
(* Composites: first, (X, z, s, r : z ; s ⇒ z) *)
Definition Ec := ctx [star; star; ar 0 1; ar 1 1; arr (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (var 3)) (var 2)].
Definition rEc := arr (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (var 3)) (var 2).
Example composite_end_lift_cell : at_row (lc true 1 4) (sig Ec) Ec (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_end_nat : at_arity (nat_ 1) (nat_head 1 Ec 4 rEc) = true.
Proof. vm_compute. reflexivity. Qed.
(* Last: the lax comma of p : E → X, (W, a : W → E, b : W → X, r : a ; p ⇒ b) over E, X, p *)
Definition El := ctx [star; star; ar 0 1; star; ar 3 0; ar 3 1; arr (ar 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5)].
Definition rEl := arr (ar 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5).
Example comma_formed : at_row (n_st (mk_st s_form false 3 3)) (d_ctx El [] d_nil) (ctx [star; star; ar 0 1]) (ids 3) = true.
Proof. vm_compute. reflexivity. Qed.
Example comma_lift_cell : at_row (lc false 3 6) (sig El) El (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example comma_nat_beta_r : at_arity (natb 3) (nat_head 3 El 6 rEl) = true.
Proof. vm_compute. reflexivity. Qed.
(* (X, f, g : X → X, r : f ; g ⇒ g ; f): C_r is h ; (τ_f ; τ_g) ⇒ h ; (τ_g ; τ_f), with
   no move of the composites *)
Definition fg := comp (var 1) (var 1) (var 2) (var 1) (var 3).
Definition gf := comp (var 1) (var 1) (var 3) (var 1) (var 2).
Definition Efg := ctx [star; star; ar 1 1; ar 1 1; arr (ar 1 1) fg gf].
Example swap_context : ctx_ok (ncx 1 Efg 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example swap_lift_r : at_row (lc true 1 4) (sig Efg) Efg (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example swap_nat_r : at_arity (nat_ 1) (nat_head 1 Efg 4 (arr (ar 1 1) fg gf)) = true.
Proof. vm_compute. reflexivity. Qed.
Example swap_lift_r_sides : swapped (lc true 1 4) (sig Efg) Efg.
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
(* The lift cell at G: (1 ◃ υ_G)⟨[σ]⟩ ≡ [σ] ◃ G *)
Example globe_lift_G : at_row (n_st (mk_st s_lift_cell true 1 6)) (d_ctx E3 [] d_nil) E3 (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_context : ctx_ok (ncx 1 E3 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_nat_beta_G : at_arity (natb 1) (nat_head 1 E3 6 G3) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_lift_G_sides : swapped (lc true 1 6) (sig E3) E3.
Proof. vm_compute. reflexivity. Qed.
(* Last, all of type ≡: (W, a b : W → A, r r' : a ≡ b, G : r ≡ r') over A *)
Definition p2 := eqv (ar 1 0) (var 2) (var 3).
Definition Ep3 := ctx [star; star; ar 1 0; ar 1 0; p2; p2; eqv p2 (var 4) (var 5)].
Example pglobe_formed : at_row (n_st (mk_st s_form false 1 1)) (d_ctx Ep3 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe_lift_G : at_row (n_st (mk_st s_lift_cell false 1 6)) (d_ctx Ep3 [] d_nil) Ep3 (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe_nat_beta_G : at_arity (natb 1) (nat_head 1 Ep3 6 (eqv p2 (var 4) (var 5))) = true.
Proof. vm_compute. reflexivity. Qed.
(* A directed cell between cells of type ≡, (W, a b : W → A, r r' : a ≡ b, G : r ⇛ r′), is refused
   (S130): → over ≡ is no type of the kernel, so this is no context *)
Definition Em3 := ctx [star; star; ar 1 0; ar 1 0; p2; p2; arr p2 (var 4) (var 5)].
Example mixed_globe_refused : rows (n_st (mk_st s_form false 1 1)) (d_ctx Em3 [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example mixed_globe_no_context : ctx_ok Em3 = false.
Proof. vm_compute. reflexivity. Qed.
Example no_whiskN_mixed : match whiskN (K := name) n_cell [false; true] (var 0) (var 1) (var 2) (var 3) [(var 4, var 5); (var 6, var 7)] (var 8) with
  | coh _ _ _ => True | _ => False end.
Proof. vm_compute. exact I. Qed.
(* Cells of dimension 4 and 5 (S133). First the globe of dimension 4 in X over P, then of
   dimension 5: every level is a pair of cells of the level below, and the last cell *)
Definition r3 := arr r2 (var 4) (var 5).
Definition r4 := arr r3 (var 6) (var 7).
Definition E4 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; r3; r3; r4].
Example globe4_formed : at_row (n_st (mk_st s_form true 1 1)) (d_ctx E4 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe4_gen_top : at_row (n_st (mk_st s_gen true 1 8)) (d_ctx E4 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe4_lift_top : at_row (n_st (mk_st s_lift_cell true 1 8)) (d_ctx E4 [] d_nil) E4 (ids 9) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe4_context : ctx_ok (ncx 1 E4 9) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe4_nat_beta_top : at_arity (natb 1) (nat_head 1 E4 8 r4) = true.
Proof. vm_compute. reflexivity. Qed.
Definition r5 := arr r4 (var 8) (var 9).
Definition E5 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; r3; r3; r4; r4; r5].
Example globe5_lift_top : at_row (n_st (mk_st s_lift_cell true 1 10)) (d_ctx E5 [] d_nil) E5 (ids 11) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe5_nat_beta_top : at_arity (natb 1) (nat_head 1 E5 10 r5) = true.
Proof. vm_compute. reflexivity. Qed.
(* The shape of a truncation: directed up to dimension 3, and any two parallel cells of
   dimension 3 are equal, a cell of type ≡ at dimension 4 *)
Definition Et4 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; r3; r3; eqv r3 (var 6) (var 7)].
Example trunc4_formed : at_row (n_st (mk_st s_form true 1 1)) (d_ctx Et4 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example trunc4_lift_top : at_row (n_st (mk_st s_lift_cell true 1 8)) (d_ctx Et4 [] d_nil) Et4 (ids 9) = true.
Proof. vm_compute. reflexivity. Qed.
Example trunc4_nat_beta_top : at_arity (natb 1) (nat_head 1 Et4 8 (eqv r3 (var 6) (var 7))) = true.
Proof. vm_compute. reflexivity. Qed.
(* Last, all of type ≡ at dimension 4 *)
Definition p3 := eqv p2 (var 4) (var 5).
Definition Ep4 := ctx [star; star; ar 1 0; ar 1 0; p2; p2; p3; p3; eqv p3 (var 6) (var 7)].
Example pglobe4_formed : at_row (n_st (mk_st s_form false 1 1)) (d_ctx Ep4 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe4_lift_top : at_row (n_st (mk_st s_lift_cell false 1 8)) (d_ctx Ep4 [] d_nil) Ep4 (ids 9) = true.
Proof. vm_compute. reflexivity. Qed.
(* → above ≡ is still refused at dimension 4 *)
Definition Em4 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; eqv r2 (var 4) (var 5); eqv r2 (var 4) (var 5); arr (eqv r2 (var 4) (var 5)) (var 6) (var 7)].
Example mixed_globe4_refused : rows (n_st (mk_st s_form true 1 1)) (d_ctx Em4 [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* An end of G that is not an entry: G : r ⇛ 1_a with r : a ⇒ a *)
Definition Eid := ctx [star; star; ar 0 1; arr (ar 0 1) (var 2) (var 2); arr (arr (ar 0 1) (var 2) (var 2)) (var 3) (unit_ (ar 0 1) (var 2))].
Example identity_end_G : at_row (lc true 1 4) (sig Eid) Eid (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
(* A horizontal composite in the ends, (X, f, g, α : f ⇒ f, β : g ⇒ g, G : α ⋆ β ⇛ α ⋆ β),
   with α ⋆ β := (α ▹ g) · (f ◃ β), since the table is Gray *)
Definition ab := comp2 (var 1) (var 1) fg fg (whiskR n_cell true (var 1) (var 1) (var 2) (var 2) (var 4) (var 1) (var 3)) fg
                   (whiskL n_cell true (var 1) (var 1) (var 2) (var 1) (var 3) (var 3) (var 5)).
Definition EG := ctx [star; star; ar 1 1; ar 1 1; arr (ar 1 1) (var 2) (var 2); arr (ar 1 1) (var 3) (var 3);
                      arr (arr (ar 1 1) fg fg) ab ab].
Example hcomp_context : ctx_ok (ncx 1 EG 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example hcomp_lift_G : at_row (lc true 1 6) (sig EG) EG (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example hcomp_nat_beta_G : at_arity (natb 1) (nat_head 1 EG 6 (arr (arr (ar 1 1) fg fg) ab ab)) = true.
Proof. vm_compute. reflexivity. Qed.
(* The last signature R of "a is cocartesian" (Core/FibData.v), over E, X, p, T, u, v, a : u → v:
   (W, t, e, m : t ; u → e, k : (t ; v) ; p → e ; p, r : m ▹ p ≡ ((t ◃ a) ▹ p) ; k) *)
Definition Q : Ctx name := FibData.cocart_sig (K := name).
Definition rQ : Ty name := match lookup Q 12 with Some A => A | None => star end.
Example Q_signature : signature n_st bare_same Kernel.multimap false 7 Q = true.
Proof. vm_compute. reflexivity. Qed.
Example Q_context : ctx_ok (ncx 7 Q 13) = true.
Proof. vm_compute. reflexivity. Qed.
Example Q_lift_cells : map (fun i => at_row (lc false 7 i) (sig Q) Q (ids 13)) [8; 9; 10; 11; 12] = [true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
Example Q_nat_beta_r : at_arity (natb 7) (nat_head 7 Q 12 rQ) = true.
Proof. vm_compute. reflexivity. Qed.

(* A first signature with a base: the disks D of spec §6 without their cell c, over
   Γ = (P, N, zero : P → N, suc : N → N): μ(X; p : X → N; a : P → X; s, t : N → X)
   with base (N; 1; zero; suc, suc). With c, below. *)
Definition Gd := ctx [star; star; ar 0 1; ar 1 1].
Definition Ed := ctx [star; star; ar 0 1; ar 1 1; star; ar 4 1; ar 0 4; ar 1 4; ar 1 4].
Definition one1 := one (var 1).
Definition base_d := subs [var 0; var 1; var 2; var 3; var 1; one1; var 2; var 3; var 3].
Definition dix := d_ctx Ed [] (d_sub base_d d_nil).
Definition Ebd := based n_st n_cell bare_same Kernel.multimap 4 Ed base_d.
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
Definition UD := former (n_st (mk_st s_form true 4 4)) dix (ids 4).
Example disks_unit : checks Gd (uunit true 4 4 dix)
  (eqv (arr star UD UD) (former (n_st (mk_st s_lift true 4 4)) dix (gen_sub n_st true 4 dix Ebd)) (one UD)) = true.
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
(* The disks with their cell c : p ; s ⇒ p ; t, base 1_{1 ; suc} at c. The entry of ! at c is
   a cell of type ≡ between 2-cells, which is in now that ends are any terms. *)
Definition one_suc := comp (var 1) (var 1) one1 (var 1) (var 3).
Definition Edc := ctx [star; star; ar 0 1; ar 1 1; star; ar 4 1; ar 0 4; ar 1 4; ar 1 4;
                       arr (ar 4 4) (comp (var 4) (var 1) (var 5) (var 4) (var 7)) (comp (var 4) (var 1) (var 5) (var 4) (var 8))].
Definition base_dc := subs [var 0; var 1; var 2; var 3; var 1; one1; var 2; var 3; var 3; unit_ (ar 1 1) one_suc].
Definition dcix := d_ctx Edc [] (d_sub base_dc d_nil).
Definition Ebdc := based n_st n_cell bare_same Kernel.multimap 4 Edc base_dc.
Example disks_c_formed : at_row (n_st (mk_st s_form true 4 4)) dcix Gd (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_c_lift_cell_c : at_row (n_st (mk_st s_lift_cell true 4 9)) dcix Ebdc (ids (len Ebdc)) = true.
Proof. vm_compute. reflexivity. Qed.
(* The cell of (lift) at the last entry takes minutes: Core/StructuresSlowExamples.v *)

(* The cells of (lift) in their usual form, derived by determination *)
Definition usual first q i ix := usual_lift_cell (K := name) n_st n_cell bare_same Kernel.multimap first q i ix.
Example usual_zero : checks Enat (usual true 1 2 (sig Enat))
  (eqv (arr star (var 0) (var 1)) (comp (var 0) U zero (var 1) lift) (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example usual_succ : checks Enat (usual true 1 3 (sig Enat))
  (eqv (arr star U (var 1)) (comp U U succ (var 1) lift) (comp U (var 1) lift (var 1) (var 3))) = true.
Proof. vm_compute. reflexivity. Qed.
Example usual_fst : checks Eprod (usual false 2 3 (sig Eprod))
  (eqv (arr star (var 2) (var 0)) (var 3) (comp (var 2) Pr pair (var 0) fst_)) = true.
Proof. vm_compute. reflexivity. Qed.

(* (unit) and (unit-β) as rows: C is any type over Γ, τ, h. At ℕ, C := [τ]_X ≡ h_X *)
Definition Cu : Ty name := eqv (arr star U (var 1)) (hd s_lift true 1 1 Enat (ids 4)) (var 4).
Definition uix := d_ctx Enat [] (d_ty Cu d_nil).
Example unit_row : at_arity (n_st (mk_st s_unit true 1 0)) uix = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_beta_row : at_arity (n_st (mk_st s_unit_beta true 1 0)) uix = true.
Proof. vm_compute. reflexivity. Qed.
(* at an entry: [τ]_s⦃h⦄ ≡ h_s, from C := ([τ]_s moved) — here the cell type at s, whose
   two ends are h_s's and which (unit) inhabits from the lift cell *)
Definition Cs : Ty name := match lookup (ucx (K := name) n_st n_cell bare_same Kernel.multimap true 1 (sig Enat) Enat) 6 with Some A => A | None => star end.
Example unit_at_s : at_arity (n_st (mk_st s_unit true 1 0)) (d_ctx Enat [] (d_ty Cs d_nil)) = true.
Proof. vm_compute. reflexivity. Qed.
(* last: A × B, C := h_X ≡ [τ]_X *)
Definition Cp : Ty name := eqv (arr star (var 2) Pr) (var 5) (hd s_lift false 2 2 Eprod (ids 5)).
Example unit_last : at_arity (n_st (mk_st s_unit false 2 0)) (d_ctx Eprod [] (d_ty Cp d_nil)) = true.
Proof. vm_compute. reflexivity. Qed.
(* the old row's name, at a carrier with the signature as index, is gone *)
Example no_old_unit : rows (n_st (mk_st s_unit true 1 1)) (sig Enat) = None.
Proof. vm_compute. reflexivity. Qed.

(* An entry of a first signature ends in a carrier, or over Γ where the base gives its value
   (S144). Over V, B and b : B → B × V, the signature (X, d : X → X × V) with the base (B, b)
   has an entry that ends in X × V, and it is refused, as it is without a base. *)
Definition over_prod (a b : Tm name) : Tm name := hd s_form false 2 2 (prod_sig (K := name)) (subs [a; b]).
Definition Eend := ctx [star; star; arr star (var 1) (over_prod (var 1) (var 0)); star; arr star (var 3) (over_prod (var 3) (var 0))].
Example open_end_refused : ctx_ok Eend = true /\ rows (n_st (mk_st s_form true 3 3)) (sig Eend) = None /\
  rows (n_st (mk_st s_form true 3 3)) (d_ctx Eend [] (d_sub (subs [var 0; var 1; var 2; var 1; var 2]) d_nil)) = None.
Proof. vm_compute. repeat split; reflexivity. Qed.
