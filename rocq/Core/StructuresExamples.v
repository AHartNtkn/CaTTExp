(* Examples for Core/Structures.v: the first and the last structure, with
   naturality by contraction, beside the coherence rule for ≡, in the kernel's table. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CheckOnce Core.Contract Core.ContractInduction Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Kernel.
From CaTTExp Require Core.FibData.
Import ListNotations.
(* The kernel's table, with no definitions *)
Abbreviation name := (head Empty_set).
Abbreviation n_cell := rule.
Abbreviation n_st := structure.
Definition T : table name := bare_kernel.
Local Abbreviation rows := (term_rows name T).
Definition checks (G : Ctx name) t A := checks_once name T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx name T G * ok_tm name T G t A.
Proof. apply checks_once_sound. Qed.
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
(* The lift at a model (P, X, z, s), and its cells: zero ; [σ] ≡ z and succ ; [σ] ≡ [σ] ; s *)
Definition lift := hd s_lift true 1 1 Enat (ids 4).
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

(* (nat) and (nat-β) at C := P → B: p : P → X gives p⟨h⟩ : P → B, and p⟨1⟩ ≡ p *)
Definition CPB : Ty name := arr star (var 0) (var 4).
Definition Epar := ctx [star; ar 0 0; star; ar 0 2].
(* (nat) over a frame G = (P, Q) → Γ = (P): p : Q → X gives p⟨h⟩ : Q → B, though Q is not a
   parameter of ℕ. Refused: a source that moves, and a frame that is not a map to Γ *)
Definition framed_ix (g : list (Tm name)) (C : Ty name) : Data name := d_ctx Enat [] (d_ctx (ctx [star; star]) [] (d_sub (subs g) (d_ty C d_nil))).

(* A × B, the last structure of (X, p : X → A, p' : X → B) over parameters A, B *)
Definition Eprod := ctx [star; star; star; ar 2 0; ar 2 1].
Definition AB := ctx [star; star].
Definition Pr := hd s_form false 2 2 Eprod (ids 2).
Definition fst_ := hd s_gen false 2 3 Eprod (ids 2).
Definition pair := hd s_lift false 2 2 Eprod (ids 5).

(* Refusals. The last direction asks for sorts as sources: (X, z : P → X) has no last structure here. *)
Example no_last_from_constant : rows (n_st (mk_st s_form false 1 1)) (d_ctx (ctx [star; star; ar 0 1]) [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Lemma no_last_term G s A : ok_tm name T G (hd s_form false 1 1 (ctx [star; star; ar 0 1]) s) A -> False.
Proof. apply no_row. exact no_last_from_constant. Qed.
(* The conditions of notes/reviews/sheet-section-6-draft-check-2026-12-23.md §1.
   First, with a target over Γ: (X, z : P → X, p : X → A) has no first
   structure, so it is refused (with p first and z over A, see Core/OverObjectExamples.v). *)
Definition Ebase := ctx [star; star; star; ar 0 2; ar 2 1].
(* Covariance is a grammar. A source that is a former at the carrier in an open place, here
   ℕ over X (U at the parameter of Enat), is in it, F ::= μΔ′: a first entry may start from it,
   and (nat) accepts the signature. A last entry may not, as it is not X × K. *)
Definition Egram := ctx [star; star; arr star (hd s_form true 1 1 Enat (subs [var 1])) (var 1)].
(* The argument at a parameter may be an earlier entry: the former of Epar at X and e : X → X *)
Definition Egram' := ctx [star; star; ar 1 1; arr star (hd s_form true 2 2 Epar (subs [var 1; var 2])) (var 1)].
(* Outside the grammar: X in a place that is not open. ∀(Z ; e : ⟪Z, P⟫ → K) is formed, and it is a
   nested signature: X may stand at K, in a target of the last signature, and at P, in a source,
   X is refused in both directions and by (nat) *)
Definition Ehom := ctx [star; star; star; arr star (former (Kernel.multimap (Multimap.mm_list 0)) d_nil (subs [var 2; var 0])) (var 1)].
Definition from_hom (P V : nat) := ctx [star; star; arr star (hd s_form false 2 2 Ehom (subs [var P; var V])) (var 1)].
Definition Eexp := from_hom 1 0.
Definition Ep := ctx [star; star; ar 1 0].

(* Cell entries. First: the interval over P, (X, a b : P → X, r : a ⇒ b), which is P ⊗ ⟦D¹⟧. *)
Definition Er := ctx [star; star; ar 0 1; ar 0 1; arr (ar 0 1) (var 2) (var 3)].
Definition Ui := hd s_form true 1 1 Er (ids 1).
Definition ua := hd s_gen true 1 2 Er (ids 1).
Definition ub := hd s_gen true 1 3 Er (ids 1).
Definition ur := hd s_gen true 1 4 Er (ids 1).
(* (nat) and (nat-β) at C_r = h ; a[τ] ⇒ h ; b[τ] *)
Definition rty := arr (ar 0 1) (var 2) (var 3).

(* Last, with a cell of type ≡: the path object of A, (W, a b : W → A, r : a ≡ b) *)
Definition Ep2 := ctx [star; star; ar 1 0; ar 1 0; eqv (ar 1 0) (var 2) (var 3)].
Definition Pa := hd s_form false 1 1 Ep2 (ids 1).
Definition pa := hd s_gen false 1 2 Ep2 (ids 1).
Definition pb := hd s_gen false 1 3 Ep2 (ids 1).
Definition pr := hd s_gen false 1 4 Ep2 (ids 1).
Definition plift := hd s_lift false 1 1 Ep2 (ids 5).
Definition plc d := hd s_lift_cell false 1 d Ep2 (ids 5).

(* Ends are any terms. An identity: (X, z : P → X, s : X → X, r : 1_X ⇒ s) *)
Definition Eunit := ctx [star; star; ar 0 1; ar 1 1; arr (ar 1 1) (one (var 1)) (var 3)].
(* Composites: first, (X, z, s, r : z ; s ⇒ z) *)
Definition Ec := ctx [star; star; ar 0 1; ar 1 1; arr (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (var 3)) (var 2)].
Definition rEc := arr (ar 0 1) (comp (var 0) (var 1) (var 2) (var 1) (var 3)) (var 2).
(* Last: the lax comma of p : E → X, (W, a : W → E, b : W → X, r : a ; p ⇒ b) over E, X, p *)
Definition El := ctx [star; star; ar 0 1; star; ar 3 0; ar 3 1; arr (ar 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5)].
Definition rEl := arr (ar 3 1) (comp (var 3) (var 0) (var 4) (var 1) (var 2)) (var 5).
(* (X, f, g : X → X, r : f ; g ⇒ g ; f): C_r is h ; (τ_f ; τ_g) ⇒ h ; (τ_g ; τ_f), with
   no move of the composites *)
Definition fg := comp (var 1) (var 1) (var 2) (var 1) (var 3).
Definition gf := comp (var 1) (var 1) (var 3) (var 1) (var 2).
Definition Efg := ctx [star; star; ar 1 1; ar 1 1; arr (ar 1 1) fg gf].

(* Cells between cells. First: (X, a b : P → X, r r' : a ⇒ b, G : r ⇛ r'), which is P ⊗ ⟦D³⟧'s
   generating 3-cell over a 2-globe *)
Definition r2 := arr (ar 0 1) (var 2) (var 3).
Definition E3 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; arr r2 (var 4) (var 5)].
Definition G3 := arr r2 (var 4) (var 5).
(* Last, all of type ≡: (W, a b : W → A, r r' : a ≡ b, G : r ≡ r') over A *)
Definition p2 := eqv (ar 1 0) (var 2) (var 3).
Definition Ep3 := ctx [star; star; ar 1 0; ar 1 0; p2; p2; eqv p2 (var 4) (var 5)].
(* A directed cell between cells of type ≡, (W, a b : W → A, r r' : a ≡ b, G : r ⇛ r′), is refused
   (S130): → over ≡ is no type of the kernel, so this is no context *)
Definition Em3 := ctx [star; star; ar 1 0; ar 1 0; p2; p2; arr p2 (var 4) (var 5)].
(* Cells of dimension 4 and 5 (S133). First the globe of dimension 4 in X over P, then of
   dimension 5: every level is a pair of cells of the level below, and the last cell *)
Definition r3 := arr r2 (var 4) (var 5).
Definition r4 := arr r3 (var 6) (var 7).
Definition E4 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; r3; r3; r4].
Definition r5 := arr r4 (var 8) (var 9).
Definition E5 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; r3; r3; r4; r4; r5].
(* The shape of a truncation: directed up to dimension 3, and any two parallel cells of
   dimension 3 are equal, a cell of type ≡ at dimension 4 *)
Definition Et4 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; r3; r3; eqv r3 (var 6) (var 7)].
(* Last, all of type ≡ at dimension 4 *)
Definition p3 := eqv p2 (var 4) (var 5).
Definition Ep4 := ctx [star; star; ar 1 0; ar 1 0; p2; p2; p3; p3; eqv p3 (var 6) (var 7)].
(* → above ≡ is still refused at dimension 4 *)
Definition Em4 := ctx [star; star; ar 0 1; ar 0 1; r2; r2; eqv r2 (var 4) (var 5); eqv r2 (var 4) (var 5); arr (eqv r2 (var 4) (var 5)) (var 6) (var 7)].
(* An end of G that is not an entry: G : r ⇛ 1_a with r : a ⇒ a *)
Definition Eid := ctx [star; star; ar 0 1; arr (ar 0 1) (var 2) (var 2); arr (arr (ar 0 1) (var 2) (var 2)) (var 3) (unit_ (ar 0 1) (var 2))].
(* A horizontal composite in the ends, (X, f, g, α : f ⇒ f, β : g ⇒ g, G : α ⋆ β ⇛ α ⋆ β),
   with α ⋆ β := (α ▹ g) · (f ◃ β), since the table is Gray *)
Definition ab := comp2 (var 1) (var 1) fg fg (whiskR n_cell true (var 1) (var 1) (var 2) (var 2) (var 4) (var 1) (var 3)) fg
                   (whiskL n_cell true (var 1) (var 1) (var 2) (var 1) (var 3) (var 3) (var 5)).
Definition EG := ctx [star; star; ar 1 1; ar 1 1; arr (ar 1 1) (var 2) (var 2); arr (ar 1 1) (var 3) (var 3);
                      arr (arr (ar 1 1) fg fg) ab ab].
(* The last signature R of "a is cocartesian" (Core/FibData.v), over E, X, p, T, u, v, a : u → v:
   (W, t, e, m : t ; u → e, k : (t ; v) ; p → e ; p, r : m ▹ p ≡ ((t ◃ a) ▹ p) ; k) *)
Definition Q : Ctx name := FibData.cocart_sig (K := name).
Definition rQ : Ty name := match lookup Q 12 with Some A => A | None => star end.

(* The cells of (lift) in their usual form, derived by determination *)
Definition usual first q i ix := usual_lift_cell (K := name) n_st n_cell bare_same Kernel.multimap first q i ix.

(* (unit) and (unit-β) as rows: C is any type over Γ, τ, h. At ℕ, C := [τ]_X ≡ h_X *)
Definition Cu : Ty name := eqv (arr star U (var 1)) (hd s_lift true 1 1 Enat (ids 4)) (var 4).
Definition uix := d_ctx Enat [] (d_ty Cu d_nil).
Example unit_row : at_arity (n_st (mk_st s_unit true 1 0)) uix = true.
Proof. vm_compute. reflexivity. Qed.
(* at an entry: [τ]_s⦃h⦄ ≡ h_s, from C := ([τ]_s moved) — here the cell type at s, whose
   two ends are h_s's and which (unit) inhabits from the lift cell *)
Definition Cs : Ty name := match lookup (ucx (K := name) n_st n_cell bare_same Kernel.multimap true 1 (sig Enat) Enat) 6 with Some A => A | None => star end.
(* last: A × B, C := h_X ≡ [τ]_X *)
Definition Cp : Ty name := eqv (arr star (var 2) Pr) (var 5) (hd s_lift false 2 2 Eprod (ids 5)).

(* An entry of a first signature ends in a carrier, or puts a carrier over an object
   (Core/OverObjectExamples.v). (X, d : X → X × V) has an entry that ends in X × V and is
   refused (S144). *)
Definition over_prod (a b : Tm name) : Tm name := hd s_form false 2 2 (prod_sig (K := name)) (subs [a; b]).
Definition Eend := ctx [star; star; arr star (var 1) (over_prod (var 1) (var 0))].

(* C is no equivalence of objects, and no cell above one. With C := (A ≡ B) the row would take refl_A along any h : A → B to
   A ≡ B, so every map would be an equivalence (S147) *)
Definition nat_at q E C := rows (n_st (mk_st s_nat true q 0)) (d_ctx E [] (d_ty C d_nil)).
