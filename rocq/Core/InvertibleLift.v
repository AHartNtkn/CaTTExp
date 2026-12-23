(* The lift of an invertible cell (notes/fibrations-by-lifts.md, §4), by which every map to a
   groupoid is to be a fibration.

   Let φ : g ; p → f, with φ̄ : g ; p ≡ f and h : |φ̄| ≡ φ. The lift is α := g, o := φ̄, ℓ := 1_g,
   and [triv_c] : (1_g ▹ p) ; |φ̄| ≡ φ, one coherence, which contracts h and φ̄. The last entry of
   a lift is that 1_g is cocartesian: an inverse of χ(1_g) : L → R. The candidate is
   [triv_back] : R → L, given by the projections t, e and m : t ; g → e of R, since m is an
   entry of L at the end g.

   Checked, in the kernel's table: the data over the generic (φ, φ̄, h), and the types of the two
   maps. NOT here: that their composites are identities, so this is not yet a lift in the sense
   of Core/FibData.v. That needs (unit) for morphisms at L and R in Core/Structures.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples.
Import ListNotations.

Section Data.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Notation Tm := (Tm K). Local Notation v := (@var K).
Definition id_cell (T E g : Tm) : Tm := coh (ctx_of [star; star; ob 0 1]) (arr (ob 0 1) (v 2) (v 2)) (subs [T; E; g]).
(* E, X, p, T, g, f, φ, φ̄, h *)
Definition inv_cell_sig : list (Ty K) :=
  [star; star; ob 0 1; star; ob 3 0; ob 3 1; arr (ob 3 1) (comp (v 3) (v 0) (v 4) (v 1) (v 2)) (v 5); eqv (ob 3 1) (comp (v 3) (v 0) (v 4) (v 1) (v 2)) (v 5);
   eqv (arr (ob 3 1) (comp (v 3) (v 0) (v 4) (v 1) (v 2)) (v 5)) (arrow_of cell (ob 3 1) (comp (v 3) (v 0) (v 4) (v 1) (v 2)) (v 5) (v 7)) (v 6)].
Section At.
Context (E X p T g f phi ph h : Tm).
Definition triv_l : Tm := id_cell T E g.
Definition triv_c : Tm :=
  under cell [star; star; ob 0 1; star; ob 1 3; ob 0 3; arr (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5); eqv (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5);
      eqv (arr (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5)) (arrow_of cell (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 7)) (v 6)]
    (arr (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5))
    (comp2 (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (whisker (v 0) (v 1) (v 2) (v 2) (id_cell (v 0) (v 1) (v 2)) (v 3) (v 4))
       (v 5) (arrow_of cell (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 7)))
    (v 6) [T; E; g; X; p; f; phi; ph; h].
Definition triv_chi : Tm := chi st cell E X p T g g triv_l.
Definition triv_back : Tm :=
  let at_ i := cocart_head st s_gen i [E; X; p; T; g; g; triv_l] in
  at_head st s_lift false 3 3 (sig_ix out_sig) (subs [T; E; g; Ro st E X p T g g triv_l; at_ 8; at_ 9; at_ 10]).
End At.
End Data.

Local Notation v := (@var name).
Definition D : Ctx name := ctx_of (inv_cell_sig n_cell).
Definition at_generic {A} (F : Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> A) : A := F (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8).
Definition c_ := at_generic (triv_c n_cell).
Definition l_ := id_cell (v 3) (v 0) (v 4).
Definition L_ := Lo n_st (v 3) (v 0) (v 4).
Definition Ro_ := Ro n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) l_.
Definition chi_ := triv_chi n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4).
Definition back_ := triv_back n_st (v 0) (v 1) (v 2) (v 3) (v 4).
(* α = g and o = φ̄ are entries, so ℓ and c complete the first four parts of a lift of φ *)
Theorem lift_data : (ok_ctx name T D * ok_tm name T D l_ (arr (hom (v 3) (v 0)) (v 4) (v 4)) *
  ok_tm name T D c_ (lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 4) (v 7) l_))%type.
Proof.
  assert (a : ck D l_ (arr (hom (v 3) (v 0)) (v 4) (v 4)) = true) by (vm_compute; reflexivity).
  assert (b : ck D c_ (lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 4) (v 7) l_) = true) by (vm_compute; reflexivity).
  apply checks_sound in a as [w a]. apply checks_sound in b as [_ b]. repeat split; assumption.
Qed.
(* χ(1_g) : L → R, and the map back *)
Theorem lift_maps : (ok_tm name T D chi_ (hom L_ Ro_) * ok_tm name T D back_ (hom Ro_ L_))%type.
Proof. split; apply ck_tm; vm_compute; reflexivity. Qed.
(* Refused: the same c for a φ with φ̄ but without h, with φ̄ in the place of h *)
Example without_h_refused : ck D (triv_c n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 7)) (lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 4) (v 7) l_) = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions lift_data.
Print Assumptions lift_maps.
