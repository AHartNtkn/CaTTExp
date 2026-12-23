(* The lift of an invertible cell (notes/fibrations-by-lifts.md, §4), by which every map to a
   groupoid is to be a fibration.

   Let φ : g ; p → f, with φ̄ : g ; p ≡ f and h : |φ̄| ≡ φ. The lift is α := g, o := φ̄, ℓ := 1_g,
   and [triv_c] : (1_g ▹ p) ; |φ̄| ≡ φ, one coherence, which contracts h and φ̄. The map
   P : L → Q of these data has a candidate inverse R : Q → L, [triv_back], given by the
   projections t, e and a : t ; g → e of Q, since a is an entry of L at α := g.

   Checked, in the table with stand-in rows for Q (Core/FibDataExamples.v): the data, P and R have
   their types over the generic (φ, φ̄, h). NOT here: that P ; R and R ; P are identities, so
   this is not yet a lift in the sense of Core/FibData.v, whose last two entries are an inverse
   of P. That needs (unit) and cells between cells at L and Q in Core/Structures.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples.
Import ListNotations.

Section Data.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Notation Tm := (Tm K). Local Notation v := (@var K).
Definition id_cell (T E g : Tm) : Tm := coh (ctx_of [star; star; ob 0 1]) (arr (ob 0 1) (v 2) (v 2)) (subs [T; E; g]).
(* E, X, p, T, g, f, φ, φ̄, h; the first seven are the arguments of Q *)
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
Definition triv_P : Tm := P_map st cell E X p T g f phi g ph triv_l triv_c.
Definition triv_back : Tm :=
  let at_ i := below_head st s_gen i [E; X; p; T; g; f; phi] in
  at_head st s_lift false 3 3 (sig_ix out_sig) (subs [T; E; g; Qo st E X p T g f phi; at_ 8; at_ 9; at_ 10]).
End At.
End Data.

Local Notation v := (@var name).
Definition ck G t A := checks name T 60 G t A.
Definition D : Ctx name := ctx_of (inv_cell_sig n_cell).
Definition at_generic {A} (F : Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> A) : A := F (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8).
Definition c_ := at_generic (triv_c n_cell).
Definition l_ := id_cell (v 3) (v 0) (v 4).
Definition L_ := Lo n_st (v 0) (v 3) (v 4).
Definition Q_ := Qo n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6).
Definition P_ := at_generic (triv_P n_st n_cell).
Definition R_ := triv_back n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6).
(* α = g and o = φ̄ are entries, so ℓ and c complete the first four parts of a lift of φ *)
Theorem lift_data : (ok_ctx name T D * ok_tm name T D l_ (arr (hom (v 3) (v 0)) (v 4) (v 4)) *
  ok_tm name T D c_ (lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 4) (v 7) l_))%type.
Proof.
  assert (a : ck D l_ (arr (hom (v 3) (v 0)) (v 4) (v 4)) = true) by (vm_compute; reflexivity).
  assert (b : ck D c_ (lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 4) (v 7) l_) = true) by (vm_compute; reflexivity).
  apply checks_sound in a as [w a]. apply checks_sound in b as [_ b]. repeat split; assumption.
Qed.
(* P : L → Q for these parts, and R : Q → L *)
Theorem lift_maps : (ok_tm name T D P_ (hom L_ Q_) * ok_tm name T D R_ (hom Q_ L_))%type.
Proof.
  assert (a : ck D P_ (hom L_ Q_) = true) by (vm_compute; reflexivity). assert (b : ck D R_ (hom Q_ L_) = true) by (vm_compute; reflexivity).
  apply checks_sound in a as [_ a]. apply checks_sound in b as [_ b]. split; assumption.
Qed.
(* Refused: the same c for a φ with φ̄ but without h, with φ̄ in the place of h *)
Example without_h_refused : ck D (triv_c n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 7)) (lift_over n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 4) (v 7) l_) = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions lift_data.
Print Assumptions lift_maps.
