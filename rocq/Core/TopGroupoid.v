(* ⊤ is a groupoid, and every A → ⊤ is a fibration (notes/fibrations-by-lifts.md §4).

   ⊤ is the last structure of the signature with one carrier and nothing else, so (unit) gives
   f ≡ ! for f : V → ⊤ ([top_eq]). That says nothing about cells between maps to ⊤. For those,
   a cell α : a → b between maps W → ⊤ is read as a multimap [α] : (W, ⟦D¹⟧ ▸ ⊤) by (shape),
   and (unit) is used at V := ⟪W, ⟦D¹⟧⟫, the list as one object. Write R₀, R₁, R₂ for the restrictions of a map
   (W, ⟦D¹⟧ ▸ ⊤) to the two points and the arrow.
     - Every κ : f ≡ g between maps to ⊤ is f ≡ ! ≡ g ([top_prop]), by induction on κ.
     - |R₀(f) ≡ ! ≡ R₁(f)| ≡ R₂(f) for every f ([every]): f is joined to the image of an
       identity cell, and there it follows from the cells of (shape).
     - At f := [α] this gives ᾱ : a ≡ b with |ᾱ| ≡ α ([top_cells]).
   So ⊤ has the datum `grpd1` ([top_groupoid]), and Core/GroupoidFibrations.v applies
   ([every_object]). Everything is checked in the kernel's table. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.CarrierData Core.Multimap Core.ShapeInputs Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.InvertibleLiftEquiv Core.GroupoidFibrations.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Definition n_mm := @Kernel.multimap Empty_set.
Definition n_sh := @Kernel.shape Empty_set.
Definition top_ : Tm name := top n_st.
Definition bang_ (V : Tm name) : Tm name := bang n_st V.
(* f ≡ ! for f : V → ⊤, by (unit) *)
Definition top_eq (V f : Tm name) : Tm name :=
  former (n_st (mk_st s_unit false 0 0)) (d_ctx (ctx_of [star]) [] (d_ty (eqv (hom (v 0) top_) (v 1) (bang_ (v 0))) d_nil)) (list_sub [V; f; refl_ n_cell (hom V top_) (bang_ V)]).
(* f ≡ ! ≡ g *)
Definition tr2 (a b f g h x y : Tm name) := under [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 4); eqv (ob 0 1) (v 3) (v 4)] (ob 0 1) (v 2) (v 3) [a; b; f; g; h; x; y].
Definition top_cc (V f g : Tm name) := tr2 V top_ f g (bang_ V) (top_eq V f) (top_eq V g).
(* every κ : f ≡ g is this one *)
Definition P2 := ctx_of [star; hom (v 0) top_].
Definition top_prop (V f g kap : Tm name) : Tm name :=
  ind n_cell P2 (hom (v 0) top_) (v 1) (eqv (eqv (hom (v 0) top_) (v 1) (v 2)) (v 3) (top_cc (v 0) (v 1) (v 2))) false
    (list_sub [V; f; g; kap; under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (eqv (ob 0 1) (v 2) (v 2)) (refl_ n_cell (ob 0 1) (v 2)) (tr2 (v 0) (v 1) (v 2) (v 2) (v 3) (v 4) (v 4)) [V; top_; f; bang_ V; top_eq V f]]).
(* maps (W, D¹ ▸ ⊤) and their restrictions *)
Definition VD (W : Tm name) := subst_tm (XDY n_st n_mm 1 0 1) (list_sub [W]).
Definition Rr (W f : Tm name) (e : nat) := subst_tm (restr n_st n_mm n_cell 1 0 1 (v 2) e) (list_sub [W; top_; f]).
Definition lf (W a b al : Tm name) := former (n_sh (sh_lift 1 1 0)) d_nil (list_sub [W; top_; a; b; al]).
Definition kp (W a b al : Tm name) e := former (n_sh (sh_cell 1 1 0 e)) d_nil (list_sub [W; top_; a; b; al]).
Definition Q1 := ctx_of [star; hom (v 0) top_; hom (v 0) top_; arr (hom (v 0) top_) (v 1) (v 2)].
Definition mv1 (a b x x' k y y' k' m : Tm name) := ShapeInputs.move n_mm n_cell 1 [a; b; x; x'; k; y; y'; k'] m.
(* S(f): |R₀ ≡ ! ≡ R₁| ≡ R₂ *)
Definition ar_ W f g c := arrow_of n_cell (hom W top_) f g c.
Definition S_ (W f : Tm name) : Ty name := eqv (arr (hom W top_) (Rr W f 0) (Rr W f 1)) (ar_ W (Rr W f 0) (Rr W f 1) (top_cc W (Rr W f 0) (Rr W f 1))) (Rr W f 2).
(* at [1_w] *)
Definition idc (W f : Tm name) := unit_ (hom W top_) f.
(* r₀ ≡ u, r₁ ≡ v and z : u → v give r₀ → r₁ *)
Definition carry2 (a b r0 r1 u w k0 k1 z : Tm name) := comp2 a b r0 u (arrow_of n_cell (hom a b) r0 u k0) r1 (comp2 a b u w z r1 (arrow_of n_cell (hom a b) w r1 (sym_ n_cell a b r1 w k1))).
Definition unmove := under [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 4); eqv (ob 0 1) (v 3) (v 5); cl 0 1 2 3; cl 0 1 4 5;
    eqv (cl 0 1 4 5) (mv1 (v 0) (v 1) (v 2) (v 4) (v 6) (v 3) (v 5) (v 7) (v 8)) (v 9)]
  (cl 0 1 2 3) (v 8) (carry2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9)).
Definition carry_one := under [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 4); eqv (ob 0 1) (v 3) (v 4);
    eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (tr2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7)]
  (cl 0 1 2 3) (carry2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) (v 5) (v 6) (unit_ (ob 0 1) (v 4))) (arrow_of n_cell (ob 0 1) (v 2) (v 3) (v 7)).
Definition flip2 := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5); eqv (cl 0 1 2 3) (v 5) (v 6)] (cl 0 1 2 3) (v 6) (v 4).
Definition base (W w : Tm name) : Tm name := let f := lf W w w (idc W w) in let k := kp W w w (idc W w) in let r0 := Rr W f 0 in let r1 := Rr W f 1 in
  let kk := tr2 W top_ r0 r1 w (k 0) (k 1) in let d := top_cc W r0 r1 in
  flip2 [W; top_; r0; r1; Rr W f 2; carry2 W top_ r0 r1 w w (k 0) (k 1) (idc W w); ar_ W r0 r1 d;
    unmove [W; top_; r0; r1; w; w; k 0; k 1; Rr W f 2; idc W w; k 2]; carry_one [W; top_; r0; r1; w; k 0; k 1; d; top_prop W r0 r1 kk]].
(* at every f *)
Definition every (W f : Tm name) : Tm name := let w := bang_ (v 0) in let f0 := lf (v 0) w w (idc (v 0) w) in
  ind n_cell (ctx_of [star]) (hom (VD (v 0)) top_) f0 (S_ (v 0) (v 1)) false
   (list_sub [W; f; top_cc (VD W) (subst_tm f0 (list_sub [W])) f; base W (bang_ W)]).
Definition De : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 4); eqv (ob 0 1) (v 3) (v 5); eqv (ob 0 1) (v 2) (v 3);
  cl 0 1 2 3; eqv (cl 0 1 2 3) (arrow_of n_cell (ob 0 1) (v 2) (v 3) (v 8)) (v 9); cl 0 1 4 5; eqv (cl 0 1 4 5) (mv1 (v 0) (v 1) (v 2) (v 4) (v 6) (v 3) (v 5) (v 7) (v 9)) (v 11)].
Definition tbar_ s := under (firstn 9 De) (ob 0 1) (v 4) (v 5) s.
Definition targs (W a b al : Tm name) := let f := lf W a b al in let k := kp W a b al in [W; top_; Rr W f 0; Rr W f 1; a; b; k 0; k 1; top_cc W (Rr W f 0) (Rr W f 1); Rr W f 2; every W f; al; k 2].
Definition tbar W a b al := tbar_ (firstn 9 (targs W a b al)).
Definition teq W a b al := under De (cl 0 1 4 5) (arrow_of n_cell (ob 0 1) (v 4) (v 5) (tbar_ (map v (seq 0 9)))) (v 11) (targs W a b al).
Local Ltac computed := apply ck_tm; vm_cast_no_check (eq_refl true).
Theorem top_cells : (ok_ctx name T Q1 * ok_tm name T Q1 (tbar (v 0) (v 1) (v 2) (v 3)) (eqv (hom (v 0) top_) (v 1) (v 2)) *
  ok_tm name T Q1 (teq (v 0) (v 1) (v 2) (v 3)) (eqv (arr (hom (v 0) top_) (v 1) (v 2)) (arrow_of n_cell (hom (v 0) top_) (v 1) (v 2) (tbar (v 0) (v 1) (v 2) (v 3))) (v 3)))%type.
Proof. repeat split; [apply ctx_checked; vm_compute; reflexivity|computed|computed]. Qed.
Definition top_args := [cot n_st top_; end_a n_st top_; end_b n_st top_; ucell n_st top_].
Definition top_c := subst_tm (tbar (v 0) (v 1) (v 2) (v 3)) (list_sub top_args).
Definition top_r := subst_tm (teq (v 0) (v 1) (v 2) (v 3)) (list_sub top_args).
(* ⊤, c, r as an object with the datum of a groupoid *)
Theorem top_groupoid : ok_sub name T empty (list_sub [top_; top_c; top_r]) (ctx_of [star; datum_c n_st (v 0); datum_r n_st n_cell (v 0) 1]).
Proof. unfold list_sub, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|apply ck_tm; vm_compute; reflexivity]). constructor. Qed.
Definition over_top : Sub name := list_sub [top_; top_c; top_r; v 0; bang_ (v 0)].
Theorem every_object : ok_sub name T (ctx_of [star]) (compose fibration over_top) F.
Proof.
  assert (d : ok_sub name T (ctx_of [star]) over_top Ge).
  { unfold over_top, Ge, list_sub, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|apply ck_tm; vm_compute; reflexivity]). constructor. }
  assert (wG : ok_ctx name T Ge) by (apply ctx_checked; vm_compute; reflexivity).
  exact (sub_subst name T Ge _ _ d (ctx_scope name T Ge wG) _ _ groupoid_fibration (ctx_scope name T F fib_ok)).
Qed.
(* It is a fibration A → ⊤ *)
Example every_object_map : map (sub_lookup (compose fibration over_top)) [0; 1; 2] = [top_; v 0; bang_ (v 0)].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions top_groupoid.
Print Assumptions every_object.
