(* Checks of Core/PlanarRule.v: the planar case through the one coherence rule *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.PlanarRule.
Import ListNotations.

Local Abbreviation K := pname.
Local Abbreviation T := planar_table.
Definition accepts G t A := checks K T 40 G t A.
Definition typed G t := infer K T (check_premises K T 40) G t.
Definition ctx_ok G := check_ctx K T (check_premises K T 40) G.
Definition ty_ok G A := andb (ctx_ok G) (check_ty K T (check_premises K T 40) G A).
Definition c_ D A := coh_ rule D A (ids (len D)).

Definition sl (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition lst vs : Tm K := objlist mmh vs.
Definition hom vs z : Ty K := arr star (lst vs) (var z).
Definition psub a b c ts : Tm K := former (mmh (mm_psub a b c)) d_nil (sl ts).

(* x y z = 0 1 2, f : x → y (3), g : y → z (4), h : x → z (5) *)
Definition base : Ctx K := extend (extend (extend (stars 3) (hom [0] 1)) (hom [1] 2)) (hom [0] 2).
Definition gf : Tm K := psub 0 0 0 [var 1; var 0; var 2; var 4; var 3].

(* c : g ∘ f ≡ h (6): h := g ∘ f *)
Definition E : Ctx K := extend base (eqv (hom [0] 2) gf (var 5)).
Definition h_to_gf : Ty K := arr (hom [0] 2) (var 5) gf.
Example node_equal_to_composite : accepts E (c_ E h_to_gf) h_to_gf = true.
Proof. vm_compute. reflexivity. Qed.
Definition h_eq_gf : Ty K := eqv (hom [0] 2) (var 5) gf.
Example node_equal_to_composite_eqv : accepts E (c_ E h_eq_gf) h_eq_gf = true.
Proof. vm_compute. reflexivity. Qed.
Example without_the_cell_control : ty_ok base h_to_gf = true.
Proof. vm_compute. reflexivity. Qed.
Example without_the_cell_refused : accepts base (c_ base h_to_gf) h_to_gf = false.
Proof. vm_compute. reflexivity. Qed.

(* Interchange of disjoint slots, now a plain coherence *)
Definition P : Ctx K := extend (extend (extend (stars 5) (hom [0; 1] 2)) (hom [3] 0)) (hom [4] 1).
Definition g_first := psub 1 0 0 [var 3; var 1; var 4; var 2; psub 0 0 1 [var 0; var 1; var 3; var 2; var 5; var 6]; var 7].
Definition h_first := psub 0 0 1 [var 0; var 4; var 3; var 2; psub 1 0 0 [var 0; var 1; var 4; var 2; var 5; var 7]; var 6].
Definition interchange : Ty K := arr (hom [3; 4] 2) g_first h_first.
Example interchange_typed : accepts P (c_ P interchange) interchange = true.
Proof. vm_compute. reflexivity. Qed.
(* Two different nodes are not joined *)
Definition Q : Ctx K := extend (extend (stars 2) (hom [0] 1)) (hom [0] 1).
Example distinct_control : ty_ok Q (arr (hom [0] 1) (var 2) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
Example distinct_refused : accepts Q (c_ Q (arr (hom [0] 1) (var 2) (var 3))) (arr (hom [0] 1) (var 2) (var 3)) = false.
Proof. vm_compute. reflexivity. Qed.

(* ≡ between objects is now allowed, as in the ordinary rule: x, y, c : x ≡ y
   and f : x → y; the type f ⇒ f after contraction *)
Definition O : Ctx K := extend (extend (stars 2) (eqv star (var 0) (var 1))) (hom [0] 1).
Example object_eqv_accepted : accepts O (c_ O (arr (hom [0] 1) (var 3) (var 3))) (arr (hom [0] 1) (var 3) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.

(* The one-input case is the ordinary rule: the composite of a composable pair *)
Definition two : Ctx K := extend (extend (extend (stars 2) (arr star (var 0) (var 1))) star) (arr star (var 1) (var 3)).
Example ordinary_composite : accepts two (c_ two (arr star (var 0) (var 3))) (arr star (var 0) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.

(* (con-β) at a planar cell: h and c : g ∘ f ≡ h are contracted, from p : g ∘ f ⇒ g ∘ f *)
Definition fg : Ctx K := extend (extend (stars 3) (hom [0] 1)) (hom [1] 2).
Definition loop : Ty K := arr (hom [0] 2) gf gf.
Definition beta_term := con rule true E h_to_gf (ids 6).
Example planar_con_beta_typed : match typed (extend fg loop) beta_term with Some (eqv _ _ r) => eqb_tm K (same_name K T) r (var 5) | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

(* The globular half does not judge a pattern with a head it cannot read: over
   a point, CaTT's condition on t ≡ t holds whatever t is, so a list former in
   t would pass unseen. *)
Definition lpair : Tm K := former (mmh (mm_list 0)) d_nil (sl [var 0; var 0]).
Example point_globular : globular_accept (stars 1) (eqv star lpair lpair) = true.
Proof. vm_compute. reflexivity. Qed.
Example point_with_list_refused : accept (stars 1) (eqv star lpair lpair) = false.
Proof. vm_compute. reflexivity. Qed.

(* The guard is deep: a plain coherence whose own pattern is planar, nested in
   t, passes the shallow check (mixed_ty) but not the guard. *)
Definition nested : Tm K := c_ (extend (stars 3) (hom [0; 1] 2)) (hom [0; 1] 2).
Definition round : Ty K := arr star (var 0) (var 0).
Example nested_shallow : mixed_ty rule pname_eqb (eqv round nested nested) = true.
Proof. vm_compute. reflexivity. Qed.
Example nested_globular : globular_accept (stars 1) (eqv round nested nested) = true.
Proof. vm_compute. reflexivity. Qed.
Example nested_refused : accept (stars 1) (eqv round nested nested) = false.
Proof. vm_compute. reflexivity. Qed.

(* Restated from the (SLOT-coh) row of MultimapExamples.v, now as coherences.
   A list object used as one input is not read as several leaves:
   x = 0, m : (x, x ▸ x) (1), f : (x ▸ x) (2), OO := ⟪x, x⟫. *)
Definition M : Ctx K := extend (extend (stars 1) (hom [0; 0] 0)) (hom [0] 0).
Definition OO := lst [0; 0].
Definition u := psub 0 0 1 [var 0; var 0; OO; var 0; var 1; var 1].
Definition t1 := psub 1 0 0 [OO; var 0; var 0; var 0; u; var 2].
Definition fh := psub 1 0 0 [var 0; var 0; var 0; var 0; var 1; var 2].
Definition t2 := psub 0 0 1 [var 0; var 0; OO; var 0; var 1; fh].
Definition src : Tm K := former (mmh (mm_list 0)) d_nil (sl [OO; var 0]).
Definition mixed : Ty K := arr (arr star src (var 0)) t1 t2.
Example mixed_control : ty_ok M mixed = true.
Proof. vm_compute. reflexivity. Qed.
Example mixed_refused : accepts M (c_ M mixed) mixed = false.
Proof. vm_compute. reflexivity. Qed.

(* Planar substitution and L's composite agree: g : A → X, f : X → Z *)
Definition C : Ctx K := extend (extend (stars 3) (hom [0] 1)) (hom [1] 2).
Definition planar := psub 0 0 0 [var 1; var 0; var 2; var 4; var 3].
Definition ambient : Tm K := coh (chain_ctx 2) (chain_ty 2) (sl [var 0; var 1; var 3; var 2; var 4]).
Definition agree : Ty K := arr (hom [0] 2) planar ambient.
Example agree_typed : accepts C (c_ C agree) agree = true.
Proof. vm_compute. reflexivity. Qed.
