(* Checks of Core/ConeLists.v in the kernel's table (Core/Kernel.v's
   bare_kernel), which has the cones on lists as the head [cone_list]: the
   residual I/I := ∀(e : (W, I ▸ I)) at the unit I of Core/Products.v, its
   evaluation (I/I, I ▸ I), and the lift on the empty list of the identity of
   I, [1_I] : ( ▸ I/I), with its cell. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Multimap Core.StructureNames Core.Structures Core.Products Core.Kernel.
From CaTTExp Require Core.ShapeInputs.
From CaTTExp Require Import Core.ConeLists.
Import ListNotations.

Local Abbreviation name := (head Empty_set).
Local Abbreviation T := bare_kernel.
Local Abbreviation n_rule := (@rule Empty_set).
Local Abbreviation n_st := (@structure Empty_set).
Local Abbreviation n_mm := (@multimap Empty_set).
Local Abbreviation n_cl := (@cone_list Empty_set).
Definition checks G t A := Typing.checks name T 60 G t A.
Definition typed G t := infer name T (check_premises name T 60) G t.
Definition tl_ := lst n_mm.
Definition cl_at b E s : Tm name := former (n_cl b) (d_ctx E [] d_nil) s.

Definition I := unit_obj n_st n_mm.
(* The signature: Γ empty, the carrier W (0), and e : ⟪W, I⟫ → I *)
Definition Eii : Ctx name := extend (extend empty star) (arr star (tl_ [var 0; I]) I).
Definition II := cl_at (cl_form 0) Eii sub_empty.
Definition ev := cl_at (cl_gen 0 0) Eii sub_empty.
Example residual_typed : (checks empty II star, checks empty ev (arr star (tl_ [II; I]) I)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* σ_d : (I ▸ I) is the identity of I, a coherence; its lift on the empty list *)
Definition id_I : Tm name := coh_ n_rule (extend empty star) (arr star (var 0) (var 0)) (sub_extend sub_empty I).
Definition one_I := cl_at (cl_lift 0 0) Eii (sub_extend sub_empty id_I).
Example lift_empty : (checks empty id_I (arr star I I), checks empty one_I (arr star (tl_ []) II)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* and its cell: ev ∘ ⟪[1_I], I⟫ ≡ 1_I *)
Example lift_empty_cell : checks empty (cl_at (cl_cell 0 0 0) Eii (sub_extend sub_empty id_I))
  (eqv (arr star (tl_ [I]) I) (after n_mm n_rule 0 [] [] [I] II I one_I ev) id_I) = true.
Proof. vm_compute. reflexivity. Qed.
(* A source with the carrier twice is no cone of this kind, in the kernel too *)
Definition Ebad : Ctx name := extend (extend empty star) (arr star (tl_ [var 0; var 0]) I).
Example twice_refused : typed empty (cl_at (cl_form 0) Ebad sub_empty) = None.
Proof. vm_compute. reflexivity. Qed.

(* ---- For (C1′): the residuals at the free object ⟦D¹⟧ of Core/ShapeInputs.v
   and their evaluations, A/⟦D¹⟧ with (A/⟦D¹⟧, ⟦D¹⟧ ▸ A) and ⟦D¹⟧\B with
   (⟦D¹⟧, ⟦D¹⟧\B ▸ B). These carry the universal arrows of □^{A|B}_m, the
   square of mix(A|B) in P(A, B) (spec/kernel-summary.md §6, "Gap"). ---- *)
Definition D1 : Tm name := ShapeInputs.disk n_st n_mm 1.
Example disk_typed : checks empty D1 star = true.
Proof. vm_compute. reflexivity. Qed.
Definition Eright : Ctx name := extend (extend (extend empty star) star) (arr star (tl_ [var 1; D1]) (var 0)).
Definition Eleft : Ctx name := extend (extend (extend empty star) star) (arr star (tl_ [D1; var 1]) (var 0)).
Definition AD := cl_at (cl_form 1) Eright (ids 1).
Definition DB := cl_at (cl_form 1) Eleft (ids 1).
Example disk_residuals : (checks (extend empty star) AD star, checks (extend empty star) DB star,
  checks (extend empty star) (cl_at (cl_gen 1 0) Eright (ids 1)) (arr star (tl_ [AD; D1]) (var 0)),
  checks (extend empty star) (cl_at (cl_gen 1 0) Eleft (ids 1)) (arr star (tl_ [D1; DB]) (var 0))) = (true, true, true, true).
Proof. vm_compute. reflexivity. Qed.
