(* The component of a morphism at the family of a carrier over ⋆, in any context (S151).

   A morphism σ → τ of a signature with a carrier X over ⋆ has at X a map h_X, at the total object a map h_E over it, given by the
   cell h_E ; p_τ ≡ p_σ ; h_X, and an inverse of E_σ → h_X*E_τ, in two entries ([comp_x] of Design/OverSort.v at cartesian1 and
   cartesian2). Here: once h_X, h_E and the cell have their types, so do the two entries. This is one check in a closed context,
   [Components], and substitution. It is the step of the induction over the entries at these two entries. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.Equations Core.CoreCan Design.OverSort Design.Remembering.
Import ListNotations.
Local Notation v := (@var name). Local Notation T' := star_table.
Local Notation tm_ := (ok_tm name T'). Local Notation ty_ := (ok_ty name T').
Definition base_change : Tm name := pull n_st (v 0) (v 1) (v 2) (v 3) (v 4).
(* E′, X′, p′; X, h_X; E, h_E, p; h_E ; p′ ≡ p ; h_X; the first entry *)
Definition square_ty : Ty name := eqv (arr star (v 5) (v 1)) (comp (v 5) (v 0) (v 6) (v 1) (v 2)) (comp (v 5) (v 3) (v 7) (v 1) (v 4)).
Definition Over : Ctx name := ctx_of [star; star; arr star (v 0) (v 1); star; arr star (v 3) (v 1); star; arr star (v 5) (v 0); arr star (v 5) (v 3); square_ty].
Definition Components : Ctx name := extend Over (inverse1 (v 5) base_change).
Definition second_ty : Ty name := inverse2 n_cell (v 5) base_change (pair_ n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 9).
Lemma components_checked : remembers T' [is_ctx (extend Components second_ty)] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma components_ok : ok_ctx name T' Components * ty_ Components second_ty.
Proof. pose proof (remembers_sound T' _ components_checked) as h. inversion h as [|? ? p _]; subst. inversion p as [? w| | |]; subst. now inversion w. Qed.
Section At.
Context (G : Ctx name) (e x p sx hx se he sp sq : Tm name).
Hypothesis (de : tm_ G e star) (dx : tm_ G x star) (dp : tm_ G p (arr star e x)) (dsx : tm_ G sx star) (dhx : tm_ G hx (arr star sx x))
  (dse : tm_ G se star) (dhe : tm_ G he (arr star se e)) (dsp : tm_ G sp (arr star se sx)).
Hypothesis dsq : tm_ G sq (eqv (arr star se x) (comp se e he x p) (comp se sx sp x hx)).
Let P := pull n_st e x p sx hx.
Lemma over_sub : ok_ctx name T' G -> ok_sub name T' G (subs [e; x; p; sx; hx; se; he; sp; sq]) Over.
Proof. intros wG. repeat (apply ok_snoc; [|assumption]). constructor. Qed.
Theorem first_component : ok_ctx name T' G -> ty_ G (inverse1 se P).
Proof.
  intros wG. pose proof (fst components_ok) as w. inversion w as [|? ? wO d]; subst. exact (ty_subst name T' _ _ _ (over_sub wG) (ctx_scope _ _ _ wO) _ d).
Qed.
Theorem second_component d : ok_ctx name T' G -> tm_ G d (inverse1 se P) -> ty_ G (inverse2 n_cell se P (pair_ n_st e x p sx hx se he sp sq) d).
Proof.
  intros wG dd. refine (ty_subst name T' _ _ _ (ok_snoc _ _ _ _ _ _ _ (over_sub wG) _) (ctx_scope _ _ _ (fst components_ok)) _ (snd components_ok)). exact dd.
Qed.
End At.
Print Assumptions second_component.
