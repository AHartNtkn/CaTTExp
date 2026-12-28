(* Refused premises of (fill) (Core/Fill.v). The point of the first two is the cell h of
   Lifts(g): a filling has to lie over the given point, with its sphere. A refusal says that the rule does not take
   that premise as it is. It does not say that Inv(f) cannot be derived from it in another way. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.MultimapStructures Core.Kernel Core.Desc Core.FibData Core.Equations Core.LastLifts Core.MultimapStructuresExamples Core.Fill.
From CaTTExp Require Core.FillFormers Core.FillGap.
Import ListNotations.
Local Abbreviation K := Fill.K. Local Abbreviation T := Fill.T.
Local Notation v := (@var K). Local Notation v0 := (@var mhead).
Local Abbreviation checks := Fill.checks. Local Abbreviation ctx := Fill.ctx.
Local Ltac refused := vm_cast_no_check (eq_refl (true, false)).

(* 1. Lifts(g) without h, with its map gap_w from G × ℕ and the map Lifts(g) → Lifts_w(g) that forgets h:
   a point y of H and a sphere of points of G that need not lie over y *)
Definition Eweak := Brep.take 10 FillFormers.Elift.
Definition Lw := at_head m_st s_form false 6 6 (sig_ix Eweak) (list_sub FillGap.par).
Definition gapw := let P := FillGap.GN in let x := mp P FillGap.G (FillGap.prs 3) in let j := FillGap.prs 4 in
  last_lift m_st 6 Eweak FillGap.par [P; tm (cmp x FillGap.g_); j; tm (cmp (FillGap.cod_ P j) x)].
Definition forget := last_lift m_st 6 Eweak FillGap.par [FillGap.L; FillGap.ugen 7; FillGap.ugen 8; FillGap.ugen 9].
Example weak_parts : (MultimapStructuresExamples.checks FillGap.Gc Lw star, MultimapStructuresExamples.checks FillGap.Gc gapw (hom FillGap.GN Lw),
  MultimapStructuresExamples.checks FillGap.Gc forget (hom FillGap.L Lw)) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
(* a term of Core/FillGap.v at S, ℕ, p and g : G → H *)
Definition at_g (t G H g : Tm K) : Tm K := subst_tm t (subs (SN ++ [G; H; v 0; g])).
Definition LwC := at_g Lw CX CY Cf. Definition gapwC := at_g gapw CX CY Cf. Definition forgetC := at_g forget CX CY Cf.
Definition GNC := GN CX. Definition LC := Lifts CX CY Cf.
Definition ImW := Im GNC LwC gapwC. Definition toW := im im_to GNC LwC gapwC.
(* a premise Inv(t : A → B) in place of the one of (fill), and the rule applied to it *)
Definition with_premise (A B t : Tm K) : Ctx K := ctx [star; star; ob 0 1; eqv star A B; eqv (hom A B) (bar_ A B (v 3)) t].
Definition rule_at (G : Ctx K) := checks G (fill_at fill_c v5) (eqv star (v 0) (v 1)).
Example no_sphere_cell_refused : (ctx_ok (with_premise ImW LwC toW), rule_at (with_premise ImW LwC toW)) = (true, false).
Proof. refused. Qed.
(* 2. The weak wording: a point y with a sphere of lifts of y, so with h, is asked only to have a point x of G
   over y whose constant sphere is the given one in G, with nothing said over y. That is Inv(P → Lifts(g)), for P the
   base change of Im(gap_w) → Lifts_w(g) along Lifts(g) → Lifts_w(g). It holds at
   ⊤ → S¹, which is not invertible: two cubes of ⊤ of one dimension are joined, and every cube of S¹ is merely
   a constant one. (This last sentence is argued here, not checked.) *)
Notation st := (@structure Empty_set).
Definition Pw := pull st ImW LwC toW LC forgetC. Definition prw := p_down st ImW LwC toW LC forgetC.
Example weak_wording_refused : (ctx_ok (with_premise Pw LC prw), rule_at (with_premise Pw LC prw)) = (true, false).
Proof. refused. Qed.
(* 3. The premise at f itself, and not at Cube(f) *)
Definition at_f (t : Tm K -> Tm K -> Tm K -> Tm K) := t (v 0) (v 1) (v 2).
Example at_f_refused : (ctx_ok (with_premise (at_f ImG) (at_f Lifts) (at_f toG)), rule_at (with_premise (at_f ImG) (at_f Lifts) (at_f toG))) = (true, false).
Proof. refused. Qed.
(* 4. An arrow Im → Lifts where c : Im ≡ Lifts is asked *)
Definition arrow_c : Ctx K := ctx [star; star; ob 0 1; hom (ImG CX CY Cf) LC; eqv (hom (ImG CX CY Cf) LC) (v 3) (toG CX CY Cf)].
Example arrow_refused : (ctx_ok arrow_c, rule_at arrow_c) = (true, false).
Proof. refused. Qed.
(* 5. A point of Lifts(g) is not given by a sphere l over another point y′ of H than y *)
Definition other : Ctx mhead := extend FillFormers.Elift (hom (v0 6) (v0 4)).
Definition point_at y := last_lift m_st 6 FillFormers.Elift (map v0 (seq 0 6)) [v0 6; y; v0 8; v0 9; v0 10].
Definition point_ok y := MultimapStructuresExamples.checks other (point_at y) (hom (v0 6) (at_head m_st s_form false 6 6 (sig_ix FillFormers.Elift) (ids 6))).
Example other_point_refused : (point_ok (v0 7), point_ok (v0 11)) = (true, false).
Proof. refused. Qed.
