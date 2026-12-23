(* A section of F → E from a map E ↓ x → F.

   Let p : E → S have the data of Fib(S) (Core/FibData.v), x : P → S, and p ≡ y ; x for y : E → P. The
   map ζ = (1, y) : E → E ↓ x followed by S(x) : E ↓ x → E ↓ S has first component 1 and its cell over S
   is an identity, so by [transport_id] ζ ; S(x) ; α ≡ 1 ([section_return]). If e : E ↓ x → F and
   m : F → E have e ; m ≡ S(x) ; α, then ζ ; e : E → F is a section of m ([section_of]). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.OverIdentity Core.Retraction Core.PointMorphisms Core.PointTransport.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.OverIdentity Core.Retraction.
Local Notation ar := (arrow_of n_cell).
(* 1. Over Fib(S), in the order S, E, p, α, o, … of Core/Retraction.v, with x : P → S, y : E → P and p ≡ y ; x (entries 9 to 12): ζ : E → E ↓ x with components 1, y (eta1), and ζ ; S(x) ; α ≡ 1 *)
Definition XS := ext_sig (K := name) true.
Definition nE := v 1. Definition nS := v 0. Definition np := v 2.
(* the cell of a morphism of structures of ext_sig: r ≡ h ◃ r′, carried *)
Definition CnX (C : Ty name) sg ta hs ps b := former (n_st (mk_st s_nat true 5 0)) (d_ctx XS [] (d_ty C d_nil)) (list_sub (ps ++ sg ++ ta ++ hs ++ [b])).
Definition CbX (C : Ty name) sg ps b := former (n_st (mk_st s_nat_beta true 5 0)) (d_ctx XS [] (d_ty C d_nil)) (list_sub (ps ++ sg ++ [b])).
Definition tgX i := if Nat.eqb i 1 then 0 else 3.
Definition CeX i := eqv (hom (v 5) (v (tgX i))) (v (5 + i)) (comp (v 5) (v 9) (v 13) (v (tgX i)) (v (9 + i))).
Definition bX i sg ps := unit_r (nt sg 0) (nt ps (tgX i)) (nt sg i).
Definition enX i sg ta hs ps := CnX (CeX i) sg ta hs ps (bX i sg ps). Definition ebX i sg ps := CbX (CeX i) sg ps (bX i sg ps).
Definition acX i sg ta h et ps := let T0 := nt ps (tgX i) in let c := nt ps (if Nat.eqb i 1 then 2 else 4) in after_c (nt sg 0) T0 (nt sg i) (nt ta 0) h (nt ta i) (nt ps 1) c et.
Definition legX i t ps := comp (nt t 0) (nt ps (tgX i)) (nt t i) (nt ps 1) (nt ps (if Nat.eqb i 1 then 2 else 4)).
Definition carX sg ta h e1 e2 ps := let W := nt sg 0 in let V := nt ta 0 in let S0 := nt ps 1 in
  carry W S0 (legX 1 sg ps) (legX 2 sg ps) (comp W V h S0 (legX 1 ta ps)) (comp W V h S0 (legX 2 ta ps)) (acX 1 sg ta h e1 ps) (acX 2 sg ta h e2 ps) (lwhisker W V h S0 (legX 1 ta ps) (legX 2 ta ps) (nt ta 3)).
Definition CmX := let sg := Row 5 4 in let ta := Row 9 4 in let hs := Row 13 4 in let ps := Row 0 5 in
  eqv (arr (hom (v 5) (v 1)) (legX 1 sg ps) (legX 2 sg ps)) (v 8) (carX sg ta (v 13) (enX 1 sg ta hs ps) (enX 2 sg ta hs ps) ps).
Definition onX := ones 5 XS 9.
Definition bmX := let ps := Row 0 5 in let sg := Row 5 4 in let e i := enX i sg sg onX ps in let bb i := ebX i sg ps in let W := v 5 in
  base_m [W; v 1; legX 1 sg ps; legX 2 sg ps; v 8; acX 1 sg sg (unit_ star W) (e 1) ps; base_c W (v 0) (v 1) (v 2) (v 6) (e 1) (bb 1); acX 2 sg sg (unit_ star W) (e 2) ps; base_c W (v 3) (v 1) (v 4) (v 7) (e 2) (bb 2)].
Definition cellX sg ta hs ps := CnX CmX sg ta hs ps (subst_tm bmX (list_sub (ps ++ sg))).
Definition nP := v 9. Definition sE := v 10. Definition ny := v 11. Definition psE := [nE; nS; np; nP; sE].
Definition Gy : Ctx name := extend (extend (extend (extend Fi star) (hom nP nS)) (hom nE nP)) (eqv (hom nE nS) np (comp nE nP ny nS sE)).
Definition CE := Cx nE nS np nP sE.
Definition r1l := under [star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (v 5) (comp (v 0) (v 1) (v 3) (v 2) (v 4))] (ob 0 2) (comp (v 0) (v 0) (unit_ star (v 0)) (v 2) (v 5)) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) [nE; nP; nS; ny; sE; np; v 12].
Definition n1p := comp nE nE (unit_ star nE) nS np. Definition np1 := comp nE nP ny nS sE.
Definition seta := [nE; unit_ star nE; ny; ar (hom nE nS) n1p np1 r1l].
Definition eta1 := last_lift n_st 5 XS psE seta.
Definition XE := last_all n_st 5 XS psE. Definition hE := last_lifts n_st 5 XS psE seta.
Definition e1E := enX 1 seta XE hE psE. Definition e2E := enX 2 seta XE hE psE.
Definition un_ := comp CE nE (nt XE 1) nS np. Definition vn_ := comp CE nP (nt XE 2) nS sE.
Definition yu := comp nE CE eta1 nS un_. Definition yv := comp nE CE eta1 nS vn_.
Definition cunE := nt XE 3.
Definition ycun := lwhisker nE CE eta1 nS un_ vn_ cunE.
Definition acE i e := acX i seta XE eta1 e psE.
Definition carE := carX seta XE eta1 e1E e2E psE.
Definition l0E := [nE; nS; n1p; np1; r1l; carE; cellX seta XE hE psE; yu; sym_ n_cell nE nS n1p yu (acE 1 e1E); yv; sym_ n_cell nE nS np1 yv (acE 2 e2E)].
Definition c1E := moved l0E.
Definition c1E_ok := CocartesianForm.trans_ n_cell nE nS yu yv (arc nE nS yu yv c1E) (carry nE nS yu yv n1p np1 (sym_ n_cell nE nS n1p yu (acE 1 e1E)) (sym_ n_cell nE nS np1 yv (acE 2 e2E)) carE) ycun
  (moved_ok l0E) (uncarry [nE; nS; yu; yv; n1p; acE 1 e1E; np1; acE 2 e2E; ycun]).
(* the cell of S(1_S) *)
Definition sSx := [CE; nt XE 1; vn_; cunE].
Definition sxE := last_lift n_st 3 comma_sig gC sSx.
Definition hSx := last_lifts n_st 3 comma_sig gC sSx.
Definition etS := after_c CE nE (nt XE 1) TT sxE q_ nS np (endn 3 comma_sig 1 0 1 sSx Call hSx gC). Definition eeS := endn 3 comma_sig 1 0 2 sSx Call hSx gC.
Definition cuS := cell_n 3 comma_sig 1 0 2 sSx Call hSx gC.
(* W, C, T, S; y, s, w, d, uni; u, et, z, ee, cun, hc *)
Definition tt_ := comp nE CE eta1 TT sxE.
Definition ys_ i := comp (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 3) (v i).
Definition Dys : list (Ty name) := let s i := comp (v 1) (v 2) (v 5) (v 3) (v i) in [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 2 3; cl 2 3 6 7; ob 1 3; eqv (ob 1 3) (v 9) (s 6); ob 1 3; eqv (ob 1 3) (v 11) (s 7); cl 1 3 9 11].
Definition yz i := comp (v 0) (v 1) (v 4) (v 3) (v i).
Definition jo i j (e : list (Tm name)) := under [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 3; eqv (ob 1 3) (v 7) (comp (v 1) (v 2) (v 5) (v 3) (v 6))] (ob 0 3) (ys_ 6) (comp (v 0) (v 1) (v 4) (v 3) (v 7)) (map (fun k => nth k e (v 0)) [0; 1; 2; 3; 4; 5; i; j; S j]).
Definition kys := let s i := comp (v 1) (v 2) (v 5) (v 3) (v i) in let D := Dys ++ [eqv (cl 1 3 9 11) (v 13) (carry (v 1) (v 3) (v 9) (v 11) (s 6) (s 7) (v 10) (v 12) (lwhisker (v 1) (v 2) (v 5) (v 3) (v 6) (v 7) (v 8)))] in
  under D (arr (ob 0 3) (ys_ 6) (ys_ 7)) (carry (v 0) (v 3) (ys_ 6) (ys_ 7) (yz 9) (yz 11) (jo 6 9 (Row 0 14)) (jo 7 11 (Row 0 14)) (lwhisker (v 0) (v 1) (v 4) (v 3) (v 9) (v 11) (v 13)))
    (lwhisker (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 3) (v 6) (v 7) (v 8)).
Definition a14 := [nE; CE; TT; nS; eta1; sxE; qp; d_; r_; un_; etS; vn_; eeS; cunE].
Definition g1_ := comp nE TT tt_ nS qp. Definition g2_' := comp nE TT tt_ nS d_.
Definition l1E := [nE; nS; yu; yv; c1E; ycun; c1E_ok; g1_; jo 6 9 a14; g2_'; jo 7 11 a14].
Definition b0E := moved l1E.
Definition b0E_ok := CocartesianForm.trans_ n_cell nE nS g1_ g2_' (arc nE nS g1_ g2_' b0E) (carry nE nS g1_ g2_' yu yv (jo 6 9 a14) (jo 7 11 a14) ycun) (t_uni nE tt_)
  (moved_ok l1E) (kys (a14 ++ [cuS])).

Definition sG := ids_to 9 ++ [nE; tt_; b0E; b0E_ok].
Definition tG := subst_tm tid (list_sub sG).
Definition t_q := comp nE TT tt_ nE q_. Definition t_a := comp nE TT tt_ nE (v 3).
(* 2. The map E → F, and that it is a section of m *)
Definition GF : Ctx name := fold_left (@extend name) [star; hom (v 13) nE; hom CE (v 13); eqv (hom CE nE) (comp CE (v 13) (v 15) nE (v 14)) (tr nE nS np nP sE (v 3))] Gy.
Definition mE1 := mp nE CE eta1. Definition mSx := mp CE TT sxE. Definition mAl := mp TT nE (v 3). Definition mQ := mp TT nE q_. Definition mEe := mp CE (v 13) (v 15). Definition mM := mp (v 13) nE (v 14).
Definition u16 := eqn CE nE (tm (cmp mEe mM)) (tr nE nS np nP sE (v 3)) (v 16).
Definition secG := cmp mE1 mEe.
Definition tGe := eqn nE nE t_q t_a (v 17). (* tG, as an entry *)
Definition GF1 := extend GF (eq_ty tGe).
Definition lkE := lk 5 XS psE seta 6 nE. Definition lkQ := lk 3 comma_sig gC sSx 4 nE.
Definition secm := path (assoc mE1 mEe mM) [pre_ mE1 u16; turn (assoc mE1 mSx mAl); turn tGe; assoc mE1 mSx mQ; pre_ mE1 (turn lkQ); turn lkE].
Lemma Gy_ok : ok_ctx name T Gy. Proof. apply closed_sound. vmc. Qed.
Lemma sG_ok : ok_sub name T Gy (list_sub sG) Qt. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Theorem section_return : ok_tm name T Gy tG (eqv (hom nE nE) t_q t_a).
Proof. destruct transport_id as [a _]. refine (put _ _ _ _ _ _ Qt_ok sG_ok a _). vmc. Qed.
(* tG in the place of the entry 17 *)
Definition secm_t := at_last GF (pf secm) tG.
Theorem section_of : (ok_ctx name T GF * ok_tm name T GF (tm secG) (hom nE (v 13)) * ok_tm name T GF secm_t (eqv (hom nE nE) (tm (cmp secG mM)) (unit_ star nE)))%type.
Proof.
  assert (w : ok_ctx name T GF) by (apply closed_sound; vmc). assert (w1 : ok_ctx name T GF1) by (apply closed_sound; vmc).
  assert (a : ok_tm name T GF1 (pf secm) (eqv (hom nE nE) (tm (cmp secG mM)) (unit_ star nE))) by (apply ctm_sound; vmc).
  split; [split; [exact w|apply ctm_sound; vmc]|].
  refine (put_last GF (eq_ty tGe) tG _ _ _ w _ w1 a _); [|generalize tG; intros x; vm_compute; reflexivity].
  pose proof Gy_ok as w0. assert (w' : ok_ctx name T GF) by exact w. unfold GF in w' |- *. cbn [fold_left] in w' |- *.
  do 4 (apply weak1; [now inversion w'|]; apply ctx_tail in w'). exact section_return.
Qed.

Print Assumptions section_return. Print Assumptions section_of.
