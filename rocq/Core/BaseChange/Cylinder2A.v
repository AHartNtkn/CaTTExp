(* Maps out of the object D with two parallel arrows on W, and when two of them are equal. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.CylinderArrow Core.BaseChange.Cylinder2 Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts.
(* The same along the arrow a. KK: from the raw component *)
Definition KDr a (ps sg ta hs : list (Tm name)) := let ar := ard a ps sg ta hs in let raw := subst_tm (lhs_of (Dy a)) ar in let n := nicd a ps sg ta (nt hs 0) (usd ps sg ta hs) in
  let W := nt ps 0 in let X := nt ta 0 in trc W X (nt ta 1) (nt ta 2) n raw (nt ta (3 + a)) (csd W X (nt ta 1) (nt ta 2) raw n (subst_tm (RSd a) ar)) (nt hs (3 + a)).
Definition qad a ps sg ta h (us : nat -> eq_ (K := name)) KK := [nt ps 0; cyd ps; nt (upd ps) 1; nt (upd ps) 2; nt (upd ps) (3 + a); nt sg 0; recd ps sg; nt sg 1; nt sg 2; nt sg (3 + a); pf (ld_ ps sg 0); pf (ld_ ps sg 1); lcdc a ps sg;
   nt ta 0; h; recd ps ta; nt ta 1; nt ta 2; nt ta (3 + a); pf (ld_ ps ta 0); pf (ld_ ps ta 1); lcdc a ps ta; pf (us 0); pf (us 1); KK].
Definition ield a ps sg ta h (us : nat -> eq_ (K := name)) f a0 a1 := ie_ [nt ps 0; cyd ps; nt (upd ps) 1; nt (upd ps) 2; nt (upd ps) (3 + a); nt ta 0; tm (cmp (rmd ps sg) (mp (nt sg 0) (nt ta 0) h)); recd ps ta; f; pf (aRd ps sg ta h 0 (us 0)); a0; pf (aRd ps sg ta h 1 (us 1)); a1].
Definition ityd a ps sg ta h us KK := let q := qad a ps sg ta h us KK in eqv (subst_ty Bq (list_sub q)) (subst_tm Lq (list_sub q)) (subst_tm Rq (list_sub q)).
Definition gQd a ps sg ta hs := qad a ps sg ta (nt hs 0) (usd ps sg ta hs) (KDr a ps sg ta hs).
Definition aCd a := let us := usd PY s6 t7 h7 in let K := KDr a PY s6 t7 h7 in eqv (ityd a PY s6 t7 (v 11) us K) (ield a PY s6 t7 (v 11) us (pf (fud PY s6 t7 h7)) (aD 0) (aD 1)) (subst_tm QQ (list_sub (gQd a PY s6 t7 h7))).
Definition MgD : Ctx name := ncx n_st n_cell Kernel.bare_same Kernel.multimap 1 DY 6.
(* the base at the units *)
Definition RSb a := kn_beta 1 (over_frame (eD (4 + a)) (A4d a) (Dy a)) (Row 0 (5 + a) ++ [based a]).
Definition RSa1 a := subst_tm (RSd a) (ard a PY s6 s6 onD).
Definition rawb a := lhs_of (Dy1_ a). Definition n1d a := nicd a PY s6 s6 (nt onD 0) (usd PY s6 s6 onD).
Definition hKd a := hK_ [v 0; v 1; v 2; v 3; rawb a; v (4 + a); n1d a; nbd a; ny1d a; RSa1 a; RSb a].
Definition KKb a := KDr a PY s6 s6 onD.
Definition aD1 i := subst_tm (aD i) (list_sub (Row 0 6 ++ Row 1 5 ++ onD)).
Definition aDbt i := kn_beta 1 (d_ctx DY [] (d_ty (acd i) d_nil)) (Row 0 6 ++ [adb i]).
Definition ud1 i := pf (usd PY s6 s6 onD i).
Definition bIld a := [v 0; cyd PY; nt (upd PY) 1; nt (upd PY) 2; nt (upd PY) (3 + a); v 1; recd PY s6; v 2; v 3; v (4 + a); pf (ld_ PY s6 0); pf (ld_ PY s6 1); lcdc a PY s6; fd1; fd2; ud1 0; udy1g 2; ud1 1; udy1g 3; KKb a; hKd a; aD1 0; aDbt 0; aD1 1; aDbt 1].
Definition aIbd a := bI (bIld a).
Definition aCd1 a := subst_ty (aCd a) (list_sub (Row 0 6 ++ Row 1 5 ++ onD)).
Definition aId a := former (n_st (mk_st s_nat true 1 0)) (d_ctx DY [] (d_ty (aCd a) d_nil)) (list_sub (Row 0 16 ++ [aIbd a])).
Section At.
Context (a : nat) (ps sg ta : list (Tm name)) (h : Tm name) (us : nat -> eq_ (K := name)) (KK : nat -> Tm name).
Let hs := hs5d ps sg ta h us KK. Let hs3 := hs3d ps sg ta h us.
Let W := nt ps 0. Let X := nt ta 0.
Definition revd i := let u := us i in csp (from u) (to u) (lhs u) (rhs u) (pf (u2d ps sg ta h us i)) (pf u) (uod ps sg ta h us i).
Let g3a := match QQ with former _ _ s => (fix go (s : Sub name) := match s with sub_empty => [] | sub_extend s t => go s ++ [subst_tm t (list_sub (qad a ps sg ta h us (KK a)))] end) s | _ => [] end.
Definition krd := let u0 := us 0 in let u1 := us 1 in kr_ [W; X; lhs u0; lhs u1; iwd a ps sg ta h; nt ta 1; pf u0; nt ta 2; pf u1; pf (u2d ps sg ta h us 0); uod ps sg ta h us 0; pf (u2d ps sg ta h us 1); uod ps sg ta h us 1;
   subst_tm (lhs_of (Dy a)) (ard a ps sg ta hs); subst_tm (RSd a) (ard a ps sg ta hs); nt ta (3 + a); KK a].
Definition l29d := g3a ++ [pf (u2d ps sg ta h us 0); revd 0; pf (u2d ps sg ta h us 1); revd 1; KDr a ps sg ta hs; krd].
Definition C0d := sub_ cp0 l29d. Definition C1d := sub_ cp1 l29d.
Definition argd := list_sub (ps ++ sg ++ ta ++ hs).
Let f := fud ps sg ta hs.
Definition l17d := let F := lhs f in let G := rhs f in [W; cyd ps; nt (upd ps) 1; nt (upd ps) 2; nt (upd ps) (3 + a); X; F; G; pf f; pf (aRd ps sg ta h 0 (usd ps sg ta hs 0)); subst_tm (aD 0) argd; pf (aRd ps sg ta h 1 (usd ps sg ta hs 1)); subst_tm (aD 1) argd;
   pf (aRd ps sg ta h 0 (us 0)); C0d; pf (aRd ps sg ta h 1 (us 1)); C1d].
Definition dGa i := let j := if Nat.eqb i 0 then 2 else 3 in nt (match iee with former _ _ s => (fix go (s : Sub name) := match s with sub_empty => [] | sub_extend s t => go s ++ [subst_tm t (list_sub l17d)] end) s | _ => [] end) (if Nat.eqb i 0 then 10 else 12).
Definition dGt i := eqt_ (pre_ (lgd ps i) (Dfuse ps sg ta h us KK)) (aRd ps sg ta h i (us i)).
Definition dGI := jn_ [W; X; subst_tm (io 7) (list_sub l17d); subst_tm (jo 7) (list_sub l17d); sub_ (cdi 13 15) l17d; sub_ (cdi 9 11) l17d; sub_ (iw_ 7) l17d; sub_ cg1 l17d; sub_ (ie_ (vs 0 13)) l17d; sub_ g3' l29d; subst_tm (aId a) argd; sub_ iee l17d; E1 l17d; sub_ (g3 (vs 0 23)) l29d; E2 l29d].
Definition dGIt := eqv (ityd a ps sg ta h us (KK a)) (ield a ps sg ta h us (pf f) (dGa 0) (dGa 1)) (subst_tm QQ (list_sub (qad a ps sg ta h us (KK a)))).
End At.
Definition uDA {A} (F : list (Tm name) -> list (Tm name) -> list (Tm name) -> Tm name -> (nat -> eq_ (K := name)) -> (nat -> Tm name) -> A) := F PY s6 t7 (v 11) udv KKv.
