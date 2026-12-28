(* Maps out of the cylinder W ⊗ D¹, and when two of them are equal. *)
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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.LaterInduction Core.BaseChange.FuseCongruent Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts.
(* The universal cell of the cylinder followed by e : F ≡ G. Over 0 W, 1 X, 2 F, 3 G : Cyl(W) → X, 4 e : F ≡ G. *)
Definition uc := cyl_ [v 0].
Definition us4 := upy [v 0].
Definition gn i := nt us4 (S i).
Definition un_ := rmy [v 0] us4.
Definition taG G := [v 1; comp (v 0) uc (gn 0) (v 1) G; comp (v 0) uc (gn 1) (v 1) G; whisker (v 0) uc (gn 0) (gn 1) (gn 2) (v 1) G].
Definition eE F G e := eqn uc (v 1) F G e.
Definition usE F G e i := pre_ (mp (v 0) uc (gn i)) (eE F G e).
Definition ctG_ := 0.
Definition wce F G e := let c := usE F G e in let k i G := comp (v 0) (v 1) (v i) (v 5) (v G) in let w G := whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v G) in let p i := pf (pre_ (mpv 0 1 i) (eqn (v 1) (v 5) (v 6) (v 7) (v 8))) in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 1 5; eqv (ob 1 5) (v 6) (v 7)] (arr (ob 0 5) (k 2 7) (k 3 7)) (cd_ (v 0) (v 5) (k 2 6) (k 3 6) (w 6) (k 2 7) (p 2) (k 3 7) (p 3)) (w 7) [v 0; uc; gn 0; gn 1; gn 2; v 1; F; G; e].
Definition fuE F G a b K := Yfuse [v 0] us4 (taG G) F (fun i => if Nat.eqb i 0 then eqn (v 0) (v 1) (lhs (usE F G (v 0) 0)) (rhs (usE F G (v 0) 0)) a else eqn (v 0) (v 1) (lhs (usE F G (v 0) 1)) (rhs (usE F G (v 0) 1)) b) K.
Definition fue F G e := fuE F G (pf (usE F G e 0)) (pf (usE F G e 1)) (wce F G e).
Definition HC := hom uc (v 1).
Definition Ul := [star; star; HC; HC; eqv HC (v 2) (v 3)].
Definition UeA := eqt_ (path (pre_ un_ (eE (v 2) (v 3) (v 4))) [fue (v 3) (v 3) (rf HC (v 3))]) (fue (v 2) (v 3) (v 4)).
Lemma Ul_ok : ok_ctx name T (ctx_of Ul). Proof. apply closed_sound. vmc. Qed.
Eval vm_compute in (closed_ok (extend (ctx_of Ul) (eq_ty (fue (v 2) (v 3) (v 4))))).
Eval vm_compute in (closed_ok (extend (ctx_of Ul) UeA)).
(* f ◃ refl and then z is z *)
Definition d0 := let f := mpv 0 1 3 in let z := eqn (v 0) (v 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5) (v 6) in
  let F := fue (v 2) (v 2) (rf HC (v 2)) in 
  under [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty z] (eq_ty z) (pf (path (pre_ f (eqn (v 1) (v 2) (v 4) (v 4) (rf (ob 1 2) (v 4)))) [z])) (v 6) [uc; uc; v 1; tm un_; v 2; rhs F; pf F].
Lemma U_e : { t & ok_tm name T (ctx_of Ul) t UeA }.
Proof. refine (JL [star; star; HC] HC (v 2) [] UeA d0 _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|apply ctm_sound; vmc]. Qed.
Definition uni1 := uniy [v 0].
Definition uT := eqv (hom uc uc) (tm un_) (one_ uc).
Eval vm_compute in (ctm (ctx_of [star]) uni1 uT).
(* e from f ◃ e, for f ≡ 1: 0 C, 1 X, 2 F, 3 G, 4 e, 5 f, 6 u : f ≡ 1, 7 h, 8 z : f ; G ≡ h, 9 m : f ; F ≡ h, 10 n : (f ◃ e) · z ≡ m *)
Definition cc f g := comp (v 0) (v 0) (v f) (v 1) (v g).
Definition Dph : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 0; eqv (ob 0 0) (v 4) (one_ (v 0)); ob 0 1; eqv (ob 0 1) (cc 4 3) (v 6); eqv (ob 0 1) (cc 4 2) (v 6)].
Definition ph_ := let f := mpv 0 0 4 in let one := one_ (v 0) in let c g := post_ (eqn (v 0) (v 0) (v 4) one (v 5)) (mpv 0 1 g) in
  pf (path (turn (one_l (mpv 0 1 2))) [turn (c 2); eqn (v 0) (v 1) (cc 4 2) (v 6) (v 8); turn (eqn (v 0) (v 1) (cc 4 3) (v 6) (v 7)); c 3; one_l (mpv 0 1 3)]).
Definition Dpe : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 0; eqv (ob 0 0) (v 5) (one_ (v 0)); ob 0 1; eqv (ob 0 1) (cc 5 3) (v 7)] ++
  let z := eqn (v 0) (v 1) (cc 5 3) (v 7) (v 8) in let b := path (pre_ (mpv 0 0 5) (eqn (v 0) (v 1) (v 2) (v 3) (v 4))) [z] in [eq_ty b; eqv (eq_ty b) (pf b) (v 9)].
Definition phe := under Dpe (eqv (ob 0 1) (v 2) (v 3)) (v 4) (subst_tm ph_ (list_sub (map v [0;1;2;3;5;6;7;8;9]))).
Lemma phe_ok : ok_tm name T (ctx_of Dpe) (phe (Row 0 11)) (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (subst_tm ph_ (list_sub (map v [0;1;2;3;5;6;7;8;9])))). Proof. apply ctm_sound. vmc. Qed.
(* 4 5 e, e′ : F ≡ G, 6 7 they agree along s and t, 8 and along i *)
Definition trF F G a b a' b' p q K := tr_ [v 0; v 1; comp (v 0) uc (gn 0) (v 1) F; comp (v 0) uc (gn 1) (v 1) F; iwh [v 0] us4 (taG G) F; nt (taG G) 1; nt (taG G) 2; nt (taG G) 3; a; b; a'; b'; p; q; K].
Definition sE i e := usE (v 2) (v 3) (v e) i.
Definition wT := eqv (arr (hom (v 0) (v 1)) (rhs (sE 0 4)) (rhs (sE 1 4))) (nicy [v 0] us4 (taG (v 3)) (v 2) (fun i => sE i 4)) (nt (taG (v 3)) 3).
Definition CUl := [star; star; HC; HC; eqv HC (v 2) (v 3); eqv HC (v 2) (v 3); eqt_ (sE 0 4) (sE 0 5); eqt_ (sE 1 4) (sE 1 5);
   eqv wT (wce (v 2) (v 3) (v 4)) (trF (v 2) (v 3) (pf (sE 0 4)) (pf (sE 1 4)) (pf (sE 0 5)) (pf (sE 1 5)) (v 6) (v 7) (wce (v 2) (v 3) (v 5)))].
Lemma CU_ok : ok_ctx name T (ctx_of CUl). Proof. apply closed_sound. vmc. Qed.
Lemma U_at e : (e = 4 \/ e = 5) -> { t & ok_tm name T (ctx_of CUl) t (subst_ty UeA (list_sub [v 0; v 1; v 2; v 3; v e])) }.
Proof. intros h. destruct U_e as [t ht]. exists (sub_ t [v 0; v 1; v 2; v 3; v e]). apply (put_in _ (ctx_of Ul) _ _ UeA _ Ul_ok ht); [destruct h as [-> | ->]; vmc|reflexivity]. Qed.
Definition cgA := [v 0; uc; gn 0; gn 1; gn 2] ++ taG (v 3) ++ [v 2; pf (sE 0 4); pf (sE 1 4); wce (v 2) (v 3) (v 4); pf (sE 0 5); v 6; pf (sE 1 5); v 7; wce (v 2) (v 3) (v 5); v 8].
Lemma CGat : { t & ok_tm name T (ctx_of CUl) t (eqt_ (fue (v 2) (v 3) (v 4)) (fue (v 2) (v 3) (v 5))) }.
Proof. destruct fuse_congruent as [t ht]. exists (sub_ t cgA). apply (put_in _ (ctx_of CGl) _ _ CGA _ CG_ok ht); [vmc|vmr]. Qed.
Lemma ok_eq G t A B : ok_tm name T G t A -> A = B -> ok_tm name T G t B. Proof. now intros h <-. Qed.
(* x ≡ y and z ≡ y give x ≡ z *)
Definition cos_ (B : Ty name) (l : list (Tm name)) := let E := eqv (ob 0 1) (v 2) (v 3) in under [star; star; ob 0 1; ob 0 1; E; E; E; eqv E (v 4) (v 5); eqv E (v 6) (v 5)] E (v 4) (v 6) l.
Definition f3 := fue (v 3) (v 3) (rf HC (v 3)).
Definition mu_ i := fue (v 2) (v 3) (v i).
Definition ue_ i := path (pre_ un_ (eE (v 2) (v 3) (v i))) [f3].
Definition co3 (e1 e2 e3 : eq_ (K := name)) p q := cos_ star [from e1; to e1; lhs e1; rhs e1; pf e1; pf e2; pf e3; p; q].
(* (univ ◃ e′) · f3 ≡ fue e *)
Definition n5_ t5 cg := co3 (ue_ 5) (mu_ 5) (mu_ 4) t5 cg.
Definition phm i n := phe [uc; v 1; v 2; v 3; v i; tm un_; uni1; rhs f3; pf f3; pf (mu_ 4); n].
Definition phv := subst_tm ph_ (list_sub [uc; v 1; v 2; v 3; tm un_; uni1; rhs f3; pf f3; pf (mu_ 4)]).
Definition cu_ t4 t5 cg := cos_ star [uc; v 1; v 2; v 3; v 4; phv; v 5; phm 4 t4; phm 5 (n5_ t5 cg)].
(* with the three given cells as entries *)
Definition CUx := CUl ++ [eqt_ (ue_ 4) (mu_ 4); eqt_ (ue_ 5) (mu_ 5); eqt_ (mu_ 4) (mu_ 5)].
Definition CUA := eqv (eqv HC (v 2) (v 3)) (v 4) (v 5).
Lemma cu_ok : ok_tm name T (ctx_of CUx) (cu_ (v 9) (v 10) (v 11)) CUA. Proof. apply ctm_sound. vmc. Qed.
Theorem out_of_cylinder_unique : { t & ok_tm name T (ctx_of CUl) t CUA }.
Proof.
  destruct (U_at 4 (or_introl eq_refl)) as [t4 h4]. destruct (U_at 5 (or_intror eq_refl)) as [t5 h5]. destruct CGat as [cg hc].
  exists (sub_ (cu_ (v 9) (v 10) (v 11)) (Row 0 9 ++ [t4; t5; cg])).
  assert (w : ok_ctx name T (ctx_of CUx)) by (apply closed_sound; vmc).
  refine (tm_subst name T _ _ _ _ (ctx_scope name T _ w) _ _ cu_ok).
  apply (args_known _ _ [9; 10; 11]); [vmc|].
  cbn [known]. repeat split; [refine (ok_eq _ _ _ _ h4 _)|refine (ok_eq _ _ _ _ h5 _)|refine (ok_eq _ _ _ _ hc _)]; vmr.
Qed.
