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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.LaterInduction Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts.
(* The cell [σ] ; h ≡ [τ] depends only on the class of its components.
   tr: from K′ over u₀′, u₁′ and p : u₀ ≡ u₀′, q : u₁ ≡ u₁′, the same over u₀, u₁ *)
Definition Dtr : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; ob 0 1; cl 0 1 5 6; eqv (ob 0 1) (v 2) (v 5); eqv (ob 0 1) (v 3) (v 6); eqv (ob 0 1) (v 2) (v 5); eqv (ob 0 1) (v 3) (v 6);
  eqv (eqv (ob 0 1) (v 2) (v 5)) (v 8) (v 10); eqv (eqv (ob 0 1) (v 3) (v 6)) (v 9) (v 11); eqv (cl 0 1 5 6) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 10) (v 6) (v 11)) (v 7)].
Definition trT := eqv (cl 0 1 5 6) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 6) (v 9)) (v 7).
Definition tr_ := under Dtr (cl 0 1 5 6) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 6) (v 9)) (v 7).
Lemma tr_ok : ok_tm name T (ctx_of Dtr) (tr_ (Row 0 15)) trT. Proof. apply ctm_sound. vmc. Qed.
Definition us_ a b i := if Nat.eqb i 0 then eqn (v 0) (v 5) (comp (v 0) (v 1) (v 2) (v 5) (v 9)) (v 6) a else eqn (v 0) (v 5) (comp (v 0) (v 1) (v 3) (v 5) (v 9)) (v 7) b.
Definition KT_ a b := eqv (cl 0 5 6 7) (nicy PY s5 (Row 5 4) (v 9) (us_ a b)) (v 8).
Definition trat a b a' b' p q K := tr_ [v 0; v 5; comp (v 0) (v 1) (v 2) (v 5) (v 9); comp (v 0) (v 1) (v 3) (v 5) (v 9); iwh PY s5 (Row 5 4) (v 9); v 6; v 7; v 8; a; b; a'; b'; p; q; K].
Definition YF_ a b K := pf (Yfuse PY s5 (Row 5 4) (v 9) (us_ a b) K).
Definition YFT := eq_ty YF.
Definition u0T := eq_ty (uyv 0). Definition u1T := eq_ty (uyv 1).
(* 13 u₀′, 14 p, 15 u₁′, 16 q, 17 K′, 18 r *)
Definition CGl : list (Ty name) := MYl ++ [u0T; eqv u0T (v 10) (v 13); u1T; eqv u1T (v 11) (v 15); KT_ (v 13) (v 15); eqv (KT_ (v 10) (v 11)) (v 12) (trat (v 10) (v 11) (v 13) (v 15) (v 14) (v 16) (v 17))].
Definition CGA := eqv YFT (YF_ (v 10) (v 11) (v 12)) (YF_ (v 13) (v 15) (v 17)).
Lemma CG_ok : ok_ctx name T (ctx_of CGl). Proof. apply closed_sound. vmc. Qed.
(* stage 3: K′ ≡ K, 13 K′, 14 c *)
Definition C3l := MYl ++ [KT_ (v 10) (v 11); eqv (KT_ (v 10) (v 11)) (v 12) (v 13)].
Definition C3A := eqv YFT (YF_ (v 10) (v 11) (v 12)) (YF_ (v 10) (v 11) (v 13)).
Ltac vmr := vm_compute; reflexivity.
Lemma ids_ok G : ok_ctx name T G -> ok_sub name T G (ids (len G)) G. Proof. intros w. exact (ids_into name T G G (fun _ _ h => h) w). Qed.
Lemma at_ids G t A : ok_ctx name T G -> ok_ty name T G A -> ok_tm name T G t (subst_ty A (ids (len G))) -> ok_tm name T G t A.
Proof. intros w a h. rewrite (proj1 (subst_ids _)) in h by exact (ty_scope name T _ _ a). exact h. Qed.
Definition rf := refl_ n_cell.
(* carried along refl twice *)
Definition Dtr1 : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; ob 0 1; cl 0 1 5 6; eqv (ob 0 1) (v 2) (v 5); eqv (ob 0 1) (v 3) (v 6); trT].
Definition trr := let O := eqv (ob 0 1) in under Dtr1 trT (tr_ (Row 0 10 ++ [v 8; v 9; rf (O (v 2) (v 5)) (v 8); rf (O (v 3) (v 6)) (v 9); v 10])) (v 10).
Lemma trr_ok : ok_tm name T (ctx_of Dtr1) (trr (Row 0 11)) (eqv trT (tr_ (Row 0 10 ++ [v 8; v 9; rf (eqv (ob 0 1) (v 2) (v 5)) (v 8); rf (eqv (ob 0 1) (v 3) (v 6)) (v 9); v 10])) (v 10)). Proof. apply ctm_sound. vmc. Qed.
Theorem JL P B a zs A d : closed_ok (extend (ctx_of P) B) = true -> ctm (ctx_of P) a B = true -> last_gaps B = true ->
  closed_ok (extend (jD P B a zs) A) = true -> is_star A = false -> last_gaps A = true -> ok_tm name T (jB P B a zs) d (jA P B a zs A) -> { t & ok_tm name T (jD P B a zs) t A }.
Proof.
  intros c1 c2 lB c3 sA lA dd. apply closed_sound in c1, c3. inversion c1 as [|? ? wP dB]; subst. inversion c3 as [|? ? wD dA]; subst. apply ctm_sound in c2.
  destruct (J_later P B a zs A d wP dB c2 lB wD sA dA lA dd _ _ (ids_ok _ wD)) as [t h]. exists t. exact (at_ids _ _ _ wD dA h).
Qed.
Lemma CG3 : { t & ok_tm name T (ctx_of C3l) t C3A }.
Proof. refine (JL MYl (KT_ (v 10) (v 11)) (v 12) [] C3A (rf YFT (YF_ (v 10) (v 11) (v 12))) _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|apply ctm_sound; vmc]. Qed.
(* stage 2: 13 u₁′, 14 q, 15 K′, 16 r *)
Definition C2z (_ : unit) := [KT_ (v 10) (v 13); eqv (KT_ (v 10) (v 11)) (v 12) (trat (v 10) (v 11) (v 10) (v 13) (rf u0T (v 10)) (v 14) (v 15))].
Definition C2A := eqv YFT (YF_ (v 10) (v 11) (v 12)) (YF_ (v 10) (v 13) (v 15)).
Definition C2l := MYl ++ [u1T; eqv u1T (v 11) (v 13)] ++ C2z tt.
(* over 0-12, 13 K′, 14 r *)
Definition C2b := MYl ++ [KT_ (v 10) (v 11); eqv (KT_ (v 10) (v 11)) (v 12) (trat (v 10) (v 11) (v 10) (v 11) (rf u0T (v 10)) (rf u1T (v 11)) (v 13))].
Eval vm_compute in (map (fun i => match lookup (jB MYl u1T (v 11) (C2z tt)) i, lookup (ctx_of C2b) i with Some A, Some B => same_ty A B | _, _ => false end) (seq 0 15)).
(* x ≡ y, y ≡ z of cells W → X between f and g *)
Definition eqc := let s i := nt [v 0; v 5; v 6; v 7; v 12; trat (v 10) (v 11) (v 10) (v 11) (rf u0T (v 10)) (rf u1T (v 11)) (v 13); v 13; v 14; trr [v 0; v 5; comp (v 0) (v 1) (v 2) (v 5) (v 9); comp (v 0) (v 1) (v 3) (v 5) (v 9); iwh PY s5 (Row 5 4) (v 9); v 6; v 7; v 8; v 10; v 11; v 13]] i in
  let C := eqv (cl 0 1 2 3) (v 4) (v 5) in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; C; C; C; eqv C (v 6) (v 7); eqv C (v 7) (v 8)] (eqv (cl 0 1 2 3) (v 4) (v 5)) (v 6) (v 8) [s 0; s 1; s 2; s 3; nicy PY s5 (Row 5 4) (v 9) (us_ (v 10) (v 11)); v 8; s 4; s 5; s 6; s 7; s 8].
Lemma eqc_ok : ok_tm name T (ctx_of C2b) eqc (eqv (KT_ (v 10) (v 11)) (v 12) (v 13)). Proof. apply ctm_sound. vmc. Qed.
Lemma put_in G D l t A B : ok_ctx name T D -> ok_tm name T D t A -> args_but G D [] l = true -> subst_ty A (list_sub l) = B -> ok_tm name T G (sub_ t l) B.
Proof. intros w h a <-. refine (tm_subst name T _ _ _ _ (ctx_scope name T _ w) _ _ h). apply (args_known _ _ []); [exact a|exact tt]. Qed.
Lemma CG2 : { t & ok_tm name T (ctx_of C2l) t C2A }.
Proof.
  destruct CG3 as [t3 h3]. refine (JL MYl u1T (v 11) (C2z tt) C2A (sub_ t3 (Row 0 13 ++ [v 13; eqc])) _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|].
  apply (put_in _ (ctx_of C3l) _ _ C3A); [apply closed_sound; vmc|exact h3|vmc|vm_compute; reflexivity].
Qed.
Definition C1z := [u1T; eqv u1T (v 11) (v 15); KT_ (v 13) (v 15); eqv (KT_ (v 10) (v 11)) (v 12) (trat (v 10) (v 11) (v 13) (v 15) (v 14) (v 16) (v 17))].
Theorem fuse_congruent : { t & ok_tm name T (ctx_of CGl) t CGA }.
Proof.
  destruct CG2 as [t2 h2]. refine (JL MYl u0T (v 10) C1z CGA t2 _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|].
  assert (e1 : jB MYl u0T (v 10) C1z = ctx_of C2l) by (vm_compute; reflexivity). assert (e2 : jA MYl u0T (v 10) C1z CGA = C2A) by (vm_compute; reflexivity).
  rewrite e1, e2. exact h2.
Qed.
