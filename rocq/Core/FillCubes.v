(* Cube detection from (fill) (spec/kernel-summary.md §11): Inv(Cube(f)) ⟹ Inv(f), for f : X → Y
   ([cubes_from_fill]), as two terms over X, Y, f, c : Cube(X) ≡ Cube(Y), r : |c| ≡ Cube(f), in the table of Core/Fill.v.
   So (cubes), which was assumption 10 before, is not a rule of its own.
   Proof. gap(Cube(f)) has a section (Core/FillGap.v), so the map from its image is invertible
   (Core/FillImage.v), which is the premise of (fill). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.Kernel Core.FibData Core.Equations Core.Fill Core.FillImage.
From CaTTExp Require Core.FillFormers Core.FillGap.
Import ListNotations.
Local Abbreviation K := Fill.K. Local Abbreviation T := Fill.T.
Local Notation Tm := (Tm K). Local Notation v := (@var K).
Local Ltac vmc := vm_cast_no_check (eq_refl true).
Local Abbreviation okt := (ok_tm K T).
(* a term checked in a context that is known *)
Definition ctm (G : Ctx K) t A := is_type K T (infer K T (check_premises K T 60) G t) A.
Lemma ctm_sound G t A : ctm G t A = true -> okt G t A.
Proof. intros e. apply (infer_sound _ _ _ (check_premises_sound K T 60)). exact (is_type_sound _ _ _ _ e). Qed.
Lemma at_ G D s t A B : ok_ctx K T D -> ok_sub K T G s D -> okt D t A -> subst_ty A s = B -> okt G (subst_tm t s) B.
Proof. intros w ds d <-. exact (tm_subst K T D G s ds (ctx_scope K T D w) t A d). Qed.
Definition same_ty (A B : Ty K) := is_type K T (Some A) B.
Lemma ok_as G t A B : okt G t A -> same_ty A B = true -> okt G t B.
Proof. intros d e. unfold same_ty in e. apply is_type_sound in e. injection e as <-. exact d. Qed.
Definition Fc : Ctx K := in_ctx (ctx_of FillGap.Fc).
Definition eps := in_tm (pf FillGap.eps).
Definition epsT : Ty K := in_ty (eqv (hom FillGap.L FillGap.L) (comp FillGap.L FillGap.GN FillGap.sect FillGap.L FillGap.gap) (unit_ star FillGap.L)).
Lemma eps_ok : checks Fc eps epsT = true. Proof. vmc. Qed.
Lemma sect_ok : checks Fc (in_tm FillGap.sect) (in_ty (hom FillGap.L FillGap.GN)) = true. Proof. vmc. Qed.
Definition Gam : Ctx K := ctx [star; star; ob 0 1; eqv star CX CY; eqv (hom CX CY) (bar_ CX CY (v 3)) Cf].
Lemma Gam_ok : ok_ctx K T Gam.
Proof. apply (check_ctx_sound K T (check_premises K T 60) (check_premises_sound K T 60)). vmc. Qed.
Definition toF : Sub K := subs (SN ++ [CX; CY; v 3; Cf; v 4]).
Lemma snoc G s D t A : ok_sub K T G s D -> okt G t (subst_ty A s) -> ok_sub K T G (sub_extend s t) (extend D A).
Proof. intros. now constructor. Qed.
Lemma toF_ok : ok_sub K T Gam toF Fc.
Proof.
  unfold toF, SN, Fc, FillGap.Fc. cbn [map app subs fold_left ctx_of in_ctx].
  repeat (apply snoc; [|apply ctm_sound; vmc]). constructor.
Qed.
Lemma Fc_ok : ok_ctx K T Fc. Proof. exact (fst (accepted _ _ _ eps_ok)). Qed.
Definition sectC := subst_tm (in_tm FillGap.sect) toF. Definition epsC := subst_tm eps toF.
Definition GNC := GN CX CY Cf. Definition LC := Lifts CX CY Cf. Definition gapC := gap CX CY Cf.
Lemma sectC_ok : okt Gam sectC (hom LC GNC).
Proof. refine (at_ _ _ _ _ _ _ Fc_ok toF_ok (snd (accepted _ _ _ sect_ok)) _). vm_compute. reflexivity. Qed.
Lemma epsC_ok : okt Gam epsC (eqv (hom LC LC) (comp LC GNC sectC LC gapC) (unit_ star LC)).
Proof. refine (at_ _ _ _ _ _ _ Fc_ok toF_ok (snd (accepted _ _ _ eps_ok)) _). vm_compute. reflexivity. Qed.
Definition toD : Sub K := subs [GNC; LC; gapC; sectC; epsC].
Lemma gapC_ok : okt Gam gapC (hom GNC LC). Proof. apply ctm_sound. vmc. Qed.
Lemma toD_ok : ok_sub K T Gam toD Dim.
Proof.
  unfold toD, Dim, ctx. cbn [subs fold_left ctx_of].
  apply snoc; [apply snoc; [apply snoc; [apply snoc; [apply snoc; [constructor|]|]|]|]|].
  - apply ctm_sound. vmc.
  - apply ctm_sound. vmc.
  - exact gapC_ok.
  - exact sectC_ok.
  - exact epsC_ok.
Qed.
Definition inC := subst_tm inv_c toD. Definition inD := subst_tm inv_d toD.
Lemma Dim_ok : ok_ctx K T Dim. Proof. exact (fst (accepted _ _ _ inv_c_ok)). Qed.
Lemma inC_ok : okt Gam inC (eqv star (ImG CX CY Cf) LC).
Proof. refine (at_ _ _ _ _ _ _ Dim_ok toD_ok (snd (accepted _ _ _ inv_c_ok)) _). reflexivity. Qed.
Lemma inD_ok : okt Gam inD (eqv (hom (ImG CX CY Cf) LC) (bar_ (ImG CX CY Cf) LC inC) (toG CX CY Cf)).
Proof. refine (at_ _ _ _ _ _ _ Dim_ok toD_ok (snd (accepted _ _ _ inv_d_ok)) _). reflexivity. Qed.
(* inC and inD are large, so they are variables in the comparisons of types *)
Definition toA (c r : Tm) : Sub K := subs [v 0; v 1; v 2; c; r].
Lemma toA_ok c r : okt Gam c (eqv star (ImG CX CY Cf) LC) -> okt Gam r (eqv (hom (ImG CX CY Cf) LC) (bar_ (ImG CX CY Cf) LC c) (toG CX CY Cf)) ->
  ok_sub K T Gam (toA c r) fill_arity.
Proof.
  intros dc dr. unfold toA, fill_arity, ctx. cbn [subs fold_left ctx_of].
  apply snoc; [apply snoc; [apply snoc; [apply snoc; [apply snoc; [constructor|]|]|]|]|].
  - apply ctm_sound. vmc.
  - apply ctm_sound. vmc.
  - apply ctm_sound. vmc.
  - match goal with |- okt _ _ (subst_ty ?A ?s) => assert (e : subst_ty A s = eqv star (ImG CX CY Cf) LC) by (vm_compute; reflexivity) end.
    rewrite e. exact dc.
  - match goal with |- okt _ _ (subst_ty ?A ?s) => assert (e : subst_ty A s = eqv (hom (ImG CX CY Cf) LC) (bar_ (ImG CX CY Cf) LC c) (toG CX CY Cf)) by (vm_compute; reflexivity) end.
    rewrite e. exact dr.
Qed.
Lemma A_ok : ok_ctx K T fill_arity. Proof. exact (fst (accepted _ _ _ fill_c_ok)). Qed.
Definition cubes_c := fill_at fill_c [v 0; v 1; v 2; inC; inD]. Definition cubes_d := fill_at fill_d [v 0; v 1; v 2; inC; inD].
Lemma use_fill c r : ok_sub K T Gam (toA c r) fill_arity ->
  (okt Gam (fill_at fill_c [v 0; v 1; v 2; c; r]) (eqv star (v 0) (v 1)) *
   okt Gam (fill_at fill_d [v 0; v 1; v 2; c; r]) (eqv (ob 0 1) (bar_ (v 0) (v 1) (fill_at fill_c [v 0; v 1; v 2; c; r])) (v 2)))%type.
Proof.
  intros d. split.
  - refine (at_ _ _ _ _ _ _ A_ok d (snd (accepted _ _ _ fill_c_ok)) _). vm_compute. reflexivity.
  - refine (at_ _ _ _ _ _ _ A_ok d (snd (accepted _ _ _ fill_d_ok)) _). vm_compute. reflexivity.
Qed.
Theorem cubes_from_fill : (okt Gam cubes_c (eqv star (v 0) (v 1)) * okt Gam cubes_d (eqv (ob 0 1) (bar_ (v 0) (v 1) cubes_c) (v 2)))%type.
Proof. exact (use_fill _ _ (toA_ok _ _ inC_ok inD_ok)). Qed.

