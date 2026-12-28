(* The side conditions of (coh) for Core/Typing.v: pasting contexts and the
   Gray side condition, with everything that is proved about them. They were
   developed for the raw syntax of Syntax.v. A coherence's context and type
   mention only variables and coherences, so they are the same in both. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax Pasting PastingCheck GraySupport DesArity DesIdentity DesComposition.
Module Old := CaTTExp.Syntax.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped.

Section Side.
Context {K : Type}.
Definition no_name (a b : Empty_set) : bool := true.
Lemma no_name_refl a : no_name a a = true. Proof. reflexivity. Qed.

(* A former is read as x₀. The rule (coh) excludes this case ([pure_tm]). *)
Fixpoint plain_ty (A : Ty K) : Old.Ty Empty_set := match A with
  | star => Old.star
  | arr B t u | eqv B t u => Old.arr (plain_ty B) (plain_tm t) (plain_tm u)
  (* a cell in another gap than the last has no CaTT reading: an object, which no
     pasting context has at this place *)
  | arrg _ _ _ (S _) => Old.star end
with plain_tm (t : Tm K) : Old.Tm Empty_set := match t with
  | var i => Old.var i | coh D A s => Old.coh (plain_ctx D) (plain_ty A) (plain_sub s) | former _ _ _ => Old.var 0 end
with plain_ctx (G : Ctx K) : Old.Ctx Empty_set := match G with
  | empty => Old.empty | extend G A => Old.extend (plain_ctx G) (plain_ty A) end
with plain_sub (s : Sub K) : Old.Sub Empty_set := match s with
  | sub_empty => Old.sub_empty | sub_extend s t => Old.sub_extend (plain_sub s) (plain_tm t) end.

Definition is_pasting (D : Ctx K) : bool := PastingCheck.check_pasting no_name (plain_ctx D).
Definition gray_coherence (D : Ctx K) (A : Ty K) (t u : Tm K) : bool :=
  GraySupport.gray_coherence (plain_ctx D) (plain_ty A) (plain_tm t) (plain_tm u).
Definition gray_operation (D : Ctx K) (A : Ty K) (t u : Tm K) : bool :=
  GraySupport.gray_operation (plain_ctx D) (plain_ty A) (plain_tm t) (plain_tm u).

(* Spheres are the boundaries of disks. *)
Lemma plain_sphere A : all_arrows A = true ->
  plain_ctx (extend (poles A) (generic A)) = DesArity.disk (dim A) /\ plain_ty (generic A) = DesArity.disk_ty (dim A) /\
  len (@poles K A) = dim A + dim A.
Proof.
  unfold poles, generic. induction A as [|B IH t u [|g]|B IH t u]; cbn [all_arrows]; try discriminate; try (intros; discriminate); [now repeat split|].
  intros below. specialize (IH below). cbn [sphere_at]. destruct (sphere B) as [[P H] s]. cbn [fst snd dim] in *.
  destruct IH as [e [f l]]. cbn [plain_ctx plain_ty plain_tm len DesArity.disk DesArity.disk_ty] in *. rewrite e, f, l.
  repeat split. lia.
Qed.
Lemma unit_shape (A : Ty K) : all_arrows A = true -> let n := len (poles A) in
  is_pasting (extend (poles A) (generic A)) = true /\
  gray_coherence (extend (poles A) (generic A)) (generic A) (var n) (var n) ||
  gray_operation (extend (poles A) (generic A)) (generic A) (var n) (var n) = true.
Proof.
  intros all n. unfold n, is_pasting, gray_coherence, gray_operation. destruct (plain_sphere A all) as [-> [-> ->]]. split.
  - apply (PastingCheck.check_pasting_complete no_name), DesArity.disk_pasting.
  - exact (DesIdentity.disk_identity_side (dim A)).
Qed.
Lemma then_shape (A : Ty K) : all_arrows A = true -> let n := len (poles A) in
  is_pasting (then_ctx A) = true /\
  gray_coherence (then_ctx A) (generic A) (var n) (var (n + 3)) || gray_operation (then_ctx A) (generic A) (var n) (var (n + 3)) = true.
Proof.
  intros all n. assert (same : plain_ctx (then_ctx A) = DesArity.composition_context (dim A)).
  { destruct (plain_sphere A all) as [a [b c]]. unfold then_ctx. cbn [plain_ctx plain_ty plain_tm] in *. rewrite a, b, c.
    unfold DesArity.composition_context. cbn [DesArity.disk DesArity.disk_ty]. now replace (dim A + dim A + 3) with (3 + (dim A + dim A)) by lia. }
  unfold n, is_pasting, gray_coherence, gray_operation. rewrite same. destruct (plain_sphere A all) as [_ [-> ->]]. split.
  - apply (PastingCheck.check_pasting_complete no_name), DesArity.composition_pasting.
  - replace (dim A + dim A + 3) with (3 + (dim A + dim A)) by lia. exact (DesComposition.composition_gray_side (dim A)).
Qed.
End Side.
