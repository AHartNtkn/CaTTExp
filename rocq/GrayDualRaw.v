(* The Gray side condition and D, for raw types. GrayDual.v proves that D keeps
   the condition for the dual of a type. The condition reads only the supports of
   the cells, so all that matters is that these correspond. That is stated here
   for any two types whose cells correspond ([dual_types]). The kernel's
   coherence rule needs it, because it reads a type after a contraction
   (Core/ContractDual.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting PasteTree Duality PasteDual GraySupport GrayDual.
Import ListNotations.
Local Notation "X ≈ Y" := (seteq X Y) (at level 70).

Section Raw.
Context {K : Type}.
(* t′ is t with its variables renamed by s, as far as supports see. *)
Definition dual_cells (s : nat -> nat) (t' t : Tm K) : Prop :=
  top_support t' ≈ ren s (top_support t) /\ forall o, s o = o -> var_at t' o = var_at t o.
Fixpoint dual_types (s : nat -> nat) (A' A : Ty K) : Prop := match A, A' with
  | star, star => True
  | arr B t u, arr B' t' u' => dual_types s B' B /\ match B with
      | star => dual_cells s t' t /\ dual_cells s u' u | _ => dual_cells s t' u /\ dual_cells s u' t end
  | _, _ => False end.

Lemma dual_star s A' A : dual_types s A' A -> (A' = star <-> A = star).
Proof. destruct A, A'; cbn; split; intros; try discriminate; try tauto. Qed.
Lemma dual_dim s A : forall A', dual_types s A' A -> dim K A' = dim K A.
Proof. induction A as [|B IH t u]; intros [|B' t' u']; cbn [dual_types]; try tauto. intros [h _]. cbn [dim]. now rewrite (IH _ h). Qed.
Lemma support_arr (B : Ty K) t u : B <> star -> type_support (arr B t u) = type_support B ++ top_support t ++ top_support u.
Proof. now destruct B. Qed.
Lemma dual_type_support s A : forall A', dual_types s A' A -> type_support A' ≈ ren s (type_support A).
Proof.
  induction A as [|B IH t u]; intros [|B' t' u']; cbn [dual_types]; try tauto; [intros; apply seteq_refl|]. intros [h rest].
  destruct B as [|C x y].
  - destruct B'; [apply seteq_refl|destruct h].
  - destruct B' as [|C' x' y']; [destruct h|]. rewrite (support_arr (arr C' x' y') t' u'), (support_arr (arr C x y) t u), !ren_app by discriminate. destruct rest as [[a _] [b _]].
    apply seteq_app; [exact (IH _ h)|]. eapply seteq_trans; [|apply seteq_app_comm]. now apply seteq_app.
Qed.
Lemma dual_endpoints s A : forall A', dual_types s A' A -> match endpoints A, endpoints A' with
  | Some (t, u), Some (t', u') => dual_cells s t' t /\ dual_cells s u' u | None, None => True | _, _ => False end.
Proof.
  induction A as [|B IH t u]; intros [|B' t' u']; cbn [dual_types]; try tauto. intros [h rest].
  destruct B as [|C x y], B' as [|C' x' y']; try (now destruct h). exact (IH _ h).
Qed.

Section Context_.
Context (D : Ctx K) (p : inhabited (pasting D)).
Local Notation sg := (pcq (pcd D)).
Lemma ends_ok_raw A' A : dual_types sg A' A -> ends_ok (pcd D) A' = ends_ok D A.
Proof.
  intros h. unfold ends_ok. pose proof (dual_endpoints _ _ _ h) as e. destruct (endpoints A) as [[a b]|], (endpoints A') as [[a' b']|]; try tauto.
  destruct e as [[_ ea] [_ eb]]. cbn zeta. rewrite (objects_pcd D p). destruct (objects_shape D p) as [rest shape]. rewrite shape in *.
  assert (fixed : forall o, In o (0 :: rest) -> sg o = o) by (intros o i; apply sg_objects; [exact p|now rewrite shape]).
  rewrite ea, eb; [reflexivity| |]; apply fixed; [apply last_in; discriminate|now left].
Qed.
Lemma coherence_case_raw A' A st st' su su' : dual_types sg A' A -> st' ≈ ren sg su -> su' ≈ ren sg st ->
  coherence_case (pcd D) A' st' su' = coherence_case D A st su.
Proof.
  intros h h1 h2. unfold coherence_case. rewrite (ends_ok_raw A' A h). f_equal. pose proof (down_dual D p su st' h1) as d1. pose proof (down_dual D p st su' h2) as d2.
  cbv zeta. rewrite (support_eqb_seteq _ _ _ _ d1 d2), (support_eqb_ren _ _ _ (sg_inj D)), support_eqb_comm.
  f_equal. rewrite (variable_full_dual D p _ _ d1), (variable_full_dual D p _ _ d2). apply andb_comm.
Qed.
Lemma dual_supports A' A t' t : dual_types sg A' A -> dual_cells sg t' t -> term_support t' A' ≈ ren sg (term_support t A).
Proof. intros h [ht _]. unfold term_support. rewrite ren_app. apply seteq_app; [exact ht|now apply dual_type_support]. Qed.

(* A coherence over the dual context, at corresponding arguments *)
Theorem top_support_raw s X' X q' q : dual_types sg X' X ->
  (forall v, nth (sg v) (sub_tops q') [] ≈ ren s (nth v (sub_tops q) [])) ->
  top_support (coh (pcd D) X' q') ≈ ren s (top_support (coh D X q)).
Proof.
  destruct X as [|B v w], X' as [|B' v' w']; cbn [dual_types]; try tauto; [intros; apply seteq_refl|]. intros [h rest] tops.
  assert (main : maximal_chain true (homs (pcd D)) ≈ ren sg (maximal_chain true (homs D))) by (apply maximal_chain_dual; [exact (sg_inj D)|exact (homs_rel D p)]).
  destruct B as [|C a b], B' as [|C' a' b']; try (now destruct h).
  - rewrite !top_coh_star. exact (image_support_dual s sg _ _ _ _ main tops).
  - rewrite !top_coh_arr. destruct rest as [hv hw]. pose proof (coherence_case_raw (arr C' a' b') (arr C a b) _ _ _ _ h (dual_supports _ _ _ _ h hv) (dual_supports _ _ _ _ h hw)) as same.
    unfold term_support in same. rewrite same.
    apply (image_support_dual s sg); [|exact tops]. destruct (coherence_case D _ _ _); [apply seteq_refl|exact main].
Qed.
Theorem gray_coherence_raw B' t' u' B t u : dual_types sg (arr B' t' u') (arr B t u) -> gray_coherence (pcd D) B' t' u' = gray_coherence D B t u.
Proof.
  intros [h rest]. destruct B as [|C a b], B' as [|C' a' b']; try (now destruct h). destruct rest as [hv hw].
  apply coherence_case_raw; [exact h|now apply dual_supports..].
Qed.
Theorem gray_side_raw B' t' u' B t u : dual_types sg (arr B' t' u') (arr B t u) -> gray_side (pcd D) B' t' u' = gray_side D B t u.
Proof.
  intros all. pose proof all as [h rest]. unfold gray_side. rewrite (gray_coherence_raw _ _ _ _ _ _ all). f_equal. unfold gray_operation.
  rewrite (tensor_dim_dual _ _ _ (homs_rel D p)). destruct B as [|C a b], B' as [|C' a' b']; try (now destruct h).
  - rewrite (objects_pcd D p). destruct rest as [[_ ht] [_ hu]]. destruct (objects_shape D p) as [os shape]. rewrite shape in *.
    assert (fixed : forall o, In o (0 :: os) -> sg o = o) by (intros o i; apply sg_objects; [exact p|now rewrite shape]).
    rewrite ht, hu; [reflexivity| |]; apply fixed; [apply last_in; discriminate|now left].
  - rewrite (ends_ok_raw _ _ h), (dual_dim _ _ _ h). f_equal. f_equal. destruct rest as [hv hw].
    pose proof (down_dual D p _ _ (dual_supports _ _ _ _ h hv)) as d1. pose proof (down_dual D p _ _ (dual_supports _ _ _ _ h hw)) as d2.
    pose proof (down_dual D p _ _ (boundary_dual _ (sg_inj D) _ _ (homs_rel D p) false)) as b1. pose proof (down_dual D p _ _ (boundary_dual _ (sg_inj D) _ _ (homs_rel D p) true)) as b2.
    cbn [negb] in b1, b2. rewrite (support_eqb_seteq _ _ _ _ d1 b1), (support_eqb_seteq _ _ _ _ d2 b2), !support_eqb_ren by exact (sg_inj D). apply andb_comm.
Qed.
End Context_.
End Raw.
