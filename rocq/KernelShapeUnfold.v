From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import TypingWith Subst CoreOperations DesHeads KernelOperations.
Import ListNotations.

Local Notation K := kernel_name.
Local Notation project := (kernel_shape_tm no_seals).
Local Notation project_sub := (kernel_shape_sub no_seals).

Lemma kernel_shape_sub_length seals s projected :
  kernel_shape_sub seals s = Some projected -> sub_len K projected = sub_len K s.
Proof.
  revert projected. induction s as [|s IH t]; intros projected checked.
  - now injection checked as <-.
  - cbn [kernel_shape_sub] in checked.
    destruct (kernel_shape_sub seals s), (kernel_shape_tm seals t); try discriminate.
    injection checked as <-. cbn [sub_len]. now rewrite (IH _ eq_refl).
Qed.

Lemma kernel_shape_sub_lookup s projected i :
  project_sub s = Some projected ->
  project (sub_lookup K s i) = Some (sub_lookup K projected i).
Proof.
  revert projected. induction s as [|s IH t]; intros projected checked.
  - now injection checked as <-.
  - cbn [kernel_shape_sub] in checked.
    destruct (project_sub s) as [p|] eqn:prefix; try discriminate.
    destruct (project t) as [u|] eqn:term; try discriminate.
    injection checked as <-. cbn [sub_lookup].
    rewrite (kernel_shape_sub_length no_seals s p prefix).
    now destruct (Nat.eqb i (sub_len K s)); [exact term|apply IH].
Qed.

Fixpoint kernel_shape_substitute t s s' (sub : project_sub s = Some s') {struct t} :
  project (subst_tm K t s) = option_map (fun u => subst_tm K u s') (project t)
with kernel_shape_compose r s s' (sub : project_sub s = Some s') {struct r} :
  project_sub (compose K r s) = option_map (fun u => compose K u s') (project_sub r).
Proof.
  - destruct t as [i|D A r|name|name D ns A r].
    + exact (kernel_shape_sub_lookup s s' i sub).
    + cbn [subst_tm kernel_shape_tm]. rewrite (kernel_shape_compose r s s' sub).
      now destruct (kernel_shape_ctx no_seals D), (kernel_shape_ty no_seals A), (project_sub r).
    + reflexivity.
    + cbn [subst_tm kernel_shape_tm]. rewrite (kernel_shape_compose r s s' sub).
      destruct (project_sub r) as [r'|] eqn:args; [|reflexivity].
      destruct name as [name|name]; cbn [option_map].
      * rewrite compose_length.
        destruct (Nat.ltb (des_top name) (sub_len K r')) eqn:bound; [|reflexivity].
        cbn [option_map]. f_equal. apply lookup_compose. now apply Nat.ltb_lt.
      * unfold no_seals. now rewrite PositiveMap.gempty.
  - destruct r as [|r t]; [reflexivity|].
    cbn [compose kernel_shape_sub].
    rewrite (kernel_shape_compose r s s' sub), (kernel_shape_substitute t s s' sub).
    now destruct (project_sub r), (project t).
Qed.

Definition seal_shapes_agree (seals : kernel_seals) :=
  forall key entry, PositiveMap.find key seals = Some entry ->
    project (seal_expansion entry) = Some (seal_shape entry).

Lemma no_seal_shapes_agree : seal_shapes_agree no_seals.
Proof. unfold seal_shapes_agree, no_seals. intros key entry found. rewrite PositiveMap.gempty in found. discriminate. Qed.

Theorem registered_shapes_agree seals key head body next :
  seal_shapes_agree seals ->
  register_seal seals key head body = Some next -> seal_shapes_agree next.
Proof.
  intros prior. unfold register_seal.
  destruct (PositiveMap.find key seals) as [existing|] eqn:fresh; [discriminate|].
  destruct (kernel_shape_tm seals body) as [shape|] eqn:found_shape; [|discriminate].
  destruct (project (unfold_kernel_tm seals body)) as [expanded|] eqn:projected; [|discriminate].
  destruct (seal_body_ok _ _ _ _ _ _ && seal_body_ok _ _ _ _ _ _ &&
            eqb_tm kernel_name kernel_name_eqb shape expanded) eqn:accepted; [|discriminate].
  intros result. injection result as <-. intros name entry found.
  destruct (Pos.eq_dec key name) as [<-|different].
  - rewrite PositiveMap.gss in found. injection found as <-. cbn [seal_expansion seal_shape].
    apply andb_true_iff in accepted as [_ same].
    destruct (syntax_eqb_sound kernel_name kernel_name_eqb kernel_name_eqb_sound) as [_ [terms _]].
    rewrite (terms _ _ same). exact projected.
  - rewrite PositiveMap.gso in found by congruence. exact (prior name entry found).
Qed.

Section Shape.
Context (seals : kernel_seals) (agreement : seal_shapes_agree seals).
Local Notation um := (unfold_kernel_tm seals).
Local Notation ut := (unfold_kernel_ty seals).
Local Notation uc := (unfold_kernel_ctx seals).
Local Notation us := (unfold_kernel_sub seals).

Fixpoint projected_type_after_unfold A shape
    (computed : kernel_shape_ty seals A = Some shape) {struct A} :
  kernel_shape_ty no_seals (ut A) = Some shape
with projected_term_after_unfold t shape
    (computed : kernel_shape_tm seals t = Some shape) {struct t} :
  project (um t) = Some shape
with projected_context_after_unfold D shape
    (computed : kernel_shape_ctx seals D = Some shape) {struct D} :
  kernel_shape_ctx no_seals (uc D) = Some shape
with projected_sub_after_unfold s shape
    (computed : kernel_shape_sub seals s = Some shape) {struct s} :
  project_sub (us s) = Some shape.
Proof.
  - destruct A as [|A t u]; [exact computed|].
    cbn [kernel_shape_ty] in computed.
    destruct (kernel_shape_ty seals A) as [B|] eqn:base; try discriminate.
    destruct (kernel_shape_tm seals t) as [p|] eqn:src; try discriminate.
    destruct (kernel_shape_tm seals u) as [q|] eqn:dst; try discriminate.
    injection computed as <-. cbn [unfold_kernel_ty kernel_shape_ty].
    now rewrite (projected_type_after_unfold A B base), (projected_term_after_unfold t p src),
      (projected_term_after_unfold u q dst).
  - destruct t as [i|D A s|name|name D ns A s]; [exact computed| |discriminate|].
    + cbn [kernel_shape_tm] in computed.
      destruct (kernel_shape_ctx seals D) as [E|] eqn:ctx; try discriminate.
      destruct (kernel_shape_ty seals A) as [B|] eqn:ty; try discriminate.
      destruct (kernel_shape_sub seals s) as [r|] eqn:args; try discriminate.
      injection computed as <-. cbn [unfold_kernel_tm kernel_shape_tm].
      now rewrite (projected_context_after_unfold D E ctx), (projected_type_after_unfold A B ty),
        (projected_sub_after_unfold s r args).
    + destruct name as [name|name].
      * cbn [unfold_kernel_tm kernel_shape_tm] in *. 
        destruct (kernel_shape_sub seals s) as [r|] eqn:args; try discriminate.
        now rewrite (projected_sub_after_unfold s r args).
      * cbn [unfold_kernel_tm kernel_shape_tm] in *.
        destruct (kernel_shape_sub seals s) as [r|] eqn:args; try discriminate.
        destruct (PositiveMap.find name seals) as [entry|] eqn:registered; try discriminate.
        injection computed as <-.
        rewrite (kernel_shape_substitute _ _ _ (projected_sub_after_unfold s r args)).
        now rewrite (agreement name entry registered).
  - destruct D as [|D A]; [exact computed|].
    cbn [kernel_shape_ctx] in computed.
    destruct (kernel_shape_ctx seals D) as [E|] eqn:ctx; try discriminate.
    destruct (kernel_shape_ty seals A) as [B|] eqn:ty; try discriminate.
    injection computed as <-. cbn [unfold_kernel_ctx kernel_shape_ctx].
    now rewrite (projected_context_after_unfold D E ctx), (projected_type_after_unfold A B ty).
  - destruct s as [|s t]; [exact computed|].
    cbn [kernel_shape_sub] in computed.
    destruct (kernel_shape_sub seals s) as [r|] eqn:args; try discriminate.
    destruct (kernel_shape_tm seals t) as [u|] eqn:term; try discriminate.
    injection computed as <-. cbn [unfold_kernel_sub kernel_shape_sub].
    now rewrite (projected_sub_after_unfold s r args), (projected_term_after_unfold t u term).
Qed.

Theorem unfolding_preserves_side_case side D A t u :
  kernel_shape_side seals side D A t u = true ->
  kernel_shape_side no_seals side (uc D) (ut A) (um t) (um u) = true.
Proof.
  unfold kernel_shape_side.
  destruct (kernel_shape_ctx seals D) as [E|] eqn:ctx; try discriminate.
  destruct (kernel_shape_ty seals A) as [B|] eqn:ty; try discriminate.
  destruct (kernel_shape_tm seals t) as [p|] eqn:src; try discriminate.
  destruct (kernel_shape_tm seals u) as [q|] eqn:dst; try discriminate.
  rewrite (projected_context_after_unfold D E ctx), (projected_type_after_unfold A B ty),
    (projected_term_after_unfold t p src), (projected_term_after_unfold u q dst).
  trivial.
Qed.

Theorem unfolding_preserves_gray_side D A t u :
  marked_side kernel_symbols (kernel_coherence seals) (kernel_operation seals) D A t u = true ->
  marked_side kernel_symbols (kernel_coherence no_seals) (kernel_operation no_seals)
    (uc D) (ut A) (um t) (um u) = true.
Proof.
  unfold marked_side, kernel_coherence, kernel_operation. rewrite !orb_true_iff.
  intros [coherence|operation]; [left|right]; now apply unfolding_preserves_side_case.
Qed.

End Shape.
