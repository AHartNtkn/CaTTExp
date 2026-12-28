From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst Weakening DerivedWithBase GraySupport GraySupportFacts Pure
  StrictCell StrictComplex StrictInterpret StrictSubstitution StrictSupports StrictTypedMap StrictFaces OneCellTest.
Import ListNotations.

Local Notation K := (constants pure).
Local Notation typed_tm := (wf_tm pure gray_side).
Local Notation typed_ty := (wf_ty pure gray_side).
Local Notation typed_ctx := (wf_ctx pure gray_side).
Local Notation typed_sub := (wf_sub pure gray_side).

Definition pure_closed k : scoped_ty 0 (const_ty pure k) := match k with end.

Lemma coherence_image D B a b t u (s : Sub K) :
  scoped_ty (sub_len K s) (arr B a b) ->
  scoped_tm (sub_len K s) t -> scoped_tm (sub_len K s) u ->
  tower_eq (map_tower (image_tuple (sub_tops s)) (coherence_tower D (arr B a b) t u))
           (tower_of (coh D (arr (arr B a b) t u) s)
                     (subst_ty (arr (arr B a b) t u) s)).
Proof.
  intros A_ok t_ok u_ok.
  change (tower_eq
    (cell_step (map_tower (image_tuple (sub_tops s)) (tower_of t (arr B a b)))
               (map_tower (image_tuple (sub_tops s)) (tower_of u (arr B a b)))
               (image_support (sub_tops s)
                 (value_between D (arr B a b) t u)))
    (cell_step (tower_of (subst_tm K t s) (subst_ty (arr B a b) s))
               (tower_of (subst_tm K u s) (subst_ty (arr B a b) s))
               (image_support (sub_tops s)
                 (value_between D (arr B a b) t u)))).
  cbn [tower_eq]. split.
  - apply tower_eq_symm. now apply tower_substitution.
  - split; [apply tower_eq_symm; now apply tower_substitution|reflexivity].
Qed.

Lemma local_coherence_cell (D : Ctx K) (B : Ty K) a b t u x y :
  pasting D -> gray_side D (arr B a b) t u = true ->
  endpoints (arr B a b) = Some (var x, var y) -> lookup D x = Some star ->
  is_cell (tensor_complex D x y) (dim K B) (tower_of t (arr B a b)) ->
  is_cell (tensor_complex D x y) (dim K B) (tower_of u (arr B a b)) ->
  is_cell (tensor_complex D x y) (dim K (arr B a b)) (coherence_tower D (arr B a b) t u).
Proof.
  intros pasting_D side ends found_x cell_t cell_u. unfold coherence_tower, value_between, gray_side, gray_operation, only_cell in *.
  rewrite ends in *. cbn [dim] in *. rewrite Nat.sub_succ, Nat.sub_0_r in *.
  destruct (one_chain D x y (dim K B) (top_support t) (top_support u)) as [c|] eqn:found; [|discriminate].
  rewrite <- (top_tower_of t B a b), <- (top_tower_of u B a b) in found.
  refine (proj1 (one_chain_sound D pasting_D x y (dim K B) _ _ _ cell_t cell_u (same_type_parallel t u B a b) c found)).
  exact (Nat.lt_le_incl _ _ (lookup_bound D x star found_x)).
Qed.

Lemma transport_coherence D G A t u s :
  pasting D -> gray_side D A t u = true -> typed_sub G s D ->
  cellular D G s ->
  scoped_ty (len D) A -> scoped_tm (len D) t -> scoped_tm (len D) u ->
  cell_term D t A -> cell_term D u A ->
  cell_term G (coh D (arr A t u) s) (subst_ty (arr A t u) s).
Proof.
  intros pasting_D allowed typed_s cellular_s A_ok t_ok u_ok cell_t cell_u.
  pose proof (pasting_context_invariant D pasting_D) as inv_D.
  pose proof (proj2 (sub_scoped pure gray_side pure_closed G s D typed_s)) as length_s.
  destruct A as [|B a b].
  - destruct cell_t as (x & -> & lookup_x). destruct cell_u as (y & -> & lookup_y).
    destruct (object_image D G s cellular_s x lookup_x) as [mapped_x lookup_x'].
    destruct (object_image D G s cellular_s y lookup_y) as [mapped_y lookup_y'].
    unfold gray_side, gray_operation in allowed. cbn [only_cell] in allowed.
    destruct (generators D x y 0) as [|w [|? ?]] eqn:only; try discriminate.
    assert (total : is_cell (tensor_complex D x y) 0 (base [w])).
    { exists w. split; [reflexivity|]. pose proof (lookup_bound D x star lookup_x) as low.
      apply (tuples_spec D pasting_D (S (len D)) x y 0 w); [lia|lia|]. unfold generators in only. rewrite only. now left. }
    pose proof (transport_cellular D G s inv_D length_s cellular_s x y 0 _ total) as mapped.
    exists (vertex_image s x), (vertex_image s y).
    cbn [subst_ty endpoints subst_tm]. rewrite mapped_x, mapped_y.
    split; [reflexivity|]. split; [exact lookup_x'|]. split; [exact lookup_y'|].
    cbn [dim tower_of top_support only_cell]. rewrite only. exact mapped.
  - destruct cell_t as (x & y & endpoints_A & lookup_x & lookup_y & cell_t).
    destruct cell_u as (x' & y' & endpoints_A' & _ & _ & cell_u).
    rewrite endpoints_A in endpoints_A'. injection endpoints_A' as <- <-.
    destruct (object_image D G s cellular_s x lookup_x) as [mapped_x lookup_x'].
    destruct (object_image D G s cellular_s y lookup_y) as [mapped_y lookup_y'].
    pose proof (local_coherence_cell D B a b t u x y
      pasting_D allowed endpoints_A lookup_x cell_t cell_u) as local.
    exists (vertex_image s x), (vertex_image s y).
    split.
    + change (endpoints (subst_ty (arr B a b) s) =
        Some (var (vertex_image s x), var (vertex_image s y))).
      now rewrite (endpoint_substitution s _ _ _ endpoints_A), mapped_x, mapped_y.
    + split; [exact lookup_x'|]. split; [exact lookup_y'|].
      change (is_cell (tensor_complex G (vertex_image s x) (vertex_image s y))
        (dim K (subst_ty (arr B a b) s))
        (tower_of (coh D (arr (arr B a b) t u) s) (subst_ty (arr (arr B a b) t u) s))).
      rewrite dimension_substitution.
      eapply is_cell_invariant.
      * apply coherence_image; now rewrite length_s.
      * exact (transport_cellular D G s inv_D length_s cellular_s x y _ _ local).
Qed.

Definition cellular_bounds G (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B t u => cell_term G t B /\ cell_term G u B
  end.

Fixpoint strict_sound_term G t A (d : typed_tm G t A) {struct d} :
  pasting_invariant G -> cell_term G t A
with strict_sound_bounds G A (d : typed_ty G A) {struct d} :
  pasting_invariant G -> cellular_bounds G A
with strict_sound_sub G s D (d : typed_sub G s D) {struct d} :
  pasting_invariant G -> typed_ctx D -> cellular D G s.
Proof.
  - destruct d as [G i A ctx found|G D A t u s pasting_D ctx_D bounds ok ds|G k ctx v]; intros inv_G.
    + exact (variable_cell G A inv_G i found).
    + pose proof (pasting_context_invariant D pasting_D) as inv_D.
      destruct (strict_sound_bounds D (arr A t u) bounds inv_D) as [ct cu].
      pose proof (ty_scoped pure gray_side pure_closed D (arr A t u) bounds) as scope.
      destruct scope as [A_ok [t_ok u_ok]].
      exact (transport_coherence D G A t u s pasting_D ok ds
        (strict_sound_sub G s D ds inv_G ctx_D) A_ok t_ok u_ok ct cu).
    + destruct k.
  - destruct d as [G ctx|G A t u dt du]; intros inv_G; [exact I|].
    split; [exact (strict_sound_term G t A dt inv_G)|exact (strict_sound_term G u A du inv_G)].
  - destruct d as [G ctx|G s D t A ds dt]; intros inv_G ctx_D i B found; [discriminate|].
    cbn [sub_lookup]. cbn [lookup] in found.
    pose proof (proj2 (sub_scoped pure gray_side pure_closed G s D ds)) as length_s.
    rewrite length_s. destruct (Nat.eqb i (len D)) eqn:at_end.
    + injection found as <-. rewrite subst_ty_extend.
      * exact (strict_sound_term G t (subst_ty A s) dt inv_G).
      * rewrite length_s. exact (ty_scoped pure gray_side pure_closed D A (ctx_type pure gray_side D A ctx_D)).
    + rewrite subst_ty_extend.
      * exact (strict_sound_sub G s D ds inv_G (ctx_prefix pure gray_side D A ctx_D) i B found).
      * rewrite length_s.
        exact (ctx_lookup_scoped pure gray_side pure_closed D (ctx_prefix pure gray_side D A ctx_D) i B found).
Qed.

Theorem strict_soundness G t A :
  pasting G -> typed_tm G t A -> cell_term G t A.
Proof. intros diagram typed. exact (strict_sound_term G t A typed (pasting_context_invariant G diagram)). Qed.
