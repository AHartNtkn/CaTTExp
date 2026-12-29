(* Typing the arrow of an object equality in the kernel. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionTrace Presupposition ReflexivityEquality
  SubstitutionJudgment TypedRenaming.
Import ListNotations.

Section Typing.
Context (Σ : list opaque).
Local Abbreviation holds := (derivable Σ).

(* An object equality in the generic context contracts to a single edge.
   The only map of that edge to itself is the identity. *)
Local Lemma single_edge_map D x : D x = star ->
  exactly_one (is_map D [x] [x] x) [GE x].
Proof.
  intros typed. split.
  - exists (GE x). repeat split. apply piece_edge; [now left|exact typed].
  - intros z (G & -> & tree & _). inversion tree; subst.
    + reflexivity.
    + match goal with
      | H : In ?i [x], F : all_to (D ?i) |- _ =>
          destruct H as [<-|[]]; rewrite typed in F; contradiction
      end.
Qed.

Local Definition object_equality_context := [cell Eq 0 star (var 1) (var 0); star; star].

Local Lemma object_arrow_coherent : coherent object_equality_context (maps [var 2] (var 1)).
Proof.
  split; [discriminate|]. split.
  - repeat constructor.
  - split; [repeat constructor|].
    pose proof (reflexivity_remove_top_eq [] (Hom None 0 []) (var 0) (var 1) var
      (fun _ _ => eq_refl)) as reduced.
    change (exists next,
      step object_equality_context (State var [0; 1; 2]) next /\
      object_equality_context = object_equality_context /\
      rest next = [2] /\ (forall i, 2 <= i -> kappa next i = var i) /\
      solves_equality object_equality_context (kappa next) 0) in reduced.
    destruct reduced as (next & one_step & _ & names & fixed & solved).
    assert (edge_type : now object_equality_context next 2 = star) by reflexivity.
    assert (ends : sub_ty (kappa next) (maps [var 2] (var 1)) = maps [var 2] (var 2)).
    { change (kappa next 2 = kappa next 1 /\
        kappa next 0 = refl_at 0 star (kappa next 2)) in solved.
      destruct solved as [identified _].
      change (maps [kappa next 2] (kappa next 1) = maps [var 2] (var 2)).
      rewrite <- identified, fixed by lia. reflexivity. }
    exists next. split.
    + split.
      * split.
        -- eapply steps_one; [exact one_step|constructor].
        -- rewrite names. intros x [<-|[]]. rewrite edge_type. tauto.
      * exists (Edge 2). rewrite names. split; [now constructor|reflexivity].
    + rewrite ends, names. exists [GE 2]. apply (Coherence.one_map _ _ [2]). now apply single_edge_map.
Qed.

Local Lemma star_context n : holds (j_ctx (repeat star n)).
Proof.
  induction n as [|n formed].
  - eapply derive; [apply r_empty|constructor].
  - cbn [repeat]. eapply derive; [apply r_ext|constructor; [|constructor]].
    eapply derive; [apply r_star|now constructor].
Qed.

Local Lemma object_equality_template_formed : holds (j_ctx object_equality_context).
Proof.
  pose proof (star_context 2) as objects.
  eapply derive; [apply r_ext|constructor; [|constructor]].
  eapply derive; [apply r_cell|].
  constructor; [eapply derive; [apply r_star|now constructor]|].
  constructor; [exact (variable_derivable Σ [star; star] 1 star objects eq_refl)|].
  constructor; [exact (variable_derivable Σ [star; star] 0 star objects eq_refl)|].
  constructor; [|constructor]. eapply derive; [apply r_side|constructor].
  split; [exact (fun _ => I)|now split].
Qed.

Local Lemma object_arrow_template_formed :
  holds (j_ty object_equality_context (maps [var 2] (var 1))).
Proof.
  eapply derive; [apply r_maps|].
  constructor; [apply object_equality_template_formed|].
  constructor; [exact (variable_derivable Σ object_equality_context 1 star
    object_equality_template_formed eq_refl)|].
  constructor; [exact (variable_derivable Σ object_equality_context 2 star
    object_equality_template_formed eq_refl)|constructor].
Qed.

Lemma object_arrow_typed Γ X Y c :
  holds (j_tm Γ X star) -> holds (j_tm Γ Y star) ->
  holds (j_tm Γ c (cell Eq 0 star X Y)) ->
  holds (j_tm Γ (cong_T star X Y c) (maps [X] Y)).
Proof.
  intros source target equality.
  pose proof (term_context Σ Γ X star source) as formed.
  change (holds (j_tm Γ (coh object_equality_context (maps [var 2] (var 1)) [c; Y; X]) (maps [X] Y))).
  eapply (derive Σ _ [j_ty object_equality_context (maps [var 2] (var 1));
    j_side (s_coherent object_equality_context (maps [var 2] (var 1)));
    j_sub Γ [c; Y; X] object_equality_context]); [apply r_tm; reflexivity|].
  constructor; [apply object_arrow_template_formed|].
  constructor; [eapply derive; [apply r_side, object_arrow_coherent|constructor]|].
  constructor; [|constructor]. apply substitution_iff. split; [apply object_equality_template_formed|].
  apply arguments_ext_iff. split; [|exact equality].
  apply arguments_ext_iff. split; [|exact target].
  apply arguments_ext_iff. split; [now apply arguments_empty_iff|exact source].
Qed.

End Typing.
