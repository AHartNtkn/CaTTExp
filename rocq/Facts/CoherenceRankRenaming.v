(* Renaming declaration indices leaves the recursion rank unchanged. *)
From CaTTExp.Kernel Require Import Rules OperationHeads.
From CaTTExp.Facts Require Import CoherenceEvalRank Substitution.
Import ListNotations.

Local Lemma coherence_rank_renaming :
  (forall A ρ, coherence_type_heads (ren_ty ρ A) = coherence_type_heads A) /\
  (forall t ρ, coherence_term_heads (ren ρ t) = coherence_term_heads t /\
    coherence_term_depth (ren ρ t) = coherence_term_depth t).
Proof.
  enough (all :
    (forall A ρ, coherence_type_heads (ren_ty ρ A) = coherence_type_heads A) /\
    (forall t ρ, coherence_term_heads (ren ρ t) = coherence_term_heads t /\
      coherence_term_depth (ren ρ t) = coherence_term_depth t) /\
    (forall _ : tel, True) /\ (forall _ : sg, True) /\ (forall _ : entry, True) /\
    (forall _ : value, True) /\ (forall _ : family, True) /\
    (forall _ : contraction_motive, True) /\ (forall _ : motive_value, True)).
  { exact (conj (Logic.proj1 all) (Logic.proj1 (Logic.proj2 all))). }
  apply syntax_ind; intros; try exact I; try solve [reflexivity|split; reflexivity].
  - change (Nat.max (list_head_bound coherence_term_heads (map (ren ρ) Xs))
      (coherence_term_heads (ren ρ Z)) =
      Nat.max (list_head_bound coherence_term_heads Xs) (coherence_term_heads Z)).
    f_equal; [|apply H0].
    induction H as [|u local us rest IH]; [reflexivity|].
    change (Nat.max (coherence_term_heads (ren ρ u))
      (list_head_bound coherence_term_heads (map (ren ρ) us)) =
      Nat.max (coherence_term_heads u) (list_head_bound coherence_term_heads us)).
    now rewrite (Logic.proj1 (local ρ)), IH.
  - change (Nat.max (coherence_type_heads (ren_ty ρ A))
      (Nat.max (coherence_term_heads (ren ρ t)) (coherence_term_heads (ren ρ u))) =
      Nat.max (coherence_type_heads A) (Nat.max (coherence_term_heads t) (coherence_term_heads u))).
    now rewrite H, (Logic.proj1 (H0 ρ)), (Logic.proj1 (H1 ρ)).
  - change (Nat.max (coherence_template_rank D A) (list_head_bound coherence_term_heads (map (ren ρ) s)) =
      Nat.max (coherence_template_rank D A) (list_head_bound coherence_term_heads s) /\
      S (list_head_bound coherence_term_depth (map (ren ρ) s)) = S (list_head_bound coherence_term_depth s)).
    assert (args :
      list_head_bound coherence_term_heads (map (ren ρ) s) = list_head_bound coherence_term_heads s /\
      list_head_bound coherence_term_depth (map (ren ρ) s) = list_head_bound coherence_term_depth s).
    { induction H1 as [|u local us rest IH]; [now split|].
      destruct IH as [heads depth]. destruct (local ρ) as [local_heads local_depth].
      split.
      - change (Nat.max (coherence_term_heads (ren ρ u)) (list_head_bound coherence_term_heads (map (ren ρ) us)) = Nat.max (coherence_term_heads u) (list_head_bound coherence_term_heads us)).
        now rewrite heads, local_heads.
      - change (Nat.max (coherence_term_depth (ren ρ u)) (list_head_bound coherence_term_depth (map (ren ρ) us)) = Nat.max (coherence_term_depth u) (list_head_bound coherence_term_depth us)).
        now rewrite depth, local_depth. }
    destruct args as [heads depth]. now rewrite heads, depth.
Qed.

Lemma coherence_term_rank_renaming ρ t :
  coherence_query_rank (eval_term (ren ρ t)) = coherence_query_rank (eval_term t).
Proof.
  unfold coherence_query_rank.
  destruct (Logic.proj2 coherence_rank_renaming t ρ) as [heads depth].
  now rewrite heads, depth.
Qed.

Lemma coherence_type_rank_renaming ρ A :
  coherence_query_rank (eval_type (ren_ty ρ A)) = coherence_query_rank (eval_type A).
Proof.
  unfold coherence_query_rank. rewrite (Logic.proj1 coherence_rank_renaming A ρ).
  destruct A as [|Xs Z|k g A t t0]; try reflexivity.
  f_equal. change (S (Nat.max (coherence_term_depth (ren ρ t)) (coherence_term_depth (ren ρ t0))) =
    S (Nat.max (coherence_term_depth t) (coherence_term_depth t0))).
  now rewrite (Logic.proj2 (Logic.proj2 coherence_rank_renaming t ρ)),
    (Logic.proj2 (Logic.proj2 coherence_rank_renaming t0 ρ)).
Qed.
