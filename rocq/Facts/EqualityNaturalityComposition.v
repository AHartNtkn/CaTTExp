(* Compose two squares of paths, preserving the canonical transport composites. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityDifferenceReadback EqualityPathTransport EqualityTargetTransportLaws Presupposition ResultTypeFormation.

Section Paste.
Context (g : nat) (A : ty) (u v w x y z a b c d e f h q r : tm).
Local Definition path := cell Eq g A.
Local Definition T := target_transport g A.
Local Definition top := T u v w a b.
Local Definition bottom := T x y z c d.
Local Definition lhs := T u w z top h.
Local Definition rhs := T u x z e bottom.
Local Definition first_l := T u v y a f.
Local Definition first_r := T u x y e c.
Local Definition second_l := T v w z b h.
Local Definition second_r := T v y z f d.
Local Definition span := path u z.

Theorem equality_naturality_composition_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma a (path u v)) ->
  derivable Sigma (j_tm Gamma b (path v w)) ->
  derivable Sigma (j_tm Gamma c (path x y)) ->
  derivable Sigma (j_tm Gamma d (path y z)) ->
  derivable Sigma (j_tm Gamma e (path u x)) ->
  derivable Sigma (j_tm Gamma f (path v y)) ->
  derivable Sigma (j_tm Gamma h (path w z)) ->
  derivable Sigma (j_tm Gamma q (eqT (path u y) first_l first_r)) ->
  derivable Sigma (j_tm Gamma r (eqT (path v z) second_l second_r)) ->
  exists square, derivable Sigma (j_tm Gamma square (eqT span lhs rhs)).
Proof.
  intros checked A_type gap ut vt wt xt yt zt a_type bt ct dt et ft ht qt rt.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut vt wt a_type bt) as top_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap xt yt zt ct dt) as bottom_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut wt zt top_type ht) as lhs_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut xt zt et bottom_type) as rhs_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap vt wt zt bt ht) as second_l_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap vt yt zt ft dt) as second_r_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut vt yt a_type ft) as first_l_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut xt yt et ct) as first_r_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut vt zt a_type second_l_type) as mid1_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut vt zt a_type second_r_type) as mid2_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut yt zt first_l_type dt) as mid3_type.
  pose proof (target_transport_typed Sigma Gamma g A _ _ _ _ _ checked A_type gap ut yt zt first_r_type dt) as mid4_type.
  pose proof (target_transport_associativity_typed g A v w z b h Sigma Gamma u a
    checked A_type gap ut vt wt zt a_type bt ht) as assoc1.
  pose proof (target_transport_witness_change_typed g A u v z a Sigma Gamma second_l second_r r
    checked A_type gap ut vt zt a_type second_l_type second_r_type rt) as step2.
  pose proof (target_transport_associativity_typed g A v y z f d Sigma Gamma u a
    checked A_type gap ut vt yt zt a_type ft dt) as step3.
  pose proof (target_transport_path_change_typed g A u y z d Sigma Gamma first_l first_r q
    checked A_type gap ut yt zt dt first_l_type first_r_type qt) as step4.
  pose proof (target_transport_associativity_typed g A x y z c d Sigma Gamma u e
    checked A_type gap ut xt yt zt et ct dt) as assoc5.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lhs_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT span x y = cell Eq g span x y)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_type)).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_type lhs_type) as id_type.
  change (derivable Sigma (j_tm Gamma (target_transport_associativity g A v w z b h u a)
    (eqT span (T u v z a second_l) lhs))) in assoc1.
  change (derivable Sigma (j_tm Gamma (target_transport_associativity g A v y z f d u a)
    (eqT span (T u v z a second_r) (T u y z first_l d)))) in step3.
  change (derivable Sigma (j_tm Gamma (target_transport_associativity g A x y z c d u e)
    (eqT span rhs (T u y z first_r d)))) in assoc5.
  rewrite shape in assoc1,step2,step3,step4,assoc5,id_type |- *.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span _ _ _ _ _
    checked span_type span_gap lhs_type lhs_type mid1_type id_type assoc1) as step1.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span _ _ _ _ _
    checked span_type span_gap lhs_type mid1_type mid2_type step1 step2) as head.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span _ _ _ _ _
    checked span_type span_gap lhs_type mid2_type mid3_type head step3) as middle.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span _ _ _ _ _
    checked span_type span_gap lhs_type mid3_type mid4_type middle step4) as tail.
  eexists. exact (equality_path_rebase_typed Sigma Gamma false g span _ _ _ _ _
    checked span_type span_gap lhs_type mid4_type rhs_type tail assoc5).
Qed.
End Paste.
