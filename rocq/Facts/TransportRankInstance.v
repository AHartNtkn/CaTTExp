(* Transport preserves template instantiation even for the empty fallback
   family. Bound the resulting raw pair before typing either of its parts. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import SyntaxRankActions TypingSyntaxRank
  SignatureOverCellPartsSubstitution StructurePairSubstitution ConeSubstitution.

Definition transport_pair_rank cost P :=
  type_rank cost (pT P) + type_rank cost (pS P) + term_rank cost (fst_ P) + term_rank cost (snd_ P).

Lemma substituted_pair_rank cost k f P :
  1 <= k -> (forall i, term_rank cost (f i) <= k) ->
  transport_pair_rank cost (sub_pair f P) <= transport_pair_rank cost P * k.
Proof.
  intros positive images.
  pose proof (SyntaxRankActions.lifted_substitution_images_fit cost k 1 f positive images) as lifted_images.
  unfold transport_pair_rank, sub_pair. cbn [pT pS fst_ snd_]. rewrite !Nat.mul_add_distr_r.
  repeat apply Nat.add_le_mono;
    (apply substituted_type_rank || apply substituted_term_rank); assumption.
Qed.

Lemma transport_instance_rank cost k f depth v s G H r :
  f 0 = var 0 -> 1 <= k -> (forall i, term_rank cost (f i) <= k) ->
  transport_pair_rank cost (transport depth (Fam v s (sub_args f G)) (sub_hom f H) (sub f r)) <=
  transport_pair_rank cost (transport depth (Fam v s G) H r) * k.
Proof.
  intros keeps_zero positive images.
  change (transport_pair_rank cost (transport depth (sub_fam f (Fam v s G)) (sub_hom f H) (sub f r)) <=
    transport_pair_rank cost (transport depth (Fam v s G) H r) * k).
  rewrite <- transport_substitution_raw by exact keeps_zero.
  now apply substituted_pair_rank.
Qed.
