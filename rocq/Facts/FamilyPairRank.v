(* Arithmetic bounds for the operations shared by transport and displayed
   family comparisons. They apply to arbitrary raw pairs. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions TransportRankInstance PartialSignatureRank.

Lemma renamed_type_rank cost f A : type_rank cost (ren_ty f A) <= type_rank cost A.
Proof.
  pose proof (@syntax_costs_scale cost 1 (Nat.le_refl 1) (nat -> nat)
    (fun f i => var (f i)) up_ren (fun _ _ _ _ => Nat.le_refl 1)) as (bound & _).
  pose proof (bound A f (fun _ => Nat.le_refl 1)) as smaller.
  rewrite Nat.mul_1_r in smaller. exact smaller.
Qed.

Lemma weakened_pair_rank cost n P :
  transport_pair_rank cost (wk_pair n P) <= transport_pair_rank cost P.
Proof.
  destruct P as [T S_ t u]. unfold transport_pair_rank, wk_pair. cbn [pT pS fst_ snd_].
  pose proof (weakening_type_rank cost n T).
  pose proof (renamed_type_rank cost (wk_in 1 n) S_).
  pose proof (weakening_term_rank cost n t).
  pose proof (weakening_term_rank cost n u). lia.
Qed.

Lemma point_contraction_rank cost lr g A u C p args :
  term_rank cost (con (ordinary_motive (ePt lr g A u)) C p args) =
    8 + 2*type_rank cost A + term_rank cost u + type_rank cost C + term_rank cost p + arguments_rank cost args.
Proof. cbn [term_rank motive_rank telescope_rank]. unfold arguments_rank. lia. Qed.

Lemma point_contraction_beta_rank cost lr g A u C p :
  term_rank cost (conb (ordinary_motive (ePt lr g A u)) C p) =
    8 + 2*type_rank cost A + term_rank cost u + type_rank cost C + term_rank cost p.
Proof. cbn [term_rank motive_rank telescope_rank]. lia. Qed.

Lemma moved_term_rank cost T S_ t s t' o :
  term_rank cost (moved T S_ t s t' o) <=
  8 + 2*type_rank cost T + type_rank cost S_ + term_rank cost t + term_rank cost s + term_rank cost t' + term_rank cost o.
Proof.
  unfold moved, path_from. rewrite point_contraction_rank.
  pose proof (renamed_type_rank cost (fun n => match n with 0 => 1 | S n => n+2 end) S_) as under.
  change (type_rank cost (under1 S_) <= type_rank cost S_) in under.
  cbn [arguments_rank sum_sizes fold_right]. lia.
Qed.

Lemma family_type_instance_rank cost S_ x :
  type_rank cost (ty_at S_ x) <= type_rank cost S_ * (1 + term_rank cost x).
Proof.
  unfold ty_at.
  apply substituted_type_rank; [lia|]. intro i.
  pose proof (argument_at_rank cost [x] i) as bound.
  cbn [arguments_rank sum_sizes fold_right] in bound. lia.
Qed.

Lemma pair_first_equality_rank cost P Q :
  type_rank cost (eq_fst P Q) <= 1 + transport_pair_rank cost P + transport_pair_rank cost Q.
Proof. unfold eq_fst, transport_pair_rank. rewrite equality_type_rank. lia. Qed.

Lemma pair_second_equality_rank cost P Q o a b :
  transport_pair_rank cost P <= a -> transport_pair_rank cost Q <= b ->
  type_rank cost (eq_snd P Q o) <= 9 + 5*a + 2*b + b*(1+b) + term_rank cost o.
Proof.
  intros p_bound q_bound.
  assert (s_bound : type_rank cost (pS Q) * (1 + term_rank cost (fst_ Q)) <= b*(1+b)).
  { apply Nat.mul_le_mono; unfold transport_pair_rank in q_bound; lia. }
  pose proof (family_type_instance_rank cost (pS Q) (fst_ Q)) as instance.
  pose proof (moved_term_rank cost (pT P) (pS P) (fst_ P) (snd_ P) (fst_ Q) o) as move.
  unfold eq_snd. rewrite equality_type_rank.
  change (1 + type_rank cost (ty_at (pS Q) (fst_ Q)) +
    term_rank cost (moved (pT P) (pS P) (fst_ P) (snd_ P) (fst_ Q) o) + term_rank cost (snd_ Q) <=
    9 + 5*a + 2*b + b*(1+b) + term_rank cost o).
  unfold transport_pair_rank in p_bound, q_bound. lia.
Qed.

Lemma pair_second_equality_over_rank cost P Q a b :
  transport_pair_rank cost P <= a -> transport_pair_rank cost Q <= b ->
  type_rank cost (eq_snd_over P Q) <= 10 + 5*a + 2*b + b*(1+b).
Proof.
  intros p_bound q_bound. unfold eq_snd_over.
  pose proof (weakened_pair_rank cost 1 P) as smaller_P.
  pose proof (weakened_pair_rank cost 1 Q) as smaller_Q.
  pose proof (pair_second_equality_rank cost (wk_pair 1 P) (wk_pair 1 Q) (var 0) a b
    ltac:(lia) ltac:(lia)) as folded. cbn [term_rank] in folded. lia.
Qed.
