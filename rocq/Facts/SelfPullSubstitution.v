(* Ambient substitution and scope for the equivalence of the identity pullback. *)
From CaTTExp.Kernel Require Import Scope SelfPull.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution PullConeSubstitution
  SelfPullCellSubstitution SelfPullDataSubstitution SelfPullScope SourceSubstitution.

Local Lemma subst_lift_con f P s C p e :
  sub f (con (eLift P s) C p e) =
    con (eLift (sub_sg f P) (sub_args f s)) (sub_ty (up_sub (sg_mor P) f) C)
      (sub f p) (sub_args f e).
Proof. reflexivity. Qed.

Local Lemma subst_mapT f W X : sub_ty f (mapT W X) = mapT (sub f W) (sub f X).
Proof. reflexivity. Qed.

Lemma self_unit_substitution f E X p h :
  sub f (self_unit E X p h) =
    self_unit (sub f E) (sub f X) (sub f p) (sub_args f h).
Proof.
  unfold self_unit. cbn zeta. rewrite subst_lift_con.
  change (sg_mor (pull_sg E X X p (id_ob X))) with 4.
  rewrite subst_pull_sg, subst_eqT, ConeSubstitution.subst_wk_ty, sub_wk_ambient, subst_reflT.
  rewrite !subst_mapT, !subst_self_lift. cbn [sub_args map].
  rewrite !subst_pull_part, !PasteSubstitution.subst_identity. reflexivity.
Qed.

Local Lemma subst_self_ones f E X p s :
  length s = 4 ->
  sub_args f (cone_ones (entries (pull_sg E X X p (id_ob X))) s) =
    cone_ones (entries (pull_sg (sub f E) (sub f X) (sub f X) (sub f p) (id_ob (sub f X))))
      (sub_args f s).
Proof.
  intros width.
  set (P := pull_sg E X X p (id_ob X)).
  change (length s = total entry_size (entries P)) in width.
  rewrite (cone_ones_substitution f Last (entries P) s
    (pull_signature_carrier_cone E X X p (id_ob X)) width).
  change (Sg Last (entries P)) with P.
  unfold P. now rewrite subst_pull_sg, PasteSubstitution.subst_identity.
Qed.

Local Lemma subst_inverse f b g A x y t s s' l r :
  sub f (inv b g A x y t s s' l r) =
    inv b g (sub_ty f A) (sub f x) (sub f y) (sub f t) (sub f s)
      (sub f s') (sub f l) (sub f r).
Proof. reflexivity. Qed.

Theorem self_pull_pair_substitution f E X p :
  (sub f (fst (self_pull E X p)), sub f (snd (self_pull E X p))) =
    self_pull (sub f E) (sub f X) (sub f p).
Proof.
  unfold self_pull. cbn [fst snd].
  rewrite !subst_inverse, !subst_glue, !subst_mH.
  cbn [sub_args map].
  rewrite !self_unit_substitution, !subst_self_ones by reflexivity.
  rewrite !pull_cone_beta_substitution by (cbn [length]; lia).
  cbn [sub_args map].
  rewrite !self_i_substitution, !self_x_substitution, !self_e_substitution.
  rewrite !PasteSubstitution.subst_thenm, !subst_self_lift, !self_m_substitution.
  cbn [sub_args map].
  rewrite !PasteSubstitution.subst_identity, !subst_pull_part,
    !PasteSubstitution.subst_identity, !subst_swap_one. reflexivity.
Qed.

Theorem self_pull_substitution f E X p :
  sub f (fst (self_pull E X p)) = fst (self_pull (sub f E) (sub f X) (sub f p)).
Proof. exact (f_equal fst (self_pull_pair_substitution f E X p)). Qed.

Theorem self_pull_scope n E X p :
  scoped_tm n E -> scoped_tm n X -> scoped_tm n p ->
  scoped_tm n (fst (self_pull E X p)) /\ scoped_tm n (snd (self_pull E X p)).
Proof.
  intros E_scope X_scope p_scope.
  apply self_pull_scope_from_template; try assumption.
  exact (self_pull_substitution (at_ [E; X; p]) (var 0) (var 1) (var 2)).
Qed.
