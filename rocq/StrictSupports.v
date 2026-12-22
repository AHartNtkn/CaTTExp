From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp Require Import Syntax GraySupport StrictCell StrictInterpret.
Import ListNotations.

Fixpoint flatten (T : tower) : bag :=
  match T with
  | base c => c
  | cell_step src dst c => flatten src ++ flatten dst ++ c
  end.

Fixpoint tensor_tower (hs : list hom) positive n : tower :=
  match n with
  | 0 => base (chain positive 0 hs)
  | S k => cell_step (tensor_tower hs false k) (tensor_tower hs true k) (chain positive n hs)
  end.

Lemma tensor_tower_top hs positive n :
  top (tensor_tower hs positive n) = chain positive n hs.
Proof. now destruct n. Qed.

Lemma tensor_tower_boundary_parallel hs n :
  parallel (tensor_tower hs false n) (tensor_tower hs true n).
Proof. destruct n; simpl; [exact I|split; apply tower_eq_refl]. Qed.

Lemma tensor_tower_support hs positive n w :
  In w (flatten (tensor_tower hs positive n)) <->
  In w (lower_chains n hs ++ chain positive n hs).
Proof.
  revert positive. induction n as [|n IH]; intros positive; [reflexivity|].
  cbn [tensor_tower flatten lower_chains].
  rewrite !in_app_iff, !IH, !in_app_iff. tauto.
Qed.

Theorem flat_term_support {K} (A : Ty K) t s u w :
  In w (flatten (tower_of t (arr A s u))) <->
  In w (term_support t (arr A s u)).
Proof.
  revert t s u.
  induction A as [|A IH x y]; intros t s u.
  - unfold term_support. cbn [tower_of type_support flatten]. now rewrite app_nil_r.
  - change (In w (flatten (tower_of s (arr A x y)) ++
       flatten (tower_of u (arr A x y)) ++ top_support t) <->
       In w (top_support t ++ type_support (arr A x y) ++ top_support s ++ top_support u)).
    rewrite !in_app_iff, !IH. unfold term_support. rewrite !in_app_iff. tauto.
Qed.

Lemma transport_chain_equation K c c' s s' u u' :
  bag_eq c c' -> bag_eq s s' -> bag_eq u u' ->
  chain_equation K c s u -> chain_equation K c' s' u'.
Proof.
  intros tops sources targets original. unfold chain_equation in *.
  transitivity (boundary_bag K true c ++ s).
  - apply Permutation_app; [apply bag_map_congr|]; now symmetry.
  - rewrite original. apply Permutation_app; [now apply bag_map_congr|exact targets].
Qed.

Lemma tower_eq_symm A B : tower_eq A B -> tower_eq B A.
Proof.
  revert B. induction A as [xs|s IHs u IHu xs]; destruct B; simpl; try tauto.
  - apply Permutation_sym.
  - intros [src [dst counts]].
    split; [now apply IHs|]. split; [now apply IHu|now symmetry].
Qed.

Lemma tower_eq_trans A B C : tower_eq A B -> tower_eq B C -> tower_eq A C.
Proof.
  revert B C. induction A as [xs|s IHs u IHu xs]; destruct B, C; simpl; try tauto.
  - apply Permutation_trans.
  - intros [src [dst counts]] [src' [dst' counts']].
    split; [eapply IHs; eassumption|]. split; [eapply IHu; eassumption|].
    eapply Permutation_trans; eassumption.
Qed.

Lemma parallel_transport X Y X' Y' :
  tower_eq X X' -> tower_eq Y Y' -> parallel X Y -> parallel X' Y'.
Proof.
  destruct X, Y, X', Y'; simpl; try tauto;
    intros [src [dst _]] [src' [dst' _]] [same_src same_dst].
  split; eauto using tower_eq_trans, tower_eq_symm.
Qed.

Theorem is_cell_invariant K n X Y : tower_eq X Y -> is_cell K n X -> is_cell K n Y.
Proof.
  revert X Y. induction n as [|n IH]; intros [c|s u c] [c'|s' u' c']; simpl; try tauto.
  - intros counts (w & equal & basis_w).
    exists w. split; [|exact basis_w].
    exact (Permutation_trans (Permutation_sym counts) equal).
  - intros [src [dst counts]] [s_wf [u_wf [parallel_b [chain basis_c]]]].
    repeat split; try (eapply IH; eassumption).
    + exact (parallel_transport s u s' u' src dst parallel_b).
    + exact (transport_chain_equation K c c' (top s) (top s') (top u) (top u')
        counts (tower_eq_top s s' src) (tower_eq_top u u' dst) chain).
    + exact (Permutation_Forall counts basis_c).
Qed.
