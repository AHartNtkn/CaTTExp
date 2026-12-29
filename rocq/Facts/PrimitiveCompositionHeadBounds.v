(* The named associativity and whiskering templates preserve head bounds. *)
From CaTTExp.Kernel Require Import Operations.
From CaTTExp.Facts Require Import OperationHeadBounds NamedHeadBounds.

Lemma bounded_comp3 n W X Y Z f g h :
  bounded_terms n [W; X; Y; Z; f; g; h] -> term_head_bound (comp3 W X Y Z f g h) <= n.
Proof.
  intros heads. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (W_bound & X_bound & Y_bound & Z_bound & f_bound & g_bound & h_bound & _).
  unfold comp3. apply bounded_thenm. repeat constructor; auto.
  apply bounded_thenm. now repeat constructor.
Qed.

Lemma bounded_assoc n W X Y Z f g h :
  bounded_terms n [W; X; Y; Z; f; g; h] -> term_head_bound (assoc W X Y Z f g h) <= n.
Proof.
  intro args. unfold assoc. apply bounded_gencoh.
  - repeat constructor; apply Nat.le_0_l.
  - apply Nat.le_0_l.
  - exact args.
Qed.

Lemma bounded_whisk_eq n W X Y f g g' c :
  bounded_terms n [W; X; Y; f; g; g'; c] ->
  term_head_bound (whisk_eq W X Y f g g' c) <= n.
Proof.
  intro args. unfold whisk_eq. apply bounded_gencoh.
  - repeat constructor; apply Nat.le_0_l.
  - apply Nat.le_0_l.
  - exact args.
Qed.
