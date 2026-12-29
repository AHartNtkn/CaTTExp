(* Head bounds for the signature builders used by the primitive symbols. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds SignatureHeadBounds NamedHeadBounds.

Definition bounded_entries n := Forall (fun e => entry_head_bound e <= n).

Lemma bounded_sig n d width es args :
  bounded_entries n es -> bounded_terms n args -> signature_head_bound (sig d width es args) <= n.
Proof. intros. apply signature_template_head_bound; now apply list_head_bound_iff. Qed.

Lemma bounded_Inv1 n X Y :
  term_head_bound X <= n -> term_head_bound Y <= n -> type_head_bound (Inv1 X Y) <= n.
Proof. intros. apply bounded_eqT; auto using Nat.le_0_l. Qed.

Lemma bounded_Inv2 n X Y t c :
  term_head_bound X <= n -> term_head_bound Y <= n -> term_head_bound t <= n -> term_head_bound c <= n ->
  type_head_bound (Inv2 X Y t c) <= n.
Proof.
  intros. unfold Inv2. apply bounded_eqT; [| |assumption].
  - apply bounded_maps. split; [now constructor|assumption].
  - apply bounded_cong_T; auto using Nat.le_0_l.
Qed.

Lemma bounded_top n : term_head_bound top <= n.
Proof. apply Nat.le_0_l. Qed.

Lemma bounded_bang n X : term_head_bound X <= n -> term_head_bound (bang X) <= n.
Proof.
  intros X_bound.
  change (Nat.max 0 (Nat.max (term_head_bound X) 0) <= n).
  rewrite Nat.max_0_l, Nat.max_0_r. exact X_bound.
Qed.

Lemma bounded_pull_sg n E S X p f :
  bounded_terms n [E; S; X; p; f] -> signature_head_bound (pull_sg E S X p f) <= n.
Proof.
  intro arguments. unfold pull_sg. apply bounded_sig; [|exact arguments].
  do 4 (constructor; [apply Nat.le_0_l|]). constructor.
Qed.

Lemma bounded_pull n E S X p f :
  bounded_terms n [E; S; X; p; f] -> term_head_bound (pull E S X p f) <= n.
Proof. apply bounded_pull_sg. Qed.

Lemma bounded_comma_ob_sg n flip g N X P a b :
  bounded_terms n [N; X; P; a; b] -> signature_head_bound (comma_ob_sg flip g N X P a b) <= n.
Proof.
  intros args. unfold comma_ob_sg. apply bounded_sig; [|exact args].
  destruct flip; do 4 (constructor; [apply Nat.le_0_l|]); constructor.
Qed.

Lemma bounded_times_sg n A B :
  term_head_bound A <= n -> term_head_bound B <= n -> signature_head_bound (times_sg A B) <= n.
Proof. intros. apply bounded_comma_ob_sg. repeat constructor; auto using bounded_top, bounded_bang. Qed.

Lemma bounded_tensor_sg n A B :
  term_head_bound A <= n -> term_head_bound B <= n -> signature_head_bound (tensor_sg A B) <= n.
Proof.
  intros. apply bounded_sig.
  - do 2 (constructor; [apply Nat.le_0_l|]). constructor.
  - now repeat constructor.
Qed.

Lemma bounded_times n A B :
  term_head_bound A <= n -> term_head_bound B <= n -> term_head_bound (times A B) <= n.
Proof. apply bounded_times_sg. Qed.

Lemma bounded_tensor n A B :
  term_head_bound A <= n -> term_head_bound B <= n -> term_head_bound (tensor A B) <= n.
Proof. apply bounded_tensor_sg. Qed.
