(* Opaque body expansion through a registry and under a signature binder. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import NullaryProductFormation.

Local Definition first_def := Opaque [] star top.
Local Definition second_def := Opaque [] star (op symbol_count []).
Local Definition registry := [first_def; second_def].

Local Lemma empty_formed Σ : derivable Σ (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma star_formed Σ : derivable Σ (j_ty [] star).
Proof. eapply derive; [apply r_star|now constructor; [apply empty_formed|constructor]]. Qed.

Local Lemma empty_sub Σ : derivable Σ (j_sub [] [] []).
Proof.
  eapply derive; [apply r_sub|].
  constructor; [apply empty_formed|]. constructor; [|constructor].
  eapply derive; [apply r_args_empty|]. constructor; [apply empty_formed|constructor].
Qed.

Example checked_registry : definitions_ok registry.
Proof.
  change (definitions_ok ([first_def] ++ [second_def])).
  apply (one_more [first_def] [] star (op symbol_count [])).
  - change (definitions_ok ([] ++ [first_def])).
    apply (one_more [] [] star top); [constructor | apply top_typed, empty_formed | apply star_formed | exact I].
  - apply term_derivation_iff. exists [j_sub [] [] []].
    split; [reflexivity|]. constructor; [apply empty_sub|constructor].
  - apply star_formed.
  - exact I.
Qed.

Example unfolds_later_body_then_earlier_body :
  unfold_registry registry (j_tm [] (op (S symbol_count) []) star) =
  j_tm [] top star.
Proof. reflexivity. Qed.

Local Definition use_in_signature (f : tm) :=
  gen (Sg First
    [field (cell Eq 1 (maps [var 1] (var 1)) f (var 0)) [Some 1];
      field (maps [var 0] (var 0)) [Some 1]; carrier]) 0.

Example unfolds_at_a_bound_argument :
  unfold_tm symbol_count (id_ob (var 0)) (use_in_signature (op symbol_count [var 1])) =
  use_in_signature (id_ob (var 1)).
Proof. reflexivity. Qed.
