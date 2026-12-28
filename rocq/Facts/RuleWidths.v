(* The binder widths in syntax agree with the generated rule telescopes. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import Substitution.
Import ListNotations.

Lemma sg_ctx_length es : length (sg_ctx es) = total entry_size es.
Proof.
  induction es as [|e es IH]; [reflexivity|].
  cbn [sg_ctx total]. now rewrite length_app, length_map, length_rev, length_seq, IH.
Qed.

Lemma mor_ctx_length P σ τ ones : length (mor_ctx P σ τ ones) = sg_mor P.
Proof. unfold mor_ctx. now rewrite length_map, length_rev, length_seq. Qed.

Local Lemma wk_signature_mor_length n P : sg_mor (wk_sg n P) = sg_mor P.
Proof.
  destruct P as [d es]. unfold wk_sg, sg_mor.
  change (total mor_size (entries (tr_sg (nat -> nat) (fun f i => var (f i)) up_ren (Nat.add n) (Sg First es))) =
    total mor_size es).
  apply total_tr, mor_size_tr.
Qed.

Lemma contraction_telescope_length Γ E K :
  contracts_to Γ E = Some K -> length (telescope K) = tel_size E.
Proof.
  destruct E as [left g A u|P s|P s|Xs Ys A bs p q r|left A C Ws t];
    cbn [contracts_to tel_size].
  - intros [= <-]. reflexivity.
  - destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))); try discriminate;
    intros [= <-]; apply mor_ctx_length.
  - destruct (subst_ok Γ s (sg_ctx (entries P))); [|discriminate]. intros [= <-].
    cbn [telescope]. rewrite length_app, mor_ctx_length, wk_signature_mor_length, sg_ctx_length.
    unfold sg_size. lia.
  - intros computed.
    pose proof (f_equal (option_map (fun K => length (telescope K))) computed) as width.
    change (Some 4 = Some (length (telescope K))) in width. now injection width.
  - intros [= <-]. reflexivity.
Qed.

Local Lemma fold_cons_length {A B} (f : list A -> B -> A) xs base :
  length (fold_left (fun ys x => f ys x :: ys) xs base) = length xs + length base.
Proof.
  revert base. induction xs as [|x xs IH]; intro base; [reflexivity|].
  cbn [fold_left length]. rewrite IH. cbn [length]. lia.
Qed.

Lemma one_mor_length d es σ : length (one_mor d es σ) = total mor_size es.
Proof.
  revert σ. induction es as [|e es IH]; intros σ; [reflexivity|].
  cbn [one_mor total]. now rewrite fold_cons_length, length_seq, IH.
Qed.

Lemma subst_ok_length Γ s Δ ps : subst_ok Γ s Δ = Some ps -> length s = length Δ.
Proof.
  revert Δ ps. induction s as [|t s IH]; intros [|A Δ] ps; cbn [subst_ok]; try discriminate.
  - reflexivity.
  - destruct (subst_ok Γ s Δ) as [tail|] eqn:computed; [|discriminate].
    intro same. cbn [length]. now rewrite (IH Δ tail computed).
Qed.

Lemma contraction_point_length Γ E K :
  contracts_to Γ E = Some K -> length (point_ K) = tel_size E.
Proof.
  destruct E as [left g A u|P s|P s|Xs Ys A bs p q r|left A C Ws t];
    cbn [contracts_to tel_size].
  - intros [= <-]. reflexivity.
  - destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))); try discriminate;
    intros [= <-]; cbn [point_]; unfold lifts; now rewrite length_map, length_rev, length_seq.
  - destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:checked; [|discriminate]. intros [= <-].
    cbn [point_]. rewrite length_app, one_mor_length, (subst_ok_length Γ s _ _ checked), sg_ctx_length.
    unfold sg_size, sg_mor. lia.
  - intros computed.
    pose proof (f_equal (option_map (fun K => length (point_ K))) computed) as width.
    change (Some 4 = Some (length (point_ K))) in width. now injection width.
  - intros [= <-]. reflexivity.
Qed.
