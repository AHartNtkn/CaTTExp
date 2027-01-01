(* The codomain of an iterated relative diagonal is covariant in a signature.
   It is the domain of the raw section. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import LastCommaCovariance RelativePlacementTransport
  RelativeTruncationIterated.
Import ListNotations.

Theorem iterated_diagonal_source_covariant n vis X B p :
  cov vis [] None X -> cov vis [] None B ->
  cov vis [] None (fst (diagonals n X B p)).
Proof.
  revert B p. induction n as [|n IH]; intros B p X_cov B_cov.
  - exact B_cov.
  - rewrite diagonals_successor.
    pose proof (IH B p X_cov B_cov) as previous.
    destruct (diagonals n X B p) as [D d]. cbn [fst] in *.
    apply covariance_of_pull.
    + exact (covariance_after_prefix [carrier] vis X X_cov).
    + exact (covariance_after_prefix [canonical_first X;carrier] vis X X_cov).
    + exact (covariance_after_prefix [canonical_second X;canonical_first X;carrier] vis D previous).
Qed.
