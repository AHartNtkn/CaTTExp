From CaTTExp.Tests Require Import OverStar Def19FillerTargetTyping.
From CaTTExp.Checker Require Import Registry.

Local Definition accepted (r : result_) :=
  match r with fine => true | _ => false end.
Local Definition admitted (r : registry_result) :=
  match r with registry_ok => true | _ => false end.

Local Lemma accepted_equiv r : accepted r = true <-> r = fine.
Proof. destruct r; cbn [accepted admitted]; intuition discriminate. Qed.
Local Lemma admitted_equiv r : admitted r = true <-> r = registry_ok.
Proof. destruct r; cbn [accepted admitted]; intuition discriminate. Qed.

Local Lemma target_readback_infers :
  generic_target_matches_fixture tt = true ->
  exists A, generic_target_inference tt = inl A.
Proof.
  unfold generic_target_matches_fixture.
  destruct (generic_target_inference tt) as [A | failure]; [eauto | discriminate].
Qed.
