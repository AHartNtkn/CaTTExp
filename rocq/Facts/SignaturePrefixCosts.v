(* Generated entries can read a declared field or projected base. Bound
   these lookups by the prefix's rank before analyzing any builder. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank TypingSignatureGeometry SyntaxRankActions SourceMap.

Lemma signature_prefix_member_rank weight es e :
  In e es -> weight e <= signature_prefix_rank weight es.
Proof.
  induction es as [|a es IH]; [contradiction|]. cbn [In signature_prefix_rank].
  intros [<-|member]; [lia|specialize (IH member); lia].
Qed.

Lemma declared_type_prefix_rank cost es A records o :
  declared es = (A, records, o) -> type_rank cost A <= 1 + signature_prefix_rank (entry_rank cost) es.
Proof.
  destruct es as [|e es]; [intros [= <- _ _]; cbn [type_rank]; lia|].
  destruct e; cbn [declared]; try (intros [= <- _ _]; cbn [type_rank]; lia).
  - intros [= <- _ _]. eapply Nat.le_trans; [apply weakening_type_rank|].
    pose proof (signature_prefix_member_rank (entry_rank cost) (field A0 r :: es) (field A0 r) (or_introl eq_refl)) as part.
    cbn [entry_rank] in part. lia.
  - destruct es as [|e es]; [intros [= <- _ _]; cbn [type_rank]; lia|].
    destruct e; try (intros [= <- _ _]; cbn [type_rank]; lia).
    intros [= <- _ _]. eapply Nat.le_trans; [apply weakening_type_rank|].
    pose proof (signature_prefix_member_rank (entry_rank cost) (over w :: field A0 r :: es) (field A0 r)
      (or_intror (or_introl eq_refl))) as part. cbn [entry_rank] in part. lia.
Qed.

Lemma projected_base_prefix_rank cost es i p B :
  proj_of es i = Some (p, B) -> term_rank cost B <= signature_prefix_rank (entry_rank cost) es.
Proof.
  unfold proj_of, locate.
  destruct (locate_ [] es i) as [[[[later e] earlier] j]|] eqn:located; [|discriminate].
  destruct later as [|pr later]; [discriminate|]. destruct pr; try discriminate. destruct e; try discriminate.
  intros [= _ <-]. eapply Nat.le_trans; [apply weakening_term_rank|].
  destruct (locate_decomposition es [] i (proj B0 :: later) carrier earlier j located) as [layout _].
  change (rev (proj B0 :: later) ++ carrier :: earlier = es) in layout.
  assert (in_prefix : In (proj B0) es).
  { rewrite <- layout. apply in_or_app. left. apply (Logic.proj1 (in_rev (proj B0 :: later) (proj B0))). now left. }
  pose proof (signature_prefix_member_rank (entry_rank cost) es (proj B0) in_prefix) as part.
  cbn [entry_rank] in part. lia.
Qed.
