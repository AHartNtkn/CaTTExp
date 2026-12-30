(* The declaration after a projected field uses the prefix only for the
   field type, its variable, and the base and variable of the projection. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank TypingSignatureGeometry SignaturePrefixCosts PartialSignatureRank PostcomposeRank.

Local Lemma declared_boundary_slots es A records o :
  declared es = (A, records, o) -> type_geometry A <= S (sum_sizes entry_geometry es).
Proof.
  assert (weaken_slots : forall n T, type_geometry (wk_ty n T) = type_geometry T).
  { intros. unfold wk_ty, ren_ty. apply traversed_type_geometry. }
  destruct es as [|e es]; [intros [= <- _ _]; cbn [type_geometry sum_sizes fold_right]; lia|].
  destruct e; cbn [declared]; try (intros [= <- _ _]; cbn [type_geometry]; lia).
  - intros [= <- _ _]. rewrite weaken_slots.
    pose proof (member_size_le_sum entry_geometry (field A0 r) (field A0 r :: es) (or_introl eq_refl)) as field_slots.
    cbn [entry_geometry] in field_slots. lia.
  - destruct es as [|e es]; [intros [= <- _ _]; cbn [type_geometry]; lia|].
    destruct e; try (intros [= <- _ _]; cbn [type_geometry]; lia).
    intros [= <- _ _]. rewrite weaken_slots.
    pose proof (member_size_le_sum entry_geometry (field A0 r) (over w :: field A0 r :: es)
      (or_intror (or_introl eq_refl))) as field_slots.
    cbn [entry_geometry] in field_slots. lia.
Qed.

Local Lemma projected_base_map_rank cost es i p B :
  proj_of es i = Some (p,B) -> term_rank cost p = 1.
Proof.
  unfold proj_of. destruct (locate es i) as [[[[later e] earlier] j]|]; [|discriminate].
  destruct later as [|pr later]; [discriminate|]. destruct pr, e; try discriminate.
  now intros [= <- _].
Qed.

Theorem over_declared_context_rank cost es w :
  context_rank cost (map (part_ty es (over w)) (rev (seq 0 (entry_size (over w))))) <=
  entry_rank cost (over w) + entry_prefix_multiplier (over w) es *
    S (signature_prefix_rank (entry_rank cost) es).
Proof.
  change (S (type_rank cost (part_ty es (over w) 0)) + 0 <=
    1 + term_rank cost w + S (2 * postcompose_multiplier (S (sum_sizes entry_geometry es))
      (2 + S (sum_sizes entry_geometry es))) * S (signature_prefix_rank (entry_rank cost) es)).
  cbn [part_ty]. destruct (declared es) as [[A records] o] eqn:earlier.
  destruct (proj_of es (target_of A)) as [[p B]|] eqn:projected.
  - set (g := S (sum_sizes entry_geometry es)).
    set (n := S (signature_prefix_rank (entry_rank cost) es)).
    pose proof (declared_boundary_slots es A records o earlier) as shape.
    fold g in shape. rewrite view_geometry_rank in shape.
    pose proof (declared_type_prefix_rank cost es A records o earlier) as A_small. fold n in A_small.
    pose proof (projected_base_prefix_rank cost es (target_of A) p B projected) as B_small.
    pose proof (projected_base_map_rank cost es (target_of A) p B projected) as p_small.
    assert (parts : hom_parts_rank cost n (view A)).
    { eapply hom_parts_rank_monotone; [exact A_small|apply view_parts_rank]. }
    assert (n_positive : 1 <= n) by (unfold n; lia).
    assert (t_bound : term_rank cost (var o) <= n) by exact n_positive.
    assert (b_bound : term_rank cost B <= n) by (unfold n; lia).
    assert (p_bound : term_rank cost p <= n) by lia.
    destruct (postcompose_rank cost g (view A) (var o) B p n n_positive ltac:(lia) ltac:(lia)
      parts t_bound b_bound p_bound) as [type_small term_small].
    rewrite equality_type_rank.
    rewrite Nat.mul_succ_l, <- Nat.mul_assoc. lia.
  - cbn [type_rank]. rewrite Nat.mul_succ_l. lia.
Qed.
