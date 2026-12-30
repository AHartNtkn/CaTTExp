(* Rank the numbered transport template one boundary dimension at a time.
   Its recursive inputs remain variable boundaries. The nonlinear arithmetic
   here bounds the template, before any raw operand is substituted. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions PostcomposeRank
  Substitution ConeSubstitution GenericTemplateInstantiation ReflexivityRank
  FamilyPairRank TransportRankInstance CommaTransportRank PartialSignatureRank.

Local Lemma term_is_weakening n t : sub (fun i => var (n+i)) t = wk n t.
Proof.
  transitivity (sub var (wk n t)).
  - symmetry. unfold wk. apply Substitution.ren_sub. reflexivity.
  - apply sub_tm_identity. intro i. reflexivity.
Qed.

Local Lemma weaken_hom_parts cost n H m :
  hom_parts_rank cost n H ->
  let Q := sub_hom (fun i => var (m+i)) H in
  length (inputs Q) = length (inputs H) /\ dim Q = dim H /\ hom_parts_rank cost n Q.
Proof.
  intros (ins & out & fs). unfold sub_hom, hom_parts_rank, inputs, output, dim in *.
  cbn [base_of faces option_map]. destruct (base_of H) as [[Xs Z]|] eqn:base.
  all: split; [cbn [inputs base_of]; try reflexivity; apply length_map|].
  all: split; [cbn [dim faces]; apply length_map|].
  all: cbn [inputs output faces base_of option_map] in *; repeat split.
  - unfold sub_args. rewrite Forall_map. eapply Forall_impl; [|exact ins].
    intros t small. rewrite term_is_weakening. eapply Nat.le_trans; [apply weakening_term_rank|exact small].
  - rewrite term_is_weakening. eapply Nat.le_trans; [apply weakening_term_rank|exact out].
  - rewrite Forall_map. eapply Forall_impl; [|exact fs]. intros [[k a] b] [a_small b_small].
    cbn beta iota. rewrite !term_is_weakening. split; eapply Nat.le_trans; [apply weakening_term_rank|exact a_small|apply weakening_term_rank|exact b_small].
  - constructor.
  - exact out.
  - rewrite Forall_map. eapply Forall_impl; [|exact fs]. intros [[k a] b] [a_small b_small].
    cbn beta iota. rewrite !term_is_weakening. split; eapply Nat.le_trans; [apply weakening_term_rank|exact a_small|apply weakening_term_rank|exact b_small].
Qed.

Local Lemma weakened_view_parts cost n H m :
  hom_parts_rank cost n H ->
  let Q := view (wk_ty m (ty_of H)) in
  length (inputs Q) = length (inputs H) /\ dim Q = dim H /\ hom_parts_rank cost n Q.
Proof.
  intro parts.
  assert (same_base : base_of (view (ty_of H)) = base_of H)
    by exact (f_equal base_of (template_view_hom H)).
  assert (same_faces : faces (view (ty_of H)) = faces H)
    by exact (f_equal faces (template_view_hom H)).
  assert (view_parts : hom_parts_rank cost n (view (ty_of H))).
  { unfold hom_parts_rank, inputs, output in *. now rewrite same_base, same_faces. }
  unfold wk_ty. rewrite ren_ty_as_sub, view_substitution.
  pose proof (weaken_hom_parts cost n (view (ty_of H)) m view_parts) as (arity & degree & ranks).
  unfold inputs in arity. rewrite same_base in arity. unfold dim in degree. rewrite same_faces in degree.
  now split.
Qed.

Local Lemma comma_budget_positive : 4 <= comma_template_limit.
Proof.
  unfold comma_template_limit. eapply Nat.le_trans; [|apply Nat.le_add_r].
  apply Nat.leb_le. lazy. reflexivity.
Qed.

Local Lemma transport_step_allowance_monotone a b : a <= b ->
  transport_step_allowance a <= transport_step_allowance b.
Proof.
  intro below. unfold transport_step_allowance.
  apply Nat.add_le_mono_r, Nat.add_le_mono.
  - apply Nat.add_le_mono; [|now apply Nat.mul_le_mono_l].
    apply Nat.mul_le_mono; [|exact below].
    apply Nat.mul_le_mono; [|lia]. apply Nat.mul_le_mono_l. lia.
  - apply Nat.mul_le_mono; now apply Nat.mul_le_mono_l.
Qed.

Lemma transport_template_multiplier_monotone g a b : a <= b ->
  transport_template_multiplier g a <= transport_template_multiplier g b.
Proof.
  assert (increases : forall depth, transport_template_multiplier g depth <= transport_template_multiplier g (S depth)).
  { induction depth as [|depth IH].
    - cbn [transport_template_multiplier]. pose proof comma_budget_positive. lia.
    - change (comma_template_limit + 16*transport_step_allowance (4*g+3+transport_template_multiplier g depth) <=
        comma_template_limit + 16*transport_step_allowance (4*g+3+transport_template_multiplier g (S depth))).
      now apply Nat.add_le_mono_l, Nat.mul_le_mono_l, transport_step_allowance_monotone, Nat.add_le_mono_l. }
  induction 1; [reflexivity|]. eapply Nat.le_trans; [exact IHle|apply increases].
Qed.

Theorem transport_template_rank cost g depth v s H G r :
  length (inputs H) <= g -> dim H <= g -> hom_parts_rank cost 1 H ->
  (length G = 0 \/ length G = fib_size) -> Forall (fun t => term_rank cost t <= 1) G ->
  term_rank cost r <= 1 ->
  transport_pair_rank cost (transport depth (Fam v s G) H r) <= transport_template_multiplier g depth.
Proof.
  revert H G r. induction depth as [|depth IH]; intros H G r arity degree parts width family r_small.
  - change (1+1+term_rank cost r+term_rank cost r <= 4). lia.
  - cbn [transport]. destruct (rev (faces H)) as [|[[k a] b] [|head tail]] eqn:boundary.
    + change (1+1+term_rank cost r+term_rank cost r <=
        comma_template_limit + 16 * transport_step_allowance (4*g+3 + transport_template_multiplier g depth)).
      pose proof comma_budget_positive. lia.
    + assert (inputs_small : term_rank cost (nth 0 (inputs H) (var 0)) <= 1).
      { destruct parts as (ins & _). destruct (inputs H) as [|t ts]; [reflexivity|]. exact (Forall_inv ins). }
      destruct parts as (_ & out & fs).
      apply Forall_rev in fs. rewrite boundary in fs.
      destruct (Forall_inv fs) as [a_small b_small].
      cbn [transport_template_multiplier]. destruct v. all:
        eapply Nat.le_trans; [now apply comma_transport_operand_rank|apply Nat.le_add_r].
    + cbv zeta.
      set (H' := upto depth H).
      set (A := ty_of H').
      set (gap := gap_of H).
      set (Ta := transport depth (Fam v s G) H' a).
      set (Tb := transport depth (Fam v s G) H' b).
      set (Y := transport depth (wk_fam 2 (Fam v s G)) (view (wk_ty 2 A)) (var 1)).
      set (B := transport_template_multiplier g depth).
      set (M := 4*g+3+B).
      set (R := 64*S M*S M*M).
      set (U := M*(1+M)).
      set (L := transport_step_allowance M).
      assert (room : R+64*M+U+64 <= L).
      { unfold L, R, U, transport_step_allowance. nia. }
      assert (enough : 1 <= M) by (unfold M; lia).
      assert (smaller_parts : hom_parts_rank cost 1 H') by (apply PostcomposeRank.upto_parts_rank, parts).
      assert (arity' : length (inputs H') <= g) by (unfold H'; now rewrite PostcomposeRank.upto_arity).
      assert (degree' : dim H' <= g) by (unfold H'; pose proof (PostcomposeRank.upto_dim H depth); lia).
      pose proof (hom_type_rank_bound cost g 1 H' (Nat.le_refl _) arity' degree' smaller_parts) as A_small.
      fold A in A_small.
      assert (a_small_b_small : term_rank cost a <= 1 /\ term_rank cost b <= 1).
      { destruct parts as (_ & _ & fs). apply Forall_rev in fs. rewrite boundary in fs. exact (Forall_inv fs). }
      destruct a_small_b_small as [a_small b_small].
      pose proof (IH H' G a arity' degree' smaller_parts width family a_small) as Ta_bound. fold Ta B in Ta_bound.
      pose proof (IH H' G b arity' degree' smaller_parts width family b_small) as Tb_bound. fold Tb B in Tb_bound.
      assert (Y_bound : transport_pair_rank cost Y <= B).
      { destruct (weakened_view_parts cost 1 H' 2 smaller_parts) as (insY & dimY & partsY). fold A in insY, dimY, partsY.
        unfold Y, B. change (transport_pair_rank cost (transport depth (Fam v s (map (wk 2) G))
          (view (wk_ty 2 A)) (var 1)) <= transport_template_multiplier g depth).
        apply IH; [lia|lia|exact partsY|now rewrite length_map| |reflexivity].
        rewrite Forall_map. eapply Forall_impl; [|exact family]. intros u small. cbn beta in small.
        eapply Nat.le_trans; [apply weakening_term_rank|exact small]. }
      assert (Ta_small : transport_pair_rank cost Ta <= M) by (unfold M; lia).
      assert (Tb_small : transport_pair_rank cost Tb <= M) by (unfold M; lia).
      assert (Y_small : transport_pair_rank cost Y <= M) by (unfold M; lia).
      assert (A_bound : type_rank cost A <= M) by (unfold M; lia).
      set (T := pT Ta).
      set (rho := reflT T (fst_ Ta)).
      set (C := eqT (wk_ty 2 T) (wk 2 (fst_ Ta)) (fst_ Y)).
      set (E := ePt true gap A a).
      set (o := con (ordinary_motive (wk_tel2 E)) (ren_ty (wk_in 2 2) C) (wk 2 rho) [var 0; var 1]).
      assert (T_bound : type_rank cost T <= M).
      { unfold transport_pair_rank in Ta_small. unfold T. lia. }
      assert (rho_small : term_rank cost rho <= R).
      { unfold rho, R. apply reflexivity_type_rank; [exact enough|exact T_bound|].
        unfold transport_pair_rank in Ta_small. lia. }
      assert (reflexivity_A : term_rank cost (refl (view A) a) <= R).
      { unfold R. now apply reflexivity_on_view_rank; try lia. }
      assert (C_small : type_rank cost C <= 1+3*M).
      { unfold C. rewrite equality_type_rank.
        pose proof (weakening_type_rank cost 2 T).
        pose proof (weakening_term_rank cost 2 (fst_ Ta)).
        unfold transport_pair_rank in Ta_small, Y_small. lia. }
      assert (o_small : term_rank cost o <= 11+7*M+R).
      { unfold o, E. change (wk_tel2 (ePt true gap A a)) with (ePt true gap (wk_ty 2 A) (wk 2 a)).
        rewrite point_contraction_rank. cbn [arguments_rank sum_sizes term_rank fold_right].
        pose proof (weakening_type_rank cost 2 A). pose proof (weakening_term_rank cost 2 a).
        pose proof (weakening_term_rank cost 2 rho). pose proof (renamed_type_rank cost (wk_in 2 2) C). lia. }
      assert (first_small : type_rank cost (eq_fst Ta Tb) <= L).
      { pose proof (pair_first_equality_rank cost Ta Tb). lia. }
      assert (second_small : type_rank cost (eq_snd_over Ta Tb) <= L).
      { pose proof (pair_second_equality_over_rank cost Ta Tb M M Ta_small Tb_small) as small.
        fold U in small. lia. }
      assert (fst_small : term_rank cost (con (ordinary_motive E) C rho [r;b]) <= L).
      { unfold E. rewrite point_contraction_rank. cbn [arguments_rank sum_sizes fold_right]. lia. }
      assert (comparison_small : type_rank cost (eq_snd (wk_pair 2 Ta) Y o) <= L).
      { assert (first_pair : transport_pair_rank cost (wk_pair 2 Ta) <= M) by
          (eapply Nat.le_trans; [apply weakened_pair_rank|exact Ta_small]).
        pose proof (pair_second_equality_rank cost (wk_pair 2 Ta) Y o M M first_pair Y_small) as small.
        fold U in small. lia. }
      assert (value_C : type_rank cost (eqT (wk_ty 2 (ty_at (pS Ta) (fst_ Ta)))
        (moved (wk_ty 2 T) (ren_ty (wk_in 1 2) (pS Ta)) (wk 2 (fst_ Ta)) (wk 2 (snd_ Ta))
          (wk 2 (fst_ Ta)) (var 1)) (wk 2 (snd_ Ta))) <= L).
      { rewrite equality_type_rank. pose proof (weakening_type_rank cost 2 (ty_at (pS Ta) (fst_ Ta))) as first.
        pose proof (family_type_instance_rank cost (pS Ta) (fst_ Ta)) as apart.
        assert (product : type_rank cost (pS Ta)*(1+term_rank cost (fst_ Ta)) <= U).
        { unfold U. apply Nat.mul_le_mono; unfold transport_pair_rank in Ta_small; lia. }
        pose proof (moved_term_rank cost (wk_ty 2 T) (ren_ty (wk_in 1 2) (pS Ta)) (wk 2 (fst_ Ta))
          (wk 2 (snd_ Ta)) (wk 2 (fst_ Ta)) (var 1)) as moved_small.
        cbn [term_rank] in moved_small. pose proof (weakening_type_rank cost 2 T).
        pose proof (renamed_type_rank cost (wk_in 1 2) (pS Ta)).
        pose proof (weakening_term_rank cost 2 (fst_ Ta)). pose proof (weakening_term_rank cost 2 (snd_ Ta)).
        unfold transport_pair_rank in Ta_small. lia. }
      assert (beta_one : term_rank cost (conb (ordinary_motive (path_from T (fst_ Ta)))
        (under1 (pS Ta)) (snd_ Ta)) <= L).
      { unfold path_from. rewrite point_contraction_beta_rank.
        pose proof (renamed_type_rank cost (fun n => match n with 0 => 1 | S n => n+2 end) (pS Ta)) as under.
        change (type_rank cost (under1 (pS Ta)) <= type_rank cost (pS Ta)) in under.
        unfold transport_pair_rank in Ta_small. lia. }
      assert (beta_comparison : term_rank cost (conb (ordinary_motive E) C rho) <= L).
      { unfold E. rewrite point_contraction_beta_rank. lia. }
      assert (con_refl_comparison : term_rank cost (con (ordinary_motive E) C rho [refl (view A) a;a]) <= 2*L).
      { unfold E. rewrite point_contraction_rank. cbn [arguments_rank sum_sizes fold_right]. lia. }
      pose proof (pair_first_equality_rank cost Ta Ta) as two_ends.
      set (inner := con (ordinary_motive (path_to (eq_fst Ta Ta) rho))
        (eqT (wk_ty 2 (ty_at (pS Ta) (fst_ Ta)))
          (moved (wk_ty 2 T) (ren_ty (wk_in 1 2) (pS Ta)) (wk 2 (fst_ Ta)) (wk 2 (snd_ Ta)) (wk 2 (fst_ Ta)) (var 1))
          (wk 2 (snd_ Ta)))
        (conb (ordinary_motive (path_from T (fst_ Ta))) (under1 (pS Ta)) (snd_ Ta))
        [conb (ordinary_motive E) C rho; con (ordinary_motive E) C rho [refl (view A) a; a]]).
      assert (inner_small : term_rank cost inner <= 7*L).
      { unfold inner, path_to. rewrite point_contraction_rank. cbn [arguments_rank sum_sizes fold_right]. lia. }
      assert (second_term : term_rank cost (con (ordinary_motive E) (eq_snd (wk_pair 2 Ta) Y o) inner [r;b]) <= 9*L).
      { unfold E at 1. rewrite point_contraction_rank. cbn [arguments_rank sum_sizes fold_right]. lia. }
      change (type_rank cost (eq_fst Ta Tb) + type_rank cost (eq_snd_over Ta Tb) +
        term_rank cost (con (ordinary_motive E) C rho [r;b]) +
        term_rank cost (con (ordinary_motive E) (eq_snd (wk_pair 2 Ta) Y o) inner [r;b]) <=
        comma_template_limit + 16*L).
      lia.
Qed.
