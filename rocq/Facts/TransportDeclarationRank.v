(* Turn the bound on a numbered transport template into the declaration
   bounds. The full comparison has two additional displayed operands. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions SignaturePrefixCosts PostcomposeRank
  OverDeclarationRank TransportBoundaryRank TransportRankInstance TransportTemplateRank FamilyPairRank
  PartialSignatureRank StructurePairSubstitution.

Local Ltac family_shape :=
  eexists _,_,_; split; [reflexivity|]; split;
    [first [left; reflexivity | right; apply PostcomposeRank.numbered_terms_length]
    | first [apply PostcomposeRank.numbered_terms_rank | constructor]].

Local Lemma lookup_transport_family cost es A :
  exists v s data, target_fam es A = Fam v s data /\ (length data = 0 \/ length data = fib_size) /\
    Forall (fun t => term_rank cost t <= 1) data.
Proof.
  unfold target_fam, el_of.
  destruct (locate es (target_of A)) as [[[[later e] earlier] j]|]; [|family_shape].
  destruct later as [|first later]; [family_shape|].
  destruct first; try solve [family_shape | destruct e; family_shape].
  all: destruct later as [|second later]; [destruct e; family_shape|].
  all: destruct second; try solve [family_shape]; destruct e; family_shape.
Qed.

Local Definition prefix_size cost es := signature_prefix_rank (entry_rank cost) es.

Local Lemma declared_transport_template cost es :
  exists P args, transport_pair_rank cost P <= transported_prefix_template_limit es /\
    Forall (fun t => term_rank cost t <= S (prefix_size cost es)) args /\
    forall tail, sub_pair (boundary_image (args ++ tail)) P = cell_transport es.
Proof.
  destruct (declared es) as [[A records] o] eqn:previous.
  destruct (lookup_transport_family cost es A) as (v & s & G & family & width & each).
  set (H := view A). set (g := S (sum_sizes entry_geometry es)). set (n := S (prefix_size cost es)).
  set (args := transport_boundary_arguments H G (var o)).
  set (T := transport (dim H) (Fam v s (vs (S (shape_size H)) (length G)))
    (generic 1 H) (var (S (shape_size H + length G)))).
  exists T, args. split.
  - pose proof (OverDeclarationRank.declared_boundary_slots es A records o previous) as geometry.
    rewrite view_geometry_rank in geometry.
    change (1 + length (inputs H) + dim H <= g) in geometry.
    destruct (generic_hom_parts_rank cost 1 H) as (inputs_eq & dim_eq & heads).
    change (transport_pair_rank cost T <= transport_template_multiplier g g). unfold T.
    eapply Nat.le_trans with (transport_template_multiplier g (dim H));
      [apply transport_template_rank|apply transport_template_multiplier_monotone; lia].
    + lia.
    + lia.
    + exact heads.
    + rewrite PostcomposeRank.numbered_terms_length. exact width.
    + apply PostcomposeRank.numbered_terms_rank.
    + reflexivity.
  - split.
    + unfold args. apply transport_boundary_arguments_rank.
      * eapply hom_parts_rank_monotone; [|apply view_parts_rank].
        exact (declared_type_prefix_rank cost es A records o previous).
      * eapply Forall_impl; [|exact each]. intros term lower. cbn beta in lower. unfold n. lia.
      * exact (Nat.le_add_r 1 (prefix_size cost es)).
    + intros tail. unfold cell_transport. rewrite previous, family. fold H T args.
      unfold T. apply transport_boundary_substitution; [reflexivity|].
      intros j t selected. apply TransportBoundaryRank.boundary_image_inside.
      change (nth_error args j = Some t) in selected.
      rewrite nth_error_app1; [exact selected|]. apply nth_error_Some. now rewrite selected.
Qed.

Local Lemma images_rank cost n args :
  1 <= n -> Forall (fun t => term_rank cost t <= n) args ->
  forall i, term_rank cost (boundary_image args i) <= n.
Proof.
  intros positive ranks [|i]; [exact positive|].
  change (term_rank cost (at_ args i) <= n). now apply ElReserve.bounded_template_images.
Qed.

Lemma over_cell_first_context_rank cost es w records :
  context_rank cost (map (part_ty es (over_cell_first w records))
    (rev (seq 0 (entry_size (over_cell_first w records))))) <=
  entry_rank cost (over_cell_first w records) + S (transported_prefix_template_limit es) * S (prefix_size cost es).
Proof.
  destruct (declared_transport_template cost es) as (P & args & template & ranks & action).
  set (n := S (prefix_size cost es)) in *.
  assert (transport_rank : transport_pair_rank cost (cell_transport es) <= transported_prefix_template_limit es * n).
  { specialize (action []). rewrite app_nil_r in action. rewrite <- action.
    eapply Nat.le_trans; [apply substituted_pair_rank|now apply Nat.mul_le_mono_r].
    - unfold n. lia.
    - apply images_rank; [unfold n; lia|exact ranks]. }
  change (S (type_rank cost (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w)) + 0 <=
    1 + term_rank cost w + S (transported_prefix_template_limit es)*n).
  rewrite equality_type_rank, Nat.mul_succ_l. unfold transport_pair_rank in transport_rank. unfold n in *. lia.
Qed.

Lemma over_cell_context_rank cost es w c inverse records :
  context_rank cost (map (part_ty es (over_cell w c inverse records))
    (rev (seq 0 (entry_size (over_cell w c inverse records))))) <=
  full_transport_declaration_limit es *
    S (prefix_size cost es + entry_rank cost (over_cell w c inverse records)).
Proof.
  destruct (declared_transport_template cost es) as (P & args & template & ranks & action).
  set (B := transported_prefix_template_limit es) in *.
  set (n := S (prefix_size cost es + entry_rank cost (over_cell w c inverse records))).
  set (f := boundary_image (args ++ [w;c])).
  set (Q := Pair (pT P) (pS P) (var (S (length args))) (var (S (length args+1)))).
  set (T := cell_transport es). set (V := Pair (pT T) (pS T) w c).
  assert (positive : 1 <= n) by (unfold n; lia).
  assert (f_rank : forall i, term_rank cost (f i) <= n).
  { unfold f. apply images_rank; [exact positive|].
    apply Forall_app. split.
    - eapply Forall_impl; [|exact ranks]. intros t bound. cbn beta in bound. unfold n. lia.
    - repeat apply Forall_cons; try apply Forall_nil. all: unfold n; cbn [entry_rank sum_sizes fold_right]; lia. }
  assert (lifted : forall i, term_rank cost (up_sub 1 f i) <= n).
  { exact (SyntaxRankActions.lifted_substitution_images_fit cost n 1 f positive f_rank). }
  assert (Q_small : transport_pair_rank cost Q <= B+2).
  { unfold Q, transport_pair_rank in *; cbn [pT pS fst_ snd_ term_rank]. lia. }
  assert (T_image : sub_pair f P = T) by apply action.
  assert (V_image : sub_pair f Q = V).
  { assert (W_image : f (S (length args)) = w).
    { apply TransportBoundaryRank.boundary_image_inside. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    assert (C_image : f (S (length args+1)) = c).
    { apply TransportBoundaryRank.boundary_image_inside. rewrite nth_error_app2 by lia.
      replace (length args+1-length args) with 1 by lia. reflexivity. }
    unfold Q, V. rewrite <- T_image. unfold sub_pair. cbn [pT pS fst_ snd_].
    change (Pair (sub_ty f (pT P)) (sub_ty (up_sub 1 f) (pS P)) (f (S (length args)))
       (f (S (length args+1))) = Pair (sub_ty f (pT P)) (sub_ty (up_sub 1 f) (pS P)) w c).
    now rewrite W_image, C_image. }
  pose proof (substituted_type_rank cost n (eq_fst P Q) f positive f_rank) as first.
  pose proof (substituted_type_rank cost n (eq_snd_over P Q) (up_sub 1 f) positive lifted) as second.
  rewrite eq_fst_substitution, T_image, V_image in first.
  rewrite eq_snd_over_substitution, T_image, V_image in second.
  pose proof (pair_first_equality_rank cost P Q) as first_template.
  pose proof (pair_second_equality_over_rank cost P Q B (B+2) template Q_small) as second_template.
  change (S (type_rank cost (eq_snd_over T V)) + (S (type_rank cost (eq_fst T V)) + 0) <=
    full_transport_declaration_limit es*n).
  unfold full_transport_declaration_limit. fold B.
  assert (scale_two : 2 <= 2*n) by lia.
  eapply Nat.le_trans with ((2 + (type_rank cost (eq_snd_over P Q) + type_rank cost (eq_fst P Q)))*n).
  - rewrite !Nat.mul_add_distr_r. lia.
  - apply Nat.mul_le_mono_r. lia.
Qed.
