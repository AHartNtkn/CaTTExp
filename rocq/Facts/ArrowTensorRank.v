(* The cylinder and its coherence recurse together. A layer composes
   at most one new cell per boundary level. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank PostcomposeRank ArrowBoundaryRank
  ArrowCompositionRank ArrowEndpointRank SignatureRuleRank WhiskScope.

Local Lemma composition_fuel_monotone g a b : a <= b ->
  composition_multiplier g a <= composition_multiplier g b.
Proof.
  assert (increases : forall depth g, composition_multiplier g depth <= composition_multiplier g (S depth)).
  { induction depth as [|depth IH]; intro width.
    - apply composition_multiplier_positive.
    - change (composition_seed width * (1 + composition_multiplier (S width) depth) <=
        composition_seed width * (1 + composition_multiplier (S width) (S depth))).
      now apply Nat.mul_le_mono_l, Nat.add_le_mono_l. }
  induction 1; [reflexivity|]. eapply Nat.le_trans; [eassumption|apply increases].
Qed.

Local Lemma bounded_composition cost g n m t f :
  1 <= n -> bounded_cell cost g n t -> bounded_cell cost g n f ->
  bounded_cell cost g (composition_multiplier g (S g)*n) (cmp m t f).
Proof.
  intros positive t_rank f_rank. unfold cmp.
  eapply bounded_cell_monotone with (a := g)
    (n := composition_multiplier g (S (dim (hom_of t)))*n).
  - reflexivity.
  - apply Nat.mul_le_mono_r, composition_fuel_monotone.
    pose proof (Logic.proj2 (Logic.proj1 t_rank)). lia.
  - now apply composition_cell_rank.
Qed.

Local Lemma bounded_precomposition cost g n m f t :
  1 <= n -> bounded_cell cost g n f -> bounded_cell cost g n t ->
  bounded_cell cost g (composition_multiplier g (S g)*n) (pcmp m f t).
Proof.
  intros positive f_rank t_rank. unfold pcmp.
  destruct (dim (hom_of t) =? S m); [now apply bounded_composition|].
  eapply bounded_cell_monotone with (a := g)
    (n := composition_multiplier g (S (dim (hom_of t)))*n).
  - reflexivity.
  - apply Nat.mul_le_mono_r, composition_fuel_monotone.
    pose proof (Logic.proj2 (Logic.proj1 t_rank)). lia.
  - now apply composition_cell_rank.
Qed.

Local Lemma cmp_geometry m t f :
  length (inputs (hom_of (cmp m t f))) = length (inputs (hom_of t)) /\
  dim (hom_of (cmp m t f)) = dim (hom_of t).
Proof. unfold cmp. apply composition_extent. Qed.

Local Lemma cylinder_composite_monotone k a b : 1 <= k -> a <= b ->
  cylinder_composite_multiplier k a <= cylinder_composite_multiplier k b.
Proof.
  intro positive.
  assert (increases : forall d, cylinder_composite_multiplier k d <= cylinder_composite_multiplier k (S d)).
  { induction d as [|d IH].
    - change (1 <= k*(1+1)). lia.
    - change (k*(1+cylinder_composite_multiplier k d) <= k*(1+cylinder_composite_multiplier k (S d))).
      now apply Nat.mul_le_mono_l, Nat.add_le_mono_l. }
  induction 1; [reflexivity|]. eapply Nat.le_trans; [eassumption|apply increases].
Qed.

Local Lemma cylinder_step_room g fuel :
  let e := cylinder_endpoint_multiplier g in
  let t := cylinder_multiplier g fuel in
  let b := cylinder_multiplier g (S fuel) in
  e <= b /\
  cylinder_join_multiplier g*(1+t+e) <= b /\
  composition_seed g*(1+t*e) <= b.
Proof.
  cbv zeta.
  set (e := cylinder_endpoint_multiplier g).
  set (t := cylinder_multiplier g fuel).
  set (joins := cylinder_join_multiplier g*(1+t+e)).
  set (seed := composition_seed g).
  change (e <= seed*((1+t)*(1+e)+joins) /\ joins <= seed*((1+t)*(1+e)+joins) /\
    seed*(1+t*e) <= seed*((1+t)*(1+e)+joins)).
  pose proof (composition_seed_positive g) as seed_positive. fold seed in seed_positive.
  assert (scale : (1+t)*(1+e)+joins <= seed*((1+t)*(1+e)+joins)).
  { rewrite <- Nat.mul_1_l at 1. now apply Nat.mul_le_mono_r. }
  split; [nia|]. split; [nia|apply Nat.mul_le_mono_l; nia].
Qed.

Local Lemma cylinder_multiplier_positive g fuel : 1 <= cylinder_multiplier g fuel.
Proof.
  destruct fuel; [reflexivity|].
  pose proof (Logic.proj1 (cylinder_step_room g fuel)).
  unfold cylinder_endpoint_multiplier in H.
  pose proof (endpoint_multiplier_positive g (2+g)). lia.
Qed.

Local Definition ranked_arrow_slot cost n I : Prop :=
  term_rank cost (I_0 I) <= n /\ term_rank cost (I_1 I) <= n /\ term_rank cost (I_i I) <= n.

Local Lemma ranked_arrow_slot_monotone cost a b I :
  a <= b -> ranked_arrow_slot cost a I -> ranked_arrow_slot cost b I.
Proof. unfold ranked_arrow_slot. lia. Qed.

Definition cylinder_boundary_rank cost g n H K : Prop :=
  length (inputs K) <= g /\ dim K <= S (dim H) /\ hom_parts_rank cost n K.

Local Lemma cylinder_boundary_monotone cost g a b H K :
  a <= b -> cylinder_boundary_rank cost g a H K -> cylinder_boundary_rank cost g b H K.
Proof.
  intros smaller (arity & degree & parts). split; [exact arity|].
  split; [exact degree|now apply hom_parts_rank_monotone with (a := a)].
Qed.

Local Lemma cylinder_face_dimension H side i :
  dim (hom_of (face side i H)) <= i.
Proof. unfold face, upto, dim. cbn [hom_of faces]. rewrite length_firstn. lia. Qed.

Local Lemma tensor_endpoint_rank cost g n I (side : bool) H u :
  1 <= n -> hom_extent g H -> hom_parts_rank cost n H ->
  term_rank cost (if side then I_1 I else I_0 I) <= n -> term_rank cost u <= n ->
  bounded_cell cost g (cylinder_endpoint_multiplier g*n)
    (Cel (set_gap (I_at I) (end_hom I side H)) u).
Proof.
  intros positive shape parts endpoint u_small.
  destruct (at_end_cell_rank cost g n I side (Cel H (var 0)) positive
    (conj shape (conj parts positive)) endpoint) as [result_shape [result_parts _]].
  split; [exact result_shape|]. split; [exact result_parts|].
  change (term_rank cost u <= cylinder_endpoint_multiplier g*n).
  pose proof (endpoint_multiplier_positive g (2+g)).
  transitivity n; [exact u_small|].
  rewrite <- Nat.mul_1_l at 1. now apply Nat.mul_le_mono_r.
Qed.

Lemma tensor_cell_ranks cost fuel g n I :
  1 <= n -> ranked_arrow_slot cost n I ->
  (forall H p q, hom_extent g H -> hom_parts_rank cost n H ->
    term_rank cost p <= n -> term_rank cost q <= n ->
    cylinder_boundary_rank cost g (cylinder_multiplier g fuel*n) H (tens_ fuel I H p q)) /\
  (forall c, bounded_cell cost g n c ->
    cylinder_boundary_rank cost g (cylinder_multiplier g fuel*n) (hom_of c) (hom_of (tens_cel fuel I c)) /\
    term_rank cost (term (tens_cel fuel I c)) <= cylinder_multiplier g fuel*n).
Proof.
  revert g n I. induction fuel as [|fuel IH]; intros g n I positive slot.
  - cbn [tens_ tens_cel cylinder_multiplier]. rewrite Nat.mul_1_l. split.
    + intros H p q [arity degree] parts _ _. split; [exact arity|].
      split; [lia|exact parts].
    + intros c ((arity & degree) & parts & body). split; [|exact body].
      split; [exact arity|]. split; [lia|exact parts].
  - split.
    + intros H p q shape parts p_small q_small.
      destruct slot as (i0_small & i1_small & ii_small).
      set (E := cylinder_endpoint_multiplier g).
      set (T := cylinder_multiplier g fuel).
      set (B := cylinder_multiplier g (S fuel)).
      set (C := composition_multiplier (S g) (S (S g))).
      set (N := (1+T+E)*n).
      set (P := Cel (set_gap (I_at I) (end_hom I false H)) p).
      set (Q := Cel (set_gap (I_at I) (end_hom I true H)) q).
      pose proof (tensor_endpoint_rank cost g n I false H p positive shape parts i0_small p_small) as left_rank.
      pose proof (tensor_endpoint_rank cost g n I true H q positive shape parts i1_small q_small) as right_rank.
      fold P E in left_rank. fold Q E in right_rank.
      destruct (cylinder_step_room g fuel) as (end_room & join_room & _).
      fold E T B in end_room, join_room.
      assert (N_positive : 1 <= N) by (unfold N; nia).
      assert (T_small : T*n <= N).
      { unfold N. apply Nat.mul_le_mono_r. lia. }
      assert (E_small : E*n <= N).
      { unfold N. apply Nat.mul_le_mono_r. lia. }
      assert (C_positive : 1 <= C) by (unfold C; apply composition_multiplier_positive).
      cbn [tens_]. destruct (dim H) as [|m] eqn:degree.
      * fold P. change (cylinder_boundary_rank cost g (B*n) H (with_face (hom_of P) To p q)).
        destruct left_rank as ((arity & _) & left_parts & _).
        split; [exact arity|]. split.
        { change (length (faces (hom_of P) ++ [(To,p,q)]) <= S (dim H)).
          rewrite length_app. cbn [length].
          change (dim (end_hom I false H) + 1 <= S (dim H)).
          rewrite end_hom_dimension. lia. }
        assert (E_positive : 1 <= E) by (unfold E, cylinder_endpoint_multiplier; apply endpoint_multiplier_positive).
        apply with_face_parts_rank.
        -- eapply hom_parts_rank_monotone; [apply Nat.mul_le_mono_r; exact end_room|exact left_parts].
        -- eapply Nat.le_trans; [exact p_small|]. rewrite <- Nat.mul_1_l at 1. apply Nat.mul_le_mono_r. lia.
        -- eapply Nat.le_trans; [exact q_small|]. rewrite <- Nat.mul_1_l at 1. apply Nat.mul_le_mono_r. lia.
      * set (at_i := tens_cel fuel I).
        set (LR := fix LR (l : bool) (m' : nat) (c : cel) : cel :=
          match m' with 0 => c | S m'' =>
            if l then cmp m'' (LR false m'' c) (at_i (face true m'' H))
            else pcmp m'' (at_i (face false m'' H)) (LR true m'' c)
          end).
        fold at_i P Q LR.
        set (start := if Nat.even m then Q else P).
        set (finish := if Nat.even m then P else Q).
        replace (if Nat.even m then (Q,P) else (P,Q)) with (start,finish) by
          (unfold start, finish; now destruct (Nat.even m)).
        cbv iota zeta.
        pose proof (Logic.proj2 (IH g n I positive (conj i0_small (conj i1_small ii_small)))) as tensors.
        assert (edge : forall i side, bounded_cell cost (S g) N (at_i (face side i H))).
        { intros i side.
          destruct (tensors (face side i H) (bounded_face cost g n H side i positive shape parts))
            as ((arity & depth & cell_parts) & edge_term).
          fold at_i T in arity, depth, cell_parts, edge_term.
          split.
          - split; [lia|]. change (dim (hom_of (at_i (face side i H))) <= S (dim (upto i H))) in depth.
            pose proof (PostcomposeRank.upto_dim H i). destruct shape. lia.
          - split; [now apply hom_parts_rank_monotone with (a := T*n)|lia]. }
        assert (start_rank : bounded_cell cost (S g) N start).
        { unfold start. destruct (Nat.even m).
          all: eapply bounded_cell_monotone with (a := g) (n := E*n); [lia|exact E_small|eassumption]. }
        assert (finish_rank : bounded_cell cost (S g) N finish).
        { unfold finish. destruct (Nat.even m).
          all: eapply bounded_cell_monotone with (a := g) (n := E*n); [lia|exact E_small|eassumption]. }
        assert (iterates : forall k side c, bounded_cell cost (S g) N c ->
          bounded_cell cost (S g) (cylinder_composite_multiplier C k*N) (LR side k c)).
        { induction k as [|k next]; intros side c c_rank.
          - change (bounded_cell cost (S g) (1*N) c). now rewrite Nat.mul_1_l.
          - set (step := cylinder_composite_multiplier C k).
            assert (step_positive : 1 <= step).
            { unfold step. exact (cylinder_composite_monotone C 0 k C_positive (Nat.le_0_l k)). }
            assert (edge_budget : N <= step*N).
            { rewrite <- Nat.mul_1_l at 1. now apply Nat.mul_le_mono_r. }
            assert (small_endpoint : bounded_cell cost (S g) (step*N) (at_i (face side k H))).
            { eapply bounded_cell_monotone with (a := S g) (n := N); [lia|exact edge_budget|apply edge]. }
            assert (small_iterate := next (negb side) c c_rank).
            change (bounded_cell cost (S g) (C*(1+step)*N)
              (if side then cmp k (LR false k c) (at_i (face true k H))
               else pcmp k (at_i (face false k H)) (LR true k c))).
            assert (increase : C*(step*N) <= C*(1+step)*N).
            { rewrite <- Nat.mul_assoc. apply Nat.mul_le_mono_l, Nat.mul_le_mono_r. lia. }
            destruct side; cbn [negb] in *.
            all: eapply bounded_cell_monotone with (a := S g) (n := C*(step*N)); [lia|exact increase|].
            all: (apply bounded_composition || apply bounded_precomposition);
              [lia | try exact small_iterate | try exact small_iterate]; assumption. }
        set (L := cylinder_composite_multiplier C m).
        assert (L_positive : 1 <= L).
        { unfold L. exact (cylinder_composite_monotone C 0 m C_positive (Nat.le_0_l m)). }
        assert (last_scale : C*(L*N) <= B*n).
        { assert (depth : S m <= S g) by (destruct shape; lia).
          assert (fits : C*L <= cylinder_join_multiplier g).
          { unfold cylinder_join_multiplier. fold C.
            eapply Nat.le_trans with (cylinder_composite_multiplier C (S m)).
            - change (C*L <= C*(1+L)). apply Nat.mul_le_mono_l. lia.
            - now apply cylinder_composite_monotone. }
          unfold N. rewrite Nat.mul_assoc, Nat.mul_assoc. apply Nat.mul_le_mono_r.
          eapply Nat.le_trans; [|exact join_room]. now apply Nat.mul_le_mono_r. }
        assert (next_positive : 1 <= L*N) by nia.
        assert (N_smaller : N <= L*N).
        { rewrite <- Nat.mul_1_l at 1. now apply Nat.mul_le_mono_r. }
        assert (edge_final : forall side, bounded_cell cost (S g) (L*N) (at_i (face side m H))).
        { intro side. eapply bounded_cell_monotone with (a := S g) (n := N);
            [lia|exact N_smaller|apply edge]. }
        set (s := cmp m (at_i (face false m H)) (LR true m start)).
        set (t := cmp m (LR false m finish) (at_i (face true m H))).
        assert (s_rank : bounded_cell cost (S g) (B*n) s).
        { unfold s. eapply bounded_cell_monotone with (a := S g) (n := C*(L*N)); [lia|exact last_scale|].
          apply bounded_composition; [exact next_positive|apply edge_final|apply iterates, start_rank]. }
        assert (t_rank : bounded_cell cost (S g) (B*n) t).
        { unfold t. eapply bounded_cell_monotone with (a := S g) (n := C*(L*N)); [lia|exact last_scale|].
          apply bounded_composition; [exact next_positive|apply iterates, finish_rank|apply edge_final]. }
        change (cylinder_boundary_rank cost g (B*n) H (with_face (hom_of s) To (term s) (term t))).
        destruct s_rank as (_ & s_parts & s_small). destruct t_rank as (_ & _ & t_small).
        destruct (cmp_geometry m (at_i (face false m H)) (LR true m start)) as [arity_s degree_s].
        fold s in arity_s, degree_s.
        destruct (tensors (face false m H) (bounded_face cost g n H false m positive shape parts))
          as ((arity_edge & degree_edge & _) & _). fold at_i in arity_edge, degree_edge.
        pose proof (cylinder_face_dimension H false m).
        split.
        { change (length (inputs (hom_of s)) <= g). lia. }
        split.
        { change (length (faces (hom_of s) ++ [(To,term s,term t)]) <= S (dim H)).
          rewrite length_app. cbn [length]. change (dim (hom_of s) + 1 <= S (dim H)). lia. }
        now apply with_face_parts_rank.
    + intros c c_rank.
      set (H := hom_of c). set (G := generic 0 H).
      set (o := shape_size H).
      set (J := Slot (var (I_at I)) (var (S o)) (var (S (S o))) (var (S (S (S o)))) (I_at I)).
      set (T := cylinder_multiplier g fuel).
      set (E := cylinder_endpoint_multiplier g).
      set (B := cylinder_multiplier g (S fuel)).
      set (whole := fun I c => tens_ fuel I (hom_of c)
        (term (at_end I false c)) (term (at_end I true c))).
      assert (E_positive : 1 <= E) by (unfold E, cylinder_endpoint_multiplier; apply endpoint_multiplier_positive).
      assert (whole_bound : forall K c a, 1 <= a -> ranked_arrow_slot cost a K -> bounded_cell cost g a c ->
        cylinder_boundary_rank cost g (T*E*a) (hom_of c) (whole K c)).
      { intros K u a a_positive K_rank u_rank.
        destruct (at_end_cell_rank cost g a K false u a_positive u_rank (Logic.proj1 K_rank)) as [_ [_ L]].
        destruct (at_end_cell_rank cost g a K true u a_positive u_rank (Logic.proj1 (Logic.proj2 K_rank))) as [_ [_ R]].
        fold E in L, R.
        assert (more : a <= E*a).
        { rewrite <- Nat.mul_1_l at 1. now apply Nat.mul_le_mono_r. }
        destruct u_rank as (u_shape & u_parts & _).
        unfold whole. rewrite <- Nat.mul_assoc.
        apply (Logic.proj1 (IH g (E*a) K ltac:(lia) (ranked_arrow_slot_monotone cost a _ K more K_rank)));
          try assumption. now apply hom_parts_rank_monotone with (a := a). }
      pose proof (whole_bound I c n positive slot c_rank) as actual.
      destruct c_rank as (H_shape & H_parts & c_small). fold H in H_shape, H_parts.
      destruct (generic_boundary_rank cost g 0 H H_shape) as (G_shape & G_parts).
      fold G in G_shape, G_parts.
      assert (model : cylinder_boundary_rank cost g (T*E) G (whole J (Cel G (var o)))).
      { replace (T*E) with (T*E*1) by lia. apply whole_bound; [reflexivity|now repeat split|].
        exact (conj G_shape (conj G_parts (Nat.le_refl 1))). }
      destruct (cylinder_step_room g fuel) as (_ & _ & coherence_room). fold E T B in coherence_room.
      assert (result_room : T*E <= B).
      { pose proof (composition_seed_positive g).
        eapply Nat.le_trans; [|exact coherence_room]. nia. }
      split.
      { change (cylinder_boundary_rank cost g (B*n) H (whole I c)).
        eapply cylinder_boundary_monotone; [|exact actual]. now apply Nat.mul_le_mono_r. }
      change (term_rank cost (gencoh (generic_ctx 0 H ++
        [ty_of G; maps [] (I_ob J); maps [] (I_ob J); cell To 0 (maps [] (I_ob J)) (I_0 J) (I_1 J)])
        (ty_of (whole J (Cel G (var o)))) (shape_args H ++ [term c; I_0 I; I_1 I; I_i I])) <= B*n).
      destruct model as (arity & degree & model_parts).
      assert (model_extent : hom_extent (S g) (whole J (Cel G (var o)))).
      { destruct G_shape. split; lia. }
      assert (model_positive : 1 <= T*E).
      { pose proof (cylinder_multiplier_positive g fuel). fold T in H0. nia. }
      pose proof (ranked_hom_type cost (S g) (T*E) _ model_positive model_extent model_parts) as model_type.
      pose proof (ranked_hom_type cost g 1 G (Nat.le_refl 1) G_shape G_parts) as generic_type.
      pose proof (generic_context_rank cost g 0 H H_shape) as generic_context.
      pose proof (shape_arguments_rank cost g n H positive H_shape H_parts) as actual_arguments.
      eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
      rewrite SignatureRuleRank.context_rank_app. unfold arguments_rank. rewrite sum_sizes_app.
      change (3 + (context_rank cost (generic_ctx 0 H) + (S (type_rank cost (ty_of G)) + 12)) +
        type_rank cost (ty_of (whole J (Cel G (var o)))) +
        (arguments_rank cost (shape_args H) + (term_rank cost (term c) + (term_rank cost (I_0 I) +
          (term_rank cost (I_1 I) + (term_rank cost (I_i I) + 0))))) <= B*n).
      destruct slot as (i0_small & i1_small & ii_small).
      assert (arguments : arguments_rank cost (shape_args H) + (term_rank cost (term c) + (term_rank cost (I_0 I) +
          (term_rank cost (I_1 I) + (term_rank cost (I_i I) + 0)))) <= (3*g+5)*n).
      { replace (3*g+5) with ((3*g+1)+4) by lia. rewrite Nat.mul_add_distr_r. lia. }
      set (fixed := 3+(2*S g+2*g*(4*g+3))+(4*g+3)+12).
      eapply Nat.le_trans with (fixed + (4*S g+2)*(T*E) + (3*g+5)*n).
      * unfold fixed. lia.
      * eapply Nat.le_trans; [apply scaled_coherence_budget; [exact positive|]|].
        -- assert (coefficients : forall width,
             (3+(2*S width+2*width*(4*width+3))+(4*width+3)+12) + (4*S width+2) + (3*width+5)
             <= composition_seed width).
           { intro width. clear -width. unfold composition_seed. nia. }
           exact (coefficients g).
        -- now apply Nat.mul_le_mono_r.
Qed.

Local Lemma cylinder_multiplier_monotone g a b : a <= b ->
  cylinder_multiplier g a <= cylinder_multiplier g b.
Proof.
  assert (increases : forall fuel, cylinder_multiplier g fuel <= cylinder_multiplier g (S fuel)).
  { induction fuel as [|fuel IH].
    - apply cylinder_multiplier_positive.
    - change (composition_seed g *
        ((1+cylinder_multiplier g fuel)*(1+cylinder_endpoint_multiplier g) +
          cylinder_join_multiplier g*(1+cylinder_multiplier g fuel+cylinder_endpoint_multiplier g)) <=
        composition_seed g *
        ((1+cylinder_multiplier g (S fuel))*(1+cylinder_endpoint_multiplier g) +
          cylinder_join_multiplier g*(1+cylinder_multiplier g (S fuel)+cylinder_endpoint_multiplier g))).
      apply Nat.mul_le_mono_l, Nat.add_le_mono.
      + apply Nat.mul_le_mono_r. lia.
      + apply Nat.mul_le_mono_l. lia. }
  induction 1; [reflexivity|]. eapply Nat.le_trans; [eassumption|apply increases].
Qed.

Lemma tens_boundary_rank cost g n I H p q :
  1 <= n -> ranked_arrow_slot cost n I ->
  hom_extent g H -> hom_parts_rank cost n H -> term_rank cost p <= n -> term_rank cost q <= n ->
  cylinder_boundary_rank cost g (arrow_cylinder_multiplier g*n) H (tens I H p q).
Proof.
  intros positive slot shape parts p_small q_small. unfold tens.
  pose proof (Logic.proj1 (tensor_cell_ranks cost (3*S (dim H)) g n I positive slot)
    H p q shape parts p_small q_small) as actual.
  eapply cylinder_boundary_monotone; [|exact actual]. apply Nat.mul_le_mono_r.
  unfold arrow_cylinder_multiplier. apply cylinder_multiplier_monotone.
  destruct shape. lia.
Qed.

Lemma at_arrow_term_rank cost g n I c :
  1 <= n -> ranked_arrow_slot cost n I -> bounded_cell cost g n c ->
  term_rank cost (term (at_arrow I c)) <= arrow_cylinder_multiplier g*n.
Proof.
  intros positive slot ranked. unfold at_arrow.
  pose proof (Logic.proj2 (Logic.proj2
    (tensor_cell_ranks cost (3*S (dim (hom_of c))) g n I positive slot) c ranked)) as actual.
  eapply Nat.le_trans; [exact actual|]. apply Nat.mul_le_mono_r.
  unfold arrow_cylinder_multiplier. apply cylinder_multiplier_monotone.
  pose proof (Logic.proj2 (Logic.proj1 ranked)). lia.
Qed.
