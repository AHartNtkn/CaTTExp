(* An endpoint inserts a nullary map into one slot. Its whiskering keeps
   the boundary dimension and never adds input slots. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank PostcomposeRank ArrowBoundaryRank
  ArrowCompositionRank SignatureRuleRank ReflexivityRank.

Local Definition endpoint_plugs gap tail endpoint : plugs :=
  repeat None gap ++ [Some ([], endpoint)] ++ repeat None tail.

Local Definition endpoint_at fuel gap tail endpoint c :=
  whisk_ fuel (endpoint_plugs gap tail endpoint) None c.

Local Lemma endpoint_plugs_nontrivial gap tail endpoint :
  trivial (endpoint_plugs gap tail endpoint) None = false.
Proof. induction gap; [reflexivity|exact IHgap]. Qed.

Local Lemma plug_obs_none o count : plug_obs o (repeat None count) = ([], repeat None count, o).
Proof. induction count; [reflexivity|]. cbn [repeat plug_obs]. now rewrite IHcount. Qed.

Local Lemma plug_maps_none o i count : plug_maps o i (repeat None count) = ([], repeat None count, o).
Proof.
  revert i. induction count; intros i; [reflexivity|]. cbn [repeat plug_maps]. now rewrite IHcount.
Qed.

Local Lemma endpoint_plug_obs o gap tail endpoint :
  plug_obs o (endpoint_plugs gap tail endpoint) = ([], endpoint_plugs gap tail (var 0), o).
Proof.
  induction gap as [|gap IH].
  - unfold endpoint_plugs. cbn [repeat app plug_obs]. now rewrite Nat.add_0_r, plug_obs_none.
  - change ((let '(D, ps, stop) := plug_obs o (endpoint_plugs gap tail endpoint) in (D, None :: ps, stop)) =
      ([], None :: endpoint_plugs gap tail (var 0), o)).
    now rewrite IH.
Qed.

Local Lemma endpoint_plug_maps o i gap tail endpoint :
  plug_maps o i (endpoint_plugs gap tail endpoint) =
    ([maps [] (var (i+gap))], endpoint_plugs gap tail (var o), S o).
Proof.
  revert i. induction gap as [|gap IH]; intro i.
  - unfold endpoint_plugs. cbn [repeat app plug_maps]. now rewrite plug_maps_none, Nat.add_0_r.
  - change ((let '(D, ps, stop) := plug_maps o (S i) (endpoint_plugs gap tail endpoint) in (D, None :: ps, stop)) =
      ([maps [] (var (i + S gap))], None :: endpoint_plugs gap tail (var o), S o)).
    rewrite IH. now rewrite Nat.add_succ_r.
Qed.

Local Lemma endpoint_plug_arguments gap tail endpoint :
  plug_ob_args (endpoint_plugs gap tail endpoint) = [] /\
  plug_map_args (endpoint_plugs gap tail endpoint) = [endpoint].
Proof.
  assert (none : forall n, plug_ob_args (repeat None n) = [] /\ plug_map_args (repeat None n) = []).
  { induction n; [now split|exact IHn]. }
  induction gap; [|exact IHgap].
  change (plug_ob_args (repeat None tail) = [] /\ endpoint :: plug_map_args (repeat None tail) = [endpoint]).
  destruct (none tail) as [objs maps_]. now rewrite objs, maps_.
Qed.

Local Definition endpoint_model H : hom :=
  let o := S (S (length (inputs H))) in let G := generic 0 H in
  Hom (base_of G) (gap_of G)
    (map (fun p => (fst (fst (snd p)), var (o + 2 * fst p), var (o + 2 * fst p + 1)))
      (combine (seq 0 (dim H)) (faces H))).

Local Definition endpoint_whole fuel gap tail endpoint H :=
  whisk_hom (fun i s => term (endpoint_at fuel gap tail endpoint (Cel (upto i H) s)))
    (endpoint_plugs gap tail endpoint) None H.

Local Lemma endpoint_at_step fuel gap tail endpoint c :
  let H := hom_of c in let G := endpoint_model H in
  endpoint_at (S fuel) gap tail endpoint c =
    Cel (endpoint_whole fuel gap tail endpoint H)
      (gencoh (repeat star (S (length (inputs H))) ++ [maps [] (var gap)] ++
          flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H)) ++ [ty_of G])
        (ty_of (endpoint_whole fuel gap tail (var (S (length (inputs H)))) G))
        (inputs H ++ [output H] ++ [endpoint] ++ face_args H ++ [term c])).
Proof.
  cbv zeta. unfold endpoint_at at 1.
  cbn [whisk_]. rewrite endpoint_plugs_nontrivial.
  rewrite endpoint_plug_obs, endpoint_plug_maps. cbv beta iota zeta.
  destruct (endpoint_plug_arguments gap tail endpoint) as [objects maps_].
  rewrite objects, maps_.
  cbn [app Nat.add]. reflexivity.
Qed.

Local Lemma flat_empty_rank cost n xs ps :
  Forall (fun t => term_rank cost t <= n) xs ->
  Forall (fun p => p = None \/ exists t, p = Some ([], t)) ps ->
  length (flat_ins xs ps) <= length xs /\ Forall (fun t => term_rank cost t <= n) (flat_ins xs ps).
Proof.
  intros each. revert ps.
  induction each as [|x xs x_small xs_rank IH]; intros [|p ps] parts;
    cbn [flat_ins]; try (split; [lia|constructor; assumption]).
  destruct (Forall_inv parts) as [->|[t ->]];
    destruct (IH ps (Forall_inv_tail parts)) as [width bounded].
  - cbn [flat_ins length]. split; [lia|now constructor].
  - cbn [flat_ins app length]. split; [lia|exact bounded].
Qed.

Local Lemma endpoint_plugs_empty gap tail endpoint :
  Forall (fun p => p = None \/ exists t, p = Some ([],t)) (endpoint_plugs gap tail endpoint).
Proof.
  assert (none : forall n, Forall (fun p : option (list tm * tm) => p = None \/ exists t, p = Some ([],t)) (repeat None n)).
  { induction n; [constructor|]. constructor; [now left|exact IHn]. }
  unfold endpoint_plugs. apply Forall_app. split; [apply none|].
  constructor; [right; now exists endpoint|apply none].
Qed.

Local Lemma endpoint_whole_dimension fuel gap tail endpoint H :
  dim (endpoint_whole fuel gap tail endpoint H) = dim H.
Proof.
  unfold endpoint_whole, whisk_hom, dim. cbn [faces].
  now rewrite length_map, length_combine, length_seq, Nat.min_id.
Qed.

Local Lemma endpoint_whole_rank cost g n b fuel gap tail endpoint H :
  n <= b -> hom_extent g H -> hom_parts_rank cost n H ->
  (forall i t, term_rank cost t <= n ->
    term_rank cost (term (endpoint_at fuel gap tail endpoint (Cel (upto i H) t))) <= b) ->
  hom_extent g (endpoint_whole fuel gap tail endpoint H) /\
    hom_parts_rank cost b (endpoint_whole fuel gap tail endpoint H).
Proof.
  intros below (arity & degree) (ins & out & fs) up.
  destruct (flat_empty_rank cost n _ _ ins (endpoint_plugs_empty gap tail endpoint)) as [width retained].
  split.
  - split; [|now rewrite endpoint_whole_dimension].
    change (length (flat_ins (inputs H) (endpoint_plugs gap tail endpoint)) <= g). lia.
  - split.
    + change (Forall (fun t => term_rank cost t <= b) (flat_ins (inputs H) (endpoint_plugs gap tail endpoint))).
      eapply Forall_impl; [|exact retained]. intros t small. cbn beta in small. lia.
    + split; [change (term_rank cost (output H) <= b); lia|].
      cbn [endpoint_whole whisk_hom faces]. rewrite Forall_map, Forall_forall.
      intros [i [[k s] t]] listed. apply in_combine_r in listed.
      rewrite Forall_forall in fs. destruct (fs _ listed) as [s_small t_small].
      cbn [fst snd]. split; now apply up.
Qed.

Local Lemma endpoint_model_rank cost g H :
  hom_extent g H -> hom_extent g (endpoint_model H) /\ hom_parts_rank cost 1 (endpoint_model H).
Proof.
  intro shape. destruct (generic_boundary_rank cost g 0 H shape) as ((arity & _) & (ins & out & _)).
  split.
  - split; [exact arity|]. unfold endpoint_model, dim at 1. cbn [faces].
    rewrite length_map, length_combine, length_seq. change (Nat.min (dim H) (dim H) <= g). rewrite Nat.min_id. exact (Logic.proj2 shape).
  - split; [exact ins|]. split; [exact out|].
    cbn [endpoint_model faces]. rewrite Forall_map, Forall_forall.
    intros. cbn [fst snd term_rank]. now split.
Qed.

Lemma endpoint_multiplier_positive g fuel : 1 <= endpoint_multiplier g fuel.
Proof.
  destruct fuel; [reflexivity|]. cbn [endpoint_multiplier].
  pose proof (composition_seed_positive g). nia.
Qed.

Local Lemma endpoint_multiplier_monotone g a b : a <= b ->
  endpoint_multiplier g a <= endpoint_multiplier g b.
Proof.
  assert (increases : forall fuel, endpoint_multiplier g fuel <= endpoint_multiplier g (S fuel)).
  { induction fuel as [|fuel IH].
    - apply endpoint_multiplier_positive.
    - change (composition_seed g * (1 + endpoint_multiplier g fuel) <=
        composition_seed g * (1 + endpoint_multiplier g (S fuel))).
      now apply Nat.mul_le_mono_l, Nat.add_le_mono_l. }
  induction 1; [reflexivity|]. eapply Nat.le_trans; [exact IHle|apply increases].
Qed.

Local Lemma endpoint_arguments_rank cost g n H endpoint t :
  1 <= n -> hom_extent g H -> hom_parts_rank cost n H ->
  term_rank cost endpoint <= n -> term_rank cost t <= n ->
  arguments_rank cost (inputs H ++ [output H] ++ [endpoint] ++ face_args H ++ [t]) <= (3*g+4)*n.
Proof.
  intros positive shape parts e_small t_small.
  pose proof (shape_arguments_rank cost g n H positive shape parts) as boundary.
  unfold arguments_rank in *. rewrite !sum_sizes_app.
  change ((sum_sizes (term_rank cost) (inputs H) + ((term_rank cost (output H)+0) +
    ((term_rank cost endpoint+0) + (sum_sizes (term_rank cost) (face_args H) + (term_rank cost t+0))))) <= (3*g+4)*n).
  unfold shape_args in boundary. unfold inputs, output.
  destruct (base_of H) as [[Xs Z]|]; cbn [fst snd] in *.
  - rewrite !sum_sizes_app in boundary.
    change ((sum_sizes (term_rank cost) Xs + (term_rank cost Z + 0)) + sum_sizes (term_rank cost) (face_args H)
      <= (3*g+1)*n) in boundary.
    replace (3*g+4) with ((3*g+1)+3) by lia. rewrite Nat.mul_add_distr_r. lia.
  - change (sum_sizes (term_rank cost) (face_args H) <= (3*g+1)*n) in boundary.
    change (0+(1+0)+((term_rank cost endpoint+0) +
      (sum_sizes (term_rank cost) (face_args H)+(term_rank cost t+0))) <= (3*g+4)*n).
    replace (3*g+4) with ((3*g+1)+3) by lia. rewrite Nat.mul_add_distr_r. lia.
Qed.

Local Lemma endpoint_at_cell_rank cost fuel g n gap tail endpoint c :
  1 <= n -> bounded_cell cost g n c -> term_rank cost endpoint <= n ->
  bounded_cell cost g (endpoint_multiplier g fuel*n) (endpoint_at fuel gap tail endpoint c).
Proof.
  revert g n gap tail endpoint c. induction fuel as [|fuel IH]; intros g n gap tail endpoint c positive c_rank e_small.
  - unfold endpoint_at. cbn [whisk_]. rewrite endpoint_plugs_nontrivial.
    cbn [endpoint_multiplier]. now rewrite Nat.mul_1_l.
  - rewrite endpoint_at_step.
    set (H := hom_of c) in *. set (G := endpoint_model H).
    set (B := endpoint_multiplier g fuel).
    set (model_endpoint := var (S (length (inputs H)))).
    assert (B_positive : 1 <= B) by (unfold B; apply endpoint_multiplier_positive).
    assert (whole_bound : forall K e a, 1 <= a -> hom_extent g K -> hom_parts_rank cost a K ->
      term_rank cost e <= a ->
      hom_extent g (endpoint_whole fuel gap tail e K) /\ hom_parts_rank cost (B*a) (endpoint_whole fuel gap tail e K)).
    { intros K e a a_positive extent parts e_rank.
      apply endpoint_whole_rank with (n := a); [|exact extent|exact parts|].
      - rewrite <- Nat.mul_1_l at 1. now apply Nat.mul_le_mono_r.
      - intros i t smaller.
        assert (input : bounded_cell cost g a (Cel (upto i K) t)).
        { split; [now apply upto_extent|]. split; [now apply PostcomposeRank.upto_parts_rank|exact smaller]. }
        exact (Logic.proj2 (Logic.proj2 (IH g a gap tail e _ a_positive input e_rank))). }
    destruct c_rank as (H_shape & H_parts & c_small).
    destruct (whole_bound H endpoint n positive H_shape H_parts e_small) as [real_shape real_parts].
    split; [exact real_shape|]. split.
    { eapply hom_parts_rank_monotone; [|exact real_parts].
      change (B*n <= composition_seed g * (1+B)*n).
      apply Nat.mul_le_mono_r. pose proof (composition_seed_positive g). nia. }
    destruct (endpoint_model_rank cost g H H_shape) as (G_shape & G_parts). fold G in G_shape, G_parts.
    destruct (whole_bound G model_endpoint 1 (Nat.le_refl 1) G_shape G_parts (Nat.le_refl 1))
      as [result_shape result_parts]. rewrite Nat.mul_1_r in result_parts.
    pose proof (ranked_hom_type cost g B _ B_positive result_shape result_parts) as result_type.
    pose proof (ranked_hom_type cost g 1 G (Nat.le_refl 1) G_shape G_parts) as model_type.
    destruct H_shape as [arity degree].
    fold H in arity, degree.
    destruct G_shape as [model_arity model_degree].
    pose proof (ReflexivityRank.generic_face_context_rank cost g H G
      model_arity model_degree degree G_parts) as generic_context.
    pose proof (endpoint_arguments_rank cost g n H endpoint (term c) positive
      (conj arity degree) H_parts e_small c_small) as actual_arguments.
    cbn [term].
    eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
    rewrite !SignatureRuleRank.context_rank_app.
    unfold context_rank at 1. rewrite PostcomposeRank.sum_sizes_repeat.
    change (3 + (S (length (inputs H))*2 + (3 +
        (context_rank cost (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H))) +
         (S (type_rank cost (ty_of G))+0)))) +
      type_rank cost (ty_of (endpoint_whole fuel gap tail model_endpoint G)) +
      arguments_rank cost (inputs H ++ [output H] ++ [endpoint] ++ face_args H ++ [term c])
        <= composition_seed g*(1+B)*n).
    set (fixed := 3+2*S g+3+2*g*(4*g+3)+(4*g+3)).
    eapply Nat.le_trans with (fixed + (4*g+2)*B + (3*g+4)*n).
    + assert (object_bound : S (length (inputs H))*2 <= 2*S g) by lia.
      rewrite Nat.mul_1_r in model_type.
      unfold fixed.
      replace (3+2*S g+3+2*g*(4*g+3)+(4*g+3)) with
        (3+(2*S g+(3+(2*g*(4*g+3)+(4*g+3))))) by lia.
      apply Nat.add_le_mono; [|exact actual_arguments].
      apply Nat.add_le_mono; [|exact result_type].
      apply Nat.add_le_mono; [lia|].
      apply Nat.add_le_mono; [exact object_bound|].
      apply Nat.add_le_mono; [lia|].
      apply Nat.add_le_mono; [exact generic_context|lia].
    + apply scaled_coherence_budget; [exact positive|]. unfold fixed, composition_seed. nia.
Qed.

Lemma at_end_cell_rank cost g n I (side : bool) c :
  1 <= n -> bounded_cell cost g n c -> term_rank cost (if side then I_1 I else I_0 I) <= n ->
  bounded_cell cost g (endpoint_multiplier g (2+g)*n) (at_end I side c).
Proof.
  intros positive ranked endpoint.
  assert (degree : dim (hom_of c) <= g) by exact (Logic.proj2 (Logic.proj1 ranked)).
  eapply bounded_cell_monotone with (a := g) (n := endpoint_multiplier g (2+dim (hom_of c))*n).
  - reflexivity.
  - apply Nat.mul_le_mono_r, endpoint_multiplier_monotone. lia.
  - now apply endpoint_at_cell_rank.
Qed.
