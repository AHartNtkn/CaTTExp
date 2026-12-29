(* Bounds for the type and recorded sources of a morphism component. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds TypeHeadReflection ValueHeadBuilders.

Definition source_head_bound (s : source) :=
  match s with of_ty t _ => term_head_bound t | of_value w _ => value_head_bound w end.

Definition bounded_atom n a :=
  type_head_bound (atom_ty a) <= n /\ Forall (fun s => source_head_bound s <= n) (sources a).

Local Lemma bounded_recorded_terms n Ss r :
  bounded_terms n Ss -> Forall (fun s => source_head_bound s <= n) (with_records Ss r).
Proof.
  unfold with_records. intros terms. apply Forall_map, Forall_forall.
  intros [t record_] member. apply in_combine_l in member.
  unfold bounded_terms in terms. rewrite Forall_forall in terms. exact (terms t member).
Qed.

Local Lemma declared_head_bound n es :
  bounded_entries n es -> type_head_bound (fst (fst (declared es))) <= n.
Proof.
  intros entries.
  destruct es as [|e es]; [apply Nat.le_0_l|].
  destruct e; try apply Nat.le_0_l.
  - change (type_head_bound (wk_ty 1 A) <= n). unfold wk_ty.
    apply rename_type_head_bound. exact (Forall_inv entries).
  - destruct es as [|e es]; [apply Nat.le_0_l|].
    destruct e; try apply Nat.le_0_l.
    change (type_head_bound (wk_ty 2 A) <= n). unfold wk_ty.
    apply rename_type_head_bound. exact (Forall_inv (Forall_inv_tail entries)).
Qed.

Local Lemma bounded_projected_atom_sources n es j r :
  type_head_bound (pT (cell_transport es)) <= n ->
  Forall (fun s => source_head_bound s <= n)
    (with_records (map (wk j) (inputs (view (pT (cell_transport es))))) [r]).
Proof.
  intro type. apply bounded_recorded_terms, bounded_weakened_terms.
  exact (Logic.proj1 (bounded_view n (pT (cell_transport es)) type)).
Qed.

Local Definition boundary_head_bound (bs : list (tm * tm)) :=
  list_head_bound (fun p => Nat.max (term_head_bound (fst p)) (term_head_bound (snd p))) bs.

Local Lemma bounded_star_recorded_source n j F G r bs :
  Nat.max (value_head_bound F) (Nat.max (value_head_bound G) (boundary_head_bound bs)) <= n ->
  Forall (fun s => source_head_bound s <= n) [of_value (wkv j (fst (star_ends F G))) r].
Proof.
  rewrite !Nat.max_lub_iff. intros (left & right & _).
  constructor; [|constructor].
  change (value_head_bound (wkv j (fst (star_ends F G))) <= n).
  unfold wkv, wk_value. apply bounded_renamed_value.
  unfold star_ends. now destruct (star_sign F G).
Qed.

Lemma component_atom_head_bound n es e j :
  bounded_entries n es -> entry_head_bound e <= n ->
  type_head_bound (part_ty es e 0) <= n -> type_head_bound (part_ty es e j) <= n ->
  bounded_atom n (Atom (part_ty es e j) (part_sources es e j)).
Proof.
  intros entries entry first current. split; [exact current|].
  cbn [sources].
  destruct e as [|B|v s|A records|w|w r|w c i r|k F G r bs|w r|w r|F G r bs];
    cbn [part_sources]; try solve [constructor].
  - constructor; [apply Nat.le_0_l|constructor].
  - apply bounded_recorded_terms. exact (Logic.proj1 (bounded_view n A entry)).
  - pose proof (declared_head_bound n es entries) as bound.
    destruct (declared es) as [[A records] o].
    apply bounded_recorded_terms. exact (Logic.proj1 (bounded_view n A bound)).
  - constructor; [|constructor].
    change (value_head_bound (wkv j w) <= n). unfold wkv, wk_value. now apply bounded_renamed_value.
  - apply bounded_projected_atom_sources.
    change (type_head_bound (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w) <= n) in first.
    exact (Logic.proj1 (eqT_head_bound_reflect _ _ _ _ first)).
  - exact (bounded_star_recorded_source n j F G r bs entry).
  - constructor; [|constructor].
    change (value_head_bound (wkv j w) <= n). unfold wkv, wk_value. now apply bounded_renamed_value.
  - apply bounded_projected_atom_sources.
    change (type_head_bound (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w) <= n) in first.
    exact (Logic.proj1 (eqT_head_bound_reflect _ _ _ _ first)).
  - exact (bounded_star_recorded_source n j F G r bs entry).
Qed.

Local Lemma bounded_first_star_faces n bs :
  boundary_head_bound bs <= n -> boundary_head_bound (first_star_faces bs) <= n.
Proof.
  revert bs. fix IH 1. intros [|[a c] [|[b d] bs]] heads; try apply Nat.le_0_l.
  change (Nat.max (Nat.max (term_head_bound a) (term_head_bound c))
    (Nat.max (Nat.max (term_head_bound b) (term_head_bound d)) (boundary_head_bound bs)) <= n) in heads.
  change (Nat.max (Nat.max (term_head_bound a) (term_head_bound b))
    (boundary_head_bound (first_star_faces bs)) <= n).
  rewrite !Nat.max_lub_iff in *. destruct heads as ((left & _) & (right & _) & tail).
  split; [now split|now apply IH].
Qed.

Local Lemma bounded_first_part n e :
  entry_head_bound e <= n -> entry_head_bound (first_part e) <= n.
Proof.
  destruct e as [|B|v s|A records|w|w r|w c i r|k F G r bs|w r|w r|F G r bs]; cbn [first_part]; try exact (fun bound => bound).
  - change (args_head_bound (w :: c :: i) <= n -> term_head_bound w <= n).
    intros args. apply list_head_bound_iff in args. exact (Forall_inv args).
  - change (Nat.max (value_head_bound F) (Nat.max (value_head_bound G) (boundary_head_bound bs)) <= n ->
      Nat.max (value_head_bound F) (Nat.max (value_head_bound G) (boundary_head_bound (first_star_faces bs))) <= n).
    rewrite !Nat.max_lub_iff. intros (left & right & faces).
    split; [exact left|]. split; [exact right|now apply bounded_first_star_faces].
Qed.

Lemma bounded_cut_entries n es e j :
  bounded_entries n es -> entry_head_bound e <= n -> bounded_entries n (cut e j es).
Proof.
  intros rest head. destruct j as [|[|j]]; [exact rest| |now constructor].
  constructor; [now apply bounded_first_part|exact rest].
Qed.

Lemma bounded_signature_part_type n es e j :
  bounded_types n (sg_ctx (e :: es)) -> j < entry_size e ->
  type_head_bound (part_ty es e j) <= n.
Proof.
  intros context inside.
  change (bounded_types n (map (part_ty es e) (rev (seq 0 (entry_size e))) ++ sg_ctx es)) in context.
  apply Forall_app in context as [parts _]. rewrite Forall_map, Forall_forall in parts.
  apply parts, (Logic.proj1 (in_rev _ _)), in_seq. lia.
Qed.
