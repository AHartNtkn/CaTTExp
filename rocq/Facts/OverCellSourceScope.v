(* Scope of the recorded inputs of both forms of an over-cell entry. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import IdentityComponentScope PartSourceArity PartSourceRecords
  ScopeTraversal SourceSubstitution StructureSourceScope.

Local Lemma singleton_record_scope n es Xs r :
  Forall (scoped_tm (total entry_size es+n)) Xs ->
  Forall (fun t => recorded es t r) Xs ->
  Forall (scoped_recorded_source n es) (with_records Xs [r]).
Proof.
  intros scoped recorded_inputs. destruct Xs as [|t Xs]; [constructor|].
  constructor; [|now destruct Xs].
  destruct r; [exact (conj (Forall_inv scoped) (Forall_inv recorded_inputs))|exact I].
Qed.

Local Lemma singleton_record_cons n e es Xs r :
  Forall (scoped_tm (total entry_size es+n)) Xs ->
  Forall (fun t => recorded es t r) Xs ->
  Forall (scoped_recorded_source n (e :: es))
    (with_records (map (wk (entry_size e)) Xs) [r]).
Proof.
  intros scoped recorded_inputs. destruct Xs as [|t Xs]; [constructor|].
  constructor; [|now destruct Xs].
  destruct r; [split|exact I].
  - cbn [total]. rewrite <- Nat.add_assoc.
    apply wk_tm_scope_iff. exact (Forall_inv scoped).
  - apply term_record_cons. exact (Forall_inv recorded_inputs).
Qed.

Local Lemma equality_input_scope n A t u :
  scoped_ty n (eqT A t u) -> Forall (scoped_tm n) (inputs (view A)).
Proof.
  intro scoped. pose proof (input_scopes n _ scoped) as scopes.
  unfold inputs in scopes. now rewrite eqT_base in scopes.
Qed.

Local Lemma weakening_zero_inputs Xs : map (wk 0) Xs = Xs.
Proof.
  transitivity (map (fun t => t) Xs).
  - now apply map_ext, wk_zero.
  - apply map_id.
Qed.

Lemma over_cell_records_scope n m es w c i r j :
  j < mor_size (over_cell w c i r) ->
  all_entries m [] [] None (over_cell w c i r :: es) ->
  scoped_ctx n (sg_ctx (over_cell w c i r :: es)) ->
  Forall (scoped_recorded_source n (cut (over_cell w c i r) j es))
    (part_sources es (over_cell w c i r) j).
Proof.
  intros index placed context.
  pose proof (signature_part_scope n es (over_cell w c i r) 0 context ltac:(cbn [entry_size]; lia)) as first.
  change (scoped_ty (total entry_size es+n)
    (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w)) in first.
  apply equality_input_scope in first.
  assert (records : Forall (fun t => recorded es t r) (inputs (view (pT (cell_transport es))))).
  {
    inversion placed as [|? ? ? ? ? ? _ head]; subst.
    now inversion head; subst.
  }
  destruct j as [|[|j]]; cbn [mor_size] in index; try lia.
  - cbn [cut part_sources]. rewrite weakening_zero_inputs.
    now apply singleton_record_scope.
  - change (Forall (scoped_recorded_source n (over_cell_first w r :: es))
      (with_records (map (wk (entry_size (over_cell_first w r)))
        (inputs (view (pT (cell_transport es))))) [r])).
    now apply singleton_record_cons.
Qed.

Lemma over_cell_first_records_scope n m es w r j :
  j < mor_size (over_cell_first w r) ->
  all_entries m [] [] None (over_cell_first w r :: es) ->
  scoped_ctx n (sg_ctx (over_cell_first w r :: es)) ->
  Forall (scoped_recorded_source n (cut (over_cell_first w r) j es))
    (part_sources es (over_cell_first w r) j).
Proof.
  intros index placed context.
  assert (j = 0) as -> by (cbn [mor_size] in index; lia).
  pose proof (signature_part_scope n es (over_cell_first w r) 0 context ltac:(cbn [entry_size]; lia)) as first.
  change (scoped_ty (total entry_size es+n)
    (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w)) in first.
  apply equality_input_scope in first.
  assert (records : Forall (fun t => recorded es t r) (inputs (view (pT (cell_transport es))))).
  {
    inversion placed as [|? ? ? ? ? ? _ head]; subst.
    now inversion head; subst.
  }
  cbn [cut part_sources]. rewrite weakening_zero_inputs.
  now apply singleton_record_scope.
Qed.
