(* The family and inverse premises of one signature entry. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import SignaturePremiseRenaming SignatureContextSubstitution
  NamedTermSubstitution ConeSubstitution PlacesAmbientSyntax FamilyPremiseSubstitution
  StructureSourceSubstitution.

Lemma entry_families_substitution f e :
  entry_families (sub_entry f e) = map (substitute_fibration f) (entry_families e).
Proof.
  destruct e; try reflexivity.
  all: cbn [sub_entry tr_entry entry_families]; fold sub_value.
  all: now rewrite ?map_app, !value_families_substitution.
Qed.

Lemma entry_fibration_widths m vis hid bz es e : entry_ok m vis hid bz es e ->
  Forall (fun F => length (data F) = fib_size) (entry_families e).
Proof.
  intros checked. inversion checked; subst; cbn [entry_families]; try solve [constructor].
  all: try (apply Forall_app; split).
  all: eapply star_term_fibration_widths; eassumption.
Qed.

Definition inverse_premises_substitution f d e es : Prop :=
  let k := total entry_size es in
  let es' := entries (sub_sg f (Sg d es)) in
  let e' := sub_entry (up_sub k f) e in
  forall Ω target,
    map (substitute_local_judgment (sg_ctx es' ++ target) (up_sub k f))
      (inverse_ok (sg_ctx es ++ Ω) es e) =
    map Some (inverse_ok (sg_ctx es' ++ target) es' e').

Lemma entry_premises_from_families_and_inverses f d e es :
  Forall (fun F => length (data F) = fib_size) (entry_families e) ->
  inverse_premises_substitution f d e es -> entry_premises_substitution f d e es.
Proof.
  intros widths inverses Ω target. rewrite !map_app, entry_families_substitution.
  now rewrite families_ok_substitution, inverses.
Qed.

Lemma inverse_premises_empty_substitution f d e es :
  (match e with over_cell _ _ inverses _ => length inverses <> 2 | _ => True end) ->
  inverse_premises_substitution f d e es.
Proof.
  destruct e; intros empty Ω target; try reflexivity.
  destruct i as [|i2 [|i1 [|third tail]]]; try reflexivity.
  destruct (empty eq_refl).
Qed.

Lemma inverse_premises_pair_substitution f d es w c i1 i2 r :
  let k := total entry_size es in
  let env := up_sub k f in
  let es' := entries (sub_sg f (Sg d es)) in
  value_map es' (sub env w) (sub env c) =
    (let '(P, Q, m) := value_map es w c in (sub env P, sub env Q, sub env m)) ->
  inverse_premises_substitution f d (over_cell w c [i2; i1] r) es.
Proof.
  intros k env es' pair Ω target.
  change (map (substitute_local_judgment (sg_ctx es' ++ target) env)
    (let '(P, Q, m) := value_map es w c in
     [j_tm (sg_ctx es ++ Ω) i1 (Inv1 P Q); j_tm (sg_ctx es ++ Ω) i2 (Inv2 P Q m i1)]) =
    map Some (let '(P, Q, m) := value_map es' (sub env w) (sub env c) in
     [j_tm (sg_ctx es' ++ target) (sub env i1) (Inv1 P Q);
      j_tm (sg_ctx es' ++ target) (sub env i2) (Inv2 P Q m (sub env i1))])).
  rewrite pair. destruct (value_map es w c) as [[P Q] m].
  cbn [map substitute_local_judgment]. unfold Inv1, Inv2, cong_T.
  rewrite !subst_eqT. reflexivity.
Qed.

Local Definition el_base_index es := match es with proj _ :: _ => 1 | _ => 0 end.

Local Lemma el_base_index_substitution f d es :
  el_base_index (entries (sub_sg f (Sg d es))) = el_base_index es.
Proof. destruct es as [|e es]; [reflexivity|]. now destruct e. Qed.

Local Lemma substitute_bound_variable f k i : i < k -> sub (up_sub k f) (var i) = var i.
Proof. intro bound. change (up_sub k f i = var i). unfold up_sub.
  apply Nat.ltb_lt in bound. now rewrite bound.
Qed.

Lemma el_parts_substitution f d es v s :
  (match es with proj _ :: _ => 1 | _ => 0 end) < total entry_size es ->
  entry_parts_substitution f d (el v s) es.
Proof.
  intros base j _. change (el_base_index es < total entry_size es) in base. cbn [sub_entry tr_entry part_ty].
  change (fib_ty v s (var (el_base_index (entries (sub_sg f (Sg d es))) + j))
    (var (j - 1)) (var (j - 2)) j (var (j - 3)) (var (j - 4)) (var (j - 5)) (var (j - 6)) (var (j - 7)) =
    sub_ty (up_sub j (up_sub (total entry_size es) f))
      (fib_ty v s (var (el_base_index es + j))
        (var (j - 1)) (var (j - 2)) j (var (j - 3)) (var (j - 4)) (var (j - 5)) (var (j - 6)) (var (j - 7)))).
  rewrite el_base_index_substitution.
  rewrite (sub_ty_agree_globally _ _ _ (up_sub_nested f j (total entry_size es))).
  rewrite fib_ty_substitution.
  now rewrite !substitute_bound_variable by lia.
Qed.

Lemma checked_el_parts_substitution f d m vis hid bz es v s :
  all_entries m vis hid bz es -> entry_ok m vis hid bz es (el v s) ->
  entry_parts_substitution f d (el v s) es.
Proof.
  intros tail checked. apply el_parts_substitution.
  inversion checked; subst.
  destruct es as [|e es]; [contradiction|].
  destruct e; cbn [total entry_size] in *; try contradiction; [lia|].
  inversion tail; subst.
  match goal with valid : entry_ok _ _ _ _ _ (proj _) |- _ =>
    inversion valid; subst; cbn [total entry_size]; lia
  end.
Qed.
