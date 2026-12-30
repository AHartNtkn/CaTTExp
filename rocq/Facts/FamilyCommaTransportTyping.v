(* Defs 14 and 21 (§6–7). Typing the canonical comma transport of a last-gap equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationSubstitution
  MorphismPrefixFormation OrderedTensorFamilyRows Presupposition RunSound SignatureOverCellPartsSubstitution StructurePairSubstitution
  Substitution SubstitutionJudgment TermFormation TypedRenaming UnfoldingTransport.
Import ListNotations.

Local Definition oriented_equation v S X u w :=
  match v with
  | Cocart => cell Eq 1 (maps [S] X) u w
  | Cart => cell Eq 1 (maps [S] X) w u
  end.

Local Definition transport_parameters v := let x := var in
  let Q := comma_sg v After (x 0) (x 2) (x 3) in
  tel_ctx [star; star; star; maps [x 0] (x 2); maps [x 1] (x 2); maps [x 1] (x 2);
    oriented_equation v (x 1) (x 2) (x 4) (x 5);
    maps [gen Q 0] (x 0); eqT (maps [gen Q 0] (x 2))
      (thenm (gen Q 0) (x 0) (x 2) (x 7) (x 3)) (gen Q 2)].

Local Definition transport_template v :=
  comma_pair (UnfoldingTransport.comma_family v After (var 8) (var 5) (var 1) (var 0))
    (var 7) (var 6) Eq (var 4) (var 3) (var 2).

Local Lemma transport_parameters_formed v : derivable [] (j_ctx (transport_parameters v)).
Proof.
  apply (run_sound [] 55 []); [apply (derive [] _ [] (r_empty [])); constructor|].
  destruct v; vm_compute; reflexivity.
Qed.

Local Lemma map_template_typed v :
  let T := transport_template v in
  derivable [] (j_tm (transport_parameters v) (fst_ T) (pT T)).
Proof.
  intro T. apply (run_sound [] 55 (transport_parameters v)); [apply transport_parameters_formed|].
  destruct v; vm_compute; reflexivity.
Qed.

Local Lemma cocart_comparison_template_typed :
  let T := transport_template Cocart in
  derivable [] (j_tm (transport_parameters Cocart) (snd_ T) (ty_at (pS T) (fst_ T))).
Proof.
  intro T. apply (run_sound [] 55 (transport_parameters Cocart)); [apply transport_parameters_formed|].
  vm_compute. reflexivity.
Qed.

Local Lemma cart_comparison_template_typed :
  let T := transport_template Cart in
  derivable [] (j_tm (transport_parameters Cart) (snd_ T) (ty_at (pS T) (fst_ T))).
Proof.
  intro T. apply (run_sound [] 55 (transport_parameters Cart)); [apply transport_parameters_formed|].
  vm_compute. reflexivity.
Qed.

Local Lemma transport_declaration_application n A σ :
  (lower_ty n A)[^σ] = sub_ty (fun i => at_ σ (n - 1 - i)) A.
Proof. unfold lower_ty. rewrite ren_ty_as_sub. apply sub_ty_comp. reflexivity. Qed.

Local Lemma transport_arguments Σ Γ v E S X p u w r a o :
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ u (maps [S] X)) -> derivable Σ (j_tm Γ w (maps [S] X)) ->
  derivable Σ (j_tm Γ r (oriented_equation v S X u w)) ->
  let Q := comma_sg v After E X p in
  derivable Σ (j_tm Γ a (maps [gen Q 0] E)) ->
  derivable Σ (j_tm Γ o (eqT (maps [gen Q 0] X) (thenm (gen Q 0) E X a p) (gen Q 2))) ->
  derivable Σ (j_sub Γ [o;a;r;w;u;p;X;S;E] (transport_parameters v)).
Proof.
  intros E_type S_type X_type p_type u_type w_type r_type Q a_type o_type.
  apply substitution_iff. split.
  - change Σ with ([] ++ Σ). apply derivable_registry_extension, transport_parameters_formed.
  - apply arguments_ext_iff. split.
    + apply arguments_ext_iff. split.
      * destruct v; repeat (apply arguments_ext_iff; split; [|assumption]);
          apply arguments_empty_iff; exact (term_context Σ Γ E star E_type).
      * change (derivable Σ (j_tm Γ a ((lower_ty 7
          (maps [gen (comma_sg v After (var 0) (var 2) (var 3)) 0] (var 0))) [^[r;w;u;p;X;S;E]]))).
        rewrite transport_declaration_application, InverseResidualSubstitution.subst_maps.
        cbn [sub_args map]. now rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution.
    + change (derivable Σ (j_tm Γ o ((lower_ty 8
        (eqT (maps [gen (comma_sg v After (var 0) (var 2) (var 3)) 0] (var 2))
          (thenm (gen (comma_sg v After (var 0) (var 2) (var 3)) 0) (var 0) (var 2) (var 7) (var 3))
          (gen (comma_sg v After (var 0) (var 2) (var 3)) 2))) [^[a;r;w;u;p;X;S;E]]))).
      rewrite transport_declaration_application, subst_eqT, PasteSubstitution.subst_thenm,
        InverseResidualSubstitution.subst_maps.
      cbn [sub_args map]. repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution.
      exact o_type.
Qed.

Local Lemma transport_template_instance v G E S X p u w r a o :
  fam_total (Fam v After G) = E -> fam_map (Fam v After G) = p ->
  part_of G 2 = a -> part_of G 3 = o ->
  sub_pair (at_ [o;a;r;w;u;p;X;S;E]) (transport_template v) =
    comma_pair (Fam v After G) S X Eq u w r.
Proof.
  intros total project lift over. unfold transport_template, UnfoldingTransport.comma_family.
  rewrite SignatureOverCellPartsSubstitution.comma_pair_substitution by reflexivity.
  rewrite (UnfoldingTransport.comma_pair_readouts (Fam v After G) S X Eq u w r) at 1.
  rewrite total, project, lift, over. reflexivity.
Qed.

Theorem comma_eq_transport_typed Σ Γ v G S X u w r :
  definitions_ok Σ ->
  let F := Fam v After G in let E := fam_total F in let p := fam_map F in
  let Q := comma_sg v After E X p in let a := part_of G 2 in let o := part_of G 3 in
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ u (maps [S] X)) -> derivable Σ (j_tm Γ w (maps [S] X)) ->
  derivable Σ (j_tm Γ r (oriented_equation v S X u w)) ->
  derivable Σ (j_tm Γ a (maps [gen Q 0] E)) ->
  derivable Σ (j_tm Γ o (eqT (maps [gen Q 0] X) (thenm (gen Q 0) E X a p) (gen Q 2))) ->
  let T := comma_pair F S X Eq u w r in
  derivable Σ (j_tm Γ (fst_ T) (pT T)) /\
  derivable Σ (j_tm Γ (snd_ T) (ty_at (pS T) (fst_ T))).
Proof.
  intros checked F E p Q a o E_type S_type X_type p_type u_type w_type r_type a_type o_type T.
  pose proof (transport_arguments Σ Γ v E S X p u w r a o E_type S_type X_type p_type u_type w_type
    r_type a_type o_type) as actual.
  pose proof (map_template_typed v) as map_template.
  assert (comparison_template : let T := transport_template v in
      derivable [] (j_tm (transport_parameters v) (snd_ T) (ty_at (pS T) (fst_ T)))).
  { destruct v; [apply cocart_comparison_template_typed|apply cart_comparison_template_typed]. }
  pose proof (derivable_registry_extension [] Σ _ map_template) as map_typed.
  pose proof (derivable_registry_extension [] Σ _ comparison_template) as comparison_typed.
  cbn zeta in map_typed, comparison_typed.
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ actual map_typed) as map_instance.
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ actual comparison_typed) as comparison_instance.
  set (f := at_ [o;a;r;w;u;p;X;S;E]) in *.
  assert (pair_instance : sub_pair f (transport_template v) = T).
  { unfold f, T, F, E, p, a, o. now apply transport_template_instance. }
  change (derivable Σ (j_tm Γ (fst_ (sub_pair f (transport_template v)))
    (pT (sub_pair f (transport_template v))))) in map_instance.
  change (derivable Σ (j_tm Γ (sub f (snd_ (transport_template v)))
    (sub_ty f (ty_at (pS (transport_template v)) (fst_ (transport_template v)))))) in comparison_instance.
  unfold ty_at in comparison_instance. rewrite subst_instantiated_type in comparison_instance.
  change (derivable Σ (j_tm Γ (snd_ (sub_pair f (transport_template v)))
    (ty_at (pS (sub_pair f (transport_template v))) (fst_ (sub_pair f (transport_template v))))))
    in comparison_instance.
  set (typed_pair := fun P =>
    derivable Σ (j_tm Γ (fst_ P) (pT P)) /\
    derivable Σ (j_tm Γ (snd_ P) (ty_at (pS P) (fst_ P)))).
  change (typed_pair T).
  exact (eq_ind _ typed_pair (conj map_instance comparison_instance) T pair_instance).
Qed.

Local Lemma comma_lift_part k j :
  j < fib_size -> part_of (vs k fib_size) j = var (k + (7 - j)).
Proof.
  intros part. unfold part_of, vs, fib_size in *. rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Theorem el_comma_lift_typed Σ Γ es i v s G :
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  proj_of es i = None -> el_of es i = Some (Fam v s G) ->
  let Δ := sg_ctx es ++ Γ in
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in let X := var i in
  let Q := comma_sg v s E X p in let a := part_of G 2 in let o := part_of G 3 in
  derivable Σ (j_tm Δ a (maps [gen Q 0] E)) /\
  derivable Σ (j_tm Δ o (eqT (maps [gen Q 0] X) (thenm (gen Q 0) E X a p) (gen Q 2))).
Proof.
  intros context no_proj found. cbn zeta.
  destruct (OrderedTensorFamilyRows.ordinary_el_layout _ _ _ no_proj found)
    as (later & earlier & v' & s' & layout & -> & data).
  inversion data; subst v' s' G.
  set (k := total entry_size later).
  assert (suffix : skipn k (sg_ctx es) = sg_ctx (el v s :: carrier :: earlier)).
  { rewrite layout. exact (MorphismPrefixFormation.signature_context_suffix later (el v s :: carrier :: earlier)). }
  assert (lookup : forall j A, nth_error (sg_ctx (el v s :: carrier :: earlier)) j = Some A ->
      nth_error (sg_ctx es ++ Γ) (k+j) = Some A).
  { intros j A located. rewrite nth_error_app1.
    - now rewrite <- nth_error_skipn, suffix.
    - apply nth_error_Some. rewrite <- nth_error_skipn, suffix, located. discriminate. }
  fold k. rewrite RelativeElAtCut.el_total_of_indexed_data.
  change (fam_map (Fam v s (vs k fib_size))) with (part_of (vs k fib_size) 1).
  rewrite (comma_lift_part k 1), (comma_lift_part k 2), (comma_lift_part k 3) by (unfold fib_size; lia).
  change (7 - 1) with 6. change (7 - 2) with 5. change (7 - 3) with 4.
  split.
  - set (Q := comma_sg v s (var 1) (var 2) (var 0)).
    pose proof (variable_derivable Σ _ (k+5) (maps [gen Q 0] (var 1)) context (lookup 5 _ eq_refl)) as lift.
    unfold wk_ty in lift. rewrite ren_ty_as_sub, InverseResidualSubstitution.subst_maps in lift.
    cbn [sub_args map] in lift. unfold Q in lift.
    rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in lift.
    change (derivable Σ (j_tm (sg_ctx es ++ Γ) (var (k+5))
      (maps [gen (comma_sg v s (var (S (k+5) + 1)) (var (S (k+5) + 2))
        (var (S (k+5) + 0))) 0] (var (S (k+5) + 1))))) in lift.
    replace (S (k+5) + 1) with (k+7) in lift by lia.
    replace (S (k+5) + 2) with (k+fib_size) in lift by (unfold fib_size; lia).
    replace (S (k+5) + 0) with (k+6) in lift by lia.
    exact lift.
  - set (Q := comma_sg v s (var 2) (var 3) (var 1)).
    set (t := eqT (maps [gen Q 0] (var 3))
      (thenm (gen Q 0) (var 2) (var 3) (var 0) (var 1)) (gen Q 2)).
    pose proof (variable_derivable Σ _ (k+4) t context (lookup 4 _ eq_refl)) as comparison.
    unfold wk_ty, t in comparison. rewrite ren_ty_as_sub, subst_eqT,
      InverseResidualSubstitution.subst_maps, PasteSubstitution.subst_thenm in comparison.
    cbn [sub_args map] in comparison. unfold Q in comparison.
    repeat rewrite SignatureOverCellPartsSubstitution.gen_comma_substitution in comparison.
    set (h := S (k+4)) in *.
    set (P := comma_sg v s (var (h+2)) (var (h+3)) (var (h+1))).
    change (derivable Σ (j_tm (sg_ctx es ++ Γ) (var (k+4))
      (eqT (maps [gen P 0] (var (h+3)))
        (thenm (gen P 0) (var (h+2)) (var (h+3)) (var (h+0)) (var (h+1))) (gen P 2)))) in comparison.
    unfold P in comparison.
    replace (h+0) with (k+5) in comparison by (unfold h; lia).
    replace (h+1) with (k+6) in comparison by (unfold h; lia).
    replace (h+2) with (k+7) in comparison by (unfold h; lia).
    replace (h+3) with (k+fib_size) in comparison by (unfold h, fib_size; lia).
    exact comparison.
Qed.
