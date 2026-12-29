(* Scope of the morphism maps associated to a recorded structure source. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import MorphismSourceScope NamedScope ScopeTraversal SourceSubstitution
  StructureSourceSubstitution StructureSourceWeakening Substitution.

Local Lemma source_after_instantiation n m Z P f :
  scoped_sg n P -> over_core Z (entries P) ->
  (forall i, i < n -> scoped_tm m (f i)) ->
  let w := sub_value f (structure Z P) in
  scoped_tm m (val_total w) /\ scoped_tm m (val_map w) /\ scoped_tm m (val_source w).
Proof.
  intros signature core guard.
  assert (P_scope : scoped_sg m (sub_sg f P)).
  {
    change (scoped_tm m (sub f (gen P 0))).
    exact (substitute_tm_scope (gen P 0) n m f guard signature).
  }
  split; [exact P_scope|]. split; [exact P_scope|].
  rewrite structure_source_substitution by exact core.
  eapply substitute_tm_scope; [exact guard|].
  exact (structure_projection_scope n Z P core signature).
Qed.

Local Lemma scoped_argument_lookup n s :
  scoped_args n s -> forall i, i < length s + n -> scoped_tm n (at_ s i).
Proof.
  intros args i bound. destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
  - now apply scoped_args_nth.
  - unfold at_. rewrite nth_overflow by exact outside. cbn [scoped_tm]. lia.
Qed.

Local Lemma weakened_morphism_naturality_scope n k d es σ Y C args :
  let K := total entry_size es + total mor_size es in
  scoped_sg n (Sg d es) -> scoped_args n σ -> scoped_tm n Y ->
  scoped_ty (K+n) C -> scoped_args (k+n) args ->
  scoped_tm (k+n)
    (con (eMor (wk_sg k (Sg d es)) (map (wk k) σ))
      (ren_ty (wk_in K k) C) (id_ob (wk k Y)) args).
Proof.
  cbn zeta. intros signature σ_scope Y_scope C_scope args_scope.
  set (K := total entry_size es + total mor_size es) in *.
  assert (width : tel_size (eMor (wk_sg k (Sg d es)) (map (wk k) σ)) = K).
  {
    unfold K. cbn [tel_size]. unfold sg_size, sg_mor, wk_sg.
    apply f_equal2.
    - apply total_tr, entry_size_tr.
    - apply total_tr, mor_size_tr.
  }
  split.
  - split; [|now apply scoped_args_wk].
    change (scoped_tm (k+n) (wk k (gen (Sg d es) 0))).
    now apply wk_tm_scope_iff.
  - split.
    + cbn [motive_tel]. rewrite width. apply (rename_ty_scope C (K+n) _ (wk_in K k)); [|exact C_scope].
      intros i bound. unfold wk_in, up_ren. destruct (i <? K) eqn:inside.
      * now apply Nat.ltb_lt in inside; lia.
      * now apply Nat.ltb_ge in inside; lia.
    + split; [|exact args_scope].
      apply id_ob_scope. now apply wk_tm_scope_iff.
Qed.

Local Lemma identity_pullback_scope
    (self : tm -> tm -> tm -> tm * tm)
    (self_scope : forall n E Y q, scoped_tm n E -> scoped_tm n Y -> scoped_tm n q ->
      scoped_tm n (fst (self E Y q)))
    n W Y q r s :
  scoped_tm n W -> scoped_tm n Y -> scoped_tm n q ->
  scoped_tm n r -> scoped_tm n s ->
  scoped_tm n
    (con (ePt false 1 (maps [Y] Y) (id_ob Y))
      (eqT star (wk 2 W) (pull (wk 2 W) (wk 2 Y) (wk 2 Y) (wk 2 q) (var 1)))
      (fst (self W Y q)) [r; s]).
Proof.
  intros W_scope Y_scope q_scope r_scope s_scope.
  assert (Y_id := id_ob_scope n Y Y_scope).
  assert (W_wk := Logic.proj2 (wk_tm_scope_iff W n 2) W_scope).
  assert (Y_wk := Logic.proj2 (wk_tm_scope_iff Y n 2) Y_scope).
  assert (q_wk := Logic.proj2 (wk_tm_scope_iff q n 2) q_scope).
  split.
  - exact (conj (conj (conj Y_scope I) Y_scope) Y_id).
  - split.
    + apply eqT_scope; [exact I|exact W_wk|].
      apply pull_signature_scope; try assumption. change (1 < 2+n). lia.
    + split; [now apply self_scope|exact (conj r_scope (conj s_scope I))].
Qed.

Local Lemma scoped_source_pair n result W f :
  Some ([W], f) = Some result -> scoped_tm n W -> scoped_tm n f ->
  scoped_args n (fst result) /\ scoped_tm n (snd result).
Proof.
  intros [= <-] total transport. exact (conj (conj total I) transport).
Qed.

Lemma recorded_structure_source_scope
    (self : tm -> tm -> tm -> tm * tm)
    (self_scope : forall n E Y q, scoped_tm n E -> scoped_tm n Y -> scoped_tm n q ->
      scoped_tm n (fst (self E Y q)))
    n d es σ τ h ones Z P r result :
  scoped_sg n (Sg d es) ->
  length σ = total entry_size es -> scoped_args n σ ->
  length τ = total entry_size es -> scoped_args n τ ->
  scoped_args n h -> scoped_args n ones ->
  scoped_value (total entry_size es+n) (structure Z P) ->
  over_core Z (entries P) ->
  recorded es (val_total (structure Z P)) (Some r) ->
  source_map self d es σ τ h ones (of_value (structure Z P) (Some r)) = Some result ->
  scoped_args n (fst result) /\ scoped_tm n (snd result).
Proof.
  intros signature σ_width σ_scope τ_width τ_scope h_scope ones_scope structure_scope core record mapped.
  destruct (recorded_structure_weakening es Z P r record core) as (Z0 & P0 & shape & prefix_core).
  set (cutoff := length es - r) in *.
  set (a := total entry_size (firstn cutoff es)) in *.
  set (b := total mor_size (firstn cutoff es)) in *.
  set (prefix := skipn cutoff es) in *.
  set (σ' := skipn a σ) in *. set (τ' := skipn a τ) in *.
  set (h' := skipn b h) in *. set (ones' := skipn b ones) in *.
  set (N := total entry_size prefix).
  set (M := total mor_size prefix).
  set (K := N + M).
  pose proof (total_split entry_size cutoff es) as size.
  fold a prefix N in size.
  assert (prefix_signature : scoped_sg n (Sg d prefix))
    by (unfold prefix; now apply scoped_sg_skipn).
  assert (σ'_scope : scoped_args n σ') by now apply scoped_args_skipn.
  assert (τ'_scope : scoped_args n τ') by now apply scoped_args_skipn.
  assert (σ'_width : length σ' = N) by (unfold σ'; rewrite length_skipn, σ_width; lia).
  assert (τ'_width : length τ' = N) by (unfold τ'; rewrite length_skipn, τ_width; lia).
  assert (hτ_scope : scoped_args n (h' ++ τ')).
  { apply scoped_all_app. split; [now apply scoped_args_skipn|exact τ'_scope]. }
  assert (oneσ_scope : scoped_args n (ones' ++ σ')).
  { apply scoped_all_app. split; [now apply scoped_args_skipn|exact σ'_scope]. }
  rewrite shape in structure_scope.
  destruct structure_scope as [Z_scope P_scope].
  replace (total entry_size es+n) with (a+(N+n)) in Z_scope by lia.
  apply wk_tm_scope_iff in Z_scope.
  replace (total entry_size es+n) with (a+(N+n)) in P_scope by lia.
  change (scoped_tm (a+(N+n)) (wk a (gen P0 0))) in P_scope.
  apply wk_tm_scope_iff in P_scope.
  change (scoped_sg (N+n) P0) in P_scope.
  change (structure Z P = structure (wk a Z0) (wk_sg a P0)) in shape.
  injection shape as Z_eq P_eq. subst Z P.
  cbn [source_map] in mapped.
  fold cutoff prefix a b σ' τ' h' ones' in mapped.
  rewrite lower_weakened_structure in mapped.
  fold N M K in mapped.
  set (w := structure Z0 P0) in *.
  set (wσ := sub_value (at_ σ') w) in *.
  set (wτ := sub_value (at_ τ') w) in *.
  set (gen_var := fun x => if x <? N then var (M+x) else var (x+M)) in *.
  set (wgen := sub_value gen_var w) in *.
  set (W := val_total wσ) in *. set (q := val_map wσ) in *. set (Y := val_source wσ) in *.
  destruct (source_after_instantiation (N+n) n Z0 P0 (at_ σ') P_scope prefix_core)
    as (W_scope & q_scope & Y_scope).
  { intros i bound. apply scoped_argument_lookup; [exact σ'_scope|now rewrite σ'_width]. }
  destruct (source_after_instantiation (N+n) n Z0 P0 (at_ τ') P_scope prefix_core)
    as (τ_total & τ_map & τ_source).
  { intros i bound. apply scoped_argument_lookup; [exact τ'_scope|now rewrite τ'_width]. }
  destruct (source_after_instantiation (N+n) (K+n) Z0 P0 gen_var P_scope prefix_core)
    as (gen_total & gen_map & gen_source).
  { intros i bound. unfold gen_var, K; destruct (i <? N); cbn [scoped_tm]; lia. }
  fold w wσ W q Y in W_scope, q_scope, Y_scope.
  fold w wτ in τ_total, τ_map, τ_source.
  fold w wgen in gen_total, gen_map, gen_source.
  assert (initial_source : val_source (wk_value K wσ) = wk K Y).
  {
    unfold Y, wσ, w, wk_value. rewrite ren_value_as_sub,
      StructureSourceSubstitution.structure_source_substitution_after by exact prefix_core.
    symmetry. apply wk_as_sub.
  }
  rewrite initial_source in mapped.
  change (val_total (wk_value K wσ)) with (wk K W) in mapped.
  destruct (ScopeTraversal.substitution_scope false) as (_ & _ & _ & _ & _ & scoped_sub_value & _).
  assert (initial_scope : scoped_value (K+n) (wk_value K wσ)).
  {
    unfold wk_value. apply (rename_value_scope _ n); [intros i bound; lia|].
    apply (scoped_sub_value w (N+n)); [|exact (conj Z_scope P_scope)].
    intros i bound. apply scoped_argument_lookup; [exact σ'_scope|now rewrite σ'_width].
  }
  assert (generic_scope : scoped_value (K+n) wgen).
  {
    apply (scoped_sub_value w (N+n)); [|exact (conj Z_scope P_scope)].
    intros i bound. unfold gen_var, K. destruct (i <? N); cbn [scoped_tm]; lia.
  }
  set (CS := maps [wk K Y] (val_source wgen)) in *.
  assert (CS_scope : scoped_ty (K+n) CS).
  { exact (conj (conj (Logic.proj2 (wk_tm_scope_iff Y n K) Y_scope) I) gen_source). }
  set (Sh := fun (k : nat) (e : list tm) =>
    con (eMor (wk_sg k (Sg d prefix)) (map (wk k) σ'))
      (ren_ty (wk_in K k) CS) (id_ob (wk k Y)) e) in *.
  assert (Sh_scope : forall k e, scoped_args (k+n) e -> scoped_tm (k+n) (Sh k e)).
  { intros k e e_scope. unfold Sh, K, N, M.
    now apply weakened_morphism_naturality_scope. }
  set (C := eqT star (wk K W)
    (pull (val_total wgen) (wk K Y) (val_source wgen) (val_map wgen) (Sh K (vs 0 K)))) in *.
  assert (C_scope : scoped_ty (K+n) C).
  {
    unfold C. apply eqT_scope; [exact I|now apply wk_tm_scope_iff|].
    apply pull_signature_scope; try assumption; [now apply wk_tm_scope_iff|].
    apply Sh_scope, scoped_variable_list. lia.
  }
  set (p := con (ePt false 1 (maps [Y] Y) (id_ob Y))
    (eqT star (wk 2 W) (pull (wk 2 W) (wk 2 Y) (wk 2 Y) (wk 2 q) (var 1)))
    (fst (self W Y q))
    [conb (eMor (Sg d prefix) σ') CS (id_ob Y); Sh 0 (ones' ++ σ')]) in *.
  assert (p_scope : scoped_tm n p).
  {
    unfold p. apply (identity_pullback_scope self self_scope); try assumption.
    - split; [now split|]. split; [exact CS_scope|now apply id_ob_scope].
    - now apply (Sh_scope 0).
  }
  set (κ := con (family_motive (Sg d prefix) σ' [wk K Y] (Some (Cocart, After))
    (motive_direct (wk_value K wσ)) (motive_after wgen (Sh K (vs 0 K)))) C p (h' ++ τ')) in *.
  assert (κ_scope : scoped_tm n κ).
  {
    unfold κ. split; [|exact (conj C_scope (conj p_scope hτ_scope))].
    split; [exact prefix_signature|]. split; [exact σ'_scope|].
    split; [exact (conj (Logic.proj2 (wk_tm_scope_iff Y n K) Y_scope) I)|].
    split; [exact initial_scope|]. split; [exact generic_scope|].
    apply Sh_scope, scoped_variable_list. lia.
  }
  set (B := pull_sg (val_total wτ) Y (val_source wτ) (val_map wτ) (Sh 0 (h' ++ τ'))) in *.
  assert (B_scope : scoped_sg n B).
  { unfold B. apply pull_signature_scope; try assumption. now apply (Sh_scope 0). }
  set (Y0 := gen B 0).
  set (Y1 := gen B 1).
  assert (Y0_scope : scoped_tm n Y0) by exact B_scope.
  assert (Y1_scope : scoped_tm n Y1) by exact B_scope.
  set (along := cong_T star W Y0 κ).
  assert (along_scope : scoped_tm n along).
  { exact (arrow_of_scope n (last_gap (view star)) W Y0 κ (conj I I) W_scope Y0_scope κ_scope). }
  set (f := thenm W Y0 (val_total wτ) along Y1).
  assert (f_scope : scoped_tm n f).
  { exact (thenm_scope n W Y0 (val_total wτ) along Y1 W_scope Y0_scope τ_total along_scope Y1_scope). }
  exact (scoped_source_pair n result W f mapped W_scope f_scope).
Qed.

(* Scope is needed only for a source that contributes a map. Its record must
   certify which initial part is used to build that map. *)
Definition scoped_recorded_source n es source :=
  let depth := total entry_size es + n in
  match source with
  | of_ty t (Some r) => scoped_tm depth t /\ recorded es t (Some r)
  | of_value w (Some r) =>
    scoped_value depth w /\ recorded es (val_total w) (Some r) /\
    match w with
    | structure Z P => over_core Z (entries P)
    | _ => Forall (fun F => length (data F) = fib_size) (value_families w)
    end
  | _ => True
  end.

Lemma recorded_source_map_scope
    (self : tm -> tm -> tm -> tm * tm)
    (self_scope : forall n E Y q, scoped_tm n E -> scoped_tm n Y -> scoped_tm n q ->
      scoped_tm n (fst (self E Y q)))
    n d es σ τ h ones source result :
  scoped_sg n (Sg d es) ->
  length σ = total entry_size es -> scoped_args n σ ->
  length τ = total entry_size es -> scoped_args n τ ->
  length h = total mor_size es -> scoped_args n h -> scoped_args n ones ->
  scoped_recorded_source n es source ->
  source_map self d es σ τ h ones source = Some result ->
  scoped_args n (fst result) /\ scoped_tm n (snd result).
Proof.
  intros signature σ_width σ_scope τ_width τ_scope h_width h_scope ones_scope source_scope mapped.
  destruct source as [t [r|]|w [r|]]; try discriminate.
  - destruct source_scope as [scope record].
    exact (recorded_object_source_scope n self d es σ τ h ones t r result
      signature σ_width σ_scope τ_scope h_width h_scope scope record mapped).
  - destruct source_scope as [scope [record extras]].
    destruct w as [S t X F|X F|Z P].
    + refine (recorded_nonstructure_source_scope n self d es σ τ h ones _ r result _
        signature σ_width σ_scope τ_scope h_width h_scope scope extras record mapped).
      discriminate.
    + refine (recorded_nonstructure_source_scope n self d es σ τ h ones _ r result _
        signature σ_width σ_scope τ_scope h_width h_scope scope extras record mapped).
      discriminate.
    + exact (recorded_structure_source_scope self self_scope n d es σ τ h ones Z P r result
        signature σ_width σ_scope τ_width τ_scope h_scope ones_scope scope extras record mapped).
Qed.
