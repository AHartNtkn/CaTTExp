(* Build morphism contractions without weakening identity components that
   the requested source maps do not inspect. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ConeSubstitution Equality FieldMorphismComputation LiftRenaming
  LiftSignatureSubstitution PlacementDepthComplete PlacesAmbientSyntax RuleWidths
  SelfPullComputation SharedArgumentSubstitution SignatureSourceSubstitution SourceSubstitution.
From CaTTExp.Facts Require Import StructuredSource PreparedOrigins PreparedShifts SharedOperationSymbols.
Import ListNotations.

Local Definition uses_identity (s : source) :=
  match s with of_value (structure _ _) (Some _) => true | _ => false end.

Local Lemma wk_atom_uses_identity n m a :
  map uses_identity (sources (wk_atom n m a)) = map uses_identity (sources a).
Proof.
  unfold wk_atom. cbn [sources]. rewrite map_map. apply map_ext.
  intros [t r|w r]; [reflexivity|]. now destruct w.
Qed.

Local Lemma existsb_uses_identity ss :
  existsb uses_identity ss = existsb (fun b => b) (map uses_identity ss).
Proof. induction ss as [|s ss IH]; [reflexivity|]. cbn [existsb map]. now rewrite IH. Qed.

Local Lemma source_map_without_identity d es σ τ h ones ss :
  existsb uses_identity ss = false ->
  map (source_map self_pull d es σ τ h []) ss =
  map (source_map self_pull d es σ τ h ones) ss.
Proof.
  induction ss as [|s ss IH]; intro absent; [reflexivity|].
  cbn [existsb] in absent. apply Bool.orb_false_iff in absent as [head tail].
  cbn [map]. rewrite IH by exact tail. f_equal.
  destruct s as [t r|w r]; [reflexivity|].
  destruct w, r; try reflexivity. discriminate.
Qed.

Local Lemma along_without_identity d es a σ τ h ones x :
  existsb uses_identity (sources a) = false ->
  along self_pull d es a σ τ h [] x = along self_pull d es a σ τ h ones x.
Proof. intro absent. unfold along. now rewrite (source_map_without_identity _ _ _ _ _ ones _ absent). Qed.

Local Lemma gen_C_without_identity d es a σ ones :
  existsb uses_identity (sources a) = false ->
  gen_C self_pull d es a σ [] = gen_C self_pull d es a σ ones.
Proof.
  intro absent. unfold gen_C. cbn zeta. cbn [map].
  rewrite <- (along_without_identity _ _ _ _ _ _ (map (wk _) ones)).
  - reflexivity.
  - rewrite existsb_uses_identity, wk_atom_uses_identity. now rewrite <- existsb_uses_identity.
Qed.

Local Definition motive_identities a (ones : unit -> list tm) :=
  if existsb uses_identity (sources a) then ones tt else [].

Local Lemma along_motive_identities d es a σ τ h ones x :
  along self_pull d es a σ τ h (motive_identities a ones) x =
  along self_pull d es a σ τ h (ones tt) x.
Proof.
  unfold motive_identities. destruct (existsb uses_identity (sources a)) eqn:uses.
  - reflexivity.
  - now apply along_without_identity.
Qed.

Local Lemma gen_C_motive_identities d es a σ ones :
  gen_C self_pull d es a σ (motive_identities a ones) =
  gen_C self_pull d es a σ (ones tt).
Proof.
  unfold motive_identities. destruct (existsb uses_identity (sources a)) eqn:uses.
  - reflexivity.
  - now apply gen_C_without_identity.
Qed.

Local Lemma wks_as_sub n args : wks n args = sub_args (fun i => var (n + i)) args.
Proof. unfold wks, sub_args. now apply map_ext, wk_as_sub. Qed.

Local Lemma wks_gens n P : wks n (gens P) = gens (wk_sg n P).
Proof.
  rewrite wks_as_sub, ConeSubstitution.wk_sg_as_sub.
  apply LiftRenaming.gens_substitution.
Qed.

(* A generic argument list can be weakened by shifting its signature once.
   Removing the newest arguments preserves that representation. *)
Record morphism_arguments := MorphismArguments {
  argument_terms : list tm;
  generator_origin : option (sg * nat)
}.

Local Definition weaken_arguments args n :=
  match generator_origin args with
  | Some (P, removed) => skipn removed (gens (wk_sg n P))
  | None => wks n (argument_terms args)
  end.

Local Definition argument_weakenings_correct args :=
  forall n, weaken_arguments args n = wks n (argument_terms args).

Local Definition plain_arguments ts := MorphismArguments ts None.
Local Definition generator_arguments P := MorphismArguments (gens P) (Some (P, 0)).

Local Definition skip_arguments removed args :=
  MorphismArguments (skipn removed (argument_terms args))
    (option_map (fun '(P, n) => (P, removed + n)) (generator_origin args)).

Local Lemma plain_arguments_correct ts : argument_weakenings_correct (plain_arguments ts).
Proof. intro n. reflexivity. Qed.

Local Lemma generator_arguments_correct P : argument_weakenings_correct (generator_arguments P).
Proof. intro n. symmetry. apply wks_gens. Qed.

Local Lemma skip_arguments_correct removed args :
  argument_weakenings_correct args -> argument_weakenings_correct (skip_arguments removed args).
Proof.
  destruct args as [ts [[P offset]|]]; intros correct n; [|reflexivity].
  specialize (correct n).
  cbn [weaken_arguments skip_arguments generator_origin argument_terms option_map] in *.
  rewrite <- skipn_skipn, correct. apply skipn_map.
Qed.

Local Definition shared_gen_C d es a args ones :=
  let n := total entry_size es in
  let m := total mor_size es in
  let K := n + m in
  ty_of (hom_of (shared_along d (entries (wk_sg K (Sg d es)))
    (wk_atom n K a) (weaken_arguments args K) (Some (vs m n)) (vs 0 m) (wks K ones) (var 0))).

Local Lemma shared_gen_C_unfiltered_eq d es a args ones :
  argument_weakenings_correct args ->
  shared_gen_C d es a args ones = gen_C self_pull d es a (argument_terms args) ones.
Proof.
  intro correct. unfold shared_gen_C, gen_C. cbn zeta. now rewrite shared_along_exact, correct.
Qed.

Local Lemma shared_gen_C_eq d es a args ones :
  argument_weakenings_correct args ->
  shared_gen_C d es a args (motive_identities a ones) =
    gen_C self_pull d es a (argument_terms args) (ones tt).
Proof.
  intro correct. rewrite <- gen_C_motive_identities. now apply shared_gen_C_unfiltered_eq.
Qed.

Local Definition identity_at d es a args ones x :=
  let sigma := argument_terms args in
  conb (ordinary_motive (eMor (Sg d es) sigma))
    (shared_gen_C d es a args (motive_identities a (fun _ => ones)))
    (term (shared_along d es a sigma None ones ones x)).

Local Lemma identity_at_eq d es a args ones x :
  argument_weakenings_correct args ->
  identity_at d es a args ones x = one_at self_pull d es a (argument_terms args) ones x.
Proof.
  intro correct. unfold identity_at, one_at, point_of.
  rewrite shared_gen_C_eq by exact correct.
  now rewrite shared_along_exact.
Qed.

Local Definition identity_component d es e j args ones :=
  let σ := argument_terms args in
  match e with
  | carrier | el _ _ => one_comp d es e j σ ones
  | _ =>
      let k := entry_size e - j in
      let prefix := cut e j es in
      let a := Atom (part_ty es e j) (part_sources es e j) in
      let earlier := skip_arguments k args in
      let x := nth (k - 1) σ (var 0) in
      identity_at d prefix a earlier ones x
  end.

Local Lemma identity_component_eq d es e j args ones :
  argument_weakenings_correct args ->
  identity_component d es e j args ones = one_comp d es e j (argument_terms args) ones.
Proof.
  intro correct. destruct e; cbn [identity_component one_comp].
  1,3: reflexivity.
  all: apply identity_at_eq; now apply skip_arguments_correct.
Qed.

Local Lemma fold_identity_components d es e args js ones :
  argument_weakenings_correct args ->
  fold_left (fun acc j => identity_component d es e j args acc :: acc) js ones =
  fold_left (fun acc j => one_comp d es e j (argument_terms args) acc :: acc) js ones.
Proof.
  intro correct. revert ones. induction js as [|j js IH]; intro ones; cbn [fold_left]; [reflexivity|].
  transitivity (fold_left (fun acc k => identity_component d es e k args acc :: acc) js
    (one_comp d es e j (argument_terms args) ones :: ones)).
  - exact (f_equal (fun t =>
      fold_left (fun acc k => identity_component d es e k args acc :: acc) js (t :: ones))
      (identity_component_eq d es e j args ones correct)).
  - apply IH.
Qed.

Local Definition identity_entry d e rest args earlier :=
  match e with
  | el _ _ =>
      let '(X, E, p) := el_at rest (argument_terms args) in
      let '(l, r) := compute_self_pull E X p in
      r :: l :: swap_one E X p :: id_ob E :: earlier
  | _ => fold_left (fun acc j => identity_component d rest e j args acc :: acc)
      (seq 0 (mor_size e)) earlier
  end.

Local Fixpoint shared_identities d es args :=
  match es with
  | [] => []
  | e :: rest =>
      identity_entry d e rest args
        (shared_identities d rest (skip_arguments (entry_size e) args))
  end.

Local Lemma shared_identities_eq d es args :
  argument_weakenings_correct args ->
  shared_identities d es args = one_mor d es (argument_terms args).
Proof.
  revert args. induction es as [|e rest IH]; intros args correct; [reflexivity|].
  cbn [shared_identities one_mor]. rewrite IH by now apply skip_arguments_correct.
  destruct e; cbn [identity_entry].
  all: try lazymatch goal with
    |- fold_left _ _ _ = fold_left _ _ _ => now apply fold_identity_components end.
  destruct (el_at rest (argument_terms args)) as [[X E] p] eqn:components.
  rewrite compute_self_pull_eq.
  cbn [mor_size seq fold_left one_comp]. rewrite components.
  now destruct (self_pull E X p).
Qed.

Local Definition contraction_identities d es σ := shared_identities d es (plain_arguments σ).

Local Lemma contraction_identities_eq d es σ :
  contraction_identities d es σ = one_mor d es σ.
Proof. apply shared_identities_eq, plain_arguments_correct. Qed.

Local Fixpoint skip_shared_identities d es args k :=
  match es with
  | [] => []
  | e :: rest =>
      let older := skip_arguments (entry_size e) args in
      if mor_size e <=? k then skip_shared_identities d rest older (k - mor_size e)
      else skipn k (identity_entry d e rest args (shared_identities d rest older))
  end.

Local Lemma skip_shared_identities_eq d es args k :
  argument_weakenings_correct args ->
  skip_shared_identities d es args k = skipn k (shared_identities d es args).
Proof.
  revert args k. induction es as [|e rest IH]; intros args k correct.
  - now destruct k.
  - cbn [skip_shared_identities shared_identities].
    destruct (mor_size e <=? k) eqn:older; [|reflexivity].
    rewrite IH by now apply skip_arguments_correct.
    change (skipn (k - mor_size e) (shared_identities d rest (skip_arguments (entry_size e) args)) =
      skipn k (shared_identities d (e :: rest) args)).
    rewrite !shared_identities_eq by now (assumption || apply skip_arguments_correct).
    cbn [one_mor skip_arguments argument_terms].
    clear IH.
    apply Nat.leb_le in older.
    set (push := fun xs j => one_comp d rest e j (argument_terms args) xs :: xs).
    assert (width : forall js acc, skipn (length js) (fold_left push js acc) = acc).
    { induction js as [|j js IH]; intro acc; [reflexivity|].
      change (skipn (1 + length js) (fold_left push js (push acc j)) = acc).
      now rewrite <- skipn_skipn, IH. }
    assert (split : k - mor_size e + mor_size e = k) by lia.
    rewrite <- split at 2.
    rewrite <- (skipn_skipn (k - mor_size e) (mor_size e)).
    pose proof (width (seq 0 (mor_size e))
      (one_mor d rest (skipn (entry_size e) (argument_terms args)))) as drop.
    rewrite length_seq in drop. now rewrite drop.
Qed.

Local Definition delayed_object_source d es σ (h : list suspended_term) t :=
  match source_comp_index es t with
  | Some j => ([sub (at_ σ) t], force_term (nth j h (delay_term (fun _ => var 0))))
  | None => object_source_map d es σ σ (map force_term h) t
  end.

Local Lemma delayed_object_source_eq d es σ h t :
  delayed_object_source d es σ h t = object_source_map d es σ σ (map force_term h) t.
Proof.
  unfold delayed_object_source, object_source_map.
  destruct (source_comp_index es t) as [j|]; [|reflexivity].
  rewrite <- (map_nth force_term h (delay_term (fun _ => var 0)) j).
  reflexivity.
Qed.

Local Definition delayed_source d es σ (ones : list suspended_term) s :=
  let plain t m :=
    let k := length es - m in
    let later := firstn k es in
    let a := total entry_size later in
    Some (delayed_object_source d (skipn k es) (skipn a σ)
      (skipn (total mor_size later) ones) (unwk a t)) in
  match s with
  | of_ty _ None | of_value _ None => None
  | of_ty t (Some m) => plain t m
  | of_value (structure _ _) (Some _) =>
      let h := map force_term ones in shared_source d es σ None h h s
  | of_value w (Some m) => plain (val_total w) m
  end.

Local Lemma delayed_source_eq d es σ ones s :
  delayed_source d es σ ones s =
  source_map self_pull d es σ σ (map force_term ones) (map force_term ones) s.
Proof.
  destruct s as [t [m|]|w [m|]]; try reflexivity.
  - cbn [delayed_source source_map]. now rewrite delayed_object_source_eq, skipn_map.
  - destruct w; cbn [delayed_source source_map]; try reflexivity;
      try now rewrite delayed_object_source_eq, skipn_map.
    now rewrite shared_source_exact.
  - now destruct w.
Qed.

Local Definition delayed_point d es a σ ones x :=
  term (whisk (map (delayed_source d es σ ones) (sources a)) None
    (Cel (view (substitute_with_origins σ (atom_ty a))) x)).

Local Lemma delayed_point_eq d es a σ ones x :
  delayed_point d es a σ ones x = point_of self_pull d es a σ (map force_term ones) x.
Proof.
  unfold delayed_point, point_of, along. rewrite substitute_with_origins_exact. f_equal. f_equal.
  apply map_ext, delayed_source_eq.
Qed.

Local Definition delayed_component d es e j args τ h ones :=
  let σ := argument_terms args in
  match e with
  | carrier | el _ _ => comp_ty d es e j σ τ h []
  | _ =>
      let k := entry_size e - j in
      let prefix := cut e j es in
      let a := Atom (part_ty es e j) (part_sources es e j) in
      let earlier := skip_arguments k args in
      let σ' := argument_terms earlier in let τ' := skipn k τ in
      let x := nth (k - 1) σ (var 0) in let y := nth (k - 1) τ (var 0) in
      let needed := motive_identities a (fun _ => map force_term ones) in
      let R := shared_along d prefix a σ' (Some τ') h needed y in
      let from := con (ordinary_motive (eMor (Sg d prefix) σ'))
        (shared_gen_C d prefix a earlier needed) (delayed_point d prefix a σ' ones x) (h ++ τ') in
      eqT (ty_of (hom_of R)) from (term R)
  end.

Local Lemma delayed_component_eq d es e j args τ h ones :
  argument_weakenings_correct args ->
  delayed_component d es e j args τ h ones =
    comp_ty d es e j (argument_terms args) τ h (map force_term ones).
Proof.
  intro correct. destruct e; cbn [delayed_component comp_ty comp_at carried].
  1,3: reflexivity.
  all: rewrite shared_along_exact, along_motive_identities, delayed_point_eq.
  all: rewrite shared_gen_C_eq by now apply skip_arguments_correct.
  all: cbn [argument_terms skip_arguments]; reflexivity.
Qed.

Local Fixpoint delayed_morphism_type d es i args τ h ones : ty :=
  match es with
  | [] => star
  | e :: rest =>
      let m := total mor_size rest in
      if m <=? i then
        let j := i - m in delayed_component d rest e j args τ h (skipn (mor_size e - j) ones)
      else delayed_morphism_type d rest i
        (skip_arguments (entry_size e) args) (skipn (entry_size e) τ) h (skipn (mor_size e) ones)
  end.

Local Lemma delayed_morphism_type_eq d es i args τ h ones :
  argument_weakenings_correct args ->
  delayed_morphism_type d es i args τ h ones =
    mor_ty d es i (argument_terms args) τ h (map force_term ones).
Proof.
  revert args τ ones. induction es as [|e rest IH]; intros args τ ones correct; [reflexivity|].
  cbn [delayed_morphism_type mor_ty].
  destruct (total mor_size rest <=? i); rewrite skipn_map.
  - now apply delayed_component_eq.
  - apply IH. now apply skip_arguments_correct.
Qed.

Local Definition delayed_morphism_row P σ τ ones n i :=
  delayed_morphism_type (dir_of P) (entries (wk_sg i P)) i (plain_arguments (wks i σ)) (wks i τ)
    (vs 0 i) (map (fun t => delay_term (fun _ => wk (i + n) t)) ones).

Local Definition delayed_morphism_context P σ τ ones n :=
  map (delayed_morphism_row P σ τ ones n) (rev (seq 0 (sg_mor P))).

Local Lemma delayed_morphism_context_eq P σ τ ones n :
  delayed_morphism_context P σ τ ones n = mor_ctx P σ τ (wks n ones).
Proof.
  unfold delayed_morphism_context, mor_ctx. apply map_ext. intro i. unfold delayed_morphism_row.
  destruct P as [d es].
  rewrite delayed_morphism_type_eq by apply plain_arguments_correct.
  cbn [argument_terms plain_arguments].
  unfold wks. rewrite !map_map. f_equal. apply map_ext.
  intro t. change (wk (i + n) t = wk i (wk n t)). symmetry. apply wk_add.
Qed.

Local Lemma wks_zero ts : wks 0 ts = ts.
Proof.
  unfold wks. induction ts as [|t ts IH]; [reflexivity|].
  cbn [map]. now rewrite wk_zero, IH.
Qed.

Local Lemma wk_sg_add a b P : wk_sg a (wk_sg b P) = wk_sg (a + b) P.
Proof.
  pose proof (wk_add a b (gen P 0)) as same.
  change (gen (wk_sg a (wk_sg b P)) 0 = gen (wk_sg (a + b) P) 0) in same.
  now injection same.
Qed.

Local Lemma wks_add a b args : wks a (wks b args) = wks (a + b) args.
Proof. unfold wks. rewrite map_map. apply map_ext, wk_add. Qed.

Local Lemma wk_sg_dir n P : dir_of (wk_sg n P) = dir_of P.
Proof. now destruct P. Qed.

Local Lemma rebuilt_identities_eq n P σ :
  (exists m bz, all_entries m [] [] bz (entries P)) -> length σ = sg_size P ->
  contraction_identities (dir_of P) (entries (wk_sg n P)) (wks n σ) =
  wks n (contraction_identities (dir_of P) (entries P) σ).
Proof.
  intros (m & bz & placed) width.
  rewrite !contraction_identities_eq.
  destruct P as [d es].
  change (length σ = total entry_size es) in width.
  change (one_mor d (entries (wk_sg n (Sg d es))) (wks n σ) = wks n (one_mor d es σ)).
  rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction, !wks_as_sub.
  symmetry.
  apply (one_mor_placed_substitution _ m d es σ (bz := bz)); try assumption.
  now apply (placed_signature_cut_atoms_substitution _ d m [] [] bz).
Qed.

(* Source maps contain references to the earlier identities. Construct
   them at the required depth so those references remain shared. *)
Definition suspended_identities := @SharedOperationSymbols.suspended (list tm).
Local Definition delay_identities := @SharedOperationSymbols.delay (list tm).
Local Definition force_identities := @SharedOperationSymbols.force (list tm).

Local Fixpoint indexed_identities d es args : suspended_identities * (nat -> list tm) :=
  match es with
  | [] => (delay_identities (fun _ => []), fun _ => [])
  | e :: rest =>
      let '(earlier, find) := indexed_identities d rest (skip_arguments (entry_size e) args) in
      let here := delay_identities (fun _ => identity_entry d e rest args (force_identities earlier)) in
      (here, fun k => if mor_size e <=? k then find (k - mor_size e)
                      else skipn k (force_identities here))
  end.

Local Lemma indexed_identities_exact d es args :
  force_identities (fst (indexed_identities d es args)) = shared_identities d es args /\
  forall k, snd (indexed_identities d es args) k = skip_shared_identities d es args k.
Proof.
  revert args. induction es as [|e rest IH]; intro args; [now split|].
  cbn [indexed_identities skip_shared_identities shared_identities].
  specialize (IH (skip_arguments (entry_size e) args)).
  destruct (indexed_identities d rest (skip_arguments (entry_size e) args)) as [earlier find].
  cbn [fst snd force_identities] in IH |- *.
  destruct IH as [full selected]. split; [now rewrite full|].
  intro k. destruct (mor_size e <=? k); [apply selected|now rewrite full].
Qed.

Local Definition rebuilt_morphism_rows P σ τ n :=
  let generic_source := leqb eqtm σ (gens P) in
  let generic_target := (n =? 0) && leqb eqtm τ (gens P) in
  fun i =>
    let scoped := wk_sg (i + n) P in
    let source := if generic_source then generator_arguments scoped else plain_arguments (wks (i + n) σ) in
    let target := if generic_target then gens scoped else wks i τ in
    let identities := delay_identities
      (fun _ => shared_identities (dir_of P) (entries scoped) source) in
    delayed_morphism_type (dir_of P) (entries scoped) i source target (vs 0 i)
      (map (fun j => delay_term (fun _ => nth j (force_identities identities) (var 0)))
        (seq 0 (sg_mor P))).

Local Definition rebuilt_morphism_context P σ τ n :=
  map (rebuilt_morphism_rows P σ τ n) (rev (seq 0 (sg_mor P))).

Local Lemma enumerate_identities ts :
  map (fun i => nth i ts (var 0)) (seq 0 (length ts)) = ts.
Proof.
  apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite length_map, length_seq.
  - intros i bound. rewrite length_map, length_seq in bound.
    rewrite (@nth_indep tm _ i (var 0) (nth 0 ts (var 0))) by
      now rewrite length_map, length_seq.
    now rewrite (map_nth (fun j => nth j ts (var 0)) _ 0), seq_nth by exact bound.
Qed.

Local Lemma rebuilt_morphism_context_eq P σ τ n :
  (exists m bz, all_entries m [] [] bz (entries P)) -> length σ = sg_size P ->
  rebuilt_morphism_context P σ τ n =
    delayed_morphism_context (wk_sg n P) (wks n σ) τ
      (contraction_identities (dir_of P) (entries P) σ) n.
Proof.
  intros placed width.
  unfold rebuilt_morphism_context, delayed_morphism_context.
  rewrite RuleWidths.wk_signature_mor_length.
  assert (source : forall i,
    argument_terms
      (if leqb eqtm σ (gens P) then generator_arguments (wk_sg (i + n) P) else plain_arguments (wks (i + n) σ)) =
    wks (i + n) σ).
  { intro i. destruct (leqb eqtm σ (gens P)) eqn:same; [|reflexivity].
    apply (Logic.proj1 (leqb_eq _ eqtm_eq _ _)) in same as ->. symmetry. apply wks_gens. }
  assert (shifts : forall i,
    argument_weakenings_correct
      (if leqb eqtm σ (gens P) then generator_arguments (wk_sg (i + n) P) else plain_arguments (wks (i + n) σ))).
  { intro i. destruct (leqb eqtm σ (gens P)); [apply generator_arguments_correct|apply plain_arguments_correct]. }
  assert (target : forall i,
    (if (n =? 0) && leqb eqtm τ (gens P) then gens (wk_sg (i + n) P) else wks i τ) =
    wks i τ).
  { intro i. destruct (n =? 0) eqn:zero; [|reflexivity].
    apply Nat.eqb_eq in zero as ->. cbn [andb]. rewrite Nat.add_0_r.
    destruct (leqb eqtm τ (gens P)) eqn:same; [|reflexivity].
    apply (Logic.proj1 (leqb_eq _ eqtm_eq _ _)) in same as ->. symmetry. apply wks_gens. }
  apply map_ext. intro i. unfold rebuilt_morphism_rows, delayed_morphism_row.
  rewrite target, !delayed_morphism_type_eq by first [apply shifts | apply plain_arguments_correct].
  rewrite shared_identities_eq by apply shifts.
  rewrite !source. cbn [argument_terms plain_arguments].
  rewrite wk_sg_add, wks_add, wk_sg_dir.
  f_equal. rewrite !map_map.
  rewrite <- contraction_identities_eq.
  set (identities := contraction_identities (dir_of P) (entries (wk_sg (i + n) P)) (wks (i + n) σ)).
  change (map (fun j => nth j identities (var 0)) (seq 0 (sg_mor P)) =
    wks (i + n) (contraction_identities (dir_of P) (entries P) σ)).
  replace (sg_mor P) with (length identities).
  - rewrite enumerate_identities. apply rebuilt_identities_eq; assumption.
  - unfold identities. rewrite contraction_identities_eq, one_mor_length.
    exact (RuleWidths.wk_signature_mor_length (i + n) P).
Qed.

Local Lemma wk_sg_zero P : wk_sg 0 P = P.
Proof.
  pose proof (wk_zero (gen P 0)) as same.
  change (gen (wk_sg 0 P) 0 = gen P 0) in same. now injection same.
Qed.

Local Definition computed_lift_context P σ τ :=
  if first_or_last_depth_b P then rebuilt_morphism_context P σ τ 0
  else delayed_morphism_context P σ τ
    (contraction_identities (dir_of P) (entries P) σ) 0.

Local Lemma computed_lift_context_eq P σ τ :
  length σ = sg_size P ->
  computed_lift_context P σ τ = mor_ctx P σ τ (one_mor (dir_of P) (entries P) σ).
Proof.
  intro width. unfold computed_lift_context.
  destruct (first_or_last_depth_b P) eqn:checked.
  - apply first_or_last_depth_b_spec in checked.
    destruct (first_or_last_entries _ checked) as [bz placed].
    rewrite rebuilt_morphism_context_eq by (assumption || now exists (mode_of P), bz).
    rewrite wk_sg_zero, wks_zero.
    now rewrite delayed_morphism_context_eq, wks_zero, contraction_identities_eq.
  - now rewrite delayed_morphism_context_eq, wks_zero, contraction_identities_eq.
Qed.

Local Definition morphism_row_at P row i :=
  match nth_error (rev (seq 0 (sg_mor P))) i with
  | Some component => row component
  | None => star
  end.

Local Lemma morphism_row_at_eq P row i :
  morphism_row_at P row i = nth i (map row (rev (seq 0 (sg_mor P)))) star.
Proof.
  unfold morphism_row_at. destruct nth_error as [component|] eqn:found.
  - symmetry. eapply nth_error_nth. now rewrite nth_error_map, found.
  - symmetry. apply nth_error_nth_None. now rewrite nth_error_map, found.
Qed.

Local Definition computed_lift_row P σ τ :=
  if first_or_last_depth_b P then morphism_row_at P (rebuilt_morphism_rows P σ τ 0)
  else morphism_row_at P
    (delayed_morphism_row P σ τ (contraction_identities (dir_of P) (entries P) σ) 0).

Local Lemma computed_lift_row_eq P σ τ i :
  computed_lift_row P σ τ i = nth i (computed_lift_context P σ τ) star.
Proof.
  unfold computed_lift_row, computed_lift_context, rebuilt_morphism_context, delayed_morphism_context.
  destruct (first_or_last_depth_b P); apply morphism_row_at_eq.
Qed.

Local Definition lift_point_suffix P s i :=
  map (lft P s) (skipn i (rev (seq 0 (sg_mor P)))).

Local Definition mor_point_suffix P s :=
  let width := sg_mor P in
  let find := snd (indexed_identities (dir_of P) (entries P) (plain_arguments s)) in
  fun i => if i <? width then find i ++ s else skipn (i - width) s.

Local Lemma mor_point_suffix_eq P s i :
  mor_point_suffix P s i = skipn i (contraction_identities (dir_of P) (entries P) s ++ s).
Proof.
  assert (width : length (contraction_identities (dir_of P) (entries P) s) = sg_mor P).
  { unfold sg_mor. now rewrite contraction_identities_eq, one_mor_length. }
  unfold mor_point_suffix. rewrite skipn_app, width.
  destruct (i <? sg_mor P) eqn:inside.
  - apply Nat.ltb_lt in inside.
    replace (i - sg_mor P) with 0 by lia. cbn [skipn].
    unfold contraction_identities.
    destruct (indexed_identities_exact (dir_of P) (entries P) (plain_arguments s)) as [_ selected].
    rewrite selected.
    now rewrite skip_shared_identities_eq by apply plain_arguments_correct.
  - apply Nat.ltb_ge in inside. rewrite (@skipn_all2 _ i (contraction_identities (dir_of P) (entries P) s)) by now rewrite width. reflexivity.
Qed.

Local Definition compute_contraction_with {A}
    (package : list judgment -> (unit -> nat) -> (unit -> list ty) -> (unit -> list tm) ->
      (unit -> nat -> ty) -> (unit -> nat -> list tm) -> (list ty -> ty -> judgment) -> A) Γ E :=
  match E with
  | eLift P s =>
      let Δ := sg_ctx (entries P) in
      let d := dir_of P in
      let u := gens P in
      let '(σ, τ) := match d with First => (u, s) | Last => (s, u) end in
      option_map (fun ps =>
        package (j_side (s_signature P) :: (j_ctx (Δ ++ Γ) :: entry_premises Γ (entries P)) ++ ps)
          (fun _ => sg_mor P) (fun _ => computed_lift_context P σ τ) (fun _ => lifts P s (sg_mor P))
          (fun _ => computed_lift_row P σ τ) (fun _ => lift_point_suffix P s)
          (fun _ C => j_side (s_maps C))) (shared_subst_ok Γ s Δ)
  | eMor P s =>
      let Δ := sg_ctx (entries P) in
      option_map (fun ps =>
        let n := sg_size P in
        let ones := delay_identities (fun _ => contraction_identities (dir_of P) (entries P) s) in
        let types _ :=
          if any_signature_depth_b P then rebuilt_morphism_context P s (vs 0 n) n
          else delayed_morphism_context (wk_sg n P) (wks n s) (vs 0 n) (force_identities ones) n in
        package (j_side (s_any P) :: (j_ctx (Δ ++ Γ) :: entry_premises Γ (entries P)) ++ ps)
          (fun _ => sg_mor P + length Δ) (fun _ => types tt ++ Δ) (fun _ => force_identities ones ++ s)
          (fun _ =>
            let select :=
              if any_signature_depth_b P then morphism_row_at P (rebuilt_morphism_rows P s (vs 0 n) n)
              else morphism_row_at P
                (delayed_morphism_row (wk_sg n P) (wks n s) (vs 0 n)
                  (force_identities ones) n) in
            let width := sg_mor P in
            fun i => if i <? width then select i else nth (i - width) Δ star)
          (fun _ => mor_point_suffix P s) (fun E C => j_natural (E ++ Γ) P C no_families)) (shared_subst_ok Γ s Δ)
  | _ => option_map (fun K =>
      package (premises K) (fun _ => length (telescope K)) (fun _ => telescope K) (fun _ => point_ K)
        (fun _ i => nth i (telescope K) star) (fun _ i => skipn i (point_ K))
        (fun _ => condition K)) (contracts_to Γ E)
  end.

Definition compute_contraction Γ E :=
  compute_contraction_with (fun ps _ types point _ _ condition =>
    let telescope := types tt in Contraction ps telescope (point tt) (condition telescope)) Γ E.

Definition suspended_telescope := @SharedOperationSymbols.suspended (list ty).
Local Definition delay_telescope := @SharedOperationSymbols.delay (list ty).
Definition force_telescope := @SharedOperationSymbols.force (list ty).

Local Definition delay_row_selection := @SharedOperationSymbols.delay (nat -> ty).
Local Definition force_row_selection := @SharedOperationSymbols.force (nat -> ty).

Local Definition prepared_rows Γ E :=
  compute_contraction_with (fun ps width types _ row suffix _ =>
    let select := delay_row_selection row in
    (ps, width tt, delay_telescope types, (fun i => force_row_selection select i), suffix tt)) Γ E.

Local Definition delay_row := @SharedOperationSymbols.delay (ty).
Local Definition force_row := @SharedOperationSymbols.force (ty).

Definition prepare_contraction Γ E :=
  option_map (fun '(ps, width, _, row, suffix) =>
    let cells := map (fun i => delay_row (fun _ => row i)) (seq 0 width) in
    (ps, width, delay_telescope (fun _ => map force_row cells),
      (fun i => force_row (nth i cells (delay_row (fun _ => star)))), suffix))
    (prepared_rows Γ E).

Local Lemma delayed_morphism_context_width P σ τ ones n :
  length (delayed_morphism_context P σ τ ones n) = sg_mor P.
Proof. unfold delayed_morphism_context. now rewrite length_map, length_rev, length_seq. Qed.

Local Lemma rebuilt_morphism_context_width P σ τ n :
  length (rebuilt_morphism_context P σ τ n) = sg_mor P.
Proof. unfold rebuilt_morphism_context. now rewrite length_map, length_rev, length_seq. Qed.

Local Lemma computed_lift_context_width P σ τ :
  length (computed_lift_context P σ τ) = sg_mor P.
Proof.
  unfold computed_lift_context. destruct (first_or_last_depth_b P).
  - apply rebuilt_morphism_context_width.
  - apply delayed_morphism_context_width.
Qed.

Definition prepared_rows_spec prepared computed : Prop :=
  match prepared, computed with
  | Some (ps, width, types, row, suffix), Some K =>
      ps = premises K /\ width = length (telescope K) /\
      types = delay_telescope (fun _ => telescope K) /\
      (forall i, row i = nth i (telescope K) star /\ suffix i = skipn i (point_ K))
  | None, None => True
  | _, _ => False
  end.

Local Lemma prepared_rows_exact Γ E : prepared_rows_spec (prepared_rows Γ E) (compute_contraction Γ E).
Proof.
  unfold prepared_rows_spec.
  destruct E as [|P s|P s| | ];
    cbn [prepared_rows compute_contraction compute_contraction_with];
    try solve [now destruct contracts_to as [[ps types point condition]|]].
  - destruct (dir_of P); destruct (shared_subst_ok Γ s (sg_ctx (entries P)));
      cbn [option_map premises telescope point_]; try exact I.
    all: rewrite computed_lift_context_width; repeat (split; [reflexivity|]); intro i; split.
    all: first [apply computed_lift_row_eq | unfold lift_point_suffix, lifts; now rewrite skipn_map].
  - destruct (shared_subst_ok Γ s (sg_ctx (entries P)));
      cbn [option_map premises telescope point_]; [|exact I].
    set (Δ := sg_ctx (entries P)).
    set (n := sg_size P).
    set (ones := contraction_identities (dir_of P) (entries P) s).
    assert (shift_width : sg_mor (wk_sg n P) = sg_mor P)
      by apply RuleWidths.wk_signature_mor_length.
    destruct (any_signature_depth_b P) eqn:placement.
    + rewrite length_app, rebuilt_morphism_context_width.
      repeat (split; [reflexivity|]). intro i. split; [cbn [force_row_selection delay_row_selection SharedOperationSymbols.force SharedOperationSymbols.delay]|apply mor_point_suffix_eq].
      destruct (i <? sg_mor P) eqn:inside.
      * rewrite app_nth1 by (rewrite rebuilt_morphism_context_width; now apply Nat.ltb_lt).
        apply morphism_row_at_eq.
      * rewrite app_nth2 by (rewrite rebuilt_morphism_context_width; now apply Nat.ltb_ge).
        now rewrite rebuilt_morphism_context_width.
    + rewrite length_app, delayed_morphism_context_width, shift_width.
      repeat (split; [reflexivity|]). intro i. split; [cbn [force_row_selection delay_row_selection SharedOperationSymbols.force SharedOperationSymbols.delay]|apply mor_point_suffix_eq].
      destruct (i <? sg_mor P) eqn:inside.
      * rewrite app_nth1 by (rewrite delayed_morphism_context_width, shift_width; now apply Nat.ltb_lt).
        unfold morphism_row_at, delayed_morphism_context. rewrite shift_width.
        unfold force_identities. change (match nth_error (rev (seq 0 (sg_mor P))) i with
          | Some component => delayed_morphism_row (wk_sg n P) (wks n s) (vs 0 n) ones n component
          | None => star
          end = nth i (map (delayed_morphism_row (wk_sg n P) (wks n s) (vs 0 n) ones n)
            (rev (seq 0 (sg_mor P)))) star).
        rewrite <- shift_width. apply morphism_row_at_eq.
      * rewrite app_nth2 by (rewrite delayed_morphism_context_width, shift_width; now apply Nat.ltb_ge).
        now rewrite delayed_morphism_context_width, shift_width.
Qed.

Definition prepared_contraction_spec Γ E : Prop :=
  prepared_rows_spec (prepare_contraction Γ E) (compute_contraction Γ E).

Lemma prepare_contraction_exact Γ E : prepared_contraction_spec Γ E.
Proof.
  pose proof (prepared_rows_exact Γ E) as exact_rows.
  unfold prepared_contraction_spec, prepare_contraction, prepared_rows_spec in *.
  destruct (prepared_rows Γ E) as [[[[[ps width] types] row] suffix]|],
    (compute_contraction Γ E) as [K|]; try contradiction; [|exact I].
  cbn [option_map]. destruct exact_rows as [-> [-> [_ exact_row]]].
  assert (same : map row (seq 0 (length (telescope K))) = telescope K).
  { apply nth_ext with (d := star) (d' := star).
    - now rewrite length_map, length_seq.
    - intros i inside. rewrite length_map, length_seq in inside.
      assert (found : nth_error (seq 0 (length (telescope K))) i = Some i).
      { rewrite nth_error_nth' with (d := 0) by now rewrite length_seq.
        now rewrite seq_nth. }
      erewrite nth_error_nth by now rewrite nth_error_map, found.
      apply exact_row. }
  split; [reflexivity|]. split; [reflexivity|]. split.
  - rewrite map_map.
    change (delay_telescope (fun _ => map row (seq 0 (length (telescope K)))) =
      delay_telescope (fun _ => telescope K)). now rewrite same.
  - intro i. split; [|apply exact_row].
    rewrite <- (map_nth force_row).
    change (nth i (map force_row
      (map (fun j => delay_row (fun _ => row j)) (seq 0 (length (telescope K))))) star
      = nth i (telescope K) star).
    rewrite map_map. change (nth i (map row (seq 0 (length (telescope K)))) star = nth i (telescope K) star).
    now rewrite same.
Qed.

Lemma compute_contraction_eq Γ E : compute_contraction Γ E = contracts_to Γ E.
Proof.
  destruct E as [|P args|P args| | ];
    try solve [cbn [compute_contraction compute_contraction_with]; now destruct contracts_to as [[ps types point condition]|]].
  - cbn [compute_contraction compute_contraction_with contracts_to sg_ok]. rewrite shared_subst_ok_eq.
    destruct (subst_ok Γ args (sg_ctx (entries P))) as [ps|] eqn:checked;
      destruct (dir_of P) eqn:direction; cbn [option_map]; try reflexivity.
    + rewrite (computed_lift_context_eq P (gens P) args (LiftRenaming.gens_length P)).
      now rewrite direction.
    + apply subst_ok_length in checked. rewrite sg_ctx_length in checked.
      rewrite (computed_lift_context_eq P args (gens P) checked).
      now rewrite direction.
  - cbn [compute_contraction compute_contraction_with contracts_to sg_ok]. rewrite shared_subst_ok_eq.
    destruct (subst_ok Γ args (sg_ctx (entries P))) as [ps|] eqn:checked; [|reflexivity].
    cbn [option_map force_identities]. apply subst_ok_length in checked. rewrite sg_ctx_length in checked.
    destruct (any_signature_depth_b P) eqn:placement.
    + apply any_signature_depth_b_spec in placement.
      destruct (any_signature_entries _ placement) as [bz placed].
      rewrite rebuilt_morphism_context_eq by (exact checked || now exists AnySignature, bz).
      now rewrite delayed_morphism_context_eq, contraction_identities_eq.
    + now rewrite delayed_morphism_context_eq, contraction_identities_eq.
Qed.


Local Definition source_views d es sigma tau h ones s :=
  match s with
  | of_value (structure Z P) (Some m) =>
      let identities := raw_list ones in
      let finish := prepare_recorded_structure_view d es sigma identities m Z P in
      (finish (Some tau) h, finish None ones)
  | _ => (shared_source d es sigma (Some tau) (raw_list h) [] s,
          shared_source d es sigma None (raw_list ones) [] s)
  end.

Local Lemma source_views_exact d es sigma tau h ones s :
  source_views d es sigma tau h ones s =
    (source_map self_pull d es sigma tau (raw_list h) (raw_list ones) s,
     source_map self_pull d es sigma sigma (raw_list ones) (raw_list ones) s).
Proof.
  destruct s as [t m|w m]; [destruct m|destruct w, m];
    cbn [source_views];
    try (rewrite !shared_source_exact; reflexivity).
  now rewrite !prepare_recorded_structure_view_exact.
Qed.

Local Definition paired_along_point d es a sigma tau h ones x y :=
  let plugs := map (source_views d es sigma tau h ones) (sources a) in
  (whisk (map fst plugs) None (Cel (view (substitute_with_origins tau (atom_ty a))) y),
   term (whisk (map snd plugs) None (Cel (view (substitute_with_origins sigma (atom_ty a))) x))).

Local Lemma paired_along_point_eq d es a sigma tau h ones x y :
  paired_along_point d es a sigma tau h ones x y =
    (along self_pull d es a sigma tau (raw_list h) (raw_list ones) y,
     point_of self_pull d es a sigma (raw_list ones) x).
Proof.
  unfold paired_along_point, point_of, along.
  rewrite !substitute_with_origins_exact, !map_map.
  f_equal.
  - f_equal. apply map_ext. intro s. now rewrite source_views_exact.
  - f_equal. f_equal. apply map_ext. intro s. now rewrite source_views_exact.
Qed.

Local Definition shared_gen_C_view d es a args ones :=
  let n := total entry_size es in
  let m := total mor_size es in
  let K := n + m in
  ty_of (hom_of (shared_along d (entries (wk_sg K (Sg d es)))
    (wk_atom n K a) (weaken_arguments args K) (Some (vs m n)) (vs 0 m)
    (motive_identities a (fun _ => list_at_depth ones K)) (var 0))).

Local Lemma shared_gen_C_view_exact d es a args ones :
  argument_weakenings_correct args ->
  shared_gen_C_view d es a args ones = gen_C self_pull d es a (argument_terms args) (raw_list ones).
Proof.
  intro correct. unfold shared_gen_C_view. rewrite list_at_depth_exact.
  replace (motive_identities a (fun _ => map (wk (total entry_size es + total mor_size es)) (raw_list ones)))
    with (wks (total entry_size es + total mor_size es) (motive_identities a (fun _ => raw_list ones))).
  - exact (shared_gen_C_eq d es a args (fun _ => raw_list ones) correct).
  - unfold motive_identities, wks. now destruct (existsb uses_identity (sources a)).
Qed.

Local Definition lift_component_from_views d es e j args tau h ones :=
  let sigma := argument_terms args in
  match e with
  | carrier | el _ _ => comp_ty d es e j sigma tau (raw_list h) []
  | _ =>
      let k := entry_size e - j in
      let prefix := cut e j es in
      let a := Atom (part_ty es e j) (part_sources es e j) in
      let earlier := skip_arguments k args in
      let sigma' := argument_terms earlier in let tau' := skipn k tau in
      let x := nth (k - 1) sigma (var 0) in let y := nth (k - 1) tau (var 0) in
      let '(R, point) := paired_along_point d prefix a sigma' tau' h ones x y in
      let from := con (ordinary_motive (eMor (Sg d prefix) sigma'))
        (shared_gen_C_view d prefix a earlier ones) point (raw_list h ++ tau') in
      eqT (ty_of (hom_of R)) from (term R)
  end.

Local Lemma lift_component_from_views_exact d es e j args tau h ones :
  argument_weakenings_correct args ->
  lift_component_from_views d es e j args tau h ones =
    comp_ty d es e j (argument_terms args) tau (raw_list h) (raw_list ones).
Proof.
  intro correct. destruct e; cbn [lift_component_from_views comp_ty comp_at carried].
  1,3: reflexivity.
  all: rewrite paired_along_point_eq; cbn zeta.
  all: rewrite shared_gen_C_view_exact by now apply skip_arguments_correct.
  all: cbn [argument_terms skip_arguments]; reflexivity.
Qed.

Local Definition point_source_view d es sigma ones source :=
  match source with
  | of_value (structure Z P) (Some m) =>
      prepare_recorded_structure_view d es sigma (raw_list ones) m Z P None ones
  | _ => shared_source d es sigma None (raw_list ones) [] source
  end.

Local Lemma point_source_view_exact d es sigma ones source :
  point_source_view d es sigma ones source =
    source_map self_pull d es sigma sigma (raw_list ones) (raw_list ones) source.
Proof.
  destruct source as [t m|[X f Y F|Y F|Z P] [m|]];
    cbn [point_source_view]; try (rewrite shared_source_exact; reflexivity).
  apply prepare_recorded_structure_view_exact.
Qed.

Local Definition identity_component_from_view d es e j sigma ones :=
  match e with
  | carrier | el _ _ => one_comp d es e j sigma (raw_list ones)
  | _ =>
      let k := entry_size e - j in
      let prefix := cut e j es in
      let a := Atom (part_ty es e j) (part_sources es e j) in
      let earlier := skipn k sigma in
      let x := nth (k - 1) sigma (var 0) in
      let point := term (whisk (map (point_source_view d prefix earlier ones) (sources a)) None
        (Cel (view (substitute_with_origins earlier (atom_ty a))) x)) in
      conb (ordinary_motive (eMor (Sg d prefix) earlier))
        (shared_gen_C_view d prefix a (plain_arguments earlier) ones) point
  end.

Local Lemma identity_component_from_view_exact d es e j sigma ones :
  identity_component_from_view d es e j sigma ones =
    identity_component d es e j (plain_arguments sigma) (raw_list ones).
Proof.
  rewrite (identity_component_eq _ _ _ _ _ _ (plain_arguments_correct sigma)).
  destruct e; cbn [identity_component_from_view one_comp one_at]; try reflexivity.
  all: rewrite shared_gen_C_view_exact by apply plain_arguments_correct.
  all: cbn [plain_arguments argument_terms]; rewrite substitute_with_origins_exact.
  all: unfold one_at, point_of, along; f_equal; f_equal; f_equal.
  all: apply map_ext; intro src; apply point_source_view_exact.
Qed.

Local Definition preceding_identities d es e j σ :=
  fold_left (fun acc k => identity_component d es e k (plain_arguments σ) acc :: acc)
    (seq 0 (Nat.min j (mor_size e)))
    (contraction_identities d es (skipn (entry_size e) σ)).

Local Lemma preceding_identities_eq d es e j σ :
  preceding_identities d es e j σ =
  skipn (mor_size e - j) (one_mor d (e :: es) σ).
Proof.
  unfold preceding_identities. rewrite contraction_identities_eq, fold_identity_components by apply plain_arguments_correct.
  set (used := Nat.min j (mor_size e)).
  set (unused := mor_size e - j).
  assert (used + unused = mor_size e) as split_width by (unfold used, unused; lia).
  cbn [one_mor].
  rewrite <- split_width.
  rewrite seq_app, fold_left_app.
  symmetry. rewrite <- (length_seq unused (0 + used)) at 1.
  apply skipn_fold_cons.
Qed.

Local Definition shifted_entry_for_tail depth es e :=
  tr_entry (nat -> nat) (fun f n => var (f n)) up_ren
    (wk_in (total entry_size es) depth) e.

Local Definition preceding_at_depth d es e j sigma depth :=
  match entries (wk_sg depth (Sg d (e :: es))) with
  | [] => []
  | shifted_e :: shifted_es => preceding_identities d shifted_es shifted_e j (list_at_depth sigma depth)
  end.

Local Lemma preceding_at_depth_exact d es e j sigma depth :
  (exists m bz, all_entries m [] [] bz (e :: es)) ->
  length (raw_list sigma) = total entry_size (e :: es) ->
  preceding_at_depth d es e j sigma depth =
    wks depth (preceding_identities d es e j (raw_list sigma)).
Proof.
  intros placed width.
  pose proof (rebuilt_identities_eq depth (Sg d (e :: es)) (raw_list sigma) placed width) as rebuilt.
  rewrite !contraction_identities_eq in rebuilt.
  change (preceding_identities d (entries (wk_sg depth (Sg d es)))
      (shifted_entry_for_tail depth es e) j (list_at_depth sigma depth) =
    wks depth (preceding_identities d es e j (raw_list sigma))).
  rewrite list_at_depth_exact. fold (wks depth (raw_list sigma)).
  rewrite !preceding_identities_eq.
  replace (mor_size (shifted_entry_for_tail depth es e)) with (mor_size e)
    by (destruct e; reflexivity).
  change (skipn (mor_size e - j) (one_mor d (entries (wk_sg depth (Sg d (e :: es)))) (wks depth (raw_list sigma))) =
    wks depth (skipn (mor_size e - j) (one_mor d (e :: es) (raw_list sigma)))).
  change (one_mor d (entries (wk_sg depth (Sg d (e :: es)))) (wks depth (raw_list sigma)) =
    wks depth (one_mor d (e :: es) (raw_list sigma))) in rebuilt.
  rewrite rebuilt. unfold wks. now rewrite skipn_map.
Qed.

Local Definition prefix_placement es :=
  {b : bool | b = true -> exists m bz, all_entries m [] [] bz es}.

Local Definition placement_for P : prefix_placement (entries P).
Proof.
  exists (first_or_last_depth_b P). intro checked.
  apply first_or_last_depth_b_spec in checked.
  destruct (first_or_last_entries P checked) as [bz placed].
  now exists (mode_of P), bz.
Defined.

Local Definition placement_tail e es (placed : prefix_placement (e :: es)) : prefix_placement es.
Proof.
  refine (exist _ (proj1_sig placed) _). intro yes.
  destruct (proj2_sig placed yes) as (m & bz & all).
  exists m, bz. now inversion all.
Defined.

Local Lemma preceding_identities_step d es e k sigma :
  S k <= mor_size e ->
  preceding_identities d es e (S k) sigma =
    identity_component d es e k (plain_arguments sigma) (preceding_identities d es e k sigma) ::
    preceding_identities d es e k sigma.
Proof.
  intro bound. unfold preceding_identities. rewrite !Nat.min_l by lia.
  replace (S k) with (k + 1) by lia. rewrite seq_app, fold_left_app.
  cbn [seq fold_left]. now rewrite Nat.add_0_l.
Qed.

Local Definition cache_identity_depth (build : nat -> list tm) : nat -> list tm :=
  let depths := tabulate (fun depth => delay_identities (fun _ => build depth)) 0 in
  fun depth => force_identities (Streams.Str_nth depth depths).

Local Lemma cache_identity_depth_exact build depth :
  cache_identity_depth build depth = build depth.
Proof.
  unfold cache_identity_depth. rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_0_r.
  reflexivity.
Qed.

Local Definition preceding_family d es e (sigma : certified_list) k
    (placed : exists m bz, all_entries m [] [] bz (e :: es))
    (width : length (raw_list sigma) = total entry_size (e :: es))
    (bound : k <= mor_size e) :
    {build : nat -> list tm |
      forall depth, build depth = preceding_at_depth d es e k sigma depth}.
Proof.
  revert bound. induction k as [|k IH]; intro bound.
  - refine (exist _ (cache_identity_depth (preceding_at_depth d es e 0 sigma)) _).
    apply cache_identity_depth_exact.
  - destruct (IH ltac:(lia)) as [prior prior_exact].
    assert (earlier_view : forall depth, {ones : certified_list | raw_list ones = prior depth}).
    { intro depth.
      refine (exist _ (exist _ (ArgumentListView (prior depth) (fun extra => prior (extra + depth))) _) eq_refl).
      intro extra. cbn [terms_at_depth terms_of_view].
      rewrite !prior_exact, !preceding_at_depth_exact by assumption.
      unfold wks. rewrite map_map. apply map_ext. intros. symmetry. apply wk_add. }
    pose (next depth :=
      let earlier := proj1_sig (earlier_view depth) in
      match entries (wk_sg depth (Sg d (e :: es))) with
      | [] => []
      | shifted_e :: shifted_es =>
          identity_component_from_view d shifted_es shifted_e k (list_at_depth sigma depth) earlier ::
          raw_list earlier
      end).
    refine (exist _ (cache_identity_depth next) _). intro depth.
    rewrite cache_identity_depth_exact. unfold next, preceding_at_depth.
    change (identity_component_from_view d (entries (wk_sg depth (Sg d es)))
      (shifted_entry_for_tail depth es e) k (list_at_depth sigma depth) (proj1_sig (earlier_view depth)) ::
      raw_list (proj1_sig (earlier_view depth)) =
      preceding_identities d (entries (wk_sg depth (Sg d es)))
        (shifted_entry_for_tail depth es e) (S k) (list_at_depth sigma depth)).
    rewrite identity_component_from_view_exact, (proj2_sig (earlier_view depth)), prior_exact.
    rewrite preceding_identities_step.
    + reflexivity.
    + now replace (mor_size (shifted_entry_for_tail depth es e)) with (mor_size e)
        by (destruct e; reflexivity).
Defined.

Local Lemma preceding_identities_min d es e j sigma :
  preceding_identities d es e (Nat.min j (mor_size e)) sigma = preceding_identities d es e j sigma.
Proof. unfold preceding_identities. rewrite Nat.min_l at 1 by lia. reflexivity. Qed.

Local Definition preceding_view_cert d es e j sigma (placed : prefix_placement (e :: es)) :
  {ones : certified_list | raw_list ones = preceding_identities d es e j sigma}.
Proof.
  destruct (proj1_sig placed && (length sigma =? total entry_size (e :: es))) eqn:checked.
  - apply Bool.andb_true_iff in checked as [place width]. apply Nat.eqb_eq in width.
    pose (prior := preceding_family d es e (prepare_terms sigma) (Nat.min j (mor_size e))
      (proj2_sig placed place) width (Nat.le_min_r _ _)).
    pose (build := proj1_sig prior).
    assert (exact_at : forall depth, build depth = wks depth (preceding_identities d es e j sigma)).
    { intro depth. unfold build. rewrite (proj2_sig prior).
      rewrite preceding_at_depth_exact by (exact (proj2_sig placed place) || exact width).
      now rewrite preceding_identities_min. }
    assert (sound : argument_list_view_exact (ArgumentListView (build 0) build)).
    { intro depth. cbn [terms_at_depth terms_of_view]. now rewrite !exact_at, wks_zero. }
    refine (exist _ (exist _ (ArgumentListView (build 0) build) sound) _).
    unfold raw_list; cbn [proj1_sig terms_of_view]. now rewrite exact_at, wks_zero.
  - exact (exist _ (prepare_terms (preceding_identities d es e j sigma)) eq_refl).
Defined.

Local Definition preceding_view d es e j sigma placed :=
  proj1_sig (preceding_view_cert d es e j sigma placed).

Local Lemma preceding_view_exact d es e j sigma placed :
  raw_list (preceding_view d es e j sigma placed) = preceding_identities d es e j sigma.
Proof. apply (proj2_sig (preceding_view_cert d es e j sigma placed)). Qed.

(* Rebuild checked identity components where a pullback needs their weakening. *)
Local Fixpoint compute_lift_component d es i source tau h {struct es} :
    prefix_placement es -> ty :=
  let sigma := argument_terms source in
  match es as display return prefix_placement display -> ty with
  | [] => fun _ => star
  | e :: rest => fun placed =>
      let m := total mor_size rest in
      if m <=? i then
        let j := i - m in
        match e as selected return prefix_placement (selected :: rest) -> ty with
        | carrier => fun _ => comp_ty d rest e j sigma tau (raw_list h) []
        | el _ _ => fun _ => comp_ty d rest e j sigma tau (raw_list h) []
        | field A r => fun placed =>
            match j with
            | 0 =>
              let older := skip_arguments 1 source in
              let atom := Atom A (with_records (inputs (view A)) r) in
              field_component d rest A r (argument_terms older) (tl tau) (raw_list h)
                (hd (var 0) sigma) (hd (var 0) tau) (shared_gen_C d rest atom older [])
            | _ => lift_component_from_views d rest (field A r) j source tau h
                (preceding_view d rest (field A r) j sigma placed)
            end
        (* Construct the carrier and its point together. Rebuilding the
           source through separate views loses sharing that the VM needs
           when comparing the resulting type. *)
        | over w => fun _ =>
            comp_ty d rest (over w) j sigma tau (raw_list h)
              (preceding_identities d rest (over w) j sigma)
        | other => fun placed => lift_component_from_views d rest other j source tau h
            (preceding_view d rest other j sigma placed)
        end placed
      else compute_lift_component d rest i (skip_arguments (entry_size e) source)
        (skipn (entry_size e) tau) h (placement_tail e rest placed)
  end.

Local Lemma compute_lift_component_eq d es i source tau h placed :
  argument_weakenings_correct source ->
  compute_lift_component d es i source tau h placed =
    mor_ty d es i (argument_terms source) tau (raw_list h) (one_mor d es (argument_terms source)).
Proof.
  revert source tau placed. induction es as [|e rest IH]; intros source tau placed correct; [reflexivity|].
  cbn [compute_lift_component mor_ty]. destruct (total mor_size rest <=? i).
  - assert (fallback : forall e j placed,
        lift_component_from_views d rest e j source tau h
          (preceding_view d rest e j (argument_terms source) placed) =
        comp_ty d rest e j (argument_terms source) tau (raw_list h)
          (skipn (mor_size e - j) (one_mor d (e :: rest) (argument_terms source)))).
    { intros selected j placement.
      now rewrite lift_component_from_views_exact, preceding_view_exact, preceding_identities_eq. }
    destruct e; cbv beta iota zeta.
    + reflexivity.
    + apply fallback.
    + reflexivity.
    + destruct (i - total mor_size rest); [|apply fallback].
      rewrite field_component_eq by (apply shared_gen_C_unfiltered_eq; now apply skip_arguments_correct).
      cbn [comp_ty cut part_ty part_sources entry_size mor_size skip_arguments argument_terms].
      now destruct (argument_terms source), tau.
    + now rewrite preceding_identities_eq.
    + apply fallback.
    + apply fallback.
    + apply fallback.
    + apply fallback.
    + apply fallback.
    + apply fallback.
  - rewrite skipn_one_mor_entry. apply IH. now apply skip_arguments_correct.
Qed.

Definition compute_lift_type P args i :=
  let h := prepare_lift_terms P args i in
  let placed := placement_for P in
  match dir_of P with
  | First => compute_lift_component First (entries P) i (generator_arguments P) args h placed
  | Last => compute_lift_component Last (entries P) i (plain_arguments args) (gens P) h placed
  end.

Lemma compute_lift_type_eq P args i :
  compute_lift_type P args i = lift_result_type P args i.
Proof.
  unfold compute_lift_type, lift_result_type.
  destruct (dir_of P); cbn zeta;
    rewrite compute_lift_component_eq by (apply generator_arguments_correct || apply plain_arguments_correct); reflexivity.
Qed.
