(* Build morphism contractions without weakening identity components that
   the requested source maps do not inspect. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ConeSubstitution Equality FieldMorphismComputation LiftRenaming
  LiftSignatureSubstitution PlacementDepthComplete PlacesAmbientSyntax RuleWidths
  SelfPullComputation SharedArgumentSubstitution SignatureSourceSubstitution SourceSubstitution.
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

Local Definition identity_component d es e j σ ones :=
  match e with
  | carrier | el _ _ => one_comp d es e j σ ones
  | _ =>
      let k := entry_size e - j in
      let prefix := cut e j es in
      let a := Atom (part_ty es e j) (part_sources es e j) in
      let σ' := skipn k σ in
      let x := nth (k - 1) σ (var 0) in
      conb (ordinary_motive (eMor (Sg d prefix) σ'))
        (gen_C self_pull d prefix a σ' (motive_identities a (fun _ => ones)))
        (point_of self_pull d prefix a σ' ones x)
  end.

Local Lemma identity_component_eq d es e j σ ones :
  identity_component d es e j σ ones = one_comp d es e j σ ones.
Proof.
  destruct e; cbn [identity_component one_comp one_at];
    try rewrite gen_C_motive_identities; reflexivity.
Qed.

Local Lemma fold_identity_components d es e σ js ones :
  fold_left (fun acc j => identity_component d es e j σ acc :: acc) js ones =
  fold_left (fun acc j => one_comp d es e j σ acc :: acc) js ones.
Proof.
  revert ones. induction js as [|j js IH]; intro ones; cbn [fold_left]; [reflexivity|].
  transitivity (fold_left (fun acc k => identity_component d es e k σ acc :: acc) js
    (one_comp d es e j σ ones :: ones)).
  - exact (f_equal (fun t =>
      fold_left (fun acc k => identity_component d es e k σ acc :: acc) js (t :: ones))
      (identity_component_eq d es e j σ ones)).
  - apply IH.
Qed.

Local Fixpoint contraction_identities d es σ :=
  match es with
  | [] => []
  | e :: rest =>
      let earlier := contraction_identities d rest (skipn (entry_size e) σ) in
      match e with
      | el _ _ =>
          let '(X, E, p) := el_at rest σ in
          let '(l, r) := compute_self_pull E X p in
          r :: l :: swap_one E X p :: id_ob E :: earlier
      | _ => fold_left (fun acc j => identity_component d rest e j σ acc :: acc)
          (seq 0 (mor_size e)) earlier
      end
  end.

Local Lemma contraction_identities_eq d es σ :
  contraction_identities d es σ = one_mor d es σ.
Proof.
  revert σ. induction es as [|e rest IH]; intro σ; [reflexivity|].
  cbn [contraction_identities one_mor]. rewrite IH. destruct e.
  all: try lazymatch goal with |- fold_left _ _ _ = fold_left _ _ _ => apply fold_identity_components end.
  destruct (el_at rest σ) as [[X E] p] eqn:components.
  rewrite compute_self_pull_eq.
  cbn [mor_size seq fold_left one_comp]. rewrite components.
  now destruct (self_pull E X p).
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
      let h := map force_term ones in source_map self_pull d es σ σ h h s
  | of_value w (Some m) => plain (val_total w) m
  end.

Local Lemma delayed_source_eq d es σ ones s :
  delayed_source d es σ ones s =
  source_map self_pull d es σ σ (map force_term ones) (map force_term ones) s.
Proof.
  destruct s as [t [m|]|w [m|]]; try reflexivity.
  - cbn [delayed_source source_map]. now rewrite delayed_object_source_eq, skipn_map.
  - destruct w; cbn [delayed_source source_map]; try reflexivity;
      now rewrite delayed_object_source_eq, skipn_map.
  - now destruct w.
Qed.

Local Definition delayed_point d es a σ ones x :=
  term (whisk (map (delayed_source d es σ ones) (sources a)) None
    (Cel (view (sub_ty (at_ σ) (atom_ty a))) x)).

Local Lemma delayed_point_eq d es a σ ones x :
  delayed_point d es a σ ones x = point_of self_pull d es a σ (map force_term ones) x.
Proof.
  unfold delayed_point, point_of, along. f_equal. f_equal.
  apply map_ext, delayed_source_eq.
Qed.

Local Definition delayed_component d es e j σ τ h ones :=
  match e with
  | carrier | el _ _ => comp_ty d es e j σ τ h []
  | _ =>
      let k := entry_size e - j in
      let prefix := cut e j es in
      let a := Atom (part_ty es e j) (part_sources es e j) in
      let σ' := skipn k σ in let τ' := skipn k τ in
      let x := nth (k - 1) σ (var 0) in let y := nth (k - 1) τ (var 0) in
      let needed := motive_identities a (fun _ => map force_term ones) in
      let R := along self_pull d prefix a σ' τ' h needed y in
      let from := con (ordinary_motive (eMor (Sg d prefix) σ'))
        (gen_C self_pull d prefix a σ' needed) (delayed_point d prefix a σ' ones x) (h ++ τ') in
      eqT (ty_of (hom_of R)) from (term R)
  end.

Local Lemma delayed_component_eq d es e j σ τ h ones :
  delayed_component d es e j σ τ h ones = comp_ty d es e j σ τ h (map force_term ones).
Proof.
  destruct e; cbn [delayed_component comp_ty comp_at carried];
    try rewrite along_motive_identities, gen_C_motive_identities, delayed_point_eq; reflexivity.
Qed.

Local Fixpoint delayed_morphism_type d es i σ τ h ones : ty :=
  match es with
  | [] => star
  | e :: rest =>
      let m := total mor_size rest in
      if m <=? i then
        let j := i - m in delayed_component d rest e j σ τ h (skipn (mor_size e - j) ones)
      else delayed_morphism_type d rest i
        (skipn (entry_size e) σ) (skipn (entry_size e) τ) h (skipn (mor_size e) ones)
  end.

Local Lemma delayed_morphism_type_eq d es i σ τ h ones :
  delayed_morphism_type d es i σ τ h ones = mor_ty d es i σ τ h (map force_term ones).
Proof.
  revert σ τ ones. induction es as [|e rest IH]; intros σ τ ones; [reflexivity|].
  cbn [delayed_morphism_type mor_ty].
  destruct (total mor_size rest <=? i); rewrite skipn_map;
    [apply delayed_component_eq|apply IH].
Qed.

Local Definition delayed_morphism_context P σ τ ones n :=
  map (fun i => delayed_morphism_type (dir_of P) (entries (wk_sg i P)) i (wks i σ) (wks i τ)
    (vs 0 i) (map (fun t => delay_term (fun _ => wk (i + n) t)) ones)) (rev (seq 0 (sg_mor P))).

Local Lemma delayed_morphism_context_eq P σ τ ones n :
  delayed_morphism_context P σ τ ones n = mor_ctx P σ τ (wks n ones).
Proof.
  unfold delayed_morphism_context, mor_ctx. apply map_ext. intro i.
  destruct P as [d es].
  rewrite delayed_morphism_type_eq.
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

Local Lemma wks_as_sub n args : wks n args = sub_args (fun i => var (n + i)) args.
Proof. unfold wks, sub_args. now apply map_ext, wk_as_sub. Qed.

Local Lemma wks_gens n P : wks n (gens P) = gens (wk_sg n P).
Proof.
  rewrite wks_as_sub, ConeSubstitution.wk_sg_as_sub.
  apply LiftRenaming.gens_substitution.
Qed.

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
CoInductive suspended_identities :=
| suspend_identities (terms : list tm).

Local CoFixpoint delay_identities (make : unit -> list tm) : suspended_identities :=
  suspend_identities (make tt).

Local Definition force_identities identities :=
  match identities with suspend_identities terms => terms end.

Local Definition rebuilt_morphism_context P σ τ n :=
  let generic_source := leqb eqtm σ (gens P) in
  let generic_target := (n =? 0) && leqb eqtm τ (gens P) in
  map (fun i =>
    let scoped := wk_sg (i + n) P in
    let source := if generic_source then gens scoped else wks (i + n) σ in
    let target := if generic_target then gens scoped else wks i τ in
    let identities := delay_identities
      (fun _ => contraction_identities (dir_of P) (entries scoped) source) in
    delayed_morphism_type (dir_of P) (entries scoped) i source target (vs 0 i)
      (map (fun j => delay_term (fun _ => nth j (force_identities identities) (var 0)))
        (seq 0 (sg_mor P))))
    (rev (seq 0 (sg_mor P))).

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
    (if leqb eqtm σ (gens P) then gens (wk_sg (i + n) P) else wks (i + n) σ) =
    wks (i + n) σ).
  { intro i. destruct (leqb eqtm σ (gens P)) eqn:same; [|reflexivity].
    apply (Logic.proj1 (leqb_eq _ eqtm_eq _ _)) in same as ->. symmetry. apply wks_gens. }
  assert (target : forall i,
    (if (n =? 0) && leqb eqtm τ (gens P) then gens (wk_sg (i + n) P) else wks i τ) =
    wks i τ).
  { intro i. destruct (n =? 0) eqn:zero; [|reflexivity].
    apply Nat.eqb_eq in zero as ->. cbn [andb]. rewrite Nat.add_0_r.
    destruct (leqb eqtm τ (gens P)) eqn:same; [|reflexivity].
    apply (Logic.proj1 (leqb_eq _ eqtm_eq _ _)) in same as ->. symmetry. apply wks_gens. }
  apply map_ext. intro i.
  rewrite source, target, !delayed_morphism_type_eq, wk_sg_add, wks_add, wk_sg_dir.
  f_equal. rewrite !map_map.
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

Definition compute_contraction Γ E :=
  match E with
  | eLift P s =>
      let Δ := sg_ctx (entries P) in
      let d := dir_of P in
      let u := gens P in
      let '(σ, τ) := match d with First => (u, s) | Last => (s, u) end in
      option_map (fun ps =>
        Contraction (j_side (s_signature P) :: (j_ctx (Δ ++ Γ) :: entry_premises Γ (entries P)) ++ ps)
          (computed_lift_context P σ τ) (lifts P s (sg_mor P))
          (fun C => j_side (s_maps C))) (shared_subst_ok Γ s Δ)
  | eMor P s =>
      let Δ := sg_ctx (entries P) in
      option_map (fun ps =>
        let n := sg_size P in
        let ones := contraction_identities (dir_of P) (entries P) s in
        let types :=
          if any_signature_depth_b P then rebuilt_morphism_context P s (vs 0 n) n
          else delayed_morphism_context (wk_sg n P) (wks n s) (vs 0 n) ones n in
        let E := types ++ Δ in
        Contraction (j_side (s_any P) :: (j_ctx (Δ ++ Γ) :: entry_premises Γ (entries P)) ++ ps)
          E (ones ++ s) (fun C => j_natural (E ++ Γ) P C no_families)) (shared_subst_ok Γ s Δ)
  | _ => contracts_to Γ E
  end.

Lemma compute_contraction_eq Γ E : compute_contraction Γ E = contracts_to Γ E.
Proof.
  destruct E as [|P args|P args| | ]; try reflexivity.
  - cbn [compute_contraction contracts_to sg_ok]. rewrite shared_subst_ok_eq.
    destruct (subst_ok Γ args (sg_ctx (entries P))) as [ps|] eqn:checked;
      destruct (dir_of P) eqn:direction; cbn [option_map]; try reflexivity.
    + rewrite (computed_lift_context_eq P (gens P) args (LiftRenaming.gens_length P)).
      now rewrite direction.
    + apply subst_ok_length in checked. rewrite sg_ctx_length in checked.
      rewrite (computed_lift_context_eq P args (gens P) checked).
      now rewrite direction.
  - cbn [compute_contraction contracts_to sg_ok]. rewrite shared_subst_ok_eq.
    destruct (subst_ok Γ args (sg_ctx (entries P))) as [ps|] eqn:checked; [|reflexivity].
    cbn [option_map]. apply subst_ok_length in checked. rewrite sg_ctx_length in checked.
    destruct (any_signature_depth_b P) eqn:placement.
    + apply any_signature_depth_b_spec in placement.
      destruct (any_signature_entries _ placement) as [bz placed].
      rewrite rebuilt_morphism_context_eq by (exact checked || now exists AnySignature, bz).
      now rewrite delayed_morphism_context_eq, contraction_identities_eq.
    + now rewrite delayed_morphism_context_eq, contraction_identities_eq.
Qed.


Local Definition preceding_identities d es e j σ :=
  fold_left (fun acc k => identity_component d es e k σ acc :: acc)
    (seq 0 (Nat.min j (mor_size e)))
    (contraction_identities d es (skipn (entry_size e) σ)).

Local Lemma preceding_identities_eq d es e j σ :
  preceding_identities d es e j σ =
  skipn (mor_size e - j) (one_mor d (e :: es) σ).
Proof.
  unfold preceding_identities. rewrite contraction_identities_eq, fold_identity_components.
  set (used := Nat.min j (mor_size e)).
  set (unused := mor_size e - j).
  assert (used + unused = mor_size e) as split_width by (unfold used, unused; lia).
  cbn [one_mor].
  rewrite <- split_width.
  rewrite seq_app, fold_left_app.
  symmetry. rewrite <- (length_seq unused (0 + used)) at 1.
  apply skipn_fold_cons.
Qed.

(* Fields already choose the identity prefix from their recorded sources.
   For the other composite entries, build only the preceding components. *)
Fixpoint compute_lift_type d es i σ τ h : ty :=
  match es with
  | [] => star
  | e :: rest =>
      let m := total mor_size rest in
      if m <=? i then
        let j := i - m in
        match e, j with
        | carrier, _ | el _ _, _ => comp_ty d rest e j σ τ h []
        | field A r, 0 =>
            field_component d rest A r (tl σ) (tl τ) h (hd (var 0) σ) (hd (var 0) τ)
        | _, _ =>
            let ones := preceding_identities d rest e j σ in
            delayed_component d rest e j σ τ h (map (fun t => delay_term (fun _ => t)) ones)
        end
      else compute_lift_type d rest i (skipn (entry_size e) σ) (skipn (entry_size e) τ) h
  end.

Lemma compute_lift_type_eq d es i σ τ h :
  compute_lift_type d es i σ τ h = mor_ty d es i σ τ h (one_mor d es σ).
Proof.
  revert σ τ. induction es as [|e rest IH]; intros σ τ; [reflexivity|].
  cbn [compute_lift_type mor_ty]. destruct (total mor_size rest <=? i).
  - assert (fallback : forall e j,
        delayed_component d rest e j σ τ h
          (map (fun t => delay_term (fun _ => t)) (preceding_identities d rest e j σ)) =
        comp_ty d rest e j σ τ h (skipn (mor_size e - j) (one_mor d (e :: rest) σ))).
    { intros e' j. rewrite delayed_component_eq, map_map. cbn [force_term].
      now rewrite map_id, preceding_identities_eq. }
    destruct e; cbv beta iota zeta.
    all: try lazymatch goal with
    | |- delayed_component _ _ _ _ _ _ _ _ = _ => apply fallback
    | |- comp_ty _ _ _ _ _ _ _ _ = comp_ty _ _ _ _ _ _ _ _ => reflexivity
    end.
    destruct (i - total mor_size rest); [|apply fallback].
    rewrite field_component_eq. cbn [comp_ty cut part_ty part_sources entry_size mor_size].
    now destruct σ, τ.
  - rewrite skipn_one_mor_entry. apply IH.
Qed.
