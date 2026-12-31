(* Build morphism contractions without weakening identity components that
   the requested source maps do not inspect. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import FieldMorphismComputation SelfPullComputation SharedArgumentSubstitution SourceSubstitution.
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

Definition compute_contraction Γ E :=
  match E with
  | eLift P s =>
      let Δ := sg_ctx (entries P) in
      let d := dir_of P in
      let u := gens P in
      let '(σ, τ) := match d with First => (u, s) | Last => (s, u) end in
      option_map (fun ps =>
        let ones := contraction_identities d (entries P) σ in
        Contraction (j_side (s_signature P) :: (j_ctx (Δ ++ Γ) :: entry_premises Γ (entries P)) ++ ps)
          (delayed_morphism_context P σ τ ones 0) (lifts P s (sg_mor P))
          (fun C => j_side (s_maps C))) (shared_subst_ok Γ s Δ)
  | eMor P s =>
      let Δ := sg_ctx (entries P) in
      option_map (fun ps =>
        let n := sg_size P in
        let ones := contraction_identities (dir_of P) (entries P) s in
        let E := delayed_morphism_context (wk_sg n P) (wks n s) (vs 0 n) ones n ++ Δ in
        Contraction (j_side (s_any P) :: (j_ctx (Δ ++ Γ) :: entry_premises Γ (entries P)) ++ ps)
          E (ones ++ s) (fun C => j_natural (E ++ Γ) P C no_families)) (shared_subst_ok Γ s Δ)
  | _ => contracts_to Γ E
  end.

Lemma compute_contraction_eq Γ E : compute_contraction Γ E = contracts_to Γ E.
Proof.
  destruct E as [|P args|P args| | ]; try reflexivity.
  - cbn [compute_contraction contracts_to sg_ok].
    destruct (dir_of P);
      now rewrite delayed_morphism_context_eq, wks_zero, contraction_identities_eq, shared_subst_ok_eq.
  - cbn [compute_contraction contracts_to sg_ok].
    now rewrite delayed_morphism_context_eq, contraction_identities_eq, shared_subst_ok_eq.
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
