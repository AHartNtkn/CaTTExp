(* Reindex ordinary point contexts and dependent substitutions along a
   displayed map of closed objects. The composite has its ordinary
   associator comparison. *)
From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Equations Core.Subst Core.Cells Core.CellsTyped Core.Contract
  Core.InductionEvery Core.SameArrow
  Core.UniverseDeclarations Core.UniverseClosureChecking Core.UniverseAvailability.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation T := (declaration_table []).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule declaration_name).

Definition family_point_context (S : Tm K) : Ctx K := extend empty (hom unit_object S).
Lemma closed_diagram_point_context (diagram : Sub K) i :
  point_context diagram i = family_point_context (sub_lookup diagram i).
Proof. reflexivity. Qed.

Definition family_point_reindex (R S u : Tm K) : Sub K :=
  subs [comp unit_object R (v 0) S u].

Local Definition point_map_context :=
  ctx_of [star; star; ob 0 1; hom unit_object (v 0)].
Local Definition point_map := comp unit_object (v 0) (v 3) (v 1) (v 2).

Local Lemma point_map_ok : ok_tm K T point_map_context point_map (hom unit_object (v 1)).
Proof. refine (snd (checks_sound K T 30 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma point_object_ok : ok_tm K T empty unit_object star.
Proof. refine (snd (checks_sound K T 30 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma bare_in_registry es : includes_fields [] es.
Proof. intros [|n] i A; discriminate. Qed.

Theorem family_point_context_ok es S :
  ok_tm K (declaration_table es) empty S star ->
  ok_ctx K (declaration_table es) (family_point_context S).
Proof.
  intros typed. constructor; [constructor|].
  apply ok_arr; [reflexivity|constructor| |exact typed].
  exact (declaration_tm_weaken _ _ _ _ _ (bare_in_registry es) point_object_ok).
Qed.

Theorem family_point_reindex_ok es R S u :
  ok_tm K (declaration_table es) empty R star ->
  ok_tm K (declaration_table es) empty S star ->
  ok_tm K (declaration_table es) empty u (hom R S) ->
  ok_sub K (declaration_table es) (family_point_context R)
    (family_point_reindex R S u) (family_point_context S).
Proof.
  intros typed_R typed_S typed_u.
  assert (fixed : forall t A, ok_tm K (declaration_table es) empty t A ->
    ok_tm K (declaration_table es) (family_point_context R) t A).
  { intros t A d. apply wk_tm; [constructor|exact d]. }
  assert (args : ok_sub K (declaration_table es) (family_point_context R)
    (subs [R; S; u; v 0]) point_map_context).
  { apply ok_snoc; [|apply ok_var; reflexivity].
    apply ok_snoc; [|now apply fixed].
    apply ok_snoc; [|now apply fixed].
    apply ok_snoc; [constructor|now apply fixed]. }
  assert (scope : ctx_in point_map_context = true) by reflexivity.
  assert (p : ok_tm K (declaration_table es) (family_point_context R)
    (comp unit_object R (v 0) S u) (hom unit_object S)).
  { exact (tm_subst K _ _ _ _ args scope _ _
      (declaration_tm_weaken _ _ _ _ _ (bare_in_registry es) point_map_ok)). }
  assert (unchanged : subst_ty (hom unit_object S) sub_empty = hom unit_object S)
    by exact (proj1 (subst_ids 0) (hom unit_object S)).
  unfold family_point_reindex, family_point_context. cbn [subs fold_left].
  constructor; [constructor|now rewrite unchanged].
Qed.

Theorem family_point_substitution es R S u D s :
  ok_tm K (declaration_table es) empty R star ->
  ok_tm K (declaration_table es) empty S star ->
  ok_tm K (declaration_table es) empty u (hom R S) ->
  ok_ctx K (declaration_table es) D ->
  ok_sub K (declaration_table es) (family_point_context S) s D ->
  ok_sub K (declaration_table es) (family_point_context R)
    (compose s (family_point_reindex R S u)) D.
Proof.
  intros typed_R typed_S typed_u formed into.
  exact (sub_subst K (declaration_table es) _ _ _
    (family_point_reindex_ok _ _ _ _ typed_R typed_S typed_u)
    (ctx_scope K _ _ (family_point_context_ok _ _ typed_S))
    _ _ into (ctx_scope K _ _ formed)).
Qed.

Print Assumptions family_point_reindex_ok.
Print Assumptions family_point_substitution.

Local Lemma closed_at_one (t x : Tm K) :
  tm_in 0 t = true -> subst_tm t (sub_extend sub_empty x) = t.
Proof.
  intros closed. rewrite (proj1 (proj2 unused)) by exact closed.
  exact (proj1 (proj2 (subst_ids 0)) t).
Qed.

Local Definition composable_point_maps :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; hom unit_object (v 0)].
Local Definition generic_point_associator :=
  assoc cell (mp unit_object (v 0) (v 5)) (mp (v 0) (v 1) (v 3)) (mp (v 1) (v 2) (v 4)).
Local Lemma generic_point_associator_ok :
  ok_tm K T composable_point_maps (pf generic_point_associator) (eq_ty generic_point_associator).
Proof. refine (snd (checks_sound K T 30 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition generic_point_unitor :=
  one_r cell (mp unit_object (v 0) (v 1)).
Local Lemma generic_point_unitor_ok :
  ok_tm K T (ctx_of [star; hom unit_object (v 0)]) (pf generic_point_unitor) (eq_ty generic_point_unitor).
Proof. refine (snd (checks_sound K T 30 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition family_point_composite R S P u p :=
  subst_tm (pf generic_point_associator) (subs [R; S; P; u; p; v 0]).

Theorem family_point_composite_ok es R S P u p :
  ok_tm K (declaration_table es) empty R star ->
  ok_tm K (declaration_table es) empty S star ->
  ok_tm K (declaration_table es) empty P star ->
  ok_tm K (declaration_table es) empty u (hom R S) ->
  ok_tm K (declaration_table es) empty p (hom S P) ->
  ok_tm K (declaration_table es) (family_point_context R)
    (family_point_composite R S P u p)
    (eqv (hom unit_object P)
      (sub_lookup (compose (family_point_reindex S P p) (family_point_reindex R S u)) 0)
      (sub_lookup (family_point_reindex R P (comp R S u P p)) 0)).
Proof.
  intros typed_R typed_S typed_P typed_u typed_p.
  assert (fixed : forall t A, ok_tm K (declaration_table es) empty t A ->
    ok_tm K (declaration_table es) (family_point_context R) t A).
  { intros t A d. apply wk_tm; [constructor|exact d]. }
  assert (args : ok_sub K (declaration_table es) (family_point_context R)
    (subs [R; S; P; u; p; v 0]) composable_point_maps).
  { apply ok_snoc; [|apply ok_var; reflexivity].
    apply ok_snoc; [|now apply fixed].
    apply ok_snoc; [|now apply fixed].
    apply ok_snoc; [|now apply fixed].
    apply ok_snoc; [|now apply fixed].
    apply ok_snoc; [constructor|now apply fixed]. }
  set (x := comp unit_object R (v 0) S u).
  set (s := sub_extend (@sub_empty K) x).
  change (ok_tm K (declaration_table es) (family_point_context R)
    (family_point_composite R S P u p)
    (eqv (hom unit_object P)
      (comp (subst_tm unit_object s) (subst_tm S s) x (subst_tm P s) (subst_tm p s))
      (comp unit_object R (v 0) P (comp R S u P p)))).
  unfold s.
  rewrite (closed_at_one unit_object x eq_refl),
    (closed_at_one S x (tm_scope K _ _ _ _ typed_S)),
    (closed_at_one P x (tm_scope K _ _ _ _ typed_P)),
    (closed_at_one p x (tm_scope K _ _ _ _ typed_p)).
  exact (tm_subst K _ _ _ _ args eq_refl _ _
      (declaration_tm_weaken _ _ _ _ _ (bare_in_registry es) generic_point_associator_ok)).
Qed.

Definition family_point_identity R :=
  subst_tm (pf generic_point_unitor) (subs [R; v 0]).

Theorem family_point_identity_ok es R :
  ok_tm K (declaration_table es) empty R star ->
  ok_tm K (declaration_table es) (family_point_context R)
    (family_point_identity R)
    (eqv (hom unit_object R)
      (sub_lookup (family_point_reindex R R (unit_ star R)) 0) (v 0)).
Proof.
  intros typed_R.
  assert (args : ok_sub K (declaration_table es) (family_point_context R)
    (subs [R; v 0]) (ctx_of [star; hom unit_object (v 0)])).
  { apply ok_snoc; [|apply ok_var; reflexivity].
    apply ok_snoc; [constructor|now apply wk_tm; [constructor|]]. }
  exact (tm_subst K _ _ _ _ args eq_refl _ _
      (declaration_tm_weaken _ _ _ _ _ (bare_in_registry es) generic_point_unitor_ok)).
Qed.

Theorem family_point_reindex_available es R S u :
  available_tm es R = true -> available_tm es S = true -> available_tm es u = true ->
  available_sub es (family_point_reindex R S u) = true.
Proof.
  intros R_names S_names u_names.
  assert (args : available_sub es (subs [R; S; u; v 0]) = true).
  { cbn [subs fold_left available_sub available_tm].
    now rewrite R_names, S_names, u_names. }
  change (available_sub es (compose (subs [point_map]) (subs [R; S; u; v 0])) = true).
  apply (proj2 (proj2 (available_substitution es))); [vm_compute; reflexivity|exact args].
Qed.

Print Assumptions family_point_composite_ok.
Print Assumptions family_point_identity_ok.
Print Assumptions family_point_reindex_available.

(* An ordinary object term in a point context sends a path of points to
   a path of its evaluations, including when the term uses declarations. *)
Definition family_point_evaluate (body point : Tm K) := subst_tm body (subs [point]).

Lemma family_point_object_at es G S body x :
  ok_tm K (declaration_table es) empty S star ->
  ok_tm K (declaration_table es) (family_point_context S) body star ->
  ok_tm K (declaration_table es) G x (hom unit_object S) ->
  ok_tm K (declaration_table es) G (family_point_evaluate body x) star.
Proof.
  intros typed_S typed_body typed_x.
  assert (args : ok_sub K (declaration_table es) G (subs [x]) (family_point_context S)).
  { apply ok_snoc; [constructor|].
    change (ok_tm K (declaration_table es) G x (subst_ty (hom unit_object S) (ids 0))).
    now rewrite (proj1 (subst_ids 0)). }
  exact (tm_subst K _ _ _ _ args
    (ctx_scope K _ _ (family_point_context_ok _ _ typed_S)) _ _ typed_body).
Qed.

Theorem family_point_object_congruence es G S body x y p :
  ok_ctx K (declaration_table es) G ->
  ok_tm K (declaration_table es) empty S star ->
  ok_tm K (declaration_table es) (family_point_context S) body star ->
  ok_tm K (declaration_table es) G x (hom unit_object S) ->
  ok_tm K (declaration_table es) G y (hom unit_object S) ->
  ok_tm K (declaration_table es) G p (eqv (hom unit_object S) x y) ->
  { comparison & ok_tm K (declaration_table es) G comparison
    (eqv star (family_point_evaluate body x) (family_point_evaluate body y)) }.
Proof.
  intros formed typed_S typed_body typed_x typed_y typed_p.
  set (T := declaration_table es).
  set (H := hom unit_object S).
  assert (rows : forall c ix r,
    coh_rows cell (same_name K T) c ix = Some r ->
    ContractDeep.deep_index cell (same_name K T) c ix = true ->
    term_rows K T (cell c) ix = Some r).
  { apply (kernel_globular declaration_eqb declaration_eqb_sound). }
  assert (type_H : ok_ty K T G H) by exact (typed_type K T _ _ _ formed typed_x).
  assert (typed_result : ok_tm K T G (family_point_evaluate body x) star)
    by exact (family_point_object_at _ _ _ _ _ typed_S typed_body typed_x).
  assert (scope_body : tm_in 1 body = true) by exact (tm_scope K T _ _ _ typed_body).
  refine (by_ind cell T rows (declaration_table_refl es) G H x
    (fun y _ => eqv star (family_point_evaluate body x) (family_point_evaluate body y))
    (refl_ cell star (family_point_evaluate body x)) y p formed type_H eq_refl typed_x _ _ _ _ _ typed_y typed_p).
  - intros N b q above typed_b _. constructor; [constructor| |].
    + exact (snd (fst above) _ _ typed_result).
    + exact (family_point_object_at _ _ _ _ _ typed_S typed_body typed_b).
  - reflexivity.
  - reflexivity.
  - intros s b q obey. cbn [subst_ty].
    rewrite (fst obey _ _ typed_result).
    unfold family_point_evaluate. rewrite (proj1 (proj2 Syntax.assoc)) by exact scope_body.
    reflexivity.
  - exact (refl_ok cell T rows (declaration_table_refl es) G star _
      formed (ok_star K T G) eq_refl typed_result).
Qed.

Print Assumptions family_point_object_at.
Print Assumptions family_point_object_congruence.
