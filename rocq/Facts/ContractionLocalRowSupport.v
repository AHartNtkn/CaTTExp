(* Dependency closure for the inverse, arrow, and residual term rules. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowRuleSubstitution ConeSubstitution
  ContractionEndpointClosure ContractionNameSupport ContractionRank ContractionTypedSupport
  InverseResidualSubstitution NamedTermSubstitution.

Inductive local_premise Γ : judgment -> Prop :=
| local_type A : local_premise Γ (j_ty Γ A)
| local_term t A : local_premise Γ (j_tm Γ t A)
| local_star_gap k g : local_premise Γ (j_side (s_gap k g star)).

Local Definition premise_names Γ J :=
  match J with
  | j_ty _ A => ty_names (length Γ) A
  | j_tm _ t A => endpoint_support Γ A t
  | _ => []
  end.

Local Definition premises_names Γ ps := flat_map (premise_names Γ) ps.

Local Definition fixes_premises Γ f ps :=
  map (substitute_local_judgment Γ f) ps = map Some ps.

Local Lemma endpoint_name_detection Γ A t x :
  x < length Γ ->
  (~ In x (endpoint_support Γ A t) <->
    sub_ty (omit_name x) A = A /\ sub (omit_name x) t = t).
Proof.
  intros bound. unfold endpoint_support. rewrite in_app_iff.
  rewrite <- (ty_name_detection _ _ _ bound), <- (tm_name_detection _ _ _ bound).
  tauto.
Qed.

Local Lemma premise_name_detection Γ J x :
  local_premise Γ J -> x < length Γ ->
  (~ In x (premise_names Γ J) <->
    substitute_local_judgment Γ (omit_name x) J = Some J).
Proof.
  intros local bound. destruct local as [A|t A|k g].
  - cbn [premise_names substitute_local_judgment].
    rewrite (ty_name_detection _ _ _ bound). split; [now intros ->|now injection 1].
  - cbn [premise_names substitute_local_judgment].
    rewrite (endpoint_name_detection _ _ _ _ bound).
    split; [now intros [-> ->]|now injection 1].
  - cbn [premise_names substitute_local_judgment]. tauto.
Qed.

Local Lemma premises_name_detection Γ ps x :
  Forall (local_premise Γ) ps -> x < length Γ ->
  (~ In x (premises_names Γ ps) <-> fixes_premises Γ (omit_name x) ps).
Proof.
  intros locals bound. unfold premises_names, fixes_premises.
  rewrite in_flat_map, map_ext_in_iff.
  split.
  - intros absent J listed.
    pose proof ((Logic.proj1 (Forall_forall _ _) locals) J listed) as local.
    apply (Logic.proj1 (premise_name_detection Γ J x local bound)).
    intros used. apply absent. now exists J.
  - intros fixed (J & listed & used).
    pose proof ((Logic.proj1 (Forall_forall _ _) locals) J listed) as local.
    exact (Logic.proj2 (premise_name_detection Γ J x local bound) (fixed J listed) used).
Qed.

Local Lemma raw_name_bound n test x : In x (filter test (seq 0 n)) -> x < n.
Proof. intros used. apply filter_In in used as [listed _]. now apply in_seq in listed as [_ bound]. Qed.

Local Lemma endpoint_name_bound Γ A t x : In x (endpoint_support Γ A t) -> x < length Γ.
Proof.
  unfold endpoint_support. intros used. apply in_app_or in used as [used|used].
  all: exact (raw_name_bound _ _ _ used).
Qed.

Local Lemma premise_name_bound Γ J x : In x (premise_names Γ J) -> x < length Γ.
Proof.
  destruct J; cbn [premise_names]; intros used; try contradiction.
  - exact (raw_name_bound _ _ _ used).
  - exact (endpoint_name_bound _ _ _ _ used).
Qed.

Local Lemma local_premise_closed Γ J :
  local_premise Γ J -> derivation_support J ->
  dependency_closed (original_dependencies Γ) (premise_names Γ J).
Proof. destruct 1; cbn [premise_names derivation_support].
  - exact (fun support => support).
  - exact (fun support => support).
  - intros _ x [].
Qed.

Local Lemma premise_names_closed Γ ps :
  Forall (local_premise Γ) ps -> Forall derivation_support ps ->
  dependency_closed (original_dependencies Γ) (premises_names Γ ps).
Proof.
  intros locals supports x found y depends. unfold premises_names in *.
  apply in_flat_map in found as (J & listed & used).
  pose proof ((Logic.proj1 (Forall_forall _ _) locals) J listed) as local.
  pose proof ((Logic.proj1 (Forall_forall _ _) supports) J listed) as support.
  apply in_flat_map. exists J. split; [exact listed|].
  exact (local_premise_closed Γ J local support x used y depends).
Qed.

Local Lemma local_row_support Σ Γ t ps A :
  rule_tm Σ Γ t = Some (ps, A) ->
  Forall (local_premise Γ) ps ->
  Forall derivation_support ps ->
  (forall f, local_row_substitution Σ Γ Γ f t) ->
  (forall f, fixes_premises Γ f ps -> sub f t = t) ->
  typed_term_support Γ t A.
Proof.
  intros row locals supports stable determines_term.
  assert (same_names : forall x, In x (endpoint_support Γ A t) <-> In x (premises_names Γ ps)).
  { intros x. destruct (Nat.lt_ge_cases x (length Γ)) as [bound|outside].
    - assert (same_absence :
        ~ In x (endpoint_support Γ A t) <-> ~ In x (premises_names Γ ps)).
      { rewrite (endpoint_name_detection _ _ _ _ bound), (premises_name_detection _ _ _ locals bound).
        split.
        - intros [_ fixed_t]. destruct (stable (omit_name x) _ _ row) as (qs & other_row & mapped).
          rewrite fixed_t, row in other_row. now injection other_row as <- _.
        - intros premises_fixed. pose proof (determines_term _ premises_fixed) as fixed_t.
          destruct (stable (omit_name x) _ _ row) as (qs & other_row & _).
          rewrite fixed_t, row in other_row.
          injection other_row as _ <-. now split. }
      destruct (in_dec Nat.eq_dec x (endpoint_support Γ A t)),
        (in_dec Nat.eq_dec x (premises_names Γ ps)); tauto.
    - split; intros used.
      + exact (False_rect _ ((Logic.proj1 (Nat.lt_nge _ _) (endpoint_name_bound _ _ _ _ used)) outside)).
      + apply in_flat_map in used as (J & _ & use).
        exact (False_rect _ ((Logic.proj1 (Nat.lt_nge _ _) (premise_name_bound _ _ _ use)) outside)). }
  intros x used y depends. apply (Logic.proj2 (same_names y)).
  exact (premise_names_closed Γ ps locals supports x (Logic.proj1 (same_names x) used) y depends).
Qed.

Local Lemma premise_type_fixed Γ f ps A :
  fixes_premises Γ f ps -> In (j_ty Γ A) ps -> sub_ty f A = A.
Proof.
  intros fixed listed. pose proof (ext_in_map fixed _ listed) as same.
  cbn [substitute_local_judgment] in same. now injection same.
Qed.

Local Lemma premise_term_fixed Γ f ps t A :
  fixes_premises Γ f ps -> In (j_tm Γ t A) ps -> sub f t = t.
Proof.
  intros fixed listed. pose proof (ext_in_map fixed _ listed) as same.
  cbn [substitute_local_judgment] in same. now injection same.
Qed.

Local Lemma fixed_cell_fields f k g A x y :
  sub_ty f (cell k g A x y) = cell k g A x y ->
  sub_ty f A = A /\ sub f x = x /\ sub f y = y.
Proof.
  intros fixed.
  change (cell k g (sub_ty f A) (sub f x) (sub f y) = cell k g A x y) in fixed.
  now injection fixed.
Qed.

Theorem inverse_row_support Σ Γ b g A x y t s s' l r ps B :
  rule_tm Σ Γ (inv b g A x y t s s' l r) = Some (ps, B) ->
  Forall derivation_support ps ->
  typed_term_support Γ (inv b g A x y t s s' l r) B.
Proof.
  intros row supports. destruct A as [|Xs Z|k h A u v].
  all: cbn [rule_tm] in row; injection row as <- <-.
  all: eapply (local_row_support Σ);
    [reflexivity|repeat constructor|exact supports|intros f; apply inverse_row_substitution|].
  all: intros f fixed.
  - pose proof (premise_type_fixed Γ f _ (maps [x] y) fixed ltac:(now left)) as first.
    change (maps [sub f x] (sub f y) = maps [x] y) in first.
    injection first as fixed_x fixed_y.
    change (inv b g star (sub f x) (sub f y) (sub f t) (sub f s)
      (sub f s') (sub f l) (sub f r) = inv b g star x y t s s' l r).
    f_equal; try assumption.
    all: eapply premise_term_fixed; [exact fixed|cbn [In]; solve [auto 8]].
  - pose proof (premise_type_fixed Γ f _ (cell To g (maps Xs Z) x y) fixed ltac:(now left))
      as first.
    destruct (fixed_cell_fields _ _ _ _ _ _ first) as (fixed_A & fixed_x & fixed_y).
    change (inv b g (sub_ty f (maps Xs Z)) (sub f x) (sub f y) (sub f t) (sub f s)
      (sub f s') (sub f l) (sub f r) = inv b g (maps Xs Z) x y t s s' l r).
    f_equal; try assumption.
    all: eapply premise_term_fixed; [exact fixed|cbn [In]; solve [auto 8]].
  - pose proof (premise_type_fixed Γ f _ (cell To g (cell k h A u v) x y) fixed ltac:(now left))
      as first.
    destruct (fixed_cell_fields _ _ _ _ _ _ first) as (fixed_A & fixed_x & fixed_y).
    change (inv b g (sub_ty f (cell k h A u v)) (sub f x) (sub f y) (sub f t) (sub f s)
      (sub f s') (sub f l) (sub f r) = inv b g (cell k h A u v) x y t s s' l r).
    f_equal; try assumption.
    all: eapply premise_term_fixed; [exact fixed|cbn [In]; solve [auto 8]].
Qed.

Local Lemma fixed_residual_fields f (left : bool) A C Ws :
  sub_ty f (maps (if left then A :: Ws else Ws ++ [A]) C) =
    maps (if left then A :: Ws else Ws ++ [A]) C ->
  sub f A = A /\ sub f C = C /\ sub_args f Ws = Ws.
Proof.
  destruct left; intros fixed.
  - change (maps (sub f A :: sub_args f Ws) (sub f C) = maps (A :: Ws) C) in fixed.
    now injection fixed.
  - change (maps (sub_args f (Ws ++ [A])) (sub f C) = maps (Ws ++ [A]) C) in fixed.
    injection fixed as inputs output. unfold sub_args in inputs. rewrite map_app in inputs.
    apply app_inj_tail in inputs as [args endpoint]. now repeat split.
Qed.

Theorem residual_row_support Σ Γ left A C Ws t i ps B :
  rule_tm Σ Γ (res left A C Ws t i) = Some (ps, B) ->
  Forall derivation_support ps ->
  typed_term_support Γ (res left A C Ws t i) B.
Proof.
  intros row supports. cbn [rule_tm] in row.
  destruct (i <? 2) eqn:valid; [|discriminate].
  injection row as <- <-.
  eapply (local_row_support Σ).
  - cbn [rule_tm]. now rewrite valid.
  - repeat constructor.
  - exact supports.
  - intros f. apply residual_row_substitution.
  - intros f fixed.
    pose proof (premise_type_fixed Γ f _ (maps (if left then A :: Ws else Ws ++ [A]) C)
      fixed ltac:(now left)) as first.
    destruct (fixed_residual_fields _ _ _ _ _ first) as (fixed_A & fixed_C & fixed_Ws).
    change (res left (sub f A) (sub f C) (sub_args f Ws) (sub f t) i = res left A C Ws t i).
    f_equal; try assumption.
    eapply premise_term_fixed; [exact fixed|cbn [In]; solve [auto]].
Qed.

Local Lemma view_fold_faces g fs A :
  let H := view (fold_left (fun B '(k, s, t) => cell k g B s t) fs A) in
  base_of H = base_of (view A) /\ faces H = faces (view A) ++ fs.
Proof.
  revert A. induction fs as [|[[k s] t] fs IH]; intros A; cbn zeta; cbn [fold_left].
  - now rewrite app_nil_r.
  - destruct (IH (cell k g A s t)) as [base boundary].
    cbn [view base_of faces] in base, boundary.
    split; [exact base|]. now rewrite boundary, <- app_assoc.
Qed.

Local Lemma view_arrow_type Xs Ys A bs :
  let H := view (ty_of (arr_hom Xs Ys A bs)) in
  base_of H = Some (Xs ++ I_ :: Ys, A) /\
  faces H = map (fun b => (To, fst b, snd b)) bs.
Proof.
  cbn [arr_hom ty_of base_ty base_of faces gap_of].
  apply view_fold_faces.
Qed.

Local Lemma equal_app_parts {T} (xs xs' ys ys' : list T) :
  length xs = length xs' -> xs ++ ys = xs' ++ ys' -> xs = xs' /\ ys = ys'.
Proof.
  intros width equal.
  apply app_eq_app in equal as (mid & [[first second]|[first second]]).
  all: assert (empty : mid = []) by (apply length_zero_iff_nil; rewrite first, length_app in width; lia).
  all: subst mid; rewrite app_nil_r in first; now split.
Qed.

Local Lemma arrow_type_fields_fixed f Xs Ys A bs :
  sub_ty f (ty_of (arr_hom Xs Ys A bs)) = ty_of (arr_hom Xs Ys A bs) ->
  sub_args f Xs = Xs /\ sub_args f Ys = Ys /\ sub f A = A /\ sub_arrow_faces f bs = bs.
Proof.
  rewrite <- ty_of_substitution, arr_hom_substitution. intros same.
  destruct (view_arrow_type (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs))
    as [base' faces'].
  destruct (view_arrow_type Xs Ys A bs) as [base boundaries].
  cbn zeta in base', faces', base, boundaries.
  rewrite same, base in base'. rewrite same, boundaries in faces'.
  injection base' as inputs output.
  destruct (equal_app_parts _ _ _ _ ltac:(unfold sub_args; apply length_map) (eq_sym inputs))
    as [before after].
  injection after as after.
  assert (pairs : sub_arrow_faces f bs = bs).
  { apply (f_equal (map (fun p => (snd (fst p), snd p)))) in faces'.
    rewrite !map_map in faces'.
    assert (identity : forall ts : list (tm * tm),
      map (fun p => (fst p, snd p)) ts = ts).
    { induction ts as [|[s t] ts IH]; cbn [map fst snd]; [reflexivity|now rewrite IH]. }
    rewrite !identity in faces'. symmetry. exact faces'. }
  repeat split; try assumption. symmetry. exact output.
Qed.

Theorem arrow_row_support Σ Γ Xs Ys A bs p q r i ps B :
  rule_tm Σ Γ (arr Xs Ys A bs p q r i) = Some (ps, B) ->
  Forall derivation_support ps ->
  typed_term_support Γ (arr Xs Ys A bs p q r i) B.
Proof.
  intros row supports. cbn [rule_tm] in row.
  destruct (i <? 4) eqn:valid; [|discriminate].
  injection row as <- <-.
  eapply (local_row_support Σ).
  - cbn [rule_tm]. now rewrite valid.
  - repeat constructor.
  - exact supports.
  - intros f. apply arrow_row_substitution.
  - intros f fixed.
    pose proof (premise_type_fixed Γ f _ (ty_of (arr_hom Xs Ys A bs)) fixed ltac:(now left))
      as first.
    destruct (arrow_type_fields_fixed _ _ _ _ _ first) as (fixed_Xs & fixed_Ys & fixed_A & fixed_bs).
    change (arr (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs)
      (sub f p) (sub f q) (sub f r) i = arr Xs Ys A bs p q r i).
    f_equal; try assumption.
    all: eapply premise_term_fixed; [exact fixed|cbn [In]; solve [auto 5]].
Qed.
