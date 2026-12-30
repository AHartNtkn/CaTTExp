(* Formation of the kernel mixed product signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution CompositionSubstitution ConeSubstitution
  ContractionReflexivityTyping HigherArrowTyping InverseResidualSubstitution JudgmentPresentations
  NamedTermSubstitution Presupposition ProductMixGeometry ProductSquareTyping RenamingSyntax
  ResidualFormation SubstitutionJudgment TypedRenaming.
Import ListNotations.

(* The inverse and comparison entries of the mixed product signature. *)

Definition product_mix_inverse_type A B X m :=
  let H := hom_of (square A B X m) in eq_ (upto 1 H) (src H 1) (tgt H 1).

Definition product_mix_comparison_type A B X m e :=
  let q := square A B X m in let H := hom_of q in
  eq_ H (arrow_of (upto 1 H) (src H 1) (tgt H 1) e) (term q).

Lemma product_mix_inverse_substitution f A B X m :
  sub_ty f (product_mix_inverse_type A B X m) =
  product_mix_inverse_type (sub f A) (sub f B) (sub f X) (sub f m).
Proof.
  unfold product_mix_inverse_type. cbn zeta.
  rewrite subst_eq_, subst_hom_upto.
  pose proof (f_equal hom_of (product_square_substitution f A B X m)) as same.
  change (sub_hom f (hom_of (square A B X m)) = hom_of (square (sub f A) (sub f B) (sub f X) (sub f m))) in same.
  rewrite <- same.
  destruct (product_square_hom_shape A B X m) as (a & b & s & t & shape).
  now rewrite shape.
Qed.

Lemma product_mix_comparison_substitution f A B X m e :
  sub_ty f (product_mix_comparison_type A B X m e) =
  product_mix_comparison_type (sub f A) (sub f B) (sub f X) (sub f m) (sub f e).
Proof.
  unfold product_mix_comparison_type. cbn zeta.
  rewrite subst_eq_, subst_arrow_of, subst_hom_upto.
  pose proof (f_equal hom_of (product_square_substitution f A B X m)) as same_hom.
  pose proof (f_equal term (product_square_substitution f A B X m)) as same_term.
  change (sub_hom f (hom_of (square A B X m)) = hom_of (square (sub f A) (sub f B) (sub f X) (sub f m))) in same_hom.
  change (sub f (term (square A B X m)) = term (square (sub f A) (sub f B) (sub f X) (sub f m))) in same_term.
  rewrite <- same_hom, <- same_term.
  destruct (product_square_hom_shape A B X m) as (a & b & s & t & shape).
  now rewrite shape.
Qed.

Lemma product_mix_inverse_formed Σ Γ A B X m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  derivable Σ (j_ty Γ (product_mix_inverse_type A B X m)).
Proof.
  intros checked A_typed B_typed X_typed m_typed.
  destruct (product_square_formed_and_typed Σ Γ A B X m checked A_typed B_typed X_typed m_typed)
    as (formed & _).
  unfold product_mix_inverse_type. cbn zeta.
  destruct (product_square_hom_shape A B X m) as (a & b & s & t & shape).
  rewrite shape in formed |- *.
  set (T := cell To 1 (maps [resid false I_ A; resid true I_ B] X) a b).
  change (derivable Σ (j_ty Γ (cell To 1 T s t))) in formed.
  change (derivable Σ (j_ty Γ (cell Eq 1 T s t))).
  destruct (reflexivity_cell_premises Σ Γ To 1 T s t formed) as (base & src_typed & tgt_typed & _).
  apply reflexivity_cell_formation; try assumption. split; [discriminate|reflexivity].
Qed.

Lemma product_mix_comparison_formed Σ Γ A B X m e :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  derivable Σ (j_tm Γ e (product_mix_inverse_type A B X m)) ->
  derivable Σ (j_ty Γ (product_mix_comparison_type A B X m e)).
Proof.
  intros checked A_typed B_typed X_typed m_typed e_typed.
  destruct (product_square_formed_and_typed Σ Γ A B X m checked A_typed B_typed X_typed m_typed)
    as (formed & typed).
  unfold product_mix_inverse_type in e_typed. unfold product_mix_comparison_type. cbn zeta in *.
  destruct (product_square_hom_shape A B X m) as (a & b & s & t & shape).
  rewrite shape in formed, typed, e_typed |- *.
  set (T := cell To 1 (maps [resid false I_ A; resid true I_ B] X) a b).
  change (derivable Σ (j_ty Γ (cell To 1 T s t))) in formed.
  change (derivable Σ (j_tm Γ (term (square A B X m)) (cell To 1 T s t))) in typed.
  change (derivable Σ (j_tm Γ e (cell Eq 1 T s t))) in e_typed.
  change (derivable Σ (j_ty Γ
    (cell Eq 1 (cell To 1 T s t) (arrow_of (inverse_hom 1 T) s t e) (term (square A B X m))))).
  apply reflexivity_cell_formation; [exact formed| |exact typed|].
  - apply higher_arrow_typed; [discriminate|exact formed|exact e_typed].
  - split; [discriminate|reflexivity].
Qed.

Local Abbreviation v := var.
Local Definition mix_map_decl := maps [v 2; v 1] (v 0).
Local Definition mix_inverse_decl := product_mix_inverse_type (v 3) (v 2) (v 1) (v 0).
Local Definition mix_comparison_decl := product_mix_comparison_type (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition mix_map_field := field mix_map_decl [None; None].
Local Definition mix_inverse_field := field mix_inverse_decl [None; None].
Local Definition mix_comparison_field := field mix_comparison_decl [None; None].
Local Definition mix_fields := [mix_comparison_field; mix_inverse_field; mix_map_field; carrier].

Local Lemma mix_inverse_lower :
  lower_ty 4 (product_mix_inverse_type (v 0) (v 1) (v 2) (v 3)) = mix_inverse_decl.
Proof. unfold lower_ty. rewrite ren_ty_as_sub, product_mix_inverse_substitution. reflexivity. Qed.

Local Lemma mix_comparison_lower :
  lower_ty 5 (product_mix_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4)) = mix_comparison_decl.
Proof. unfold lower_ty. rewrite ren_ty_as_sub, product_mix_comparison_substitution. reflexivity. Qed.

Local Lemma mix_inverse_record : record [mix_map_field; carrier] (op_ mix_inverse_decl) = mix_inverse_field.
Proof.
  unfold record, op_, mix_inverse_field, mix_inverse_decl, product_mix_inverse_type, eq_. cbn zeta.
  destruct (product_square_hom_shape (v 3) (v 2) (v 1) (v 0)) as (a & b & s & t & shape).
  rewrite shape. reflexivity.
Qed.

Local Lemma mix_comparison_record :
  record [mix_inverse_field; mix_map_field; carrier] (op_ mix_comparison_decl) = mix_comparison_field.
Proof.
  unfold record, op_, mix_comparison_field, mix_comparison_decl, product_mix_comparison_type, eq_. cbn zeta.
  destruct (product_square_hom_shape (v 4) (v 3) (v 2) (v 1)) as (a & b & s & t & shape).
  rewrite shape. reflexivity.
Qed.

Local Lemma mix_template A B : mix_sg A B = sub_sg (at_ [B; A]) (Sg First mix_fields).
Proof.
  unfold mix_sg. cbn zeta.
  change (sig First 2 [carrier; op_ (maps [v 0; v 1] (v 2));
    op_ (product_mix_inverse_type (v 0) (v 1) (v 2) (v 3));
    op_ (product_mix_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4))] [A; B] = sub_sg (at_ [B; A]) (Sg First mix_fields)).
  set (D := product_mix_inverse_type (v 0) (v 1) (v 2) (v 3)).
  set (E := product_mix_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4)).
  set (r := record [mix_map_field; carrier] (op_ (lower_ty 4 D))).
  change (sub_sg (at_ [B; A]) (Sg First
    (record [r; mix_map_field; carrier] (op_ (lower_ty 5 E)) :: r :: mix_map_field :: [carrier])) =
    sub_sg (at_ [B; A]) (Sg First mix_fields)).
  unfold r, D, E. now rewrite mix_inverse_lower, mix_inverse_record, mix_comparison_lower, mix_comparison_record.
Qed.

Local Lemma mix_inverse_head :
  of_maps mix_inverse_decl /\
  base_type mix_inverse_decl = ([resid false I_ (v 3); resid true I_ (v 2)], v 1).
Proof.
  unfold mix_inverse_decl, product_mix_inverse_type, eq_. cbn zeta.
  destruct (product_square_hom_shape (v 3) (v 2) (v 1) (v 0)) as (a & b & s & t & shape).
  rewrite shape. repeat split.
Qed.

Local Lemma mix_comparison_head :
  of_maps mix_comparison_decl /\
  base_type mix_comparison_decl = ([resid false I_ (v 4); resid true I_ (v 3)], v 2).
Proof.
  unfold mix_comparison_decl, product_mix_comparison_type, eq_. cbn zeta.
  destruct (product_square_hom_shape (v 4) (v 3) (v 2) (v 1)) as (a & b & s & t & shape).
  rewrite shape. repeat split.
Qed.

Local Lemma mix_field_placed es T R S i :
  closed es -> of_maps T -> base_type T = ([R; S], v i) -> carrier_at es i ->
  over_ctx (total entry_size es) R -> over_ctx (total entry_size es) S ->
  el_of es (target_of T) = None -> entry_ok FirstOnly [] [] None es (field T [None; None]).
Proof.
  intros closed_prefix maps_type head carrier_place R_fixed S_fixed no_el.
  apply ok_field; [exact closed_prefix|exact maps_type| | |].
  - rewrite head. cbn [fst]. now repeat constructor.
  - rewrite head. cbn [fst snd]. apply between_first; [reflexivity| |exact carrier_place].
    rewrite app_nil_r. constructor; [|constructor; [|constructor]].
    all: apply cov_fixed, fixed_over; now rewrite app_nil_r.
  - now rewrite no_el.
Qed.

Local Lemma mix_residual_weaken n lf X : wk n (resid lf I_ X) = resid lf I_ (wk n X).
Proof. unfold wk. now rewrite !ren_tm_as_sub, residual_object_substitution. Qed.

Local Lemma mix_one_field_unbased T i :
  proj_of [field T [None; None]; carrier] i = None /\
  el_of [field T [None; None]; carrier] i = None.
Proof. destruct i as [|[|i]]; reflexivity || (split; reflexivity). Qed.

Local Lemma mix_two_fields_unbased T U i :
  proj_of [field T [None; None]; field U [None; None]; carrier] i = None /\
  el_of [field T [None; None]; field U [None; None]; carrier] i = None.
Proof. destruct i as [|[|[|i]]]; reflexivity || (split; reflexivity). Qed.

Local Lemma mix_template_placed : first_or_last (Sg First mix_fields).
Proof.
  destruct mix_inverse_head as [inv_maps inv_head].
  destruct mix_comparison_head as [cmp_maps cmp_head].
  apply ordinary_signature, placed_sg.
  - unfold mix_fields. repeat apply more_entries.
    + constructor.
    + now constructor.
    + apply (mix_field_placed [carrier] mix_map_decl (v 2) (v 1) 0); try reflexivity; try exact I.
      * exact (carrier_at_prefix [] []).
      * exists (v 1). reflexivity.
      * exists (v 0). reflexivity.
    + apply (mix_field_placed [mix_map_field; carrier] mix_inverse_decl (resid false I_ (v 3))
        (resid true I_ (v 2)) 1).
      * split; reflexivity.
      * exact inv_maps.
      * exact inv_head.
      * exact (carrier_at_prefix [mix_map_field] []).
      * exists (resid false I_ (v 1)). rewrite mix_residual_weaken. reflexivity.
      * exists (resid true I_ (v 0)). rewrite mix_residual_weaken. reflexivity.
      * exact (Logic.proj2 (mix_one_field_unbased mix_map_decl (target_of mix_inverse_decl))).
    + apply (mix_field_placed [mix_inverse_field; mix_map_field; carrier] mix_comparison_decl
        (resid false I_ (v 4)) (resid true I_ (v 3)) 2).
      * exact (mix_one_field_unbased mix_map_decl (target_of mix_inverse_decl)).
      * exact cmp_maps.
      * exact cmp_head.
      * exact (carrier_at_prefix [mix_inverse_field; mix_map_field] []).
      * exists (resid false I_ (v 1)). rewrite mix_residual_weaken. reflexivity.
      * exists (resid true I_ (v 0)). rewrite mix_residual_weaken. reflexivity.
      * exact (Logic.proj2 (mix_two_fields_unbased mix_inverse_decl mix_map_decl (target_of mix_comparison_decl))).
  - repeat constructor.
  - exact (mix_two_fields_unbased mix_inverse_decl mix_map_decl (target_of mix_comparison_decl)).
Qed.

Local Lemma mix_stars_formed Σ n : derivable Σ (j_ctx (repeat star n)).
Proof.
  induction n as [|n IH].
  - eapply derive; [apply r_empty|constructor].
  - apply reflexivity_context_extend. eapply derive; [apply r_star|now constructor].
Qed.

Local Lemma mix_template_formed Σ : definitions_ok Σ -> first_signature_over Σ [star; star] mix_fields.
Proof.
  intro checked. constructor; [exact mix_template_placed|].
  change (Forall (derivable Σ) [j_ctx (mix_comparison_decl :: mix_inverse_decl :: mix_map_decl ::
    [star; star; star])]).
  constructor; [|constructor].
  assert (stars : derivable Σ (j_ctx [star; star; star])) by exact (mix_stars_formed Σ 3).
  assert (with_map : derivable Σ (j_ctx (mix_map_decl :: [star; star; star]))).
  { apply reflexivity_context_extend, maps_formation_iff.
    split; [exact stars|]. split; [now apply (variable_derivable Σ _ 0 star)|].
    constructor; [now apply (variable_derivable Σ _ 2 star)|].
    constructor; [now apply (variable_derivable Σ _ 1 star)|constructor]. }
  assert (with_inverse : derivable Σ (j_ctx (mix_inverse_decl :: mix_map_decl :: [star; star; star]))).
  { apply reflexivity_context_extend, product_mix_inverse_formed; [exact checked| | | |].
    - now apply (variable_derivable Σ _ 3 star).
    - now apply (variable_derivable Σ _ 2 star).
    - now apply (variable_derivable Σ _ 1 star).
    - exact (variable_derivable Σ _ 0 mix_map_decl with_map eq_refl). }
  apply reflexivity_context_extend, product_mix_comparison_formed; [exact checked| | | | |].
  - now apply (variable_derivable Σ _ 4 star).
  - now apply (variable_derivable Σ _ 3 star).
  - now apply (variable_derivable Σ _ 2 star).
  - exact (variable_derivable Σ _ 1 mix_map_decl with_inverse eq_refl).
  - replace (product_mix_inverse_type (v 4) (v 3) (v 2) (v 1)) with (wk_ty 1 mix_inverse_decl).
    + exact (variable_derivable Σ _ 0 mix_inverse_decl with_inverse eq_refl).
    + unfold mix_inverse_decl, wk_ty. rewrite ren_ty_as_sub, product_mix_inverse_substitution. reflexivity.
Qed.

Theorem product_mix_signature_formed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  first_signature_over Σ Γ (entries (mix_sg A B)).
Proof.
  intros checked A_typed B_typed. rewrite mix_template.
  apply (substitute_complete_signature Σ checked [star; star] Γ [B; A] First mix_fields).
  - apply substitution_iff. split; [exact (mix_stars_formed Σ 2)|].
    rewrite !arguments_ext_iff, arguments_empty_iff.
    repeat split; try assumption. exact (term_context Σ Γ A star A_typed).
  - now apply mix_template_formed.
Qed.

Local Lemma product_mix_shape A B :
  let P := mix_sg A B in
  dir_of P = First /\ sg_size P = 4 /\
  nth 3 (sg_ctx (entries P)) star = star /\
  nth 2 (sg_ctx (entries P)) star = maps [wk 1 A; wk 1 B] (var 0).
Proof. cbn zeta. rewrite mix_template. repeat split. Qed.

Local Lemma product_mix_premises Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  let P := mix_sg A B in
  Forall (derivable Σ) (j_side (s_signature P) :: sg_ok Γ P).
Proof.
  intros checked A_typed B_typed. cbn zeta.
  pose proof (product_mix_signature_formed Σ Γ A B checked A_typed B_typed) as formed.
  apply signature_over_iff in formed.
  destruct (product_mix_shape A B) as (first & _).
  destruct (mix_sg A B) as [d es]. cbn [dir_of entries] in first. now subst d.
Qed.

Theorem product_mix_object_typed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (gen (mix_sg A B) 0) star).
Proof.
  intros checked A_typed B_typed.
  pose proof (product_mix_premises Σ Γ A B checked A_typed B_typed) as premises.
  set (P := mix_sg A B) in *.
  apply (derive Σ _ (j_side (s_signature P) :: sg_ok Γ P)); [|exact premises].
  apply r_tm. cbn [rule_tm].
  destruct (product_mix_shape A B) as (_ & size & object & _).
  change (sg_size P = 4) in size. rewrite size.
  change (Some (j_side (s_signature P) :: sg_ok Γ P, (nth 3 (sg_ctx (entries P)) star)[^ []]) =
    Some (j_side (s_signature P) :: sg_ok Γ P, star)).
  change (nth 3 (sg_ctx (entries P)) star = star) in object. now rewrite object.
Qed.

Theorem product_mix_generator_typed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (gen (mix_sg A B) 1) (maps [A; B] (gen (mix_sg A B) 0))).
Proof.
  intros checked A_typed B_typed.
  pose proof (product_mix_premises Σ Γ A B checked A_typed B_typed) as premises.
  set (P := mix_sg A B) in *.
  apply (derive Σ _ (j_side (s_signature P) :: sg_ok Γ P)); [|exact premises].
  apply r_tm. cbn [rule_tm].
  destruct (product_mix_shape A B) as (_ & size & _ & multimap).
  change (sg_size P = 4) in size. rewrite size.
  change (Some (j_side (s_signature P) :: sg_ok Γ P, (nth 2 (sg_ctx (entries P)) star)[^ [gen P 0]]) =
    Some (j_side (s_signature P) :: sg_ok Γ P, maps [A; B] (gen P 0))).
  change (nth 2 (sg_ctx (entries P)) star = maps [wk 1 A; wk 1 B] (var 0)) in multimap.
  rewrite multimap.
  change (Some (j_side (s_signature P) :: sg_ok Γ P,
    maps [(wk 1 A)[! [gen P 0]]; (wk 1 B)[! [gen P 0]]] (gen P 0)) =
    Some (j_side (s_signature P) :: sg_ok Γ P, maps [A; B] (gen P 0))).
  now rewrite !drop_object_weaken.
Qed.
