From Stdlib Require Import Streams.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import SharedArgumentSubstitution SharedPullbackSignature
  SourceSubstitution StructureSourceSubstitution.
From CaTTExp.Facts Require Import ComposedOrigin PreparedOrigins SharedOperationSymbols.
Import ListNotations.

Record argument_list_view := ArgumentListView {
  terms_of_view : list tm;
  terms_at_depth : nat -> list tm
}.

Definition argument_list_view_exact view :=
  forall depth, terms_at_depth view depth = map (wk depth) (terms_of_view view).

Definition prepare_list args : argument_list_view :=
  let prepared := prepare_argument_origins args in
  ArgumentListView args (fun depth => map (fun arg => prepared_at arg depth) prepared).

Lemma prepare_list_exact args : argument_list_view_exact (prepare_list args).
Proof.
  intro depth. unfold prepare_list. cbn [terms_at_depth terms_of_view].
  rewrite <- (prepare_argument_origins_exact args) at 2.
  rewrite map_map. apply map_ext. intros. apply prepared_at_exact.
Qed.

Definition skip_list_view removed view : argument_list_view :=
  ArgumentListView (skipn removed (terms_of_view view))
    (fun depth => skipn removed (terms_at_depth view depth)).

Lemma skip_list_view_exact removed view :
  argument_list_view_exact view -> argument_list_view_exact (skip_list_view removed view).
Proof. intros correct depth. cbn [skip_list_view terms_of_view terms_at_depth]. now rewrite correct, skipn_map. Qed.

Definition prepared_lifts P args i : argument_list_view :=
  let signature := make_generator_origin P in
  let arguments := prepare_list args in
  ArgumentListView (lifts P args i)
    (fun depth => lifts (signature_at signature depth) (terms_at_depth arguments depth) i).

Lemma prepared_lifts_exact P args i : argument_list_view_exact (prepared_lifts P args i).
Proof.
  intro depth. cbn [prepared_lifts terms_at_depth terms_of_view].
  rewrite signature_at_exact, prepare_list_exact.
  unfold lifts. rewrite map_map. apply map_ext. reflexivity.
Qed.

Local Definition delay_scope := @SharedOperationSymbols.delay (tel * ty * tm).
Local Definition force_scope := @SharedOperationSymbols.force (tel * ty * tm).

Definition scoped_contraction_template P sigma C Y :=
  let signature := make_generator_origin P in
  let sigma_view := prepare_list sigma in
  tabulate (fun depth => delay_scope (fun _ => (
    eMor (signature_at signature depth) (terms_at_depth sigma_view depth),
    ren_ty (wk_in (sg_size P + sg_mor P) depth) C,
    id_ob (prepared_at Y depth)))) 0.

Lemma scoped_contraction_template_exact P sigma C Y depth :
  force_scope (Str_nth depth (scoped_contraction_template P sigma C Y)) =
    (eMor (wk_sg depth P) (map (wk depth) sigma),
     ren_ty (wk_in (sg_size P + sg_mor P) depth) C,
     id_ob (wk depth (original_argument Y))).
Proof.
  unfold scoped_contraction_template.
  rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_0_r.
  cbn [force_scope delay_scope SharedOperationSymbols.force SharedOperationSymbols.delay].
  now rewrite signature_at_exact, prepare_list_exact, prepared_at_exact.
Qed.

Definition apply_contraction_template template depth args :=
  let '(E, C, point) := force_scope (Str_nth depth template) in con E C point args.

Lemma apply_contraction_template_exact P sigma C Y depth args :
  apply_contraction_template (scoped_contraction_template P sigma C Y) depth args =
    con (eMor (wk_sg depth P) (map (wk depth) sigma))
      (ren_ty (wk_in (sg_size P + sg_mor P) depth) C)
      (id_ob (wk depth (original_argument Y))) args.
Proof. unfold apply_contraction_template. now rewrite scoped_contraction_template_exact. Qed.

Local Definition contraction_with_args t args :=
  match t with
  | con motive C point _ => con motive C point args
  | _ => t
  end.

Local Lemma contraction_with_shifted_args P sigma C Y depth args :
  apply_contraction_template (scoped_contraction_template P sigma C Y) depth args =
  contraction_with_args (wk depth (con (eMor P sigma) C (id_ob (original_argument Y)) [])) args.
Proof. rewrite apply_contraction_template_exact. reflexivity. Qed.

Local Lemma weaken_contraction_with_args depth t args :
  wk depth (contraction_with_args t args) =
  contraction_with_args (wk depth t) (map (wk depth) args).
Proof. now destruct t. Qed.

Local Lemma weaken_applied_contraction_template P sigma C Y depth extra args :
  wk extra (apply_contraction_template (scoped_contraction_template P sigma C Y) depth args) =
  apply_contraction_template (scoped_contraction_template P sigma C Y) (extra + depth) (map (wk extra) args).
Proof.
  now rewrite !contraction_with_shifted_args, weaken_contraction_with_args, wk_add.
Qed.

Definition prepared_open_contraction P sigma C Y template (depth : nat) (args : list tm)
    (template_exact : forall offset xs, apply_contraction_template template offset xs =
      apply_contraction_template (scoped_contraction_template P sigma C Y) offset xs)
    : prepared_argument.
Proof.
  refine (PreparedArgument (apply_contraction_template template depth args)
    (tabulate (fun extra => delay_term (fun _ => apply_contraction_template template (extra + depth)
      (map (wk extra) args))) 1) _).
  intro n. rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_1_r.
  change (apply_contraction_template template (S n + depth) (map (wk (S n)) args) =
    wk (S n) (apply_contraction_template template depth args)).
  rewrite !template_exact. symmetry. apply weaken_applied_contraction_template.
Defined.

Lemma prepared_open_contraction_exact P sigma C Y template depth args template_exact :
  original_argument (prepared_open_contraction P sigma C Y template depth args template_exact) =
  apply_contraction_template template depth args.
Proof. reflexivity. Qed.

Definition prepare_contraction P sigma C Y template (h tau : argument_list_view)
    (template_exact : forall depth args, apply_contraction_template template depth args =
      apply_contraction_template (scoped_contraction_template P sigma C Y) depth args)
    (h_exact : argument_list_view_exact h) (tau_exact : argument_list_view_exact tau)
    : prepared_argument.
Proof.
  refine (PreparedArgument
    (con (eMor P sigma) C (id_ob (original_argument Y)) (terms_of_view h ++ terms_of_view tau))
    (tabulate (fun depth => delay_term (fun _ => apply_contraction_template template depth
      (terms_at_depth h depth ++ terms_at_depth tau depth))) 1) _).
  intro depth.
  rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_1_r.
  change (apply_contraction_template template (S depth)
      (terms_at_depth h (S depth) ++ terms_at_depth tau (S depth)) =
    wk (S depth) (con (eMor P sigma) C (id_ob (original_argument Y))
      (terms_of_view h ++ terms_of_view tau))).
  rewrite template_exact, apply_contraction_template_exact, h_exact, tau_exact, <- map_app.
  reflexivity.
Defined.
Definition certified_list := {v : argument_list_view | argument_list_view_exact v}.

Definition raw_list (view : certified_list) := terms_of_view (proj1_sig view).
Definition list_at_depth (view : certified_list) depth := terms_at_depth (proj1_sig view) depth.

Definition prepare_terms args : certified_list := exist _ (prepare_list args) (prepare_list_exact args).
Definition prepare_lift_terms P args i : certified_list := exist _ (prepared_lifts P args i) (prepared_lifts_exact P args i).

Definition skip_view count (view : certified_list) : certified_list :=
  exist _ (skip_list_view count (proj1_sig view)) (skip_list_view_exact count (proj1_sig view) (proj2_sig view)).

Lemma skip_view_exact count view : raw_list (skip_view count view) = skipn count (raw_list view).
Proof. reflexivity. Qed.

Lemma list_at_depth_exact view depth : list_at_depth view depth = map (wk depth) (raw_list view).
Proof. apply (proj2_sig view). Qed.
