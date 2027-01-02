(* Complete a shortened absolute cell model by repeating its terminal cell and identity. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta
  AbsolutePositiveDiagonalComparison ConeSubstitution DirectedIdentityTyping PasteSubstitution SourceSubstitution ReflexivityEquality ResultTypeFormation RuleWidths SubstitutionJudgment.
Import ListNotations.

Definition absolute_repeat_terminal g n C args :=
  let s := tl args in
  let x := hd (var 0) args in
  let H := view ((absolute_parallel_first_ty g n C)[^ s]) in
  let i := term (idc (Cel H x)) in
  i::i::x::x::s.

Theorem absolute_repeat_terminal_typed Sigma Gamma g n C args :
  definitions_ok Sigma -> g <= 1 -> 0 < n ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries (cell_sg g n C)))) ->
  derivable Sigma (j_args Gamma (absolute_repeat_terminal g n C args)
    (sg_ctx (entries (parallel_sg g (S (S n)) C)))).
Proof.
  intros checked gap positive model.
  rewrite absolute_cell_entries in model.
  destruct args as [|x s].
  { pose proof (arguments_length _ _ _ _ model) as impossible. cbn [sg_ctx length] in impossible.
    discriminate. }
  change (derivable Sigma (j_args Gamma (x::s)
    (absolute_parallel_first_ty g n C :: sg_ctx (entries (parallel_sg g n C))))) in model.
  apply arguments_ext_iff in model as [prefix typed].
  pose proof (arguments_length _ _ _ _ prefix) as width.
  rewrite sg_ctx_length in width.
  change (length s = sg_size (parallel_sg g n C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  set (W := at_ s (2*n)).
  set (ep := fun i => (at_ s (2*n-1-2*i),at_ s (2*n-2-2*i))).
  assert (instance : (absolute_parallel_first_ty g n C)[^s] = level_ty g n W C ep)
    by (unfold W, ep; now apply AbsolutePositiveDelta.parallel_first_instance).
  set (H := Hom (Some ([W],C)) g (map (fun j => (To,fst (ep j),snd (ep j))) (seq 0 n))).
  assert (raw : level_ty g n W C ep = ty_of H) by apply AbsolutePositiveDelta.directed_level_hom.
  assert (viewed : view ((absolute_parallel_first_ty g n C)[^s]) = H).
  { rewrite instance,raw. apply ReflexivityEquality.positive_view_ty_of.
    unfold H,dim. cbn [faces]. rewrite length_map,length_seq. lia. }
  pose proof typed as x_typed. rewrite instance,raw in x_typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x_typed)) as formed.
  assert (directed : all_to (ty_of H)).
  { rewrite <- raw. apply AbsolutePositiveDelta.directed_level_all_to. }
  pose proof (unary_directed_identity_typed Sigma Gamma W C g _ x directed gap formed x_typed) as identity.
  unfold absolute_repeat_terminal. cbn [hd tl]. rewrite viewed.
  apply AbsolutePositiveDelta.pair_arguments.
  - now apply AbsolutePositiveDelta.pair_arguments.
  - rewrite AbsolutePositiveDelta.prefixed_level_instance by exact width. rewrite instance,raw. exact identity.
  - rewrite AbsolutePositiveDelta.prefixed_level_instance by exact width. rewrite instance,raw. exact identity.
Qed.

Lemma absolute_cell_size g n C : sg_size (cell_sg g n C) = S (1+2*n).
Proof.
  unfold sg_size at 1. rewrite absolute_cell_entries.
  change (S (sg_size (parallel_sg g n C)) = S (1+2*n)).
  rewrite AbsoluteParallelTyping.parallel_size. lia.
Qed.

Lemma absolute_cell_gens g n C :
  gens (cell_sg g n C) = gen (cell_sg g n C) (2*n+1) :: absolute_cell_prefix g n C.
Proof.
  unfold gens, absolute_cell_prefix. rewrite absolute_cell_size, seq_S, rev_app_distr.
  cbn [rev map app]. now replace (0+(1+2*n)) with (2*n+1) by lia.
Qed.

Lemma absolute_repeat_terminal_gens g n C :
  0 < n ->
  absolute_repeat_terminal g n C (gens (cell_sg g n C)) =
    AbsolutePositiveDiagonalComparison.raw_diagonal_args g n C.
Proof.
  intros positive. rewrite absolute_cell_gens.
  unfold absolute_repeat_terminal. cbn [hd tl].
  rewrite AbsolutePositiveDelta.parallel_first_instance by apply AbsolutePositiveDelta.gen_prefix_length.
  rewrite AbsolutePositiveDelta.nth_cell_prefix by lia.
  replace (2*n-2*n) with 0 by lia.
  assert (levels : level_ty g n (gen (cell_sg g n C) 0) C
      (fun j => (at_ (absolute_cell_prefix g n C) (2*n-1-2*j),
                 at_ (absolute_cell_prefix g n C) (2*n-2-2*j))) =
    level_ty g n (gen (cell_sg g n C) 0) C (ends g n C)).
  { apply AbsoluteParallelSyntax.absolute_parallel_level_ext.
    intros j inside. exact (AbsolutePositiveDelta.prefix_at_ends g n C j inside). }
  rewrite levels. destruct n; [lia|reflexivity].
Qed.

Lemma absolute_repeat_terminal_substitution rho g n C args :
  length args = S (1+2*n) ->
  sub_args rho (absolute_repeat_terminal g n C args) =
    absolute_repeat_terminal g n (sub rho C) (sub_args rho args).
Proof.
  destruct args as [|x s]; [discriminate|].
  cbn [length]. intro width. injection width as width.
  unfold absolute_repeat_terminal. cbn [tl hd sub_args map].
  change (term (ConeSubstitution.sub_cel rho
      (idc (Cel (view ((absolute_parallel_first_ty g n C)[^s])) x))) ::
    term (ConeSubstitution.sub_cel rho
      (idc (Cel (view ((absolute_parallel_first_ty g n C)[^s])) x))) ::
    sub rho x :: sub rho x :: sub_args rho s =
    absolute_repeat_terminal g n (sub rho C) (sub rho x :: sub_args rho s)).
  rewrite AbsolutePositiveDelta.absolute_idc_substitution.
  unfold ConeSubstitution.sub_cel. cbn [hom_of term].
  rewrite <- view_substitution.
  assert (mapped : length (sub_args rho s) = 1+2*n) by
    (unfold sub_args; now rewrite length_map).
  assert (level_sub :
    sub_ty rho ((absolute_parallel_first_ty g n C)[^s]) =
      (absolute_parallel_first_ty g n (sub rho C))[^sub_args rho s]).
  { rewrite !AbsolutePositiveDelta.parallel_first_instance by assumption.
    rewrite AbsoluteParallelSyntax.level_type_substitution, SourceSubstitution.at_sub_args by lia.
    apply AbsoluteParallelSyntax.absolute_parallel_level_ext.
    intros i inside. cbn [fst snd]. now rewrite !SourceSubstitution.at_sub_args by lia. }
  now rewrite level_sub.
Qed.
