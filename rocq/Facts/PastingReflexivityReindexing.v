(* A canonical reflexivity coherence stores its point, its output, and
   its inputs in newest-first order. Reflecting the inputs reindexes
   those bound object names and permutes their actual arguments. *)
From CaTTExp.Kernel Require Import Coherence Equal Rules.
From CaTTExp.Facts Require Import ContractionJoining ContractionReflexivityTyping Equality
  PastingDuality PastingOrientedContractions PastingVariableAnnotations ReflexivityDirected ReflexivityTemplate
  RenamingSyntax.
Import ListNotations.

(* Read only the input arity and the kinds of successive faces. Kinds
   are newest first, just like the closed template's arguments. *)
Local Fixpoint reflexivity_shape_of A : option nat * list kind :=
  match A with
  | star => (None, [])
  | maps xs _ => (Some (length xs), [])
  | cell k _ B _ _ =>
      let '(arity, kinds) := reflexivity_shape_of B in (arity, k :: kinds)
  end.

Local Definition hom_reflexivity_shape H :=
  (option_map (fun p => length (fst p)) (base_of H),
    rev (map (fun p => fst (fst p)) (faces H))).

Local Definition canonical_shape_hom shape g :=
  let '(arity, kinds) := shape in
  Hom (option_map (fun n => (repeat (var 0) n, var 0)) arity) g
    (map (fun k => (k, var 0, var 0)) (rev kinds)).

Local Lemma shape_of_view A : reflexivity_shape_of A = hom_reflexivity_shape (view A).
Proof.
  induction A as [|xs Z|k g B IH t u]; [reflexivity|reflexivity|].
  cbn [reflexivity_shape_of]; rewrite IH.
  unfold hom_reflexivity_shape; cbn [view base_of faces].
  now rewrite map_app, rev_app_distr.
Qed.

Local Lemma shape_of_type H : reflexivity_shape_of (ty_of H) = hom_reflexivity_shape H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k x] y] fs IH] using rev_ind.
  - destruct base as [[xs Z]|]; reflexivity.
  - change (Hom base g (fs ++ [(k,x,y)])) with (with_face (Hom base g fs) k x y).
    rewrite reflexivity_type_add_face. cbn [reflexivity_shape_of]. rewrite IH.
    unfold hom_reflexivity_shape; cbn [with_face base_of faces].
    now rewrite map_app, rev_app_distr.
Qed.

Local Lemma shape_of_renaming f A :
  reflexivity_shape_of (ren_ty f A) = reflexivity_shape_of A.
Proof.
  induction A as [|xs Z|k g B IH t u]; [reflexivity| |].
  - change ((Some (length (map (ren f) xs)), nil (A := kind)) = (Some (length xs), nil (A := kind))).
    now rewrite length_map.
  - change (reflexivity_shape_of (cell k g (ren_ty f B) (ren f t) (ren f u)) =
      reflexivity_shape_of (cell k g B t u)).
    cbn [reflexivity_shape_of]. now rewrite IH.
Qed.

Local Lemma shape_of_orientation sym A :
  reflexivity_shape_of (orient_free_ty sym A) = reflexivity_shape_of A.
Proof.
  induction A as [|xs Z|k g B IH t u]; cbn [orient_free_ty reflexivity_shape_of]; [reflexivity| |].
  - destruct sym; cbn [orient_inputs]; now rewrite ?length_rev, length_map.
  - now rewrite IH.
Qed.

Local Lemma shape_levels A : length (snd (reflexivity_shape_of A)) = levels A.
Proof.
  induction A as [|xs Z|k g B IH t u]; [reflexivity|reflexivity|].
  cbn [reflexivity_shape_of levels]. destruct (reflexivity_shape_of B); cbn [snd length] in *.
  now rewrite IH.
Qed.

Local Definition pair_exchange sym (arity : option nat) depth :=
  match arity, depth with
  | None, 0 => false
  | _, _ => exchange_faces sym depth
  end.

Local Lemma pair_exchange_type sym A :
  pair_exchange sym (fst (reflexivity_shape_of A)) (length (snd (reflexivity_shape_of A))) =
  orient_exchanges sym A.
Proof.
  rewrite shape_levels. destruct A as [|xs Z|k g B t u]; [reflexivity|reflexivity|].
  cbn [reflexivity_shape_of levels orient_exchanges].
  destruct (reflexivity_shape_of B) as [[n|] kinds]; reflexivity.
Qed.

Local Fixpoint reindex_shape_args {A} sym (arity : option nat) (kinds : list kind)
  (args : list A) : list A :=
  match kinds with
  | [] =>
      match sym, arity, args with
      | Mirror, Some _, output :: ins => output :: rev ins
      | _, _, _ => args
      end
  | _ :: kinds' =>
      match args with
      | y :: x :: rest =>
          let rest' := reindex_shape_args sym arity kinds' rest in
          if pair_exchange sym arity (length kinds') then x :: y :: rest' else y :: x :: rest'
      | _ => args
      end
  end.

Local Definition reindex_all_reflexivity_args {A} sym shape (args : list A) :=
  match args with
  | point :: rest => point :: reindex_shape_args sym (fst shape) (snd shape) rest
  | [] => []
  end.

Local Lemma reindex_shape_args_map {A B} sym arity kinds (f : A -> B) args :
  reindex_shape_args sym arity kinds (map f args) = map f (reindex_shape_args sym arity kinds args).
Proof.
  revert args. induction kinds as [|k kinds IH]; intros args.
  - destruct sym, arity, args; cbn [map reindex_shape_args]; try reflexivity.
    now rewrite map_rev.
  - destruct args as [|y [|x rest]]; cbn [map reindex_shape_args]; try reflexivity.
    destruct (pair_exchange sym arity (length kinds)); cbn [map]; now rewrite IH.
Qed.

Local Lemma reindex_all_args_map {A B} sym shape (f : A -> B) args :
  reindex_all_reflexivity_args sym shape (map f args) =
  map f (reindex_all_reflexivity_args sym shape args).
Proof. destruct args; cbn [map reindex_all_reflexivity_args]; [reflexivity|now rewrite reindex_shape_args_map]. Qed.

Local Lemma hom_shape_add_face H k t u :
  hom_reflexivity_shape (with_face H k t u) =
  let '(arity, kinds) := hom_reflexivity_shape H in (arity, k :: kinds).
Proof.
  unfold hom_reflexivity_shape; cbn [with_face base_of faces].
  now rewrite map_app, rev_app_distr.
Qed.

Local Lemma canonical_shape_add_face H k t u g :
  canonical_shape_hom (hom_reflexivity_shape (with_face H k t u)) g =
  with_face (canonical_shape_hom (hom_reflexivity_shape H) g) k (var 0) (var 0).
Proof.
  rewrite hom_shape_add_face. destruct (hom_reflexivity_shape H) as [arity kinds].
  cbn [canonical_shape_hom rev with_face base_of gap_of faces].
  now rewrite map_app.
Qed.

Local Lemma canonical_shape_generic H :
  let canonical := canonical_shape_hom (hom_reflexivity_shape H) (gap_of H) in
  generic 0 canonical = generic 0 H /\
  generic_ctx 0 canonical = generic_ctx 0 H /\
  shape_size canonical = shape_size H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k x] y] fs IH] using rev_ind.
  - destruct base as [[xs Z]|]; [|repeat split].
    unfold hom_reflexivity_shape, canonical_shape_hom, generic, generic_ctx, shape_size.
    cbn [base_of faces gap_of option_map inputs fst]. now rewrite repeat_length.
  - change (Hom base g (fs ++ [(k,x,y)])) with (with_face (Hom base g fs) k x y).
    cbv zeta in *. destruct IH as (generic_eq & context_eq & size_eq).
    rewrite canonical_shape_add_face, !reflexivity_generic_add_face,
      !reflexivity_generic_context_add_face, !reflexivity_generic_size_add_face.
    cbn [with_face gap_of] in *.
    now rewrite generic_eq, context_eq, size_eq.
Qed.

Local Lemma canonical_reflexivity_template H :
  let canonical := canonical_shape_hom (hom_reflexivity_shape H) (gap_of H) in
  reflexivity_context canonical = reflexivity_context H /\
  reflexivity_result canonical = reflexivity_result H.
Proof.
  cbv zeta. pose proof (canonical_shape_generic H) as found. cbv zeta in found.
  destruct found as (same & context_eq & size_eq).
  unfold reflexivity_context, reflexivity_result, reflexivity_shape_context, reflexivity_shape_type.
  rewrite context_eq, size_eq, same. split; [reflexivity|].
  destruct (hom_reflexivity_shape H); reflexivity.
Qed.

Local Lemma generic_hom_shape H :
  hom_reflexivity_shape (generic 0 H) = hom_reflexivity_shape H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k x] y] fs IH] using rev_ind.
  - destruct base as [[xs Z]|]; [|reflexivity].
    unfold hom_reflexivity_shape, generic; cbn [base_of inputs option_map fst].
    unfold vs. now rewrite length_map, length_seq.
  - change (Hom base g (fs ++ [(k,x,y)])) with (with_face (Hom base g fs) k x y).
    now rewrite reflexivity_generic_add_face, !hom_shape_add_face, IH.
Qed.

Local Lemma reflexivity_base_shape H :
  reflexivity_shape_of (wk_ty 1 (reflexivity_shape_type H)) = hom_reflexivity_shape H.
Proof.
  unfold wk_ty, reflexivity_shape_type, lower_ty.
  now rewrite !shape_of_renaming, shape_of_type, generic_hom_shape.
Qed.

Local Lemma reflexivity_arity A :
  declaration_arity A = match fst (reflexivity_shape_of A) with Some n => n | None => 0 end.
Proof.
  rewrite shape_of_view. unfold declaration_arity, inputs, hom_reflexivity_shape.
  now destruct (base_of (view A)) as [[xs Z]|].
Qed.

(* Both recognition and reconstruction use the same canonical template,
   independently of its number of lower faces. *)
Local Definition reflexivity_reindex_plan sym D A :=
  match A with
  | cell Eq g B _ _ =>
      let shape := reflexivity_shape_of B in
      let source := canonical_shape_hom shape (orient_gap sym (declaration_arity B) g) in
      if leqb eqty D (map (orient_free_ty sym) (reflexivity_context source)) &&
         eqty A (orient_free_ty sym (reflexivity_result source))
      then Some (canonical_shape_hom shape g, shape)
      else None
  | _ => None
  end.

Definition reindex_reflexivity_template sym D A D' A' (s : list tm) :=
  match reflexivity_reindex_plan sym D A with
  | Some (H, shape) =>
      coh (reflexivity_context H) (reflexivity_result H) (reindex_all_reflexivity_args sym shape s)
  | None => coh D' A' s
  end.

Fixpoint reindex_reflexivity_tm sym t :=
  match t with
  | coh D A s => reindex_reflexivity_template sym D A
      (map (reindex_reflexivity_ty sym) D) (reindex_reflexivity_ty sym A)
      (map (reindex_reflexivity_tm sym) s)
  | _ => t
  end
with reindex_reflexivity_ty sym A :=
  match A with
  | star => star
  | maps xs Z => maps (map (reindex_reflexivity_tm sym) xs) (reindex_reflexivity_tm sym Z)
  | cell k g B x y => cell k g (reindex_reflexivity_ty sym B)
      (reindex_reflexivity_tm sym x) (reindex_reflexivity_tm sym y)
  end.

Definition orient_reindexed_tm sym t := reindex_reflexivity_tm sym (orient_free_tm sym t).
Definition orient_reindexed_ty sym A := reindex_reflexivity_ty sym (orient_free_ty sym A).

Local Lemma reindex_template_substitution sym D A D' A' s f :
  reindex_reflexivity_template sym D A D' A' (map (sub f) s) =
  sub f (reindex_reflexivity_template sym D A D' A' s).
Proof.
  unfold reindex_reflexivity_template.
  destruct (reflexivity_reindex_plan sym D A) as [[H shape]|]; [now rewrite reindex_all_args_map|reflexivity].
Qed.

Section ReindexSubstitution.
Context (sym : pasting_symmetry) (f : nat -> tm).

Local Fixpoint reindex_tm_substitution t (free : operation_free t) {struct free} :
  reindex_reflexivity_tm sym (sub f t) =
  sub (fun x => reindex_reflexivity_tm sym (f x)) (reindex_reflexivity_tm sym t)
with reindex_ty_substitution A (free : operation_free_ty A) {struct free} :
  reindex_reflexivity_ty sym (sub_ty f A) =
  sub_ty (fun x => reindex_reflexivity_tm sym (f x)) (reindex_reflexivity_ty sym A).
Proof.
  - destruct free as [x|D A s _ _ args]; [reflexivity|].
    cbn [sub tr_tm reindex_reflexivity_tm]. rewrite <- reindex_template_substitution.
    f_equal. induction args as [|t s free _ tail]; [reflexivity|].
    cbn [map]. now rewrite (reindex_tm_substitution t free), tail.
  - destruct free as [|Xs Y args target|k g B x y base source target]; [reflexivity| |].
    + change (maps (map (reindex_reflexivity_tm sym) (map (sub f) Xs))
        (reindex_reflexivity_tm sym (sub f Y)) =
        maps (map (sub (fun x => reindex_reflexivity_tm sym (f x)))
          (map (reindex_reflexivity_tm sym) Xs))
          (sub (fun x => reindex_reflexivity_tm sym (f x)) (reindex_reflexivity_tm sym Y))).
      rewrite (reindex_tm_substitution Y target). f_equal.
      induction args as [|t s free _ tail]; cbn [map]; [reflexivity|].
      now rewrite (reindex_tm_substitution t free), tail.
    + change
        (cell k g (reindex_reflexivity_ty sym (sub_ty f B))
          (reindex_reflexivity_tm sym (sub f x)) (reindex_reflexivity_tm sym (sub f y)) =
         cell k g (sub_ty (fun i => reindex_reflexivity_tm sym (f i)) (reindex_reflexivity_ty sym B))
           (sub (fun i => reindex_reflexivity_tm sym (f i)) (reindex_reflexivity_tm sym x))
           (sub (fun i => reindex_reflexivity_tm sym (f i)) (reindex_reflexivity_tm sym y))).
      now rewrite (reindex_ty_substitution B base), (reindex_tm_substitution x source),
        (reindex_tm_substitution y target).
Qed.
End ReindexSubstitution.

Local Lemma orient_inputs_forall {A} sym (P : A -> Prop) xs :
  Forall P xs -> Forall P (orient_inputs sym xs).
Proof. destruct sym; cbn [orient_inputs]; [tauto|apply Forall_rev]. Qed.

Section OrientationFree.
Context (sym : pasting_symmetry).

Local Fixpoint oriented_free_term t (free : operation_free t) {struct free} :
  operation_free (orient_free_tm sym t)
with oriented_free_type A (free : operation_free_ty A) {struct free} :
  operation_free_ty (orient_free_ty sym A).
Proof.
  - destruct free as [x|D A s declarations annotation args]; [constructor|].
    cbn [orient_free_tm]. constructor.
    + induction declarations; cbn [map]; constructor.
      * now apply oriented_free_type.
      * exact IHdeclarations.
    + now apply oriented_free_type.
    + induction args; cbn [map]; constructor.
      * now apply oriented_free_term.
      * exact IHargs.
  - destruct free as [|Xs Y args target|k g A x y base source target]; [constructor| |].
    + cbn [orient_free_ty]. constructor.
      * apply orient_inputs_forall. induction args; cbn [map]; constructor.
        -- now apply oriented_free_term.
        -- exact IHargs.
      * now apply oriented_free_term.
    + cbn [orient_free_ty]. destruct (orient_exchanges sym A);
        constructor; auto using oriented_free_type, oriented_free_term.
Qed.
End OrientationFree.

Theorem orient_reindexed_term_substitution sym f t :
  operation_free t ->
  orient_reindexed_tm sym (sub f t) =
  sub (fun x => orient_reindexed_tm sym (f x)) (orient_reindexed_tm sym t).
Proof.
  intros free. unfold orient_reindexed_tm.
  rewrite orient_free_term_substitution by exact free.
  apply reindex_tm_substitution, oriented_free_term, free.
Qed.

Theorem orient_reindexed_type_substitution sym f A :
  operation_free_ty A ->
  orient_reindexed_ty sym (sub_ty f A) =
  sub_ty (fun x => orient_reindexed_tm sym (f x)) (orient_reindexed_ty sym A).
Proof.
  intros free. unfold orient_reindexed_ty, orient_reindexed_tm.
  rewrite orient_free_type_substitution by exact free.
  apply reindex_ty_substitution, oriented_free_type, free.
Qed.

Local Lemma reindexed_variable sym x : orient_reindexed_tm sym (var x) = var x.
Proof. reflexivity. Qed.

Local Lemma reindexed_variable_inversion sym t x :
  orient_reindexed_tm sym t = var x -> t = var x.
Proof.
  destruct t; unfold orient_reindexed_tm; cbn [orient_free_tm reindex_reflexivity_tm];
    try discriminate; [now intros ->|].
  unfold reindex_reflexivity_template.
  now destruct reflexivity_reindex_plan as [[H shape]|].
Qed.

Local Lemma reindex_variable_annotation sym A :
  variable_annotation A ->
  reindex_reflexivity_ty sym (orient_declaration sym A) = orient_declaration sym A.
Proof.
  induction A as [|xs Z|k g B IH x y]; [reflexivity| |].
  - intros (inputs & output & -> & ->).
    cbn [orient_declaration reindex_reflexivity_ty].
    rewrite PastingOrientedContractions.orient_inputs_map, map_map. reflexivity.
  - destruct x, y; try contradiction. intros [_ annotated].
    specialize (IH annotated).
    assert (cell_vars : forall j C a b,
      reindex_reflexivity_ty sym (cell k j C (var a) (var b)) =
      cell k j (reindex_reflexivity_ty sym C) (var a) (var b)) by reflexivity.
    destruct B as [|xs Z|q h B t u]; [reflexivity| |].
    + rewrite PastingDuality.orient_declaration_cell by discriminate.
      destruct (exchange_faces sym (levels (maps xs Z))); now rewrite cell_vars, IH.
    + rewrite PastingDuality.orient_declaration_cell by discriminate.
      destruct (exchange_faces sym (levels (cell q h B t u))); now rewrite cell_vars, IH.
Qed.

Local Lemma reindexed_variable_annotation sym A :
  variable_annotation A -> orient_reindexed_ty sym A = orient_declaration sym A.
Proof.
  intros annotated. unfold orient_reindexed_ty.
  rewrite PastingOrientedContractions.orient_variable_annotation by exact annotated.
  now apply reindex_variable_annotation.
Qed.

Local Lemma reindexed_dimension sym A :
  contraction_dimension (orient_reindexed_ty sym A) = contraction_dimension A.
Proof.
  assert (reindex_dimension : forall B, contraction_dimension (reindex_reflexivity_ty sym B) =
        contraction_dimension B).
  { induction B; cbn [reindex_reflexivity_ty contraction_dimension]; congruence. }
  unfold orient_reindexed_ty.
  now rewrite reindex_dimension, PastingOrientedContractions.orient_free_dimension.
Qed.

Local Lemma reindexed_is_eq sym A :
  is_eq (orient_reindexed_ty sym A) <-> is_eq A.
Proof. now destruct A. Qed.

Local Lemma reflexivity_template_selected sym H :
  (sym = Mirror -> gap_of H <= length (inputs H)) ->
  reflexivity_reindex_plan sym (map (orient_free_ty sym) (reflexivity_context H))
    (orient_free_ty sym (reflexivity_result H)) =
  Some (canonical_shape_hom (hom_reflexivity_shape H)
    (orient_gap sym (length (inputs H)) (gap_of H)), hom_reflexivity_shape H).
Proof.
  intros bounded.
  set (B := wk_ty 1 (reflexivity_shape_type H)).
  set (target := orient_free_ty sym (reflexivity_result H)).
  assert (shape : reflexivity_shape_of (orient_free_ty sym B) = hom_reflexivity_shape H)
    by (unfold B; now rewrite shape_of_orientation, reflexivity_base_shape).
  assert (arity : declaration_arity (orient_free_ty sym B) = length (inputs H)).
  { rewrite reflexivity_arity, shape. unfold hom_reflexivity_shape, inputs.
    now destruct (base_of H) as [[xs Z]|]. }
  assert (old_arity : declaration_arity B = length (inputs H)).
  { unfold B. rewrite reflexivity_arity, reflexivity_base_shape. unfold hom_reflexivity_shape, inputs.
    now destruct (base_of H) as [[xs Z]|]. }
  assert (annotation : target = cell Eq (orient_gap sym (length (inputs H)) (gap_of H))
    (orient_free_ty sym B) (var 0) (var 0)).
  { unfold target, reflexivity_result. fold B. cbn [orient_free_ty]. rewrite old_arity.
    now destruct (orient_exchanges sym B). }
  assert (gap_inverse : orient_gap sym (length (inputs H))
    (orient_gap sym (length (inputs H)) (gap_of H)) = gap_of H)
    by (destruct sym; [reflexivity|specialize (bounded eq_refl); cbn [orient_gap]; lia]).
  pose proof (canonical_reflexivity_template H) as [context_eq result_eq].
  cbv zeta in *.
  unfold reflexivity_reindex_plan. rewrite annotation, shape.
  rewrite arity, gap_inverse, context_eq, result_eq.
  rewrite <- annotation.
  rewrite (Logic.proj2 (leqb_eq eqty eqty_eq _ _) eq_refl),
    (Logic.proj2 (eqty_eq _ _) eq_refl).
  reflexivity.
Qed.

Local Lemma view_shape_args_cell k g B t u :
  shape_args (view (cell k g B t u)) = shape_args (view B) ++ [t;u].
Proof.
  unfold shape_args, face_args. cbn [view base_of faces].
  now rewrite flat_map_app, <- app_assoc.
Qed.

Local Lemma reindexed_cell_type sym k g B t u :
  orient_reindexed_ty sym (cell k g B t u) =
  cell k (orient_gap sym (declaration_arity B) g) (orient_reindexed_ty sym B)
    (if orient_exchanges sym B then orient_reindexed_tm sym u else orient_reindexed_tm sym t)
    (if orient_exchanges sym B then orient_reindexed_tm sym t else orient_reindexed_tm sym u).
Proof.
  unfold orient_reindexed_ty, orient_reindexed_tm. cbn [orient_free_ty reindex_reflexivity_ty].
  now destruct (orient_exchanges sym B).
Qed.

Local Lemma reindexed_shape_args sym A :
  reindex_shape_args sym (fst (reflexivity_shape_of A)) (snd (reflexivity_shape_of A))
    (map (orient_reindexed_tm sym) (rev (shape_args (view A)))) =
  rev (shape_args (view (orient_reindexed_ty sym A))).
Proof.
  induction A as [|xs Z|k g B IH t u].
  - now destruct sym.
  - change (reindex_shape_args sym (Some (length xs)) []
      (map (orient_reindexed_tm sym) (rev ((xs ++ [Z]) ++ []))) =
      rev (shape_args (view (orient_reindexed_ty sym (maps xs Z))))).
    rewrite app_nil_r, rev_app_distr. cbn [rev map].
    unfold orient_reindexed_ty. cbn [orient_free_ty reindex_reflexivity_ty].
    change (reindex_shape_args sym (Some (length xs)) []
      (orient_reindexed_tm sym Z :: map (orient_reindexed_tm sym) (rev xs)) =
      rev ((map (reindex_reflexivity_tm sym)
        (orient_inputs sym (map (orient_free_tm sym) xs)) ++ [orient_reindexed_tm sym Z]) ++ [])).
    rewrite app_nil_r, rev_app_distr. cbn [rev app].
    destruct sym; cbn [reindex_shape_args orient_inputs];
      now rewrite !map_rev, ?rev_involutive, !map_map.
  - rewrite view_shape_args_cell, rev_app_distr. cbn [rev app map].
    rewrite reindexed_cell_type, view_shape_args_cell, rev_app_distr. cbn [rev app].
    rewrite <- (pair_exchange_type sym B).
    destruct (reflexivity_shape_of B) as [arity kinds] eqn:shape.
    cbn [reflexivity_shape_of fst snd] in *. rewrite shape. cbn [fst snd reindex_shape_args].
    rewrite IH. now destruct (pair_exchange sym arity (length kinds)).
Qed.

Local Lemma reindexed_shape_of sym A :
  reflexivity_shape_of (orient_reindexed_ty sym A) = reflexivity_shape_of A.
Proof.
  assert (shape_pass : forall B, reflexivity_shape_of (reindex_reflexivity_ty sym B) = reflexivity_shape_of B).
  { induction B; cbn [reflexivity_shape_of reindex_reflexivity_ty]; [reflexivity|now rewrite length_map|now rewrite IHB]. }
  unfold orient_reindexed_ty. now rewrite shape_pass, shape_of_orientation.
Qed.

Local Lemma refl_at_in_explicit_gap g B u :
  (faces (view B) <> [] -> gap_of (view B) = g) ->
  refl_at g B u = refl (set_gap g (view B)) u.
Proof.
  intros compatible. unfold refl_at.
  destruct (view B) as [base h fs]. cbn [faces gap_of] in *.
  destruct fs; [reflexivity|]. now rewrite (compatible ltac:(discriminate)).
Qed.

Local Lemma faces_nonempty_cell k g B x y :
  faces (view (cell k g B x y)) <> [].
Proof. cbn [view faces]. intros empty. apply app_eq_nil in empty as [_ impossible]. discriminate. Qed.

Local Lemma reindexed_reflexivity_valid_gap sym g B u :
  (faces (view B) <> [] -> gap_of (view B) = g) ->
  (sym = Mirror -> g <= declaration_arity B) ->
  orient_reindexed_tm sym (refl_at g B u) =
  refl_at (orient_gap sym (declaration_arity B) g) (orient_reindexed_ty sym B)
    (orient_reindexed_tm sym u).
Proof.
  intros compatible bounded.
  assert (compatible_image : faces (view (orient_reindexed_ty sym B)) <> [] ->
      gap_of (view (orient_reindexed_ty sym B)) = orient_gap sym (declaration_arity B) g).
  { destruct B as [|xs Z|k h A x y].
    - contradiction.
    - intros different. apply False_rect. apply different. reflexivity.
    - rewrite reindexed_cell_type. intros _.
      pose proof (compatible (faces_nonempty_cell k h A x y)) as same.
      change (h = g) in same. subst g.
      change (orient_gap sym (declaration_arity A) h =
        orient_gap sym (declaration_arity (cell k h A x y)) h).
      now rewrite PastingDuality.declaration_arity_cell. }
  rewrite (refl_at_in_explicit_gap g B u compatible).
  rewrite (refl_at_in_explicit_gap _ _ _ compatible_image).
  set (H := set_gap g (view B)).
  set (H' := set_gap (orient_gap sym (declaration_arity B) g) (view (orient_reindexed_ty sym B))).
  rewrite !reflexivity_template. fold (reflexivity_context H) (reflexivity_result H).
  fold (reflexivity_context H') (reflexivity_result H').
  unfold orient_reindexed_tm at 1. cbn [orient_free_tm reindex_reflexivity_tm].
  unfold reindex_reflexivity_template.
  rewrite reflexivity_template_selected by exact bounded.
  assert (image_gap : gap_of H' = orient_gap sym (length (inputs H)) (gap_of H)) by reflexivity.
  assert (image_shape : hom_reflexivity_shape H' = hom_reflexivity_shape H).
  { change (hom_reflexivity_shape (view (orient_reindexed_ty sym B)) = hom_reflexivity_shape (view B)).
    now rewrite <- !shape_of_view, reindexed_shape_of. }
  pose proof (canonical_reflexivity_template H') as [context_eq result_eq].
  rewrite image_gap, image_shape in context_eq, result_eq.
  rewrite context_eq, result_eq.
  cbn [map reindex_all_reflexivity_args]. rewrite map_map.
  fold (orient_reindexed_tm sym).
  change (hom_reflexivity_shape H) with (hom_reflexivity_shape (view B)).
  change (shape_args H) with (shape_args (view B)).
  change (shape_args H') with (shape_args (view (orient_reindexed_ty sym B))).
  rewrite <- shape_of_view. now rewrite reindexed_shape_args.
Qed.

Theorem orient_reindexed_reflexivity sym g B u :
  (faces (view B) <> [] -> gap_of (view B) = g) ->
  (sym = Mirror -> B <> star -> g <= declaration_arity B) ->
  orient_reindexed_tm sym (refl_at g B u) =
  refl_at (orient_gap sym (declaration_arity B) g) (orient_reindexed_ty sym B)
    (orient_reindexed_tm sym u).
Proof.
  intros compatible bounded. destruct sym.
  - now apply reindexed_reflexivity_valid_gap.
  - destruct B as [|xs Z|k h B t u']; [|apply reindexed_reflexivity_valid_gap|apply reindexed_reflexivity_valid_gap];
      try (assumption || (intros _; now apply bounded)).
    unfold orient_reindexed_tm. rewrite orient_object_reflexivity. reflexivity.
Qed.

Definition reindexed_equality_base g B : Prop :=
  match B with
  | star => True
  | maps xs _ => g <= length xs
  | cell _ h _ _ _ => g = h /\ g <= declaration_arity B
  end.

Definition reindexed_equality_declaration A :=
  match A with cell Eq g B _ _ => reindexed_equality_base g B | _ => True end.

Definition reindexed_contraction_orientation sym : contraction_orientation sym.
Proof.
  refine {| contraction_term := orient_reindexed_tm sym;
    contraction_type := orient_reindexed_ty sym;
    contraction_allows := reindexed_equality_base |}.
  - apply reindexed_variable.
  - apply reindexed_variable_inversion.
  - reflexivity.
  - apply reindexed_cell_type.
  - apply reindexed_dimension.
  - apply reindexed_is_eq.
  - apply orient_reindexed_term_substitution.
  - apply orient_reindexed_type_substitution.
  - apply reindexed_variable_annotation.
  - intros g B u allowed. apply orient_reindexed_reflexivity.
    + destruct B; try contradiction. now destruct allowed as [same _].
    + intros _ nonobject. destruct B; [contradiction|exact allowed|exact (Logic.proj2 allowed)].
Defined.

Local Lemma reindexed_equality_substitution f A :
  reindexed_equality_declaration A -> reindexed_equality_declaration (sub_ty f A).
Proof.
  destruct A as [|Xs Y|[|] g B x y]; try (intros _; exact I).
  destruct B as [|Xs Z|k h C a b]; [intros _; exact I| |].
  - change (g <= length Xs -> g <= length (map (sub f) Xs)).
    now rewrite length_map.
  - change ((g = h /\ g <= declaration_arity (cell k h C a b)) ->
      g = h /\ g <= declaration_arity (sub_ty f (cell k h C a b))).
    now rewrite PastingOrientedContractions.sub_ty_arity.
Qed.

Local Lemma reindexed_equality_now D :
  Forall reindexed_equality_declaration D ->
  forall st c g B l r, now D st c = cell Eq g B l r -> reindexed_equality_base g B.
Proof.
  intros declarations st c g B l r equality_shape.
  assert (declared : reindexed_equality_declaration (tyat D c)).
  { unfold tyat. destruct (nth_error D c) as [A|] eqn:found; [|exact I].
    unfold wk_ty. rewrite ren_ty_as_sub. apply reindexed_equality_substitution.
    exact (Logic.proj1 (Forall_forall _ _) declarations A (nth_error_In _ _ found)). }
  assert (current : reindexed_equality_declaration (now D st c))
    by (unfold now; now apply reindexed_equality_substitution).
  now rewrite equality_shape in current.
Qed.

Definition reindexed_contraction_state sym :=
  contraction_state_image (reindexed_contraction_orientation sym).

Theorem orient_reindexed_step sym D st end_st st' :
  Forall operation_free_ty D -> Forall reindexed_equality_declaration D ->
  (forall x, operation_free (kappa st x)) -> reindexed_contraction_state sym st st' ->
  step D st end_st ->
  (forall x, operation_free (kappa end_st x)) /\
  exists end_st', step (map (orient_reindexed_ty sym) D) st' end_st' /\
    reindexed_contraction_state sym end_st end_st'.
Proof.
  intros free supported.
  apply (contraction_action_step (reindexed_contraction_orientation sym)); [exact free|].
  exact (reindexed_equality_now D supported).
Qed.

Theorem orient_reindexed_steps sym D st end_st :
  Forall operation_free_ty D -> Forall reindexed_equality_declaration D ->
  steps D st end_st ->
  forall st', (forall x, operation_free (kappa st x)) -> reindexed_contraction_state sym st st' ->
  exists end_st', steps (map (orient_reindexed_ty sym) D) st' end_st' /\
    reindexed_contraction_state sym end_st end_st'.
Proof.
  intros free supported.
  apply (contraction_action_steps (reindexed_contraction_orientation sym)); [exact free|].
  exact (reindexed_equality_now D supported).
Qed.

Theorem orient_reindexed_contraction sym D st :
  Forall operation_free_ty D -> Forall reindexed_equality_declaration D -> contracts D st ->
  exists st', contracts (map (orient_reindexed_ty sym) D) st' /\
    reindexed_contraction_state sym st st'.
Proof.
  intros free supported.
  apply (contraction_action_contracts (reindexed_contraction_orientation sym)); [exact free|].
  exact (reindexed_equality_now D supported).
Qed.

Theorem orient_reindexed_contraction_pasting sym D st :
  Forall operation_free_ty D -> Forall reindexed_equality_declaration D -> ct D st ->
  exists st', ct (map (orient_reindexed_ty sym) D) st' /\
    reindexed_contraction_state sym st st'.
Proof.
  intros free supported.
  apply (contraction_action_pasting (reindexed_contraction_orientation sym)); [exact free|].
  exact (reindexed_equality_now D supported).
Qed.

(* Formed declarations already supply the required gap bounds. *)
Theorem reindexed_equality_declarations_formed Σ D :
  derivable Σ (j_ctx D) -> Forall reindexed_equality_declaration D.
Proof.
  intros formed. apply Forall_forall. intros A declared.
  destruct A as [|xs Z|[|] g B l r]; try exact I.
  apply In_nth_error in declared as [c at_c].
  pose proof (typed_declaration_suffix Σ D c _ formed at_c) as checked.
  pose proof (reflexivity_view_gap_bound Σ _ Eq g B l r checked) as bounded.
  destruct B as [|xs Z|k h C x y]; [exact I|exact bounded|].
  destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ checked)
    as (_ & _ & _ & [_ same]).
  now split.
Qed.

Theorem orient_reindexed_formed_contraction_pasting Σ sym D st :
  derivable Σ (j_ctx D) -> Forall operation_free_ty D -> ct D st ->
  exists st', ct (map (orient_reindexed_ty sym) D) st' /\ reindexed_contraction_state sym st st'.
Proof.
  intros formed free. apply orient_reindexed_contraction_pasting; [exact free|].
  now apply (reindexed_equality_declarations_formed Σ).
Qed.
