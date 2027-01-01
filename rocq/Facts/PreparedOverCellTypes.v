(* Instantiate the complete declaration types after lowering their generic
   transport, sharing each boundary operand's images below binders. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TransportBoundaryRank SignatureOverCellPartsSubstitution
  SharedArgumentSubstitution SharedPullbackSignature StructurePairSubstitution SourceSubstitution Substitution.
From Stdlib Require Import List Lia.
Import ListNotations.

Local Definition prepared_sub_ty_with depth s shifts :=
  tr_ty nat (SharedArgumentSubstitution.shared_arg_at s (length s) shifts) Nat.add depth.

Local Lemma prepared_sub_ty_with_exact depth s shifts A :
  SharedArgumentSubstitution.shifts_sound s shifts ->
  prepared_sub_ty_with depth s shifts A = sub_ty (up_sub depth (at_ s)) A.
Proof.
  intros sound.
  set (agree := fun d (identity substitution : nat -> tm) =>
    (forall i, identity i = var i) /\
    (forall i, substitution i = up_sub d (at_ s) i)).
  assert (variables : forall d identity substitution, agree d identity substitution ->
    forall n, sub identity (SharedArgumentSubstitution.shared_arg_at s (length s) shifts d n) = substitution n).
  { intros d identity substitution [identity_eq substitution_eq] n.
    rewrite sub_tm_identity by exact identity_eq.
    rewrite SharedArgumentSubstitution.shared_arg_at_eq, substitution_eq; [reflexivity|].
    exact sound. }
  assert (binders : forall m d identity substitution, agree d identity substitution ->
    agree (m + d) (up_sub m identity) (up_sub m substitution)).
  { intros m d identity substitution [identity_eq substitution_eq]. split.
    - intro i. unfold up_sub. destruct (i <? m) eqn:bound; [reflexivity|].
      apply Nat.ltb_ge in bound. rewrite identity_eq. cbn [wk ren tr_tm].
      f_equal. lia.
    - intro i. rewrite <- SharedArgumentSubstitution.up_sub_twice. unfold up_sub at 1 2.
      destruct (i <? m); [reflexivity|]. now rewrite substitution_eq. }
  pose proof (Logic.proj1 (traverse_comp (SharedArgumentSubstitution.shared_arg_at s (length s) shifts)
    (fun f n => f n) (fun f n => f n) Nat.add up_sub up_sub agree variables binders)
    A depth var (up_sub depth (at_ s)) (conj (fun _ => eq_refl) (fun _ => eq_refl))) as traverse.
  change (sub_ty var (prepared_sub_ty_with depth s shifts A) = sub_ty (up_sub depth (at_ s)) A) in traverse.
  now rewrite sub_ty_identity in traverse.
Qed.

Local Definition prepared_sub_ty depth s :=
  prepared_sub_ty_with depth s (SharedArgumentSubstitution.shifted_arguments s).

Local Lemma prepared_sub_ty_exact depth s A :
  prepared_sub_ty depth s A = sub_ty (up_sub depth (at_ s)) A.
Proof. apply prepared_sub_ty_with_exact, SharedArgumentSubstitution.shifted_arguments_sound. Qed.

Local Definition prepared_argument_sub_ty depth arguments :=
  prepared_sub_ty_with depth (map original_argument arguments) (prepared_arguments arguments).

Local Lemma prepared_argument_sub_ty_exact depth arguments A :
  prepared_argument_sub_ty depth arguments A =
  sub_ty (up_sub depth (at_ (map original_argument arguments))) A.
Proof. apply prepared_sub_ty_with_exact, SharedPullbackSignature.prepared_arguments_exact. Qed.

Local Definition over_cell_generic_transport n v s H (G : list tm) :=
  transport n (Fam v s (vs (S (shape_size H)) (length G)))
    (generic 1 H) (var (S (shape_size H + length G))).

Local Definition over_cell_generic_value H (G : list tm) (T : pair) :=
  let i := S (shape_size H + length G) in
  Pair (pT T) (pS T) (var (S i)) (var (S (S i))).

Local Definition over_cell_generators H G r w c :=
  var 0 :: transport_boundary_arguments H G r ++ [w; c].

Definition prepared_over_cell_types n v s H G r w c :=
  let generic := over_cell_generic_transport n v s H G in
  let value := over_cell_generic_value H G generic in
  let arguments := over_cell_generators H G r w c in
  [prepared_sub_ty 1 arguments (eq_snd_over generic value);
   shared_sub_ty arguments (eq_fst generic value)].

Theorem prepared_over_cell_types_exact n v s H G r w c :
  let T := transport n (Fam v s G) H r in
  let V := Pair (pT T) (pS T) w c in
  prepared_over_cell_types n v s H G r w c = [eq_snd_over T V; eq_fst T V].
Proof.
  cbv zeta. unfold prepared_over_cell_types.
  rewrite prepared_sub_ty_exact, shared_sub_ty_eq.
  rewrite eq_snd_over_substitution, eq_fst_substitution.
  set (arguments := over_cell_generators H G r w c).
  set (f := at_ arguments).
  set (template := over_cell_generic_transport n v s H G).
  assert (generic_transport : sub_pair f template = transport n (Fam v s G) H r).
  {
    unfold template, over_cell_generic_transport.
    apply transport_boundary_substitution; [reflexivity|].
    intros j t found.
    unfold f, arguments, over_cell_generators, at_. cbn [nth].
    rewrite app_nth1 by (apply nth_error_Some; now rewrite found).
    now apply nth_error_nth.
  }
  assert (boundary_count :
    length (transport_boundary_arguments H G r) = S (shape_size H + length G)).
  { unfold transport_boundary_arguments. rewrite !length_app, TransportBoundaryRank.shape_slots.
    cbn [length]. lia. }
  assert (generic_value : sub_pair f (over_cell_generic_value H G template) =
    Pair (pT (transport n (Fam v s G) H r)) (pS (transport n (Fam v s G) H r)) w c).
  {
    unfold over_cell_generic_value. rewrite <- generic_transport.
    unfold sub_pair. cbn [pT pS fst_ snd_ sub tr_tm].
    change (Pair (sub_ty f (pT template)) (sub_ty (up_sub 1 f) (pS template))
      (f (S (S (shape_size H + length G))))
      (f (S (S (S (shape_size H + length G))))) =
      Pair (sub_ty f (pT template)) (sub_ty (up_sub 1 f) (pS template)) w c).
    unfold f, arguments, over_cell_generators, at_. cbn [nth].
    rewrite <- boundary_count.
    rewrite !app_nth2 by lia.
    replace (S (length (transport_boundary_arguments H G r)) -
      length (transport_boundary_arguments H G r)) with 1 by lia.
    now rewrite Nat.sub_diag.
  }
  now rewrite generic_transport, generic_value.
Qed.

Definition prepared_cell_declaration_types es w c :=
  let '(A, _, i) := declared es in
  let H := view A in
  match target_fam es A with
  | Fam v s G => prepared_over_cell_types (dim H) v s H G (var i) w c
  | Val _ => map (part_ty es (over_cell w c [] None)) [1; 0]
  end.

Theorem prepared_cell_declaration_types_exact es w c i r :
  prepared_cell_declaration_types es w c = map (part_ty es (over_cell w c i r)) [1; 0].
Proof.
  unfold prepared_cell_declaration_types.
  destruct (declared es) as [[A annotations] j] eqn:declaration.
  destruct (target_fam es A) as [v s G|w0] eqn:family; [|reflexivity].
  rewrite prepared_over_cell_types_exact.
  cbn [map part_ty cell_over]. unfold cell_transport.
  now rewrite declaration, family.
Qed.

Definition prepared_cell_declaration_types_with_arguments es (w c : prepared_argument) :=
  let '(A, _, i) := declared es in
  let H := view A in
  match target_fam es A with
  | Fam v s G =>
      let T := over_cell_generic_transport (dim H) v s H G in
      let V := over_cell_generic_value H G T in
      let arguments := map prepare_argument (var 0 :: transport_boundary_arguments H G (var i)) ++ [w; c] in
      [prepared_argument_sub_ty 1 arguments (eq_snd_over T V);
       prepared_argument_sub_ty 0 arguments (eq_fst T V)]
  | Val _ => map (part_ty es (over_cell (original_argument w) (original_argument c) [] None)) [1; 0]
  end.

Theorem prepared_cell_declaration_types_with_arguments_exact es w c :
  prepared_cell_declaration_types_with_arguments es w c =
    prepared_cell_declaration_types es (original_argument w) (original_argument c).
Proof.
  unfold prepared_cell_declaration_types_with_arguments.
  unfold prepared_cell_declaration_types.
  destruct (declared es) as [[A annotations] i] eqn:declaration.
  destruct (target_fam es A); [|reflexivity].
  unfold prepared_over_cell_types.
  rewrite !prepared_argument_sub_ty_exact, prepared_sub_ty_exact, shared_sub_ty_eq.
  rewrite map_app, map_map.
  rewrite map_id.
  f_equal. f_equal. apply StructureSourceSubstitution.sub_ty_agree_globally.
  apply SignatureContextSubstitution.up_sub_zero.
Qed.

Local Definition materialize_argument_at depth s t :=
  match prepared_sub_ty depth s (maps [] (wk depth t)) with
  | maps _ u => u
  | _ => var 0
  end.

Local Lemma materialize_argument_at_exact depth s t :
  materialize_argument_at depth s t = wk depth (sub (at_ s) t).
Proof.
  unfold materialize_argument_at. rewrite prepared_sub_ty_exact.
  cbn [sub_ty tr_ty]. apply sub_wk_ambient.
Qed.

From Stdlib Require Import Streams.
Local Abbreviation v := var.


Definition prepare_instantiated_argument (s : list tm) (t : tm) : prepared_argument.
Proof.
  refine (PreparedArgument (materialize_argument_at 0 s t)
    (tabulate (fun d => delay_term (fun _ => materialize_argument_at d s t)) 1) _).
  intro depth. rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_1_r.
  cbn [force_term SharedArgumentSubstitution.delay_term].
  change (materialize_argument_at (S depth) s t = wk (S depth) (materialize_argument_at 0 s t)).
  now rewrite !materialize_argument_at_exact, wk_zero.
Defined.

Lemma prepare_instantiated_argument_exact s t :
  original_argument (prepare_instantiated_argument s t) = sub (at_ s) t.
Proof. cbn [prepare_instantiated_argument original_argument]. now rewrite materialize_argument_at_exact, wk_zero. Qed.
