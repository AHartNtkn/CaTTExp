From Stdlib Require Import Lia Streams.
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import SharedArgumentSubstitution RenamingSyntax.
From CaTTExp.Facts Require Import SignatureShift.
Import ListNotations.

Local Abbreviation delay_signature := SharedArgumentSubstitution.delay_signature.
Local Abbreviation force_signature := SharedArgumentSubstitution.force_signature.
Local Abbreviation argument_shifts := SharedArgumentSubstitution.argument_shifts.
Local Abbreviation shared_arg_at := SharedArgumentSubstitution.shared_arg_at.

(* A bundle is made when a caller has a signature once and is about to
   construct several of its generators. The stream is indexed by binder
   depth, and each generator reads the same signature for that depth. *)
Record generator_origin := GeneratorOrigin {
  signature_of_origin : sg;
  origin_shifts : Stream suspended_signature;
  origin_shifts_exact : forall depth,
    force_signature (Str_nth depth origin_shifts) =
      wk_sg (S depth) signature_of_origin
}.

Local Lemma top_signature_shift offset P :
  signature_shift 0 offset P = wk_sg offset P.
Proof.
  rewrite signature_shift_exact.
  assert (top : forall i, wk_in 0 offset i = Nat.add offset i).
  { intro i. unfold wk_in, up_ren. now rewrite Nat.sub_0_r. }
  pose proof (ren_tm_ext _ _ top (gen P 0)) as same. now injection same.
Qed.

Definition make_generator_origin (P : sg) : generator_origin.
Proof.
  refine (GeneratorOrigin P
    (tabulate (fun depth => delay_signature (fun _ => signature_shift 0 depth P)) 1) _).
  intro depth. rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_1_r.
  cbn [force_signature SharedArgumentSubstitution.delay_signature].
  change (signature_shift 0 (S depth) P = wk_sg (S depth) P).
  apply top_signature_shift.
Defined.

Record prepared_argument := PreparedArgument {
  original_argument : tm;
  weakened_argument : Stream suspended_term;
  weakened_argument_exact : forall depth,
    force_term (Str_nth depth weakened_argument) = wk (S depth) original_argument
}.

Definition prepare_argument (t : tm) : prepared_argument.
Proof.
  refine (PreparedArgument t (argument_shifts t) _).
  intro depth. unfold SharedArgumentSubstitution.argument_shifts.
  now rewrite SharedArgumentSubstitution.tabulate_at, Nat.add_1_r.
Defined.

Definition prepare_generator (origin : generator_origin) (i : nat) : prepared_argument.
Proof.
  refine (PreparedArgument (gen (signature_of_origin origin) i)
    (Streams.map (fun P => delay_term (fun _ => gen (force_signature P) i)) (origin_shifts origin)) _).
  intro depth. rewrite Str_nth_map. cbn [force_term].
  change (gen (force_signature (Str_nth depth (origin_shifts origin))) i =
    wk (S depth) (gen (signature_of_origin origin) i)).
  rewrite origin_shifts_exact. reflexivity.
Defined.

CoFixpoint prepared_arguments (arguments : list prepared_argument) : Stream (Stream suspended_term) :=
  match arguments with
  | [] => Cons (argument_shifts (var 0)) (prepared_arguments [])
  | arg :: rest => Cons (weakened_argument arg) (prepared_arguments rest)
  end.

Local Lemma prepared_arguments_exact arguments :
  SharedArgumentSubstitution.shifts_sound (map original_argument arguments) (prepared_arguments arguments).
Proof.
  intros i. revert arguments. induction i as [|i IH]; intros [|arg arguments] depth inside;
    cbn [map length] in inside; try lia.
  - exact (weakened_argument_exact arg depth).
  - change (force_term (Str_nth depth (Str_nth i (prepared_arguments arguments))) =
      wk (S depth) (at_ (map original_argument arguments) i)).
    apply IH. lia.
Qed.

Definition prepared_signature_substitution arguments P :=
  let raw := map original_argument arguments in
  tr_sg nat (shared_arg_at raw (length raw) (prepared_arguments arguments)) Nat.add 0 P.

Lemma prepared_signature_substitution_exact arguments P :
  prepared_signature_substitution arguments P =
    sub_sg (at_ (map original_argument arguments)) P.
Proof.
  pose proof (SharedArgumentSubstitution.traverse_shared_ty_eq
    (map original_argument arguments) (prepared_arguments arguments) (maps [] (gen P 0))
    (prepared_arguments_exact arguments)) as same.
  change (maps [] (gen (prepared_signature_substitution arguments P) 0) =
    maps [] (gen (sub_sg (at_ (map original_argument arguments)) P) 0)) in same.
  now injection same.
Qed.

Local Definition pull_template := pull_sg (var 4) (var 3) (var 2) (var 1) (var 0).

Definition prepared_pull_signature E X Y p f :=
  prepared_signature_substitution [f; p; Y; X; E] pull_template.

Theorem prepared_pull_signature_exact E X Y p f :
  prepared_pull_signature E X Y p f =
    pull_sg (original_argument E) (original_argument X) (original_argument Y)
      (original_argument p) (original_argument f).
Proof.
  unfold prepared_pull_signature. rewrite prepared_signature_substitution_exact.
  reflexivity.
Qed.

(* Both projections of a pulled value retain the origin produced by
   their pullback; following either projection can request its shift. *)
Fixpoint prepared_value_projections (w : value) : prepared_argument * prepared_argument :=
  match w with
  | pulled X t Y F =>
      let '(E, p) := prepared_family_projections F in
      let P := make_generator_origin (prepared_pull_signature E
        (prepare_argument X) (prepare_argument Y) p (prepare_argument t)) in
      (prepare_generator P 0, prepare_generator P 2)
  | itself _ F => prepared_family_projections F
  | structure _ P =>
      let origin := make_generator_origin P in (prepare_generator origin 0, prepare_generator origin 1)
  end
with prepared_family_projections (F : family) : prepared_argument * prepared_argument :=
  match F with
  | Fam _ _ G => (prepare_argument (part_of G 0), prepare_argument (part_of G 1))
  | Val w => prepared_value_projections w
  end.

Definition read_prepared_pair steps :=
  (original_argument (fst steps), original_argument (snd steps)).

Theorem prepared_value_projections_exact w :
  read_prepared_pair (prepared_value_projections w) = (val_total w, val_map w)
with prepared_family_projections_exact F :
  read_prepared_pair (prepared_family_projections F) = (fam_total F, fam_map F).
Proof.
  - destruct w as [X t Y F|N F|Z P]; cbn [prepared_value_projections val_total val_map].
    + pose proof (prepared_family_projections_exact F) as read.
      destruct (prepared_family_projections F) as [E p].
      change ((original_argument E, original_argument p) = (fam_total F, fam_map F)) in read.
      injection read as total_map projection_map.
      cbn [read_prepared_pair fst snd prepare_generator make_generator_origin original_argument signature_of_origin].
      now rewrite !prepared_pull_signature_exact, total_map, projection_map.
    + apply prepared_family_projections_exact.
    + reflexivity.
  - destruct F; [reflexivity|apply prepared_value_projections_exact].
Qed.
