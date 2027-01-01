(* Substitution of the carried term at a top field with a single object source. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution LiftAtomSubstitution RecordedMorphismSources
  SourceSubstitution StructureSourceSubstitution.
Import ListNotations.

Lemma last_carrier_top_carried_substitution f later A Z x sigma h :
  let es := later ++ [carrier] in
  let a := atom_of A [Some 1] in
  let P := Sg Last (field A [Some 1] :: es) in
  carrier_cone es ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  Forall (recorded_source_placement es) (sources a) ->
  length sigma = total entry_size es ->
  sub f (carried_ (part_at P (x :: sigma) (length es)) h) =
  carried_ (part_at (sub_sg f P) (sub_args f (x :: sigma)) (length es)) (sub_args f h).
Proof.
  intros es a P carrier base placed width.
  set (es' := entries (sub_sg f (Sg Last es))).
  assert (len : length es' = length es) by (apply substituted_signature_length).
  assert (same : substitute_atom f (total entry_size es) a =
    atom_of (sub_ty (up_sub (total entry_size es) f) A) [Some 1]).
  {
    unfold a, substitute_atom, atom_of, inputs.
    cbn [atom_ty sources]. rewrite base, ConeSubstitution.view_substitution.
    unfold sub_hom. cbn [base_of]. rewrite base. cbn [map combine].
    reflexivity.
  }
  assert (one : cone_ones es' (sub_args f sigma) = sub_args f (cone_ones es sigma)).
  { symmetry. exact (cone_ones_substitution f Last es sigma carrier width). }
  assert (atom_source : sources a = [of_ty (var (total entry_size later)) (Some 1)]).
  { unfold a, atom_of, inputs. now rewrite base. }
  change (sub f (carried_ (part_at P (x :: sigma) (length es)) h) =
    carried_ (part_at (Sg Last (field (sub_ty (up_sub (total entry_size es) f) A) [Some 1] :: es'))
      (sub f x :: sub_args f sigma) (length es)) (sub_args f h)).
  unfold P, part_at. cbn [entries length]. rewrite len.
  replace (S (length es) - length es) with 1 by lia.
  cbn [Nat.sub nth skipn carried_].
  change (sub f (con (eMor (Sg Last es) sigma) (gen_C no_self Last es a sigma (cone_ones es sigma))
    (point_of no_self Last es a sigma (cone_ones es sigma) x) h) =
    con (eMor (Sg Last es') (sub_args f sigma))
      (gen_C no_self Last es' (atom_of (sub_ty (up_sub (total entry_size es) f) A) [Some 1])
        (sub_args f sigma) (cone_ones es' (sub_args f sigma)))
      (point_of no_self Last es' (atom_of (sub_ty (up_sub (total entry_size es) f) A) [Some 1])
        (sub_args f sigma) (cone_ones es' (sub_args f sigma)) (sub f x)) (sub_args f h)).
  rewrite <- same, one.
  assert (as_object : a = Atom A [of_ty (var (total entry_size later)) (Some 1)]).
  { unfold a, atom_of, inputs. now rewrite base. }
  assert (src' : substitute_atom f (total entry_size es) a =
    Atom (sub_ty (up_sub (total entry_size es) f) A) [of_ty (sub (up_sub (total entry_size es) f) (var (total entry_size later))) (Some 1)]).
  { rewrite as_object. reflexivity. }
  assert (arg_width : length (cone_ones es sigma) = total mor_size es)
    by now apply cone_ones_length.
  assert (base_exists : base_of (view (atom_ty a)) <> None) by (change (base_of (view A) <> None); rewrite base; discriminate).
  pose proof (gen_C_placed_substitution f Last es a sigma (cone_ones es sigma) base_exists placed width) as C.
  pose proof (point_of_placed_substitution f Last es a sigma (cone_ones es sigma) x base_exists placed width arg_width) as pt.
  rewrite subst_mor_con.
  change (sg_size (Sg Last es)) with (total entry_size es).
  change (sg_mor (Sg Last es)) with (total mor_size es).
  assert (self_type : forall self d es B v j sigma ones,
    gen_C self d es (Atom B [of_ty v j]) sigma ones =
    gen_C self_pull d es (Atom B [of_ty v j]) sigma ones).
  { intros. destruct j; reflexivity. }
  assert (self_point : forall self d es B v j sigma ones x,
    point_of self d es (Atom B [of_ty v j]) sigma ones x =
    point_of self_pull d es (Atom B [of_ty v j]) sigma ones x).
  { intros. destruct j; reflexivity. }
  rewrite src', as_object, !self_type, !self_point.
  rewrite src', as_object in C, pt.
  now rewrite C, pt.
Qed.
