(* Substitution of the object and map in the result of the image symbols. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import PasteSubstitution PlacesAmbientSyntax ScopeTraversal SourceSubstitution
  StructurePairSubstitution SymbolScope.
Import ListNotations.

Local Lemma image_template_substitution f es i G L g :
  scoped_sg 3
    (Sg First (fold_left (fun prior e =>
      record prior (lower_entry (3 + total entry_size prior) e) :: prior) es [])) ->
  sub f (gen (sig First 3 es [G;L;g]) i) =
  gen (sig First 3 es [sub f G;sub f L;sub f g]) i.
Proof.
  intros scope.
  set (P := Sg First (fold_left (fun prior e =>
    record prior (lower_entry (3 + total entry_size prior) e) :: prior) es [])) in *.
  change (sub f ((gen P i)[! [g;L;G]]) = (gen P i)[! sub_args f [g;L;G]]).
  now apply subst_scoped_macro.
Qed.

(* Close the three parameters with a fixed object. Any remaining name
   would still occur in a zero-depth term, so scope reflects to the template. *)
Local Lemma image_signature_template_scope :
  scoped_sg 3 (Sg First (fold_left (fun prior e =>
    record prior (lower_entry (3 + total entry_size prior) e) :: prior)
    ([carrier; proj (var 1)] ++ full_entries (var 1) 3 5 ++
      [op_ (maps [var 0] (var 3)); over (var 2)]) [])).
Proof.
  set (P := Sg First (fold_left (fun prior e =>
    record prior (lower_entry (3 + total entry_size prior) e) :: prior)
    ([carrier; proj (var 1)] ++ full_entries (var 1) 3 5 ++
      [op_ (maps [var 0] (var 3)); over (var 2)]) [])).
  change (scoped_tm 3 (gen P 0)).
  apply (substitute_tm_scope_reflect _ 3 0 (at_ [top;top;top])).
  - intros i scoped. destruct (Nat.lt_ge_cases i 3) as [bound|outside]; [exact bound|].
    unfold at_ in scoped. rewrite nth_overflow in scoped by exact outside.
    cbn [scoped_tm] in scoped. lia.
  - change (scoped_tm 0 (Img top top top)).
    apply SymbolScope.image_signature_scope; now split.
Qed.

Lemma image_generator_substitution f G L g i :
  sub f (gen (Img_sg G L g) i) =
  gen (Img_sg (sub f G) (sub f L) (sub f g)) i.
Proof.
  unfold Img_sg.
  apply image_template_substitution.
  exact image_signature_template_scope.
Qed.

Lemma image_signature_substitution f G L g :
  sub_sg f (Img_sg G L g) = Img_sg (sub f G) (sub f L) (sub f g).
Proof.
  exact (f_equal (fun t => match t with gen P _ => P | _ => top_sg end)
    (image_generator_substitution f G L g 0)).
Qed.

Lemma image_object_substitution f G L g :
  sub f (Img G L g) = Img (sub f G) (sub f L) (sub f g).
Proof. apply image_generator_substitution. Qed.

Local Lemma core_signature_substitution f Y :
  sub_sg f (core_sg Y) = core_sg (sub f Y).
Proof.
  exact (f_equal (fun t => match t with gen P _ => P | _ => top_sg end)
    (core_ambient_substitution f Y)).
Qed.

Local Lemma core_generator_substitution f Y i :
  sub f (gen (core_sg Y) i) = gen (core_sg (sub f Y)) i.
Proof.
  change (gen (sub_sg f (core_sg Y)) i = gen (core_sg (sub f Y)) i).
  now rewrite core_signature_substitution.
Qed.

Local Lemma inclusion_substitution f Y :
  sub f (incl Y) = incl (sub f Y).
Proof. exact (core_generator_substitution f Y 1). Qed.

Lemma core_map_substitution f X Y p :
  sub f (core_map X Y p) = core_map (sub f X) (sub f Y) (sub f p).
Proof.
  unfold core_map at 1.
  set (P := core_sg X).
  change (lft (sub_sg f (core_sg Y)) [sub f (gen P 5); sub f (gen P 4); sub f (gen P 3);
    sub f (gen P 2); sub f (thenm (gen P 0) X Y (gen P 1) p); sub f (gen P 0)] 0 =
    core_map (sub f X) (sub f Y) (sub f p)).
  unfold P. now rewrite core_signature_substitution, subst_thenm, !core_generator_substitution.
Qed.

Lemma image_type_first_substitution f L G g c :
  sub_ty f (fst (img_type L G g c)) =
  fst (img_type (sub f L) (sub f G) (sub f g) (sub f c)).
Proof.
  unfold img_type, image_inverse, image_signature. cbn [fst].
  now rewrite inv1_substitution, !core_ambient_substitution, image_generator_substitution,
    subst_thenm, core_ambient_substitution, inclusion_substitution.
Qed.

Lemma image_type_second_substitution f L G g c :
  sub_ty f (snd (img_type L G g c)) =
  snd (img_type (sub f L) (sub f G) (sub f g) (sub f c)).
Proof.
  unfold img_type, image_inverse_comparison, image_signature. cbn [snd].
  now rewrite inv2_substitution, core_map_substitution, !core_ambient_substitution,
    !image_generator_substitution, !subst_thenm,
    !core_ambient_substitution, !inclusion_substitution.
Qed.
