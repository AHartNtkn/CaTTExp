(* The two comma signatures used for sources on a carrier. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import PasteSubstitution PlacesAmbientSyntax ScopeReflection SourceSubstitution.

Local Lemma comma_ob_template_scope flip g :
  scoped_tm 5 (gen (comma_ob_sg flip g (var 4) (var 3) (var 2) (var 1) (var 0)) 0).
Proof. destruct flip; apply check_tm_scope_sound; vm_compute; reflexivity. Qed.

Lemma comma_ob_sg_ambient_substitution f flip g N X P n x :
  sub_sg f (comma_ob_sg flip g N X P n x) =
  comma_ob_sg flip g (sub f N) (sub f X) (sub f P) (sub f n) (sub f x).
Proof.
  assert (objects : sub f (gen (comma_ob_sg flip g N X P n x) 0) =
    gen (comma_ob_sg flip g (sub f N) (sub f X) (sub f P) (sub f n) (sub f x)) 0).
  {
    destruct flip.
    - change (sub f ((gen (comma_ob_sg true g (var 4) (var 3) (var 2) (var 1) (var 0)) 0)[! [x; n; P; X; N]]) =
        (gen (comma_ob_sg true g (var 4) (var 3) (var 2) (var 1) (var 0)) 0)[! sub_args f [x; n; P; X; N]]).
      apply subst_scoped_macro, comma_ob_template_scope.
    - change (sub f ((gen (comma_ob_sg false g (var 4) (var 3) (var 2) (var 1) (var 0)) 0)[! [x; n; P; X; N]]) =
        (gen (comma_ob_sg false g (var 4) (var 3) (var 2) (var 1) (var 0)) 0)[! sub_args f [x; n; P; X; N]]).
      apply subst_scoped_macro, comma_ob_template_scope.
  }
  exact (f_equal (fun t => match t with gen P _ => P | _ => Sg First [] end) objects).
Qed.

Lemma star_comma_sg_ambient_substitution f flip N X F x M G r :
  sub_sg f (star_comma_sg flip N X F x M G r) =
  star_comma_sg flip (sub f N) (sub f X) (sub_fam f F) (option_map (sub f) x)
    (sub f M) (sub_fam f G) r.
Proof.
  destruct flip, x as [x|];
    cbn [star_comma_sg sub_sg tr_sg total entry_size tr_entry tr_value tr_ty map option_map];
    fold sub sub_fam;
    now rewrite ?subst_thenm, !sub_wk_ambient, !sub_wk_family.
Qed.
