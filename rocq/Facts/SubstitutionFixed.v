(* Fixed expressions depend only on the variables fixed by the substitution. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Facts Require Import Substitution SubstitutionFixedConstructors.

Local Lemma substitution_fixes :
  (forall A, ty_fixed A) /\ (forall t, tm_fixed t) /\ (forall E, tel_fixed E) /\
  (forall P, sg_fixed P) /\ (forall e, entry_fixed e) /\ (forall w, value_fixed w) /\
  (forall F, family_fixed F).
Proof.
  apply syntax_ind.
  all: try first [
    exact fixed_eq_telescope | exact fixed_lift_telescope | exact fixed_morphism_telescope |
    exact fixed_arrow_telescope | exact fixed_residual_telescope |
    exact fixed_projection | exact fixed_field | exact fixed_cell_over_object |
    exact fixed_value_over | exact fixed_cell_over | exact fixed_family_cell |
    exact fixed_initial_value_over | exact fixed_initial_cell_over | exact fixed_initial_family_cell ].
  all: unfold ty_fixed, tm_fixed, tel_fixed, sg_fixed, entry_fixed, value_fixed, family_fixed;
    intros.
  all: try solve [eapply fixed_signature; eassumption].
  all: try solve [reflexivity | eapply H; eassumption].
  all: try (lazymatch goal with
    | |- sub_value _ (pulled _ _ _ _) = _ => abstract preserve_fixed_constructor
    end).
  all: try (lazymatch goal with
    | |- sub_value _ _ = _ => abstract preserve_fixed_constructor
    | |- sub_fam _ _ = _ => abstract preserve_fixed_constructor
    end).
  all: try (lazymatch goal with
    | |- sub _ (con _ _ _ _) = _ => abstract preserve_fixed_constructor
    | |- sub _ (conb _ _ _) = _ => abstract preserve_fixed_constructor
    end).
  all: try (lazymatch goal with
    | |- sub _ (inv _ _ _ _ _ _ _ _ _ _) = _ => abstract preserve_fixed_constructor
    | |- sub _ (arr _ _ _ _ _ _ _ _) = _ => abstract preserve_fixed_constructor
    end).
  all: abstract preserve_fixed_constructor.
Qed.

Lemma substitution_preserves_fixed t f g :
  (forall i, f i = var i -> g i = var i) -> sub f t = t -> sub g t = t.
Proof. exact (proj1 (proj2 substitution_fixes) t f g). Qed.
