(* A globular face and its prescribed base, formed from two over fields
   on the same unary boundary. The first over field is the transported
   one. The order of the arguments retains its source and the terminal
   field's target in the new base. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import EqualityPathTransport NamedTermSubstitution PostcompositionSubstitution
  ContractionReflexivityTyping Presupposition RenamingInduction ReflexivityTemplate ResultTypeFormation ConeSubstitution UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque postc.

Definition relative_comparison_hom H transported terminal :=
  with_face H Eq transported terminal.

Definition relative_comparison_base B p H prescribed transported terminal
    transported_over terminal_over :=
  equality_path_rebase false (unary_post_gap H) (ty_of (unary_post_result_hom B p H))
    (term (postc (Cel H transported) B p)) prescribed
    (term (postc (Cel H terminal) B p)) transported_over terminal_over.

Theorem relative_comparison_fields_typed Sigma Gamma B p H prescribed transported terminal
    transported_over terminal_over :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma transported (ty_of H)) ->
  derivable Sigma (j_tm Gamma terminal (ty_of H)) ->
  let A := ty_of (unary_post_result_hom B p H) in
  let g := unary_post_gap H in
  let source := term (postc (Cel H transported) B p) in
  let target := term (postc (Cel H terminal) B p) in
  derivable Sigma (j_tm Gamma transported_over (cell Eq g A source prescribed)) ->
  derivable Sigma (j_tm Gamma terminal_over (cell Eq g A target prescribed)) ->
  derivable Sigma (j_side (s_gap Eq (gap_of H) (ty_of H))) ->
  derivable Sigma (j_ty Gamma (ty_of (relative_comparison_hom H transported terminal))) /\
  derivable Sigma (j_tm Gamma
    (relative_comparison_base B p H prescribed transported terminal transported_over terminal_over)
    (ty_of (unary_post_result_hom B p (relative_comparison_hom H transported terminal)))).
Proof.
  intros checked transported_type terminal_type A g source target
    transported_over_type terminal_over_type gap.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked transported_type)) as H_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked transported_over_type)) as left_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked terminal_over_type)) as right_type.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ left_type)
    as (A_type & source_type & prescribed_type & posted_gap).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ right_type)
    as (_ & target_type & _ & _).
  split.
  - unfold relative_comparison_hom. rewrite reflexivity_type_add_face.
    apply reflexivity_cell_formation; try assumption.
    now apply derivable_side_holds in gap.
  - unfold relative_comparison_hom, relative_comparison_base.
    rewrite unary_post_result_type_snoc.
    apply equality_path_rebase_typed; try assumption.
    eapply derive; [apply r_side|constructor]. exact posted_gap.
Qed.

Lemma relative_comparison_hom_substitution rho H transported terminal :
  sub_hom rho (relative_comparison_hom H transported terminal) =
  relative_comparison_hom (sub_hom rho H) (sub rho transported) (sub rho terminal).
Proof.
  apply subst_hom_with_face.
Qed.

Lemma relative_comparison_base_substitution rho W X g fs B p prescribed transported terminal
    transported_over terminal_over :
  fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in
  sub rho (relative_comparison_base B p H prescribed transported terminal transported_over terminal_over) =
  relative_comparison_base (sub rho B) (sub rho p) (sub_hom rho H) (sub rho prescribed)
    (sub rho transported) (sub rho terminal) (sub rho transported_over) (sub rho terminal_over).
Proof.
  intros nonempty H. unfold relative_comparison_base.
  rewrite equality_path_rebase_substitution, <- ty_of_substitution.
  rewrite unary_post_result_hom_substitution by (exact nonempty || discriminate).
  assert (post_action : forall t, sub rho (term (postc (Cel H t) B p)) =
    term (postc (Cel (sub_hom rho H) (sub rho t)) (sub rho B) (sub rho p))).
  { intro t. change (sub rho (term (postc (Cel H t) B p))) with
      (term (sub_cel rho (postc (Cel H t) B p))).
    now rewrite postc_substitution by discriminate. }
  rewrite !post_action.
  now destruct g.
Qed.
