(* The composite of a finite succession of realized covering refinements. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Equations Core.FibData Core.Subst Core.Cells
  Core.RelativeImage Core.CoverComposition.
From CaTTExp Require Import Core.IdentityCover.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation st := (@structure Empty_set).

Definition relative_cover_object (A B f : Tm K) := relative_image st cell A B f.
Definition relative_cover_projection (A B f : Tm K) :=
  relative_image_projection st cell A B f.

Record cover_data (G : Ctx K) (A B f : Tm K) := {
  cover_inverse : Tm K;
  cover_projection_comparison : Tm K;
  cover_inverse_typed :
    ok_tm K bare_kernel G cover_inverse (eqv star (relative_cover_object A B f) B);
  cover_projection_comparison_typed :
    ok_tm K bare_kernel G cover_projection_comparison
      (eqv (hom (relative_cover_object A B f) B)
        (arrow_of cell star (relative_cover_object A B f) B cover_inverse)
        (relative_cover_projection A B f))
}.

Theorem identity_cover_at G A :
  ok_tm K bare_kernel G A star -> cover_data G A A (unit_ star A).
Proof.
  intros a.
  assert (args : ok_sub K bare_kernel G (subs [A]) identity_cover_context)
    by (constructor; [constructor|exact a]).
  assert (scope : ctx_in identity_cover_context = true) by reflexivity.
  destruct identity_cover_ok as [inverse comparison].
  exact {| cover_inverse := subst_tm identity_cover (subs [A]);
           cover_projection_comparison := subst_tm identity_cover_arrow (subs [A]);
           cover_inverse_typed := tm_subst K bare_kernel _ _ _ args scope _ _ inverse;
           cover_projection_comparison_typed := tm_subst K bare_kernel _ _ _ args scope _ _ comparison |}.
Qed.

Theorem cover_composition_at G A B C f g :
  ok_tm K bare_kernel G A star ->
  ok_tm K bare_kernel G B star ->
  ok_tm K bare_kernel G C star ->
  ok_tm K bare_kernel G f (hom A B) ->
  ok_tm K bare_kernel G g (hom B C) ->
  cover_data G A B f ->
  cover_data G B C g ->
  cover_data G A C (comp A B f C g).
Proof.
  intros a b c df dg [fi fl dfi dfl] [gi gl dgi dgl].
  assert (args : ok_sub K bare_kernel G (subs [A; B; C; f; g; fi; fl; gi; gl]) cover_composition_context).
  { repeat (apply ok_snoc; [|assumption]). constructor. }
  assert (scope : ctx_in cover_composition_context = true) by (vm_compute; reflexivity).
  destruct cover_composition_ok as [inverse comparison].
  exact {| cover_inverse := subst_tm cover_composition (subs [A; B; C; f; g; fi; fl; gi; gl]);
           cover_projection_comparison := subst_tm cover_composition_arrow (subs [A; B; C; f; g; fi; fl; gi; gl]);
           cover_inverse_typed := tm_subst K bare_kernel _ _ _ args scope _ _ inverse;
           cover_projection_comparison_typed := tm_subst K bare_kernel _ _ _ args scope _ _ comparison |}.
Qed.

Inductive covering_refinements (G : Ctx K) (A : Tm K) : Tm K -> Tm K -> Type :=
| no_refinement : covering_refinements G A A (unit_ star A)
| extend_refinement B C f g :
    covering_refinements G A B f ->
    ok_tm K bare_kernel G C star ->
    ok_tm K bare_kernel G g (hom B C) ->
    cover_data G B C g ->
    covering_refinements G A C (comp A B f C g).

Theorem covering_refinements_compose G A B f :
  ok_tm K bare_kernel G A star ->
  covering_refinements G A B f ->
  (ok_tm K bare_kernel G B star * ok_tm K bare_kernel G f (hom A B) *
   cover_data G A B f)%type.
Proof.
  intros a refinements. induction refinements as [|B C f g prefix [[b df] cf] c dg cg].
  - split; [split|].
    + exact a.
    + exact (snd (good_id G A a)).
    + exact (identity_cover_at G A a).
  - pose proof (good_cmp G (mp A B f) (mp B C g)
      ((a, b), df) ((b, c), dg) eq_refl) as [[_ _] composite].
    exact ((c, composite), cover_composition_at G A B C f g a b c df dg cf cg).
Qed.

Print Assumptions covering_refinements_compose.
