(* Recover a unary equality spine from a formed projected comparison boundary. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping ReflexivityTemplate RelativeProjectedTowerSyntax.
Import ListNotations.

Lemma relative_spine_snoc_inversion Sigma Gamma W X prefix u v :
  let H := Hom (Some ([W],X)) 1 (relative_spine_faces prefix) in
  derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) 1
    (relative_spine_faces (relative_spine_snoc prefix u v))))) ->
  derivable Sigma (j_ty Gamma (ty_of H)) /\
  derivable Sigma (j_tm Gamma u (ty_of H)) /\
  derivable Sigma (j_tm Gamma v (ty_of H)).
Proof.
  intros H formed.
  change (derivable Sigma (j_ty Gamma (ty_of (with_face H Eq u v)))) in formed.
  rewrite reflexivity_type_add_face in formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as [Ht [ut [vt _]]].
  exact (conj Ht (conj ut vt)).
Qed.
