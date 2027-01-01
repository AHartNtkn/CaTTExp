(* Construct the naturality cell of a relative map equation. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LastMapNaturalitySyntax OrdinaryContractionFrameSyntax
  LastRelativeMapEquationSyntax.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation first_structure := LastMapNaturalitySyntax.first_structure.
Local Abbreviation first_morphism := LastMapNaturalitySyntax.first_morphism.
Local Abbreviation map_motive := LastMapNaturalitySyntax.natural_map_type.

Section Relative.
Context (P : sg) (sigma : list tm) (R X p F G e : tm).
Local Definition n := sg_size P.
Local Definition m := sg_mor P.
Local Definition width := n + m.
Local Definition W := first_structure P sigma.
Local Definition f0 := F[! sigma].
Local Definition g0 := G[! sigma].
Local Definition e0 := e[! sigma].
Local Definition map_center U H := unit_l W U (H[! sigma]).
Local Definition natural_point U H :=
  morphism_contraction_in_frame P sigma (map_motive P sigma U H) (map_center U H).

Definition relative_equation_motive :=
  relative_map_equation_naturality_type (wk width W) (v (width - 1)) (wk width R) (wk width X) (v (m - 1))
    (wk width p) (wk width f0) (wk m F) (wk width g0) (wk m G) (wk width e0) (wk m e)
    (natural_point R F) (natural_point X G).

Definition natural_last_map_equation tau h :=
  con (ordinary_motive (eMor P sigma)) relative_equation_motive
    (natural_last_map_equation_identity P sigma R X p F G e0) (h ++ tau).
End Relative.
