(* The canonical ordinary-morphism constructors for naturality of a last map. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
Import ListNotations.
Local Abbreviation v := var.

Local Definition first_structure P (s : list tm) := nth (sg_size P - 1) s (v 0).
Local Definition first_morphism P (h : list tm) := nth (sg_mor P - 1) h (v 0).
Local Definition natural_width P := sg_size P + sg_mor P.
Local Definition natural_map_type P σ U F :=
  let k := natural_width P in
  let W := wk k (first_structure P σ) in let Z := wk k U in
  eqm W Z
    (thenm W (v (k - 1)) Z (v (sg_mor P - 1)) (wk (sg_mor P) F))
    (wk k (F[! σ])).

Definition natural_last_map P σ τ h U F :=
  con (ordinary_motive (eMor P σ)) (natural_map_type P σ U F)
    (unit_l (first_structure P σ) U (F[! σ])) (h ++ τ).

Definition natural_last_map_identity P σ U F :=
  natural_last_map P σ σ (one_mor (dir_of P) (entries P) σ) U F.

Definition natural_last_map_identity_computation P σ U F :=
  conb (ordinary_motive (eMor P σ)) (natural_map_type P σ U F) (unit_l (first_structure P σ) U (F[! σ])).
