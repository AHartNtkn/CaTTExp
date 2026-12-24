(* The ordinary based first signature for the relative image. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Brep Core.Contract Core.Structures Core.Desc Core.FibData.
Import ListNotations.

Section Image.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Abbreviation v := (@var K).

Definition relative_image_carriers : Ctx K := ctx_of [star; star; ob 0 1; star].
Definition relative_image_base : Sub K := subs [v 0; v 1; v 2; v 1].

Definition relative_image_entries : Ctx K :=
  let S := pull st (v 3) (v 1) (v 4) (v 3) (v 4) in
  let left := p_up st (v 3) (v 1) (v 4) (v 3) (v 4) in
  let right := p_down st (v 3) (v 1) (v 4) (v 3) (v 4) in
  let projected_join_type := eqv (hom S (v 1))
    (comp S (v 3) left (v 1) (v 4)) (comp S (v 3) right (v 1) (v 4)) in
  let projected_join := post_eq cell S (v 3) left right (v 7) (v 1) (v 4) in
  ctx_of [ob 0 3; eqv (ob 0 1) (comp (v 0) (v 3) (v 5) (v 1) (v 4)) (v 2);
     eqv (hom S (v 3)) left right;
     eqv projected_join_type projected_join (p_cell st (v 3) (v 1) (v 4) (v 3) (v 4))].

Definition relative_image_index : Data K :=
  d_ctx relative_image_carriers []
    (d_sub relative_image_base (d_ctx relative_image_entries [] d_nil)).

Definition relative_image (X Y f : Tm K) : Tm K :=
  at_head st s_form true 3 3 relative_image_index (subs [X; Y; f]).

Definition relative_image_projection (X Y f : Tm K) : Tm K :=
  at_head st s_gen true 3 4 relative_image_index (subs [X; Y; f]).

Definition relative_image_factor (X Y f : Tm K) : Tm K :=
  at_head st s_gen true 3 5 relative_image_index (subs [X; Y; f]).

Definition relative_image_factor_comparison (X Y f : Tm K) : Tm K :=
  at_head st s_gen true 3 6 relative_image_index (subs [X; Y; f]).

Definition relative_image_diagonal (X Y f : Tm K) : Tm K :=
  at_head st s_gen true 3 7 relative_image_index (subs [X; Y; f]).

Definition relative_image_diagonal_comparison (X Y f : Tm K) : Tm K :=
  at_head st s_gen true 3 8 relative_image_index (subs [X; Y; f]).

End Image.
