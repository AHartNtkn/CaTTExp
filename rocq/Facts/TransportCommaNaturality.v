(* The relative map and dependent equation carried by a chosen fibration lift. *)
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import LastMapNaturalitySyntax LastRelativeEquationSyntax LastRelativeMapEquationSyntax.
Local Abbreviation v := var.


Local Definition total_map Q R a :=
  let Q' := wk_sg 4 Q in let U := gen Q' 0 in
  thenm (var 3) U (wk 4 R) (lft Q' (ids 4) 0) (wk 4 a).

Definition transport_projection_cell W U E X l a p f x o b :=
  let v := var in
  gencoh [star; star; star; star; maps [v 0] (v 1); maps [v 1] (v 2);
    maps [v 2] (v 3); maps [v 1] (v 3); maps [v 0] (v 3);
    eqT (maps [v 1] (v 3)) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) (v 7);
    eqT (maps [v 0] (v 3)) (thenm (v 0) (v 1) (v 3) (v 4) (v 7)) (v 8)]
    (eqT (maps [v 0] (v 3))
      (thenm (v 0) (v 2) (v 3) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 6)) (v 8))
    [W; U; E; X; l; a; p; f; x; o; b].

Local Definition map_projection Q R X p a o :=
  let Q' := wk_sg 4 Q in let U := gen Q' 0 in
  let l := lft Q' (ids 4) 0 in
  let E := wk 4 R in let X := wk 4 X in let p := wk 4 p in
  let a := wk 4 a in let o := wk 4 o in let W := var 3 in let x := var 1 in
  transport_projection_cell W U E X l a p (gen Q' 2) x o (cone_beta Q' (ids 4) 2).

Definition comma_transport_naturality Q E lift_projection σ τ h :=
  natural_last_map Q σ τ h E (total_map Q E lift_projection).

Definition comma_transport_projection_naturality Q E X p a o σ τ h :=
  natural_last_map_equation Q σ E X p (total_map Q E a) (var 1)
    (map_projection Q E X p a o) τ h.
