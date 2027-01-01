(* H.6: the terminal commas over ⋆ have both a lift and a contraction at that lift. *)
From CaTTExp.Tests Require Import OverStar.

Local Definition terminal_context v s :=
  sub_ctx (at_ [id_ob top; top; top]) (firstn (fib_size - 2) (FC v s)) ++ FC v s.

Local Definition terminal_comma flip v s :=
  let X := var (2 * fib_size - 2) in
  let F := Fam v s (vs 0 (fib_size - 2) ++ [id_ob top; top]) in
  let G := fam v s (fib_size - 2) in
  star_comma_sg flip top X F None X G (Some 3).

Local Definition comma_tests flip v s :=
  let P := terminal_comma flip v s in
  let Γ := sg_ctx (entries P) ++ terminal_context v s in
  let Q := wk_sg (sg_size P) P in
  let σ := ids (sg_size Q) in
  let E := eLift Q σ in
  let point := lifts Q σ (sg_mor Q) in
  let width := sg_mor Q in
  let T := maps [var (sg_size Q - 1)] (gen Q 0) in
  let h := lft Q σ 0 in
  let C := eqT (wk_ty width T) (wk width h) (var (width - 1)) in
  [J (j_tm Γ h T);
   J (j_tm Γ (con E C (reflT T h) point) (C[^ point]))].

Definition terminal_comma_tests (_ : unit) : list test :=
  comma_tests false Cocart After ++ comma_tests true Cart Before.
