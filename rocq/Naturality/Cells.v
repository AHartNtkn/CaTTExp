From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Syntax DesHeads Naturality.Glue.
Import ListNotations.

(* Cells with their types, and their composites, over any constants
   (formerly the first section of Lid.v). *)
(* A cell with its type *)
Section Cells.
Context {K : Type}.
Definition cell_over := (Tm K * Ty K)%type.

(* Composites along dimension k, with their types *)
Definition cc k (a b : cell_over) : cell_over :=
  (comp k (fst a) (snd a) (fst b) (snd b), comp_type k (fst a) (snd a) (fst b) (snd b)).
Definition ident (x : cell_over) : cell_over :=
  let n := dim K (snd x) in
  (identity n (of_list sub_empty (bd (snd x))) (fst x), arr (snd x) (fst x) (fst x)).
Definition from (c : cell_over) : Tm K := match snd c with arr _ a _ => a | star => var 0 end.
Definition to (c : cell_over) : Tm K := match snd c with arr _ _ b => b | star => var 0 end.
Definition base (c : cell_over) : Ty K := match snd c with arr B _ _ => B | star => star end.
End Cells.
Arguments cell_over : clear implicits.
