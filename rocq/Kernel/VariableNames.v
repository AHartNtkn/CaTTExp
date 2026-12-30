(* Read the names of an ordered list of variables. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Syntax.
Import ListNotations.

(* All inputs must be variables, in their given order. *)
Fixpoint names (Xs : list tm) : option (list nat) := match Xs with
  | [] => Some []
  | var X :: Xs => option_map (cons X) (names Xs)
  | _ => None
  end.
