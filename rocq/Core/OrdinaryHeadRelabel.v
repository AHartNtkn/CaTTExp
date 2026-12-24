(* Inject the ordinary heads into a kernel with declaration names. *)
From CaTTExp Require Import Core.Kernel.

Definition ordinary_head_in {N : Type} (k : head Empty_set) : head N :=
  match k with
  | rule c => rule c
  | multimap m => multimap m
  | structure b => structure b
  | descent d => descent d
  | shape s => shape s
  | product p => product p
  | cone_list c => cone_list c
  | defined x => match x with end
  end.
