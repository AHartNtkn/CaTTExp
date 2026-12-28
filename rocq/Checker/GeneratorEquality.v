(* Equality and multiset operations on generators. *)
From CaTTExp.Kernel Require Import Coherence Equal.

Fixpoint eqg (G H : gcell) : bool := match G, H with GE X, GE Y => X =? Y
  | GN c Gs, GN d Hs => if c =? d then leqb eqg Gs Hs else false | _, _ => false end.
Fixpoint remove1 (G : gcell) (l : list gcell) : option (list gcell) := match l with [] => None
  | H :: l => if eqg G H then Some l else option_map (cons H) (remove1 G l) end.
Fixpoint minus (l m : list gcell) : list gcell := match m with [] => l | G :: m => match remove1 G l with Some l => minus l m | None => minus l m end end.
Fixpoint perm (l m : list gcell) : bool := match l with [] => match m with [] => true | _ => false end
  | G :: l => match remove1 G m with Some m => perm l m | None => false end end.
