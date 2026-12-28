(* The heads of the kernel under a map of declared names. A map of names is
   usable when the equality tests of names agree along it, so it is injective
   on names that the test tells apart. *)
From CaTTExp Require Import Core.Kernel.

Class respects (M N : Type) (eqM : M -> M -> bool) (eqN : N -> N -> bool) (f : M -> N) : Prop :=
  same_name_along : forall a b, eqN (f a) (f b) = eqM a b.

Definition rename_head {M N : Type} (f : M -> N) (k : head M) : head N :=
  match k with
  | rule c => rule c
  | multimap m => multimap m
  | structure b => structure b
  | descent d => descent d
  | shape s => shape s
  | product p => product p
  | cone_list c => cone_list c
  | filling b => filling b
  | image b => image b
  | defined x => defined (f x)
  end.
