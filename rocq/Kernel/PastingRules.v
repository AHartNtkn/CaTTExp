(* The named rules of §1.3, with the chosen gap kept until the vertex closes. *)
From CaTTExp.Kernel Require Export PastingDeclarations.
Import ListNotations.

Definition attached_type g A x y :=
  match A with
  | star => maps [var x] (var y)
  | _ => cell To g A (var x) (var y)
  end.

Definition active_gap A (g : nat) :=
  match A with
  | star => None
  | _ => Some g
  end.

Inductive named_dangling (D : look) : list nat -> nat -> ty -> option nat -> Prop :=
| named_pss x : D x = star -> named_dangling D [x] x star None
| named_pse prefix x A y f g : named_dangling D prefix x A (active_gap A g) ->
    g <= 1 -> D y = A -> D f = attached_type g A x y ->
    ~ In y prefix -> ~ In f (prefix ++ [y]) ->
    named_dangling D (prefix ++ [y; f]) f (attached_type g A x y) (Some g)
| named_psd order f A x y g : named_dangling D order f (attached_type g A x y) (Some g) ->
    named_dangling D order y A (active_gap A g).

Definition named_ps D order := exists x, named_dangling D order x star None.
