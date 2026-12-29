(* Def 5 (§§1, 5). Named declaration orders for the pasting rules. *)
From CaTTExp.Kernel Require Export Coherence.
Import ListNotations.

(* At each higher attachment the target is introduced before the
   source-to-target globe (pse). *)
Fixpoint globe_declarations (P : globe) : list nat :=
  match P with
  | Glob x Ps => x :: (fix targets Ps :=
      match Ps with
      | [] => []
      | (Q, y) :: Ps => y :: globe_declarations Q ++ targets Ps
      end) Ps
  end.

Fixpoint tree_declarations (T : tree) : list nat :=
  match T with
  | Edge X => [X]
  | Vertex P _ Y Ts => flat_map tree_declarations Ts ++ Y :: globe_declarations P
  end.

(* Every vertex has one input. Its chosen gap is local, so unary pastings
   include a mixture of first-gap and last-gap cells. *)
Inductive unary_pasting : tree -> Prop :=
| unary_pasting_edge x : unary_pasting (Edge x)
| unary_pasting_vertex P g y T : unary_pasting T -> unary_pasting (Vertex P g y [T]).

Definition globular_pasting_order D xs order : Prop :=
  exists T, unary_pasting T /\ planar D T /\ Permutation (tree_vars T) xs /\
    order = tree_declarations T.
