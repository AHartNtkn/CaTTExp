(* Construct the comparison of a relative map equation and its identity case. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition EndpointPathNormalForms
  LastMapNaturalitySyntax PullbackEndpointProjectionPasting.
Import ListNotations.
Local Abbreviation v := var.

Section Comparison.
Context (W V R X k p f0 f1 g0 g1 e0 e1 nf ng : tm).
Local Definition on_R m := thenm W V R k m.
Local Definition on_X m := thenm W V X k m.
Local Definition posted m := thenm W R X m p.
Local Definition relative m := thenm V R X m p.
Local Definition start := posted (on_R f1).
Local Definition finish := g0.

Definition relative_map_equation_left :=
  cylinder_endpoint_chain W X start (posted f0) finish
    (PullbackEndpointProjectionPasting.post_path W R X p (on_R f1) f0 nf) e0.
Definition relative_map_equation_right :=
  three_endpoint_paths W X finish (on_X g1) (on_X (relative f1)) start ng
    (wh W V X k (relative f1) g1 e1) (assoc3 W V R X k f1 p).
Definition relative_map_equation_naturality_type :=
  eqq W X start finish relative_map_equation_left relative_map_equation_right.
End Comparison.

Section Identity.
Context (W R X p f g e nf ng bf bg : tm).
Local Definition at_unit m := thenm W W R (id_ob W) m.
Local Definition at_unit_X m := thenm W W X (id_ob W) m.
Local Definition unit_motive := relative_map_equation_naturality_type W W R X (id_ob W) p f f g g e e nf ng.
End Identity.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 5);
   eqm (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 4)) (v 4);
   eqm (v 0) (v 2) (thenm (v 0) (v 0) (v 2) (id_ob (v 0)) (v 5)) (v 5);
   eqq (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 4)) (v 4) (v 7) (unit_l (v 0) (v 1) (v 4));
   eqq (v 0) (v 2) (thenm (v 0) (v 0) (v 2) (id_ob (v 0)) (v 5)) (v 5) (v 8) (unit_l (v 0) (v 2) (v 5))].
Local Definition unit_witness W R X p f g e nf ng bf bg :=
  gencoh parameters
    (unit_motive (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; R; X; p; f; g; e; nf; ng; bf; bg].
Definition natural_last_map_equation_identity P sigma R X p F G e :=
  let W := LastMapNaturalitySyntax.first_structure P sigma in
  unit_witness W R X p (F[! sigma]) (G[! sigma]) e
    (natural_last_map_identity P sigma R F) (natural_last_map_identity P sigma X G)
    (natural_last_map_identity_computation P sigma R F) (natural_last_map_identity_computation P sigma X G).
