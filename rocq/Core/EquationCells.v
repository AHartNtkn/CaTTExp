(* Maps and equations between maps, as records, and the ways to put them together (Core/Equations.v
   types the results in the kernel's table). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Telescope Core.FibData.
Import ListNotations.
Section Equations.
Context {K : Type} (cell : coh_name -> K).
Local Notation Tm := (Tm K). Local Notation v := (@var K). Local Notation under := (FibData.under cell).
Record map_ := mp { dom : Tm; cod_ : Tm; tm : Tm }.
Record eq_ := eqn { from : Tm; to : Tm; lhs : Tm; rhs : Tm; pf : Tm }.
Definition eq_ty (e : eq_) : Ty K := eqv (hom (from e) (to e)) (lhs e) (rhs e).
Definition cmp (f g : map_) : map_ := mp (dom f) (cod_ g) (comp (dom f) (cod_ f) (tm f) (cod_ g) (tm g)).
Definition id_ (a : Tm) : map_ := mp a a (unit_ star a).
Definition same (f : map_) : eq_ := eqn (dom f) (cod_ f) (tm f) (tm f) (refl_ cell (hom (dom f) (cod_ f)) (tm f)).
Definition cells : list (Ty K) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)].
Definition turn (e : eq_) : eq_ := eqn (from e) (to e) (rhs e) (lhs e) (under cells (ob 0 1) (v 3) (v 2) [from e; to e; lhs e; rhs e; pf e]).
(* e, then e′: the right end of e and the left end of e′ have to be the same term *)
Definition thn (e e' : eq_) : eq_ := eqn (from e) (to e) (lhs e) (rhs e')
  (under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5)] (ob 0 1) (v 2) (v 5) [from e; to e; lhs e; rhs e; pf e; rhs e'; pf e']).
Fixpoint path (e : eq_) (es : list eq_) : eq_ := match es with [] => e | e' :: es => path (thn e e') es end.
(* h ; e  and  e ; k *)
Definition pre_ (h : map_) (e : eq_) : eq_ :=
  let c f := comp (dom h) (cod_ h) (tm h) (to e) f in
  eqn (dom h) (to e) (c (lhs e)) (c (rhs e))
    (under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5)] (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5))
       [dom h; cod_ h; tm h; to e; lhs e; rhs e; pf e]).
Definition post_ (e : eq_) (k : map_) : eq_ :=
  let c f := comp (from e) (to e) f (cod_ k) (tm k) in
  eqn (from e) (cod_ k) (c (lhs e)) (c (rhs e))
    (under (cells ++ [star; ob 1 5]) (ob 0 5) (comp (v 0) (v 1) (v 2) (v 5) (v 6)) (comp (v 0) (v 1) (v 3) (v 5) (v 6)) [from e; to e; lhs e; rhs e; pf e; cod_ k; tm k]).
(* (f ; g) ; h ≡ f ; (g ; h),  1 ; f ≡ f  and  f ; 1 ≡ f *)
Definition assoc (f g h : map_) : eq_ := eqn (dom f) (cod_ h) (tm (cmp (cmp f g) h)) (tm (cmp f (cmp g h)))
  (under [star; star; ob 0 1; star; ob 1 3; star; ob 3 5] (ob 0 5)
     (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)) (comp (v 0) (v 1) (v 2) (v 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6)))
     [dom f; cod_ f; tm f; cod_ g; tm g; cod_ h; tm h]).
Definition one_l (f : map_) : eq_ := eqn (dom f) (cod_ f) (tm (cmp (id_ (dom f)) f)) (tm f)
  (under [star; star; ob 0 1] (ob 0 1) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2)) (v 2) [dom f; cod_ f; tm f]).
Definition one_r (f : map_) : eq_ := eqn (dom f) (cod_ f) (tm (cmp f (id_ (cod_ f)))) (tm f)
  (under [star; star; ob 0 1] (ob 0 1) (comp (v 0) (v 1) (v 2) (v 1) (unit_ star (v 1))) (v 2) [dom f; cod_ f; tm f]).
Definition lhs_m (e : eq_) := mp (from e) (to e) (lhs e).
Definition rhs_m (e : eq_) := mp (from e) (to e) (rhs e).
End Equations.
