(* Change the two directed entries in a right-cone equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution FibrationUnaryWhiskering
  NamedTermSubstitution PasteSubstitution UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition prefix_compose := ChiRestrictionEquation.seq_.
Local Definition opposite variance := match variance with Cocart => Cart | Cart => Cocart end.
Local Definition change_outgoing variance side W X a b c j k k' h :=
  ChiRestrictionEquation.chi_compose_comparison (opposite variance) side W X c b a k k' j h.

Section Cone.
Context (variance : sign) (side : side) (W E X p a b z prefix : tm).
Local Definition on f := thenm W E X f p.
Local Definition image m := post_lift_cell variance side W E X a z m p.
Local Definition composite k := prefix_compose variance side W X (on a) (on b) (on z) prefix k.
Definition right_cone_equation m k := eqT (arrv variance side W X (on a) (on z)) (image m) (composite k).

Definition rebase_right_cone_equation m m' k k' r m_path k_path :=
  glue (view (arrv variance side W X (on a) (on z))) [image m; image m'; composite k; composite k']
    [(0, 1, post_lift_arrow_equation variance side W E X p a z m m' m_path);
     (0, 2, r); (2, 3, change_outgoing variance side W X (on a) (on b) (on z) prefix k k' k_path)] 1 3.
End Cone.

Local Lemma prefix_compose_substitution f variance side W X a b c j k :
  sub f (prefix_compose variance side W X a b c j k) =
  prefix_compose variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f j) (sub f k).
Proof.
  unfold prefix_compose, ChiRestrictionEquation.seq_.
  change (term (sub_cel f (thenv variance (celv variance side W X a b j) (celv variance side W X b c k))) =
    term (thenv variance (celv variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f j))
      (celv variance side (sub f W) (sub f X) (sub f b) (sub f c) (sub f k)))).
  rewrite thenv_one_substitution by apply celv_dimension. now rewrite !celv_substitution.
Qed.

Lemma rebase_right_cone_equation_substitution f variance side W E X p a b z prefix m m' k k' r m_path k_path :
  sub f (rebase_right_cone_equation variance side W E X p a b z prefix m m' k k' r m_path k_path) =
  rebase_right_cone_equation variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f a) (sub f b)
    (sub f z) (sub f prefix) (sub f m) (sub f m') (sub f k) (sub f k') (sub f r) (sub f m_path) (sub f k_path).
Proof.
  unfold rebase_right_cone_equation. rewrite subst_glue, <- view_substitution.
  rewrite FibrationUnaryWhiskering.whisker_type_substitution.
  cbn [sub_args map]. unfold image, composite, on.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution, !prefix_compose_substitution.
  unfold change_outgoing, ChiRestrictionEquation.chi_compose_comparison, post_lift_arrow_equation.
  rewrite !subst_gencoh. cbn [sub_args map]. now rewrite !subst_thenm.
Qed.

Local Definition post_unit_parameters variance side :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
   arrv variance side (v 0) (v 1) (v 4) (v 5)].
Local Definition post_unit_type variance side W E X p a z m :=
  let A := arrv variance side W E a z in
  let B := arrv variance side W X (thenm W E X a p) (thenm W E X z p) in
  let image := post_lift_cell variance side W E X a z m p in
  eqT (eqT B image image) (post_lift_arrow_equation variance side W E X p a z m m (reflT A m)) (reflT B image).
Local Definition post_unit variance side W E X p a z m :=
  gencoh (post_unit_parameters variance side)
    (post_unit_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W; E; X; p; a; z; m].

Local Definition compose_unit_parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   arrv variance side (v 0) (v 1) (v 2) (v 3); arrv variance side (v 0) (v 1) (v 3) (v 4)].
Local Definition compose_unit_type variance side W X a b c j k :=
  let A := arrv variance side W X b c in
  let B := arrv variance side W X a c in
  let composite := prefix_compose variance side W X a b c j k in
  eqT (eqT B composite composite) (change_outgoing variance side W X a b c j k k (reflT A k)) (reflT B composite).
Local Definition compose_unit variance side W X a b c j k :=
  gencoh (compose_unit_parameters variance side)
    (compose_unit_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W; X; a; b; c; j; k].

Local Definition rebase_equation_cell variance side W X a z x x' y y' l r k :=
  glue (view (arrv variance side W X a z)) [x; x'; y; y'] [(0, 1, l); (0, 2, r); (2, 3, k)] 1 3.
Local Definition unit_parameters variance side :=
  let A := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let l := eqT A (v 4) (v 4) in let r := eqT A (v 4) (v 5) in let k := eqT A (v 5) (v 5) in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); A; A; l; r; k;
   eqT l (v 6) (reflT A (v 4)); eqT k (v 8) (reflT A (v 5))].
Local Definition unit_type variance side W X a z x y l r k :=
  eqT (eqT (arrv variance side W X a z) x y) r
    (rebase_equation_cell variance side W X a z x x y y l r k).
Definition rebase_right_equation_unit variance side W E X p a b z prefix m k r :=
  let on f := thenm W E X f p in
  let x := post_lift_cell variance side W E X a z m p in
  let y := prefix_compose variance side W X (on a) (on b) (on z) prefix k in
  let l := post_lift_arrow_equation variance side W E X p a z m m (reflT (arrv variance side W E a z) m) in
  let q := change_outgoing variance side W X (on a) (on b) (on z) prefix k k
    (reflT (arrv variance side W X (on b) (on z)) k) in
  gencoh (unit_parameters variance side)
    (unit_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; on a; on z; x; y; l; r; q; post_unit variance side W E X p a z m;
     compose_unit variance side W X (on a) (on b) (on z) prefix k].
