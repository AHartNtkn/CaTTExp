(* The directed component of a morphism between arbitrary comma points (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution PullbackMorphismFormation SourceSubstitution.
Import ListNotations.

Lemma full_star_comma_directed_morphism_shape v s E X p N en xn φn M em xm φm k i j :
  let Q := comma_sg v s E X p in
  let σ := [φn; xn; en; N] in let τ := [φm; xm; em; M] in
  let old := pre N k (celv v s M X (thenm M E X em p) xm φm) in
  mor_ty Last (entries Q) 3 σ τ [j; i; k] (one_mor Last (entries Q) σ) =
  eqT (ty_of (hom_of old)) (carried_ (part_at Q σ 3) [j; i; k; xm; em; M]) (term old).
Proof.
  cbn zeta.
  set (first := field (mapT (var 0) (wk 1 E)) [Some 1]).
  set (second := field (mapT (var 1) (wk 2 X)) [Some 1]).
  set (A := arrv v s (var 2) (wk 3 X)
    (thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p)) (var 0)).
  set (tail := [second; first; carrier]).
  assert (shape : comma_sg v s E X p = Sg Last (field A [Some 1] :: tail)).
  { unfold A, tail, first, second. destruct v, s; reflexivity. }
  rewrite shape.
  match goal with |- _ = ?T =>
    change (comp_at self_pull Last tail (atom_of A [Some 1]) [xn; en; N] [xm; em; M]
      [j; i; k] (one_mor Last tail [xn; en; N]) φn φm = T)
  end.
  assert (cone : carrier_cone tail).
  { unfold tail, second, first.
    apply (carrier_cone_field [field (mapT (var 0) (wk 1 E)) [Some 1]]
      (mapT (var 1) (wk 2 X)) (wk 2 X)).
    - exact (carrier_cone_field [] (mapT (var 0) (wk 1 E)) (wk 1 E)
        carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)).
    - reflexivity.
    - apply Nat.le_0_l.
    - apply Nat.le_0_l. }
  assert (base : base_of (view A) = Some ([var 2], wk 3 X)) by (unfold A; destruct v; reflexivity).
  pose proof (carrier_cone_morphism_comparison [] [] [second; first] A (wk 3 X)
    φn [xn; en; N] φm [xm; em; M] [j; i; k] eq_refl cone base eq_refl eq_refl) as row.
  cbn [app] in row. fold tail in row. rewrite row.
  assert (image : A[^ [xm; em; M]] = arrv v s M X (thenm M E X em p) xm).
  { unfold A. destruct v; cbn [arrv cellT sub_ty tr_ty]; fold sub.
    all: rewrite subst_thenm.
    all: now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Lemma full_star_comma_total_morphism_shape v s E X p N en xn φn M em xm φm k :
  let Q := comma_sg v s E X p in
  let σ := [φn; xn; en; N] in let τ := [φm; xm; em; M] in
  mor_ty Last (entries Q) 1 σ τ [k] (one_mor Last (entries Q) σ) =
  eqm N E (carried_ (part_at Q σ 1) [k; M]) (thenm N M E k em).
Proof.
  cbn zeta.
  set (A := mapT (var 0) (wk 1 E)).
  set (second := field (mapT (var 1) (wk 2 X)) [Some 1]).
  set (third := field (arrv v s (var 2) (wk 3 X)
    (thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p)) (var 0)) [Some 1]).
  assert (shape : comma_sg v s E X p = Sg Last [third; second; field A [Some 1]; carrier]).
  { unfold third, second, A. destruct v, s; reflexivity. }
  rewrite shape.
  match goal with |- _ = ?T =>
    change (comp_at self_pull Last [carrier] (atom_of A [Some 1])
      [N] [M] [k] (one_mor Last [carrier] [N]) en em = T)
  end.
  pose proof (carrier_cone_morphism_comparison [third; second] [φn; xn] [] A (wk 1 E)
    en [N] em [M] [k] eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as row.
  cbn [app] in row. rewrite row.
  assert (image : A[^ [M]] = mapT M E).
  { unfold A. change (mapT M ((wk (length [M]) E)[! [M]]) = mapT M E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Lemma full_star_comma_target_morphism_shape v s E X p N en xn φn M em xm φm k i :
  let Q := comma_sg v s E X p in
  let σ := [φn; xn; en; N] in let τ := [φm; xm; em; M] in
  mor_ty Last (entries Q) 2 σ τ [i; k] (one_mor Last (entries Q) σ) =
  eqm N X (carried_ (part_at Q σ 2) [i; k; em; M]) (thenm N M X k xm).
Proof.
  cbn zeta.
  set (first := field (mapT (var 0) (wk 1 E)) [Some 1]).
  set (A := mapT (var 1) (wk 2 X)).
  set (third := field (arrv v s (var 2) (wk 3 X)
    (thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p)) (var 0)) [Some 1]).
  assert (shape : comma_sg v s E X p = Sg Last [third; field A [Some 1]; first; carrier]).
  { unfold third, A, first. destruct v, s; reflexivity. }
  rewrite shape.
  match goal with |- _ = ?T =>
    change (comp_at self_pull Last [first; carrier] (atom_of A [Some 1])
      [en; N] [em; M] [i; k] (one_mor Last [first; carrier] [en; N]) xn xm = T)
  end.
  assert (cone : carrier_cone [first; carrier]).
  { unfold first. exact (carrier_cone_field [] (mapT (var 0) (wk 1 E)) (wk 1 E)
      carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)). }
  pose proof (carrier_cone_morphism_comparison [third] [φn] [first] A (wk 2 X)
    xn [en; N] xm [em; M] [i; k] eq_refl cone eq_refl eq_refl eq_refl) as row.
  cbn [app] in row. rewrite row.
  assert (image : A[^ [em; M]] = mapT M X).
  { unfold A. change (mapT M ((wk (length [em;M]) X)[! [em;M]]) = mapT M X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.
