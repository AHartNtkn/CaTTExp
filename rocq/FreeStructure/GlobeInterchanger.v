(* The Def 6 orientation test for two globes with one directed arrow each.
   The labels and base types are arbitrary, and the table operations are
   those of the tensor of their actual lambda complexes. *)
From Stdlib Require Import ZArith.BinInt Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex Nu PlanarPieces TensorInterchanger.
Open Scope Z_scope.

Definition single_arrow_globe (source arrow target : nat) : globe :=
  Glob source [(Glob arrow [], target)].

Local Lemma single_arrow_declarations D g A x e y :
  globular D g A (single_arrow_globe x e y) ->
  D x = A /\ D y = A /\ D e = cell To g A (var x) (var y).
Proof.
  intros typed. inversion typed as [B v parts source tail]; subst.
  inversion tail as [|B v P w parts middle target _]; subst.
  inversion middle as [B v parts label _]; subst.
  now repeat split.
Qed.

Section SingleArrow.
Context (D : look) (g : nat) (A : ty) (x e y : nat)
    (typed : globular D g A (single_arrow_globe x e y))
    (distinct : NoDup (globe_vars (single_arrow_globe x e y))).
Local Abbreviation P := (single_arrow_globe x e y).
Local Abbreviation K := (lambda_complex D A P g typed).

Definition lambda_arrow_basis : single_arrow_basis K.
Proof.
  assert (has_x : name_present (globe_vars P) x = true) by (apply name_present_spec; now left).
  assert (has_e : name_present (globe_vars P) e = true) by (apply name_present_spec; now right; left).
  assert (has_y : name_present (globe_vars P) y = true) by (apply name_present_spec; now right; right; left).
  pose (source := (exist (fun c => name_present (globe_vars P) c = true) x has_x : dc_basis K)).
  pose (arrow := (exist (fun c => name_present (globe_vars P) c = true) e has_e : dc_basis K)).
  pose (target := (exist (fun c => name_present (globe_vars P) c = true) y has_y : dc_basis K)).
  destruct (single_arrow_declarations D g A x e y typed) as (type_x & type_y & type_e).
  assert (grade_x : dc_degree (d := K) source = O).
  { change (levels (D x) - levels A = O)%nat. now rewrite type_x, Nat.sub_diag. }
  assert (grade_y : dc_degree (d := K) target = O).
  { change (levels (D y) - levels A = O)%nat. now rewrite type_y, Nat.sub_diag. }
  assert (grade_e : dc_degree (d := K) arrow = 1%nat).
  { change (levels (D e) - levels A = 1)%nat. rewrite type_e. cbn [levels]. lia. }
  refine {| arrow_source := source; arrow_target := target; arrow_label := arrow;
            source_degree_zero := grade_x; target_degree_zero := grade_y; arrow_degree_one := grade_e;
            single_arrow_eq_dec := lambda_basis_eq_dec D A P g typed |}.
  - change ((if (dc_degree (d := K) source =? O)%nat then 1 else 0) = 1). now rewrite grade_x.
  - change ((if (dc_degree (d := K) target =? O)%nat then 1 else 0) = 1). now rewrite grade_y.
  - assert (positive : (0 < globe_degree D A P arrow)%nat).
    { change (0 < dc_degree (d := K) arrow)%nat. lia. }
    destruct (globe_boundary_faces D A P g typed arrow positive)
      as (B & s & t & declaration & _ & _ & _ & _ & boundary).
    change (D e = cell To g B (var (basis_name s)) (var (basis_name t))) in declaration. rewrite type_e in declaration.
    injection declaration as same_type same_source same_target.
    assert (s = source) by (apply basis_name_injective; now symmetry).
    assert (t = target) by (apply basis_name_injective; now symmetry).
    now subst s t.
  - intro same. apply (f_equal (@basis_name (globe_vars P))) in same.
    change (x = y) in same. change (NoDup [x; e; y]) in distinct.
    apply NoDup_cons_iff in distinct as [absent _].
    apply absent. right. now left.
  - intros c positive. pose proof (basis_present _ c) as present.
    change (In (basis_name c) [x; e; y]) in present.
    change (0 < levels (D (basis_name c)) - levels A)%nat in positive.
    destruct present as [source_name|[arrow_name|[target_name|[]]]].
    + rewrite <- source_name, type_x in positive. lia.
    + apply basis_name_injective. now symmetry.
    + rewrite <- target_name, type_y in positive. lia.
Defined.

End SingleArrow.

Section Orientations.
Context (D E : look) (g h : nat) (A B : ty) (f alpha f' q beta q' : nat)
  (typed_alpha : globular D g A (single_arrow_globe f alpha f'))
  (typed_beta : globular E h B (single_arrow_globe q beta q'))
  (distinct_alpha : NoDup (globe_vars (single_arrow_globe f alpha f')))
  (distinct_beta : NoDup (globe_vars (single_arrow_globe q beta q'))).

Local Abbreviation K := (lambda_complex D A (single_arrow_globe f alpha f') g typed_alpha).
Local Abbreviation L := (lambda_complex E B (single_arrow_globe q beta q') h typed_beta).
Local Abbreviation a := (lambda_arrow_basis D g A f alpha f' typed_alpha distinct_alpha).
Local Abbreviation b := (lambda_arrow_basis E h B q beta q' typed_beta distinct_beta).

(* In the last-gap order K,L, beta then alpha lies below alpha then beta. *)
Theorem last_gap_globe_interchanger :
  (exists z : nu (tensor_complex K L) 2,
    nu_filler (tensor_complex K L) 1 (second_then_first K L a b) (first_then_second K L a b) z /\
    forall z', nu_filler (tensor_complex K L) 1 (second_then_first K L a b) (first_then_second K L a b) z' ->
      nu_equal (tensor_complex K L) 2 z' z) /\
  (forall z, ~ nu_filler (tensor_complex K L) 1 (first_then_second K L a b) (second_then_first K L a b) z).
Proof.
  split; [|apply tensor_interchanger_no_reverse].
  exists (tensor_interchanger K L a b). split.
  - apply tensor_interchanger_faces.
  - apply tensor_interchanger_unique.
Qed.

(* Reversing the factor order gives the first gap. Its second factor is
   alpha, so alpha then beta lies below beta then alpha. *)
Theorem first_gap_globe_interchanger :
  (exists z : nu (tensor_complex L K) 2,
    nu_filler (tensor_complex L K) 1 (second_then_first L K b a) (first_then_second L K b a) z /\
    forall z', nu_filler (tensor_complex L K) 1 (second_then_first L K b a) (first_then_second L K b a) z' ->
      nu_equal (tensor_complex L K) 2 z' z) /\
  (forall z, ~ nu_filler (tensor_complex L K) 1 (first_then_second L K b a) (second_then_first L K b a) z).
Proof.
  split; [|apply tensor_interchanger_no_reverse].
  exists (tensor_interchanger L K b a). split.
  - apply tensor_interchanger_faces.
  - apply tensor_interchanger_unique.
Qed.

End Orientations.

Section TwoArrowTree.
Context (first : bool) (X Y Z f alpha f' q beta q' : nat).
Local Abbreviation gap := (if first then O else S O).
Local Abbreviation inner := (Vertex (single_arrow_globe f alpha f') gap Y [Edge X]).
Local Abbreviation outer := (Vertex (single_arrow_globe q beta q') gap Z [inner]).

(* In the planar input word the first gap places beta before alpha, and
   the last gap places alpha before beta. These are the factors above. *)
Theorem two_arrow_gap_factors :
  gap_factors outer gap = if first then [outer; inner] else [inner; outer].
Proof.
  rewrite (unary_gap_factors_order first outer).
  - now destruct first.
  - repeat constructor.
Qed.

Theorem two_arrow_tree_planar D :
  D X = star -> D Y = star -> D Z = star ->
  globular D gap (maps [var X] (var Y)) (single_arrow_globe f alpha f') ->
  globular D gap (maps [var Y] (var Z)) (single_arrow_globe q beta q') ->
  planar D outer.
Proof.
  intros type_X type_Y type_Z typed_alpha typed_beta.
  apply planar_vertex; [exact type_Z|destruct first; cbn; lia|exact typed_beta|].
  constructor; [|constructor].
  apply planar_vertex; [exact type_Y|destruct first; cbn; lia|exact typed_alpha|].
  constructor; [now apply planar_edge|constructor].
Qed.

End TwoArrowTree.
