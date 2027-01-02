(* Shape and scope of the native unary postcomposition result. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowFuel CompositeScope EqualityLadderContraction EqualityLadderFormation PastingRenaming
  NamedScope ReflexivityEquality ReflexivityTemplate ContractionReflexivityTyping Presupposition CoherenceSound RunSound SimultaneousWhiskDisk SimultaneousWhiskDiskSyntax SubstitutionJudgment TermFormation WhiskScope.
From CaTTExp.Facts Require Import UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
From CaTTExp.Facts Require Import ScopeTraversal TypingScope.
Import ListNotations.

Definition unary_post_generic_result H :=
  lower_ty (length (unary_post_generic_context H)) (unary_post_generic_domain H).

Lemma unary_post_generic_length H :
  length (unary_post_generic_context H) = S (length (unary_post_generic_levels H)).
Proof.
  unfold unary_post_generic_context. rewrite tel_ctx_length, length_app. cbn [length]. lia.
Qed.

Local Lemma unary_post_numbered_template W X g fs :
  let H := Hom (Some ([W],X)) g fs in let G := unary_post_generic_hom H in
  unary_post_generic_context G = unary_post_generic_context H /\
  unary_post_generic_result G = unary_post_generic_result H.
Proof.
  intros H G.
  assert (arity : length (inputs G) = 1) by reflexivity.
  assert (same : unary_post_generic_hom G = G).
  { unfold unary_post_generic_hom at 1. rewrite arity. unfold G, unary_post_generic_hom.
    apply SimultaneousWhiskDiskSyntax.numbered_hom_idempotent. }
  assert (degree : dim G = dim H) by (unfold G, unary_post_generic_hom; apply numbered_dimension).
  assert (levels : unary_post_generic_levels G = unary_post_generic_levels H).
  { unfold unary_post_generic_levels. rewrite same, arity. unfold numbered_types. now rewrite degree. }
  assert (context : unary_post_generic_context G = unary_post_generic_context H).
  { unfold unary_post_generic_context. now rewrite levels, same. }
  split; [exact context|].
  unfold unary_post_generic_result, unary_post_generic_domain. now rewrite context, same, arity.
Qed.

Lemma unary_post_numbered_endpoint W X g fs (last : bool) :
  fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in let G := unary_post_generic_hom H in
  let n := length (unary_post_generic_levels H) in
  term (postc (Cel G (var (if last then S n else n))) (var 2) (var 3)) =
  coh (unary_post_generic_context H) (unary_post_generic_result H)
    (var (if last then S n else n) :: rev (vs 0 n)).
Proof.
  intros has_faces H G n.
  assert (faces_G : faces G <> []).
  { intro empty. pose proof (numbered_dimension H 4) as same.
    change (dim G = length fs) in same.
    unfold dim at 1 in same. rewrite empty in same.
    destruct fs; [contradiction|discriminate]. }
  rewrite unary_post_whisk_term by exact faces_G.
  unfold gencoh. fold (unary_post_generic_context G).
  replace (length (unary_post_generic_levels G ++ [ty_of (unary_post_generic_hom G)]))
    with (length (unary_post_generic_context G)) by (unfold unary_post_generic_context; now rewrite tel_ctx_length).
  fold (unary_post_generic_result G).
  destruct (unary_post_numbered_template W X g fs) as [context result].
  fold H G in context, result. rewrite context, result.
  change ((coh (unary_post_generic_context H) (unary_post_generic_result H)
    (rev (vs 0 4 ++ face_args G ++ [var (if last then S n else n)]))) =
    coh (unary_post_generic_context H) (unary_post_generic_result H)
      (var (if last then S n else n) :: rev (vs 0 n))).
  assert (faces_shape : face_args G = vs 4 (2*dim H)).
  { unfold G, unary_post_generic_hom. apply SimultaneousWhiskDiskSyntax.numbered_face_arguments. }
  rewrite faces_shape.
  assert (levels : n = 4 + 2 * dim H).
  { unfold n, unary_post_generic_levels. now rewrite length_app, numbered_types_length. }
  rewrite app_assoc.
  rewrite SimultaneousWhiskDiskSyntax.concatenate_vs_zero, <- levels.
  rewrite rev_app_distr. cbn [rev app].
  reflexivity.
Qed.

Lemma unary_post_lower_endpoint W X g fs (last : bool) :
  fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in let G := unary_post_generic_hom H in
  let n := length (unary_post_generic_levels H) in
  lower (3+n) (term (postc (Cel G (var (if last then S n else n))) (var 2) (var 3))) =
  coh (unary_post_generic_context H) (unary_post_generic_result H)
    (var (if last then 1 else 2) :: vs 3 n).
Proof.
  intros has_faces H G n.
  pose proof (unary_post_numbered_endpoint W X g fs last has_faces) as endpoint.
  change (term (postc (Cel G (var (if last then S n else n))) (var 2) (var 3)) =
    coh (unary_post_generic_context H) (unary_post_generic_result H)
      (var (if last then S n else n) :: rev (vs 0 n))) in endpoint.
  rewrite endpoint.
  change (coh (unary_post_generic_context H) (unary_post_generic_result H)
    (var (3+n-1-(if last then S n else n)) :: map (lower (3+n)) (rev (vs 0 n))) =
    coh (unary_post_generic_context H) (unary_post_generic_result H)
      (var (if last then 1 else 2) :: vs 3 n)).
  rewrite SimultaneousWhiskDiskSyntax.lower_reversed_levels.
  destruct last; repeat f_equal; lia.
Qed.

Lemma unary_post_generic_domain_snoc W X g fs k x y :
  let H := Hom (Some ([W],X)) g fs in let K := with_face H k x y in
  let G := unary_post_generic_hom H in
  let n := length (unary_post_generic_levels H) in
  unary_post_generic_domain K =
    cell k (unary_post_gap H) (unary_post_generic_domain H)
      (term (postc (Cel G (var n)) (var 2) (var 3)))
      (term (postc (Cel G (var (S n))) (var 2) (var 3))).
Proof.
  intros H K G n.
  assert (numbered : unary_post_generic_hom K = with_face G k (var n) (var (S n))).
  { unfold unary_post_generic_hom, K. change (inputs (with_face H k x y)) with (inputs H).
    rewrite endpoint_numbered_snoc. fold G.
    unfold n, unary_post_generic_levels.
    rewrite length_app, numbered_types_length, Nat.add_1_r. reflexivity. }
  unfold unary_post_generic_domain at 1. rewrite numbered.
  change (ty_of (unary_post_result_hom (var 2) (var 3) (with_face G k (var n) (var (S n)))) =
    cell k (unary_post_gap H) (unary_post_generic_domain H)
      (term (postc (Cel G (var n)) (var 2) (var 3)))
      (term (postc (Cel G (var (S n))) (var 2) (var 3)))).
  rewrite unary_post_result_type_snoc. destruct g; reflexivity.
Qed.

Lemma unary_post_lower_result_snoc W X g fs k x y :
  fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in let K := with_face H k x y in
  let n := length (unary_post_generic_levels H) in
  unary_post_generic_result K =
    cell k (unary_post_gap H) (lower_ty (3+n) (unary_post_generic_domain H))
      (coh (unary_post_generic_context H) (unary_post_generic_result H) (var 2 :: vs 3 n))
      (coh (unary_post_generic_context H) (unary_post_generic_result H) (var 1 :: vs 3 n)).
Proof.
  intros nonempty H K n.
  set (G := unary_post_generic_hom H).
  assert (depth : length (unary_post_generic_context K) = 3+n).
  { unfold K, H. rewrite unary_post_generic_context_snoc.
    cbn [length]. now rewrite unary_post_generic_length. }
  assert (left : lower (3+n) (term (postc (Cel G (var n)) (var 2) (var 3))) =
    coh (unary_post_generic_context H) (unary_post_generic_result H) (var 2 :: vs 3 n))
    by exact (unary_post_lower_endpoint W X g fs false nonempty).
  assert (right : lower (3+n) (term (postc (Cel G (var (S n))) (var 2) (var 3))) =
    coh (unary_post_generic_context H) (unary_post_generic_result H) (var 1 :: vs 3 n))
    by exact (unary_post_lower_endpoint W X g fs true nonempty).
  unfold unary_post_generic_result at 1. rewrite depth.
  assert (domain : unary_post_generic_domain K =
    cell k (unary_post_gap H) (unary_post_generic_domain H)
      (term (postc (Cel G (var n)) (var 2) (var 3)))
      (term (postc (Cel G (var (S n))) (var 2) (var 3))))
    by exact (unary_post_generic_domain_snoc W X g fs k x y).
  rewrite domain.
  change ((cell k (unary_post_gap H) (lower_ty (3+n) (unary_post_generic_domain H))
    (lower (3+n) (term (postc (Cel G (var n)) (var 2) (var 3))))
    (lower (3+n) (term (postc (Cel G (var (S n))) (var 2) (var 3))))) =
    cell k (unary_post_gap H) (lower_ty (3+n) (unary_post_generic_domain H))
      (coh (unary_post_generic_context H) (unary_post_generic_result H) (var 2 :: vs 3 n))
      (coh (unary_post_generic_context H) (unary_post_generic_result H) (var 1 :: vs 3 n))).
  now rewrite left, right.
Qed.

Lemma unary_post_lower_result_single W X g k t u :
  unary_post_generic_result (Hom (Some ([W],X)) g [(k,t,u)]) =
    cell k (unary_post_gap (Hom (Some ([W],X)) g [])) (mapT (var 6) (var 4))
      (thenm (var 6) (var 5) (var 4) (var 2) (var 3))
      (thenm (var 6) (var 5) (var 4) (var 1) (var 3)).
Proof. destruct g; reflexivity. Qed.

Lemma unary_post_generic_levels_length W X g fs :
  length (unary_post_generic_levels (Hom (Some ([W],X)) g fs)) = 4 + 2 * length fs.
Proof. unfold unary_post_generic_levels. now rewrite length_app, numbered_types_length. Qed.

Lemma unary_post_generic_domain_scope_with Sigma flavor W X g fs :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun face : kind * tm * tm => fst (fst face) = flavor) fs ->
  (forall F, Forall (fun face : kind * tm * tm => fst (fst face) = flavor) F ->
    derivable Sigma (j_ctx (unary_post_generic_context (Hom (Some ([W],X)) g F)))) ->
  let H := Hom (Some ([W],X)) g fs in
  scoped_ty (length (unary_post_generic_levels H)) (unary_post_generic_domain H).
Proof.
  intros checked gap.
  induction fs as [|[[k x] y] fs IH] using rev_ind; cbn zeta; intros all context_form.
  - change (scoped_ty 4 (mapT (var 0) (var 2))). cbn. lia.
  - apply Forall_app in all as [inner _].
    set (H := Hom (Some ([W],X)) g fs).
    set (n := length (unary_post_generic_levels H)).
    assert (width : length (unary_post_generic_levels (with_face H k x y)) = n + 2).
    { unfold n, H, with_face. cbn [base_of gap_of faces].
      rewrite !unary_post_generic_levels_length, length_app. cbn [length]. lia. }
    change (scoped_ty (length (unary_post_generic_levels (with_face H k x y)))
      (unary_post_generic_domain (with_face H k x y))).
    rewrite width, (unary_post_generic_domain_snoc W X g fs).
    fold H n. cbn [scoped_ty]. split.
    + apply (scoped_ty_weaken_depth n); [apply Nat.le_add_r|exact (IH inner context_form)].
    + assert (cases : fs = [] \/ fs <> []) by (destruct fs; [now left|right; discriminate]).
      destruct cases as [->|nonempty].
      * change (scoped_tm 6 (thenm (var 0) (var 1) (var 2) (var 4) (var 3)) /\
          scoped_tm 6 (thenm (var 0) (var 1) (var 2) (var 5) (var 3))).
        split; apply thenm_scope; cbn [scoped_tm]; lia.
      * assert (endpoints : forall last : bool, scoped_tm (n+2) (term (postc
          (Cel (unary_post_generic_hom H) (var (if last then S n else n))) (var 2) (var 3)))).
        { intro last. pose proof (unary_post_numbered_endpoint W X g fs last nonempty) as equation.
          change (term (postc (Cel (unary_post_generic_hom H) (var (if last then S n else n)))
            (var 2) (var 3)) = coh (unary_post_generic_context H) (unary_post_generic_result H)
            (var (if last then S n else n) :: rev (vs 0 n))) in equation.
          rewrite equation. cbn [scoped_tm]. split.
          - exact (checked_context_scope Sigma checked _
              (context_form fs inner)).
          - split.
            + unfold unary_post_generic_result.
              apply (rename_ty_scope _ n); [|exact (IH inner context_form)].
              rewrite unary_post_generic_length. fold n. lia.
            + cbn [scoped_all scoped_tm]. split; [destruct last; lia|].
              apply scoped_all_iff_Forall, Forall_rev, scoped_all_iff_Forall, scoped_variable_list. lia. }
        exact (conj (endpoints false) (endpoints true)).
Qed.
