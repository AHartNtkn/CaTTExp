(* Generators of the arrow classifier for a full carrier over ⋆ (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments FullStar.
From CaTTExp.Facts Require Import ConeSubstitution InverseResidualSubstitution PasteSubstitution PullConeSubstitution
  SourceSubstitution TypedSliceProjectionSources.
Import ListNotations.

Theorem full_star_classifier_legs_typed Σ Γ X F :
  let H := full_star_arrows X F in
  derivable Σ (j_tm Γ (gen H 0) star) ->
  derivable Σ (j_tm Γ (gen H 1) (maps [gen H 0] X)) /\
  derivable Σ (j_tm Γ (gen H 2) (maps [gen H 0] X)).
Proof.
  intros H object. split; apply TypedSliceProjectionSources.typed_generator_from_typed_object; try exact object.
  - change (1 < 5). lia.
  - change (maps [gen H 0] ((wk (length [gen H 0]) X)[! [gen H 0]]) =
      maps [gen H 0] X).
    now rewrite SourceSubstitution.subst_args_cancel_wk.
  - change (2 < 5). lia.
  - change (maps [gen H 0] ((wk (length [gen H 1; gen H 0]) X)[! [gen H 1; gen H 0]]) =
      maps [gen H 0] X).
    now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma weakened_family_projection n G i :
  length G = fib_size -> i < 2 ->
  part_of (map (wk n) G) i = wk n (part_of G i).
Proof.
  intros width index. unfold part_of.
  rewrite (@nth_indep tm _ _ (var 0) (wk n (var 0))) by (rewrite length_map, width; unfold fib_size; lia).
  apply map_nth.
Qed.

Local Lemma pulled_arrow_map_instance X G W a b args :
  length G = fib_size ->
  let n := length args in
  let E' := part_of (map (wk n) G) 0 in let p' := part_of (map (wk n) G) 1 in
  let E := part_of G 0 in let p := part_of G 1 in let f := sub (at_ args) in
  (maps [pull E' W (wk n X) p' a] (pull E' W (wk n X) p' b))[^args] =
  maps [pull E (f W) X p (f a)] (pull E (f W) X p (f b)).
Proof.
  intro width. cbv zeta.
  rewrite !(weakened_family_projection _ G 0 width ltac:(lia)),
    !(weakened_family_projection _ G 1 width ltac:(lia)), InverseResidualSubstitution.subst_maps.
  cbn [sub_args map]. unfold pull. rewrite !subst_pull_part.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma pulled_arrow_square_instance X G W a b g args :
  length G = fib_size ->
  let n := length args in
  let E' := part_of (map (wk n) G) 0 in let p' := part_of (map (wk n) G) 1 in
  let P := gen (pull_sg E' W (wk n X) p' a) in let Q := gen (pull_sg E' W (wk n X) p' b) in
  let E := part_of G 0 in let p := part_of G 1 in let f := sub (at_ args) in
  let P' := gen (pull_sg E (f W) X p (f a)) in let Q' := gen (pull_sg E (f W) X p (f b)) in
  (eqm (P 0) W (thenm (P 0) (Q 0) W g (Q 2)) (P 2))[^args] =
  eqm (P' 0) (f W) (thenm (P' 0) (Q' 0) (f W) (f g) (Q' 2)) (P' 2).
Proof.
  intro width. cbv zeta.
  rewrite !(weakened_family_projection _ G 0 width ltac:(lia)),
    !(weakened_family_projection _ G 1 width ltac:(lia)).
  unfold eqm, mapT. rewrite subst_eqT, InverseResidualSubstitution.subst_maps.
  cbn [sub_args map]. rewrite subst_thenm, !subst_pull_part.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem full_star_classifier_cell_typed Σ Γ X v s G :
  let F := Fam v s G in
  let H := full_star_arrows X F in
  let E := fam_total F in let p := fam_map F in
  let '(a, b) := match v with
    | Cart => (gen H 1, gen H 2) | Cocart => (gen H 2, gen H 1) end in
  let P := pull_sg E (gen H 0) X p b in let Q := pull_sg E (gen H 0) X p a in
  length G = fib_size ->
  derivable Σ (j_tm Γ (gen H 0) star) ->
  derivable Σ (j_tm Γ (gen H 3) (maps [gen P 0] (gen Q 0))) /\
  derivable Σ (j_tm Γ (gen H 4)
    (eqm (gen P 0) (gen H 0) (thenm (gen P 0) (gen Q 0) (gen H 0) (gen H 3) (gen Q 2)) (gen P 2))).
Proof.
  intros F H E p.
  destruct v; cbn beta iota; intros P Q width object.
  all: split; apply TypedSliceProjectionSources.typed_generator_from_typed_object; try exact object.
  all: try (change (3 < 5); lia); try (change (4 < 5); lia).
  all: unfold Q, P.
  all: let source := constr:(fun i => pull
    (part_of (map (wk 3) G) 0) (var 2) (wk 3 X)
    (part_of (map (wk 3) G) 1) (var i)) in
    let displayed := constr:(fun i j => maps [source i] (source j)) in
    match goal with
    | |- _ = ?A =>
      first [change ((displayed 1 0)[^ [gen H 2; gen H 1; gen H 0]] = A)
            |change ((displayed 0 1)[^ [gen H 2; gen H 1; gen H 0]] = A)
            |idtac]
    end.
  all: cbn beta zeta.
  all: try solve [clearbody H; apply pulled_arrow_map_instance; exact width].
  all: let source := constr:(fun i => pull_sg
    (part_of (map (wk 1) (map (wk 3) G)) 0) (var 3) (wk 1 (wk 3 X))
    (part_of (map (wk 1) (map (wk 3) G)) 1) (var i)) in
    let displayed := constr:(fun i j =>
      let A := source i in let B := source j in
      eqm (gen A 0) (var 3) (thenm (gen A 0) (gen B 0) (var 3) (var 0) (gen B 2)) (gen A 2)) in
    match goal with
    | |- _ = ?T =>
      first [change ((displayed 2 1)[^ [gen H 3; gen H 2; gen H 1; gen H 0]] = T)
            |change ((displayed 1 2)[^ [gen H 3; gen H 2; gen H 1; gen H 0]] = T)]
    end.
  all: cbn beta zeta.
  all: assert (composed : map (wk 1) (map (wk 3) G) = map (wk 4) G)
    by (rewrite map_map; apply map_ext; apply wk_add).
  all: rewrite composed, wk_add.
  all: clearbody H.
  all: apply pulled_arrow_square_instance; exact width.
Qed.
