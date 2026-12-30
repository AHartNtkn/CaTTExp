(* The signed boundary equation of kernel chains and its transport by image. *)
From Stdlib Require Import Lists.List ZArith.BinInt setoid_ring.ZArithRing Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex.
From CaTTExp.Facts Require Import BoundaryFaces GeneratorChecks.
Import ListNotations.
Open Scope Z_scope.

Definition signed_cells (p : list (bool * gcell)) : chain gcell :=
  map (fun '(s, G) => (G, if (s : bool) then -1 else 1)) p.

Definition chain_boundary D z : chain gcell :=
  flat_map (fun G => signed_cells (boundary D G)) z.

Definition extend_image v : chain gcell -> chain gcell :=
  extend (fun G => positive_chain (image v G)).

Local Lemma evaluate_signed_cells p test :
  evaluate (signed_cells p) test =
    evaluate (positive_chain (map snd (filter (fun b => eqb (fst b) false) p))) test -
    evaluate (positive_chain (map snd (filter (fun b => eqb (fst b) true) p))) test.
Proof.
  induction p as [|[s G] p IH]; [reflexivity|].
  unfold signed_cells in IH.
  destruct s;
    cbn [signed_cells map fst snd eqb filter evaluate];
    rewrite IH, evaluate_positive_cons; ring.
Qed.

Lemma evaluate_chain_boundary D z test :
  evaluate (chain_boundary D z) test =
    evaluate (positive_chain (part D false z)) test -
    evaluate (positive_chain (part D true z)) test.
Proof.
  induction z as [|G z IH]; [reflexivity|].
  rewrite (part_cons D false G z), (part_cons D true G z), !evaluate_positive_app.
  replace (chain_boundary D (G :: z)) with (signed_cells (boundary D G) ++ chain_boundary D z) by reflexivity.
  rewrite evaluate_app, IH, evaluate_signed_cells.
  cbn [part flat_map]. rewrite !app_nil_r. ring.
Qed.

Lemma chain_boundary_balance_iff D z a b :
  Permutation (part D false z ++ a) (part D true z ++ b) <->
  forall test, evaluate (chain_boundary D z) test =
    evaluate (positive_chain b) test - evaluate (positive_chain a) test.
Proof.
  rewrite <- (positive_chain_equiv gcell_eq_dec). unfold chain_eq.
  split; intros H test; specialize (H test);
    rewrite evaluate_chain_boundary, !evaluate_positive_app in *;
    lia.
Qed.

Lemma evaluate_image_chain v z test :
  evaluate (positive_chain (flat_map (image v) z)) test =
    evaluate (positive_chain z) (fun G => evaluate (positive_chain (image v G)) test).
Proof.
  induction z as [|G z IH]; [reflexivity|].
  cbn [flat_map]. now rewrite evaluate_positive_app, evaluate_positive_cons, IH.
Qed.

Definition image_generator_boundary D E v G : Prop :=
  chain_eq (chain_boundary E (image v G)) (extend_image v (signed_cells (boundary D G))).

Theorem image_chain_boundary D E v z :
  Forall (image_generator_boundary D E v) z ->
  chain_eq (chain_boundary E (flat_map (image v) z)) (extend_image v (chain_boundary D z)).
Proof.
  intros generators test. induction generators as [|G z head tail IH]; [reflexivity|].
  cbn [flat_map]. unfold chain_boundary at 1.
  rewrite flat_map_app, evaluate_app.
  fold (chain_boundary E (image v G)) (chain_boundary E (flat_map (image v) z)).
  rewrite head, IH. unfold extend_image. rewrite !evaluate_extend.
  replace (chain_boundary D (G :: z)) with (signed_cells (boundary D G) ++ chain_boundary D z) by reflexivity.
  now rewrite evaluate_app.
Qed.

Theorem image_boundary_balance D E v z a b :
  Forall (image_generator_boundary D E v) z ->
  Permutation (part D false z ++ a) (part D true z ++ b) ->
  Permutation (part E false (flat_map (image v) z) ++ flat_map (image v) a)
              (part E true (flat_map (image v) z) ++ flat_map (image v) b).
Proof.
  intros generators balanced. apply chain_boundary_balance_iff. intro test.
  rewrite (image_chain_boundary D E v z generators).
  unfold extend_image. rewrite evaluate_extend, !evaluate_image_chain.
  exact (proj1 (chain_boundary_balance_iff D z a b) balanced _).
Qed.
