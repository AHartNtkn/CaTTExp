(* Instantiating the two family maps compared by κ (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryActions Def19FamilyBoundaryShape
 FullStarValueSubstitution PasteSubstitution SignatureOverCellPartsSubstitution SourceSubstitution
 StructurePairSubstitution TransportFamilyRestriction.
Import ListNotations.

Local Lemma substitute_three_weakened_signature P r h W :
  sub_sg (at_ [r;h;W]) (wk_sg 3 P) = P.
Proof.
  pose proof (SourceSubstitution.subst_args_cancel_wk [r;h;W] (gen P 0)) as cancel.
  change (gen (sub_sg (at_ [r;h;W]) (wk_sg 3 P)) 0 = gen P 0) in cancel.
  now injection cancel.
Qed.

Local Lemma substitute_three_weakened_generator P i r h W :
  sub (at_ [r;h;W]) (gen (wk_sg 3 P) i) = gen P i.
Proof.
  change (gen (sub_sg (at_ [r;h;W]) (wk_sg 3 P)) i = gen P i).
  now rewrite substitute_three_weakened_signature.
Qed.

Local Lemma substitute_three_arguments G r h W :
  sub_args (at_ [r;h;W]) (map (wk 3) G) = G.
Proof.
  unfold sub_args. rewrite map_map.
  transitivity (map (fun u => u) G); [apply map_ext | apply map_id].
  exact (SourceSubstitution.subst_args_cancel_wk [r;h;W]).
Qed.

Local Lemma substitute_three_fibration v s G r h W :
  sub_fam (at_ [r;h;W]) (Fam v s (map (wk 3) G)) = Fam v s G.
Proof.
  change (Fam v s (sub_args (at_ [r;h;W]) (map (wk 3) G)) = Fam v s G).
  now rewrite substitute_three_arguments.
Qed.

Lemma full_star_filler_left_instantiation v s G X W h r :
  length G = fib_size ->
  let F := Fam v s G in let F3 := Fam v s (map (wk 3) G) in
  let H := full_star_arrows X F in let H3 := wk_sg 3 H in
  let inst := at_ [r;h;W] in
  let restricted f h W (H : sg) X a b g c :=
    filler_lift_pair f W X (thenm W (gen H 0) X h a) (thenm W (gen H 0) X h b)
      (restricted_family_map f W (gen H 0) X h a b (Pair star star g c)) in
  let '(a,b) := match v with Cart => (1,2) | Cocart => (2,1) end in
  let '(g3,c3) := full_star_classifier_value H3 (wk 3 X) F3 in
  let '(g,c) := full_star_classifier_value H X F in
  sub_pair inst (restricted F3 (var 1) (var 2) H3 (wk 3 X) (gen H3 a) (gen H3 b) g3 c3) =
  restricted F h W H X (gen H a) (gen H b) g c.
Proof.
  intros width F F3 H H3 inst restricted.
  assert (G3_width : length (map (wk 3) G) = fib_size) by now rewrite length_map.
  pose proof (full_star_classifier_value_substitution inst H3 (wk 3 X) v s (map (wk 3) G) G3_width) as chosen.
  destruct v; cbv beta iota zeta.
  all: cbv zeta in chosen.
  all: destruct (full_star_classifier_value H3 (wk 3 X) F3) as [g3 c3] eqn:first.
  all: destruct (full_star_classifier_value H X F) as [g c] eqn:second.
  all: fold F3 in chosen; rewrite first in chosen.
  all: unfold H3, inst, F3 in chosen; rewrite substitute_three_weakened_signature, substitute_three_fibration in chosen.
  all: assert (X_action : (wk 3 X)[! [r;h;W]] = X) by apply SourceSubstitution.subst_args_cancel_wk.
  all: rewrite X_action in chosen;
    fold F in chosen; rewrite second in chosen; injection chosen as g_inst c_inst.
  all: unfold restricted, F3; rewrite filler_lift_pair_substitution by exact G3_width.
  all: rewrite filler_restriction_substitution by exact G3_width.
  all: unfold inst; rewrite substitute_three_fibration, !subst_thenm.
  all: assert (cancel : forall t, (wk 3 t)[! [r;h;W]] = t)
    by exact (SourceSubstitution.subst_args_cancel_wk [r;h;W]).
  all: unfold H3; rewrite !substitute_three_weakened_generator, !cancel;
    unfold sub_pair; cbn [pT pS fst_ snd_]; unfold inst in g_inst, c_inst;
    rewrite g_inst, c_inst; reflexivity.
Qed.

Lemma full_star_filler_right_instantiation v s G X W h r :
  length G = fib_size ->
  let F := Fam v s G in let F3 := Fam v s (map (wk 3) G) in
  let H := full_star_arrows X F in let H3 := wk_sg 3 H in
  let filler f W h P X r :=
    let x := thenm W (gen P 0) X h (gen P 1) in let y := thenm W (gen P 0) X h (gen P 2) in
    let '(a,b) := match v with Cart => (x,y) | Cocart => (y,x) end in
    filler_lift_pair f W X a b (comma_pair f W X To b a r) in
  sub_pair (at_ [r;h;W]) (filler F3 (var 2) (var 1) H3 (wk 3 X) (var 0)) =
  filler F W h H X r.
Proof.
  intros width F F3 H H3 filler.
  assert (G3_width : length (map (wk 3) G) = fib_size) by now rewrite length_map.
  unfold filler, F3. destruct v; cbv beta iota zeta.
  all: rewrite filler_lift_pair_substitution by exact G3_width.
  all: rewrite SignatureOverCellPartsSubstitution.comma_pair_substitution by exact G3_width.
  all: rewrite substitute_three_fibration, substitute_three_arguments, !subst_thenm.
  all: assert (cancel : forall t, (wk 3 t)[! [r;h;W]] = t)
    by exact (SourceSubstitution.subst_args_cancel_wk [r;h;W]).
  all: unfold H3; rewrite !substitute_three_weakened_generator, !cancel; reflexivity.
Qed.
