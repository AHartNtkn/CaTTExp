(* Reading the El comparison in the sliced filler source (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryActions Def19FamilyBoundaryShape
  FullStarCoreBoundaries FullStarCoreProduct FullStarFillerBoundaryGenerators PasteSubstitution
  SignatureOverCellPartsSubstitution SourceSubstitution StructurePairSubstitution TransportFamilyRestriction.
Import ListNotations.

Local Lemma cancel_weakened_family args v s G :
  sub_fam (at_ args) (Fam v s (map (wk (length args)) G)) = Fam v s G.
Proof.
  change (Fam v s (sub_args (at_ args) (map (wk (length args)) G)) = Fam v s G).
  unfold sub_args. rewrite map_map. f_equal.
  transitivity (map (fun u => u) G); [apply map_ext|apply map_id].
  exact (SourceSubstitution.subst_args_cancel_wk args).
Qed.

Local Lemma cancel_weakened_generator args P k :
  sub (at_ args) (gen (wk_sg (length args) P) k) = gen P k.
Proof. exact (SourceSubstitution.subst_args_cancel_wk args (gen P k)). Qed.

Local Lemma full_star_core_filler_left_instantiation C X p v s G W q h oh r or_ :
  length G = fib_size ->
  let F := Fam v s G in let F' := Fam v s (map (wk 6) G) in
  let P := full_star_core_arrows C X p F in let P' := wk_sg 6 P in
  let args := [or_;r;oh;h;q;W] in let f := at_ args in
  let restricted F W h P X a b g c :=
    filler_lift_pair F W X (thenm W (gen P 0) X h a) (thenm W (gen P 0) X h b)
      (restricted_family_map F W (gen P 0) X h a b (Pair star star g c)) in
  let '(a,b) := match v with Cart => (2,4) | Cocart => (4,2) end in
  let '(g',c') := full_star_core_classifier_value (gen P') (wk 6 X) F' in
  let '(g,c) := full_star_core_classifier_value (gen P) X F in
  sub_pair f (restricted F' (var 5) (var 3) P' (wk 6 X) (gen P' a) (gen P' b) g' c') =
  restricted F W h P X (gen P a) (gen P b) g c.
Proof.
  intros width F F' P P' args f restricted.
  assert (G_width : length (map (wk 6) G) = fib_size) by now rewrite length_map.
  pose proof (full_star_core_classifier_value_weaken 6 P X v s G width) as weakening.
  cbv zeta in weakening.
  destruct (full_star_core_classifier_value (gen P) X F) as [g c] eqn:chosen.
  fold F in weakening. rewrite chosen in weakening.
  change ((wk 6 g,wk 6 c) = full_star_core_classifier_value (gen P') (wk 6 X) F') in weakening.
  cbn beta zeta. rewrite <- weakening.
  destruct v; cbn beta iota zeta.
  all: unfold restricted, F'.
  all: rewrite filler_lift_pair_substitution, filler_restriction_substitution by exact G_width.
  all: unfold f, P'; rewrite !(cancel_weakened_family args), !subst_thenm.
  all: assert (gen_action : forall k, sub (at_ args) (gen (wk_sg 6 P) k) = gen P k)
    by exact (fun k => cancel_weakened_generator args P k).
  all: assert (cancel : forall t, (wk 6 t)[!args] = t)
    by exact (SourceSubstitution.subst_args_cancel_wk args).
  all: rewrite !gen_action, !cancel.
  all: assert (pair_action : sub_pair (at_ args) (Pair star star (wk 6 g) (wk 6 c)) =
    Pair star star g c) by
    (change (Pair star star ((wk 6 g)[!args]) ((wk 6 c)[!args]) = Pair star star g c);
     now rewrite (cancel g), (cancel c)).
  all: lazymatch goal with
  | |- _ = filler_lift_pair ?F ?W ?X ?a ?b (restricted_family_map ?F ?W ?H ?X ?h ?u ?v _) =>
    exact (f_equal (fun value => filler_lift_pair F W X a b
      (restricted_family_map F W H X h u v value)) pair_action)
  end.
Qed.

Local Lemma full_star_core_filler_right_instantiation C X p v s G W q h oh r or_ :
  length G = fib_size ->
  let F := Fam v s G in let F' := Fam v s (map (wk 6) G) in
  let P := full_star_core_arrows C X p F in let P' := wk_sg 6 P in
  let args := [or_;r;oh;h;q;W] in let f := at_ args in
  let supplied F W h P X r :=
    let a := thenm W (gen P 0) X h (gen P 2) in
    let b := thenm W (gen P 0) X h (gen P 4) in
    let '(target,source) := match v with Cart => (a,b) | Cocart => (b,a) end in
    filler_lift_pair F W X target source (comma_pair F W X To source target r) in
  sub_pair f (supplied F' (var 5) (var 3) P' (wk 6 X) (var 1)) = supplied F W h P X r.
Proof.
  intros width F F' P P' args f supplied.
  assert (G_width : length (map (wk 6) G) = fib_size) by now rewrite length_map.
  unfold supplied, F'. destruct v; cbv beta iota zeta.
  all: rewrite filler_lift_pair_substitution,
    SignatureOverCellPartsSubstitution.comma_pair_substitution by exact G_width.
  all: unfold f, P'; rewrite !(cancel_weakened_family args), !subst_thenm.
  all: assert (gen_action : forall k, sub (at_ args) (gen (wk_sg 6 P) k) = gen P k)
    by exact (fun k => cancel_weakened_generator args P k).
  all: assert (cancel : forall t, (wk 6 t)[!args] = t)
    by exact (SourceSubstitution.subst_args_cancel_wk args).
  all: assert (parameters : sub_args (at_ args) (map (wk 6) G) = G).
  all: try solve [unfold sub_args; rewrite map_map; transitivity (map (fun t => t) G);
    [apply map_ext; exact (SourceSubstitution.subst_args_cancel_wk args) | apply map_id]].
  all: rewrite !gen_action, !cancel, parameters; reflexivity.
Qed.

Theorem full_star_core_filler_kappa_typed Σ Γ C X p v s G :
  length G = fib_size ->
  let F := Fam v s G in
  let H := gen (full_star_core_arrows C X p F) in let Q := gen (full_star_core_fillers C X p v s G) in
  derivable Σ (j_tm Γ (Q 0) star) ->
  let W := Q 0 in let h := Q 2 in let r := Q 4 in
  let '(a,b) := match v with Cart => (H 2,H 4) | Cocart => (H 4,H 2) end in
  let ha := thenm W (H 0) X h a in let hb := thenm W (H 0) X h b in
  let '(g,c) := full_star_core_classifier_value H X F in
  let left := filler_lift_pair F W X ha hb
    (restricted_family_map F W (H 0) X h a b (Pair star star g c)) in
  let right := filler_lift_pair F W X ha hb (comma_pair F W X To hb ha r) in
  derivable Σ (j_tm Γ (Q 6) (eq_fst left right)) /\
  derivable Σ (j_tm Γ (Q 7) (eq_snd left right (Q 6))).
Proof.
  intros width F H Q object W h r.
  set (P := full_star_core_filler_prefix C X p v s G).
  set (F' := Fam v s (map (wk 6) G)).
  set (H' := gen (wk_sg 6 (full_star_core_arrows C X p F))).
  set (X' := wk 6 X).
  set (wa := var 5). set (ha' := var 3). set (ra := var 1).
  pose proof (full_star_core_filler_left_instantiation C X p v s G (Q 0) (Q 1)
    (Q 2) (Q 3) (Q 4) (Q 5) width) as first_action.
  pose proof (full_star_core_filler_right_instantiation C X p v s G (Q 0) (Q 1)
    (Q 2) (Q 3) (Q 4) (Q 5) width) as second_action.
  assert (width' : length (map (wk 6) G) = fib_size) by now rewrite length_map.
  assert (P_width : length (sg_ctx P) = 6) by reflexivity.
  cbv zeta in first_action, second_action. fold F H H' F' X' Q W h r in first_action, second_action.
  destruct v; cbv beta iota zeta in first_action, second_action |- *.
  all: destruct (full_star_core_classifier_value H' X' F') as [g' c'] eqn:local_value.
  all: destruct (full_star_core_classifier_value H X F) as [g c] eqn:actual_value.
  all: try rewrite local_value in first_action; try rewrite actual_value in first_action;
    cbv beta iota zeta in first_action, second_action.
  all: let restricted := constr:(fun a b => restricted_family_map F' wa (H' 0) X' ha' a b (Pair star star g' c')) in
    let boundary := constr:(fun n => thenm wa (H' 0) X' ha' (H' n)) in
    let make := constr:(fun variance a b =>
      let ha := boundary a in let hb := boundary b in
      filler_boundary_entry variance s (map (wk 6) G) wa X' ha hb
        (restricted (H' a) (H' b)) (comma_pair F' wa X' To hb ha ra)) in
    let family := eval unfold F in F in
    lazymatch family with
    | Fam Cocart _ _ => set (boundary_row := make Cocart 4 2); set (variance := Cocart)
    | Fam Cart _ _ => set (boundary_row := make Cart 2 4); set (variance := Cart)
    end.
  all: set (row := match boundary_row with star_cell k A B _ bs => star_cell k A B (Some 6) bs | _ => boundary_row end).
  all: assert (shape : full_star_core_fillers C X p variance s G = Sg Last (row :: P)) by
  (unfold variance at 1; unfold full_star_core_fillers; cbv zeta; fold F H' X' P;
    change (wk_fam 6 F) with F'; rewrite local_value; destruct s; reflexivity).
  all: assert (object' : derivable Σ (j_tm Γ (gen (Sg Last (row :: P)) 0) star))
    by (rewrite <- shape; exact object).
  all: assert (row_width : entry_size row = 2) by reflexivity.
  all: let E := eval unfold boundary_row in boundary_row in
    let E := eval cbv beta iota zeta in E in
    lazymatch E with
    | filler_boundary_entry ?v ?s ?G ?W ?X ?a ?b ?l ?r =>
        pose proof (filler_boundary_parts P v s G W X a b l r width') as parts
    end.
  all: pose proof (f_equal fst parts) as first.
  all: pose proof (f_equal snd parts) as second.
  all: cbn [fst snd] in first, second.
  all: pose proof (two_part_comparison_generators_typed Σ Γ P row _ _ row_width first second object') as typed.
  all: cbv zeta in typed; rewrite P_width, <- shape in typed; fold Q in typed.
  all: lazymatch type of first_action with ?l = _ =>
    lazymatch type of second_action with ?r = _ =>
      change (derivable Σ (j_tm Γ (Q 6) (eq_fst l r)) /\
              derivable Σ (j_tm Γ (Q 7) (eq_snd l r (Q 6)))) in typed
    end
  end.
  all: now rewrite first_action, second_action in typed.
Qed.
