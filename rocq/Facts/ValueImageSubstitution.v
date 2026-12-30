(* Substitution of values through a coherence when its argument chains
   form a generator assignment. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain ContractionChecks GraftBoundary
  ImageAssociativity KernelPieces MapPreservingImageAssignment PastingOrder PlanarCellImage PlanarMapSubstitution
  SimultaneousWhiskValueVariables TreeEnumeration TypedOperationFreeValues.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Local Lemma the_cell_piece_chain D xs A z :
  the_cell D xs A z ->
  exists ins out, Forall (fun G => piece D xs G ins out) z.
Proof.
  intros witness. destruct witness as
    [D xs ins out z [formed _]|D xs g A t u ins out a b z base left right [formed _]|].
  - destruct formed as (G & -> & built & _).
    exists ins, out. now constructor; [exact built|constructor].
  - exists ins, out. destruct formed as (_ & _ & formed & _).
    eapply Forall_impl; [|exact formed]. intros G (built & _ & _). exact built.
  - exists [], 0. constructor.
Qed.

Lemma image_compose_contracted_cell Θ A st D E xs ys rho sigma v w z :
  ct Θ st ->
  the_cell (now Θ st) (rest st) (sub_ty (kappa st) A) z ->
  generator_image_assignment (now Θ st) (rest st) D xs rho v ->
  generator_image_assignment D xs E ys sigma w ->
  Permutation (flat_map (image w) (flat_map (image v) z))
              (flat_map (image (compose_image_assignment w v)) z).
Proof.
  intros contracted witness first second.
  destruct (the_cell_piece_chain _ _ _ _ witness) as (ins & out & pieces).
  exact (image_compose_piece_chain _ D E _ xs ys rho sigma v w ins out z (proj2 contracted) first second pieces).
Qed.

Theorem coherence_value_image_substitution Θ A s st D E xs ys rho sigma v w z f :
  length s = length Θ ->
  ct Θ st ->
  the_cell (now Θ st) (rest st) (sub_ty (kappa st) A) z ->
  generator_image_assignment (now Θ st) (rest st) D xs rho v ->
  generator_image_assignment D xs E ys sigma w ->
  (forall x, In x (rest st) -> exists b,
    value_of E ys (sub f (nth x s (var 0))) b /\
    Permutation (flat_map (image w) (v x)) b) ->
  exists b, value_of E ys (sub f (coh Θ A s)) b /\
    Permutation (flat_map (image w) (flat_map (image v) z)) b.
Proof.
  intros width contracted witness first second argument_values.
  destruct (choose_on_names [] _ _ argument_values) as (u & choices).
  exists (flat_map (image u) z). split.
  - change (value_of E ys (coh Θ A (sub_args f s)) (flat_map (image u) z)).
    eapply value_coh; [exact contracted|exact witness|].
    intros x present.
    pose proof (contracts_rest_in_range Θ st (proj1 contracted) x present) as x_bound.
    unfold sub_args. rewrite (nth_indep _ (var 0) (sub f (var 0))) by now rewrite length_map, width.
    rewrite map_nth. exact (proj1 (choices x present)).
  - transitivity (flat_map (image (compose_image_assignment w v)) z).
    + now apply (image_compose_contracted_cell Θ A st D E xs ys rho sigma v w z).
    + eapply image_chain_permutation; [exact (contracted_cells_supported Θ st A z witness)|reflexivity|].
      intros x present. exact (proj2 (choices x present)).
Qed.

Local Fixpoint leaf_names (G : gcell) : list nat :=
  match G with
  | GE X => [X]
  | GN _ Gs => concat (map leaf_names Gs)
  end.

Local Lemma piece_leaf_names D xs :
  (forall G ins out, piece D xs G ins out -> leaf_names G = ins) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> concat (map leaf_names Gs) = ins).
Proof.
  apply piece_pieces_ind; intros; cbn [leaf_names map concat]; congruence.
Qed.

Local Lemma graft_original_leaves G rest :
  graft G (map GE (leaf_names G) ++ rest) = (G,rest).
Proof.
  revert rest.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intro rest; [reflexivity|].
  assert (forest : forall tail,
    graft_forest Gs (map GE (concat (map leaf_names Gs)) ++ tail) = (Gs,tail)).
  { clear rest. induction IH as [|G Gs head _ rest]; intro tail; [reflexivity|].
    cbn [map concat]. rewrite map_app, <- app_assoc. cbn [graft_forest].
    now rewrite head, rest. }
  cbn [leaf_names graft]. fold graft_forest. now rewrite forest.
Qed.

Local Lemma graft_piece_leaves D xs G ins out :
  piece D xs G ins out -> fst (graft G (map GE ins)) = G.
Proof.
  intro formed. rewrite <- (proj1 (piece_leaf_names D xs) G ins out formed).
  pose proof (graft_original_leaves G []) as same. now rewrite app_nil_r in same; rewrite same.
Qed.

Local Lemma pasting_base_objects D xs c ins out :
  pasting D xs -> In c xs ->
  base_of (view (D c)) = Some (map var ins, var out) ->
  Forall (fun X => D X = star) ins.
Proof.
  intros (T & typed & names) declared base.
  apply (Permutation_in c (Permutation_sym names)) in declared.
  destruct (planar_declaration_site D T c typed declared)
    as [object|(P & h & Y & Ts & vertex & dome & local & _)].
  - now rewrite object in base.
  - pose proof (proj1 (globe_bases D h) _ P dome c local) as declared_base.
    rewrite declared_base in base. cbn [view base_of] in base.
    injection base as input_names _.
    rewrite <- map_map in input_names.
    apply PlanarMapSubstitution.map_var_names_injective in input_names. subst ins.
    destruct (SimultaneousWhiskValueVariables.planar_retained_vertex D T _ typed vertex)
      as [site _].
    inversion site as [|p g output children _ _ _ formed]; subst.
    apply Forall_map. eapply Forall_impl; [|exact formed].
    intros U. apply planar_root.
Qed.

Theorem variable_value_image D E xs ys rho w c z :
  pasting D xs ->
  generator_image_assignment D xs E ys rho w ->
  value_of D xs (var c) z ->
  flat_map (image w) z = w c.
Proof.
  intros pasted assignment evaluated.
  inversion evaluated as [D' xs' X declared object|D' xs' name ins out declared inputs output base directed|]; subst.
  - cbn [flat_map image]. now rewrite app_nil_r.
  - pose proof (pasting_base_objects D xs c ins out pasted declared base) as objects.
    assert (each : forall X, In X ins -> w X = [GE (rho X)]).
    { intros X occurs.
      pose proof (proj1 (Forall_forall _ _) inputs X occurs) as known.
      pose proof (proj1 (Forall_forall _ _) objects X occurs) as object.
      exact (proj2 (proj2 (generator_object_image D xs E ys rho w assignment X known object))). }
    assert (arguments :
      fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]]
        (map (image w) (map GE ins)) = [map GE (map rho ins)]).
    { clear objects inputs output base directed declared evaluated pasted assignment.
      induction ins as [|X ins IH]; [reflexivity|].
      cbn [map fold_right image]. rewrite each by now left.
      rewrite IH; [reflexivity|]. intros Y inside. apply each. now right. }
    cbn [flat_map]. rewrite app_nil_r.
    change (flat_map (fun J => map (fun Ks => fst (graft J Ks))
      (fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]]
        (map (image w) (map GE ins)))) (w c) = w c).
    rewrite arguments.
    pose proof (generator_chain_image D xs E ys rho w assignment c ins out declared base directed) as all.
    induction all as [|J Js (built & _ & _) _ IH]; [reflexivity|].
    change (fst (graft J (map GE (map rho ins))) ::
      flat_map (fun H => map (fun Ks => fst (graft H Ks)) [map GE (map rho ins)]) Js = J :: Js).
    now rewrite (graft_piece_leaves E ys J (map rho ins) (rho out) built), IH.
Qed.

(* A kernel evaluation together with the generator assignment used at
   each coherence. Each surviving argument has a certificate of its own. *)
Inductive assigned_value_of (D : look) (xs : list nat) : tm -> list gcell -> Prop :=
| assigned_variable x z : value_of D xs (var x) z -> assigned_value_of D xs (var x) z
| assigned_coherence Θ A s st rho v z :
    length s = length Θ -> ct Θ st ->
    the_cell (now Θ st) (rest st) (sub_ty (kappa st) A) z ->
    generator_image_assignment (now Θ st) (rest st) D xs rho v ->
    (forall x, In x (rest st) -> assigned_value_of D xs (nth x s (var 0)) (v x)) ->
    assigned_value_of D xs (coh Θ A s) (flat_map (image v) z).

Lemma assigned_value_is_value D xs t z : assigned_value_of D xs t z -> value_of D xs t z.
Proof.
  induction 1 as [x z val|Θ A s st rho v z width contracted witness assignment arguments IH].
  - exact val.
  - exact (value_coh D xs Θ A s st z v contracted witness IH).
Qed.

Theorem assigned_value_image_substitution D E xs ys rho v f t z :
  pasting D xs ->
  generator_image_assignment D xs E ys rho v ->
  (forall x, In x xs -> value_of E ys (f x) (v x)) ->
  assigned_value_of D xs t z ->
  exists b, value_of E ys (sub f t) b /\ Permutation (flat_map (image v) z) b.
Proof.
  intros pasted assignment substituted evaluated.
  induction evaluated as
    [x z variable|Θ A s st rho' v' z width contracted witness first _ IH].
  - exists (v x). split.
    + change (value_of E ys (f x) (v x)).
      apply substituted. now inversion variable.
    + rewrite (variable_value_image D E xs ys rho v x z pasted assignment variable). reflexivity.
  - exact (coherence_value_image_substitution Θ A s st D E xs ys rho' rho v' v z f
      width contracted witness first assignment IH).
Qed.

Local Lemma image_assignment_permutation D E xs ys rho v w :
  generator_image_assignment D xs E ys rho v ->
  (forall x, In x xs -> Permutation (v x) (w x)) ->
  generator_image_assignment D xs E ys rho w.
Proof.
  intros formed same. constructor.
  - intros X declared object.
    destruct (generator_object_image D xs E ys rho v formed X declared object)
      as (known & typed & value).
    split; [exact known|]. split; [exact typed|].
    pose proof (same X declared) as agrees.
    rewrite value in agrees. now apply Permutation_length_1_inv.
  - intros c ins out declared base directed.
    apply (Permutation_Forall (same c declared)).
    exact (generator_chain_image D xs E ys rho v formed c ins out declared base directed).
Qed.

Theorem assigned_value_image_substitution_closed D E xs ys rho v f t z :
  pasting D xs ->
  generator_image_assignment D xs E ys rho v ->
  (forall x, In x xs -> assigned_value_of E ys (f x) (v x)) ->
  assigned_value_of D xs t z ->
  exists b, assigned_value_of E ys (sub f t) b /\ Permutation (flat_map (image v) z) b.
Proof.
  intros pasted assignment substituted evaluated.
  induction evaluated as
    [x z variable|Θ A s st rho' v' z width contracted witness first _ IH].
  - exists (v x). split.
    + change (assigned_value_of E ys (f x) (v x)).
      apply substituted. now inversion variable.
    + rewrite (variable_value_image D E xs ys rho v x z pasted assignment variable). reflexivity.
  - assert (each : forall x, In x (rest st) -> exists b,
      assigned_value_of E ys (nth x (sub_args f s) (var 0)) b /\
      Permutation (compose_image_assignment v v' x) b).
    { intros x present.
      pose proof (contracts_rest_in_range Θ st (proj1 contracted) x present) as x_bound.
      unfold sub_args. rewrite (nth_indep _ (var 0) (sub f (var 0))) by now rewrite length_map, width.
      rewrite map_nth. exact (IH x present). }
    destruct (choose_on_names [] _ _ each) as (u & choice).
    assert (formed : generator_image_assignment (now Θ st) (rest st) E ys
      (fun x => rho (rho' x)) u).
    { eapply image_assignment_permutation.
      - exact (generator_image_assignment_compose _ D E _ xs ys rho' rho v' v first assignment).
      - intros x present. exact (proj2 (choice x present)). }
    exists (flat_map (image u) z). split.
    + change (assigned_value_of E ys (coh Θ A (sub_args f s)) (flat_map (image u) z)).
      eapply assigned_coherence; [unfold sub_args; now rewrite length_map|exact contracted|exact witness|exact formed|].
      intros x present. exact (proj1 (choice x present)).
    + transitivity (flat_map (image (compose_image_assignment v v')) z).
      * exact (image_compose_contracted_cell Θ A st D E xs ys rho' rho v' v z contracted witness first assignment).
      * eapply image_chain_permutation; [exact (contracted_cells_supported Θ st A z witness)|reflexivity|].
        intros x present. exact (proj2 (choice x present)).
Qed.
