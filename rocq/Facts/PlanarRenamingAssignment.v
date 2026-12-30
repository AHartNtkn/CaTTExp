(* Renaming a pasting sends each declaration to the renamed generator. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain PlanarCellImage AssignedCoherenceArguments CoherenceValueRenaming ContractedSCEquivariance
  GeneratorChecks PlanarDeclarationRows PlanarImageFunctor PlanarMapValues PlanarSemanticAction
  SimultaneousWhiskValueImages.
Import ListNotations.

Definition planar_renaming_values D rho c :=
  map (rename_generator rho) (planar_identity_assignment D c).

Local Lemma identity_value_at_base D c ins out :
  base_of (view (D c)) = Some (map var ins, var out) ->
  planar_identity_assignment D c = [GN c (map GE ins)].
Proof. intro base. unfold planar_identity_assignment. now rewrite base, names_vars. Qed.

Theorem planar_renaming_assignment D E xs ys rho :
  pasting D xs -> NoDup xs ->
  (forall c, In c xs -> E (rho c) = ren_ty rho (D c)) ->
  Permutation (map rho xs) ys ->
  planar_assignment D E xs ys rho (planar_renaming_values D rho).
Proof.
  intros pasted distinct lookup order.
  assert (domain : incl (map rho xs) ys).
  { intros c occurs. exact (Permutation_in c order occurs). }
  assert (objects : forall X, In X xs -> D X = star ->
    In (rho X) ys /\ E (rho X) = star /\ planar_renaming_values D rho X = [GE (rho X)]).
  { intros X occurs object. split; [apply domain; now apply in_map|].
    split; [now rewrite lookup, object by exact occurs|].
    unfold planar_renaming_values, planar_identity_assignment. now rewrite object. }
  assert (maps : forall c ins out, In c xs -> D c = maps (map var ins) (var out) ->
    is_map E ys (map rho ins) (rho out) (planar_renaming_values D rho c)).
  { intros c ins out occurs type.
    unfold planar_renaming_values. rewrite identity_value_at_base with (ins := ins) (out := out) by now rewrite type.
    apply (ContractedSCEquivariance.map_domain E (map rho xs) ys _ _ _ domain).
    apply (CoherenceValueRenaming.rename_is_map D E xs rho lookup).
    destruct pasted as (T & typed & names).
    destruct (planar_map_variable_value D T typed xs names distinct ins out c occurs type)
      as (f & <- & _).
    exact (planar_map_chain_sound D T typed xs names ins out f). }
  assert (cells : forall c g A a b ins out, In c xs -> D c = cell To g A (var a) (var b) ->
    base_of (view A) = Some (map var ins, var out) ->
    is_cell E ys g (map rho ins) (rho out) (S (levels A))
      (planar_renaming_values D rho a) (planar_renaming_values D rho b) (planar_renaming_values D rho c)).
  { intros c g A a b ins out occurs type base.
    destruct (pasting_directed_endpoints D xs c g A (var a) (var b) pasted occurs type)
      as (a' & b' & sa & sb & _ & _ & ta & tb).
    injection sa as ->. injection sb as ->.
    unfold planar_renaming_values.
    rewrite !identity_value_at_base with (ins := ins) (out := out)
      by (now rewrite ta || now rewrite tb || now rewrite type).
    apply (ContractedSCEquivariance.cell_domain E (map rho xs) ys _ _ _ _ _ _ _ domain).
    apply (CoherenceValueRenaming.rename_is_cell D E xs rho lookup).
    now apply declaration_directed_chain. }
  destruct (map_preserving_assignment_from_cells D E xs ys rho (planar_renaming_values D rho)
    pasted objects maps cells) as (map_cert & boundaries).
  now constructor.
Qed.

Lemma planar_renaming_image_mutual D xs rho :
  (forall G ins out, piece D xs G ins out ->
    image (planar_renaming_values D rho) G = [rename_generator rho G]) /\
  (forall Gs ins outs, pieces D xs Gs ins outs ->
    PlanarImageFunctor.image_arguments (planar_renaming_values D rho) Gs =
      [map (rename_generator rho) Gs]).
Proof.
  apply CoherenceDomain.piece_pieces_ind.
  - intros X _ object. cbn [image]. unfold planar_renaming_values, planar_identity_assignment.
    now rewrite object.
  - intros c ins out Gs leaves known output base directed children IH.
    change (flat_map (fun H => map (fun Ks => fst (graft H Ks))
      (PlanarImageFunctor.image_arguments (planar_renaming_values D rho) Gs))
      (planar_renaming_values D rho c) = [GN (rho c) (map (rename_generator rho) Gs)]).
    unfold planar_renaming_values at 2. rewrite (identity_value_at_base D c ins out base), IH.
    cbn [flat_map app map rename_generator]. rewrite !map_map.
    replace (map (fun x => rename_generator rho (GE x)) ins) with (map GE (map rho ins)) by now rewrite map_map.
    f_equal.
    change (fst (let '(Gs', Ks') := PlanarImageFunctor.graft_children (map GE (map rho ins))
      (map (rename_generator rho) Gs) in (GN (rho c) Gs', Ks')) = GN (rho c) (map (rename_generator rho) Gs)).
    assert (width : length (map rho ins) = length (map (rename_generator rho) Gs)).
    { rewrite !length_map. symmetry. exact (PlanarCellImage.forest_length D xs Gs leaves ins children). }
    pose proof (PlanarImageFunctor.graft_edge_children _ _ [] width) as rows.
    now rewrite app_nil_r in rows; rewrite rows.
  - reflexivity.
  - intros G Gs ins ins' X Xs head IH_head tail IH_tail.
    change (flat_map (fun K => map (cons K) (PlanarImageFunctor.image_arguments
      (planar_renaming_values D rho) Gs)) (image (planar_renaming_values D rho) G) =
      [map (rename_generator rho) (G :: Gs)]).
    now rewrite IH_head, IH_tail.
Qed.

Theorem planar_renaming_image_chain D xs rho ins out z :
  Forall (fun G => piece D xs G ins out) z ->
  flat_map (image (planar_renaming_values D rho)) z = map (rename_generator rho) z.
Proof.
  induction 1 as [|G z known tail IH]; [reflexivity|].
  cbn [flat_map map].
  now rewrite (proj1 (planar_renaming_image_mutual D xs rho) _ _ _ known), IH.
Qed.
