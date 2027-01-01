(* Substitution of the native reflexivity comparison keeps its exact term. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPointPair EqualityPathTransport NamedTermSubstitution PostcompositionSubstitution ProjectedNativePairCenter SourceSubstitution UnaryPostReflexivity UnaryPostWhiskSyntax UnaryPostWhiskTemplate WhiskScope.
Import ListNotations.

Section Reflexivity.
Context (rho : nat -> tm) (W X B p : tm) (fs : list (kind * tm * tm)) (t : tm).
Local Definition action (face : kind * tm * tm) := let '(k,u,v) := face in (k,sub rho u,sub rho v).
Local Definition H := Hom (Some ([W],X)) 1 fs.
Local Definition H' := Hom (Some ([sub rho W],sub rho X)) 1 (map action fs).

Local Lemma numbered_shape n : numbered_hom H' n = numbered_hom H n.
Proof.
  unfold numbered_hom, H', H, generic, dim, inputs.
  cbn [base_of gap_of faces length].
  rewrite length_map.
  f_equal.
  generalize (seq 0 (length fs)) as indices.
  clear -rho. induction fs as [|[[k u] v] tail IH]; intros [|i indices]; cbn [map combine]; try reflexivity.
  f_equal. apply IH.
Qed.

Local Lemma levels_shape : unary_post_generic_levels H' = unary_post_generic_levels H.
Proof.
  unfold unary_post_generic_levels, unary_post_generic_hom. rewrite numbered_shape.
  unfold numbered_types,dim,H',H. cbn [inputs base_of gap_of faces length].
  now rewrite length_map.
Qed.

Local Lemma generic_shape : unary_post_generic_hom H' = unary_post_generic_hom H.
Proof. unfold unary_post_generic_hom. exact (numbered_shape 4). Qed.

Theorem unary_native_reflexivity_substitution :
  sub rho (unary_post_reflexivity W X B p fs t) =
  unary_post_reflexivity (sub rho W) (sub rho X) (sub rho B) (sub rho p) (map action fs) (sub rho t).
Proof.
  unfold unary_post_reflexivity.
  change (coh (UnaryPostReflexivity.D W X fs) (UnaryPostReflexivity.R W X fs)
    (map (sub rho) (rev (UnaryPostReflexivity.args W X B p fs t))) =
    coh (UnaryPostReflexivity.D (sub rho W) (sub rho X) (map action fs))
      (UnaryPostReflexivity.R (sub rho W) (sub rho X) (map action fs))
      (rev (UnaryPostReflexivity.args (sub rho W) (sub rho X) (sub rho B) (sub rho p) (map action fs) (sub rho t)))).
  unfold UnaryPostReflexivity.D, unary_post_generic_context,UnaryPostReflexivity.H. fold H H'.
  rewrite levels_shape,generic_shape.
  assert (R_shape : UnaryPostReflexivity.R (sub rho W) (sub rho X) (map action fs) =
    UnaryPostReflexivity.R W X fs).
  { cbv beta delta [UnaryPostReflexivity.R UnaryPostReflexivity.output UnaryPostReflexivity.image
      UnaryPostReflexivity.first UnaryPostReflexivity.second UnaryPostReflexivity.source
      UnaryPostReflexivity.open_hom UnaryPostReflexivity.open_B UnaryPostReflexivity.open_p
      UnaryPostReflexivity.lower_sub UnaryPostReflexivity.width UnaryPostReflexivity.full
      UnaryPostReflexivity.L UnaryPostReflexivity.G UnaryPostReflexivity.H].
    fold H H'. now rewrite levels_shape,generic_shape. }
  rewrite R_shape, map_rev.
  f_equal. f_equal.
  unfold UnaryPostReflexivity.args, UnaryPostReflexivity.input, face_args.
  cbn [faces]. rewrite !map_app. cbn [map]. f_equal.
  assert (action_faces : forall chain,
    map (sub rho) (flat_map (fun '(_,u,v) => [u;v]) chain) =
    flat_map (fun '(_,u,v) => [u;v]) (map action chain)).
  { induction chain as [|[[k u] v] chain IH]; [reflexivity|]. cbn [map flat_map app]. now rewrite IH. }
  now rewrite action_faces.
Qed.
End Reflexivity.

Lemma projected_native_pair_center_substitution rho W X B p fs m C R first over :
  fs <> [] ->
  let face (data : kind * tm * tm) := let '(k,u,v) := data in (k,sub rho u,sub rho v) in
  let pair := projected_native_pair_center W X B p fs m C R first over in
  (sub rho (fst pair), sub rho (snd pair)) =
  projected_native_pair_center (sub rho W) (sub rho X) (sub rho B) (sub rho p) (map face fs) (sub rho m)
    (sub_ty (up_sub 1 rho) C) (sub_ty (up_sub 2 rho) R) (sub rho first) (sub rho over).
Proof.
  intros positive face pair.
  unfold pair,projected_native_pair_center.
  rewrite dependent_point_pair_substitution.
  unfold ProjectedNativePairCenter.inverted,ProjectedNativePairCenter.id,ProjectedNativePairCenter.native,
    ProjectedNativePairCenter.cap,ProjectedNativePairCenter.A,ProjectedNativePairCenter.posted,
    ProjectedNativePairCenter.image,ProjectedNativePairCenter.raw,ProjectedNativePairCenter.H.
  rewrite equality_path_rebase_substitution.
  assert (cell_sub : forall T u v, sub_ty rho (cell Eq 1 T u v) =
    cell Eq 1 (sub_ty rho T) (sub rho u) (sub rho v)) by reflexivity.
  rewrite !cell_sub.
  rewrite !subst_reflT, unary_native_reflexivity_substitution.
  rewrite <- !ty_of_substitution, !unary_post_result_hom_substitution by (discriminate || exact positive).
  repeat change (sub rho (term ?c)) with (term (sub_cel rho c)).
  rewrite !postc_substitution by discriminate.
  rewrite subst_hom_with_face.
  cbn [sub_cel hom_of term].
  rewrite !cell_sub,!subst_reflT, <- !ty_of_substitution.
  rewrite !unary_post_result_hom_substitution by (discriminate || exact positive).
  repeat change (sub rho (term ?c)) with (term (sub_cel rho c)).
  rewrite !postc_substitution by discriminate.
  reflexivity.
Qed.
