(* Ambient substitution for named identities, arrows and composites. *)
From CaTTExp.Facts Require Import ConeSubstitution.
From CaTTExp.Kernel Require Import Rules.

Lemma subst_gencoh f D A s :
  sub f (gencoh D A s) = gencoh D A (sub_args f s).
Proof.
  unfold gencoh, sub_args. cbn [sub tr_tm]. now rewrite map_rev.
Qed.

Lemma subst_args_app f xs ys : sub_args f (xs ++ ys) = sub_args f xs ++ sub_args f ys.
Proof. apply map_app. Qed.

Lemma subst_hom_dim f H : dim (sub_hom f H) = dim H.
Proof. destruct H. apply length_map. Qed.

Lemma subst_hom_with_face f H k t u :
  sub_hom f (with_face H k t u) = with_face (sub_hom f H) k (sub f t) (sub f u).
Proof. unfold sub_hom, with_face. cbn [base_of faces gap_of]. now rewrite map_app. Qed.

Lemma subst_hom_set_gap f H g : sub_hom f (set_gap g H) = set_gap g (sub_hom f H).
Proof. reflexivity. Qed.

Lemma subst_idt f H t : sub f (idt H t) = idt (sub_hom f H) (sub f t).
Proof.
  unfold idt, over_generic.
  now rewrite generic_substitution, generic_ctx_substitution, shape_size_substitution,
    shape_args_substitution, subst_gencoh, subst_args_app.
Qed.

Lemma subst_arrow_of f H t u c :
  sub f (arrow_of H t u c) = arrow_of (sub_hom f H) (sub f t) (sub f u) (sub f c).
Proof.
  unfold arrow_of, arrow_in.
  now rewrite generic_substitution, generic_ctx_substitution, shape_size_substitution,
    shape_args_substitution, subst_gencoh, subst_args_app.
Qed.

Lemma subst_inverse_hom f g A :
  sub_hom f (inverse_hom g A) = inverse_hom g (sub_ty f A).
Proof.
  unfold inverse_hom. rewrite view_substitution.
  destruct (view A) as [base gap [|face fs]]; reflexivity.
Qed.

Definition subst_face f (face : kind * tm * tm) :=
  let '(k, t, u) := face in (k, sub f t, sub f u).

Lemma mapped_face f fs i : i < length fs ->
  nth i (map (subst_face f) fs) dface = subst_face f (nth i fs dface).
Proof.
  intros bound.
  rewrite (nth_indep _ dface (subst_face f dface)) by now rewrite length_map.
  apply map_nth.
Qed.

Lemma subst_face_kind f H i :
  fst (fst (nth i (faces (sub_hom f H)) dface)) = fst (fst (nth i (faces H) dface)).
Proof.
  change (fst (fst (nth i (map (subst_face f) (faces H)) dface)) =
    fst (fst (nth i (faces H) dface))).
  destruct (Nat.lt_ge_cases i (length (faces H))) as [valid|outside].
  - rewrite mapped_face by assumption. now destruct (nth i (faces H) dface) as [[k t] u].
  - rewrite !nth_overflow by (rewrite ?length_map; assumption). reflexivity.
Qed.

Lemma subst_face_target f H i : i < dim H ->
  tgt (sub_hom f H) i = sub f (tgt H i).
Proof.
  intros valid. unfold tgt. change (snd (nth i (map (subst_face f) (faces H)) dface) = sub f (snd (nth i (faces H) dface))).
  rewrite mapped_face by exact valid. now destruct (nth i (faces H) dface) as [[k t] u].
Qed.

Definition substitute_local_judgment Δ f J : option judgment :=
  match J with
  | j_ty _ A => Some (j_ty Δ (sub_ty f A))
  | j_tm _ t A => Some (j_tm Δ (sub f t) (sub_ty f A))
  | j_side (s_gap k g A) => Some (j_side (s_gap k g (sub_ty f A)))
  | _ => None
  end.

Definition local_row_substitution Σ Γ Δ f t : Prop :=
  forall ps A, rule_tm Σ Γ t = Some (ps, A) ->
    exists qs, rule_tm Σ Δ (sub f t) = Some (qs, sub_ty f A) /\
      map (substitute_local_judgment Δ f) ps = map Some qs.

Definition local_contraction_substitution Γ Δ f E : Prop :=
  option_map (fun K => (map (substitute_local_judgment Δ f) (premises K),
                        sub_ctx f (telescope K), sub_args f (point_ K)))
    (contracts_to Γ E) =
  option_map (fun K => (map Some (premises K), telescope K, point_ K))
    (contracts_to Δ (sub_tel f E)).
