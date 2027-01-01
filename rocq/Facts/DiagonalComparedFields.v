(* Compare the chosen carrier fields after transport along a posted square. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping RenamingSound RenamingSubstitution SourceSubstitution TypedRenaming PostcompositionSubstitution UnaryPostWhiskTyping NamedTermSubstitution DiagonalPathSubstitution PasteSubstitution DiagonalRetractionPasting EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation
  PostUnaryCube PostUnaryEqComparison ProductProjectionTyping PullbackFormation RelativeZeroBaseComparison
  RelativeZeroFieldTransport RelativeZeroInnerTransport RelativeZeroNativeCenter RelativeZeroOverSubstitution RelativeZeroOverTransport
  ResultTypeFormation SphereBridgeTyping UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Fields.
Context (W X B p a b h k lambda e0 r0 : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition q := fun e => DiagonalRetractionPasting.post W X D a b d e.
Local Definition H := q h.
Local Definition K := q k.
Local Definition initial := relative_zero_seeded_fields W X B p a b h e0 r0.
Local Definition transported :=
  relative_zero_native_transported_fields W X B p a b H K lambda (fst initial) (snd initial).
Local Definition terminal := relative_zero_seeded_fields W X B p a b k e0 r0.
Local Definition e := fst transported.
Local Definition f := fst terminal.
Local Definition l := relative_zero_first_path W X B p a b K.
Local Definition r := relative_zero_second_path W X B p a b K.
Local Definition span := Hom (Some ([W],X)) 1 [(Eq,a,b);(Eq,l,r)].
Definition diagonal_compared_seeded_hom := with_face span Eq e f.
Local Definition on_base := fun t => DiagonalRetractionPasting.post W X B a b p t.
Local Definition ap := thenm W X B a p.
Local Definition bp := thenm W X B b p.
Local Definition pe := term (post_unary_eq_comparison W X B a b l r e p).
Local Definition pf := term (post_unary_eq_comparison W X B a b l r f p).
Local Definition prescribed := relative_zero_base_comparison W X B p a b K.
Local Definition posted_boundary := eqq W B ap bp (on_base l) (on_base r).
Definition diagonal_compared_seeded_base :=
  equality_path_rebase false 1 posted_boundary pe prescribed pf
    (snd transported) (snd terminal).

Theorem diagonal_compared_seeded_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma lambda (eqq W D (thenm W X D a d) (thenm W X D b d) H K)) ->
  let center := DiagonalRetractionPasting.post W X D a a d (reflT (mapT W X) a) in
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_ty Gamma (ty_of diagonal_compared_seeded_hom)) /\
  derivable Sigma (j_tm Gamma diagonal_compared_seeded_base (ty_of (unary_post_result_hom B p diagonal_compared_seeded_hom))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type center e0_type r0_type.
  assert (D_type : derivable Sigma (j_tm Gamma D star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type).
  assert (d_type : derivable Sigma (j_tm Gamma d (mapT X D)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type h_type d_type) as H_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type k_type d_type) as K_type.
  pose proof (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b h e0 r0
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type) as carrier_h.
  pose proof (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b k e0 r0
    checked W_type X_type B_type p_type a_type b_type k_type e0_type r0_type) as carrier_k.
  assert (transported_type : let '(u,v) := transported in
    derivable Sigma (j_tm Gamma u (relative_zero_field_type W X B p a b K)) /\
    derivable Sigma (j_tm Gamma v (relative_zero_over_type W X B p a b K u))).
  { unfold transported, initial. destruct (relative_zero_seeded_fields W X B p a b h e0 r0) as [u v].
    destruct carrier_h as [u_type v_type].
    exact (relative_zero_native_transported_fields_typed Sigma Gamma W X B p a b H K lambda u v
      checked W_type X_type B_type p_type a_type b_type H_type K_type lambda_type u_type v_type). }
  assert (transported_first : derivable Sigma (j_tm Gamma e (eqq W X a b l r))).
  { unfold e. destruct transported. exact (Logic.proj1 transported_type). }
  assert (terminal_first : derivable Sigma (j_tm Gamma f (eqq W X a b l r))).
  { unfold f, terminal. destruct (relative_zero_seeded_fields W X B p a b k e0 r0).
    exact (Logic.proj1 carrier_k). }
  split.
  - change (derivable Sigma (j_ty Gamma (eqT (eqq W X a b l r) e f))).
    apply equality_type_formation_at_last_gap; [|exact transported_first|exact terminal_first].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked transported_first)).
  - assert (transported_over : derivable Sigma (j_tm Gamma (snd transported)
      (relative_zero_over_type W X B p a b K e))).
    { unfold e. destruct transported. exact (Logic.proj2 transported_type). }
    assert (terminal_over : derivable Sigma (j_tm Gamma (snd terminal)
      (relative_zero_over_type W X B p a b K f))).
    { unfold f, terminal. destruct (relative_zero_seeded_fields W X B p a b k e0 r0).
      exact (Logic.proj2 carrier_k). }
    unfold relative_zero_over_type in transported_over, terminal_over.
    cbv zeta in transported_over, terminal_over.
    rewrite post_unary_eq_comparison_type in transported_over, terminal_over.
    fold l r on_base ap bp pe pf prescribed in transported_over, terminal_over.
    destruct (relative_zero_base_comparison_typed W X B p a b K Sigma Gamma
      checked W_type X_type B_type p_type a_type b_type K_type) as [l_type [r_type prescribed_type]].
    destruct (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked transported_over))) as [pe_type _].
    destruct (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked terminal_over))) as [pf_type _].
    assert (posted_boundary_type : derivable Sigma (j_ty Gamma posted_boundary))
      by exact (Logic.proj2 (term_presupposition _ _ _ _ checked pe_type)).
    assert (gap : derivable Sigma (j_side (s_gap Eq 1 posted_boundary))).
    { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
    exact (equality_path_rebase_typed Sigma Gamma false 1 posted_boundary pe prescribed pf
      (snd transported) (snd terminal) checked posted_boundary_type gap
      pe_type prescribed_type pf_type transported_over terminal_over).
Qed.
End Fields.


Definition diagonal_compared_hom W X B p a b h k lambda :=
  let seed := carrier_fields_base W X B p a in
  diagonal_compared_seeded_hom W X B p a b h k lambda (fst seed) (snd seed).

Definition diagonal_compared_base W X B p a b h k lambda :=
  let seed := carrier_fields_base W X B p a in
  diagonal_compared_seeded_base W X B p a b h k lambda (fst seed) (snd seed).

Theorem diagonal_compared_fields_typed W X B p a b h k lambda Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  let D := pull X X B p p in let d := diagonal X B p in
  let H := DiagonalRetractionPasting.post W X D a b d h in
  let K := DiagonalRetractionPasting.post W X D a b d k in
  derivable Sigma (j_tm Gamma lambda (eqq W D (thenm W X D a d) (thenm W X D b d) H K)) ->
  derivable Sigma (j_ty Gamma (ty_of (diagonal_compared_hom W X B p a b h k lambda))) /\
  derivable Sigma (j_tm Gamma (diagonal_compared_base W X B p a b h k lambda)
    (ty_of (unary_post_result_hom B p (diagonal_compared_hom W X B p a b h k lambda)))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type D d H K lambda_type.
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma
    checked W_type X_type B_type p_type a_type) as seed.
  unfold diagonal_compared_hom, diagonal_compared_base.
  destruct (carrier_fields_base W X B p a) as [e0 r0].
  destruct seed as [e0_type r0_type].
  exact (diagonal_compared_seeded_fields_typed W X B p a b h k lambda e0 r0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type e0_type r0_type).
Qed.

Section Substitution.
Context (rho : nat -> tm) (W X B p a b h k lambda e0 r0 : tm).
Local Abbreviation W' := (sub rho W).
Local Abbreviation X' := (sub rho X).
Local Abbreviation B' := (sub rho B).
Local Abbreviation p' := (sub rho p).
Local Abbreviation a' := (sub rho a).
Local Abbreviation b' := (sub rho b).
Local Abbreviation h' := (sub rho h).
Local Abbreviation k' := (sub rho k).
Local Abbreviation lambda' := (sub rho lambda).
Local Abbreviation e0' := (sub rho e0).
Local Abbreviation r0' := (sub rho r0).
Local Abbreviation transported' := (transported W' X' B' p' a' b' h' k' lambda' e0' r0').
Local Abbreviation terminal' := (terminal W' X' B' p' a' b' k' e0' r0').

Local Lemma compared_components_substitution :
  sub rho (l W X B p a b k) = l W' X' B' p' a' b' k' /\
  sub rho (r W X B p a b k) = r W' X' B' p' a' b' k' /\
  (sub rho (fst (transported W X B p a b h k lambda e0 r0)),
   sub rho (snd (transported W X B p a b h k lambda e0 r0))) = transported' /\
  (sub rho (fst (terminal W X B p a b k e0 r0)),
   sub rho (snd (terminal W X B p a b k e0 r0))) = terminal' /\
  sub rho (K W X B p a b k) = K W' X' B' p' a' b' k'.
Proof.
  assert (terminal_action := relative_zero_seeded_fields_substitution rho W X B p a b k e0 r0).
  assert (first_action := relative_zero_seeded_fields_substitution rho W X B p a b h e0 r0).
  assert (transport_action :=
    (relative_zero_native_transported_fields_substitution rho W X B p a b
      (H W X B p a b h) (K W X B p a b k) lambda
      (fst (initial W X B p a b h e0 r0)) (snd (initial W X B p a b h e0 r0)))).
  cbn zeta in terminal_action, first_action, transport_action.
  cbn [fst snd] in terminal_action, transport_action.
  pose proof (f_equal fst first_action) as first_component.
  pose proof (f_equal snd first_action) as second_component.
  cbn [fst snd] in first_component, second_component.
  unfold initial in transport_action.
  rewrite first_component, second_component in transport_action.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b (K W X B p a b k) true) as left.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b (K W X B p a b k) false) as right.
  cbv iota in left, right.
  assert (post_action : forall t,
    sub rho (q W X B p a b t) =
    q (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b) (sub rho t)).
  { intro t. unfold q, D, d. unfold DiagonalRetractionPasting.post at 1.
    now rewrite DiagonalPathSubstitution.post_equation_substitution, pull_substitution, diagonal_substitution. }
  unfold H, K in left, right, transport_action.
  rewrite post_action in left, right. rewrite !post_action in transport_action.
  exact (conj left (conj right (conj transport_action (conj terminal_action (post_action k))))).
Qed.

Lemma diagonal_compared_seeded_hom_substitution :
  sub_hom rho (diagonal_compared_seeded_hom W X B p a b h k lambda e0 r0) =
  diagonal_compared_seeded_hom W' X' B' p' a' b' h' k' lambda' e0' r0'.
Proof.
  destruct compared_components_substitution as [left [right [transport_action [terminal_action _]]]].
  apply (f_equal fst) in transport_action, terminal_action.
  cbn [fst] in transport_action, terminal_action.
  unfold diagonal_compared_seeded_hom.
  rewrite subst_hom_with_face.
  unfold e, f, span, sub_hom.
  cbn beta iota zeta delta [option_map sub_args map faces gap_of base_of].
  now rewrite left, right, transport_action, terminal_action.
Qed.

Lemma diagonal_compared_seeded_base_substitution :
  sub rho (diagonal_compared_seeded_base W X B p a b h k lambda e0 r0) =
  diagonal_compared_seeded_base W' X' B' p' a' b' h' k' lambda' e0' r0'.
Proof.
  destruct compared_components_substitution as [left [right [transport_action [terminal_action post_action]]]].
  pose proof (f_equal fst transport_action) as e_action.
  pose proof (f_equal snd transport_action) as re_action.
  pose proof (f_equal fst terminal_action) as f_action.
  pose proof (f_equal snd terminal_action) as rf_action.
  cbn [fst snd] in e_action, re_action, f_action, rf_action.
  unfold diagonal_compared_seeded_base.
  rewrite equality_path_rebase_substitution.
  unfold posted_boundary, pe, pf, prescribed, on_base, ap, bp, e, f.
  rewrite subst_eqq, !subst_thenm.
  unfold DiagonalRetractionPasting.post at 1 2.
  rewrite !DiagonalPathSubstitution.post_equation_substitution.
  rewrite relative_zero_base_comparison_substitution, post_action.
  assert (term_action : forall t, sub rho (term t) = term (sub_cel rho t)) by (intros []; reflexivity).
  rewrite !term_action, !post_unary_eq_comparison_substitution.
  now rewrite left, right, e_action, f_action, re_action, rf_action.
Qed.
End Substitution.

Definition diagonal_compared_over B p H base c :=
  eqT (ty_of (unary_post_result_hom B p H)) (term (postc (Cel H c) B p)) base.

Section ReflexiveSquare.
Context (W X B p a b h e0 r0 : tm).
Local Definition Z := pull X X B p p.
Local Definition d0 := diagonal X B p.
Local Definition z := DiagonalRetractionPasting.post W X Z a b d0 h.
Local Definition A := eqm W Z (thenm W X Z a d0) (thenm W X Z b d0).
Local Definition seed := relative_zero_seeded_fields W X B p a b h e0 r0.
Local Definition h0 := diagonal_compared_seeded_hom W X B p a b h h (reflT A z) e0 r0.
Local Definition base0 := diagonal_compared_seeded_base W X B p a b h h (reflT A z) e0 r0.
Definition diagonal_compared_reflexive_witness :=
  relative_zero_field_transport_beta W X B p a b z (fst seed).
Definition diagonal_compared_reflexive_comparison :=
  relative_zero_native_center_comparison W X B p a b z (fst seed) (snd seed).

Theorem diagonal_compared_seeded_reflexive_square Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  let center := DiagonalRetractionPasting.post W X Z a a d0 (reflT (mapT W X) a) in
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma diagonal_compared_reflexive_witness (ty_of h0)) /\
  derivable Sigma (j_tm Gamma diagonal_compared_reflexive_comparison
    (diagonal_compared_over B p h0 base0 diagonal_compared_reflexive_witness)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type center e0_type r0_type.
  assert (Z_type : derivable Sigma (j_tm Gamma Z star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type).
  assert (d_type : derivable Sigma (j_tm Gamma d0 (mapT X Z)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type Z_type a_type b_type h_type d_type) as z_type.
  pose proof (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b h e0 r0
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type) as seed_type.
  fold seed in seed_type.
  assert (s1 : derivable Sigma (j_tm Gamma (fst seed) (relative_zero_field_type W X B p a b z))).
  { destruct seed. exact (Logic.proj1 seed_type). }
  assert (s2 : derivable Sigma (j_tm Gamma (snd seed) (relative_zero_over_type W X B p a b z (fst seed)))).
  { destruct seed. exact (Logic.proj2 seed_type). }
  split.
  - exact (relative_zero_field_transport_beta_typed W X B p a b Sigma Gamma z (fst seed)
      checked W_type X_type B_type p_type a_type b_type z_type s1).
  - exact (relative_zero_native_center_comparison_typed W X B p a b z (fst seed) (snd seed)
      Sigma Gamma checked W_type X_type B_type p_type a_type b_type z_type s1 s2).
Qed.
End ReflexiveSquare.

Lemma diagonal_compared_over_substitution rho B p H base c :
  base_of H <> None ->
  faces H <> [] ->
  sub_ty rho (diagonal_compared_over B p H base c) =
  diagonal_compared_over (sub rho B) (sub rho p) (sub_hom rho H) (sub rho base) (sub rho c).
Proof.
  intros based nonempty.
  unfold diagonal_compared_over.
  rewrite subst_eqT, <- ty_of_substitution, unary_post_result_hom_substitution by assumption.
  change (sub rho (term (postc (Cel H c) B p))) with (term (sub_cel rho (postc (Cel H c) B p))).
  now rewrite PostcompositionSubstitution.postc_substitution by exact based.
Qed.

Lemma diagonal_compared_over_formed Sigma Gamma W X B p fs base :
  let H := Hom (Some ([W],X)) 1 fs in
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma base (ty_of (unary_post_result_hom B p H))) ->
  derivable Sigma (j_ty (ty_of H :: Gamma)
    (diagonal_compared_over (wk 1 B) (wk 1 p) (sub_hom (fun i => var (1+i)) H) (wk 1 base) (var 0))).
Proof.
  intros H checked all nonempty W_type X_type B_type p_type H_type base_type.
  assert (frame : derivable Sigma (j_ctx (ty_of H :: Gamma)))
    by now apply ContractionReflexivityTyping.reflexivity_context_extend.
  pose proof (RenamingSound.weaken_typed_term_aligned _ _ [ty_of H] _ _ checked frame W_type) as W'.
  pose proof (RenamingSound.weaken_typed_term_aligned _ _ [ty_of H] _ _ checked frame X_type) as X'.
  pose proof (RenamingSound.weaken_typed_term_aligned _ _ [ty_of H] _ _ checked frame B_type) as B'.
  pose proof (RenamingSound.weaken_typed_term_aligned _ _ [ty_of H] _ _ checked frame p_type) as p'.
  pose proof (RenamingSound.weaken_typed_term_aligned _ _ [ty_of H] _ _ checked frame base_type) as base'.
  pose proof (TypedRenaming.variable_derivable Sigma (ty_of H :: Gamma) 0 (ty_of H) frame eq_refl) as c'.
  cbn [length] in W', X', B', p', base'.
  unfold wk_ty in base', p', c'.
  rewrite !ren_ty_as_sub in base', p', c'.
  rewrite <- !ty_of_substitution, unary_post_result_hom_substitution in base' by (exact nonempty || discriminate).
  change (derivable Sigma (j_tm (ty_of H :: Gamma) (wk 1 p)
    (mapT (sub (fun i => var (1+i)) X) (sub (fun i => var (1+i)) B)))) in p'.
  rewrite <- !SourceSubstitution.wk_as_sub in p'.
  rewrite <- ty_of_substitution in c'.
  set (fs' := map (fun '(k,l,r) => (k,wk 1 l,wk 1 r)) fs).
  assert (shifted_H : sub_hom (fun i => var (1+i)) H =
    Hom (Some ([wk 1 W],wk 1 X)) 1 fs').
  { unfold H, fs', sub_hom. cbn [base_of gap_of faces option_map sub_args map].
    rewrite !SourceSubstitution.wk_as_sub. f_equal.
    apply map_ext. intros [[k l] r]. change ((k,sub (fun i => var (1+i)) l, sub (fun i => var (1+i)) r) = (k,wk 1 l,wk 1 r)). now rewrite !SourceSubstitution.wk_as_sub. }
  rewrite shifted_H in c', base'.
  assert (all' : Forall (fun face : kind * tm * tm => fst (fst face) = Eq)
    (map (fun '(k,l,r) => (k,wk 1 l,wk 1 r)) fs)).
  { apply Forall_map. eapply Forall_impl; [|exact all]. now intros [[k l] r]. }
  assert (nonempty' : map (fun '(k,l,r) => (k,wk 1 l,wk 1 r)) fs <> []).
  { destruct fs; [contradiction|discriminate]. }
  pose proof (UnaryPostWhiskTyping.unary_equality_postcomposition_typed Sigma (ty_of H :: Gamma)
    (wk 1 W) (wk 1 X) (wk 1 B) 1 (map (fun '(k,l,r) => (k,wk 1 l,wk 1 r)) fs)
    (wk 1 p) (var 0) checked all' nonempty' W' X' B' p' c') as image.
  unfold diagonal_compared_over.
  rewrite shifted_H.
  rewrite <- !SourceSubstitution.wk_as_sub in base'.
  cbn zeta in image.
  rewrite (unary_post_whisk_hom (Hom (Some ([wk 1 W],wk 1 X)) 1 fs') _ _ _ nonempty') in image.
  eapply equality_type_formation_at_last_gap; [|exact image|exact base'].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked image)).
Qed.


Lemma diagonal_compared_hom_substitution rho W X B p a b h k lambda :
  sub_hom rho (diagonal_compared_hom W X B p a b h k lambda) =
  diagonal_compared_hom (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho lambda).
Proof.
  unfold diagonal_compared_hom.
  pose proof (carrier_fields_base_substitution rho W X B p a) as pair.
  cbn zeta in pair.
  pose proof (f_equal fst pair) as first.
  pose proof (f_equal snd pair) as second.
  cbn [fst snd] in first, second.
  now rewrite diagonal_compared_seeded_hom_substitution, first, second.
Qed.

Lemma diagonal_compared_base_substitution rho W X B p a b h k lambda :
  sub rho (diagonal_compared_base W X B p a b h k lambda) =
  diagonal_compared_base (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho lambda).
Proof.
  unfold diagonal_compared_base.
  pose proof (carrier_fields_base_substitution rho W X B p a) as pair.
  cbn zeta in pair.
  pose proof (f_equal fst pair) as first.
  pose proof (f_equal snd pair) as second.
  cbn [fst snd] in first, second.
  now rewrite diagonal_compared_seeded_base_substitution, first, second.
Qed.
