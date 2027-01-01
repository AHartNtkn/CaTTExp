(* The chosen transport values respect the checked source comma morphism (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationPremiseTyping FullStarCommaArguments FullStarCommaPoint FullStarDirectedMotionTyping FullStarDirectedSource
  FullStarRelativeCommaInstantiation LastMapNaturalitySyntax LastRelativeMapEquationSyntax ProductProjectionTyping
  TransportCommaNaturality TransportSourceCommaMorphism.
From CaTTExp.Derived Require Import FullStarCommaFrame FullStarRelativeCommaApply.
Import ListNotations.

Local Lemma relative_transport_projection v s G S_ X u w r :
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let J := comma_sg v s E X p in let σ := full_star_comma_point v s E X p S_ u w r in
  (TransportCommaNaturality.total_map J E (part_of G 2))[! σ] = fst_ (comma_pair F S_ X To u w r) /\
  (TransportCommaNaturality.map_projection J E X p (part_of G 2) (part_of G 3))[! σ] =
    snd_ (comma_pair F S_ X To u w r).
Proof.
  intros F E p J σ.
  unfold J, σ, full_star_comma_point. cbv zeta.
  destruct (relative_comma_at_point v s E X p (part_of G 2) (part_of G 3)
    (gen (pull_sg E S_ X p u) 0) (gen (pull_sg E S_ X p u) 1)
    (thenm (gen (pull_sg E S_ X p u) 0) S_ X (gen (pull_sg E S_ X p u) 2) w)
    (full_star_comma_point_arrow v s (gen (pull_sg E S_ X p u) 0) S_ X
      (gen (pull_sg E S_ X p u) 2) (thenm (gen (pull_sg E S_ X p u) 0) E X (gen (pull_sg E S_ X p u) 1) p)
      u w (gen (pull_sg E S_ X p u) 3) r)) as [map_at projection_at].
  rewrite map_at, projection_at. destruct v; split; reflexivity.
Qed.

Theorem full_star_transport_naturality_typed Σ Γ v s G S_ X a b r W h :
  definitions_ok Σ -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ b (mapT S_ X)) ->
  derivable Σ (j_tm Γ h (mapT W S_)) -> derivable Σ (j_tm Γ r (arrv v s S_ X b a)) ->
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let J := comma_sg v s E X p in
  let ha := thenm W S_ X h a in let hb := thenm W S_ X h b in
  let rho := prefix_oriented v s W S_ X h b a r in
  let τ := full_star_comma_point v s E X p S_ b a r in
  let σ := full_star_comma_point v s E X p W hb ha rho in
  let m := transport_source_comma_morphism v s E X p S_ a b r W h in
  let N := nth 3 σ (var 0) in let M := nth 3 τ (var 0) in let k := nth 3 m (var 0) in
  let f := comma_pair F W X To hb ha rho in let g := comma_pair F S_ X To b a r in
  let xt := nth 1 σ (var 0) in let yt := nth 1 τ (var 0) in
  let nf := comma_transport_naturality J E (part_of G 2) σ τ m in
  let ng := natural_last_map J σ τ m X (var 1) in
  derivable Σ (j_tm Γ nf (eqm N E (thenm N M E k (fst_ g)) (fst_ f))) /\
  derivable Σ (j_tm Γ ng (eqm N X (thenm N M X k yt) xt)) /\
  derivable Σ (j_tm Γ (comma_transport_projection_naturality J E X p (part_of G 2) (part_of G 3) σ τ m)
    (relative_map_equation_naturality_type N M E X k p (fst_ f) (fst_ g) xt yt (snd_ f) (snd_ g) nf ng)).
Proof.
  intros checked family X_type S_type W_type a_type b_type h_type r_type F E p J ha hb rho τ σ m
    N M k f g xt yt nf ng.
  pose proof (fibration_part_typed Σ Γ X v s G 0 family ltac:(apply Nat.lt_0_succ)) as E_type.
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(repeat constructor)) as p_type.
  pose proof (fibration_part_typed Σ Γ X v s G 2 family ltac:(repeat constructor)) as lift_type.
  pose proof (fibration_part_typed Σ Γ X v s G 3 family ltac:(repeat constructor)) as lift_square.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type a_type) as ha_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type b_type) as hb_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s W S_ X h b a r checked
    W_type S_type X_type h_type b_type a_type r_type) as rho_type.
  pose proof (full_star_comma_point_arguments_typed Σ Γ v s E X p W hb ha rho checked
    E_type X_type W_type p_type hb_type ha_type rho_type) as source.
  pose proof (full_star_comma_point_arguments_typed Σ Γ v s E X p S_ b a r checked
    E_type X_type S_type p_type b_type a_type r_type) as target.
  pose proof (full_star_transport_comma_arguments_typed Σ Γ v s E X p S_ a b r W h checked
    E_type X_type S_type W_type p_type a_type b_type h_type r_type) as morphism.
  pose proof (full_star_relative_comma_naturality_typed Σ Γ v s E X p (part_of G 2) (part_of G 3) σ τ m
    checked E_type X_type p_type lift_type lift_square source target morphism) as naturality.
  cbv zeta in naturality.
  fold J N M k nf ng in naturality.
  destruct (relative_transport_projection v s G W X hb ha rho) as [f_map f_square].
  destruct (relative_transport_projection v s G S_ X b a r) as [g_map g_square].
  cbv zeta in f_map, f_square, g_map, g_square.
  fold F E p J σ τ f g in f_map, f_square, g_map, g_square.
  rewrite f_map, g_map, f_square, g_square in naturality.
  exact naturality.
Qed.
