(* Compose two coordinate comparison faces after postcomposing their common map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition EqualityTelescopeFormation ProductProjectionTyping PullbackConeComparison
  PullbackEndpointProjectionPasting ResultTypeFormation SphereBridgeTyping.
From CaTTExp.Derived Require Import ChiPostMapPasting ChiReverseCoordinatePaste.
Import ListNotations.

Section Paste.
Context (W L T t a b c d n p r s endpoint last whole : tm).
Local Abbreviation chain := cylinder_endpoint_chain.
Local Definition at_t x := thenm W L T x t.
Local Definition post x y e := PullbackEndpointProjectionPasting.post_path W L T t x y e.
Local Definition normal := chain W T (at_t a) (at_t b) (at_t c) (post a b n) (post b c p).
Local Definition posted := post a c (chain W L a b c n p).
Local Definition source := chain W T (at_t a) (at_t c) d posted r.
Local Definition middle := chain W T (at_t a) (at_t c) d normal r.

Definition chi_posted_coordinate_paste_type :=
  eqq W T (at_t a) d source endpoint.
Definition chi_posted_coordinate_paste :=
  PullbackConeComparison.square_chain W T (at_t a) d source middle endpoint
    (chi_map_paste_congruence W T (at_t a) (at_t c) d posted normal r r
      (chi_post_map_paste true W L T t a b c n p) (reflT (eqm W T (at_t c) d) r))
    (reverse_coordinate_paste W T (at_t a) (at_t b) (at_t c) d (post a b n) (post b c p) r s endpoint last whole).

Theorem chi_posted_coordinate_paste_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma L star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma t (mapT L T)) ->
  derivable Sigma (j_tm Gamma a (mapT W L)) -> derivable Sigma (j_tm Gamma b (mapT W L)) ->
  derivable Sigma (j_tm Gamma c (mapT W L)) -> derivable Sigma (j_tm Gamma d (mapT W T)) ->
  derivable Sigma (j_tm Gamma n (eqm W L a b)) -> derivable Sigma (j_tm Gamma p (eqm W L b c)) ->
  derivable Sigma (j_tm Gamma r (eqm W T (at_t c) d)) -> derivable Sigma (j_tm Gamma s (eqm W T (at_t b) d)) ->
  derivable Sigma (j_tm Gamma endpoint (eqm W T (at_t a) d)) ->
  derivable Sigma (j_tm Gamma last (eqq W T (at_t b) d (chain W T (at_t b) (at_t c) d (post b c p) r) s)) ->
  derivable Sigma (j_tm Gamma whole (eqq W T (at_t a) d (chain W T (at_t a) (at_t b) d (post a b n) s) endpoint)) ->
  derivable Sigma (j_tm Gamma chi_posted_coordinate_paste chi_posted_coordinate_paste_type).
Proof.
  intros registry W_type L_type T_type t_type a_type b_type c_type d_type n_type p_type r_type s_type
    endpoint_type last_type whole_type.
  pose proof (fun x typed => thenm_typed Sigma Gamma W L T x t W_type L_type T_type typed t_type) as image.
  pose proof (image a a_type) as image_a.
  pose proof (image b b_type) as image_b.
  pose proof (image c c_type) as image_c.
  pose proof (sphere_post_equation_typed Sigma Gamma W L T a b n t
    registry W_type L_type T_type a_type b_type n_type t_type) as posted_n.
  pose proof (sphere_post_equation_typed Sigma Gamma W L T b c p t
    registry W_type L_type T_type b_type c_type p_type t_type) as posted_p.
  pose proof (reverse_coordinate_paste_typed Sigma Gamma W T (at_t a) (at_t b) (at_t c) d
    (post a b n) (post b c p) r s endpoint last whole W_type T_type image_a image_b image_c d_type
    posted_n posted_p r_type s_type endpoint_type last_type whole_type) as trim.
  pose proof (chi_post_map_paste_typed Sigma Gamma true W L T t a b c n p
    W_type L_type T_type t_type a_type b_type c_type n_type p_type) as distribute.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry distribute)) as distribute_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ distribute_formed) as (_ & posted_type & normal_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r_type)) as r_formed.
  pose proof (refl_at_typed Sigma Gamma 1 (eqm W T (at_t c) d) r r
    (equality_type_formation_at_last_gap Sigma Gamma _ _ _ r_formed r_type r_type)) as same.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T (at_t a) (at_t c) d posted normal r r _ _
    W_type T_type image_a image_c d_type posted_type normal_type r_type r_type distribute same) as align.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry align)) as align_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ align_formed) as (_ & source_type & middle_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T (at_t a) d source middle endpoint _ _
    W_type T_type image_a d_type source_type middle_type endpoint_type align trim).
Qed.
End Paste.
