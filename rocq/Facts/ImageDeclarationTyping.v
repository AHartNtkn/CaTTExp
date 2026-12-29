(* Typing the individual declarations of fullness in their ambient context. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowsOverFormation ContractionReflexivityTyping
  Equality EqualityTelescopeFormation FillersOverGeneratorTyping FullOmegaTyping ImageCellSubstitution ImageDeclarationTypes ImageOmegaTemplate ProductProjectionTyping ResidualFormation
  ConeSubstitution Presupposition UnaryCellCompositionTyping.
Import ListNotations.

Definition image_fillers_data Σ Γ X L p :=
  let P := arrows_over X L p in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  let Q := fillers_over X L p in let W := gen Q 0 in let h := gen Q 1 in
  derivable Σ (j_tm Γ W star) /\ derivable Σ (j_tm Γ h (maps [W] H)) /\
  derivable Σ (j_tm Γ (gen Q 2) (cell To 1 (maps [W] X) (thenm W H X h a) (thenm W H X h b))).

Definition image_over_boundary X L p d :=
  let P := arrows_over X L p in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  let Q := fillers_over X L p in let W := gen Q 0 in let h := gen Q 1 in
  eqc (postc (pre W h (Hc H X a b d)) L p)
    (postc (Hc W X (thenm W H X h a) (thenm W H X h b) (gen Q 2)) L p).

Local Opaque arrows_over fillers_over full_omega.

Local Lemma post_comparison_form W X L a b t u e p :
  postc (Cel (view (eqT (cell To 1 (maps [W] X) a b) t u)) e) L p =
  post_unary_comparison W X L a b t u e p.
Proof. unfold post_unary_comparison. f_equal. Qed.

Local Definition post_comparison_ty W X L a b t u p :=
  eqT (cell To 1 (maps [W] L) (thenm W X L a p) (thenm W X L b p))
    (term (postc (Hc W X a b t) L p)) (term (postc (Hc W X a b u) L p)).

Local Lemma post_arrow_term_substitution f W X L a b t p :
  sub f (term (postc (Hc W X a b t) L p)) =
  term (postc (Hc (sub f W) (sub f X) (sub f a) (sub f b) (sub f t)) (sub f L) (sub f p)).
Proof.
  pose proof (image_post_substitution f (Hc W X a b t) L p (image_Hc_unary _ _ _ _ _)) as image.
  rewrite image_Hc_substitution in image.
  exact (f_equal term image).
Qed.

Local Lemma post_comparison_ty_substitution f W X L a b t u p :
  sub_ty f (post_comparison_ty W X L a b t u p) =
  post_comparison_ty (sub f W) (sub f X) (sub f L) (sub f a) (sub f b) (sub f t) (sub f u) (sub f p).
Proof.
  unfold post_comparison_ty.
  now rewrite subst_eqT, !post_arrow_term_substitution.
Qed.

Local Lemma post_comparison_generic :
  ty_of (hom_of (post_unary_comparison (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8))) =
  post_comparison_ty (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 8).
Proof. apply eqty_eq. vm_compute. reflexivity. Qed.

Local Lemma post_comparison_result W X L a b t u e p :
  ty_of (hom_of (post_unary_comparison W X L a b t u e p)) = post_comparison_ty W X L a b t u p.
Proof.
  set (f := at_ [W;X;L;a;b;t;u;e;p]).
  pose proof (f_equal (sub_ty f) post_comparison_generic) as same.
  rewrite <- ty_of_substitution, post_comparison_ty_substitution in same.
  change (ty_of (hom_of (sub_cel f (post_unary_comparison (var 0) (var 1) (var 2)
    (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)))) =
    post_comparison_ty W X L a b t u p) in same.
  now rewrite post_unary_comparison_substitution in same.
Qed.

Section Formation.
Context (Σ : list opaque) (registry : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Local Lemma fillers_data Γ X L p :
  holds (j_tm Γ X star) -> holds (j_tm Γ L star) -> holds (j_tm Γ p (maps [X] L)) ->
  image_fillers_data Σ Γ X L p.
Proof.
  intros X_typed L_typed p_typed.
  destruct (fillers_over_generators_typed Σ Γ X L p registry X_typed L_typed p_typed)
    as (W_typed & h_typed & r_typed & _).
  exact (conj W_typed (conj h_typed r_typed)).
Qed.

Local Lemma image_unary_arrow_formed Γ W X a b :
  holds (j_tm Γ W star) -> holds (j_tm Γ X star) ->
  holds (j_tm Γ a (maps [W] X)) -> holds (j_tm Γ b (maps [W] X)) ->
  holds (j_ty Γ (cell To 1 (maps [W] X) a b)).
Proof.
  intros W_typed X_typed a_typed b_typed.
  apply reflexivity_cell_formation; try assumption.
  - apply maps_formation_iff. split; [exact (term_context Σ Γ W star W_typed)|].
    split; [exact X_typed|now constructor].
  - exact (conj (fun _ => I) (Nat.le_refl 1)).
Qed.

Theorem image_lifting_arrow_formed Γ X L p :
  holds (j_tm Γ X star) -> holds (j_tm Γ L star) -> holds (j_tm Γ p (maps [X] L)) ->
  holds (j_ty Γ (image_lifting_arrow X L p)).
Proof.
  intros X_typed L_typed p_typed.
  destruct (arrows_over_generators_typed Σ Γ X L p registry X_typed L_typed p_typed)
    as (H_typed & a_typed & b_typed & _).
  exact (image_unary_arrow_formed _ _ _ _ _ H_typed X_typed a_typed b_typed).
Qed.

Theorem image_arrow_over_formed Γ X L p d :
  holds (j_tm Γ X star) -> holds (j_tm Γ L star) -> holds (j_tm Γ p (maps [X] L)) ->
  holds (j_tm Γ d (image_lifting_arrow X L p)) ->
  holds (j_ty Γ (image_arrow_over X L p d)).
Proof.
  intros X_typed L_typed p_typed d_typed.
  destruct (arrows_over_generators_typed Σ Γ X L p registry X_typed L_typed p_typed)
    as (H_typed & a_typed & b_typed & g_typed).
  set (P := arrows_over X L p).
  set (H := gen P 0). set (a := gen P 1). set (b := gen P 2).
  change (holds (j_ty Γ (eqT
    (cell To 1 (maps [H] L) (thenm H X L a p) (thenm H X L b p))
    (term (postc (Hc H X a b d) L p)) (gen P 3)))).
  apply equality_type_formation_at_last_gap.
  - apply image_unary_arrow_formed; try assumption.
    + exact (thenm_typed Σ _ _ _ _ _ _ H_typed X_typed L_typed a_typed p_typed).
    + exact (thenm_typed Σ _ _ _ _ _ _ H_typed X_typed L_typed b_typed p_typed).
  - exact (post_unary_arrow_typed Σ _ _ _ _ _ _ _ _ registry
      H_typed X_typed L_typed a_typed b_typed d_typed p_typed).
  - exact g_typed.
Qed.

Theorem image_lifting_comparison_formed Γ X L p d :
  holds (j_tm Γ X star) -> holds (j_tm Γ L star) -> holds (j_tm Γ p (maps [X] L)) ->
  holds (j_tm Γ d (image_lifting_arrow X L p)) ->
  holds (j_ty Γ (image_lifting_comparison X L p d)).
Proof.
  intros X_typed L_typed p_typed d_typed.
  destruct (arrows_over_generators_typed Σ Γ X L p registry X_typed L_typed p_typed)
    as (H_typed & a_typed & b_typed & _).
  destruct (fillers_data Γ X L p X_typed L_typed p_typed) as (W_typed & h_typed & r_typed).
  set (P := arrows_over X L p).
  set (H := gen P 0). set (a := gen P 1). set (b := gen P 2).
  set (Q := fillers_over X L p).
  set (W := gen Q 0). set (h := gen Q 1).
  change (holds (j_ty Γ (eqT
    (cell To 1 (maps [W] X) (thenm W H X h a) (thenm W H X h b))
    (term (pre W h (Hc H X a b d))) (gen Q 2)))).
  apply equality_type_formation_at_last_gap.
  - apply image_unary_arrow_formed; try assumption.
    + exact (thenm_typed Σ _ _ _ _ _ _ W_typed H_typed X_typed h_typed a_typed).
    + exact (thenm_typed Σ _ _ _ _ _ _ W_typed H_typed X_typed h_typed b_typed).
  - exact (pre_unary_arrow_typed Σ _ _ _ _ _ _ _ _ registry
      W_typed H_typed X_typed h_typed a_typed b_typed d_typed).
  - exact r_typed.
Qed.

Local Lemma post_arrow_cell_eq Γ W X L a b t u e p witness :
  holds (j_tm Γ W star) -> holds (j_tm Γ X star) -> holds (j_tm Γ L star) ->
  holds (j_tm Γ p (maps [X] L)) ->
  holds (j_tm Γ a (maps [W] X)) -> holds (j_tm Γ b (maps [W] X)) ->
  holds (j_tm Γ t (cell To 1 (maps [W] X) a b)) ->
  holds (j_tm Γ u (cell To 1 (maps [W] X) a b)) ->
  holds (j_tm Γ e (eqT (cell To 1 (maps [W] X) a b) t u)) ->
  holds (j_tm Γ witness (ty_of (hom_of (post_unary_comparison W X L a b t u e p)))) ->
  holds (j_ty Γ (eqT (ty_of (hom_of (post_unary_comparison W X L a b t u e p)))
    (term (post_unary_comparison W X L a b t u e p)) witness)).
Proof.
  intros W_typed X_typed L_typed p_typed a_typed b_typed t_typed u_typed e_typed witness_typed.
  apply equality_type_formation_at_last_gap; [| |exact witness_typed].
  - rewrite post_comparison_result. unfold post_comparison_ty. apply equality_type_formation_at_last_gap.
    + apply image_unary_arrow_formed; try assumption.
      * exact (thenm_typed Σ _ _ _ _ _ _ W_typed X_typed L_typed a_typed p_typed).
      * exact (thenm_typed Σ _ _ _ _ _ _ W_typed X_typed L_typed b_typed p_typed).
    + exact (post_unary_arrow_typed Σ _ _ _ _ _ _ _ _ registry
        W_typed X_typed L_typed a_typed b_typed t_typed p_typed).
    + exact (post_unary_arrow_typed Σ _ _ _ _ _ _ _ _ registry
        W_typed X_typed L_typed a_typed b_typed u_typed p_typed).
  - exact (post_unary_comparison_typed Σ _ _ _ _ _ _ _ _ _ _ registry
      W_typed X_typed L_typed p_typed a_typed b_typed t_typed u_typed e_typed).
Qed.

Local Lemma pre_arrow_form W H X h a b d :
  pre W h (Hc H X a b d) =
  Hc W X (thenm W H X h a) (thenm W H X h b) (term (pre W h (Hc H X a b d))).
Proof. reflexivity. Qed.

Local Lemma eqc_post_arrow_form W X L a b t u p :
  eqc (postc (Hc W X a b t) L p) (postc (Hc W X a b u) L p) =
  eqT (cell To 1 (maps [W] L) (thenm W X L a p) (thenm W X L b p))
    (term (postc (Hc W X a b t) L p)) (term (postc (Hc W X a b u) L p)).
Proof. reflexivity. Qed.

Local Lemma post_comparison_boundary W H X L h a b d r e p :
  ty_of (hom_of (post_unary_comparison W X L
    (thenm W H X h a) (thenm W H X h b) (term (pre W h (Hc H X a b d))) r e p)) =
  eqc (postc (pre W h (Hc H X a b d)) L p)
    (postc (Hc W X (thenm W H X h a) (thenm W H X h b) r) L p).
Proof.
  rewrite post_comparison_result. unfold post_comparison_ty.
  rewrite (pre_arrow_form W H X h a b d) at 2.
  now rewrite eqc_post_arrow_form.
Qed.

Local Lemma image_comparison_shape X L p d :
  let P := arrows_over X L p in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  let Q := fillers_over X L p in let W := gen Q 0 in let h := gen Q 1 in
  image_lifting_comparison X L p d =
  eqT (cell To 1 (maps [W] X) (thenm W H X h a) (thenm W H X h b))
    (term (pre W h (Hc H X a b d))) (gen Q 2).
Proof.
  cbn zeta. reflexivity.
Qed.

Local Opaque pre postc Hc thenm.

Local Lemma image_omega_at_boundary Γ X L p d od :
  holds (j_tm Γ X star) -> holds (j_tm Γ L star) -> holds (j_tm Γ p (maps [X] L)) ->
  holds (j_tm Γ d (image_lifting_arrow X L p)) ->
  holds (j_tm Γ od (image_arrow_over X L p d)) ->
  holds (j_tm Γ (full_omega X L p d od) (image_over_boundary X L p d)).
Proof.
  intros X_typed L_typed p_typed d_typed od_typed.
  exact (full_omega_typed Σ Γ X L p d od registry X_typed L_typed p_typed d_typed od_typed).
Qed.

Theorem image_comparison_over_formed Γ X L p d od e :
  holds (j_tm Γ X star) -> holds (j_tm Γ L star) -> holds (j_tm Γ p (maps [X] L)) ->
  holds (j_tm Γ d (image_lifting_arrow X L p)) ->
  holds (j_tm Γ od (image_arrow_over X L p d)) ->
  holds (j_tm Γ e (image_lifting_comparison X L p d)) ->
  holds (j_ty Γ (image_comparison_over X L p d od e)).
Proof.
  intros X_typed L_typed p_typed d_typed od_typed e_typed.
  destruct (arrows_over_generators_typed Σ Γ X L p registry X_typed L_typed p_typed)
    as (H_typed & a_typed & b_typed & _).
  destruct (fillers_data Γ X L p X_typed L_typed p_typed) as (W_typed & h_typed & r_typed).
  pose proof (thenm_typed Σ _ _ _ _ _ _ W_typed H_typed X_typed h_typed a_typed) as ha_typed.
  pose proof (thenm_typed Σ _ _ _ _ _ _ W_typed H_typed X_typed h_typed b_typed) as hb_typed.
  pose proof (pre_unary_arrow_typed Σ _ _ _ _ _ _ _ _ registry
    W_typed H_typed X_typed h_typed a_typed b_typed d_typed) as hd_typed.
  set (P := arrows_over X L p).
  set (H := gen P 0). set (a := gen P 1). set (b := gen P 2).
  set (Q := fillers_over X L p).
  set (W := gen Q 0). set (h := gen Q 1). set (r := gen Q 2).
  set (ha := thenm W H X h a). set (hb := thenm W H X h b).
  set (hd := term (pre W h (Hc H X a b d))).
  unfold image_comparison_over.
  rewrite (image_comparison_shape X L p d) in e_typed |- *.
  rewrite post_comparison_form.
  refine (post_arrow_cell_eq Γ W X L ha hb hd r e p (full_omega X L p d od)
    W_typed X_typed L_typed p_typed ha_typed hb_typed hd_typed r_typed e_typed _).
  unfold ha, hb, hd.
  rewrite post_comparison_boundary.
  exact (image_omega_at_boundary Γ X L p d od X_typed L_typed p_typed d_typed od_typed).
Qed.
End Formation.
