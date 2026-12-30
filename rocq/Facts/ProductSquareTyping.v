(* Formation and typing of the square for the binary product. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import ArrowEndpointRules ArrowFormation ArrowFuel ArrowIntervalFormation
  ArrowMapShape CoherenceSound ContractionReflexivityTyping Presupposition ResidualFormation
  SubstitutionJudgment TypedRenaming.
Import ListNotations.

(* Typing for the coherence that plugs maps into both slots of a binary map. *)

Local Definition double_whisk_source_ctx : list ty :=
  [maps [var 8; var 7] (var 6);
   maps [var 2; var 1] (var 6);
   maps [var 3; var 2] (var 6)] ++ repeat star 7.

Local Definition double_whisk_source_ty : ty :=
  maps [var 6; var 5; var 4; var 3] (var 7).

Local Lemma double_whisk_formula A B X R U V S f g m :
  term (whisk [Some ([R; U], f); Some ([V; S], g)] None (map_cel [A; B] X m)) =
  coh double_whisk_source_ctx double_whisk_source_ty [m; g; f; S; V; U; R; X; B; A].
Proof. reflexivity. Qed.

Local Lemma double_whisk_var_map_formed Σ Γ xs z :
  derivable Σ (j_ctx Γ) ->
  (forall x, In x (z :: xs) -> nth_error Γ x = Some star) ->
  derivable Σ (j_ty Γ (maps (map var xs) (var z))).
Proof.
  intros formed lookup. apply maps_formation_iff.
  split; [exact formed|]. split.
  - apply (variable_derivable Σ Γ z star formed), lookup. now left.
  - apply Forall_map, Forall_forall. intros i inside.
    apply (variable_derivable Σ Γ i star formed), lookup. now right.
Qed.

Local Lemma double_whisk_stars_formed Σ n : derivable Σ (j_ctx (repeat star n)).
Proof.
  induction n as [|n IH].
  - eapply derive; [apply r_empty|constructor].
  - apply reflexivity_context_extend. eapply derive; [apply r_star|now constructor].
Qed.

Local Ltac solve_double_whisk_lookup :=
  intros i inside; cbn [In] in inside; repeat destruct inside as [<-|inside];
  try reflexivity; contradiction.

Local Lemma double_whisk_source_formed Σ :
  derivable Σ (j_ty double_whisk_source_ctx double_whisk_source_ty).
Proof.
  change (derivable Σ (j_ty double_whisk_source_ctx (maps (map var [6; 5; 4; 3]) (var 7)))).
  apply double_whisk_var_map_formed; [|solve_double_whisk_lookup].
  unfold double_whisk_source_ctx. cbn [app].
  apply reflexivity_context_extend.
  apply (double_whisk_var_map_formed Σ _ [8; 7] 6); [|solve_double_whisk_lookup].
  apply reflexivity_context_extend.
  apply (double_whisk_var_map_formed Σ _ [2; 1] 6); [|solve_double_whisk_lookup].
  apply reflexivity_context_extend.
  apply (double_whisk_var_map_formed Σ _ [3; 2] 6); [apply double_whisk_stars_formed|solve_double_whisk_lookup].
Qed.

Local Lemma double_whisk_coherent : coherent double_whisk_source_ctx double_whisk_source_ty.
Proof. apply (coherent_b_sound 1). vm_compute. reflexivity. Qed.

Theorem double_binary_whisk_typed Σ Γ A B X R U V S f g m :
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ f (maps [R; U] A)) -> derivable Σ (j_tm Γ g (maps [V; S] B)) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  derivable Σ (j_tm Γ (term (whisk [Some ([R; U], f); Some ([V; S], g)] None (map_cel [A; B] X m)))
    (maps [R; U; V; S] X)).
Proof.
  intros A_typed B_typed X_typed R_typed U_typed V_typed S_typed f_typed g_typed m_typed.
  rewrite double_whisk_formula.
  eapply derive; [apply r_tm; reflexivity|].
  constructor; [apply double_whisk_source_formed|]. constructor.
  - eapply derive; [apply r_side, double_whisk_coherent|constructor].
  - constructor; [|constructor].
    apply substitution_iff. split.
    + exact (type_context Σ _ _ (double_whisk_source_formed Σ)).
    + unfold double_whisk_source_ctx. cbn [app repeat].
      rewrite !arguments_ext_iff, arguments_empty_iff.
      repeat split; try assumption. exact (term_context Σ Γ A star A_typed).
Qed.

(* Typing of the multimap used to form the product square. *)

Theorem product_square_multimap_typed Σ Γ A B X m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  let evA := gen (res_sg false I_ A) 1 in
  let evB := gen (res_sg true I_ B) 1 in
  let mm := whisk [Some ([resid false I_ A; I_], evA); Some ([I_; resid true I_ B], evB)] None
    (map_cel [A; B] X m) in
  derivable Σ (j_tm Γ (term mm) (ty_of (hom_of mm))).
Proof.
  intros checked A_typed B_typed X_typed m_typed. cbn zeta.
  pose proof (term_context Σ Γ A star A_typed) as Γ_formed.
  destruct (free_arrow_typed Σ Γ Γ_formed) as (I_typed & _).
  apply double_binary_whisk_typed; try assumption.
  - now apply residual_object_typed.
  - now apply residual_object_typed.
  - exact (residual_generator_typed Σ Γ false I_ A checked I_typed A_typed).
  - exact (residual_generator_typed Σ Γ true I_ B checked I_typed B_typed).
Qed.

(* Typing of the product square at the two free arrows. *)

Lemma product_square_first_reindex R S X m :
  at_arrow (the_I 1) (map_cel [R; I_; I_; S] X m) =
  at_arrow (the_I 1) (Cel (arr_hom [R] [I_; S] X []) m).
Proof. reflexivity. Qed.

Lemma product_square_first_hom R S X m :
  let c := Cel (arr_hom [R] [I_; S] X []) m in
  hom_of (at_arrow (the_I 1) c) =
  arr_hom [R] [S] X [(term (at_end (the_I 1) false c), term (at_end (the_I 1) true c))].
Proof.
  cbn zeta. rewrite at_arrow_hom.
  set (p := term (at_end (the_I 1) false _)).
  set (q := term (at_end (the_I 1) true _)).
  change (with_face (set_gap 1 (end_hom (the_I 1) false (arr_hom [R] [I_; S] X []))) To p q =
    arr_hom [R] [S] X [(p, q)]).
  pose proof (arrow_endpoint_map_shape [R] [I_; S] X false) as end_shape.
  change (end_hom (the_I 1) false (arr_hom [R] [I_; S] X []) = Hom (Some ([R; I_; S], X)) 0 []) in end_shape.
  now rewrite end_shape.
Qed.

Local Lemma product_arrow_formed_and_typed Σ Γ Xs Ys X bs m :
  definitions_ok Σ -> derivable Σ (j_ty Γ (ty_of (arr_hom Xs Ys X bs))) ->
  derivable Σ (j_tm Γ m (ty_of (arr_hom Xs Ys X bs))) ->
  let c := at_arrow (the_I (length Xs)) (Cel (arr_hom Xs Ys X bs) m) in
  derivable Σ (j_ty Γ (ty_of (hom_of c))) /\ derivable Σ (j_tm Γ (term c) (ty_of (hom_of c))).
Proof.
  intros checked formed typed. cbn zeta. split.
  - rewrite at_arrow_hom.
    apply arrow_tensor_formation; [exact checked|exact formed| |].
    + exact (Logic.proj2 (arrow_at_end_typed Σ Γ Xs Ys X bs m false checked formed typed)).
    + exact (Logic.proj2 (arrow_at_end_typed Σ Γ Xs Ys X bs m true checked formed typed)).
  - now apply arrow_at_arrow_typed.
Qed.

Theorem product_square_formed_and_typed Σ Γ A B X m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  let q := square A B X m in
  derivable Σ (j_ty Γ (ty_of (hom_of q))) /\ derivable Σ (j_tm Γ (term q) (ty_of (hom_of q))).
Proof.
  intros checked A_typed B_typed X_typed m_typed. cbn zeta.
  pose proof (product_square_multimap_typed Σ Γ A B X m checked A_typed B_typed X_typed m_typed) as mm_typed.
  cbn zeta in mm_typed.
  unfold square.
  set (R := resid false I_ A) in *.
  set (S := resid true I_ B) in *.
  set (mm := whisk [Some ([R; I_], gen (res_sg false I_ A) 1);
    Some ([I_; S], gen (res_sg true I_ B) 1)] None (map_cel [A; B] X m)) in *.
  assert (formed : derivable Σ (j_ty Γ (ty_of (arr_hom [R] [I_; S] X [])))).
  { apply maps_formation_iff.
    pose proof (term_context Σ Γ A star A_typed) as ctx.
    destruct (ArrowIntervalFormation.free_arrow_typed Σ Γ ctx) as (I_typed & _).
    split; [exact ctx|]. split; [exact X_typed|].
    unfold R, S. repeat constructor; try exact I_typed; now apply residual_object_typed. }
  change mm with (map_cel [R; I_; I_; S] X (term mm)) at 1 2 3.
  rewrite product_square_first_reindex.
  destruct (product_arrow_formed_and_typed Σ Γ [R] [I_; S] X [] (term mm)
    checked formed mm_typed) as (first_formed & first_typed).
  cbn zeta in first_formed, first_typed.
  set (first := at_arrow (the_I 1) (Cel (arr_hom [R] [I_; S] X []) (term mm))) in *.
  change (derivable Σ (j_ty Γ (ty_of (hom_of first)))) in first_formed.
  change (derivable Σ (j_tm Γ (term first) (ty_of (hom_of first)))) in first_typed.
  pose proof (product_square_first_hom R S X (term mm)) as shape. cbn zeta in shape.
  fold first in shape.
  destruct first as [H t]. cbn [hom_of term] in shape. subst H.
  apply product_arrow_formed_and_typed.
  - exact checked.
  - exact first_formed.
  - exact first_typed.
Qed.
