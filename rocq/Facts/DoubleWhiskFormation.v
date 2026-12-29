(* Typing for the coherence that plugs maps into both slots of a binary map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  Presupposition ResidualFormation SubstitutionJudgment TypedRenaming.
Import ListNotations.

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
