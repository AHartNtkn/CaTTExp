(* Projections to Core(Z) of the directed arrow and the filler source (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import Def19FamilyBoundaryShape FibrationPremiseTyping FullStarArrowValue FullStarCoreProduct FullStarCoreProductTyping
  ConeSubstitution FullStarValueSubstitution LastCommaCovariance SourceSubstitution TransportFamilyRestriction CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.

(* The common projection identifies the two displayed endpoint maps. *)
Local Definition full_star_core_arrow_parameters :=
  [star; star; mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
   eqm (var 0) (var 1) (var 2) (var 4); eqm (var 0) (var 1) (var 3) (var 4)].

Definition full_star_core_arrow (s : side) (W C a b q oa ob : tm) :=
  gencoh full_star_core_arrow_parameters
    (arrv Cocart s (var 0) (var 1) (var 2) (var 3)) [W;C;a;b;q;oa;ob].

(* The Core comparison is anchored at the actual source projection. *)
Definition full_star_core_arrow_over C X p s (H : nat -> tm) :=
  let W := H 0 in let a := H 2 in let b := H 4 in
  let A := arrv Cocart s W X a b in
  let projected := full_star_core_arrow s W C (thenm W X C a p) (thenm W X C b p)
    (H 1) (H 3) (H 5) in
  based (hom_of (followed A C p)) (wk 1 projected) (wk 1 (H 1)) (wk 1 (H 3)).

Local Definition full_star_core_filler_map C X p v s G :=
  let H := gen (full_star_core_arrows C X p (Fam v s G)) in
  full_star_core_leg C (H 0) (H 1) 0 (full_star_core_carrier C).

(* Precompose the displayed Core arrow with h and use the associators to read
   it over the projected endpoints of the r entry. *)
Definition full_star_core_arrow_restricted s W H C X h a b p g :=
  let a' := thenm H X C a p in let b' := thenm H X C b p in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  move_unary_arrow (gap_at s) W C (thenm W H C h a') (thenm W H C h b')
    (thenm W X C ha p) (thenm W X C hb p)
    (assoc3 W H X C h a p) (assoc3 W H X C h b p)
    (term (pre W h (celv Cocart s H C a' b' g))).

Local Definition core_anchor_parameters :=
  [star;star;star;star; mapT (var 0) (var 1); mapT (var 1) (var 2); mapT (var 2) (var 3);
   mapT (var 1) (var 3); mapT (var 0) (var 3);
   eqm (var 1) (var 3) (thenm (var 1) (var 2) (var 3) (var 5) (var 6)) (var 7);
   eqm (var 0) (var 3) (thenm (var 0) (var 1) (var 3) (var 4) (var 7)) (var 8)].

Definition full_star_core_anchor W H C X h a p q qH oa oh :=
  gencoh core_anchor_parameters
    (eqm (var 0) (var 3)
      (thenm (var 0) (var 2) (var 3) (thenm (var 0) (var 1) (var 2) (var 4) (var 5)) (var 6)) (var 8))
    [W;H;X;C;h;a;p;qH;q;oa;oh].

Definition full_star_core_filler_prefix C X p v s G :=
  let H := gen (wk_sg 4 (full_star_core_arrows C X p (Fam v s G))) in
  let C' := wk 4 C in let X' := wk 4 X in let p' := wk 4 p in
  let W := var 3 in let q := var 2 in let h := var 1 in let oh := var 0 in
  let a := H 2 in let b := H 4 in
  let ha := thenm W (H 0) X' h a in let hb := thenm W (H 0) X' h b in
  let A := arrv Cocart s W X' ha hb in
  let base_arrow := full_star_core_arrow s (H 0) C' (thenm (H 0) X' C' a p')
    (thenm (H 0) X' C' b p') (H 1) (H 3) (H 5) in
  let restricted := full_star_core_arrow_restricted s W (H 0) C' X' h a b p' base_arrow in
  let anchor := full_star_core_anchor W (H 0) C' X' h a p' q (H 1) (H 3) oh in
  let projected := followed A C' p' in
  let over_h := based (hom_of projected) (wk 1 restricted) (wk 1 q) (wk 1 anchor) in
  field (eqT (ty_of (hom_of projected)) (term projected) over_h) [Some 1] ::
    field A [Some 1] :: full_star_core_filler_map C X p v s G.

Definition full_star_core_classifier_value (H : nat -> tm) X F :=
  let '(a,b) := match family_sign F with Some (Cart,_) => (H 2,H 4) | _ => (H 4,H 2) end in
  full_star_arrow_value F X (H 0) a b (H 6) (H 7).

Definition full_star_core_fillers C X p v s G : sg :=
  Sg Last (let H := gen (wk_sg 6 (full_star_core_arrows C X p (Fam v s G))) in
  let X' := wk 6 X in let F' := wk_fam 6 (Fam v s G) in
  let W := var 5 in let h := var 3 in let r := var 1 in
  let a := H 2 in let b := H 4 in
  let ha := thenm W (H 0) X' h a in let hb := thenm W (H 0) X' h b in
  let '(target,source,new_target,new_source) :=
    match v with Cart => (a,b,ha,hb) | Cocart => (b,a,hb,ha) end in
  let '(g,c) := full_star_core_classifier_value H X' F' in
  let restricted := restricted_family_map F' W (H 0) X' h target source (Pair star star g c) in
  let transported := transport 1 F' (view (arrv Cocart s W X' ha hb)) r in
  (* All six preceding rows are needed to display the pullback source. *)
  let K := filler_boundary_entry v s (map (wk 6) G) W X' new_target new_source restricted transported in
  let K := match K with star_cell k A B _ bs => star_cell k A B (Some 6) bs | _ => K end in
  K :: full_star_core_filler_prefix C X p v s G).

Theorem full_star_core_arrow_typed Σ Γ s W C a b q oa ob :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ a (mapT W C)) -> derivable Σ (j_tm Γ b (mapT W C)) ->
  derivable Σ (j_tm Γ q (mapT W C)) ->
  derivable Σ (j_tm Γ oa (eqm W C a q)) -> derivable Σ (j_tm Γ ob (eqm W C b q)) ->
  derivable Σ (j_tm Γ (full_star_core_arrow s W C a b q oa ob) (arrv Cocart s W C a b)).
Proof.
  intros W_type C_type a_type b_type q_type oa_type ob_type.
  let D := constr:(tel_ctx full_star_core_arrow_parameters) in
  let T := constr:(arrv Cocart s (var 6) (var 5) (var 4) (var 3)) in
  let args := constr:([ob;oa;q;b;a;C;W]) in
  change (derivable Σ (j_tm Γ (coh D T args) (T[^args]))).
  apply reflexivity_apply_coherence.
  - change Σ with ([] ++ Σ). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 25 [] _ empty). destruct s; vm_compute; reflexivity.
  - apply (coherent_b_sound 25). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split.
    + change Σ with ([] ++ Σ). apply derivable_registry_extension.
      assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
      apply (run_sound [] 25 [] _ empty). vm_compute. reflexivity.
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition unary_based_parameters s :=
  let A := mapT (var 0) (var 1) in
  [star; star; A; A; arrv Cocart s (var 0) (var 1) (var 2) (var 3);
   A; eqm (var 0) (var 1) (var 2) (var 5)].

Definition core_unary_based s W C a b w q o :=
  based (view (arrv Cocart s W C a b)) w q o.

Definition core_unary_based_comparison s W C a b w q o :=
  let T := arrv Cocart s (var 0) (var 1) (var 2) (var 3) in
  gencoh (unary_based_parameters s)
    (eqT T (var 4) (core_unary_based s (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)))
    [W;C;a;b;w;q;o].

Theorem core_unary_based_typed Σ Γ s W C a b w q o :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ a (mapT W C)) -> derivable Σ (j_tm Γ b (mapT W C)) ->
  derivable Σ (j_tm Γ w (arrv Cocart s W C a b)) ->
  derivable Σ (j_tm Γ q (mapT W C)) -> derivable Σ (j_tm Γ o (eqm W C a q)) ->
  derivable Σ (j_tm Γ (core_unary_based s W C a b w q o) (arrv Cocart s W C a b)).
Proof.
  intros W_type C_type a_type b_type w_type q_type o_type.
  (* The based coherence keeps the arrow and contracts the source anchor. *)
  let D := constr:(tel_ctx (unary_based_parameters s)) in
  let T := constr:(arrv Cocart s (var 6) (var 5) (var 4) (var 3)) in
  let args := constr:([o;q;w;b;a;C;W]) in
  change (derivable Σ (j_tm Γ (coh D T args) (T[^args]))).
  apply reflexivity_apply_coherence.
  - change Σ with ([] ++ Σ). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 25 [] _ empty). destruct s; vm_compute; reflexivity.
  - apply (coherent_b_sound 25). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split.
    + change Σ with ([] ++ Σ). apply derivable_registry_extension.
      assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
      apply (run_sound [] 25 [] _ empty). destruct s; vm_compute; reflexivity.
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Definition full_star_core_chosen_arrow es i : option (list entry) :=
  match proj_of es i, el_of es i with
  | Some (p,C), Some (Fam v s G) =>
      let X := var i in let F := Fam v s G in
      let P := full_star_core_arrows C X p F in let H := gen P in
      let A := arrv Cocart s (H 0) X (H 2) (H 4) in
      let prefix := over (full_star_core_arrow_over C X p s H) :: record es (field A []) :: es in
      let '(w,c) := full_star_core_classifier_value H X F in
      let source := hd None (map (shortest prefix) (inputs (view (pT (cell_transport prefix))))) in
      Some (over_cell (wk 2 w) (wk 2 c) [] source :: prefix)
  | _, _ => None
  end.

Theorem core_unary_based_comparison_typed Σ Γ s W C a b w q o :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ a (mapT W C)) -> derivable Σ (j_tm Γ b (mapT W C)) ->
  derivable Σ (j_tm Γ w (arrv Cocart s W C a b)) ->
  derivable Σ (j_tm Γ q (mapT W C)) -> derivable Σ (j_tm Γ o (eqm W C a q)) ->
  derivable Σ (j_tm Γ (core_unary_based_comparison s W C a b w q o)
    (eqT (arrv Cocart s W C a b) w (core_unary_based s W C a b w q o))).
Proof.
  intros W_type C_type a_type b_type w_type q_type o_type.
  let D := constr:(tel_ctx (unary_based_parameters s)) in
  let T := constr:(arrv Cocart s (var 6) (var 5) (var 4) (var 3)) in
  let E := constr:(eqT T (var 2) (core_unary_based s (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))) in
  let args := constr:([o;q;w;b;a;C;W]) in
  change (derivable Σ (j_tm Γ (coh D E args) (E[^args]))).
  apply reflexivity_apply_coherence.
  - change Σ with ([] ++ Σ). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    apply (run_sound [] 35 [] _ empty). destruct s; vm_compute; reflexivity.
  - apply (coherent_b_sound 35). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split.
    + change Σ with ([] ++ Σ). apply derivable_registry_extension.
      assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
      apply (run_sound [] 25 [] _ empty). destruct s; vm_compute; reflexivity.
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma unary_followed_hom s W X C p a b :
  hom_of (followed (arrv Cocart s W X a b) C p) =
  view (arrv Cocart s (wk 1 W) (wk 1 C)
    (thenm (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 a) (wk 1 p))
    (thenm (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 b) (wk 1 p))).
Proof. now destruct s. Qed.

Lemma full_star_core_arrow_over_scope C X p s H :
  over_ctx 1 (full_star_core_arrow_over C X p s H).
Proof.
  unfold full_star_core_arrow_over. cbv zeta.
  rewrite unary_followed_hom.
  let W := constr:(H 0) in let a := constr:(H 2) in let b := constr:(H 4) in
  let aC := constr:(thenm W X C a p) in let bC := constr:(thenm W X C b p) in
  let g := constr:(full_star_core_arrow s W C aC bC (H 1) (H 3) (H 5)) in
  exists (core_unary_based s W C aC bC g (H 1) (H 3)).
  destruct s; reflexivity.
Qed.

Theorem full_star_core_classifier_value_typed Σ Γ C X p v s G :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let F := Fam v s G in let H := gen (full_star_core_arrows C X p F) in
  derivable Σ (j_tm Γ (H 0) star) ->
  let E := fam_total F in let p' := fam_map F in
  let '(a,b) := match v with Cart => (H 2,H 4) | Cocart => (H 4,H 2) end in
  let P := gen (pull_sg E (H 0) X p' b) in let value := full_star_core_classifier_value H X F in
  derivable Σ (j_tm Γ (fst value) (maps [P 0] E)) /\
  derivable Σ (j_tm Γ (snd value)
    (eqm (P 0) X (thenm (P 0) E X (fst value) p') (thenm (P 0) (H 0) X (P 2) a))).
Proof.
  intros checked width X_type family F H H_type E p'.
  pose proof (fibration_part_typed _ _ _ _ _ _ 0 family ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed _ _ _ _ _ _ 1 family ltac:(repeat constructor)) as p_type.
  destruct v; cbn beta iota zeta.
  all: destruct (full_star_core_arrows_base_generators Σ Γ C X p _ s G H_type)
    as (_ & a_type & b_type & _).
  - destruct (full_star_core_arrows_family_generators Σ Γ C X p Cocart s G width H_type)
      as [g_type square].
    exact (full_star_arrow_value_typed Σ Γ F X (H 0) (H 4) (H 2) (H 6) (H 7)
      checked H_type E_type X_type p_type b_type a_type g_type square).
  - destruct (full_star_core_arrows_family_generators Σ Γ C X p Cart s G width H_type)
      as [g_type square].
    exact (full_star_arrow_value_typed Σ Γ F X (H 0) (H 2) (H 4) (H 6) (H 7)
      checked H_type E_type X_type p_type a_type b_type g_type square).
Qed.

Lemma full_star_core_classifier_value_weaken n P X v s G :
  length G = fib_size ->
  let F := Fam v s G in
  let '(w,c) := full_star_core_classifier_value (gen P) X F in
  (wk n w,wk n c) = full_star_core_classifier_value (gen (wk_sg n P)) (wk n X) (wk_fam n F).
Proof.
  intro width. cbv zeta. unfold full_star_core_classifier_value.
  destruct v; cbn beta iota zeta delta [family_sign].
  - pose proof (full_star_arrow_value_substitution (fun i => var (n+i)) Cocart s G
      X (gen P 0) (gen P 4) (gen P 2) (gen P 6) (gen P 7) width) as action.
    cbv zeta in action.
    destruct (full_star_arrow_value (Fam Cocart s G) X (gen P 0)
      (gen P 4) (gen P 2) (gen P 6) (gen P 7)) as [w c].
    rewrite <- !wk_as_sub in action.
    rewrite (LastCommaCovariance.wk_fam_as_sub n (Fam Cocart s G)). exact action.
  - pose proof (full_star_arrow_value_substitution (fun i => var (n+i)) Cart s G
      X (gen P 0) (gen P 2) (gen P 4) (gen P 6) (gen P 7) width) as action.
    cbv zeta in action.
    destruct (full_star_arrow_value (Fam Cart s G) X (gen P 0)
      (gen P 2) (gen P 4) (gen P 6) (gen P 7)) as [w c].
    rewrite <- !wk_as_sub in action.
    rewrite (LastCommaCovariance.wk_fam_as_sub n (Fam Cart s G)). exact action.
Qed.
