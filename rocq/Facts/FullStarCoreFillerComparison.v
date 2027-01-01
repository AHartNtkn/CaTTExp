(* Move the projected filler comparison along the Core projection of its source (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DirectedArrowEquality FibrationUnaryWhiskering PostcompositionSubstitution RenamingSyntax SourceSubstitution FullStarCoreBoundaries FullStarCoreFillerBaseTyping ProductProjectionTyping Presupposition PullbackSquarePastingLaws SelfPullSupportingCoherences SubstitutionJudgment
  LaxCommaProjectionTransport LiftArrowTransformEquations PullbackLiftTotalArrow UnaryWhiskeringEquations.
Import ListNotations.


Local Definition core_filler_chain s W C A B u l x y z r swap start unwrap wrap kappa :=
  let chain := directed_arrow_equality_chain Cocart s W C A B in
  let span := LaxCommaProjectionTransport.chain Cocart s W C A B in
  let bridge := span u y z unwrap wrap in
  let pasted := chain l y z (chain l x y swap start) bridge in
  chain l z r pasted (directed_arrow_equality_reverse Cocart s W C A B r z kappa).

Local Lemma core_filler_chain_typed Σ Γ s W C A B u l x y z r swap start unwrap wrap kappa :
  let T := arrv Cocart s W C A B in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ A (mapT W C)) -> derivable Σ (j_tm Γ B (mapT W C)) ->
  derivable Σ (j_tm Γ u T) -> derivable Σ (j_tm Γ l T) -> derivable Σ (j_tm Γ x T) ->
  derivable Σ (j_tm Γ y T) -> derivable Σ (j_tm Γ z T) -> derivable Σ (j_tm Γ r T) ->
  derivable Σ (j_tm Γ swap (eqT T l x)) -> derivable Σ (j_tm Γ start (eqT T x y)) ->
  derivable Σ (j_tm Γ unwrap (eqT T u y)) -> derivable Σ (j_tm Γ wrap (eqT T u z)) ->
  derivable Σ (j_tm Γ kappa (eqT T r z)) ->
  derivable Σ (j_tm Γ (core_filler_chain s W C A B u l x y z r swap start unwrap wrap kappa) (eqT T l r)).
Proof.
  intros T checked Wt Ct At Bt ut lt xt yt zt rt st bt ot nt kt.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ Cocart s W C A B u y z unwrap wrap
    Wt Ct At Bt ut yt zt ot nt) as bridge.
  pose proof (directed_arrow_equality_chain_typed Σ Γ Cocart s W C A B l x y swap start
    checked Wt Ct At Bt lt xt yt st bt) as first.
  pose proof (directed_arrow_equality_chain_typed Σ Γ Cocart s W C A B l y z _ _
    checked Wt Ct At Bt lt yt zt first bridge) as pasted.
  pose proof (directed_arrow_refl_typed Σ Γ Cocart s W C A B r checked rt) as rr.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ Cocart s W C A B r z r _ _
    Wt Ct At Bt rt zt rt kt rr) as reverse.
  exact (directed_arrow_equality_chain_typed Σ Γ Cocart s W C A B l z r _ _
    checked Wt Ct At Bt lt zt rt pasted reverse).
Qed.

Definition full_star_core_filler_comparison s W H X C h a b p q qH oa ob oh d od r kappa :=
  let aC := thenm H X C a p in let bC := thenm H X C b p in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let A := thenm W X C ha p in let B := thenm W X C hb p in
  let oldA := thenm W H C h aC in let oldB := thenm W H C h bC in
  let g := full_star_core_arrow s H C aC bC qH oa ob in
  let based_g := core_unary_based s H C aC bC g qH oa in
  let dC := post_lift_cell Cocart s H X C a b d p in
  let ot := full_star_core_anchor W H C X h a p q qH oa oh in
  let l := assoc3 W H X C h a p in let t := assoc3 W H X C h b p in
  let pre := pre_lift_cell Cocart s W H C h aC bC in
  let move := PullbackLiftTotalArrow.move_lift_leg Cocart s W C oldA oldB A B l t in
  let left := post_lift_cell Cocart s W X C ha hb (pre_lift_cell Cocart s W H X h a b d) p in
  let projected := move (pre dC) in
  let restricted_based := move (pre based_g) in
  let restricted := move (pre g) in
  let proposed := core_unary_based s W C A B restricted q ot in
  let right := post_lift_cell Cocart s W X C ha hb r p in
  let interchange := lift_arrow_whiskering_interchange Cocart s W H X C h a b d p in
  let prefix_eq := pre_lift_arrow_equation Cocart s W H C h aC bC in
  let move_eq := lift_transport_arrow_equation Cocart s W C oldA oldB A B l t in
  let chosen := move_eq (pre dC) (pre based_g) (prefix_eq dC based_g od) in
  let input_based := core_unary_based_comparison s H C aC bC g qH oa in
  let remove_based := move_eq (pre g) (pre based_g) (prefix_eq g based_g input_based) in
  let put_based := core_unary_based_comparison s W C A B restricted q ot in
  core_filler_chain s W C A B restricted left projected restricted_based proposed right
    interchange chosen remove_based put_based kappa.

Local Strategy 1 [pre_lift_cell post_lift_cell core_unary_based full_star_core_anchor].
Theorem full_star_core_filler_comparison_typed Σ Γ s W H X C h a b p q qH oa ob oh d od r kappa :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ h (mapT W H)) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  derivable Σ (j_tm Γ p (mapT X C)) ->
  derivable Σ (j_tm Γ q (mapT W C)) -> derivable Σ (j_tm Γ qH (mapT H C)) ->
  let aC := thenm H X C a p in let bC := thenm H X C b p in
  derivable Σ (j_tm Γ oa (eqm H C aC qH)) ->
  derivable Σ (j_tm Γ ob (eqm H C bC qH)) ->
  derivable Σ (j_tm Γ oh (eqm W C (thenm W H C h qH) q)) ->
  derivable Σ (j_tm Γ d (arrv Cocart s H X a b)) ->
  let g := full_star_core_arrow s H C aC bC qH oa ob in
  let based_g := core_unary_based s H C aC bC g qH oa in
  let dC := post_lift_cell Cocart s H X C a b d p in
  derivable Σ (j_tm Γ od (eqT (arrv Cocart s H C aC bC) dC based_g)) ->
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  derivable Σ (j_tm Γ r (arrv Cocart s W X ha hb)) ->
  let A := thenm W X C ha p in let B := thenm W X C hb p in
  let T := arrv Cocart s W C A B in
  let u := full_star_core_arrow_restricted s W H C X h a b p g in
  let o := full_star_core_anchor W H C X h a p q qH oa oh in
  let right := post_lift_cell Cocart s W X C ha hb r p in
  let proposed := core_unary_based s W C A B u q o in
  derivable Σ (j_tm Γ kappa (eqT T right proposed)) ->
  let left := post_lift_cell Cocart s W X C ha hb (pre_lift_cell Cocart s W H X h a b d) p in
  derivable Σ (j_tm Γ (full_star_core_filler_comparison s W H X C h a b p q qH oa ob oh d od r kappa)
    (eqT T left right)).
Proof.
  intros checked Wt Ht Xt Ct ht atype bt pt qt qHt aC bC oat obt oht dt g based_g dC odt ha hb rt
    A B T u o right proposed kt left.
  assert (aCt : derivable Σ (j_tm Γ aC (mapT H C))) by now apply thenm_typed.
  assert (bCt : derivable Σ (j_tm Γ bC (mapT H C))) by now apply thenm_typed.
  assert (hat : derivable Σ (j_tm Γ ha (mapT W X))) by now apply thenm_typed.
  assert (hbt : derivable Σ (j_tm Γ hb (mapT W X))) by now apply thenm_typed.
  assert (At : derivable Σ (j_tm Γ A (mapT W C))) by now apply thenm_typed.
  assert (Bt : derivable Σ (j_tm Γ B (mapT W C))) by now apply thenm_typed.
  pose proof (full_star_core_arrow_typed Σ Γ s H C aC bC qH oa ob Ht Ct aCt bCt qHt oat obt) as gt.
  pose proof (core_unary_based_typed Σ Γ s H C aC bC g qH oa Ht Ct aCt bCt gt qHt oat) as based_gt.
  pose proof (post_lift_cell_typed Σ Γ Cocart s H X C a b d p checked Ht Xt Ct atype bt dt pt) as dCt.
  pose proof (pre_lift_cell_typed Σ Γ Cocart s W H X h a b d checked Wt Ht Xt ht atype bt dt) as prefix_d.
  pose proof (post_lift_cell_typed Σ Γ Cocart s W X C ha hb _ p checked Wt Xt Ct hat hbt prefix_d pt) as leftt.
  pose proof (post_lift_cell_typed Σ Γ Cocart s W X C ha hb r p checked Wt Xt Ct hat hbt rt pt) as rightt.
  pose proof (full_star_core_arrow_restricted_typed Σ Γ s W H C X h a b p g
    checked Wt Ht Ct Xt ht atype bt pt gt) as ut.
  pose proof (full_star_core_anchor_typed Σ Γ W H C X h a p q qH oa oh
    Wt Ht Ct Xt ht atype pt qt qHt oat oht) as ot.
  pose proof (core_unary_based_typed Σ Γ s W C A B u q o Wt Ct At Bt ut qt ot) as proposedt.
  pose proof (core_unary_based_comparison_typed Σ Γ s H C aC bC g qH oa Ht Ct aCt bCt gt qHt oat) as unbase.
  pose proof (core_unary_based_comparison_typed Σ Γ s W C A B u q o Wt Ct At Bt ut qt ot) as rebase.
  pose proof (pre_lift_arrow_equation_typed Σ Γ Cocart s W H C h aC bC dC based_g od
    Wt Ht Ct ht aCt bCt dCt based_gt odt) as restricted_d.
  pose proof (pre_lift_arrow_equation_typed Σ Γ Cocart s W H C h aC bC g based_g _
    Wt Ht Ct ht aCt bCt gt based_gt unbase) as restricted_g.
  pose proof (lift_arrow_whiskering_interchange_typed Σ Γ Cocart s W H X C h a b d p
    Wt Ht Xt Ct ht atype bt dt pt) as swap.
  rewrite lift_arrow_whiskering_interchange_shape in swap.
  set (oldA := thenm W H C h aC). set (oldB := thenm W H C h bC).
  assert (oldAt : derivable Σ (j_tm Γ oldA (mapT W C))) by now apply thenm_typed.
  assert (oldBt : derivable Σ (j_tm Γ oldB (mapT W C))) by now apply thenm_typed.
  pose proof (assoc3_typed Σ Γ W H X C h a p Wt Ht Xt Ct ht atype pt) as la.
  pose proof (assoc3_typed Σ Γ W H X C h b p Wt Ht Xt Ct ht bt pt) as lb.
  pose proof (lift_transport_arrow_equation_typed Σ Γ Cocart s W C oldA oldB A B _ _ _ _ _
    checked Wt Ct oldAt oldBt At Bt la lb restricted_d) as moved_d.
  pose proof (lift_transport_arrow_equation_typed Σ Γ Cocart s W C oldA oldB A B _ _ _ _ _
    checked Wt Ct oldAt oldBt At Bt la lb restricted_g) as moved_g.
  (* Read the endpoints of these typed equations, then apply the two chains
     and the common-source span used by full_star_core_filler_comparison. *)
  set (prefix := pre_lift_cell Cocart s W H C h aC bC).
  set (move := PullbackLiftTotalArrow.move_lift_leg Cocart s W C oldA oldB A B
    (assoc3 W H X C h a p) (assoc3 W H X C h b p)).
  pose proof (pre_lift_cell_typed Σ Γ Cocart s W H C h aC bC dC checked Wt Ht Ct ht aCt bCt dCt) as dCp.
  pose proof (pre_lift_cell_typed Σ Γ Cocart s W H C h aC bC based_g checked Wt Ht Ct ht aCt bCt based_gt) as gp.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ Cocart s W C oldA oldB A B _ _ _
    Wt Ct oldAt oldBt At Bt la lb dCp) as projectedt.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ Cocart s W C oldA oldB A B _ _ _
    Wt Ct oldAt oldBt At Bt la lb gp) as restricted_basedt.
  cbv beta zeta in swap.
  lazymatch type of swap with derivable _ (j_tm _ ?path _) =>
    change (derivable Σ (j_tm Γ path (eqT T left (move (prefix dC))))) in swap
  end.
  unfold full_star_core_filler_comparison. cbv zeta.
  fold aC bC ha hb A B oldA oldB g based_g dC o prefix move left right.
  change (move (prefix g)) with u.
  fold proposed.
  exact (core_filler_chain_typed Σ Γ s W C A B u left (move (prefix dC)) (move (prefix based_g))
    proposed right _ _ _ _ kappa checked Wt Ct At Bt ut leftt projectedt restricted_basedt
    proposedt rightt swap moved_d moved_g rebase kt).
Qed.

Local Definition core_equality_based_parameters s :=
  let A := mapT (var 0) (var 1) in
  let T := arrv Cocart s (var 0) (var 1) (var 2) (var 3) in
  [star; star; A; A; T; T; eqT T (var 4) (var 5); A;
   eqm (var 0) (var 1) (var 2) (var 7)].

Lemma core_equality_based_typed Σ Γ s W C a b d r w q o :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ a (mapT W C)) -> derivable Σ (j_tm Γ b (mapT W C)) ->
  let T := arrv Cocart s W C a b in
  derivable Σ (j_tm Γ d T) -> derivable Σ (j_tm Γ r T) ->
  derivable Σ (j_tm Γ w (eqT T d r)) ->
  derivable Σ (j_tm Γ q (mapT W C)) ->
  derivable Σ (j_tm Γ o (eqm W C a q)) ->
  derivable Σ (j_tm Γ (based (view (eqT T d r)) w q o) (eqT T d r)).
Proof.
  intros Wt Ct atype bt T dt rt wt qt ot.
  let D := constr:(tel_ctx (core_equality_based_parameters s)) in
  let E := constr:(eqT (arrv Cocart s (var 8) (var 7) (var 6) (var 5)) (var 4) (var 3)) in
  let args := constr:([o;q;w;r;d;b;a;C;W]) in
  change (derivable Σ (j_tm Γ (coh D E args) (E[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 35 32).
  - destruct s; vm_compute; reflexivity.
  - destruct s; vm_compute; reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Local Lemma equality_followed_hom s W X C p a b u v :
  let A := thenm W X C a p in let B := thenm W X C b p in
  let post := fun r => post_lift_cell Cocart s W X C a b r p in
  hom_of (followed (eqT (arrv Cocart s W X a b) u v) C p) =
  view (wk_ty 1 (eqT (arrv Cocart s W C A B) (post u) (post v))).
Proof. destruct s; reflexivity. Qed.

Lemma core_equality_annotation_scope s W X C p a b u v w q o :
  let source := eqT (arrv Cocart s W X a b) u v in
  over_ctx 1 (based (hom_of (followed source C p)) (wk 1 w) (wk 1 q) (wk 1 o)).
Proof.
  intros source.
  exists (based
    (view (eqT (arrv Cocart s W C (thenm W X C a p) (thenm W X C b p))
      (post_lift_cell Cocart s W X C a b u p)
      (post_lift_cell Cocart s W X C a b v p))) w q o).
  unfold source.
  rewrite (equality_followed_hom s W X C p a b u v).
  generalize (eqT (arrv Cocart s W C (thenm W X C a p) (thenm W X C b p))
      (post_lift_cell Cocart s W X C a b u p)
      (post_lift_cell Cocart s W X C a b v p)).
  intro T. rewrite !wk_as_sub, based_substitution.
  unfold wk_ty. rewrite ren_ty_as_sub, ConeSubstitution.view_substitution.
  reflexivity.
Qed.
