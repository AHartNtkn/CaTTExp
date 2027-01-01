From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* Cancel the total correction to the outgoing field and compare the prefix correction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  EqualityTelescopeFormation FibrationUnaryWhiskering LaxCommaProjectionTransport Presupposition
  ResultTypeFormation RunSound SubstitutionJudgment TermFormation PullbackSquarePastingLaws.
From CaTTExp.Derived Require Import ChiOutgoingTransportReturn ChiRestrictionEquation ChiRightConeRebase.
Import ListNotations.
(* Prefer the local comparison definitions when checking the instantiated template. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.

Section Finish.
Context (variance : sign) (side : side) (W X a b c pN pD pF kN kC kF y
  pref_all pref_action pref_point actor raw_right k_change k_action : tm).
Local Abbreviation S a b := (arrv variance side W X a b).
Local Abbreviation compose := (ChiRightConeRebase.prefix_compose variance side W X a b c).
Local Abbreviation cat a b := (directed_arrow_equality_chain variance side W X a b).
Local Abbreviation first := (ChiRestrictionEquation.chi_compose_comparison variance side W X a b c).
Local Abbreviation second := (ChiRightConeRebase.change_outgoing variance side W X a b c).
Local Definition k_return := cat b c kC kN kF
  (directed_arrow_equality_reverse variance side W X b c kN kC k_change) k_action.
Local Definition pairN := compose pN kN.
Local Definition pairD := compose pD kF.
Local Definition raw_pair := compose pF kN.
Local Definition corrected_pair := compose pF kC.
Local Definition final_pair := compose pF kF.
Local Definition moved_by_prefix := compose pD kN.
Local Definition actor_suffix := cat a c pairN moved_by_prefix pairD
  (first pN pD kN pref_action) (second pD kN kF k_action).
Local Definition prefix_check_type := eqT (eqT (S a b) pN pF) pref_all (cat a b pN pD pF pref_action pref_point).
Local Definition raw_check_type := eqT (eqT (S a c) y raw_pair) raw_right
  (cat a c y pairN raw_pair actor (first pN pF kN pref_all)).
Local Definition actual := cat a c y raw_pair final_pair raw_right
  (cat a c raw_pair corrected_pair final_pair (second pF kN kC k_change) (second pF kC kF k_return)).
Local Definition desired := cat a c y pairD final_pair
  (cat a c y pairN pairD actor actor_suffix) (first pD pF kF pref_point).
Definition outgoing_finish_type := eqT (eqT (S a c) y final_pair) actual desired.
End Finish.

Local Definition parameters variance side :=
  let P := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let K := arrv variance side (v 0) (v 1) (v 3) (v 4) in
  let S := arrv variance side (v 0) (v 1) (v 2) (v 4) in
  let compose p k := ChiRightConeRebase.prefix_compose variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v p) (v k) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   P;P;P;K;K;K;S;eqT P (v 5) (v 7);eqT P (v 5) (v 6);eqT P (v 6) (v 7);
   eqT S (v 11) (compose 5 8);eqT S (v 11) (compose 7 8);
   eqT K (v 8) (v 9);eqT K (v 8) (v 10);
   prefix_check_type variance side (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 12) (v 13) (v 14);
   raw_check_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8) (v 11) (v 12) (v 15) (v 16)].
Local Definition template variance side := lower_ty 21
  (outgoing_finish_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18)).
Definition outgoing_finish variance side W X a b c pN pD pF kN kC kF y
  pref_all pref_action pref_point actor raw_right k_change k_action pref_check raw_check :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [raw_check;pref_check;k_action;k_change;raw_right;actor;pref_point;pref_action;pref_all;
     y;kF;kC;kN;pF;pD;pN;c;b;a;X;W].

Local Lemma template_coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 105). destruct variance, side; vm_compute; reflexivity. Qed.

Local Lemma outgoing_formed Sigma Gamma variance side W X a b c pN pD pF kN kC kF y
  pref_action pref_point actor raw_right k_change k_action :
  let P := arrv variance side W X a b in
  let K := arrv variance side W X b c in
  let S := arrv variance side W X a c in
  let compose := ChiRightConeRebase.prefix_compose variance side W X a b c in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma pN P) -> derivable Sigma (j_tm Gamma pD P) -> derivable Sigma (j_tm Gamma pF P) ->
  derivable Sigma (j_tm Gamma kN K) -> derivable Sigma (j_tm Gamma kC K) -> derivable Sigma (j_tm Gamma kF K) ->
  derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_tm Gamma pref_action (eqT P pN pD)) -> derivable Sigma (j_tm Gamma pref_point (eqT P pD pF)) ->
  derivable Sigma (j_tm Gamma actor (eqT S y (compose pN kN))) ->
  derivable Sigma (j_tm Gamma raw_right (eqT S y (compose pF kN))) ->
  derivable Sigma (j_tm Gamma k_change (eqT K kN kC)) -> derivable Sigma (j_tm Gamma k_action (eqT K kN kF)) ->
  derivable Sigma (j_ty Gamma (outgoing_finish_type variance side W X a b c pN pD pF kN kC kF y
    pref_action pref_point actor raw_right k_change k_action)).
Proof.
  intros P K S compose registry W_type X_type a_type b_type c_type pN_type pD_type pF_type kN_type kC_type kF_type
    y_type pref_action_type pref_point_type actor_type raw_right_type k_change_type k_action_type.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X b c kN registry kN_type) as kN_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X b c kN kC kN k_change _
    W_type X_type b_type c_type kN_type kC_type kN_type k_change_type kN_refl) as reverse_change.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X b c kC kN kF _ k_action
    registry W_type X_type b_type c_type kC_type kN_type kF_type reverse_change k_action_type) as return_type.
  pose proof (fun p k k' q H J I Q => ChiRightPrefixTransportTyping.change_outgoing_typed Sigma Gamma variance side
    W X a b c p k k' q W_type X_type a_type b_type c_type H J I Q) as out.
  pose proof (out pF kN kC k_change pF_type kN_type kC_type k_change_type) as out1.
  pose proof (out pF kC kF _ pF_type kC_type kF_type return_type) as out2.
  pose proof (out pD kN kF k_action pD_type kN_type kF_type k_action_type) as out3.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X a b c pN pD kN pref_action
    W_type X_type a_type b_type c_type pN_type pD_type kN_type pref_action_type) as in1.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X a b c pD pF kF pref_point
    W_type X_type a_type b_type c_type pD_type pF_type kF_type pref_point_type) as in2.
  pose proof (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a c) as ends.
  destruct (ends _ _ _ registry out1) as (raw_pair_type & corrected_type).
  destruct (ends _ _ _ registry out2) as (_ & final_type).
  destruct (ends _ _ _ registry in1) as (pairN_type & by_prefix_type).
  destruct (ends _ _ _ registry out3) as (_ & pairD_type).
  pose proof (fun x y z p q H J K P Q => directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c
    x y z p q registry W_type X_type a_type c_type H J K P Q) as cat.
  pose proof (cat _ _ _ _ _ raw_pair_type corrected_type final_type out1 out2) as correction.
  pose proof (cat _ _ _ _ _ y_type raw_pair_type final_type raw_right_type correction) as actual_type.
  pose proof (cat _ _ _ _ _ pairN_type by_prefix_type pairD_type in1 out3) as actors.
  pose proof (cat _ _ _ _ _ y_type pairN_type pairD_type actor_type actors) as acting_type.
  pose proof (cat _ _ _ _ _ y_type pairD_type final_type acting_type in2) as desired_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry actual_type)) actual_type desired_type).
Qed.

Local Lemma outgoing_template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 105 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : template variance side = outgoing_finish_type variance side
    (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9)
    (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply outgoing_formed.
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.

Theorem outgoing_finish_typed Sigma Gamma variance side W X a b c pN pD pF kN kC kF y
  pref_all pref_action pref_point actor raw_right k_change k_action pref_check raw_check :
  let P := arrv variance side W X a b in
  let K := arrv variance side W X b c in
  let S := arrv variance side W X a c in
  let compose := ChiRightConeRebase.prefix_compose variance side W X a b c in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma pN P) -> derivable Sigma (j_tm Gamma pD P) -> derivable Sigma (j_tm Gamma pF P) ->
  derivable Sigma (j_tm Gamma kN K) -> derivable Sigma (j_tm Gamma kC K) -> derivable Sigma (j_tm Gamma kF K) ->
  derivable Sigma (j_tm Gamma y S) -> derivable Sigma (j_tm Gamma pref_all (eqT P pN pF)) ->
  derivable Sigma (j_tm Gamma pref_action (eqT P pN pD)) -> derivable Sigma (j_tm Gamma pref_point (eqT P pD pF)) ->
  derivable Sigma (j_tm Gamma actor (eqT S y (compose pN kN))) ->
  derivable Sigma (j_tm Gamma raw_right (eqT S y (compose pF kN))) ->
  derivable Sigma (j_tm Gamma k_change (eqT K kN kC)) -> derivable Sigma (j_tm Gamma k_action (eqT K kN kF)) ->
  derivable Sigma (j_tm Gamma pref_check
    (prefix_check_type variance side W X a b pN pD pF pref_all pref_action pref_point)) ->
  derivable Sigma (j_tm Gamma raw_check (raw_check_type variance side W X a b c pN pF kN y pref_all actor raw_right)) ->
  derivable Sigma (j_tm Gamma (outgoing_finish variance side W X a b c pN pD pF kN kC kF y
    pref_all pref_action pref_point actor raw_right k_change k_action pref_check raw_check)
    (outgoing_finish_type variance side W X a b c pN pD pF kN kC kF y
      pref_action pref_point actor raw_right k_change k_action)).
Proof.
  intros P K S compose W_type X_type a_type b_type c_type pN_type pD_type pF_type kN_type kC_type kF_type y_type
    pref_all_type pref_action_type pref_point_type actor_type raw_right_type k_change_type k_action_type pref_checked raw_checked.
  set (args := [raw_check;pref_check;k_action;k_change;raw_right;actor;pref_point;pref_action;pref_all;
    y;kF;kC;kN;pF;pD;pN;c;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    outgoing_finish_type variance side W X a b c pN pD pF kN kC kF y pref_action pref_point actor raw_right k_change k_action).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  pose proof (derivable_registry_extension [] Sigma _ (outgoing_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply template_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, parameters.
    destruct variance, side;
      let take H := (apply arguments_ext_iff; split; [|lazymatch goal with |- ?G => exact (H <: G) end]) in
      take raw_checked; take pref_checked; take k_action_type; take k_change_type; take raw_right_type; take actor_type;
      take pref_point_type; take pref_action_type; take pref_all_type; take y_type; take kF_type; take kC_type; take kN_type;
      take pF_type; take pD_type; take pN_type; take c_type; take b_type; take a_type; take X_type; take W_type;
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition append_outgoing_boundary_type variance side W X a b x y z w h p q tail :=
  let D := arrv variance side W X a b in
  let cat := directed_arrow_equality_chain variance side W X a b in
  eqT (eqT D x w) (cat x z w h tail) (cat x y w p (cat y z w q tail)).
Local Definition append_parameters variance side :=
  let D := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);D;D;D;D;
    eqT D (v 4) (v 6);eqT D (v 4) (v 5);eqT D (v 5) (v 6);eqT D (v 6) (v 7);
    eqT (eqT D (v 4) (v 6)) (v 8)
      (directed_arrow_equality_chain variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 9) (v 10))].
Local Definition append_template variance side := lower_ty 13
  (append_outgoing_boundary_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).
Definition append_outgoing_boundary variance side W X a b x y z w h p q tail checked :=
  coh (tel_ctx (append_parameters variance side)) (append_template variance side) [checked;tail;q;p;h;w;z;y;x;b;a;X;W].
Theorem append_outgoing_boundary_typed Sigma Gamma variance side W X a b x y z w h p q tail checked :
  let D := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x D) -> derivable Sigma (j_tm Gamma y D) ->
  derivable Sigma (j_tm Gamma z D) -> derivable Sigma (j_tm Gamma w D) ->
  derivable Sigma (j_tm Gamma h (eqT D x z)) -> derivable Sigma (j_tm Gamma p (eqT D x y)) ->
  derivable Sigma (j_tm Gamma q (eqT D y z)) -> derivable Sigma (j_tm Gamma tail (eqT D z w)) ->
  derivable Sigma (j_tm Gamma checked (eqT (eqT D x z) h
    (directed_arrow_equality_chain variance side W X a b x y z p q))) ->
  derivable Sigma (j_tm Gamma (append_outgoing_boundary variance side W X a b x y z w h p q tail checked)
    (append_outgoing_boundary_type variance side W X a b x y z w h p q tail)).
Proof.
  intros D W_type X_type a_type b_type x_type y_type z_type w_type h_type p_type q_type tail_type checked_type.
  set (args := [checked;tail;q;p;h;w;z;y;x;b;a;X;W]).
  assert (shape : (append_template variance side)[^args] =
    append_outgoing_boundary_type variance side W X a b x y z w h p q tail).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx (append_parameters variance side)) (append_template variance side) args 110 95).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, append_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition outgoing_boundary_solution variance side W X a b y yf yd combined point :=
  glue (view (arrv variance side W X a b)) [y;yf;yd] [(0,1,combined);(2,1,point)] 0 2.
Definition solve_outgoing_boundary_type variance side W X a b y yf yd combined point actor :=
  let D := arrv variance side W X a b in
  eqT (eqT D y yd) actor (outgoing_boundary_solution variance side W X a b y yf yd combined point).
Local Definition solve_parameters variance side :=
  let D := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);D;D;D;
   eqT D (v 4) (v 5);eqT D (v 6) (v 5);eqT D (v 4) (v 6);
   eqT (eqT D (v 4) (v 5)) (v 7)
     (directed_arrow_equality_chain variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 5) (v 9) (v 8))].
Local Definition solve_template variance side := lower_ty 11
  (solve_outgoing_boundary_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)).
Definition solve_outgoing_boundary variance side W X a b y yf yd combined point actor checked :=
  coh (tel_ctx (solve_parameters variance side)) (solve_template variance side)
    [checked;actor;point;combined;yd;yf;y;b;a;X;W].
Theorem solve_outgoing_boundary_typed Sigma Gamma variance side W X a b y yf yd combined point actor checked :
  let D := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma y D) -> derivable Sigma (j_tm Gamma yf D) -> derivable Sigma (j_tm Gamma yd D) ->
  derivable Sigma (j_tm Gamma combined (eqT D y yf)) -> derivable Sigma (j_tm Gamma point (eqT D yd yf)) ->
  derivable Sigma (j_tm Gamma actor (eqT D y yd)) ->
  derivable Sigma (j_tm Gamma checked (eqT (eqT D y yf) combined
    (directed_arrow_equality_chain variance side W X a b y yd yf actor point))) ->
  derivable Sigma (j_tm Gamma (solve_outgoing_boundary variance side W X a b y yf yd combined point actor checked)
    (solve_outgoing_boundary_type variance side W X a b y yf yd combined point actor)).
Proof.
  intros D W_type X_type a_type b_type y_type yf_type yd_type combined_type point_type actor_type checked_type.
  set (args := [checked;actor;point;combined;yd;yf;y;b;a;X;W]).
  assert (shape : (solve_template variance side)[^args] =
    solve_outgoing_boundary_type variance side W X a b y yf yd combined point actor).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx (solve_parameters variance side)) (solve_template variance side) args 105 90).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, solve_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
