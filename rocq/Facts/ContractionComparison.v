(* Choice independence for completed contractions whose prefixes solve their traces. *)
From Stdlib Require Import Relations.Relation_Operators Sorting.Sorted.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionJoining ContractionNames
  ContractionTrace ContractionTraceSolutions.

(* Roots linked by the selected declarations. *)
Definition nonvariable (t : tm) : Prop := forall i, t <> var i.

Inductive contraction_root (cells : list nat) : tm -> tm -> Prop :=
| term_root image root : nonvariable image -> nonvariable root ->
    contraction_root cells image root
| contracted_root image c : nonvariable image -> In c cells ->
    contraction_root cells image (var c)
| surviving_root x : contraction_root cells (var x) (var x).

Local Lemma nonvariable_substitution t f :
  nonvariable t -> nonvariable (sub f t).
Proof.
  intros other y image. destruct (variable_before_substitution f t y image) as (x & -> & _).
  exact (other x eq_refl).
Qed.

Local Lemma variable_or_nonvariable t :
  (exists i, t = var i) \/ nonvariable t.
Proof.
  destruct t; try solve [right; intros label impossible; discriminate].
  left. now exists n.
Qed.

Local Lemma variable_root cells i root :
  contraction_root cells (var i) root -> root = var i.
Proof.
  intros why. remember (var i) as image eqn:at_var in why.
  destruct why as [image root not_variable root_nonvariable|image c not_variable recorded|x].
  - exfalso. exact (not_variable i at_var).
  - exfalso. exact (not_variable i at_var).
  - exact at_var.
Qed.

Local Lemma nonvariable_root_after_substitution cells c f image root :
  nonvariable image -> contraction_root cells image root ->
  contraction_root (c :: cells) (sub f image) root.
Proof.
  intros not_variable why. destruct why as [image root nv root_nonvariable|image k nv recorded|x].
  - apply term_root; [now apply nonvariable_substitution|exact root_nonvariable].
  - apply contracted_root; [now apply nonvariable_substitution|now right].
  - contradiction (not_variable x eq_refl).
Qed.

Local Lemma joined_by_more D cells more A t u :
  List.incl cells more -> joined_in_trace D cells A t u -> joined_in_trace D more A t u.
Proof.
  intros includes joined. induction joined as [x y edge|x|x y link IH|x y z first IHfirst last IHlast].
  - apply rst_step. destruct edge as (c & g & taken & type).
    exists c, g. now split; [apply includes|].
  - apply rst_refl.
  - now apply rst_sym.
  - eapply rst_trans; eassumption.
Qed.

Local Lemma more_roots cells more image root :
  List.incl cells more -> contraction_root cells image root -> contraction_root more image root.
Proof.
  intros includes why. destruct why.
  - now apply term_root.
  - apply contracted_root; [assumption|now apply includes].
  - apply surviving_root.
Qed.

Local Definition all_roots D st cells := forall x, x < length D ->
  exists root, joined_in_trace D cells (tyat D x) (var x) root /\
    contraction_root cells (kappa st x) root.

Local Lemma more_declaration_roots D st cells more :
  List.incl cells more -> all_roots D st cells -> all_roots D st more.
Proof.
  intros includes roots x within. destruct (roots x within) as (root & joined & why).
  exists root. split; [now apply (joined_by_more _ cells)|now apply (more_roots cells)].
Qed.

Local Lemma original_selected_equation D st c y g B l r u :
  now D st c = cell Eq g B l r ->
  (l = u /\ r = var y) \/ (l = var y /\ r = u) ->
  exists h A p q,
    (tyat D c = cell Eq h A p q \/ tyat D c = cell Eq h A q p) /\
    sub (kappa st) p = var y /\ sub (kappa st) q = u.
Proof.
  intros declaration orientation. unfold now in declaration.
  destruct (tyat D c) as [|Xs Z|[|] h A t v] eqn:found; try discriminate.
  change (cell Eq h (sub_ty (kappa st) A) (sub (kappa st) t) (sub (kappa st) v) =
    cell Eq g B l r) in declaration.
  injection declaration as _ _ <- <-.
  destruct orientation as [[first second]|[first second]].
  - exists h, A, v, t. now repeat split; [right|..].
  - exists h, A, t, v. now repeat split; [left|..].
Qed.

Local Lemma selected_equation_endpoint_types Σ D c h A p q :
  derivable Σ (j_ctx D) ->
  (tyat D c = cell Eq h A p q \/ tyat D c = cell Eq h A q p) ->
  (forall i, p = var i -> i < length D /\ tyat D i = A) /\
  (forall j, q = var j -> j < length D /\ tyat D j = A).
Proof.
  intros typed [direct|reverse].
  - exact (original_equality_variable_endpoints Σ D c h A p q typed direct).
  - destruct (original_equality_variable_endpoints Σ D c h A q p typed reverse).
    now split.
Qed.

Local Lemma root_of_selected_endpoint Σ D st cells x c y h A p q :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  all_roots D st cells ->
  x < length D ->
  kappa st x = var y ->
  joined_in_trace D (c :: cells) (tyat D x) (var x) (var y) ->
  (tyat D c = cell Eq h A p q \/ tyat D c = cell Eq h A q p) ->
  sub (kappa st) p = var y ->
  tyat D x = A /\ joined_in_trace D (c :: cells) A (var x) q.
Proof.
  intros typed prefix roots bound image route equation p_value.
  apply variable_before_substitution in p_value as (i & source & i_value).
  destruct (selected_equation_endpoint_types Σ D c h A p q typed equation) as [p_type _].
  destruct (p_type i source) as [i_bound i_type].
  destruct (contraction_preserves_declaration_types Σ D st typed prefix _ _ bound image) as [_ from_x].
  destruct (contraction_preserves_declaration_types Σ D st typed prefix _ _ i_bound i_value) as [_ from_i].
  assert (type_x : tyat D x = A) by congruence.
  destruct (roots i i_bound) as (e & from_p & its_root).
  rewrite i_value in its_root. apply variable_root in its_root as ->.
  rewrite i_type in from_p. rewrite type_x in route. split; [exact type_x|].
  eapply rst_trans; [exact route|].
  eapply rst_trans.
  - apply rst_sym. apply (joined_by_more _ cells); [now apply List.incl_tl, List.incl_refl|exact from_p].
  - rewrite <- source. destruct equation as [direct|reverse].
    + apply rst_step. exists c, h. split; [now left|exact direct].
    + apply rst_sym, rst_step. exists c, h. split; [now left|exact reverse].
Qed.

Local Lemma step_extends_roots Σ D st out next c cells :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  selects_cell D st out next c ->
  all_roots D st cells ->
  all_roots D out (c :: cells).
Proof.
  intros typed prefix selected roots x bound.
  destruct selected as [st c y u g B l r present_c present_y declaration ends absent highest earlier].
  cbn [kappa].
  set (f := fun n => if n =? y then u else if n =? c then refl_at g B u else var n).
  destruct (roots x bound) as (e & joined & why).
  assert (route : joined_in_trace D (c :: cells) (tyat D x) (var x) e).
  { apply (joined_by_more _ cells); [now apply List.incl_tl, List.incl_refl|exact joined]. }
  destruct (variable_or_nonvariable (kappa st x)) as [[n chosen]|other]; [|].
  2: exists e; split; [exact route|now apply nonvariable_root_after_substitution].
  rewrite chosen in why |- *.
  change (exists e, joined_in_trace D (c :: cells) (tyat D x) (var x) e /\
    contraction_root (c :: cells) (f n) e).
  apply variable_root in why as ->.
  unfold f, contraction_update. destruct (Nat.eqb_spec n y) as [->|different_y].
  - destruct (original_selected_equation _ _ _ _ _ _ _ _ _ declaration ends)
      as (h & A & p & q & original & p_value & q_value).
    destruct (root_of_selected_endpoint Σ D st cells x c y h A p q
      typed prefix roots bound chosen route original p_value) as [type_x joined_to_q].
    rewrite type_x.
    destruct (variable_or_nonvariable q) as [[j ->]|not_variable]; [|].
    2: exists q; split; [exact joined_to_q|]; apply term_root;
      [rewrite <- q_value; now apply nonvariable_substitution|exact not_variable].
    destruct (selected_equation_endpoint_types Σ D c h A p (var j) typed original) as [_ q_type].
    destruct (q_type j eq_refl) as [j_bound j_type].
    destruct (roots j j_bound) as (root & from_q & its_root).
    rewrite j_type in from_q. change (kappa st j = u) in q_value. rewrite q_value in its_root.
    exists root. split.
    + eapply rst_trans; [exact joined_to_q|].
      apply (joined_by_more _ cells); [now apply List.incl_tl, List.incl_refl|exact from_q].
    + apply (more_roots cells); [now apply List.incl_tl, List.incl_refl|exact its_root].
  - destruct (Nat.eqb_spec n c) as [->|different_c].
    + exists (var c). split; [exact route|]. apply contracted_root; [|now left].
      intros j impossible. unfold refl_at, refl, over_generic, gencoh in impossible. discriminate.
    + exists (var n). split; [exact route|apply surviving_root].
Qed.

Local Lemma steps_compose D a b c :
  steps D a b -> steps D b c -> steps D a c.
Proof.
  intros first. induction first as [st|st mid end' next later IH]; [trivial|].
  intros rest'. exact (steps_one D st mid c next (IH rest')).
Qed.

Theorem contraction_joining_roots Σ D finish run cells :
  derivable Σ (j_ctx D) ->
  contraction_cells D (State var (seq 0 (length D))) finish run cells ->
  forall x, x < length D ->
    exists root, joined_in_trace D cells (tyat D x) (var x) root /\
      contraction_root cells (kappa finish x) root.
Proof.
  intros typed recorded.
  assert (preserved : forall s t run cells,
    contraction_cells D s t run cells ->
    steps D (State var (seq 0 (length D))) s ->
    forall prefix, all_roots D s prefix -> all_roots D t (prefix ++ cells)).
  { intros s t run' trace recorded'.
    induction recorded' as [st|st middle out next tail c rest selected recorded' IH].
    - intros started prefix roots. now rewrite app_nil_r.
    - intros started prefix roots. change (all_roots D out (prefix ++ ([c] ++ rest))).
      rewrite (app_assoc prefix [c] rest).
      apply IH.
      + eapply steps_compose; [exact started|now eapply steps_one; [exact next|constructor]].
      + apply (more_declaration_roots D middle (c :: prefix) (prefix ++ [c])).
        * intros i [<-|old]; apply in_or_app; [right; now left|now left].
        * exact (step_extends_roots Σ D st middle next c prefix typed started selected roots). }
  apply (preserved _ _ run cells recorded (steps_none D _) []).
  intros x within. exists (var x). split; [apply rst_refl|apply surviving_root].
Qed.

Local Definition variable_images_survive (D : list ty) st :=
  forall x i, x < length D -> kappa st x = var i -> In i (rest st).

Local Lemma present_after_removal c y names x :
  In x names -> x <> c -> x <> y -> In x (without c y names).
Proof.
  intros present not_c not_y. unfold without.
  apply filter_In. split; [exact present|].
  now rewrite (Logic.proj2 (Nat.eqb_neq _ _) not_c), (Logic.proj2 (Nat.eqb_neq _ _) not_y).
Qed.

Local Lemma step_keeps_variable_images Σ D st out :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  step D st out ->
  variable_images_survive D st ->
  variable_images_survive D out.
Proof.
  intros typed prefix next.
  destruct next as [st c y u g B l r cell_present variable_present declaration ends absent highest earlier].
  intros survives x z bound image.
  cbn [kappa] in image. apply variable_before_substitution in image as (n & old & replaced).
  cbn [rest]. specialize (survives x n bound old) as in_old.
  destruct (Nat.eqb_spec n y) as [->|different_y].
  - destruct (original_selected_equation _ _ _ _ _ _ _ _ _ declaration ends)
      as (h & A & p & q & equation & p_value & q_value).
    rewrite replaced in q_value. apply variable_before_substitution in q_value as (j & source & j_value).
    destruct (selected_equation_endpoint_types Σ D c h A p q typed equation) as [_ q_type].
    destruct (q_type j source) as [j_bound _].
    apply present_after_removal.
    + exact (survives j z j_bound j_value).
    + assert (different_c : c <> z).
      { apply (contraction_end_distinct Σ D st c z g B l r typed prefix declaration).
        rewrite replaced in ends. tauto. }
      congruence.
    + specialize (earlier z replaced). lia.
  - destruct (Nat.eqb_spec n c) as [->|different_c].
    + unfold refl_at, refl, over_generic, gencoh in replaced. discriminate.
    + injection replaced as <-. now apply present_after_removal.
Qed.

Theorem contraction_variable_images_survive Σ D st :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  forall x i, x < length D -> kappa st x = var i -> In i (rest st).
Proof.
  intros typed run.
  assert (survival : forall s t, steps D s t ->
    steps D (State var (seq 0 (length D))) s ->
    variable_images_survive D s -> variable_images_survive D t).
  { intros s t chain. induction chain as [s|s middle t first later IH]; [trivial|].
    intros prefix keeps. apply IH.
    - eapply steps_compose; [exact prefix|]. exact (steps_one D s middle middle first (steps_none D middle)).
    - exact (step_keeps_variable_images Σ D s middle typed prefix first keeps). }
  apply (survival _ _ run (steps_none D _)).
  intros x i bound [= <-]. cbn [rest]. apply in_seq. lia.
Qed.

Local Lemma removed_endpoint_has_lower_dimension Σ D st c y g B l r u :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  now D st c = cell Eq g B l r ->
  (l = u /\ r = var y) \/ (l = var y /\ r = u) ->
  contraction_dimension (tyat D y) < contraction_dimension (tyat D c).
Proof.
  intros typed prefix declaration ends.
  destruct (original_selected_equation _ _ _ _ _ _ _ _ _ declaration ends)
    as (h & A & p & q & equation & p_value & _).
  destruct (selected_equation_endpoint_types Σ D c h A p q typed equation) as [p_type _].
  apply variable_before_substitution in p_value as (j & is_p & kappa_j).
  destruct (p_type j is_p) as [within has_type].
  destruct (contraction_preserves_declaration_types Σ D st typed prefix _ _ within kappa_j) as [_ y_type].
  rewrite y_type, has_type. destruct equation as [equation | equation]; rewrite equation; cbn [contraction_dimension]; lia.
Qed.

Local Lemma step_retains_higher_names Σ D st out next c x :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  selects_cell D st out next c ->
  contraction_dimension (tyat D c) < contraction_dimension (tyat D x) ->
  In x (rest st) ->
  In x (rest out).
Proof.
  intros typed prefix selected. destruct selected as [st c y u g B l r _ _ declaration ends].
  intros higher present.
  apply present_after_removal; [exact present| intros ->; lia|].
  intros ->. pose proof (removed_endpoint_has_lower_dimension Σ D st c y g B l r u typed prefix declaration ends).
  lia.
Qed.

Lemma contraction_retains_higher_names Σ D start finish run cells x :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) start ->
  contraction_cells D start finish run cells ->
  Forall (fun c => contraction_dimension (tyat D c) < contraction_dimension (tyat D x)) cells ->
  In x (rest start) ->
  In x (rest finish).
Proof.
  intros typed prefix recorded. induction recorded as [st|st middle out next tail c rest selected recorded IH].
  - auto.
  - intros ranks has_x.
    apply Forall_cons_iff in ranks as [lower rest_lower].
    apply IH; [|exact rest_lower|].
    + eapply steps_compose; [exact prefix|]. exact (steps_one D st middle middle next (steps_none D middle)).
    + exact (step_retains_higher_names Σ D st middle next c x typed prefix selected lower has_x).
Qed.

Corollary remaining_equalities_have_later_high_steps Σ D st out run cells x :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  contraction_cells D st out run cells ->
  contracts D out ->
  In x (rest st) ->
  is_eq (tyat D x) ->
  ~ Forall (fun c => contraction_dimension (tyat D c) < contraction_dimension (tyat D x)) cells.
Proof.
  intros typed prefix suffix [_ exhausted] present equality all_lower.
  apply (exhausted x (contraction_retains_higher_names Σ D st out run cells x
    typed prefix suffix all_lower present)).
  unfold now. destruct (tyat D x) as [|Xs Z|[|] g B l r]; exact equality.
Qed.

(* Cuts by ambient dimension. *)

Theorem contraction_trace_cut D start finish run cells cutoff :
  contraction_cells D start finish run cells ->
  exists middle high low first rest,
    contraction_cells D start middle first high /\
    contraction_cells D middle finish rest low /\
    cells = high ++ low /\
    Forall (fun c => cutoff <= contraction_dimension (tyat D c)) high /\
    Forall (fun c => contraction_dimension (tyat D c) < cutoff) low.
Proof.
  intros recorded.
  induction recorded as [st | st next_state out next tail c cells selected recorded IH].
  - exists st, [], [], (steps_none D st), (steps_none D st).
    repeat split; constructor.
  - destruct (Nat.le_gt_cases cutoff (contraction_dimension (tyat D c))) as [above | below].
    + destruct IH as (middle & high & low & prefix & rest & trace_high & trace_low & order & high_bound & low_bound).
      exists middle, (c :: high), low, (steps_one D st next_state middle next prefix), rest.
      repeat split; try assumption.
      * now constructor.
      * cbn. now rewrite order.
      * now constructor.
    + pose proof (cells_take D st next_state out next tail c cells selected recorded) as whole.
      exists st, [], (c :: cells), (steps_none D st), (steps_one D st next_state out next tail).
      repeat split; try assumption.
      * constructor.
      * constructor.
      * constructor; [exact below|].
        destruct (contraction_trace_descends D st out _ _ whole) as [_ ordered].
        inversion ordered as [|? ? sorted below_head]; subst.
        rewrite Forall_forall in below_head |- *. intros d belongs.
        specialize (below_head d belongs). lia.
Qed.

Local Definition variable_has_declaration_type D A t :=
  forall i, t = var i -> tyat D i = A.

Local Lemma joined_variable_declaration_types Σ D cells A t u :
  derivable Σ (j_ctx D) ->
  joined_in_trace D cells A t u ->
  t = u \/ (variable_has_declaration_type D A t /\ variable_has_declaration_type D A u).
Proof.
  intros typed joined.
  induction joined as [x y edge|x|x y joined IH|x y z left IHL right IHR].
  - destruct edge as (c & g & chosen & declaration).
    destruct (original_equality_variable_endpoints Σ D c g A x y typed declaration) as [first second].
    right. split; intros i value.
    + exact (Logic.proj2 (first i value)).
    + exact (Logic.proj2 (second i value)).
  - now left.
  - destruct IH as [same|[first second]]; [left; congruence|now right].
  - destruct IHL as [same|[first second]]; [now subst y|].
    destruct IHR as [same|[_ third]]; [subst z; right; now split|right; now split].
Qed.

Local Lemma same_declaration_same_solution D f c m :
  tyat D c = tyat D m -> f c = f m ->
  solves_equality D f m -> solves_equality D f c.
Proof.
  intros declaration value solved. unfold solves_equality in *.
  now rewrite declaration, value.
Qed.

(* Compare a live equality at one cut to the roots after its dimension has
   been processed in the other run. *)
Theorem contraction_cut_solves_other_equality Σ D s t finish t_run end_run selected remaining c g B l r :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) s ->
  contraction_cells D (State var (seq 0 (length D))) t t_run selected ->
  contraction_cells D t finish end_run remaining ->
  contracts D finish ->
  Forall (fun d => contraction_dimension (tyat D d) < contraction_dimension (tyat D c)) remaining ->
  In c (rest s) ->
  tyat D c = cell Eq g B l r ->
  (forall d, In d selected ->
    contraction_dimension (tyat D c) < contraction_dimension (tyat D d) ->
    solves_equality D (kappa s) d) ->
  Forall (solves_equality D (kappa t)) selected ->
  solves_equality D (kappa t) c.
Proof.
  intros typed s_run t_trace suffix complete lower present declaration solved_higher own.
  assert (within : c < length D).
  { unfold tyat in declaration. destruct (nth_error D c) eqn:found; [|discriminate].
    apply nth_error_Some. congruence. }
  destruct (contraction_joining_roots Σ D t t_run selected typed t_trace c within) as (root & joined & why).
  assert (fix_c : kappa s c = var c).
  { destruct (contraction_names D s s_run) as [_ tracked].
    exact (Logic.proj1 (tracked c within) present). }
  assert (root_in_s : sub (kappa s) root = var c).
  { rewrite <- fix_c. symmetry.
    change (sub (kappa s) (var c) = sub (kappa s) root).
    eapply trace_joins_solved_endpoints; [exact joined|].
    intros d h p q found type. apply solved_higher; [exact found|].
    rewrite type. cbn [contraction_dimension]. lia. }
  remember (kappa t c) as image eqn:current_image in why.
  destruct why as [image root image_nv root_nv|image m image_nv recorded|m].
  - apply variable_before_substitution in root_in_s as (x & origin & _).
    contradiction (root_nv x origin).
  - assert (type_m : tyat D c = tyat D m).
    { destruct (joined_variable_declaration_types Σ D selected (tyat D c) (var c) (var m) typed joined)
        as [same|[_ at_m]].
      - now injection same as ->.
      - symmetry. exact (at_m m eq_refl). }
    assert (same_image : kappa t c = kappa t m).
    { change (sub (kappa t) (var c) = sub (kappa t) (var m)).
      eapply trace_joins_solved_endpoints; [exact joined|].
      intros d h p q found _. now apply Forall_forall with (x := d) in own. }
    eapply same_declaration_same_solution; [exact type_m|exact same_image|].
    now apply Forall_forall with (x := m) in own.
  - symmetry in current_image.
    destruct (contraction_preserves_declaration_types Σ D t typed t_run c m within current_image)
      as [_ type_m].
    pose proof (contraction_variable_images_survive Σ D t typed t_run c m within current_image) as live.
    assert (equality : is_eq (tyat D m)) by (rewrite type_m, declaration; exact I).
    exfalso. apply (remaining_equalities_have_later_high_steps Σ D t finish end_run remaining m
      typed t_run suffix complete live equality).
    now rewrite type_m.
Qed.

(* Comparing two runs at successive cuts. *)

Local Lemma append_contraction_traces D start middle finish first rest before after :
  contraction_cells D start middle first before ->
  contraction_cells D middle finish rest after ->
  exists full, contraction_cells D start finish full (before ++ after).
Proof.
  intros prefix. induction prefix as [st|st next_state middle next tail c cells selected recorded IH].
  - intros record. now exists rest.
  - intros record. destruct (IH rest record) as (full & trace).
    exists (steps_one D st next_state finish next full). cbn [app]. now constructor.
Qed.

Local Lemma empty_contraction_trace D start finish run :
  contraction_cells D start finish run [] -> start = finish.
Proof.
  intros trace. inversion trace; reflexivity.
Qed.

Local Lemma all_below_zero_is_empty D cells :
  Forall (fun c => contraction_dimension (tyat D c) < 0) cells -> cells = [].
Proof.
  destruct cells as [|c cells]; [reflexivity|].
  intros bounded. apply Forall_cons_iff in bounded as [head _]. lia.
Qed.

Local Lemma extend_cross_solutions Σ D n s t s_next t_next finish
    s_head_run t_head_run t_prefix_run t_tail_run
    s_previous s_head t_previous t_head t_tail :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) s ->
  contraction_cells D s s_next s_head_run s_head ->
  contraction_cells D t t_next t_head_run t_head ->
  contraction_cells D (State var (seq 0 (length D))) t_next t_prefix_run (t_previous ++ t_head) ->
  contraction_cells D t_next finish t_tail_run t_tail ->
  contracts D finish ->
  Forall (fun d => n <= contraction_dimension (tyat D d)) s_head ->
  Forall (fun d => contraction_dimension (tyat D d) < S n) t_head ->
  Forall (fun d => contraction_dimension (tyat D d) < n) t_tail ->
  Forall (solves_equality D (kappa s)) t_previous ->
  Forall (solves_equality D (kappa t)) s_previous ->
  Forall (solves_equality D (kappa t_next)) (t_previous ++ t_head) ->
  Forall (solves_equality D (kappa t_next)) (s_previous ++ s_head).
Proof.
  intros typed s_prefix s_trace t_trace t_prefix tail complete ge_s lt_t lt_tail
    old_s old_t own_t.
  apply Forall_app. split.
  - eapply Forall_impl; [|exact old_t].
    intros d before. exact (equality_solution_survives D t t_next d t_head_run before).
  - destruct (contraction_trace_descends D s s_next s_head_run s_head s_trace) as [available _].
    apply Forall_forall. intros c found.
    destruct (available c found) as [present is_equality].
    pose proof (Logic.proj1 (Forall_forall _ _) ge_s c found) as above.
    destruct (tyat D c) as [|Xs Z|[|] g B l r] eqn:declaration; try contradiction.
    eapply (contraction_cut_solves_other_equality Σ D s t_next finish t_prefix_run
      t_tail_run (t_previous ++ t_head) t_tail c g B l r); try eassumption.
    + cbn beta in above. rewrite declaration in above.
      eapply Forall_impl; [|exact lt_tail].
      intros d low. rewrite declaration. exact (Nat.lt_le_trans _ _ _ low above).
    + intros d where_ higher. apply in_app_or in where_ as [previous | head].
      * exact (Logic.proj1 (Forall_forall _ _) old_s d previous).
      * pose proof (Logic.proj1 (Forall_forall _ _) lt_t d head) as upper.
        cbn beta in above, upper. rewrite declaration in above, higher.
        pose proof (Logic.proj1 (Nat.lt_succ_r (contraction_dimension (tyat D d)) n) upper) as upper_bound.
        exfalso. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ higher (Nat.le_trans _ _ _ upper_bound above))).
Qed.

Section Comparison.
Variable Σ : list opaque.
Variable D : list ty.
Hypothesis typed : derivable Σ (j_ctx D).

Definition own_trace_solutions :=
  forall st run cells,
    contraction_cells D (State var (seq 0 (length D))) st run cells ->
    Forall (solves_equality D (kappa st)) cells.

Local Lemma descending_cross_solutions n s t s_final t_final
    s_prior_run t_prior_run s_pending_run t_pending_run
    s_prior t_prior s_pending t_pending :
  own_trace_solutions ->
  contraction_cells D (State var (seq 0 (length D))) s s_prior_run s_prior ->
  contraction_cells D (State var (seq 0 (length D))) t t_prior_run t_prior ->
  contraction_cells D s s_final s_pending_run s_pending ->
  contraction_cells D t t_final t_pending_run t_pending ->
  contracts D s_final -> contracts D t_final ->
  Forall (fun d => contraction_dimension (tyat D d) < n) s_pending ->
  Forall (fun d => contraction_dimension (tyat D d) < n) t_pending ->
  Forall (solves_equality D (kappa s)) t_prior ->
  Forall (solves_equality D (kappa t)) s_prior ->
  Forall (solves_equality D (kappa s_final)) (t_prior ++ t_pending) /\
  Forall (solves_equality D (kappa t_final)) (s_prior ++ s_pending).
Proof.
  revert s t s_prior_run t_prior_run s_pending_run t_pending_run s_prior t_prior s_pending t_pending.
  induction n as [|n IH]; intros s t s_prev_run t_prev_run s_next_run t_next_run
    s_before t_before s_after t_after own prefix_s prefix_t tail_s tail_t done_s done_t
    bound_s bound_t cross_s cross_t.
  - apply all_below_zero_is_empty in bound_s as ->.
    apply all_below_zero_is_empty in bound_t as ->.
    apply empty_contraction_trace in tail_s as ->.
    apply empty_contraction_trace in tail_t as ->.
    now rewrite !app_nil_r.
  - destruct (contraction_trace_cut D s s_final s_next_run s_after n tail_s)
      as (s_q & s_head & s_rest & s_head_run & s_rest_run & trace_s_head & trace_s_rest &
        order_s & ge_s & lt_s_rest).
    destruct (contraction_trace_cut D t t_final t_next_run t_after n tail_t)
      as (t_q & t_head & t_rest & t_head_run & t_rest_run & trace_t_head & trace_t_rest &
        order_t & ge_t & lt_t_rest).
    rewrite order_s in bound_s |- *. rewrite order_t in bound_t |- *.
    apply Forall_app in bound_s as [lt_s_head _].
    apply Forall_app in bound_t as [lt_t_head _].
    destruct (append_contraction_traces _ _ _ _ _ _ _ _ prefix_s trace_s_head)
      as (s_q_run & prefix_s_q).
    destruct (append_contraction_traces _ _ _ _ _ _ _ _ prefix_t trace_t_head)
      as (t_q_run & prefix_t_q).
    rewrite !app_assoc.
    eapply (IH s_q t_q s_q_run t_q_run s_rest_run t_rest_run);
      [exact own | exact prefix_s_q | exact prefix_t_q | exact trace_s_rest | exact trace_t_rest |
       exact done_s | exact done_t | exact lt_s_rest | exact lt_t_rest | | ].
    + eapply extend_cross_solutions; [exact typed|exact t_prev_run|exact trace_t_head|
        exact trace_s_head|exact prefix_s_q|exact trace_s_rest|exact done_s|exact ge_t|
        exact lt_s_head|exact lt_s_rest|exact cross_t|exact cross_s|].
      exact (own _ _ _ prefix_s_q).
    + eapply extend_cross_solutions; [exact typed|exact s_prev_run|exact trace_s_head|
        exact trace_t_head|exact prefix_t_q|exact trace_t_rest|exact done_t|exact ge_s|
        exact lt_t_head|exact lt_t_rest|exact cross_s|exact cross_t|].
      exact (own _ _ _ prefix_t_q).
Qed.

Theorem completed_contractions_solve_each_other s t s_run t_run s_cells t_cells :
  own_trace_solutions ->
  contraction_cells D (State var (seq 0 (length D))) s s_run s_cells ->
  contraction_cells D (State var (seq 0 (length D))) t t_run t_cells ->
  contracts D s -> contracts D t ->
  Forall (solves_equality D (kappa s)) t_cells /\
  Forall (solves_equality D (kappa t)) s_cells.
Proof.
  intros own trace_s trace_t complete_s complete_t.
  assert (exists n, Forall (fun d => contraction_dimension (tyat D d) < n) (s_cells ++ t_cells))
    as (n & bound).
  { induction (s_cells ++ t_cells) as [|d ds (n & lt)].
    - exists 0. constructor.
    - exists (Nat.max (S (contraction_dimension (tyat D d))) n). constructor.
      + eapply Nat.lt_le_trans; [apply Nat.lt_succ_diag_r|apply Nat.le_max_l].
      + eapply Forall_impl; [|exact lt]. intros a below.
        eapply Nat.lt_le_trans; [exact below|apply Nat.le_max_r]. }
  apply Forall_app in bound as [bound_s bound_t].
  set (initial := State var (seq 0 (length D))).
  exact (descending_cross_solutions n initial initial s t (steps_none D initial) (steps_none D initial)
    s_run t_run [] [] s_cells t_cells own (cells_none D initial) (cells_none D initial)
    trace_s trace_t complete_s complete_t bound_s bound_t
    (Forall_nil _) (Forall_nil _)).
Qed.
Corollary completed_contractions_agree s t :
  own_trace_solutions -> ct D s -> ct D t ->
  rest s = rest t /\ forall i, i < length D -> kappa s i = kappa t i.
Proof.
  intros own [[s_run exhausted_s] _] [[t_run exhausted_t] _].
  pose proof (conj s_run exhausted_s) as complete_s.
  pose proof (conj t_run exhausted_t) as complete_t.
  destruct (contraction_cells_exist D _ s s_run) as [s_cells trace_s].
  destruct (contraction_cells_exist D _ t t_run) as [t_cells trace_t].
  destruct (completed_contractions_solve_each_other s t s_run t_run s_cells t_cells
    own trace_s trace_t complete_s complete_t) as [solved_t solved_s].
  exact (contractions_agree_when_traces_are_solved D s t s_run t_run s_cells t_cells
    complete_s complete_t trace_s trace_t solved_s solved_t).
Qed.
End Comparison.
