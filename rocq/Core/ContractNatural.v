(* The coherence rule for ≡, with any condition on what is left after
   contraction, does not see definitions: a row computed from mapped
   data is the mapped row (Core/Definitions.v, [natural]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Maps Core.CellsNatural Core.Contract Core.ContractInduction.
From CaTTExp Require Core.Cones.
Import ListNotations.

Section Lists.
Context {K L : Type} (m : @table_map K L).
Lemma map_arguments ts : map_sub m (arguments ts) = arguments (map (map_tm m) ts).
Proof.
  induction ts as [|t ts IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. unfold arguments in *. rewrite !fold_left_app. cbn [fold_left map_sub]. now rewrite IH.
Qed.
Lemma map_context As : map_ctx m (context As) = context (map (map_ty m) As).
Proof.
  induction As as [|A As IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. unfold context in *. rewrite !fold_left_app. cbn [fold_left map_ctx]. now rewrite IH.
Qed.
(* A map does not bring in variables. *)
Lemma subst_vars : (forall t (s : Sub L), tm_in (sub_len s) t = true -> incl (tm_vars (subst_tm t s)) (sub_vars s)) /\ (forall r (s : Sub L), sub_in (sub_len s) r = true -> incl (sub_vars (compose r s)) (sub_vars s)).
Proof.
  assert (at_ : forall (s : Sub L) i, i < sub_len s -> incl (tm_vars (sub_lookup s i)) (sub_vars s)).
  { induction s as [|s IH t]; cbn [sub_len sub_lookup sub_vars]; [lia|]. intros i below. destruct (Nat.eqb_spec i (sub_len s)); [apply incl_appr, incl_refl|apply incl_appl, IH; lia]. }
  pose proof (syntax_ind L (fun _ => True) (fun t => forall s : Sub L, tm_in (sub_len s) t = true -> incl (tm_vars (subst_tm t s)) (sub_vars s))
    (fun r => forall s : Sub L, sub_in (sub_len s) r = true -> incl (sub_vars (compose r s)) (sub_vars s))) as all.
  destruct all as [_ all]; try exact all; auto; intros; cbn [subst_tm compose tm_vars sub_vars tm_in sub_in] in *; parts; auto.
  - apply at_. now apply Nat.ltb_lt.
  - intros x [].
  - apply incl_app; auto.
Qed.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Lemma map_vars : (forall t, incl (tm_vars (map_tm m t)) (tm_vars t)) /\ (forall s, incl (sub_vars (map_sub m s)) (sub_vars s)).
Proof.
  destruct (syntax_ind K (fun _ => True) (fun t => incl (tm_vars (map_tm m t)) (tm_vars t)) (fun s => incl (sub_vars (map_sub m s)) (sub_vars s))) as [_ all];
    try exact all; auto; intros; cbn [map_tm map_sub tm_vars sub_vars].
  - apply incl_refl.
  - rewrite to_coherence. exact H.
  - change (incl (tm_vars (put_tm (tm_image m k ix (map_data m ix)) (map_sub m s))) (sub_vars s)). unfold put_tm. destruct (tm_image m k ix (map_data m ix)) as [[n t]|]; [|apply incl_nil_l].
    destruct (Nat.eqb (sub_len (map_sub m s)) n && tm_in n t) eqn:e; [|apply incl_nil_l].
    apply andb_true_iff in e as [e f]. apply Nat.eqb_eq in e as <-. eapply incl_tran; [exact (proj1 subst_vars t _ f)|exact H].
  - apply incl_refl.
  - apply incl_app; [now apply incl_appl|now apply incl_appr].
Qed.
End Lists.

Section Natural.
Context {K : Type} (cell : coh_name -> K) (same : K -> K -> bool).
Hypothesis name_refl : forall k, same k k = true.
Hypothesis name_sound : forall k l, same k l = true -> k = l.
(* Any condition on (Γ₀, A₀): the map does not change what it is asked about. *)
Context (accept : Ctx K -> Ty K -> bool).
(* The rows may let further heads through ([extra], as the planar table does with the
   list former and planar substitution). [index_fixed] uses that Δ and A hold variables,
   coherences and those heads only, so the map must fix the heads ([extra_fixed]). With no
   extra heads that is no condition: [coh_natural] below. *)


(* Substitution and contraction keep to variables and coherences. *)
Lemma mixed_at (s : Sub K) i : mixed_sub cell same s = true -> mixed_tm cell same (sub_lookup s i) = true.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. intros h. parts. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Lemma mixed_subst : (forall A s, mixed_ty cell same A = true -> mixed_sub cell same s = true -> mixed_ty cell same (subst_ty A s) = true) /\
  (forall t s, mixed_tm cell same t = true -> mixed_sub cell same s = true -> mixed_tm cell same (subst_tm t s) = true) /\
  (forall r s, mixed_sub cell same r = true -> mixed_sub cell same s = true -> mixed_sub cell same (compose r s) = true).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose mixed_ty mixed_tm mixed_sub] in *; try discriminate; parts; rewrite ?andb_true_iff; auto. now apply mixed_at.
Qed.
Lemma mixed_arguments (f : nat -> Tm K) l : (forall i, mixed_tm cell same (f i) = true) -> mixed_sub cell same (arguments (map f l)) = true.
Proof. intros all. induction l as [|i l IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. change (mixed_sub cell same (arguments (map f l)) && mixed_tm cell same (f i) = true). now rewrite IH, all. Qed.
Lemma mixed_snoc s t : mixed_sub cell same (sub_extend s t) = mixed_sub cell same s && mixed_tm cell same t. Proof. reflexivity. Qed.
Lemma mixed_boundary A : mixed_ty cell same A = true -> mixed_sub cell same (boundary A) = true.
Proof. unfold boundary. induction A as [|B IH t u|B IH t u|]; cbn [mixed_ty sphere]; try reflexivity; intros h; parts; destruct (sphere B) as [[P G] s]; cbn [fst snd] in *; 
  change ((mixed_sub cell same s && mixed_tm cell same t) && mixed_tm cell same u = true); rewrite !andb_true_iff; auto. Qed.
Lemma mixed_coherence r D A s : mixed_sub cell same s = true -> mixed_tm cell same (coherence cell r D A s) = true.
Proof. intros h. unfold coherence. destruct (contract r D (labels_for r D)) as [[[G k] l]|]; cbn; [|exact h]. unfold is_plain. now rewrite name_refl. Qed.
Lemma mixed_refl B u : mixed_ty cell same B = true -> mixed_tm cell same u = true -> mixed_tm cell same (refl_ cell B u) = true.
Proof. intros b t. unfold refl_. cbn [refl_at]. apply mixed_coherence. rewrite mixed_snoc. now rewrite mixed_boundary, t. Qed.
Lemma mixed_set n y u : mixed_tm cell same u = true -> mixed_sub cell same (set_var n y u) = true.
Proof. intros h. apply mixed_arguments. intros i. destruct (Nat.eqb i y); [exact h|reflexivity]. Qed.
Lemma mixed_run D ls st : mixed_ctx cell same D = true -> run (refl_ cell) D ls = Some st -> mixed_sub cell same (image st) = true.
Proof.
  revert st. induction D as [|D IH A]; cbn [mixed_ctx run]; [now intros st _ [= <-]|]. intros st h. parts. destruct (run (refl_ cell) D ls) as [s0|]; [|discriminate].
  specialize (IH s0 H eq_refl). pose proof (proj1 mixed_subst A _ H0 IH) as mA. set (T := subst_ty A (image s0)) in *. clearbody T.
  assert (step : forall y u B, mixed_ty cell same B = true -> mixed_tm cell same u = true ->
    (if is_kept s0 y && negb (is_in y (tm_vars u)) then Some (remove (refl_ cell) s0 (len D) y u B) else None) = Some st -> mixed_sub cell same (image st) = true).
  { intros y u B b t. destruct (_ && _); [|discriminate]. intros [= <-]. cbn [remove image]. rewrite mixed_snoc. pose proof (mixed_set (len D) y u t) as one.
    rewrite (proj2 (proj2 mixed_subst) _ _ IH one). cbn [andb]. apply mixed_refl; [now apply mixed_subst|exact t]. }
  unfold take_entry. destruct (label_at ls (len D)) as [[| | |[|]]|]; try discriminate; destruct T as [|B t u|B t u|]; try discriminate;
    try (intros [= <-]; cbn [leave image]; rewrite mixed_snoc; now rewrite IH); cbn [mixed_ty] in mA; apply andb_true_iff in mA as [b mA]; apply andb_true_iff in mA as [mt mu].
  - destruct u as [y| |]; try discriminate. now apply step.
  - destruct t as [y| |]; try discriminate. now apply step.
Qed.
Lemma contraction_parts D ls G k l : contraction cell D ls = Some (G, k, l) -> exists st, run (refl_ cell) D ls = Some st /\
  let new := arguments (map (fun i => var (place i (kept st))) (seq 0 (len D))) in
  G = context (map (fun e => subst_ty (snd e) new) (kept st)) /\ k = compose (image st) new /\ l = arguments (map (fun e => var (fst e)) (kept st)).
Proof. unfold contraction, contract. destruct (run (refl_ cell) D ls) as [st|]; [|discriminate]. intros [= <- <- <-]. exists st. now repeat split. Qed.
Lemma mixed_contraction D ls G k l : mixed_ctx cell same D = true -> contraction cell D ls = Some (G, k, l) -> mixed_sub cell same k = true.
Proof.
  intros h c. destruct (contraction_parts _ _ _ _ _ c) as [st [r [-> [-> _]]]]. apply mixed_subst; [now apply (mixed_run D ls)|]. now apply mixed_arguments.
Qed.

(* The same with extra heads *)
Section MixedWith.
Context (extra : K -> bool).
Lemma mixed_at_w (s : Sub K) i : mixed_sub_with cell same extra s = true -> mixed_tm_with cell same extra (sub_lookup s i) = true.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. intros h. parts. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Lemma mixed_subst_w : (forall A s, mixed_ty_with cell same extra A = true -> mixed_sub_with cell same extra s = true -> mixed_ty_with cell same extra (subst_ty A s) = true) /\
  (forall t s, mixed_tm_with cell same extra t = true -> mixed_sub_with cell same extra s = true -> mixed_tm_with cell same extra (subst_tm t s) = true) /\
  (forall r s, mixed_sub_with cell same extra r = true -> mixed_sub_with cell same extra s = true -> mixed_sub_with cell same extra (compose r s) = true).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose mixed_ty_with mixed_tm_with mixed_sub_with] in *; try discriminate; parts; rewrite ?andb_true_iff; auto. now apply mixed_at_w.
Qed.
Lemma mixed_arguments_w (f : nat -> Tm K) l : (forall i, mixed_tm_with cell same extra (f i) = true) -> mixed_sub_with cell same extra (arguments (map f l)) = true.
Proof. intros all. induction l as [|i l IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. change (mixed_sub_with cell same extra (arguments (map f l)) && mixed_tm_with cell same extra (f i) = true). now rewrite IH, all. Qed.
Lemma mixed_snoc_w s t : mixed_sub_with cell same extra (sub_extend s t) = mixed_sub_with cell same extra s && mixed_tm_with cell same extra t. Proof. reflexivity. Qed.
Lemma mixed_boundary_w A : mixed_ty_with cell same extra A = true -> mixed_sub_with cell same extra (boundary A) = true.
Proof. unfold boundary. induction A as [|B IH t u|B IH t u|]; cbn [mixed_ty_with sphere]; try reflexivity; intros h; parts; destruct (sphere B) as [[P G] s]; cbn [fst snd] in *; 
  change ((mixed_sub_with cell same extra s && mixed_tm_with cell same extra t) && mixed_tm_with cell same extra u = true); rewrite !andb_true_iff; auto. Qed.
Lemma mixed_coherence_w r D A s : mixed_sub_with cell same extra s = true -> mixed_tm_with cell same extra (coherence cell r D A s) = true.
Proof. intros h. unfold coherence. destruct (contract r D (labels_for r D)) as [[[G k] l]|]; cbn; [|exact h]. unfold is_plain. now rewrite name_refl. Qed.
Lemma mixed_refl_w B u : mixed_ty_with cell same extra B = true -> mixed_tm_with cell same extra u = true -> mixed_tm_with cell same extra (refl_ cell B u) = true.
Proof. intros b t. unfold refl_. cbn [refl_at]. apply mixed_coherence_w. rewrite mixed_snoc_w. now rewrite mixed_boundary_w, t. Qed.
Lemma mixed_set_w n y u : mixed_tm_with cell same extra u = true -> mixed_sub_with cell same extra (set_var n y u) = true.
Proof. intros h. apply mixed_arguments_w. intros i. destruct (Nat.eqb i y); [exact h|reflexivity]. Qed.
Lemma mixed_run_w D ls st : mixed_ctx_with cell same extra D = true -> run (refl_ cell) D ls = Some st -> mixed_sub_with cell same extra (image st) = true.
Proof.
  revert st. induction D as [|D IH A]; cbn [mixed_ctx_with run]; [now intros st _ [= <-]|]. intros st h. parts. destruct (run (refl_ cell) D ls) as [s0|]; [|discriminate].
  specialize (IH s0 H eq_refl). pose proof (proj1 mixed_subst_w A _ H0 IH) as mA. set (T := subst_ty A (image s0)) in *. clearbody T.
  assert (step : forall y u B, mixed_ty_with cell same extra B = true -> mixed_tm_with cell same extra u = true ->
    (if is_kept s0 y && negb (is_in y (tm_vars u)) then Some (remove (refl_ cell) s0 (len D) y u B) else None) = Some st -> mixed_sub_with cell same extra (image st) = true).
  { intros y u B b t. destruct (_ && _); [|discriminate]. intros [= <-]. cbn [remove image]. rewrite mixed_snoc_w. pose proof (mixed_set_w (len D) y u t) as one.
    rewrite (proj2 (proj2 mixed_subst_w) _ _ IH one). cbn [andb]. apply mixed_refl_w; [now apply mixed_subst_w|exact t]. }
  unfold take_entry. destruct (label_at ls (len D)) as [[| | |[|]]|]; try discriminate; destruct T as [|B t u|B t u|]; try discriminate;
    try (intros [= <-]; cbn [leave image]; rewrite mixed_snoc_w; now rewrite IH); cbn [mixed_ty_with] in mA; apply andb_true_iff in mA as [b mA]; apply andb_true_iff in mA as [mt mu].
  - destruct u as [y| |]; try discriminate. now apply step.
  - destruct t as [y| |]; try discriminate. now apply step.
Qed.
Lemma mixed_contraction_w D ls G k l : mixed_ctx_with cell same extra D = true -> contraction cell D ls = Some (G, k, l) -> mixed_sub_with cell same extra k = true.
Proof.
  intros h c. destruct (contraction_parts _ _ _ _ _ c) as [st [r [-> [-> _]]]]. apply mixed_subst_w; [now apply (mixed_run_w D ls)|]. now apply mixed_arguments_w.
Qed.
End MixedWith.

(* Contraction commutes with every map that commutes with refl_ and brings in no
   variables. If the map reverses a type t ≡ u, a cell of that type is contracted
   from its other end: gone true and gone false are exchanged. *)
Definition turn_label (back : bool) (l : label) : label := match l with gone b => gone (if back then negb b else b) | l => l end.
Section Turn.
Context (back : nat -> bool).
Definition turn_at (T : Ty K) (l : label) : label := match T with eqv B _ _ => turn_label (back (dim B)) l | _ => l end.
Definition turn_labels (D : Ctx K) (ls : labels) : labels := map (fun e => (fst e, match lookup D (fst e) with Some T => turn_at T (snd e) | None => snd e end)) ls.
End Turn.
Section Commute.
Context (m : @table_map K K) (free : forall t, incl (tm_vars (map_tm m t)) (tm_vars t)).
Context (fine : Tm K -> Prop) (fine_before : forall t s, fine (subst_tm t s) -> fine t).
Hypothesis refl_map : forall B u, fine (refl_ cell B u) -> map_tm m (refl_ cell B u) = refl_ cell (map_ty m B) (map_tm m u).
Fixpoint all_fine (s : Sub K) : Prop := match s with sub_empty => True | sub_extend s t => all_fine s /\ fine t end.
Lemma all_fine_before r s : all_fine (compose r s) -> all_fine r.
Proof. induction r as [|r IH t]; cbn; [auto|]. intros [a b]. split; [auto|]. now apply fine_before in b. Qed.
Lemma turn_label_at D ls c : label_at (turn_labels (reverse m) D ls) c = option_map (fun l => match lookup D c with Some T => turn_at (reverse m) T l | None => l end) (label_at ls c).
Proof.
  unfold label_at, turn_labels. induction ls as [|[i l] ls IH]; [reflexivity|]. cbn [map find fst snd]. destruct (Nat.eqb_spec c i) as [->|_]; [reflexivity|exact IH].
Qed.
Lemma map_set n y u : map_sub m (set_var n y u) = set_var n y (map_tm m u).
Proof. unfold set_var. rewrite map_arguments, map_map. f_equal. apply map_ext. intros i. now destruct (Nat.eqb i y). Qed.
Definition map_entries : list (nat * Ty K) -> list (nat * Ty K) := map (fun e => (fst e, map_ty m (snd e))).
Definition map_state (st : @state K) : state := {| kept := map_entries (kept st); image := map_sub m (image st) |}.
Lemma place_map y es : place y (map_entries es) = place y es.
Proof. induction es as [|[x A] es IH]; [reflexivity|]. cbn. now rewrite <- IH. Qed.
Lemma kept_map st y : is_kept (map_state st) y = is_kept st y.
Proof. unfold is_kept, map_state, map_entries. cbn [kept]. induction (kept st) as [|[x A] es IH]; [reflexivity|]. cbn. now rewrite IH. Qed.
Lemma remove_map st c y u B : fine (refl_ cell (subst_ty B (set_var c y u)) u) ->
  map_state (remove (refl_ cell) st c y u B) = remove (refl_ cell) (map_state st) c y (map_tm m u) (map_ty m B).
Proof.
  intros h. unfold remove, map_state. cbn [kept image]. f_equal.
  - unfold map_entries. rewrite !map_map. cbn [fst snd]. induction (kept st) as [|[x A] es IH]; [reflexivity|]. cbn [filter map fst snd].
    destruct (negb (Nat.eqb y x)); cbn [map fst snd]; [|exact IH]. now rewrite IH, map_subst, map_set.
  - match goal with |- map_sub m (sub_extend ?r ?t) = _ => change (sub_extend (map_sub m r) (map_tm m t) = sub_extend (compose (map_sub m (image st)) (set_var c y (map_tm m u))) (refl_ cell (subst_ty (map_ty m B) (set_var c y (map_tm m u))) (map_tm m u))) end.
    now rewrite map_compose, refl_map, map_subst, map_set.
Qed.
Lemma eqv_map A t u : map_ty m (eqv A t u) = if reverse m (dim A) then eqv (map_ty m A) (map_tm m u) (map_tm m t) else eqv (map_ty m A) (map_tm m t) (map_tm m u).
Proof. reflexivity. Qed.
Lemma run_map ls D : forall ls' st, (forall c, c < len D -> label_at ls' c = label_at (turn_labels (reverse m) D ls) c) ->
  run (refl_ cell) D ls = Some st -> all_fine (image st) -> run (refl_ cell) (map_ctx m D) ls' = Some (map_state st).
Proof.
  induction D as [|D IH A]; cbn [run]; [now intros ls' st _ [= <-]|]. intros ls' st same_labels h ok. destruct (run (refl_ cell) D ls) as [s0|]; [|discriminate].
  change (map_ctx m (extend D A)) with (extend (map_ctx m D) (map_ty m A)). cbn [run]. rewrite map_len.
  assert (before : all_fine (image s0)).
  { unfold take_entry in h. set (T := subst_ty A (image s0)) in h. clearbody T. destruct (label_at ls (len D)) as [[| | |[|]]|]; try discriminate; destruct T as [|B t u|B t u|]; try discriminate;
      try (injection h as <-; exact (proj1 ok)).
    - destruct u as [y| |]; try discriminate. destruct (_ && _); [|discriminate]. injection h as <-. exact (all_fine_before _ _ (proj1 ok)).
    - destruct t as [y| |]; try discriminate. destruct (_ && _); [|discriminate]. injection h as <-. exact (all_fine_before _ _ (proj1 ok)). }
  rewrite (IH ls' s0); [|intros c below; rewrite same_labels by (cbn [len]; lia); rewrite !turn_label_at; cbn [lookup]; destruct (Nat.eqb_spec c (len D)); [lia|reflexivity]|reflexivity|exact before].
  cbn [map_state image]. rewrite <- map_subst. rewrite same_labels by (cbn [len]; lia). rewrite turn_label_at. cbn [lookup]. rewrite Nat.eqb_refl.
  assert (turn : forall l, turn_at (reverse m) A l = turn_at (reverse m) (subst_ty A (image s0)) l) by (intros l; destruct A; cbn [subst_ty turn_at]; now rewrite ?dim_subst).
  set (T := subst_ty A (image s0)) in *. clearbody T.
  assert (leaves : forall T, Some (leave s0 (len D) T) = Some st -> Some (leave (map_state s0) (len D) (map_ty m T)) = Some (map_state st)).
  { intros T' [= <-]. unfold leave, map_state, map_entries. cbn [kept image]. now rewrite map_app. }
  assert (step : forall y u B, (if is_kept s0 y && negb (is_in y (tm_vars u)) then Some (remove (refl_ cell) s0 (len D) y u B) else None) = Some st ->
    (if is_kept (map_state s0) y && negb (is_in y (tm_vars (map_tm m u))) then Some (remove (refl_ cell) (map_state s0) (len D) y (map_tm m u) (map_ty m B)) else None) = Some (map_state st)).
  { intros y u B. rewrite kept_map. destruct (is_kept s0 y); [|discriminate]. destruct (is_in y (tm_vars u)) eqn:no; [discriminate|].
    assert (no' : is_in y (tm_vars (map_tm m u)) = false).
    { apply not_true_is_false. intros yes. apply not_true_iff_false in no. apply no. unfold is_in in *. apply existsb_exists in yes as [x [here e]]. apply existsb_exists. exists x. split; [exact (free u x here)|exact e]. }
    rewrite no'. cbn [andb negb]. intros [= <-]. rewrite <- remove_map; [reflexivity|exact (proj2 ok)]. }
  unfold take_entry in *. destruct (label_at ls (len D)) as [l|]; cbn [option_map]; [rewrite turn|now apply leaves].
  destruct l as [| | |[|]]; try discriminate; destruct T as [|B t u|B t u|]; try discriminate; cbn [turn_at turn_label]; rewrite eqv_map.
  - destruct u as [y| |]; try discriminate. destruct (reverse m (dim B)); cbn [negb]; now apply step.
  - destruct t as [y| |]; try discriminate. destruct (reverse m (dim B)); cbn [negb]; now apply step.
Qed.
Theorem contraction_commutes D ls G k l : contraction cell D ls = Some (G, k, l) -> all_fine k ->
  contraction cell (map_ctx m D) (turn_labels (reverse m) D ls) = Some (map_ctx m G, map_sub m k, l).
Proof.
  intros c ok. destruct (contraction_parts _ _ _ _ _ c) as [st [r [-> [-> ->]]]]. apply all_fine_before in ok.
  unfold contraction, contract. rewrite (run_map ls D _ _ (fun _ _ => eq_refl) r ok), map_len. cbn [kept image map_state].
  assert (new : arguments (map (fun i => var (place i (map_entries (kept st)))) (seq 0 (len D))) = map_sub m (arguments (map (fun i => var (K := K) (place i (kept st))) (seq 0 (len D))))).
  { rewrite map_arguments, map_map. f_equal. apply map_ext. intros i. now rewrite place_map. }
  rewrite new, map_compose, map_context. unfold map_entries. rewrite !map_map. cbn [fst snd]. do 3 f_equal. f_equal. apply map_ext. intros e. now rewrite map_subst.
Qed.
End Commute.

Section Map.
Context (extra : K -> bool).
Local Notation rows := (coh_rows_with cell same extra accept).
Context (m : @table_map K K).
Hypothesis kept_ : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Hypothesis cell_image : forall c ix0 ix r, rows c ix = Some r ->
  tm_image m (cell c) ix0 ix = Some (len (arity r), former (cell c) ix (ids (len (arity r)))).
Hypothesis type_image : forall k ix n A, ty_image m k ix = Some (n, A) -> exists l iy s, A = tformer l iy s.
Lemma map_arr A t u : map_ty m (arr A t u) = arr (map_ty m A) (map_tm m t) (map_tm m u).
Proof. change (directed (reverse m (dim A)) (map_ty m A) (map_tm m t) (map_tm m u) = arr (map_ty m A) (map_tm m t) (map_tm m u)). now rewrite kept_. Qed.
Lemma map_eqv A t u : map_ty m (eqv A t u) = eqv (map_ty m A) (map_tm m t) (map_tm m u).
Proof. change (directed_eqv (reverse m (dim A)) (map_ty m A) (map_tm m t) (map_tm m u) = eqv (map_ty m A) (map_tm m t) (map_tm m u)). now rewrite kept_. Qed.
Lemma map_row_former c ix s r : rows c (map_data m ix) = Some r -> sub_len s = len (arity r) ->
  map_tm m (former (cell c) ix s) = former (cell c) (map_data m ix) (map_sub m s).
Proof.
  intros found length. change (map_tm m (former (cell c) ix s)) with (put_tm (tm_image m (cell c) ix (map_data m ix)) (map_sub m s)). rewrite (cell_image _ _ _ _ found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m). now rewrite compose_ids.
Qed.

(* A typed coherence of the kernel has a typed index, made of variables and
   coherences only. The map fixes it. *)
Section Typed.
Context (T : table K).
Hypothesis rowsT : forall ix, term_rows K T (cell plain_name) ix = rows plain_name ix.
(* The map fixes the extra heads, at the arity of their rows *)
Hypothesis extra_fixed : forall k ix r s, extra k = true -> term_rows K T k ix = Some r -> sub_len s = len (arity r) ->
  map_tm m (former k ix s) = former k ix (map_sub m s).
Definition fixed (p : premise K) : Prop := match p with
  | is_ctx D => mixed_ctx_with cell same extra D = true -> map_ctx m D = D
  | is_ty D A => (mixed_ctx_with cell same extra D = true -> map_ctx m D = D) /\ (mixed_ty_with cell same extra A = true -> map_ty m A = A)
  | is_tm D t A => mixed_tm_with cell same extra t = true -> map_tm m t = t
  | is_sub D s E => (mixed_ctx_with cell same extra D = true -> map_ctx m D = D) /\ (mixed_sub_with cell same extra s = true -> map_sub m s = s) end.
Fixpoint all_fixed hs : Prop := match hs with [] => True | p :: hs => fixed p /\ all_fixed hs end.
Lemma index_fixed ix r : rows plain_name ix = Some r -> all_fixed (given r) -> map_data m ix = ix /\ map_row m r = r.
Proof.
  destruct ix as [|D ls [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty.
  destruct (contraction cell D ls) as [[[G k0] l]|] eqn:c; [|discriminate]. set (k := compose k0 (reordering l keep)). destruct (_ && _) eqn:e; [|discriminate]. intros [= <-]. unfold given. cbn [premises arity result all_fixed fixed].
  intros [[fD fA] [[fG fk] _]]. apply andb_true_iff in e as [e1 e]. apply andb_true_iff in e as [e2 e]. apply andb_true_iff in e as [e3 e]. apply andb_true_iff in e as [mD e]. apply andb_true_iff in e as [mG e]. apply andb_true_iff in e as [mA _].
  apply (eqb_sound K same name_sound) in e3. subst A0. unfold reordered in e1. apply andb_true_iff in e1 as [e1 _]. apply (eqb_sound K same name_sound) in e1.
  assert (mk : mixed_sub_with cell same extra k = true) by (apply mixed_subst_w; [exact (mixed_contraction_w extra _ _ _ _ _ mD c)|now apply mixed_arguments_w]). pose proof (fk mk) as fk'.
  split.
  2: { change (map_row m _) with {| premises := [is_sub (map_ctx m G0) (map_sub m k) (map_ctx m D)]; arity := map_ctx m D; result := map_ty m A |}. now rewrite (fD mD), (fA mA), fk', (fG mG). }
  match goal with |- map_data m (d_ctx D ls (d_ty A (d_ctx G0 [] (d_ty ?A0 (d_sub ?l d_nil))))) = _ =>
    change (d_ctx (map_ctx m D) ls (d_ty (map_ty m A) (d_ctx (map_ctx m G0) [] (d_ty (map_ty m A0) (d_sub (map_sub m l) d_nil)))) = index D ls A G0 A0 l) end.
  rewrite (fD mD), map_subst, (fA mA), fk', (fG mG).
  replace (map_sub m keep) with keep; [reflexivity|]. rewrite e1, map_arguments, map_map. reflexivity.
Qed.
Fixpoint typed_ctx G (d : ok_ctx K T G) {struct d} : mixed_ctx_with cell same extra G = true -> map_ctx m G = G
with typed_ty G A (d : ok_ty K T G A) {struct d} : mixed_ty_with cell same extra A = true -> map_ty m A = A
with typed_tm G t A (d : ok_tm K T G t A) {struct d} : mixed_tm_with cell same extra t = true -> map_tm m t = t
with typed_sub G s D (d : ok_sub K T G s D) {struct d} : mixed_sub_with cell same extra s = true -> map_sub m s = s
with typed_premise p (d : ok_premise K T p) {struct d} : fixed p
with typed_all hs (d : ok_all K T hs) {struct d} : all_fixed hs.
Proof.
  - destruct d; cbn [mixed_ctx_with map_ctx]; [reflexivity|]. intros h. parts. f_equal; eauto.
  - destruct d as [|G A t u ? a b c|G A t u ? a b c|]; cbn [mixed_ty_with]; [reflexivity|..|discriminate]; intros h;
      apply andb_true_iff in h as [h1 h]; apply andb_true_iff in h as [h2 h3]; [rewrite map_arr|rewrite map_eqv];
      now rewrite (typed_ty _ _ a h1), (typed_tm _ _ _ b h2), (typed_tm _ _ _ c h3).
  - destruct d as [|G D A t u s pas pc pt side wd ty args|G k ix r s found all args]; [reflexivity|..].
    + cbn [mixed_tm_with]. intros h. destruct (Cones.straight_deep m kept_ to_coherence) as [fty [_ [cx _]]].
      pose proof (deep_ok_ctx T D wd pc) as dc. pose proof (deep_ok_ty T D _ ty pt) as dt.
      change (coh_image m D (arr A t u) (map_ctx m D) (map_ty m (arr A t u)) (map_sub m s) = coh D (arr A t u) s). rewrite to_coherence, (cx D dc), (fty _ dt), (typed_sub _ _ _ args h). reflexivity.
    + cbn [mixed_tm_with]. unfold is_plain. intros h. apply andb_true_iff in h as [n h]. apply orb_true_iff in n as [n|n].
      2: { rewrite (extra_fixed _ _ _ _ n found (proj2 (sub_scope K T _ _ _ args))). now rewrite (typed_sub _ _ _ args h). }
      apply name_sound in n as ->. rewrite rowsT in found.
      destruct (index_fixed ix r found (typed_all _ all)) as [e _]. pose proof (proj2 (sub_scope K T _ _ _ args)) as length.
      rewrite (map_row_former plain_name ix s r); [now rewrite e, (typed_sub _ _ _ args h)|now rewrite e|exact length].
  - destruct d as [|G s D t A a b]; [reflexivity|]. rewrite mixed_snoc_w. intros h. apply andb_true_iff in h as [h1 h2].
    change (sub_extend (map_sub m s) (map_tm m t) = sub_extend s t). now rewrite (typed_sub _ _ _ a h1), (typed_tm _ _ _ b h2).
  - destruct d; cbn [fixed]; try split; eauto.
  - destruct d; cbn [all_fixed]; [exact I|split; eauto].
Qed.
(* What the map needs of a term that may be a coherence *)
Definition settled (t : Tm K) : Prop := match t with
  | former k ix s => k = cell plain_name -> map_data m ix = ix /\ exists r, rows plain_name ix = Some r | _ => True end.
Local Notation all_settled := (all_fine settled).
Lemma typed_settled G t A : ok_tm K T G t A -> settled t.
Proof. intros d. destruct d as [| |G k ix r s found all args]; cbn; auto. intros ->. rewrite rowsT in found. split; [|now exists r]. exact (proj1 (index_fixed ix r found (typed_all _ all))). Qed.
Lemma sub_settled G s D : ok_sub K T G s D -> all_settled s.
Proof. induction 1; cbn; [exact I|]. split; [assumption|]. eapply typed_settled; eassumption. Qed.
End Typed.
Local Notation all_settled := (all_fine settled).
Lemma settled_before t s : settled (subst_tm t s) -> settled t. Proof. now destruct t. Qed.
Lemma generic_fixed A : map_ctx m (poles A) = poles A /\ map_ty m (generic A) = @generic K A.
Proof.
  unfold poles, generic. induction A as [|B IH t u|B IH t u|]; [now split|..|now split]; cbn [sphere]; destruct (sphere B) as [[P G] s]; cbn [fst snd] in *; destruct IH as [p g].
  1: rewrite map_arr. 2: rewrite map_eqv.
  all: change (map_ctx m (extend (extend P G) G)) with (extend (extend (map_ctx m P) (map_ty m G)) (map_ty m G)); now rewrite p, g.
Qed.
Lemma shape_map A : poles (map_ty m A) = poles A /\ generic (map_ty m A) = generic A /\ boundary (map_ty m A) = map_sub m (boundary A) /\ dim (map_ty m A) = dim A.
Proof.
  destruct (generic_fixed A) as [p g]. rewrite (map_poles m kept_ type_image), (map_generic m kept_ type_image), (map_boundary m kept_ type_image). repeat split; auto.
  rewrite <- (generic_dim (map_ty m A)), (map_generic m kept_ type_image), g. apply generic_dim.
Qed.
Lemma row_arity ix r : rows plain_name ix = Some r -> forall D ls A G0 A0 l, ix = index D ls A G0 A0 l -> arity r = D.
Proof.
  intros found D ls A G0 A0 l ->. unfold index in found. cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found.
  destruct (contraction cell D ls) as [[[? ?] ?]|]; [|discriminate]. destruct (_ && _); [|discriminate]. now injection found as <-.
Qed.
Lemma map_coherence r D A s : settled (coherence cell r D A s) -> sub_len s = len D -> map_tm m (coherence cell r D A s) = coherence cell r D A (map_sub m s).
Proof.
  unfold coherence. destruct (contract r D (labels_for r D)) as [[[G k] l]|].
  - intros [e [r0 found]]; [reflexivity|]. intros length. rewrite (map_row_former plain_name _ _ r0); [now rewrite e|now rewrite e|].
    now rewrite (row_arity _ _ found _ _ _ _ _ _ eq_refl).
  - intros _ _. exact (to_coherence empty star empty star (map_sub m s)).
Qed.
Lemma map_refl B u : settled (refl_ cell B u) -> map_tm m (refl_ cell B u) = refl_ cell (map_ty m B) (map_tm m u).
Proof.
  destruct (shape_map B) as [p [g [b d]]]. unfold refl_. rewrite d. cbn [refl_at]. intros h. rewrite p, g, b.
  rewrite map_coherence; [reflexivity|exact h|]. cbn [sub_len len]. now rewrite boundary_len.
Qed.
(* So contraction commutes with the map. *)
Theorem contraction_map D ls G k l : contraction cell D ls = Some (G, k, l) -> all_settled k ->
  contraction cell (map_ctx m D) ls = Some (map_ctx m G, map_sub m k, l).
Proof.
  intros c fine. rewrite <- (contraction_commutes m (proj1 (map_vars m to_coherence)) settled settled_before map_refl D ls G k l c fine). f_equal. symmetry.
  unfold turn_labels. rewrite <- (map_id ls) at 2. apply map_ext. intros [c' x]. cbn [fst snd]. unfold turn_at, turn_label. destruct (lookup D c') as [[| |B t u|]|]; try reflexivity. rewrite kept_. now destruct x.
Qed.

Lemma map_arrow_of B a b c : settled (arrow_of cell B a b c) -> map_tm m (arrow_of cell B a b c) = arrow_of cell (map_ty m B) (map_tm m a) (map_tm m b) (map_tm m c).
Proof.
  destruct (shape_map B) as [p [g [bo _]]]. unfold arrow_of, coh_. rewrite p, g, bo. intros h. rewrite map_coherence; [reflexivity|exact h|].
  cbn [sub_len len]. now rewrite boundary_len.
Qed.
Lemma of_cells_map A : of_cells A = true -> eqb_ty K same A star = false -> of_cells (map_ty m A) = true /\ eqb_ty K same (map_ty m A) star = false.
Proof. destruct A; try discriminate; intros _ _; [rewrite map_arr|rewrite map_eqv]; now split. Qed.
Theorem coh_natural_with (T : table K) (rowsT : forall ix, term_rows K T (cell plain_name) ix = rows plain_name ix)
  (extra_fixed : forall k ix r s, extra k = true -> term_rows K T k ix = Some r -> sub_len s = len (arity r) ->
     map_tm m (former k ix s) = former k ix (map_sub m s)) c ix r :
  rows c ix = Some r -> ok_all K T (given r) -> rows c (map_data m ix) = Some (map_row m r).
Proof.
  intros found all. destruct c as [|co|co].
  - destruct (index_fixed ix r found (typed_all T rowsT extra_fixed _ all)) as [-> ->]. exact found.
  - destruct ix as [|D ls [| |A [|G0 [|? ?] [|P [|? ?] [| |B [| | |b [| | | |q [| | | |]]|]| |]| | |]| | |]| |]| | |]; try discriminate.
    cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found. destruct (contraction cell D ls) as [[[G k] l]|] eqn:c; [|discriminate].
    destruct (_ && _) eqn:e; [|discriminate]. apply andb_true_iff in e as [e1 e]. apply andb_true_iff in e as [e2 e]. apply andb_true_iff in e as [e3 e]. apply andb_true_iff in e as [e4 e5].
    apply (eqb_sound K same name_sound) in e1, e2. subst G. apply negb_true_iff in e4. destruct (of_cells_map A e3 e4) as [f3 f4].
    assert (parts_ : all_settled k /\ map_tm m b = b /\ sub_len k = len D).
    { assert (four : ok_all K T [is_ty D A; is_sub G0 k D; is_sub G0 q P; is_tm P b B]) by (destruct co; injection found as <-; now inversion all).
      inversion four as [|? ? _ four1]; subst. inversion four1 as [|? ? s1 four2]; subst. inversion four2 as [|? ? _ four3]; subst. inversion four3 as [|? ? s3 _]; subst.
      inversion s1; subst. inversion s3; subst. split; [eapply sub_settled; eassumption|]. split; [|eapply (sub_scope K T); eassumption]. eapply typed_tm; [exact rowsT|exact extra_fixed|eassumption|].
      unfold is_pattern in e5. destruct b as [| |k' ix' s']; try discriminate. apply andb_true_iff in e5 as [n e5]. apply (eqb_sound K same name_sound) in e5 as ->.
      change ((is_plain cell same k' || extra k') && mixed_sub_with cell same extra (ids (len P)) = true). rewrite n. cbn [andb orb]. clear.
      induction (len P) as [|i IH]; [reflexivity|]. change (mixed_sub_with cell same extra (sub_extend (ids i) (var i)) = true). now rewrite mixed_snoc_w, IH. }
    destruct parts_ as [fine [fb length]]. pose proof (contraction_map _ _ _ _ _ c fine) as c'.
    change (map_data m (d_ctx D ls (d_ty A (d_ctx G0 [] (d_ctx P [] (d_ty B (d_tm b (d_sub q d_nil)))))))) with
      (via_ix (map_ctx m D) ls (map_ty m A) (map_ctx m G0) (map_ctx m P) (map_ty m B) (map_tm m b) (map_sub m q)).
    assert (row : forall co', rows (via_name co') (via_ix (map_ctx m D) ls (map_ty m A) (map_ctx m G0) (map_ctx m P) (map_ty m B) (map_tm m b) (map_sub m q)) =
      let ix' := via_ix (map_ctx m D) ls (map_ty m A) (map_ctx m G0) (map_ctx m P) (map_ty m B) (map_tm m b) (map_sub m q) in
      let given := [is_ty (map_ctx m D) (map_ty m A); is_sub (map_ctx m G0) (map_sub m k) (map_ctx m D); is_sub (map_ctx m G0) (map_sub m q) (map_ctx m P); is_tm (map_ctx m P) (map_tm m b) (map_ty m B)] in
      Some (if co' then {| premises := given; arity := map_ctx m G0; result := eqv (subst_ty (map_ty m A) (map_sub m k)) (former (cell (via_name false)) ix' (map_sub m k)) (subst_tm (map_tm m b) (map_sub m q)) |}
        else {| premises := given; arity := map_ctx m D; result := map_ty m A |})).
    { intros co'. unfold via_ix. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite c', f3, f4, <- !map_subst, e2, (proj1 (proj2 (proj2 (eqb_refl K same name_refl)))), (proj1 (eqb_refl K same name_refl)).
      assert (still : is_pattern cell same (map_ctx m P) (map_tm m b) = true) by (rewrite fb; unfold is_pattern in *; now rewrite map_len).
      rewrite still. reflexivity. }
    rewrite row. injection found as <-. destruct co; [|reflexivity]. cbn zeta. unfold map_row. cbn [premises arity result map]. rewrite map_eqv, map_subst, map_subst_tm.
    erewrite (map_row_former (via_name false)); [reflexivity|exact (row false)|]. cbn [arity]. now rewrite map_len.
  - destruct ix as [| |G [| | | |]| |]; try discriminate. cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found. destruct (_ && _) eqn:e; [|discriminate]. injection found as <-.
    destruct (generic_fixed G) as [p g]. pose proof e as e'. apply andb_true_iff in e as [e1 e2]. apply (eqb_sound K same name_sound) in e1.
    assert (fG : map_ty m G = G) by (rewrite <- e1; exact g). change (map_data m (d_ty G d_nil)) with (d_ty (map_ty m G) d_nil). rewrite fG. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite e'.
    assert (whole : map_ctx m (inverse_ctx G) = inverse_ctx G) by (unfold inverse_ctx; now rewrite (map_data_ctx m kept_ to_coherence type_image), fG).
    f_equal. unfold map_row. cbn [premises arity result map]. rewrite whole. change (map_premise m (is_ty (poles G) G)) with (is_ty (map_ctx m (poles G)) (map_ty m G)). rewrite p, fG.
    f_equal. destruct co; [|now rewrite map_eqv, fG]. rewrite map_eqv, map_arr, fG, map_arrow_of.
    + rewrite fG. erewrite (map_row_former (eqv_name false)).
      * change (map_data m (d_ty G d_nil)) with (d_ty (map_ty m G) d_nil). now rewrite fG, map_ids.
      * change (map_data m (d_ty G d_nil)) with (d_ty (map_ty m G) d_nil). rewrite fG. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite e'. reflexivity.
      * cbn [arity]. rewrite ids_len. unfold inverse_ctx, data_ctx. cbn [len]. lia.
    + inversion all as [|? ? one _]; subst. inversion one as [|? ? _ ty| |]; subst. cbn [result] in ty. inversion ty; subst. eapply typed_settled; eassumption.
Qed.
End Map.

(* With no extra heads, extra_fixed holds of every map *)
Section NoExtra.
Local Notation rows0 := (coh_rows_with cell same (fun _ => false) accept).
Context (m : @table_map K K).
Hypothesis kept_ : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Hypothesis cell_image : forall c ix0 ix r, rows0 c ix = Some r ->
  tm_image m (cell c) ix0 ix = Some (len (arity r), former (cell c) ix (ids (len (arity r)))).
Hypothesis type_image : forall k ix n A, ty_image m k ix = Some (n, A) -> exists l iy s, A = tformer l iy s.
Theorem coh_natural (T : table K) (rowsT : forall ix, term_rows K T (cell plain_name) ix = rows0 plain_name ix) c ix r :
  rows0 c ix = Some r -> ok_all K T (given r) -> rows0 c (map_data m ix) = Some (map_row m r).
Proof. apply (coh_natural_with (fun _ => false) m kept_ to_coherence cell_image type_image T rowsT). intros k ix' r' s e. discriminate. Qed.
End NoExtra.
End Natural.
