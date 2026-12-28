(* The coherence rule for ≡, with any condition on what is left after
   contraction, does not see definitions: a row computed from mapped
   data is the mapped row (Core/Definitions.v, [natural]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Maps Core.CellsNatural Core.Contract Core.Variables Core.ContractPoint Core.ContractRun Core.ContractInduction.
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
Lemma map_ty_vars A : incl (ty_vars (map_ty m A)) (ty_vars A).
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; [apply incl_refl|..].
  2: { change (map_ty m (arrg B t u (S g))) with (directed_gap (reverse m (dim B)) (map_ty m B) (map_tm m t) (map_tm m u) (S g)). pose proof (proj1 map_vars t). pose proof (proj1 map_vars u). unfold directed_gap. intros x. destruct (reverse m (dim B)); cbn [ty_vars]; rewrite !in_app_iff; intuition. }
  - change (map_ty m (arr B t u)) with (directed (reverse m (dim B)) (map_ty m B) (map_tm m t) (map_tm m u)). pose proof (proj1 map_vars t). pose proof (proj1 map_vars u). unfold directed. intros x. destruct (reverse m (dim B)); cbn [ty_vars]; rewrite !in_app_iff; intuition.
  - change (map_ty m (eqv B t u)) with (directed_eqv (reverse m (dim B)) (map_ty m B) (map_tm m t) (map_tm m u)). pose proof (proj1 map_vars t). pose proof (proj1 map_vars u). unfold directed_eqv. intros x. destruct (reverse m (dim B)); cbn [ty_vars]; rewrite !in_app_iff; intuition.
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
  apply syntax_ind; intros; gap_cases; cbn [subst_ty subst_tm compose mixed_ty mixed_tm mixed_sub] in *; try discriminate; parts; rewrite ?andb_true_iff; auto. now apply mixed_at.
Qed.
Lemma mixed_arguments (f : nat -> Tm K) l : (forall i, mixed_tm cell same (f i) = true) -> mixed_sub cell same (arguments (map f l)) = true.
Proof. intros all. induction l as [|i l IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. change (mixed_sub cell same (arguments (map f l)) && mixed_tm cell same (f i) = true). now rewrite IH, all. Qed.
Lemma mixed_snoc s t : mixed_sub cell same (sub_extend s t) = mixed_sub cell same s && mixed_tm cell same t. Proof. reflexivity. Qed.
Lemma mixed_boundary_at mid A : mixed_ty cell same A = true -> mixed_sub cell same (snd (sphere_at mid A)) = true.
Proof using.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid h; [reflexivity|..]; sphere_cases IH mid B t; cbn [fst snd] in *; simpl in h |- *;
    rewrite ?andb_true_iff, ?orb_true_iff in *; repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto; apply IH; simpl; rewrite ?andb_true_iff; repeat split; auto.
Qed.
Lemma mixed_boundary A : mixed_ty cell same A = true -> mixed_sub cell same (boundary A) = true. Proof. apply mixed_boundary_at. Qed.
Lemma mixed_coherence r D A s : mixed_sub cell same s = true -> mixed_tm cell same (coherence cell r D A s) = true.
Proof. intros h. unfold coherence. destruct (option_map arranged (contract r all D)) as [[[G k] l]|]; cbn; [|exact h]. unfold is_plain. now rewrite name_refl. Qed.
Lemma mixed_refl B u : mixed_ty cell same B = true -> mixed_tm cell same u = true -> mixed_tm cell same (refl_ cell B u) = true.
Proof. intros b t. unfold refl_. cbn [refl_at]. apply mixed_coherence. rewrite mixed_snoc. now rewrite mixed_boundary, t. Qed.
Lemma mixed_set n y u : mixed_tm cell same u = true -> mixed_sub cell same (set_var n y u) = true.
Proof. intros h. apply mixed_arguments. intros i. destruct (Nat.eqb i y); [exact h|reflexivity]. Qed.
Lemma gone_end_of chosen (a b : Tm K) y u : gone_end chosen a b = Some (y, u) -> (a = var y /\ b = u) \/ (b = var y /\ a = u).
Proof.
  destruct a as [x| |], b as [z| |]; cbn [gone_end]; try discriminate; try (intros [= <- <-]; auto). destruct (if Bool.eqb _ _ then _ else _); intros [= <- <-]; auto.
Qed.
Lemma take_parts r chosen (D : Ctx K) s c s' : take r chosen D s c = Some s' -> exists B a b y u, subst_ty (entry D c) s = eqv B a b /\ gone_end chosen a b = Some (y, u) /\ is_in y (tm_vars u) = false /\ is_in c (ty_vars (eqv B a b)) = false /\ s' = compose s (step r (len D) y c B u).
Proof.
  unfold take. destruct (subst_ty (entry D c) s) as [|B a b|B a b]; try discriminate. destruct (gone_end chosen a b) as [[y u]|] eqn:e; [|discriminate]. destruct (_ || _) eqn:o; [discriminate|]. apply orb_false_iff in o as [o1 o2]. intros [= <-]. exists B, a, b, y, u. auto.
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
  apply syntax_ind; intros; gap_cases; cbn [subst_ty subst_tm compose mixed_ty_with mixed_tm_with mixed_sub_with] in *; try discriminate; parts; rewrite ?andb_true_iff; auto. now apply mixed_at_w.
Qed.
Lemma mixed_arguments_w (f : nat -> Tm K) l : (forall i, mixed_tm_with cell same extra (f i) = true) -> mixed_sub_with cell same extra (arguments (map f l)) = true.
Proof. intros all. induction l as [|i l IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. change (mixed_sub_with cell same extra (arguments (map f l)) && mixed_tm_with cell same extra (f i) = true). now rewrite IH, all. Qed.
Lemma mixed_snoc_w s t : mixed_sub_with cell same extra (sub_extend s t) = mixed_sub_with cell same extra s && mixed_tm_with cell same extra t. Proof. reflexivity. Qed.
Lemma mixed_boundary_w_at mid A : mixed_ty_with cell same extra A = true -> mixed_sub_with cell same extra (snd (sphere_at mid A)) = true.
Proof using.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid h; [reflexivity|..]; sphere_cases IH mid B t; cbn [fst snd] in *; simpl in h |- *;
    rewrite ?andb_true_iff, ?orb_true_iff in *; repeat match goal with h : _ /\ _ |- _ => destruct h end; repeat split; auto; apply IH; simpl; rewrite ?andb_true_iff, ?orb_true_iff; repeat split; auto.
Qed.
Lemma mixed_boundary_w A : mixed_ty_with cell same extra A = true -> mixed_sub_with cell same extra (boundary A) = true. Proof. apply mixed_boundary_w_at. Qed.
Lemma mixed_coherence_w r D A s : mixed_sub_with cell same extra s = true -> mixed_tm_with cell same extra (coherence cell r D A s) = true.
Proof. intros h. unfold coherence. destruct (option_map arranged (contract r all D)) as [[[G k] l]|]; cbn; [|exact h]. unfold is_plain. now rewrite name_refl. Qed.
Lemma mixed_refl_w B u : mixed_ty_with cell same extra B = true -> mixed_tm_with cell same extra u = true -> mixed_tm_with cell same extra (refl_ cell B u) = true.
Proof. intros b t. unfold refl_. cbn [refl_at]. apply mixed_coherence_w. rewrite mixed_snoc_w. now rewrite mixed_boundary_w, t. Qed.
Lemma mixed_set_w n y u : mixed_tm_with cell same extra u = true -> mixed_sub_with cell same extra (set_var n y u) = true.
Proof. intros h. apply mixed_arguments_w. intros i. destruct (Nat.eqb i y); [exact h|reflexivity]. Qed.
Lemma mixed_entry_w (D : Ctx K) c : mixed_ctx_with cell same extra D = true -> mixed_ty_with cell same extra (entry D c) = true.
Proof. unfold entry. induction D as [|D IH A]; cbn [mixed_ctx_with lookup]; [reflexivity|]. intros h. parts. destruct (Nat.eqb c (len D)); auto. Qed.
Lemma mixed_step_w n y c B u : mixed_ty_with cell same extra B = true -> mixed_tm_with cell same extra u = true -> mixed_sub_with cell same extra (step (refl_ cell) n y c B u) = true.
Proof.
  intros mB mu. unfold step, put. apply mixed_arguments_w. intros i. destruct (Nat.eqb i c); [|destruct (Nat.eqb i y); [exact mu|reflexivity]]. apply mixed_refl_w; [|exact mu]. apply mixed_subst_w; [exact mB|now apply mixed_set_w].
Qed.
Lemma mixed_reduce_w chosen D fuel : mixed_ctx_with cell same extra D = true -> forall s s', mixed_sub_with cell same extra s = true -> reduce (refl_ cell) chosen fuel D s = Some s' -> mixed_sub_with cell same extra s' = true.
Proof.
  intros mD. induction fuel as [|fuel IH]; intros s s' ms; cbn [reduce]; destruct (next chosen D s) as [c|]; try discriminate; try (intros [= <-]; exact ms).
  destruct (take _ _ _ _ _) as [s1|] eqn:t; [|discriminate]. apply IH. apply take_parts in t as (B & a & b & y & u & e & g & _ & _ & ->). pose proof (proj1 mixed_subst_w _ _ (mixed_entry_w D c mD) ms) as m1. rewrite e in m1. cbn [mixed_ty_with] in m1. parts.
  apply mixed_subst_w; [exact ms|]. apply mixed_step_w; [assumption|]. apply gone_end_of in g as [[_ <-]|[_ <-]]; assumption.
Qed.
Lemma mixed_ids_w n : mixed_sub_with cell same extra (ids n) = true. Proof. induction n as [|n IH]; [reflexivity|]. change (mixed_sub_with cell same extra (sub_extend (ids n) (var n)) = true). now rewrite mixed_snoc_w, IH. Qed.
Lemma mixed_contraction_w chosen D G k l : mixed_ctx_with cell same extra D = true -> contraction cell chosen D = Some (G, k, l) -> mixed_sub_with cell same extra k = true.
Proof.
  intros h c. apply contract_names in c as (s & xs & r & _ & _ & _ & -> & _). apply mixed_subst_w; [exact (mixed_reduce_w _ _ _ h _ _ (mixed_ids_w _) r)|now apply mixed_arguments_w].
Qed.
End MixedWith.
Lemma mixed_contraction chosen D G k l : mixed_ctx cell same D = true -> contraction cell chosen D = Some (G, k, l) -> mixed_sub cell same k = true.
Proof. rewrite <- mixed_none_ctx, <- (proj2 (mixed_none cell same)). apply mixed_contraction_w. Qed.

(* Contraction commutes with every map that commutes with refl_, brings in no
   variables, and sends no other term to a variable. A map may reverse the types
   t ≡ u: the end that goes is the same. *)
Definition is_eqv (A : Ty K) : bool := match A with eqv _ _ _ => true | _ => false end.
Section Commute.
Context (m : @table_map K K) (free : forall t, incl (tm_vars (map_tm m t)) (tm_vars t)) (free_ty : forall A, incl (ty_vars (map_ty m A)) (ty_vars A)).
Context (solid : forall t, is_var (map_tm m t) = is_var t).
Context (fine : Tm K -> Prop) (fine_before : forall t s, fine (subst_tm t s) -> fine t).
(* The types refl is taken at, closed under substitution and under the type of ≡ *)
Context (good : Ty K -> Prop) (good_subst : forall B s, good B -> good (subst_ty B s)) (good_eqv : forall B a b, good (eqv B a b) -> good B).
Hypothesis refl_map : forall B u, good B -> fine (refl_ cell B u) -> map_tm m (refl_ cell B u) = refl_ cell (map_ty m B) (map_tm m u).
Fixpoint all_fine (s : Sub K) : Prop := match s with sub_empty => True | sub_extend s t => all_fine s /\ fine t end.
Lemma all_fine_before r s : all_fine (compose r s) -> all_fine r.
Proof. induction r as [|r IH t]; cbn; [auto|]. intros [a b]. split; [auto|]. now apply fine_before in b. Qed.
Lemma fine_at s i : all_fine s -> i < sub_len s -> fine (sub_lookup s i).
Proof. induction s as [|s IH t]; cbn [sub_len sub_lookup all_fine]; [lia|]. intros [a b] h. destruct (Nat.eqb_spec i (sub_len s)); [exact b|apply IH; [exact a|lia]]. Qed.
Lemma map_set n y u : map_sub m (set_var n y u) = set_var n y (map_tm m u).
Proof. unfold set_var. rewrite map_arguments, map_map. f_equal. apply map_ext. intros i. now destruct (Nat.eqb i y). Qed.
Lemma eqv_map A t u : map_ty m (eqv A t u) = if reverse m (dim A) then eqv (map_ty m A) (map_tm m u) (map_tm m t) else eqv (map_ty m A) (map_tm m t) (map_tm m u).
Proof. reflexivity. Qed.
Lemma arr_map A t u : map_ty m (arr A t u) = if reverse m (dim A) then arr (map_ty m A) (map_tm m u) (map_tm m t) else arr (map_ty m A) (map_tm m t) (map_tm m u).
Proof. reflexivity. Qed.
Lemma gap_map A t u g : map_ty m (arrg A t u (S g)) = if reverse m (dim A) then arrg (map_ty m A) (map_tm m u) (map_tm m t) (S g) else arrg (map_ty m A) (map_tm m t) (map_tm m u) (S g).
Proof. reflexivity. Qed.
Lemma dim_kept A : dim (map_ty m A) = dim A.
Proof. induction A as [|B IH t u [|g]|B IH t u]; [reflexivity|..]; [rewrite arr_map|rewrite gap_map|rewrite eqv_map]; destruct (reverse m (dim B)); cbn [dim]; now rewrite IH. Qed.
Lemma eqv_kept A : is_eqv (map_ty m A) = is_eqv A.
Proof.
  destruct A as [|B t u [|g]|B t u]; [reflexivity|rewrite arr_map|rewrite gap_map|rewrite eqv_map]; now destruct (reverse m (dim B)).
Qed.
Lemma lookup_map (D : Ctx K) c : lookup (map_ctx m D) c = option_map (map_ty m) (lookup D c).
Proof. induction D as [|D IH A]; [reflexivity|]. change (map_ctx m (extend D A)) with (extend (map_ctx m D) (map_ty m A)). cbn [lookup]. rewrite map_len, IH. now destruct (Nat.eqb c (len D)). Qed.
Lemma entry_map (D : Ctx K) c : entry (map_ctx m D) c = map_ty m (entry D c).
Proof. unfold entry. rewrite lookup_map. now destruct (lookup D c). Qed.
Lemma sub_lookup_map s i : sub_lookup (map_sub m s) i = map_tm m (sub_lookup s i).
Proof. induction s as [|s IH t]; [reflexivity|]. change (map_sub m (sub_extend s t)) with (sub_extend (map_sub m s) (map_tm m t)). cbn [sub_lookup]. rewrite map_sub_len, IH. now destruct (Nat.eqb i (sub_len s)). Qed.
Lemma left_map s x : is_left (map_sub m s) x = is_left s x.
Proof. unfold is_left. rewrite sub_lookup_map. pose proof (solid (sub_lookup s x)) as h. destruct (sub_lookup s x) as [y| |]; [reflexivity|..]; now destruct (map_tm m _). Qed.
Lemma to_go_map chosen D s c : to_go chosen (map_ctx m D) (map_sub m s) c = to_go chosen D s c.
Proof.
  unfold to_go. rewrite left_map, lookup_map. do 2 f_equal. destruct (lookup D c) as [A|]; [|reflexivity]. pose proof (eqv_kept A) as h. cbn [option_map]. now destruct (map_ty m A), A.
Qed.
Lemma level_map D c : level (map_ctx m D) c = level D c.
Proof. unfold level. rewrite lookup_map. destruct (lookup D c); [apply dim_kept|reflexivity]. Qed.
Lemma next_map chosen D s : next chosen (map_ctx m D) (map_sub m s) = next chosen D s.
Proof.
  unfold next. rewrite map_len, (filter_ext _ _ (to_go_map chosen D s)). generalize (filter (to_go chosen D s) (seq 0 (len D))) as cs. induction cs as [|c cs IH]; [reflexivity|]. cbn [highest]. rewrite IH. destruct (highest D cs); [|reflexivity]. now rewrite !level_map.
Qed.
Lemma gone_end_sym chosen (a b : Tm K) : gone_end chosen a b = gone_end chosen b a.
Proof.
  destruct a as [x| |], b as [z| |]; try reflexivity. cbn [gone_end]. destruct (chosen x), (chosen z); cbn [Bool.eqb]; try reflexivity; destruct (Nat.ltb_spec x z), (Nat.ltb_spec z x); try reflexivity; try lia; now replace z with x by lia.
Qed.
Lemma gone_end_map chosen (a b : Tm K) : gone_end chosen (map_tm m a) (map_tm m b) = option_map (fun e => (fst e, map_tm m (snd e))) (gone_end chosen a b).
Proof.
  pose proof (solid a) as ha. pose proof (solid b) as hb. destruct a as [x| |], b as [z| |];
    [change (map_tm m (var x)) with (@var K x); change (map_tm m (var z)) with (@var K z); cbn [gone_end]; now destruct (if Bool.eqb _ _ then _ else _)|..]; cbn [gone_end option_map];
    repeat match goal with |- context [map_tm m (var ?x)] => change (map_tm m (var x)) with (@var K x) end; destruct (map_tm m _); try discriminate; try reflexivity; destruct (map_tm m _); try discriminate; reflexivity.
Qed.
Lemma step_map n y c B u : good B -> fine (refl_ cell (subst_ty B (set_var n y u)) u) -> map_sub m (step (refl_ cell) n y c B u) = step (refl_ cell) n y c (map_ty m B) (map_tm m u).
Proof.
  intros gB f. unfold step, put. rewrite map_arguments, map_map. f_equal. apply map_ext. intros i. destruct (Nat.eqb i c); [|now destruct (Nat.eqb i y)]. now rewrite refl_map, map_subst, map_set by first [exact f|now apply good_subst].
Qed.
Lemma not_in_map y (u : list nat) v : incl v u -> is_in y u = false -> is_in y v = false.
Proof. intros h e. destruct (is_in y v) eqn:g; [|reflexivity]. apply is_in_ok, h, is_in_ok in g. congruence. Qed.
Lemma take_map chosen D s c s' : good (entry D c) -> sub_len s = len D -> c < len D -> sub_lookup s c = var c -> take (refl_ cell) chosen D s c = Some s' -> all_fine s' -> take (refl_ cell) chosen (map_ctx m D) (map_sub m s) c = Some (map_sub m s').
Proof.
  intros gE L lc sc t f. apply take_parts in t as (B & a & b & y & u & e & g & o1 & o2 & ->).
  assert (gB : good B) by (apply (good_eqv B a b); rewrite <- e; now apply good_subst).
  assert (fr : fine (refl_ cell (subst_ty B (set_var (len D) y u)) u)).
  { pose proof (fine_at _ c f ltac:(rewrite compose_len; lia)) as h. rewrite compose_at, sc in h by lia. cbn [subst_tm] in h. unfold step in h. now rewrite put_at, Nat.eqb_refl in h by exact lc. }
  unfold take. rewrite entry_map, <- map_subst, e, eqv_map.
  assert (g' : gone_end chosen (map_tm m a) (map_tm m b) = Some (y, map_tm m u)) by (now rewrite gone_end_map, g).
  assert (o3 : is_in y (tm_vars (map_tm m u)) = false) by exact (not_in_map _ _ _ (free u) o1).
  assert (o4 : is_in c (ty_vars (map_ty m (eqv B a b))) = false) by exact (not_in_map _ _ _ (free_ty _) o2). rewrite eqv_map in o4.
  assert (k : compose (map_sub m s) (step (refl_ cell) (len (map_ctx m D)) y c (map_ty m B) (map_tm m u)) = map_sub m (compose s (step (refl_ cell) (len D) y c B u))) by (now rewrite map_len, map_compose, step_map).
  destruct (reverse m (dim B)); [rewrite gone_end_sym|]; now rewrite g', o3, o4, <- k.
Qed.
Lemma take_len r chosen (D : Ctx K) s c s' : take r chosen D s c = Some s' -> sub_len s' = sub_len s.
Proof. intros t. apply take_parts in t as (B & a & b & y & u & _ & _ & _ & _ & ->). apply compose_len. Qed.
Lemma reduce_map chosen D fuel : (forall c B a b, chosen c = true -> lookup D c = Some (eqv B a b) -> good (eqv B a b)) -> forall s s', sub_len s = len D -> reduce (refl_ cell) chosen fuel D s = Some s' -> all_fine s' ->
  all_fine s /\ reduce (refl_ cell) chosen fuel (map_ctx m D) (map_sub m s) = Some (map_sub m s').
Proof.
  intros gD. induction fuel as [|fuel IH]; intros s s' L; cbn [reduce]; rewrite next_map; pose proof (next_ok chosen D s) as nx; destruct (next chosen D s) as [c|]; try discriminate; try (intros [= <-] f; now split).
  destruct (take _ _ _ _ _) as [s1|] eqn:t; [|discriminate]. intros h f. destruct (IH s1 s' ltac:(now rewrite (take_len _ _ _ _ _ _ t)) h f) as [f1 h1]. split.
  - pose proof t as t'. apply take_parts in t' as (B & a & b & y & u & _ & _ & _ & _ & ->). exact (all_fine_before _ _ f1).
  - destruct nx as [lc [gc _]]. apply to_go_ok in gc as [ch [sc (B0 & a0 & b0 & lk)]].
    assert (ge : good (entry D c)) by (unfold entry; rewrite lk; exact (gD c B0 a0 b0 ch lk)). now rewrite (take_map chosen D s c s1 ge L lc sc t f1).
Qed.
Lemma map_ids n : map_sub m (ids n) = ids n.
Proof. induction n as [|n IH]; [reflexivity|]. change (sub_extend (map_sub m (ids n)) (var n) = sub_extend (ids n) (var n)). now rewrite IH. Qed.
Theorem contraction_commutes chosen D G k l : (forall c B a b, chosen c = true -> lookup D c = Some (eqv B a b) -> good (eqv B a b)) -> contraction cell chosen D = Some (G, k, l) -> all_fine k ->
  contraction cell chosen (map_ctx m D) = Some (map_ctx m G, map_sub m k, l).
Proof.
  intros gD. unfold contraction, contract. destruct (reduce _ _ _ D _) as [s|] eqn:r; [|discriminate]. intros [= <- <- <-] ok. apply all_fine_before in ok.
  destruct (reduce_map chosen D _ gD _ _ (ids_len _) r ok) as [_ r']. rewrite map_ids in r'. rewrite map_len, r'.
  assert (e : left_over (map_ctx m D) (map_sub m s) = left_over D s) by (unfold left_over; rewrite map_len; apply filter_ext; intros x; apply left_map). rewrite e.
  set (new := arguments _). assert (n' : map_sub m new = new) by (unfold new; rewrite map_arguments, map_map; reflexivity).
  rewrite map_context, map_map, map_compose, n'. do 4 f_equal. apply map_ext. intros x. now rewrite entry_map, map_subst, map_compose, n'.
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
(* No term but a variable goes to a variable. *)
Hypothesis solid_image : forall k ix0 ix n t, tm_image m k ix0 ix = Some (n, t) -> is_var t = false.
Lemma map_arr A t u : map_ty m (arr A t u) = arr (map_ty m A) (map_tm m t) (map_tm m u).
Proof. change (directed (reverse m (dim A)) (map_ty m A) (map_tm m t) (map_tm m u) = arr (map_ty m A) (map_tm m t) (map_tm m u)). now rewrite kept_. Qed.
Lemma map_eqv A t u : map_ty m (eqv A t u) = eqv (map_ty m A) (map_tm m t) (map_tm m u).
Proof. change (directed_eqv (reverse m (dim A)) (map_ty m A) (map_tm m t) (map_tm m u) = eqv (map_ty m A) (map_tm m t) (map_tm m u)). now rewrite kept_. Qed.
Lemma map_arrg A t u g : map_ty m (arrg A t u g) = arrg (map_ty m A) (map_tm m t) (map_tm m u) g.
Proof. destruct g as [|g]; [apply map_arr|]. change (directed_gap (reverse m (dim A)) (map_ty m A) (map_tm m t) (map_tm m u) (S g) = arrg (map_ty m A) (map_tm m t) (map_tm m u) (S g)). now rewrite kept_. Qed.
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
(* no coherence over the empty context *)
Hypothesis paste_empty : pasting K T empty = false.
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
  destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty.
  destruct (full_contraction cell D) as [[[G k] l]|] eqn:c; [|discriminate]. destruct (_ && _) eqn:e; [|discriminate]. intros [= <-]. unfold given. cbn [premises arity result all_fixed fixed].
  intros [[fD fA] [[fG fk] _]]. apply andb_true_iff in e as [e1 e]. apply andb_true_iff in e as [e2 e]. apply andb_true_iff in e as [e3 e]. apply andb_true_iff in e as [mD e]. apply andb_true_iff in e as [mG e]. apply andb_true_iff in e as [mA _].
  apply (eqb_sound K same name_sound) in e1, e2, e3. subst A0 keep G0. destruct (full_ok _ _ _ _ _ c) as (G' & k' & l' & c' & ek & ys & xs & _ & _ & _ & el & _).
  assert (mk : mixed_sub_with cell same extra k = true) by (rewrite ek; apply mixed_subst_w; [exact (mixed_contraction_w extra _ _ _ _ _ mD c')|now apply mixed_arguments_w]). pose proof (fk mk) as fk'.
  split.
  2: { change (map_row m _) with {| premises := [is_sub (map_ctx m G) (map_sub m k) (map_ctx m D)]; arity := map_ctx m D; result := map_ty m A |}. now rewrite (fD mD), (fA mA), fk', (fG mG). }
  match goal with |- map_data m (d_ctx D [] (d_ty A (d_ctx G [] (d_ty ?A0 (d_sub ?l d_nil))))) = _ =>
    change (d_ctx (map_ctx m D) [] (d_ty (map_ty m A) (d_ctx (map_ctx m G) [] (d_ty (map_ty m A0) (d_sub (map_sub m l) d_nil)))) = index D A G A0 l) end.
  rewrite (fD mD), map_subst, (fA mA), fk', (fG mG).
  replace (map_sub m l) with l; [reflexivity|]. rewrite el, map_arguments, map_map. reflexivity.
Qed.
Fixpoint typed_ctx G (d : ok_ctx K T G) {struct d} : mixed_ctx_with cell same extra G = true -> map_ctx m G = G
with typed_ty G A (d : ok_ty K T G A) {struct d} : mixed_ty_with cell same extra A = true -> map_ty m A = A
with typed_tm G t A (d : ok_tm K T G t A) {struct d} : mixed_tm_with cell same extra t = true -> map_tm m t = t
with typed_sub G s D (d : ok_sub K T G s D) {struct d} : mixed_sub_with cell same extra s = true -> map_sub m s = s
with typed_premise p (d : ok_premise K T p) {struct d} : fixed p
with typed_all hs (d : ok_all K T hs) {struct d} : all_fixed hs.
Proof.
  - destruct d; cbn [mixed_ctx_with map_ctx]; [reflexivity|]. intros h. parts. f_equal; eauto.
  - destruct d as [|G A t u ? a b c|G A t u a b c|G A t u g ? a b c]; cbn [mixed_ty_with]; [reflexivity|..]; intros h;
      apply andb_true_iff in h as [h1 h]; apply andb_true_iff in h as [h2 h3]; [rewrite map_arr|rewrite map_eqv|rewrite map_arrg];
      now rewrite (typed_ty _ _ a h1), (typed_tm _ _ _ b h2), (typed_tm _ _ _ c h3).
  - destruct d as [|G D A t u s pas pc pt side wd ty args|G k ix r s found all args]; [reflexivity|..].
    + cbn [mixed_tm_with]. intros h. destruct (straight_deep m kept_ to_coherence) as [fty [_ [cx _]]].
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
(* and that it is not the failure value of [coherence] (Contract.v) *)
Definition settled (t : Tm K) : Prop := match t with
  | former k ix s => k = cell plain_name -> map_data m ix = ix /\ exists r, rows plain_name ix = Some r
  | coh empty _ _ => False | _ => True end.
Local Notation all_settled := (all_fine settled).
Lemma typed_settled G t A : ok_tm K T G t A -> settled t.
Proof.
  intros d. destruct d as [|G D A0 t u s pas pc pt side wd ty args|G k ix r s found all args]; cbn; auto.
  - destruct D; [|exact I]. rewrite paste_empty in pas. discriminate.
  - intros ->. rewrite rowsT in found. split; [|now exists r]. exact (proj1 (index_fixed ix r found (typed_all _ all))).
Qed.
Lemma sub_settled G s D : ok_sub K T G s D -> all_settled s.
Proof. induction 1; cbn; [exact I|]. split; [assumption|]. eapply typed_settled; eassumption. Qed.
End Typed.
Local Notation all_settled := (all_fine settled).
Lemma settled_before t s : settled (subst_tm t s) -> settled t. Proof. now destruct t. Qed.
(* A map keeps the shape of A when it fixes A's generic type (CellsNatural.v, fixed_plain) *)
Lemma shape_map A : map_ty m (generic A) = generic A ->
  poles (map_ty m A) = poles A /\ generic (map_ty m A) = generic A /\ boundary (map_ty m A) = map_sub m (boundary A) /\ dim (map_ty m A) = dim A.
Proof.
  intros g. pose proof (fixed_plain m kept_ A g) as pl. pose proof (fixed_poles m kept_ A g) as p.
  rewrite (map_poles m kept_ to_coherence A pl), (map_generic m kept_ to_coherence A pl), (map_boundary m kept_ to_coherence A pl). repeat split; auto.
  rewrite <- (generic_dim (map_ty m A)), (map_generic m kept_ to_coherence A pl), g. apply generic_dim.
Qed.
(* A settled coherence keeps its context *)
Lemma context_fixed r D A s : settled (coherence cell r D A s) -> map_ctx m D = D.
Proof.
  unfold coherence. destruct (option_map arranged (contract r all D)) as [[[G0 k] l]|]; cbn [settled].
  - intros h. destruct (h eq_refl) as [e _]. unfold index in e. now injection e.
  - intros [].
Qed.
Lemma row_arity ix r : rows plain_name ix = Some r -> forall D A G0 A0 l, ix = index D A G0 A0 l -> arity r = D.
Proof.
  intros found D A G0 A0 l ->. unfold index in found. cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found.
  destruct (full_contraction cell D) as [[[? ?] ?]|]; [|discriminate]. destruct (_ && _); [|discriminate]. now injection found as <-.
Qed.
Lemma map_coherence r D A s : settled (coherence cell r D A s) -> sub_len s = len D -> map_tm m (coherence cell r D A s) = coherence cell r D A (map_sub m s).
Proof.
  unfold coherence. destruct (option_map arranged (contract r all D)) as [[[G k] l]|].
  - intros [e [r0 found]]; [reflexivity|]. intros length. rewrite (map_row_former plain_name _ _ r0); [now rewrite e|now rewrite e|].
    now rewrite (row_arity _ _ found _ _ _ _ _ eq_refl).
  - intros [].
Qed.
Lemma map_refl B u : settled (refl_ cell B u) -> map_tm m (refl_ cell B u) = refl_ cell (map_ty m B) (map_tm m u).
Proof.
  intros h. assert (gB : map_ty m (generic B) = generic B) by (unfold refl_ in h; cbn [refl_at] in h; apply context_fixed in h; now injection h).
  destruct (shape_map B gB) as [p [g [b d]]]. unfold refl_. rewrite d. cbn [refl_at]. rewrite p, g, b.
  rewrite map_coherence; [reflexivity|exact h|]. cbn [sub_len len]. now rewrite boundary_len.
Qed.
(* A term that is no variable stays none, if no head is mapped to a variable. *)
Lemma solid t : is_var (map_tm m t) = is_var t.
Proof.
  destruct t as [i|D A s|k ix s]; [reflexivity|change (is_var (coh_image m D A (map_ctx m D) (map_ty m A) (map_sub m s)) = false); now rewrite to_coherence|].
  change (is_var (put_tm (tm_image m k ix (map_data m ix)) (map_sub m s)) = false). unfold put_tm. destruct (tm_image m k ix (map_data m ix)) as [[n t]|] eqn:e; [|reflexivity]. destruct (_ && _); [|reflexivity]. apply still_no_var. exact (solid_image _ _ _ _ _ e).
Qed.
(* So contraction commutes with the map. *)
Theorem contraction_map chosen D G k l : contraction cell chosen D = Some (G, k, l) -> all_settled k ->
  contraction cell chosen (map_ctx m D) = Some (map_ctx m G, map_sub m k, l).
Proof.
  apply (contraction_commutes m (proj1 (map_vars m to_coherence)) (map_ty_vars m to_coherence) solid settled settled_before (fun _ => True) (fun _ _ _ => I) (fun _ _ _ _ => I)).
  - intros B u _. apply map_refl.
  - intros; exact I.
Qed.

Lemma map_arrow_of B a b c : settled (arrow_of cell B a b c) -> map_tm m (arrow_of cell B a b c) = arrow_of cell (map_ty m B) (map_tm m a) (map_tm m b) (map_tm m c).
Proof.
  intros h. assert (gB : map_ty m (generic B) = generic B) by (unfold arrow_of, coh_ in h; apply context_fixed in h; now injection h).
  destruct (shape_map B gB) as [p [g [bo _]]]. unfold arrow_of, coh_. rewrite p, g, bo. rewrite map_coherence; [reflexivity|exact h|].
  cbn [sub_len len]. now rewrite boundary_len.
Qed.
Lemma star_map A : eqb_ty K same A star = false -> eqb_ty K same (map_ty m A) star = false.
Proof. destruct A; try discriminate; intros _; [rewrite map_arrg|rewrite map_eqv]; reflexivity. Qed.
Theorem coh_natural_with (T : table K) (rowsT : forall ix, term_rows K T (cell plain_name) ix = rows plain_name ix) (paste_empty : pasting K T empty = false)
  (extra_fixed : forall k ix r s, extra k = true -> term_rows K T k ix = Some r -> sub_len s = len (arity r) ->
     map_tm m (former k ix s) = former k ix (map_sub m s)) c ix r :
  rows c ix = Some r -> ok_all K T (given r) -> rows c (map_data m ix) = Some (map_row m r).
Proof.
  intros found all. destruct c as [|co|co|co].
  - destruct (index_fixed ix r found (typed_all T rowsT extra_fixed _ all)) as [-> ->]. exact found.
  - destruct ix as [|D ls [| |A [|G0 [|? ?] [|P [|? ?] [| |B [| | |b [| | | |q [| | | |]]|]| |]| | |]| | |]| |]| | |]; try discriminate.
    cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found. destruct (contraction cell (marked ls) D) as [[[G k] l]|] eqn:c; [|discriminate].
    destruct (_ && _) eqn:e; [|discriminate]. apply andb_true_iff in e as [e1 e]. apply andb_true_iff in e as [e2 e]. apply andb_true_iff in e as [e4 e5]. apply andb_true_iff in e5 as [lC e5].
    apply (eqb_sound K same name_sound) in e1, e2. subst G. apply negb_true_iff in e4. pose proof (star_map A e4) as f4.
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
    { intros co'. unfold via_ix. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite c', f4, <- !map_subst, e2, (proj1 (proj2 (proj2 (eqb_refl K same name_refl)))), (proj1 (eqb_refl K same name_refl)).
      assert (still : is_pattern cell same (map_ctx m P) (map_tm m b) = true) by (rewrite fb; unfold is_pattern in *; now rewrite map_len).
      assert (lC' : listed (map_ctx m D) ls = true).
      { rewrite <- lC. apply listed_same; [apply map_len|]. intros x. unfold eqv_entry. rewrite lookup_map. destruct (lookup D x) as [[| |]|]; cbn [option_map]; rewrite ?map_arrg, ?map_eqv; reflexivity. }
      rewrite lC', still. reflexivity. }
    rewrite row. injection found as <-. destruct co; [|reflexivity]. cbn zeta. unfold map_row. cbn [premises arity result map]. rewrite map_eqv, map_subst, map_subst_tm.
    erewrite (map_row_former (via_name false)); [reflexivity|exact (row false)|]. cbn [arity]. now rewrite map_len.
  - destruct ix as [| |G [| | | |]| |]; try discriminate. cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found. destruct (_ && _) eqn:e; [|discriminate]. injection found as <-.
    pose proof e as e'. apply andb_true_iff in e as [e1 e2]. apply (eqb_sound K same name_sound) in e1.
    assert (lowG : low_gaps G = true).
    { unfold given in all. cbn [premises] in all. inversion all as [|? ? _ rest]; subst. inversion rest as [|? ? one _]; subst. inversion one; subst. match goal with h : ok_ty K T (poles G) G |- _ => exact (low_of_arrows T _ _ e2 h) end. }
    destruct (low_fixed m kept_ G lowG) as [p g].
    assert (fG : map_ty m G = G) by (rewrite <- e1; exact g). change (map_data m (d_ty G d_nil)) with (d_ty (map_ty m G) d_nil). rewrite fG. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite e'.
    assert (whole : map_ctx m (inverse_ctx G) = inverse_ctx G) by (unfold inverse_ctx; now rewrite (map_data_ctx m kept_ to_coherence G (low_plain m G lowG)), fG).
    f_equal. unfold map_row. cbn [premises arity result map]. rewrite whole. change (map_premise m (is_ty (poles G) G)) with (is_ty (map_ctx m (poles G)) (map_ty m G)). rewrite p, fG.
    f_equal. destruct co; [|now rewrite map_eqv, fG]. rewrite map_eqv, map_arr, fG, map_arrow_of.
    + rewrite fG. erewrite (map_row_former (eqv_name false)).
      * change (map_data m (d_ty G d_nil)) with (d_ty (map_ty m G) d_nil). now rewrite fG, map_ids.
      * change (map_data m (d_ty G d_nil)) with (d_ty (map_ty m G) d_nil). rewrite fG. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite e'. reflexivity.
      * cbn [arity]. rewrite ids_len. unfold inverse_ctx, data_ctx. cbn [len]. lia.
    + inversion all as [|? ? one _]; subst. inversion one as [|? ? _ ty| |]; subst. cbn [result] in ty. inversion ty; subst. eapply typed_settled; eassumption.
  - destruct ix as [|D [|] [| |C [| | | |]| |]| | |]; try discriminate. cbn [coh_rows_with] in found. destruct (contractible same D) as [[[P B] u]|] eqn:c; [|discriminate].
    destruct (negb (eqb_ty K same C star)) eqn:s; [|discriminate]. apply negb_true_iff in s. pose proof (star_map C s) as s'. apply (contractible_sound same name_sound) in c as [inu [d ->]].
    set (C0 := subst_ty C (start cell P B u)) in *.
    assert (mu : tm_in (len (map_ctx m P)) (map_tm m u) = true).
    { rewrite map_len. apply (proj1 (proj2 vars_below)). apply (proj1 (proj2 vars_below)) in inu. rewrite Forall_forall in *. intros x hx. apply inu. exact (proj1 (map_vars m to_coherence) u x hx). }
    assert (mD : map_ctx m (pair_ctx d P B u) = pair_ctx d (map_ctx m P) (map_ty m B) (map_tm m u)).
    { change (extend (extend (map_ctx m P) (map_ty m B)) (map_ty m (towards d (len P) B u)) = pair_ctx d (map_ctx m P) (map_ty m B) (map_tm m u)).
      unfold pair_ctx, towards. rewrite map_len. destruct d; now rewrite map_eqv. }
    assert (ms : map_sub m (start cell P B u) = start cell (map_ctx m P) (map_ty m B) (map_tm m u)).
    { assert (d1 : ok_sub K T P (start cell P B u) (pair_ctx d P B u)) by (destruct co; injection found as <-; inversion all as [|? ? _ a1]; inversion a1 as [|? ? _ a2]; inversion a2 as [|? ? a3 _]; inversion a3; assumption).
      apply (sub_settled T rowsT paste_empty extra_fixed) in d1 as [_ f]. unfold start in *. change (sub_extend (sub_extend (map_sub m (ids (len P))) (map_tm m u)) (map_tm m (refl_ cell B u)) = sub_extend (sub_extend (ids (len (map_ctx m P))) (map_tm m u)) (refl_ cell (map_ty m B) (map_tm m u))).
      now rewrite (map_refl _ _ f), map_len, map_ids. }
    assert (mC : map_ty m C0 = subst_ty (map_ty m C) (start cell (map_ctx m P) (map_ty m B) (map_tm m u))) by (unfold C0; now rewrite map_subst, ms).
    change (map_data m (d_ctx (pair_ctx d P B u) [] (d_ty C d_nil))) with (con_ix (map_ctx m (pair_ctx d P B u)) (map_ty m C)).
    assert (row : forall co', rows (con_name co') (con_ix (map_ctx m (pair_ctx d P B u)) (map_ty m C)) =
      let given := [is_ty (map_ctx m (pair_ctx d P B u)) (map_ty m C); is_sub (map_ctx m P) (map_sub m (start cell P B u)) (map_ctx m (pair_ctx d P B u))] in
      Some (if co' then {| premises := given; arity := extend (map_ctx m P) (map_ty m C0);
          result := eqv (map_ty m C0) (former (cell (con_name false)) (con_ix (map_ctx m (pair_ctx d P B u)) (map_ty m C)) (sub_extend (map_sub m (start cell P B u)) (var (len P)))) (var (len P)) |}
        else {| premises := given; arity := extend (map_ctx m (pair_ctx d P B u)) (map_ty m C0); result := map_ty m C |})).
    { intros co'. unfold con_ix. cbn [coh_rows_with]. rewrite mD, (contractible_pair same name_refl _ _ _ _ mu), s', <- mD, mC, ms, map_len. now destruct co'. }
    rewrite row. injection found as <-. destruct co; [|reflexivity]. cbn zeta. unfold map_row. cbn [premises arity result map map_ctx]. rewrite map_eqv.
    change (d_ctx (pair_ctx d P B u) [] (d_ty C d_nil)) with (con_ix (pair_ctx d P B u) C). erewrite (map_row_former (con_name false)); [reflexivity|exact (row false)|].
    cbn [arity sub_len len]. unfold pair_ctx. cbn [len map_ctx]. rewrite start_len, map_len. lia.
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
Hypothesis solid_image : forall k ix0 ix n t, tm_image m k ix0 ix = Some (n, t) -> is_var t = false.
Theorem coh_natural (T : table K) (rowsT : forall ix, term_rows K T (cell plain_name) ix = rows0 plain_name ix) (paste_empty : pasting K T empty = false) c ix r :
  rows0 c ix = Some r -> ok_all K T (given r) -> rows0 c (map_data m ix) = Some (map_row m r).
Proof. apply (coh_natural_with (fun _ => false) m kept_ to_coherence cell_image solid_image T rowsT paste_empty). intros k ix' r' s e. discriminate. Qed.
End NoExtra.
End Natural.
