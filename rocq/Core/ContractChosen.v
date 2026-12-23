(* Contraction along a set of cells of type ≡ (the second form of the coherence
   rule displays such a set; the first form takes all cells): the order does not
   matter, and the computation finds a contraction when there is one.

   Core/Contract.v's computation takes the chosen cells of the highest dimension
   first, and of two variables it keeps a chosen one, or else the earlier one
   ([gone_end]). Here [run] is the same steps in any order.
   [chosen_contracts_iff]: the computation succeeds exactly when some order leaves
   no chosen cell, for any choice of the variable that goes that does not put a
   variable that is not chosen in place of a chosen one.
   [runs_agree]: all runs that leave no chosen cell have the same κ, and it is
   the computed one. [never_blocked]: if some run takes every chosen cell, then in
   every run every chosen cell that is left can be taken next. The condition is
   needed: with c, c' : a ≡ b and d : c ≡ c' all chosen, a run that takes d first
   ends, and one that takes c first is stuck at c' ([order_matters] in
   ContractExamples.v). On paper:
   notes/reviews/contraction-order-independence-2026-12-23.md. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.Eliminate.
Import ListNotations.

Section Chosen.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Local Notation refl_ := (refl_ cell).
Local Notation ok_ctx := (ok_ctx K T).
Context (D : Ctx K) (wD : ok_ctx D) (chosen : nat -> bool).
Local Notation n := (len D).
Local Notation iD := (ctx_scope K T D wD).
Local Notation eliminates := (eliminates cell D).
Local Notation kept_cell := (kept_cell D).
Local Notation keeps := (keeps D chosen).
Local Notation solved := (solved cell D).
Implicit Types (s k : Sub K) (hs hk : list nat) (c x y : nat).
Definition done s := forall c, chosen c = true -> ~ kept_cell s c.
Lemma to_go_cell s c : to_go chosen D s c = true <-> chosen c = true /\ kept_cell s c.
Proof. rewrite to_go_ok. unfold Eliminate.kept_cell. split; [intros (h0 & h & B & a & b & at_); split; [exact h0|now exists B, a, b]|intros (h0 & B & a & b & at_ & h); repeat split; auto; now exists B, a, b]. Qed.
Lemma next_done s : next chosen D s = None <-> done s.
Proof.
  split.
  - intros e c hc h. pose proof (next_ok chosen D s) as nx. rewrite e in nx. pose proof h as (B & a & b & at_ & _). specialize (nx c (lookup_below _ _ _ at_)). rewrite (proj2 (to_go_cell s c) (conj hc h)) in nx. discriminate nx.
  - intros h. apply next_none. intros c _. destruct (to_go chosen D s c) eqn:e; [|reflexivity]. apply to_go_cell in e as [hc e]. destruct (h c hc e).
Qed.
(* A step leaves fewer variables. *)
Lemma step_left s hs c B a b p q y : eliminates s hs -> lookup D c = Some (eqv B a b) -> two_ends a b p q -> sub_lookup s c = var c -> subst_tm p s = var y ->
  forall x, x < n -> is_left (compose s (step refl_ n y c (subst_ty B s) (subst_tm q s))) x = true -> is_left s x = true /\ x <> c.
Proof.
  intros e at_ ends kc py x lx h. destruct (elim_scope cell D iD s hs e) as [L [v _]]. destruct (cell_scope D iD _ _ _ _ at_) as [lc _]. destruct (ends_scope D iD _ _ _ _ _ _ at_ ends) as [sp sq].
  apply is_left_ok in h. rewrite compose_at in h by lia. destruct (var_before _ _ _ h) as [j [ej h']]. assert (lj : j < n) by (apply (v x j lx); rewrite ej; now left).
  rewrite step_at in h' by exact lj. destruct (Nat.eqb_spec j c) as [->|nc]; [pose proof (refl_no_var cell (subst_ty (subst_ty B s) (set_var n y (subst_tm q s))) (subst_tm q s)) as no; rewrite h' in no; discriminate no|].
  destruct (Nat.eqb_spec j y) as [->|ny].
  - assert (kx : sub_lookup s x = var x).
    { assert (hx : In x (tm_vars (subst_tm q s))) by (rewrite h'; now left). apply vars_here in hx as [i [h1 h2]]. apply (v i x); [exact (proj1 (in_scope _ _) sq i h1)|exact h2]. }
    split; [now apply is_left_ok|]. congruence.
  - injection h' as ->. split; [now apply is_left_ok|congruence].
Qed.
Lemma fewer s s' c : c < n -> is_left s c = true -> (forall x, x < n -> is_left s' x = true -> is_left s x = true /\ x <> c) -> length (left_over D s') < length (left_over D s).
Proof.
  intros lc hc h. unfold left_over. change (S (length (filter (is_left s') (seq 0 n))) <= length (filter (is_left s) (seq 0 n))). change (length (c :: filter (is_left s') (seq 0 n)) <= length (filter (is_left s) (seq 0 n))).
  apply NoDup_incl_length.
  - constructor; [|apply NoDup_filter, seq_NoDup]. intros i. apply filter_In in i as [i1 i2]. apply in_seq in i1. now destruct (h c ltac:(lia) i2).
  - intros x [<-|i]; [apply filter_In; split; [apply in_seq; lia|exact hc]|]. apply filter_In in i as [i1 i2]. pose proof i1 as i1'. apply in_seq in i1'. apply filter_In. split; [exact i1|]. now apply h; [lia|].
Qed.


(* The variable that stands for a class: a chosen one, or else the earliest *)
Definition better y x : bool := if Bool.eqb (chosen x) (chosen y) then Nat.leb y x else chosen y.
Definition tidy s := forall x y, x < n -> sub_lookup s x = var y -> better y x = true.
Lemma better_trans z y x : better z y = true -> better y x = true -> better z x = true.
Proof. unfold better. destruct (chosen x), (chosen y), (chosen z); cbn [Bool.eqb]; rewrite ?Nat.leb_le; auto; try discriminate; lia. Qed.
Lemma better_both y x : better y x = true -> better x y = true -> x = y.
Proof. unfold better. destruct (chosen x), (chosen y); cbn [Bool.eqb]; rewrite ?Nat.leb_le; try discriminate; lia. Qed.
Lemma tidy_keeps s : tidy s -> keeps s.
Proof. intros t x y lx e hx. specialize (t x y lx e). unfold better in t. rewrite hx in t. destruct (chosen y); [reflexivity|discriminate t]. Qed.
Lemma tidy_start : tidy (ids n).
Proof. intros x y lx e. rewrite ids_lookup in e. injection e as <-. unfold better. rewrite Bool.eqb_reflx. apply Nat.leb_refl. Qed.
Lemma gone_better (a b : Tm K) y z : gone_end chosen a b = Some (y, var z) -> better z y = true.
Proof.
  unfold better. destruct a as [i| |], b as [j| |]; cbn [gone_end]; try discriminate.
  destruct (chosen i) eqn:hi, (chosen j) eqn:hj; cbn [Bool.eqb]; try (destruct (Nat.ltb_spec i j)); intros [= <- <-]; rewrite ?hi, ?hj; cbn [Bool.eqb]; try reflexivity; apply Nat.leb_le; lia.
Qed.
Lemma tidy_step s hs c B (u : Tm K) y : eliminates s hs -> tidy s -> (forall z, u = var z -> better z y = true) -> tidy (compose s (step refl_ n y c (subst_ty B s) u)).
Proof.
  intros e t up x w lx h. destruct (elim_scope cell D iD s hs e) as [L [v _]]. rewrite compose_at in h by lia. destruct (var_before _ _ _ h) as [j [ej h']]. assert (lj : j < n) by (apply (v x j lx); rewrite ej; now left).
  rewrite step_at in h' by exact lj. destruct (Nat.eqb_spec j c) as [->|nc]; [pose proof (refl_no_var cell (subst_ty (subst_ty B s) (set_var n y u)) u) as no; rewrite h' in no; discriminate no|].
  destruct (Nat.eqb_spec j y) as [->|ny]; [apply (better_trans w y x (up w h')); now apply t|injection h' as ->; now apply t].
Qed.

(* The steps of the computation, in any order *)
Inductive run : Sub K -> list nat -> Prop :=
| run_start : run (ids n) []
| run_step s hs c s' : run s hs -> to_go chosen D s c = true -> take refl_ chosen D s c = Some s' -> run s' (c :: hs).
Lemma take_tidy s hs c s' : eliminates s hs -> tidy s -> take refl_ chosen D s c = Some s' -> tidy s'.
Proof.
  intros e t h. unfold take in h. destruct (subst_ty (entry D c) s) as [|B a b|B a b|] eqn:at_; try discriminate. destruct (gone_end chosen a b) as [[y u]|] eqn:g; [|discriminate]. destruct (_ || _); [discriminate|]. injection h as <-.
  destruct (entry D c) as [|B0 a0 b0|B0 a0 b0|]; try discriminate. cbn [subst_ty] in at_. injection at_ as <- _ _. apply (tidy_step s hs); auto. intros z ->. exact (gone_better a b y z g).
Qed.
Lemma run_elim s hs : run s hs -> eliminates s hs /\ tidy s /\ forall c, In c hs -> chosen c = true.
Proof.
  intros r. induction r as [|s hs c s' r (e & t & h) g tk]; [split; [constructor|split; [exact tidy_start|intros c []]]|]. apply to_go_ok in g as (hc & kc & _).
  split; [eapply take_step; [exact e|now apply is_left_ok|exact tk]|]. split; [now apply (take_tidy s hs c)|]. intros d [<-|i]; auto.
Qed.
Lemma reduce_run fuel : forall s hs s', run s hs -> reduce refl_ chosen fuel D s = Some s' -> exists hs', run s' hs' /\ done s'.
Proof.
  induction fuel as [|fuel IH]; intros s hs s' r; cbn [reduce]; pose proof (next_ok chosen D s) as nx; destruct (next chosen D s) as [c|] eqn:nx'; try discriminate; try (intros [= <-]; exists hs; split; [exact r|now apply next_done]; fail).
  destruct (take _ _ _ _ _) as [s1|] eqn:t; [|discriminate]. destruct nx as [_ [g _]]. exact (IH s1 (c :: hs) s' (run_step s hs c s1 r g t)).
Qed.

Section Against.
Context (k : Sub K) (hk : list nat) (ek : eliminates k hk) (hk_chosen : forall c, In c hk -> chosen c = true) (kk : keeps k) (none : done k).
Local Notation follows := (follows cell D k hk).
Local Notation twin_of := (twin_of cell D hk).
(* A chosen cell with a twin can be taken. *)
Lemma take_go s hs c B a b : eliminates s hs -> follows s hs -> lookup D c = Some (eqv B a b) -> sub_lookup s c = var c -> twin_of s c (eqv B a b) ->
  exists s', take refl_ chosen D s c = Some s' /\ eliminates s' (c :: hs) /\ follows s' (c :: hs) /\ length (left_over D s') < length (left_over D s).
Proof.
  intros e F at_ kc tw. destruct (never_stuck cell T D wD k hk ek s hs c B a b e F at_ kc tw) as [[p [q [y [ends py]]]] go].
  assert (it : exists p q y, two_ends a b p q /\ subst_tm p s = var y /\ gone_end chosen (subst_tm a s) (subst_tm b s) = Some (y, subst_tm q s)).
  { clear go. unfold two_ends in *. unfold gone_end. destruct (subst_tm a s) as [i| |] eqn:ea; destruct (subst_tm b s) as [j| |] eqn:eb;
      try (destruct ends as [[-> ->]|[-> ->]]; congruence); try (now (exists a, b, i; repeat split; auto; congruence)); try (now (exists b, a, j; repeat split; auto; congruence)).
    destruct (if Bool.eqb _ _ then _ else _); [exists b, a, j|exists a, b, i]; repeat split; auto; congruence. }
  clear p q y ends py. destruct it as (p & q & y & ends & py & ge). destruct (go p q y ends py) as (e' & F' & f1 & f2 & f3 & f4). eexists. split; [|split; [exact e'|split; [exact F'|]]].
  - unfold take, entry. rewrite at_. cbn [subst_ty]. rewrite ge.
    assert (out : forall z l, ~ In z l -> is_in z l = false) by (intros z l h; destruct (is_in z l) eqn:i; [apply is_in_ok in i; contradiction|reflexivity]). rewrite (out y _ f1), (out c); [reflexivity|].
    cbn [ty_vars]. rewrite !in_app_iff. intros [h|h]; [contradiction|]. assert (yv : ~ In c (tm_vars (subst_tm p s))) by (rewrite py; intros [h'|[]]; contradiction). destruct ends as [[-> ->]|[-> ->]]; tauto.
  - exact (fewer s _ c (lookup_below _ _ _ at_) (proj2 (is_left_ok s c) kc) (step_left s hs c B a b p q y e at_ ends kc py)).
Qed.
Lemma reduce_complete fuel : forall s hs, eliminates s hs -> tidy s -> (forall c, In c hs -> chosen c = true) -> follows s hs -> length (left_over D s) <= fuel ->
  exists s' hs', reduce refl_ chosen fuel D s = Some s' /\ eliminates s' hs' /\ tidy s' /\ (forall c, In c hs' -> chosen c = true) /\ follows s' hs'.
Proof.
  induction fuel as [|fuel IH]; intros s hs e t ch F small; cbn [reduce]; pose proof (next_ok chosen D s) as nx; destruct (next chosen D s) as [c|] eqn:nx'; try (exists s, hs; repeat (split; auto); fail); destruct nx as [lc [g top]].
  - exfalso. assert (i : In c (left_over D s)) by (apply filter_In; split; [apply in_seq; lia|]; apply to_go_ok in g; now apply is_left_ok). destruct (left_over D s); [destruct i|cbn in small; lia].
  - apply to_go_cell in g as [hc g]. pose proof g as (B & a & b & at_ & kc).
    assert (R : ready D chosen s c (eqv B a b)) by (apply ready_top; auto; intros d hd kd; apply top; [destruct kd as (? & ? & ? & kd & _); now apply lookup_below in kd|now apply to_go_cell]).
    assert (tw : twin_of s c (eqv B a b)) by (apply (twin cell T rows D wD chosen k hk ek hk_chosen kk none s hs c); auto using tidy_keeps; now exists B, a, b).
    destruct (take_go s hs c B a b e F at_ kc tw) as (s' & tk & e' & F' & less). rewrite tk. apply (IH s' (c :: hs)); auto; [now apply (take_tidy s hs c)|intros d [<-|i]; auto|lia].
Qed.
Lemma solves_back s hs : eliminates s hs -> tidy s -> done s -> (forall c, In c hs -> solved k c) -> forall c, In c hk -> solved s c.
Proof.
  intros e t no sk m hm. pose proof hm as hm'. apply (elim_solved cell T D wD k hk ek) in hm as (B & a & b & at_ & _).
  apply (going_down cell T rows D wD chosen k hk ek hk_chosen s hs _ m e (tidy_keeps s t) sk hm' at_). intros d hd ch kd. apply (no d ch). now exists B, a, b.
Qed.
Lemma chosen_computed : exists s hs, reduce refl_ chosen n D (ids n) = Some s /\ eliminates s hs /\ tidy s /\ (forall c, In c hs -> chosen c = true) /\ done s /\ (forall c, In c hs -> solved k c) /\ (forall c, In c hk -> solved s c).
Proof.
  destruct (reduce_complete n (ids n) [] (starts cell D) tidy_start ltac:(intros c []) (follows_start cell D k hk)) as (s & hs & r & e & t & ch & F).
  - unfold left_over. etransitivity; [apply filter_length_le|]. now rewrite length_seq.
  - destruct (reduce_steps cell D _ _ _ _ _ (starts cell D) r) as (_ & _ & no & _). apply next_done in no. pose proof (follow_solved _ _ _ _ _ _ F) as sk.
    exists s, hs. repeat (split; [assumption|]). now apply (solves_back s hs).
Qed.
End Against.

(* The computation finds a contraction when some elimination is one. *)
Theorem chosen_contracts_iff : (exists G k l, contraction cell chosen D = Some (G, k, l)) <->
  exists k hk, eliminates k hk /\ (forall c, In c hk -> chosen c = true) /\ keeps k /\ done k.
Proof.
  split.
  - intros (G & k & l & c). destruct (contract_names _ _ _ _ _ _ c) as (s & _ & r & _). destruct (reduce_run _ _ _ _ run_start r) as (hs & rs & no). destruct (run_elim _ _ rs) as (e & t & ch). exists s, hs. auto using tidy_keeps.
  - intros (k & hk & ek & ch & kk & none). destruct (chosen_computed k hk ek ch kk none) as (s & hs & r & _). unfold contraction, contract. rewrite r. now eexists _, _, _.
Qed.

(* Two eliminations that solve each other's cells and keep the same variable of
   each class are equal. *)
Lemma same_end s k hs hk : eliminates s hs -> eliminates k hk -> tidy s -> tidy k -> (forall c, In c hs -> solved k c) -> (forall c, In c hk -> solved s c) -> s = k.
Proof.
  intros es ek ts tk sk ks. destruct (elim_scope cell D iD s hs es) as [Ls [vs _]]. destruct (elim_scope cell D iD k hk ek) as [Lk _].
  apply sub_ext; [congruence|]. intros i li. rewrite Ls in li. rewrite <- (elim_factors cell T D wD s hs k es sk i li).
  transitivity (subst_tm (sub_lookup s i) (ids n)); [symmetry; apply subst_ids|]. apply (proj1 (proj2 agree)). intros y hy. rewrite ids_lookup.
  destruct (vs i y li hy) as [ly ky]. unfold kept_by in ky. pose proof (elim_factors cell T D wD k hk s ek ks y ly) as f. rewrite ky in f. destruct (var_before _ _ _ f) as [x [e1 e2]]. rewrite e1. f_equal.
  assert (lx : x < n) by (apply (proj1 (proj2 (elim_scope cell D iD k hk ek)) y x ly); rewrite e1; now left). apply better_both; [exact (tk y x ly e1)|exact (ts x y lx e2)].
Qed.
Theorem runs_agree s hs k hk : run s hs -> done s -> run k hk -> done k -> s = k.
Proof.
  assert (one : forall k hk, run k hk -> done k -> reduce refl_ chosen n D (ids n) = Some k).
  { clear k hk s hs. intros k hk rk nk. destruct (run_elim _ _ rk) as (ek & tk & ck). destruct (chosen_computed k hk ek ck (tidy_keeps k tk) nk) as (s & hs & r & es & ts & _ & _ & sk & ks). rewrite r. f_equal. exact (same_end s k hs hk es ek ts tk sk ks). }
  intros rs ns rk nk. pose proof (one s hs rs ns) as e1. rewrite (one k hk rk nk) in e1. now injection e1 as ->.
Qed.
(* If one run takes every chosen cell, no run is ever stuck, *)
Definition takes_all hs := forall c B a b, chosen c = true -> lookup D c = Some (eqv B a b) -> In c hs.
Section All.
Context (k : Sub K) (hk : list nat) (rk : run k hk) (every : takes_all hk).
Lemma takes_all_done : done k.
Proof. intros c hc (B & a & b & at_ & kc). exact (solved_no_var cell D k c c (elim_solved cell T D wD k hk (proj1 (run_elim k hk rk)) c (every c B a b hc at_)) kc). Qed.
Lemma run_follows s hs : run s hs -> follows cell D k hk s hs.
Proof.
  destruct (run_elim k hk rk) as (ek & _). intros r. induction r as [|s hs c s' r F g tk]; [apply follows_start|]. destruct (run_elim s hs r) as (e & _). apply to_go_ok in g as (hc & kc & B & a & b & at_).
  assert (tw : twin_of cell D hk s c (eqv B a b)) by (exists c, []; repeat split; [now apply (every c B a b)|intros ? []|constructor|intros ? ? ? []]).
  destruct (take_go k hk ek s hs c B a b e F at_ kc tw) as (s1 & tk1 & _ & F1 & _). rewrite tk in tk1. now injection tk1 as <-.
Qed.
Theorem never_blocked s hs c : run s hs -> to_go chosen D s c = true -> exists s', take refl_ chosen D s c = Some s'.
Proof.
  destruct (run_elim k hk rk) as (ek & _). intros r g. destruct (run_elim s hs r) as (e & _). apply to_go_ok in g as (hc & kc & B & a & b & at_).
  assert (tw : twin_of cell D hk s c (eqv B a b)) by (exists c, []; repeat split; [now apply (every c B a b)|intros ? []|constructor|intros ? ? ? []]).
  destruct (take_go k hk ek s hs c B a b e (run_follows s hs r) at_ kc tw) as (s' & tk & _). now exists s'.
Qed.
(* and every run that can take no more ends at the same κ. *)
Corollary every_order s hs : run s hs -> (forall c, to_go chosen D s c = false) -> s = k.
Proof. intros r no. apply (runs_agree s hs k hk r); [|exact rk|exact takes_all_done]. intros c hc kc. pose proof (proj2 (to_go_cell s c) (conj hc kc)) as g. now rewrite no in g. Qed.
End All.
End Chosen.
