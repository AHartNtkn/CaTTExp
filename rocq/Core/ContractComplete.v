(* The coherence rule accepts what some order of steps accepts, and it does not
   search for the order.

   [contracts_when_possible]: if any elimination of Δ (Core/ContractSteps.v)
   leaves no cell of type ≡, then the computation, which always takes a cell of
   the highest dimension, finds one. [accepts_when_possible]: whatever contraction
   an elimination gives, if what is left is a pasting context when it is listed in
   some order, then the rule accepts the coherence over the same Γ₀, at the same κ.
   Only the names in Δ of the variables that are left can differ, and an index of
   the rule records those that the computation leaves. [accepts_in_some_order]: for
   any condition on Γ₀ and A₀, so for multimaps too, the rule accepts what an
   elimination leaves when that is listed in one order. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractArrange Core.ContractInduction Core.ContractNatural Core.ContractOrder Core.Eliminate Core.ContractChosen.
Import ListNotations.

Section Complete.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis plain : plain_reads cell T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation same := (same_name K T).
Local Notation refl_ := (refl_ cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_sub := (ok_sub K T).
Context (D : Ctx K) (wD : ok_ctx D).
Local Notation n := (len D).
Local Notation iD := (ctx_scope K T D wD).
Local Notation eliminates := (eliminates cell D).
Local Notation kept_cell := (kept_cell D).
Implicit Types (s k : Sub K) (hs : list nat) (c x y : nat).
Definition no_cell s := forall c, ~ kept_cell s c.

Lemma to_go_cell s c : to_go all D s c = true <-> kept_cell s c.
Proof. rewrite to_go_ok. unfold Eliminate.kept_cell. split; [intros (_ & h & B & a & b & at_); now exists B, a, b|intros (B & a & b & at_ & h); repeat split; auto; now exists B, a, b]. Qed.
Lemma next_no_cell s : next all D s = None <-> no_cell s.
Proof.
  split.
  - intros e c h. pose proof (next_ok all D s) as nx. rewrite e in nx. pose proof h as (B & a & b & at_ & _). apply to_go_cell in h. rewrite nx in h by (now apply lookup_below in at_). discriminate.
  - intros h. apply next_none. intros c _. destruct (to_go all D s c) eqn:e; [|reflexivity]. apply to_go_cell in e. destruct (h c e).
Qed.
Lemma computed k hk : eliminates k hk -> no_cell k ->
  exists s hs, reduce refl_ all n D (ids n) = Some s /\ eliminates s hs /\ no_cell s /\ (forall c, In c hs -> solved cell D k c) /\ (forall c, In c hk -> solved cell D s c).
Proof.
  intros ek none. destruct (chosen_computed cell T plain D wD all k hk ek (fun _ _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun c _ => none c)) as (s & hs & r & e & _ & _ & no & h1 & h2).
  exists s, hs. repeat split; auto. intros c. now apply no.
Qed.
Theorem contracts_when_possible k hk : eliminates k hk -> no_cell k -> exists G k0 l, contraction cell all D = Some (G, k0, l).
Proof. intros ek none. destruct (computed k hk ek none) as (s & hs & r & _). unfold contraction, contract. rewrite r. now eexists _, _, _. Qed.
Theorem contracts_iff : (exists G k l, contraction cell all D = Some (G, k, l)) <-> exists k hk, eliminates k hk /\ no_cell k.
Proof.
  split; [|intros (k & hk & e & none); exact (contracts_when_possible k hk e none)]. intros (G & k & l & c). destruct (contract_names _ _ _ _ _ _ c) as (s & _ & r & _).
  destruct (reduce_steps cell D _ _ _ _ _ (starts cell D) r) as (hs & e & no & _). exists s, hs. split; [exact e|now apply next_no_cell].
Qed.

(* Two eliminations that leave no cell leave the same variables up to their names. *)
Definition renamed s (xs : list nat) : Sub K := compose s (arguments (map (fun i => var (index_in i xs)) (seq 0 n))).
Lemma renamed_at s xs i : sub_len s = n -> i < n -> sub_lookup (renamed s xs) i = subst_tm (sub_lookup s i) (arguments (map (fun i => var (index_in i xs)) (seq 0 n))).
Proof. intros L lt. unfold renamed. apply compose_at. lia. Qed.
Definition lists_left s (xs : list nat) := NoDup xs /\ forall x, In x xs <-> x < n /\ is_left s x = true.
Lemma ren_at xs j : j < n -> sub_lookup (arguments (map (fun i => var (K := K) (index_in i xs)) (seq 0 n))) j = var (index_in j xs).
Proof. intros lt. now rewrite lookup_list. Qed.
Lemma left_var s hs i x : eliminates s hs -> i < n -> In x (tm_vars (sub_lookup s i)) -> x < n /\ is_left s x = true.
Proof. intros e lt h. destruct (proj1 (proj2 (elim_scope cell D iD s hs e)) i x lt h) as [h1 h2]. split; [exact h1|now apply is_left_ok]. Qed.

Section Same.
Context (s k : Sub K) (hs hk : list nat) (es : eliminates s hs) (ek : eliminates k hk) (sk : forall c, In c hs -> solved cell D k c) (ks : forall c, In c hk -> solved cell D s c).
(* Each factors through the other, so their variables correspond, *)
Lemma partner x : x < n -> is_left k x = true -> exists y, sub_lookup s x = var y /\ sub_lookup k y = var x /\ y < n /\ is_left s y = true.
Proof.
  intros lx kx. apply is_left_ok in kx. pose proof (elim_factors cell T D wD s hs k es sk x lx) as f. rewrite kx in f. destruct (var_before _ _ _ f) as [y [e1 e2]]. exists y. split; [exact e1|]. split; [exact e2|].
  apply (left_var s hs x); [exact es|exact lx|rewrite e1; now left].
Qed.
Lemma back_ y : y < n -> is_left s y = true -> exists x, sub_lookup k y = var x /\ sub_lookup s x = var y /\ x < n /\ is_left k x = true.
Proof.
  intros ly ky. apply is_left_ok in ky. pose proof (elim_factors cell T D wD k hk s ek ks y ly) as f. rewrite ky in f. destruct (var_before _ _ _ f) as [x [e1 e2]]. exists x. split; [exact e1|]. split; [exact e2|].
  apply (left_var k hk y); [exact ek|exact ly|rewrite e1; now left].
Qed.
(* and corresponding variables have the same type in Δ. *)
Lemma same_type x y : x < n -> y < n -> sub_lookup k y = var x -> lookup D y = lookup D x.
Proof.
  intros lx ly e. assert (there : exists A, lookup D y = Some A).
  { clear -ly. induction D as [|H IH B]; cbn [len lookup] in *; [lia|]. destruct (Nat.eqb_spec y (len H)); [eauto|]. apply IH. lia. }
  destruct there as [A at_]. rewrite at_. symmetry. destruct (elim_linked cell T D wD k hk ek y A at_) as [f [j r]]. rewrite e in r. destruct r as [[_ r]|[[m [_ [_ r]]]|[d [-> r]]]]; [discriminate r..|]. injection r as <-.
  exact (linked_var_type T D wD _ _ _ _ at_ j).
Qed.
Definition name_in x : nat := match sub_lookup s x with var y => y | _ => 0 end.
Theorem same_left xs : lists_left k xs -> lists_left s (map name_in xs) /\ renamed s (map name_in xs) = renamed k xs /\ map (entry D) (map name_in xs) = map (entry D) xs.
Proof.
  intros [nd ok].
  assert (nm : forall x, In x xs -> sub_lookup s x = var (name_in x) /\ sub_lookup k (name_in x) = var x /\ name_in x < n /\ is_left s (name_in x) = true).
  { intros x h. apply ok in h as [lx kx]. destruct (partner x lx kx) as [y [e1 h]]. unfold name_in. now rewrite e1. }
  assert (inj : forall x x', In x xs -> In x' xs -> name_in x = name_in x' -> x = x').
  { intros x x' h h' e. destruct (nm x h) as (_ & e1 & _). destruct (nm x' h') as (_ & e2 & _). rewrite e in e1. congruence. }
  assert (nd' : NoDup (map name_in xs)) by (apply NoDup_map_NoDup_ForallPairs; [intros x x'; apply inj|exact nd]).
  assert (all_ : forall y, In y (map name_in xs) <-> y < n /\ is_left s y = true).
  { intros y. split; [intros h; apply in_map_iff in h as [x [<- h]]; now apply (nm x h)|]. intros [ly ky]. destruct (back_ y ly ky) as [x [e1 [e2 h]]]. apply in_map_iff. exists x. split; [unfold name_in; now rewrite e2|now apply ok]. }
  split; [now split|]. split.
  - destruct (elim_scope cell D iD s hs es) as [Ls [vs _]]. destruct (elim_scope cell D iD k hk ek) as [Lk [vk _]].
    apply sub_ext; unfold renamed; rewrite !compose_len; [congruence|]. intros i lt. rewrite Ls in lt. rewrite !compose_at by lia.
    rewrite <- (elim_factors cell T D wD s hs k es sk i lt). rewrite (proj1 (proj2 assoc)) by (rewrite Lk; apply in_scope; intros x h; exact (proj1 (vs i x lt h))).
    apply (proj1 (proj2 agree)). intros y hy. destruct (left_var s hs i y es lt hy) as [ly ky]. rewrite ren_at by exact ly. rewrite compose_at by lia. destruct (back_ y ly ky) as [x [e1 [e2 [lx kx]]]]. rewrite e1. cbn [subst_tm]. rewrite ren_at by exact lx. f_equal.
    assert (hx : In x xs) by now apply ok. destruct (In_nth _ _ 0 hx) as [m [lm em]]. assert (ny : name_in x = y) by (unfold name_in; now rewrite e2).
    transitivity m; [|rewrite <- em; symmetry; now apply index_nth]. rewrite <- ny, <- em, <- (map_nth name_in), (nth_indep _ _ 0) by now rewrite length_map. apply index_nth; [exact nd'|now rewrite length_map].
  - rewrite map_map. apply map_ext_in. intros x h. destruct (nm x h) as (_ & e1 & ly & _). apply ok in h as [lx _]. unfold entry. now rewrite (same_type x (name_in x) lx ly e1).
Qed.
End Same.

(* The rule with any condition on (Γ₀, A₀), and any heads allowed besides coherences,
   so that this is about the rule of the whole kernel too (Core/KernelCells.v) *)
Section Rule.
Context (extra : K -> bool) (accept : Ctx K -> Ty K -> bool).
Local Notation rows := (coh_rows_with cell same extra accept).
(* The context of the variables that s leaves, listed as xs *)
Definition left_ctx s (xs : list nat) : Ctx K := context (map (fun x => subst_ty (entry D x) (renamed s xs)) xs).
(* What the rule says about an accepted index *)
Lemma accepted_full A G0 A0 keep r : rows plain_name (index D A G0 A0 keep) = Some r ->
  exists k, full_contraction cell D = Some (G0, k, keep) /\ subst_ty A k = A0 /\ r = {| premises := [is_sub G0 k D]; arity := D; result := A |} /\
    (mixed_ctx_with cell same extra D = true /\ mixed_ctx_with cell same extra G0 = true /\ mixed_ty_with cell same extra A = true) /\ accept G0 A0 = true.
Proof.
  unfold index. cbn [coh_rows_with]. destruct (full_contraction cell D) as [[[G k] keep1]|]; [|discriminate]. destruct (_ && _) eqn:e; [|discriminate]. intros [= <-].
  rewrite !andb_true_iff in e. destruct e as (a1 & a2 & a3 & m1 & m2 & m3 & ac). apply (eqb_sound K same (same_name_sound K T)) in a1, a2, a3. subst. exists k. now repeat split.
Qed.
Lemma full_rows A G0 k keep : full_contraction cell D = Some (G0, k, keep) ->
  mixed_ctx_with cell same extra D = true /\ mixed_ctx_with cell same extra G0 = true /\ mixed_ty_with cell same extra A = true -> accept G0 (subst_ty A k) = true ->
  rows plain_name (index D A G0 (subst_ty A k) keep) = Some {| premises := [is_sub G0 k D]; arity := D; result := A |}.
Proof. intros f [m1 [m2 m3]] ac. now rewrite (plain_row_with cell same name_refl extra accept D A G0 k keep f), m1, m2, m3, ac. Qed.
(* What the rule asks of a contraction by an elimination s, with what is left
   listed as xs: Γ₀, A₀ and the condition *)
Record contracts_to s (xs : list nat) (A : Ty K) (G0 : Ctx K) (A0 : Ty K) : Prop := {
  ct_left : lists_left s xs; ct_ctx : G0 = left_ctx s xs; ct_type : A0 = subst_ty A (renamed s xs);
  ct_mixed : mixed_ctx_with cell same extra D = true /\ mixed_ctx_with cell same extra G0 = true /\ mixed_ty_with cell same extra A = true;
  ct_accept : accept G0 A0 = true }.
Definition coherence_row s xs A G0 : row K := {| premises := [is_sub G0 (renamed s xs) D]; arity := D; result := A |}.

Lemma renamed_again s hs L xs : eliminates s hs -> lists_left s L -> lists_left s xs ->
  compose (renamed s L) (reordering (arguments (map var L)) (arguments (map var xs))) = renamed s xs.
Proof.
  intros e [nd inL] _. destruct (elim_scope cell D iD s hs e) as [Ls _]. apply sub_ext; [unfold renamed; now rewrite !compose_len|]. intros i lt. unfold renamed in lt. rewrite !compose_len, Ls in lt.
  rewrite compose_at by (unfold renamed; rewrite compose_len; lia). rewrite !renamed_at by assumption. rewrite reordering_vars.
  assert (here : forall j, In j (tm_vars (sub_lookup s i)) -> In j L /\ j < n) by (intros j h; destruct (left_var s hs i j e lt h) as [lj kj]; split; [now apply inL|exact lj]).
  rewrite (proj1 (proj2 assoc)) by (rewrite arguments_length, length_map, length_seq; apply in_scope; intros j h; now apply here).
  apply (proj1 (proj2 agree)). intros j h. destruct (here j h) as [jL lj]. rewrite compose_at by (now rewrite arguments_length, length_map, length_seq). rewrite !ren_at by exact lj. cbn [subst_tm].
  destruct (In_nth _ _ 0 jL) as [m [lm em]]. rewrite <- em at 1. rewrite index_nth by assumption. rewrite <- (map_map (fun y => index_in y xs) (var (K := K))), lookup_arguments by now rewrite length_map.
  f_equal. rewrite (nth_indep _ 0 (index_in 0 xs)) by now rewrite length_map. rewrite (map_nth (fun y => index_in y xs)). now rewrite em.
Qed.
Lemma left_over_lists s : lists_left s (left_over D s).
Proof. split; [apply NoDup_filter, seq_NoDup|]. intros x. unfold left_over. rewrite filter_In, in_seq. split; intros [h1 h2]; (split; [lia|exact h2]). Qed.
Lemma lists_same s xs ys : lists_left s xs -> lists_left s ys -> length xs = length ys /\ incl xs ys.
Proof.
  intros [n1 h1] [n2 h2]. assert (i1 : incl xs ys) by (intros x h; now apply h2, h1). assert (i2 : incl ys xs) by (intros x h; now apply h1, h2). split; [|exact i1].
  apply Nat.le_antisymm; now apply NoDup_incl_length.
Qed.

Lemma lists_perm s ys xs : lists_left s ys -> NoDup xs -> incl xs ys -> length xs = length ys -> lists_left s xs.
Proof. intros [nd inL] nx i l. split; [exact nx|]. intros x. split; [intros h; now apply inL, i|]. intros h. apply inL in h. refine (NoDup_length_incl nx _ i x h). lia. Qed.
Lemma laid_left s hs L xs : eliminates s hs -> lists_left s L -> lists_left s xs -> laid_out D (renamed s L) (arguments (map var L)) (arguments (map var xs)) xs = left_ctx s xs.
Proof.
  intros e l1 l2. unfold laid_out, left_ctx. f_equal. apply map_ext_in. intros x h. apply l2 in h as [lx _]. rewrite <- (renamed_again s hs L xs e l1 l2). apply assoc.
  unfold renamed. rewrite compose_len, (proj1 (elim_scope cell D iD s hs e)). unfold entry. destruct (lookup D x) as [B|] eqn:at_; [exact (lookup_scope D x B iD at_)|reflexivity].
Qed.
(* The computation is an elimination, and lists what it leaves in some order. *)
Lemma full_lists G0 k keep s hs : full_contraction cell D = Some (G0, k, keep) -> reduce refl_ all n D (ids n) = Some s -> eliminates s hs ->
  exists xs, lists_left s xs /\ keep = arguments (map var xs) /\ k = renamed s xs /\ G0 = left_ctx s xs.
Proof.
  intros f r e. destruct (full_ok cell D _ _ _ f) as (G & k0 & l & c & ek & ys & xs & el & nd & below & kp & l1 & l2 & ndx & inc & back_ & e0).
  destruct (contract_names _ _ _ _ _ _ c) as (s' & L & r' & el' & ndL & inL & ek' & _). rewrite r in r'. injection r' as <-.
  assert (L = ys) as -> by (apply (args_inj (K := K)); now rewrite <- el', el). assert (ll : lists_left s ys) by now split. assert (lx : lists_left s xs) by exact (lists_perm s ys xs ll ndx back_ l1).
  change (compose s _) with (renamed s ys) in ek'. exists xs. split; [exact lx|]. split; [exact kp|].
  subst k k0 l keep. split; [exact (renamed_again s hs ys xs e ll lx)|]. rewrite e0. exact (laid_left s hs ys xs e ll lx).
Qed.

(* Soundness: what the rule accepts is a contraction by some elimination. *)
Theorem accepts_only_contractions A G0 A0 keep r : rows plain_name (index D A G0 A0 keep) = Some r ->
  exists s hs xs, eliminates s hs /\ no_cell s /\ contracts_to s xs A G0 A0 /\ keep = arguments (map var xs) /\ r = coherence_row s xs A G0.
Proof.
  intros found. destruct (accepted_full _ _ _ _ _ found) as (k & f & eA & er & m & ac). destruct (full_ok cell D _ _ _ f) as (G & k0 & l & c & _). destruct (contract_names _ _ _ _ _ _ c) as (s & _ & r_ & _). destruct (reduce_steps cell D _ _ _ _ _ (starts cell D) r_) as (hs & e & no & _).
  apply next_no_cell in no. destruct (full_lists _ _ _ _ _ f r_ e) as (xs & lx & ek & -> & e0).
  exists s, hs, xs. split; [exact e|]. split; [exact no|]. split; [|now split]. now constructor.
Qed.

(* Completeness. The order in which the rule lists what is left is one order of what
   any elimination leaves, *)
Lemma other_elim s hs k hk xs : eliminates s hs -> eliminates k hk -> (forall c, In c hs -> solved cell D k c) -> (forall c, In c hk -> solved cell D s c) -> lists_left k xs ->
  exists ys, lists_left s ys /\ renamed s ys = renamed k xs /\ left_ctx s ys = left_ctx k xs.
Proof.
  intros e ek sk ks lk. destruct (same_left s k hs hk e ek sk ks xs lk) as [ls [same_ ent]]. exists (map (name_in s) xs). split; [exact ls|]. split; [exact same_|].
  unfold left_ctx. rewrite same_, <- !(map_map (entry D) (fun B => subst_ty B (renamed k xs))). now rewrite ent.
Qed.
Theorem accepts_in_some_order k hk : eliminates k hk -> no_cell k -> exists xs, lists_left k xs /\
  forall A, contracts_to k xs A (left_ctx k xs) (subst_ty A (renamed k xs)) -> exists keep, rows plain_name (index D A (left_ctx k xs) (subst_ty A (renamed k xs)) keep) = Some (coherence_row k xs A (left_ctx k xs)).
Proof.
  intros ek none. destruct (contracts_when_possible k hk ek none) as (G & k0 & l & c). destruct (full_contraction cell D) as [[[G0 k1] keep]|] eqn:f; [|unfold full_contraction in f; rewrite c in f; discriminate].
  destruct (computed k hk ek none) as (s & hs & r & e & no & sk & ks). destruct (full_lists _ _ _ _ _ f r e) as (ys & ls & _ & -> & ->).
  destruct (other_elim k hk s hs ys ek e ks sk ls) as (xs & lx & er & eg). exists xs. split; [exact lx|]. intros A [_ _ _ m ac]. exists keep. unfold coherence_row. rewrite er, eg in *. exact (full_rows A _ _ _ f m ac).
Qed.
(* and if what is left is a pasting context in the order xs, then it is that one. *)
Theorem accepts_when_possible k hk xs A G0 A0 : eliminates k hk -> no_cell k -> contracts_to k xs A G0 A0 -> pure_ctx G0 = true -> is_pasting G0 = true ->
  exists keep, rows plain_name (index D A G0 A0 keep) = Some (coherence_row k xs A G0).
Proof.
  intros ek none [lk e0 eA m ac] pu ps. destruct (computed k hk ek none) as (s & hs & r & e & no & sk & ks).
  destruct (other_elim s hs k hk xs e ek sk ks lk) as (ys & ls & er & eg). pose proof (left_over_lists s) as ll. destruct (lists_same s _ ys ll ls) as [len2 inc]. exists (arguments (map var ys)).
  assert (c : exists G, contraction cell all D = Some (G, renamed s (left_over D s), arguments (map var (left_over D s)))) by (eexists; unfold contraction, contract; rewrite r; reflexivity). destruct c as [G c].
  pose proof (laid_left s hs _ ys e ll ls) as lay. rewrite eg, <- e0 in lay.
  pose proof (arranged_found cell D iD _ _ _ _ ys c eq_refl (proj1 ls) (proj2 (lists_same s ys _ ls ll)) (eq_sym len2)) as f. cbv zeta in f. rewrite lay, (renamed_again s hs _ ys e ll ls), er in f.
  unfold coherence_row. rewrite eA in *. now apply full_rows; [apply f|..].
Qed.
(* The coherence over Δ at A with a pasting context Γ₀, type A₀ and κ is accepted
   exactly when some order of steps contracts Δ to it. *)
Corollary accepts_iff A G0 A0 (r : row K) : pure_ctx G0 = true -> is_pasting G0 = true ->
  ((exists keep, rows plain_name (index D A G0 A0 keep) = Some r) <->
   (exists k hk xs, eliminates k hk /\ no_cell k /\ contracts_to k xs A G0 A0 /\ r = coherence_row k xs A G0)).
Proof.
  intros pu ps. split.
  - intros [keep found]. destruct (accepts_only_contractions _ _ _ _ _ found) as (s & hs & xs & h1 & h2 & h3 & _ & h4). now exists s, hs, xs.
  - intros (k & hk & xs & h1 & h2 & h3 & ->). exact (accepts_when_possible _ _ _ _ _ _ h1 h2 h3 pu ps).
Qed.
End Rule.
End Complete.
