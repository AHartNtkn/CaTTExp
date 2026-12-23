(* The coherence rule accepts what some order of steps accepts, and it does not
   search for the order.

   [contracts_when_possible]: if any elimination of Δ (Core/ContractSteps.v)
   leaves no cell of type ≡, then the computation, which always takes a cell of
   the highest dimension, finds one. [accepts_when_possible]: whatever contraction
   an elimination gives, with what is left listed in any order, the rule accepts
   the coherence over the same Γ₀, at the same κ. Only the names in Δ of the
   variables that are left can differ, and an index of the rule records those
   that the computation leaves. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractNatural Core.ContractDualSide Core.ContractDualRow Core.ContractOrder Core.Eliminate.
Import ListNotations.

Section Complete.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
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

Section Against.
Context (k : Sub K) (hk : list nat) (ek : eliminates k hk) (none : no_cell k).
Lemma reduce_complete fuel : forall s hs, eliminates s hs -> follows cell D k hk s hs -> length (left_over D s) <= fuel -> exists s' hs', reduce refl_ all fuel D s = Some s' /\ eliminates s' hs' /\ follows cell D k hk s' hs'.
Proof.
  induction fuel as [|fuel IH]; intros s hs e F small; cbn [reduce]; pose proof (next_ok all D s) as nx; destruct (next all D s) as [c|] eqn:nx'; try (exists s, hs; now split); destruct nx as [lc [g top]].
  - exfalso. assert (i : In c (left_over D s)) by (apply filter_In; split; [apply in_seq; lia|]; apply to_go_ok in g; now apply is_left_ok). destruct (left_over D s); [destruct i|cbn in small; lia].
  - apply to_go_cell in g. pose proof g as (B & a & b & at_ & kc).
    assert (R : ready D s c (eqv B a b)) by (apply ready_top; auto; intros d hd; apply top; [destruct hd as (? & ? & ? & hd & _); now apply lookup_below in hd|now apply to_go_cell]).
    destruct (never_stuck cell T rows D wD k hk ek none s hs c B a b e F R) as [[p [q [y [ends py]]]] go].
    assert (it : exists p q y, two_ends a b p q /\ subst_tm p s = var y /\ gone_end all (subst_tm a s) (subst_tm b s) = Some (y, subst_tm q s)).
    { clear go. unfold two_ends in *. unfold gone_end, all. cbn [Bool.eqb]. destruct (subst_tm a s) as [i| |] eqn:ea; destruct (subst_tm b s) as [j| |] eqn:eb;
        try (destruct ends as [[-> ->]|[-> ->]]; congruence); try (now (exists a, b, i; repeat split; auto; congruence)); try (now (exists b, a, j; repeat split; auto; congruence)).
      destruct (Nat.ltb i j); [exists b, a, j|exists a, b, i]; repeat split; auto; congruence. }
    clear p q y ends py. destruct it as (p & q & y & ends & py & ge). destruct (go p q y ends py) as (e' & F' & f1 & f2 & f3 & f4).
    assert (tk : take refl_ all D s c = Some (compose s (step refl_ n y c (subst_ty B s) (subst_tm q s)))).
    { unfold take, entry. rewrite at_. cbn [subst_ty]. rewrite ge.
      assert (out : forall z l, ~ In z l -> is_in z l = false) by (intros z l h; destruct (is_in z l) eqn:i; [apply is_in_ok in i; contradiction|reflexivity]). rewrite (out y _ f1), (out c); [reflexivity|].
      cbn [ty_vars]. rewrite !in_app_iff. intros [h|h]; [contradiction|]. assert (yv : ~ In c (tm_vars (subst_tm p s))) by (rewrite py; intros [h'|[]]; contradiction). destruct ends as [[-> ->]|[-> ->]]; tauto. }
    rewrite tk. apply (IH _ (c :: hs) e' F'). pose proof (fewer s _ c lc (proj2 (is_left_ok s c) kc) (step_left s hs c B a b p q y e at_ ends kc py)). lia.
Qed.
Lemma computed : exists s hs, reduce refl_ all n D (ids n) = Some s /\ eliminates s hs /\ no_cell s /\ (forall c, In c hs -> solved cell D k c) /\ (forall c, In c hk -> solved cell D s c).
Proof.
  destruct (reduce_complete n (ids n) [] (starts cell D) (follows_start cell D k hk)) as (s & hs & r & e & F).
  - unfold left_over. etransitivity; [apply filter_length_le|]. now rewrite length_seq.
  - exists s, hs. split; [exact r|]. split; [exact e|]. destruct (reduce_steps cell D _ _ _ _ _ (starts cell D) r) as (_ & _ & no & _). apply next_no_cell in no. split; [exact no|].
    pose proof (follow_solved _ _ _ _ _ _ F) as sk. split; [exact sk|]. intros m hm. pose proof hm as hm'. apply (elim_solved cell T D wD k hk ek) in hm as (B & a & b & at_ & _).
    apply (going_down cell T rows D wD k hk ek s hs _ m e sk hm' at_). intros d hd kd. apply (no d). now exists B, a, b.
Qed.
Theorem contracts_when_possible : exists G k0 l, contraction cell all D = Some (G, k0, l).
Proof. destruct computed as (s & hs & r & _). unfold contraction, contract. rewrite r. now eexists _, _, _. Qed.
End Against.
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

(* What the rule asks of a contraction by an elimination s, with what is left
   listed as xs: Γ₀ a pasting context, κ typed, and the side condition *)
Record contracts_to s (xs : list nat) (A : Ty K) (G0 : Ctx K) (A0 : Ty K) : Prop := {
  ct_left : lists_left s xs; ct_len : length xs = len G0; ct_type : subst_ty A (renamed s xs) = A0;
  ct_kappa : inhabited (ok_sub G0 (renamed s xs) D);
  ct_mixed : mixed_ctx cell same D = true /\ mixed_ctx cell same G0 = true /\ mixed_ty cell same A = true;
  ct_accept : globular_accept G0 A0 = true }.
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

(* Completeness *)
Theorem accepts_when_possible k hk xs A G0 A0 : eliminates k hk -> no_cell k -> contracts_to k xs A G0 A0 ->
  exists ys, coh_rows cell same plain_name (index D A G0 A0 (arguments (map var ys))) = Some (coherence_row k xs A G0).
Proof.
  intros ek none [lk len_ ty_ _ [m1 [m2 m3]] ac]. destruct (computed k hk ek none) as (s & hs & r & e & no & sk & ks).
  destruct (same_left s k hs hk e ek sk ks xs lk) as [ls [same_ _]]. set (ys := map (name_in s) xs) in *. exists ys. pose proof (left_over_lists s) as ll. destruct (lists_same s _ ys ll ls) as [len2 inc].
  unfold index, coh_rows. cbn [coh_rows_with]. rewrite !mixed_none_ctx, !mixed_none_ty, m1, m2, m3, ac. unfold contraction, contract. rewrite r. cbn zeta. change (compose s _) with (renamed s (left_over D s)).
  rewrite (renamed_again s hs _ ys e ll ls), same_, ty_, (proj1 (eqb_refl K same name_refl)). unfold reordered. rewrite !vars_arguments, (proj1 (proj2 (proj2 (proj2 (eqb_refl K same name_refl))))), !arguments_length, !length_map.
  assert (ly : length ys = length xs) by apply length_map. rewrite len2, ly, len_, !Nat.eqb_refl.
  assert (all_ : forallb (fun y => is_in y ys) (left_over D s) = true) by (apply forallb_forall; intros y h; apply is_in_ok; now apply inc). now rewrite all_.
Qed.
(* Soundness: what the rule accepts is a contraction by some elimination. *)
Theorem accepts_only_contractions A G0 A0 keep r : coh_rows cell same plain_name (index D A G0 A0 keep) = Some r -> ok_all K T (premises r) ->
  exists s hs xs, eliminates s hs /\ no_cell s /\ contracts_to s xs A G0 A0 /\ keep = arguments (map var xs) /\ r = coherence_row s xs A G0.
Proof.
  intros found given_. destruct (plain_facts_of cell T _ _ _ _ _ _ found) as [(G & k & l & ys & c & el & nd & _ & xs & ek & a1 & a2 & a3 & eA & er) m [p1 [p2 p3]]].
  destruct (contract_names _ _ _ _ _ _ c) as (s & L & r_ & el' & ndL & inL & ek' & _). destruct (reduce_steps cell D _ _ _ _ _ (starts cell D) r_) as (hs & e & no & _).
  assert (L = ys) as -> by (rewrite <- (vars_arguments (K := K) L), <- el', el; apply vars_arguments). assert (ll : lists_left s ys) by now split.
  assert (lx : lists_left s xs).
  { split; [apply (NoDup_incl_NoDup nd); [lia|exact a3]|]. intros x. split; [intros h; apply inL; refine (NoDup_length_incl nd _ a3 x h); lia|intros h; now apply a3, inL]. }
  change (compose s _) with (renamed s ys) in ek'. rewrite ek', el, ek, (renamed_again s hs ys xs e ll lx) in eA, er. exists s, hs, xs. split; [exact e|]. split; [now apply next_no_cell|]. split; [|now split].
  subst r. cbn [premises] in given_. inversion given_ as [|? ? t1 _]; subst. inversion t1; subst. constructor; [exact lx|exact a2|reflexivity|now constructor|exact m|unfold globular_accept; now rewrite p1, p2, p3].
Qed.
(* The coherence over Δ at A, with context Γ₀, type A₀ and κ, is accepted exactly
   when some order of steps contracts Δ to it. *)
Corollary accepts_iff A G0 A0 (r : row K) : ok_all K T (premises r) ->
  ((exists keep, coh_rows cell same plain_name (index D A G0 A0 keep) = Some r) <->
   (exists k hk xs, eliminates k hk /\ no_cell k /\ contracts_to k xs A G0 A0 /\ r = coherence_row k xs A G0)).
Proof.
  intros given_. split.
  - intros [keep found]. destruct (accepts_only_contractions _ _ _ _ _ found given_) as (s & hs & xs & h1 & h2 & h3 & _ & h4). now exists s, hs, xs.
  - intros (k & hk & xs & h1 & h2 & h3 & ->). destruct (accepts_when_possible _ _ _ _ _ _ h1 h2 h3) as [ys h]. eexists. exact h.
Qed.
End Complete.
