(* Facts that hold for every order of the steps of a contraction
   (Core/ContractSteps.v; notes/contraction-without-display.md §§1–3).

   If some elimination k of Δ leaves no cell of type ≡, then a step can be made
   from every s reached by taking cells of the highest dimension first, as long as s
   leaves a cell (`never_stuck`). For that: the contracted cells of k are
   independent (`independent`), and each cell that s has contracted is joined, by
   cells that k contracts, to a cell that k contracts (`follows`). *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractDualSide Core.ContractDualCells Core.ContractOrder.
Import ListNotations.

(* The size of a term, to exclude that a value is a part of itself *)
Fixpoint weight {K} (t : Tm K) : nat := match t with var _ => 0 | coh _ _ s | former _ _ s => S (weights s) end
with weights {K} (s : Sub K) : nat := match s with sub_empty => 0 | sub_extend s t => weights s + weight t end.
Lemma weight_in {K} : (forall (t : Tm K) s i, In i (tm_vars t) -> weight (sub_lookup s i) <= weight (subst_tm t s)) /\ (forall (q : Sub K) s i, In i (sub_vars q) -> weight (sub_lookup s i) <= weights (compose q s)).
Proof.
  apply (syntax_ind K (fun _ => True) (fun t => forall s i, In i (tm_vars t) -> weight (sub_lookup s i) <= weight (subst_tm t s)) (fun q => forall s i, In i (sub_vars q) -> weight (sub_lookup s i) <= weights (compose q s)));
    try exact I; intros; cbn [tm_vars sub_vars subst_tm compose weight weights] in *; auto.
  - destruct H as [->|[]]. lia.
  - contradiction.
  - apply in_app_iff in H1 as [h|h]; [specialize (H s0 i h)|specialize (H0 s0 i h)]; lia.
Qed.
Lemma part_smaller {K} (t : Tm K) s i : is_var t = false -> In i (tm_vars t) -> weight (sub_lookup s i) < weight (subst_tm t s).
Proof. destruct t; try discriminate; intros _ h; cbn [tm_vars subst_tm weight] in *; pose proof (proj2 weight_in _ s i h); lia. Qed.

Section Elimination.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis plain : plain_reads cell T.
Local Notation refl_ := (refl_ cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T).

Definition solved (D : Ctx K) (s : Sub K) c := exists B a b, lookup D c = Some (eqv B a b) /\ subst_tm a s = subst_tm b s /\ sub_lookup s c = refl_ (subst_ty B s) (subst_tm a s).
Lemma solved_agree D r s c : ctx_in D = true -> (forall i, i < len D -> sub_lookup r i = sub_lookup s i) -> solved D r c -> solved D s c.
Proof.
  intros inside e (B & a & b & at_ & same_ & here). exists B, a, b. split; [exact at_|]. pose proof (lookup_scope _ _ _ inside at_) as sc. cbn [ty_in] in sc. apply andb_true_iff in sc as [sB sc]. apply andb_true_iff in sc as [sa sb].
  destruct (agree_in _ _ _ e) as [et em]. rewrite <- (em a sa), <- (em b sb), <- (et B sB), <- e by (now apply lookup_below in at_). now split.
Qed.
Lemma solved_then D r s c : (forall c B a b, lookup D c = Some (eqv B a b) -> lists_at false B = true) -> ctx_in D = true -> sub_len r = len D -> solved D r c -> solved D (compose r s) c.
Proof.
  intros lD inside L (B & a & b & at_ & same_ & here). exists B, a, b. split; [exact at_|]. pose proof (lookup_scope _ _ _ inside at_) as sc. cbn [ty_in] in sc. apply andb_true_iff in sc as [sB sc]. apply andb_true_iff in sc as [sa sb]. rewrite <- L in *.
  rewrite <- !(proj1 (proj2 assoc)), <- (proj1 assoc) by assumption. rewrite <- same_. split; [reflexivity|]. rewrite compose_at by (rewrite L; now apply lookup_below in at_). rewrite here. apply refl_subst. apply lists_subst. exact (lD _ _ _ _ at_).
Qed.

Lemma cell_ends D c B a b : ok_ctx D -> lookup D c = Some (eqv B a b) -> ok_tm D a B * ok_tm D b B * ok_ty D B.
Proof. intros w e. pose proof (typed_type K T _ _ _ w (ok_var K T D c _ e)) as d. inversion d; subst. now repeat split. Qed.

Context (D : Ctx K) (wD : ok_ctx D).
Let lD c B a b (h : lookup D c = Some (eqv B a b)) : lists_at false B = true := typed_lists T D B (snd (cell_ends D c B a b wD h)).
Local Notation n := (len D).
Local Notation iD := (ctx_scope K T D wD).
Local Notation step_ := (step refl_ n).
Local Notation eliminates := (eliminates cell D).
Local Notation elim_scope := (elim_scope cell D iD). Local Notation elim_in := (elim_in cell D iD).
Local Notation cell_scope := (cell_scope D iD). Local Notation ends_scope := (ends_scope D iD).
Local Notation then_tm := (then_tm cell D iD). Local Notation then_ty := (then_ty cell D iD).
Implicit Types (s : Sub K) (hs : list nat) (c m x y : nat).
Lemma ends_typed c B a b p q : lookup D c = Some (eqv B a b) -> two_ends a b p q -> inhabited (ok_tm D p B) /\ inhabited (ok_tm D q B).
Proof. intros e h. destruct (cell_ends _ _ _ _ _ wD e) as [[da db] _]. destruct h as [[-> ->]|[-> ->]]; split; now constructor. Qed.

(* What the variable y of a step is *)
Lemma end_var s hs c B a b p q y : eliminates s hs -> lookup D c = Some (eqv B a b) -> two_ends a b p q -> subst_tm p s = var y -> y < n /\ kept_by s y /\ exists p0, p = var p0 /\ p0 < n /\ sub_lookup s p0 = var y /\ lookup D p0 = Some B.
Proof.
  intros e at_ ends py. destruct (var_before _ _ _ py) as [p0 [-> e0]]. destruct (ends_scope _ _ _ _ _ _ at_ ends) as [sp _]. cbn [tm_in] in sp. apply Nat.ltb_lt in sp.
  destruct (proj1 (proj2 (elim_scope s hs e)) p0 y sp) as [l k]; [rewrite e0; now left|]. split; [exact l|]. split; [exact k|]. exists p0. repeat split; auto.
  destruct (ends_typed _ _ _ _ _ _ at_ ends) as [[d] _]. now inversion d.
Qed.

(* The cells of the steps are solved. *)
Lemma elim_solved s hs : eliminates s hs -> forall c, In c hs -> solved D s c.
Proof.
  intros e. induction e as [|s hs c B a b p q y e IH at_ ends kc py ne yq cq cB]; intros d h; [destruct h|].
  destruct (elim_in s hs e) as (L & sc & st & sy). destruct (cell_scope _ _ _ _ at_) as (lc & sB & sa & sb). destruct (ends_scope _ _ _ _ _ _ at_ ends) as [sp sq]. destruct (end_var _ _ _ _ _ _ _ _ _ e at_ ends py) as [ly [ky _]].
  destruct h as [<-|h].
  - assert (both : subst_tm p (compose s (step_ y c (subst_ty B s) (subst_tm q s))) = subst_tm q s /\ subst_tm q (compose s (step_ y c (subst_ty B s) (subst_tm q s))) = subst_tm q s).
    { rewrite <- !(then_tm s hs) by assumption. split; [rewrite py; cbn [subst_tm]; now apply step_y|now apply step_off; auto]. }
    destruct both as [b1 b2]. exists B, a, b. split; [exact at_|].
    assert (e1 : subst_tm a (compose s (step_ y c (subst_ty B s) (subst_tm q s))) = subst_tm q s /\ subst_tm b (compose s (step_ y c (subst_ty B s) (subst_tm q s))) = subst_tm q s) by (destruct ends as [[-> ->]|[-> ->]]; auto).
    destruct e1 as [-> ->]. split; [reflexivity|]. rewrite compose_at by lia. rewrite kc. cbn [subst_tm]. rewrite step_at, Nat.eqb_refl by exact lc. rewrite <- (then_ty s hs) by assumption. now rewrite step_ty by auto.
  - apply solved_then; [exact lD|exact iD|exact L|now apply IH].
Qed.
Lemma solved_ends s c B a b p q : solved D s c -> lookup D c = Some (eqv B a b) -> two_ends a b p q -> subst_tm p s = subst_tm q s /\ sub_lookup s c = refl_ (subst_ty B s) (subst_tm q s).
Proof. intros (B' & a' & b' & at' & e & r) at_ h. rewrite at_ in at'. injection at' as <- <- <-. destruct h as [[-> ->]|[-> ->]]; split; congruence. Qed.
Lemma ends_solved s c B a b p q : lookup D c = Some (eqv B a b) -> two_ends a b p q -> subst_tm p s = subst_tm q s -> sub_lookup s c = refl_ (subst_ty B s) (subst_tm q s) -> solved D s c.
Proof. intros at_ h e r. exists B, a, b. split; [exact at_|]. destruct h as [[-> ->]|[-> ->]]; split; congruence. Qed.

(* A solution factors. *)
Lemma elim_factors s hs r : eliminates s hs -> (forall c, In c hs -> solved D r c) -> forall i, i < n -> subst_tm (sub_lookup s i) r = sub_lookup r i.
Proof.
  intros e. induction e as [|s hs c B a b p q y e IH at_ ends kc py ne yq cq cB]; intros sol i lt; [now rewrite ids_at|].
  specialize (IH (fun d h => sol d (or_intror h))). destruct (elim_in s hs e) as (L & sc & st & sy). destruct (cell_scope _ _ _ _ at_) as (lc & sB & sa & sb). destruct (ends_scope _ _ _ _ _ _ at_ ends) as [sp sq]. destruct (end_var _ _ _ _ _ _ _ _ _ e at_ ends py) as [ly [ky _]].
  destruct (agree_in n (compose s r) r) as [et em]; [intros j lj; rewrite compose_at by lia; now apply IH|].
  destruct (solved_ends _ _ _ _ _ _ _ (sol c (or_introl eq_refl)) at_ ends) as [pq rc]. rewrite <- (em p sp), <- (em q sq), <- !(then_tm s hs) in pq by assumption. rewrite py in pq. cbn [subst_tm] in pq.
  rewrite <- (em q sq), <- (et B sB), <- (then_tm s hs), <- (then_ty s hs) in rc by assumption.
  set (u := subst_tm q s) in *. rewrite compose_at by lia. set (st_ := step_ y c (subst_ty B s) u). assert (Ls : sub_len st_ = n) by apply put_len.
  assert (si : tm_in n (sub_lookup s i) = true) by (change (tm_in n (subst_tm (var i) s) = true); apply st; now apply Nat.ltb_lt).
  assert (st_r : forall j, j < n -> sub_lookup (compose st_ r) j = sub_lookup r j).
  { intros j lj. rewrite compose_at by lia. unfold st_. rewrite step_at by exact lj. destruct (Nat.eqb_spec j c) as [->|]; [|destruct (Nat.eqb_spec j y) as [->|]; [now symmetry|reflexivity]].
    rewrite refl_subst by (first [eapply lD; eassumption | apply lists_subst; eapply lD; eassumption | apply lists_subst; apply lists_subst; eapply lD; eassumption]). rewrite rc. f_equal. rewrite (proj1 assoc) by (unfold set_var; rewrite arguments_length, length_map, length_seq; now apply sy). apply (proj1 agree). intros k hk. pose proof (proj1 (proj1 vars_below _ _) (sy B sB)) as f. rewrite Forall_forall in f. specialize (f k hk).
    rewrite compose_at by (unfold set_var; rewrite arguments_length, length_map, length_seq; exact f). rewrite lookup_set by exact ly. destruct (Nat.eqb_spec k y) as [->|]; [now symmetry|reflexivity]. }
  rewrite (proj1 (proj2 assoc)) by now rewrite Ls. rewrite <- (IH i lt). exact (proj2 (agree_in n _ _ st_r) _ si).
Qed.

(* Terms of type B joined by cells of the steps *)
Inductive linked (hs : list nat) (B : Ty K) : Tm K -> Tm K -> Prop :=
| linked_here t : linked hs B t t
| linked_on t p q c a b : linked hs B t p -> In c hs -> lookup D c = Some (eqv B a b) -> two_ends a b p q -> linked hs B t q.
Lemma linked_trans hs B t u v : linked hs B t u -> linked hs B u v -> linked hs B t v. Proof. intros h k. induction k as [|u p q c a b k IH hc at_ ends]; [exact h|exact (linked_on hs B t p q c a b (IH h) hc at_ ends)]. Qed.
Lemma ends_sym (a b p q : Tm K) : two_ends a b p q -> two_ends a b q p. Proof. unfold two_ends. tauto. Qed.
Lemma linked_sym hs B t u : linked hs B t u -> linked hs B u t.
Proof. intros h. induction h as [|t p q c a b h IH hc at_ ends]; [constructor|]. eapply linked_trans; [|exact IH]. eapply linked_on; [constructor|exact hc|exact at_|now apply ends_sym]. Qed.
Lemma linked_more hs hs' B t u : incl hs hs' -> linked hs B t u -> linked hs' B t u. Proof. intros i h. induction h as [|t p q c a b h IH hc at_ ends]; [constructor|exact (linked_on hs' B t p q c a b IH (i c hc) at_ ends)]. Qed.
Lemma linked_same hs B t u s : linked hs B t u -> (forall c a b, In c hs -> lookup D c = Some (eqv B a b) -> solved D s c) -> subst_tm t s = subst_tm u s.
Proof. intros h sol. induction h as [|t p q c a b h IH hc at_ ends]; [reflexivity|]. rewrite IH. now apply (solved_ends s c B a b p q (sol c a b hc at_) at_). Qed.
Lemma linked_typed hs B t u : linked hs B t u -> inhabited (ok_tm D t B) -> inhabited (ok_tm D u B). Proof. intros h. induction h as [|t p q c a b h IH hc at_ ends]; [auto|]. intros _. now apply (ends_typed _ _ _ _ _ _ at_ ends). Qed.
Lemma var_type x B : ok_tm D (var x) B -> lookup D x = Some B. Proof. intros d. now inversion d. Qed.

Definition root s hs (v e : Tm K) : Prop := (is_var e = false /\ is_var v = false) \/ (exists m, e = var m /\ In m hs /\ is_var v = false) \/ (exists k, e = var k /\ v = var k).
Lemma elim_linked s hs : eliminates s hs -> forall x A, lookup D x = Some A -> exists e, linked hs A (var x) e /\ root s hs (sub_lookup s x) e.
Proof.
  intros e. induction e as [|s hs c B a b p q y e IH at_ ends kc py ne yq cq cB]; intros x A ax.
  - exists (var x). split; [constructor|]. right. right. exists x. split; [reflexivity|apply ids_at].
  - destruct (elim_in s hs e) as (L & sc & st & sy). destruct (cell_scope _ _ _ _ at_) as (lc & sB & sa & sb). destruct (end_var _ _ _ _ _ _ _ _ _ e at_ ends py) as [ly [ky [p0 [ep [lp [e0 ap]]]]]]. pose proof (lookup_below _ _ _ ax) as lx.
    set (u := subst_tm q s) in *. rewrite compose_at by lia. destruct (IH x A ax) as [f [j r]]. apply (linked_more _ (c :: hs)) in j; [|now apply incl_tl, incl_refl].
    destruct r as [[r1 r2]|[[m [-> [hm r]]]|[k [-> r]]]].
    + exists f. split; [exact j|]. left. split; [exact r1|now apply still_no_var].
    + exists (var m). split; [exact j|]. right. left. exists m. repeat split; [now right|now apply still_no_var].
    + rewrite r. cbn [subst_tm]. assert (lk : k < n) by (apply (proj1 (proj2 (elim_scope s hs e)) x k lx); rewrite r; now left). rewrite step_at by exact lk.
      destruct (Nat.eqb_spec k c) as [->|nc]; [exists (var c); split; [exact j|]; right; left; exists c; repeat split; [now left|apply refl_no_var]|].
      destruct (Nat.eqb_spec k y) as [->|nk]; [|exists (var k); split; [exact j|]; right; right; now exists k].
      destruct (IH p0 B ap) as [f0 [j0 r0]]. rewrite e0 in r0. destruct r0 as [[_ r0]|[[m [_ [_ r0]]]|[k [-> r0]]]]; [discriminate r0..|]. injection r0 as <-.
      assert (same_ : A = B).
      { assert (h1 : inhabited (ok_tm D (var y) A)) by (eapply linked_typed; [exact j|constructor; now constructor]). assert (h2 : inhabited (ok_tm D (var y) B)) by (eapply linked_typed; [exact j0|constructor; now constructor]). destruct h1 as [h1], h2 as [h2]. exact (ok_unique K T _ _ _ _ h1 h2). }
      subst A. assert (across : linked (c :: hs) B (var x) q).
      { eapply linked_trans; [exact j|]. eapply linked_trans; [apply linked_sym; eapply linked_more; [|exact j0]; apply incl_tl, incl_refl|]. rewrite <- ep. eapply linked_on; [constructor|now left|exact at_|exact ends]. }
      destruct (is_var q) eqn:vq; [|exists q; split; [exact across|]; left; split; [exact vq|now apply still_no_var]].
      destruct q as [q0| |]; try discriminate. destruct (ends_typed _ _ _ _ _ _ at_ ends) as [_ [dq]]. destruct (IH q0 B (var_type _ _ dq)) as [f1 [j1 r1]]. exists f1. split; [eapply linked_trans; [exact across|eapply linked_more; [|exact j1]; apply incl_tl, incl_refl]|].
      change (sub_lookup s q0) with u in r1. destruct r1 as [r1|[[m [-> [hm r1]]]|r1]]; [now left|right; left; exists m; repeat split; [now right|exact r1]|now (right; right)].
Qed.

(* The contracted cells are independent: for each of them some substitution
   solves the others, and has at the ends of this one a variable z and a term w
   without z. The elimination is this substitution followed by z := w. *)
Record without (s : Sub K) hs m (t : Sub K) z (w r : Tm K) : Prop := {
  w_len : sub_len t = n; w_in : sub_in n t = true; w_w : tm_in n w = true; w_z : z < n; w_zm : z <> m; w_m : sub_lookup t m = var m;
  w_no : ~ In z (tm_vars w); w_nm : ~ In m (tm_vars w); w_r : is_var r = false; w_wr : incl (tm_vars w) (tm_vars r);
  w_others : forall c, In c hs -> c <> m -> solved D t c;
  w_ends : exists B a b p q, lookup D m = Some (eqv B a b) /\ two_ends a b p q /\ subst_tm p t = var z /\ subst_tm q t = w;
  w_s : forall i, i < n -> sub_lookup s i = subst_tm (sub_lookup t i) (put n z m w r) }.
Lemma lookup_in (t : Sub K) i : sub_in n t = true -> i < sub_len t -> tm_in n (sub_lookup t i) = true.
Proof. intros sc lt. apply in_scope. intros x h. apply (lookup_vars t i lt) in h. pose proof (proj1 (proj2 (proj2 vars_below) _ _) sc) as f. rewrite Forall_forall in f. now apply f. Qed.
Lemma through_tm (s t r : Sub K) (x : Tm K) : sub_len t = n -> sub_len s = n -> (forall i, i < n -> sub_lookup s i = subst_tm (sub_lookup t i) r) -> tm_in n x = true -> subst_tm x s = subst_tm (subst_tm x t) r.
Proof. intros L Ls e sc. rewrite (proj1 (proj2 assoc)) by now rewrite L. apply (proj2 (agree_in n _ _ (fun i lt => eq_trans (e i lt) (eq_sym (compose_at t r i ltac:(rewrite L; exact lt)))))). exact sc. Qed.
Lemma through_ty (s t r : Sub K) (A : Ty K) : sub_len t = n -> sub_len s = n -> (forall i, i < n -> sub_lookup s i = subst_tm (sub_lookup t i) r) -> ty_in n A = true -> subst_ty A s = subst_ty (subst_ty A t) r.
Proof. intros L Ls e sc. rewrite (proj1 assoc) by now rewrite L. apply (proj1 (agree_in n _ _ (fun i lt => eq_trans (e i lt) (eq_sym (compose_at t r i ltac:(rewrite L; exact lt)))))). exact sc. Qed.
(* If w is a variable, z and w can be exchanged. *)
Lemma without_swap s hs m t z w0 (r : Tm K) : without s hs m t z (var w0) r ->
  exists t', without s hs m t' z (var w0) r /\ (forall j, j < n -> sub_lookup t j = var z -> sub_lookup t' j = var w0) /\
    (forall j x, j < n -> x < n -> sub_lookup t j = var x -> x <> z -> x <> w0 -> sub_lookup t' j = var x).
Proof.
  intros [L sc ww lz zm tm no nm rv wr oth (B & a & b & p & q & at_ & ends & pz & qw) ts]. assert (wm : w0 <> m) by (intros ->; apply nm; now left). cbn [tm_in] in ww. apply Nat.ltb_lt in ww. assert (zw : z <> w0) by (intros ->; apply no; now left).
  set (sw := put (K := K) n z w0 (var w0) (var z)). assert (sa : forall i, i < n -> sub_lookup sw i = if Nat.eqb i w0 then var z else if Nat.eqb i z then var w0 else var i) by (intros; now apply put_at).
  assert (sz : sub_lookup sw z = var w0) by (rewrite sa by exact lz; destruct (Nat.eqb_spec z w0); [contradiction|now rewrite Nat.eqb_refl]). assert (sw0 : sub_lookup sw w0 = var z) by (rewrite sa by exact ww; now rewrite Nat.eqb_refl).
  assert (lm : m < n) by (eapply cell_scope; exact at_). destruct (ends_scope _ _ _ _ _ _ at_ ends) as [sp sq].
  exists (compose t sw). split; [|split; [intros j lj e; rewrite compose_at, e by lia; exact sz|intros j x lj lx e n1 n2; rewrite compose_at, e by lia; cbn [subst_tm]; rewrite sa by exact lx; destruct (Nat.eqb_spec x w0); [contradiction|]; destruct (Nat.eqb_spec x z); [contradiction|reflexivity]]]. constructor; auto.
  - now rewrite compose_len.
  - apply sub_in_all. intros i x li hx. rewrite compose_len in li. rewrite compose_at in hx by exact li. apply vars_here in hx as [j [h1 h2]]. assert (lj : j < n) by exact (proj1 (in_scope _ _) (lookup_in t i sc li) j h1).
    rewrite sa in h2 by exact lj. destruct (Nat.eqb j w0), (Nat.eqb j z); destruct h2 as [<-|[]]; auto.
  - cbn. now apply Nat.ltb_lt.
  - rewrite compose_at by lia. rewrite tm. cbn [subst_tm]. rewrite sa by exact lm. destruct (Nat.eqb_spec m w0) as [->|]; [now destruct wm|]. destruct (Nat.eqb_spec m z) as [->|]; [now destruct zm|reflexivity].
  - intros c hc nc. apply solved_then; [exact lD|exact iD|exact L|now apply oth].
  - exists B, a, b, q, p. split; [exact at_|]. split; [now apply ends_sym|]. rewrite <- !(proj1 (proj2 assoc)) by (now rewrite L). rewrite pz, qw. cbn [subst_tm]. now split.
  - intros i li. assert (Lsw : sub_len sw = n) by apply put_len. rewrite ts by exact li. rewrite compose_at by lia. rewrite (proj1 (proj2 assoc)) by (rewrite Lsw; apply lookup_in; [exact sc|lia]).
    apply (proj1 (proj2 agree)). intros j hj. assert (lj : j < n) by exact (proj1 (in_scope _ _) (lookup_in t i sc ltac:(lia)) j hj).
    rewrite compose_at by lia. rewrite sa by exact lj. rewrite put_at by exact lj. destruct (Nat.eqb_spec j w0) as [->|n1]; [|destruct (Nat.eqb_spec j z) as [->|n2]]; cbn [subst_tm]; rewrite ?put_at by auto.
    + destruct (Nat.eqb_spec w0 m); [contradiction|]. destruct (Nat.eqb_spec w0 z); [congruence|]. destruct (Nat.eqb_spec z m); [contradiction|]. now rewrite Nat.eqb_refl.
    + destruct (Nat.eqb_spec z m); [contradiction|]. destruct (Nat.eqb_spec w0 m); [contradiction|]. destruct (Nat.eqb_spec w0 z); [congruence|reflexivity].
    + destruct (Nat.eqb_spec j m) as [->|]; [reflexivity|]. destruct (Nat.eqb_spec j z); [contradiction|reflexivity].
Qed.

(* refl_u has the variables of u. *)
Lemma refl_has (B : Ty K) u : incl (tm_vars u) (tm_vars (refl_ B u)).
Proof.
  unfold Contract.refl_. cbn [refl_at]. match goal with |- context [coherence cell ?r ?D ?A ?s] => destruct (coherence_form cell r D A s) as [[? [? [? [_ ->]]]]| ->] end; cbn [tm_vars sub_vars]; apply incl_appr, incl_refl.
Qed.
(* One more step, when its variable y and its cell c are not touched by z := w *)
Lemma without_step s hs m t z (w r : Tm K) c B a b p q y : eliminates s hs -> without s hs m t z w r ->
  lookup D c = Some (eqv B a b) -> two_ends a b p q -> sub_lookup s c = var c -> subst_tm p s = var y -> y <> c ->
  ~ In y (tm_vars (subst_tm q s)) -> ~ In c (tm_vars (subst_tm q s)) -> ~ In c (ty_vars (subst_ty B s)) ->
  subst_tm p t = var y -> sub_lookup t c = var c -> y <> z -> y <> m -> c <> z -> c <> m ->
  exists (t' : Sub K) (w' r' : Tm K), without (compose s (step_ y c (subst_ty B s) (subst_tm q s))) (c :: hs) m t' z w' r'.
Proof.
  intros e [L sc ww lz zm tm no nm rv wr oth (B' & a' & b' & p' & q' & at' & ends' & pz & qw) ts] at_ ends kc py ne yq cq cB pt tc yz ym cz cm.
  destruct (elim_in s hs e) as (Ls & ss & st & sy). destruct (cell_scope _ _ _ _ at_) as (lc & sB & sa & sb). destruct (ends_scope _ _ _ _ _ _ at_ ends) as [sp sq]. destruct (end_var _ _ _ _ _ _ _ _ _ e at_ ends py) as [ly _].
  assert (lm : m < n) by (eapply cell_scope; exact at'). destruct (ends_scope _ _ _ _ _ _ at' ends') as [sp' sq'].
  set (th := put n z m w r) in *. assert (Lth : sub_len th = n) by apply put_len. assert (tha : forall i, i < n -> sub_lookup th i = if Nat.eqb i m then r else if Nat.eqb i z then w else var i) by (intros; now apply put_at).
  assert (tQ : tm_in n (subst_tm q t) = true) by (apply subst_in; now rewrite ?L). assert (tB : ty_in n (subst_ty B t) = true) by (apply subst_in; now rewrite ?L).
  assert (eu : subst_tm q s = subst_tm (subst_tm q t) th) by now apply through_tm. assert (eB : subst_ty B s = subst_ty (subst_ty B t) th) by now apply through_ty.
  set (Q := subst_tm q t) in *. set (C := subst_ty B t) in *. rewrite eu in yq, cq. rewrite eB in cB. rewrite eu, eB. set (u := subst_tm Q th) in *. set (Cs := subst_ty C th) in *.
  (* what is in Q or C is in u or Cs *)
  assert (inQ : forall i, In i (tm_vars Q) -> incl (tm_vars (sub_lookup th i)) (tm_vars u)) by (intros; now apply through_in).
  assert (inC : forall i, In i (ty_vars C) -> incl (tm_vars (sub_lookup th i)) (ty_vars Cs)) by (intros; now apply through_in).
  assert (thz : sub_lookup th z = w) by (rewrite tha by exact lz; destruct (Nat.eqb_spec z m) as [|_]; [contradiction|now rewrite Nat.eqb_refl]). assert (thm : sub_lookup th m = r) by (rewrite tha by exact lm; now rewrite Nat.eqb_refl).
  assert (oth_ : forall i, i < n -> i <> z -> i <> m -> sub_lookup th i = var i) by (intros i li n1 n2; rewrite tha by exact li; destruct (Nat.eqb_spec i m) as [|_]; [contradiction|]; destruct (Nat.eqb_spec i z) as [|_]; [contradiction|reflexivity]).
  assert (yQ : ~ In y (tm_vars Q)) by (intros h; apply yq, (inQ y h); rewrite oth_ by auto; now left). assert (cQ : ~ In c (tm_vars Q)) by (intros h; apply cq, (inQ c h); rewrite oth_ by auto; now left).
  assert (cC : ~ In c (ty_vars C)) by (intros h; apply cB, (inC c h); rewrite oth_ by auto; now left).
  assert (zQ : In z (tm_vars Q) -> ~ In y (tm_vars w) /\ ~ In c (tm_vars w)) by (intros h; apply inQ in h; rewrite thz in h; split; intros k; apply h in k; contradiction).
  assert (mQ : In m (tm_vars Q) -> ~ In y (tm_vars r) /\ ~ In c (tm_vars r)) by (intros h; apply inQ in h; rewrite thm in h; split; intros k; apply h in k; contradiction).
  assert (zC : In z (ty_vars C) -> ~ In c (tm_vars w)) by (intros h; apply inC in h; rewrite thz in h; intros k; apply h in k; contradiction).
  assert (mC : In m (ty_vars C) -> ~ In c (tm_vars r)) by (intros h; apply inC in h; rewrite thm in h; intros k; apply h in k; contradiction).
  set (one := step_ y c C Q). set (two := step_ y c Cs u).
  assert (o1 : forall i, i < n -> sub_lookup one i = if Nat.eqb i c then refl_ (subst_ty C (set_var n y Q)) Q else if Nat.eqb i y then Q else var i) by (intros; now apply step_at).
  assert (o2 : forall i, i < n -> sub_lookup two i = if Nat.eqb i c then refl_ (subst_ty Cs (set_var n y u)) u else if Nat.eqb i y then u else var i) by (intros; now apply step_at).
  assert (L1 : sub_len one = n) by apply put_len. assert (L2 : sub_len two = n) by apply put_len.
  assert (o1n : forall i, i < n -> i <> c -> i <> y -> sub_lookup one i = var i) by (intros i li n1 n2; rewrite o1 by exact li; destruct (Nat.eqb_spec i c) as [|_]; [contradiction|]; destruct (Nat.eqb_spec i y) as [|_]; [contradiction|reflexivity]).
  assert (o2n : forall i, i < n -> i <> c -> i <> y -> sub_lookup two i = var i) by (intros i li n1 n2; rewrite o2 by exact li; destruct (Nat.eqb_spec i c) as [|_]; [contradiction|]; destruct (Nat.eqb_spec i y) as [|_]; [contradiction|reflexivity]).
  assert (vC : forall i, In i (ty_vars C) -> i < n) by (pose proof (proj1 (proj1 vars_below _ _) tB) as f; now rewrite Forall_forall in f).
  assert (vQ : forall i, In i (tm_vars Q) -> i < n) by exact (proj1 (in_scope _ _) tQ).
  (* w and r after the step are as if the end had not been replaced *)
  assert (w_same : subst_tm w one = subst_tm w two).
  { apply (proj1 (proj2 agree)). intros i hi. assert (li : i < n) by exact (proj1 (in_scope _ _) ww i hi). rewrite o1, o2 by exact li. destruct (Nat.eqb_spec i c) as [->|nc].
    - assert (Qs : u = Q) by (apply (proj1 (proj2 fixes)); intros j hj; apply oth_; [now apply vQ|intros ->; now apply (proj2 (zQ hj))|intros ->; apply (proj2 (mQ hj)); now apply wr]).
      assert (CC : Cs = C) by (apply (proj1 fixes); intros j hj; apply oth_; [now apply vC|intros ->; now apply (zC hj)|intros ->; apply (mC hj); now apply wr]). now rewrite Qs, CC.
    - destruct (Nat.eqb_spec i y) as [->|]; [|reflexivity]. symmetry. apply (proj1 (proj2 fixes)). intros j hj. apply oth_; [now apply vQ|intros ->; now apply (proj1 (zQ hj))|intros ->; apply (proj1 (mQ hj)); now apply wr]. }
  assert (set_ : forall v i, sub_lookup (set_var n y v) i = if Nat.eqb i y then v else var (K := K) i) by (intros; now apply lookup_set).
  assert (cone : forall x, In x (tm_vars (refl_ (subst_ty C (set_var n y Q)) Q)) -> In x (tm_vars Q) \/ In x (ty_vars C)).
  { intros x h. apply refl_vars in h. apply in_app_iff in h as [h|h]; [|now left]. apply (proj1 vars_through) in h as [k [h1 h2]]. rewrite set_ in h2. destruct (Nat.eqb_spec k y); [now left|]. destruct h2 as [<-|[]]. now right. }
  assert (one_in : sub_in n one = true).
  { apply sub_in_all. intros i x li hx. rewrite L1 in li. rewrite o1 in hx by exact li. destruct (Nat.eqb i c); [apply cone in hx as [hx|hx]; auto|]. destruct (Nat.eqb i y); [now apply vQ|]. destruct hx as [<-|[]]. exact li. }
  assert (out : forall x, x <> y -> x <> c -> ~ In x (tm_vars w) -> (In x (tm_vars Q) -> ~ In y (tm_vars w) /\ ~ In c (tm_vars w)) -> (In x (ty_vars C) -> ~ In c (tm_vars w)) -> ~ In x (tm_vars (subst_tm w one))).
  { intros x xy xc xw hQ hC h. apply vars_here in h as [j [h1 h2]]. assert (lj : j < n) by exact (proj1 (in_scope _ _) ww j h1). rewrite o1 in h2 by exact lj. destruct (Nat.eqb_spec j c) as [->|]; [apply cone in h2 as [h2|h2]; [now apply (proj2 (hQ h2))|now apply (hC h2)]|].
    destruct (Nat.eqb_spec j y) as [->|]; [now apply (proj1 (hQ h2))|]. destruct h2 as [<-|[]]. contradiction. }
  assert (tyt : forall v, tm_in n v = true -> subst_tm v (compose t one) = subst_tm (subst_tm v t) one) by (intros v hv; symmetry; apply assoc; now rewrite L).
  exists (compose t one), (subst_tm w one), (subst_tm r two). constructor; auto.
  - now rewrite compose_len.
  - apply subst_in; [now rewrite L1|exact one_in].
  - apply subst_in; [now rewrite L1|exact one_in].
  - rewrite compose_at by lia. rewrite tm. cbn [subst_tm]. apply o1n; [exact lm|congruence|congruence].
  - apply out; [congruence|congruence|exact nm|intros h; destruct (mQ h) as [h1 h2]; split; intros k; apply wr in k; contradiction|intros h k; apply wr in k; now apply (mC h)].
  - now apply still_no_var.
  - rewrite w_same. intros x h. apply vars_here in h as [j [h1 h2]]. exact (proj1 (proj2 through_in) r two j (wr j h1) x h2).
  - intros d [<-|h] nd; [|apply solved_then; [exact lD|exact iD|exact L|now apply oth]]. apply (ends_solved _ _ B a b p q at_ ends).
    + rewrite !tyt by assumption. rewrite pt. cbn [subst_tm]. fold Q. unfold one. rewrite step_y by assumption. symmetry. now apply step_off.
    + rewrite compose_at by lia. rewrite tc. cbn [subst_tm]. rewrite o1, Nat.eqb_refl by exact lc. rewrite tyt by exact sq. fold Q. unfold one at 2. rewrite (step_off cell D y c C Q Q) by assumption.
      f_equal. rewrite <- (proj1 assoc) by now rewrite L. fold C. symmetry. now apply step_ty.
  - exists B', a', b', p', q'. split; [exact at'|]. split; [exact ends'|]. rewrite !tyt by assumption. rewrite pz, qw. split; [|reflexivity]. cbn [subst_tm]. apply o1n; auto.
  - intros i li. rewrite !compose_at by lia. fold two. rewrite ts by exact li. assert (hi : tm_in n (sub_lookup t i) = true) by (apply lookup_in; [exact sc|lia]).
    rewrite !(proj1 (proj2 assoc)) by (now rewrite ?Lth, ?L1). apply (proj1 (proj2 agree)). intros j hj. assert (lj : j < n) by exact (proj1 (in_scope _ _) hi j hj). rewrite !compose_at by lia.
    set (new := put n z m (subst_tm w one) (subst_tm r two)). assert (na : forall k, k < n -> sub_lookup new k = if Nat.eqb k m then subst_tm r two else if Nat.eqb k z then subst_tm w one else var k) by (intros; now apply put_at).
    assert (ro : ~ In y (tm_vars r) -> ~ In c (tm_vars r) -> subst_tm r two = r) by (intros h1 h2; apply (proj1 (proj2 fixes)); intros k hk; destruct (Nat.lt_ge_cases k n) as [lk|gk]; [apply o2n; [exact lk|intros ->; contradiction..]|]; apply lookup_out; lia).
    assert (wo : ~ In y (tm_vars w) -> ~ In c (tm_vars w) -> subst_tm w one = w) by (intros h1 h2; now apply step_off).
    assert (Qn : subst_tm Q new = u).
    { apply (proj1 (proj2 agree)). intros k hk. rewrite na, tha by now apply vQ. destruct (Nat.eqb_spec k m) as [->|]; [now apply ro; apply (mQ hk)|]. destruct (Nat.eqb_spec k z) as [->|]; [now apply wo; apply (zQ hk)|reflexivity]. }
    rewrite tha, o1 by exact lj. destruct (Nat.eqb_spec j m) as [->|nm']; [|destruct (Nat.eqb_spec j z) as [->|nz]].
    + destruct (Nat.eqb_spec m c) as [|_]; [congruence|]. destruct (Nat.eqb_spec m y) as [|_]; [congruence|]. cbn [subst_tm]. rewrite na by exact lm. now rewrite Nat.eqb_refl.
    + destruct (Nat.eqb_spec z c) as [|_]; [congruence|]. destruct (Nat.eqb_spec z y) as [|_]; [congruence|]. cbn [subst_tm]. rewrite na by exact lz. destruct (Nat.eqb_spec z m) as [|_]; [contradiction|]. rewrite Nat.eqb_refl. now symmetry.
    + cbn [subst_tm]. rewrite o2 by exact lj. destruct (Nat.eqb_spec j c) as [->|nc]; [|destruct (Nat.eqb_spec j y) as [->|ny]; [now symmetry|]].
      * rewrite refl_subst by (first [eapply lD; eassumption | apply lists_subst; eapply lD; eassumption | apply lists_subst; apply lists_subst; eapply lD; eassumption]). rewrite Qn. f_equal. unfold Cs. rewrite !(proj1 assoc) by (unfold set_var; rewrite ?arguments_length, ?length_map, ?length_seq, ?Lth; assumption). apply (proj1 agree). intros k hk. pose proof (vC k hk) as lk.
        rewrite !compose_at by (unfold set_var; rewrite ?arguments_length, ?length_map, ?length_seq, ?Lth; assumption). rewrite set_, tha by exact lk.
        assert (via_set : forall v, ~ In c (tm_vars v) -> (forall x, In x (tm_vars v) -> x < n) -> subst_tm v (set_var n y u) = subst_tm v two) by (intros v h1 h2; apply (proj1 (proj2 agree)); intros x hx; rewrite set_, o2 by auto; destruct (Nat.eqb_spec x c) as [->|]; [contradiction|reflexivity]).
        destruct (Nat.eqb_spec k m) as [->|]; [destruct (Nat.eqb_spec m y) as [|_]; [congruence|]; cbn [subst_tm]; rewrite na by exact lm; rewrite Nat.eqb_refl; apply (proj1 (proj2 agree)); intros x hx; rewrite set_; destruct (Nat.lt_ge_cases x n) as [lx|gx]|].
        1: rewrite o2 by exact lx; destruct (Nat.eqb_spec x c) as [->|]; [now apply (mC hk) in hx|reflexivity].
        1: destruct (Nat.eqb_spec x y) as [->|]; [lia|]; now rewrite lookup_out by lia.
        destruct (Nat.eqb_spec k z) as [->|]; [destruct (Nat.eqb_spec z y) as [|_]; [congruence|]; cbn [subst_tm]; rewrite na by exact lz; destruct (Nat.eqb_spec z m) as [|_]; [contradiction|]; rewrite Nat.eqb_refl, w_same; apply via_set; [now apply zC|exact (proj1 (in_scope _ _) ww)]|].
        cbn [subst_tm]. rewrite set_. destruct (Nat.eqb_spec k y); [now symmetry|]. cbn [subst_tm]. rewrite na by exact lk. destruct (Nat.eqb_spec k m) as [|_]; [contradiction|]. destruct (Nat.eqb_spec k z) as [|_]; [contradiction|reflexivity].
      * cbn [subst_tm]. rewrite na by exact lj. destruct (Nat.eqb_spec j m) as [|_]; [contradiction|]. destruct (Nat.eqb_spec j z) as [|_]; [contradiction|reflexivity].
Qed.
Theorem independent s hs : eliminates s hs -> forall m, In m hs -> exists t z (w r : Tm K), without s hs m t z w r.
Proof.
  intros e. induction e as [|s hs c B a b p q y e IH at_ ends kc py ne yq cq cB]; intros m hm; [destruct hm|].
  destruct (elim_in s hs e) as (L & sc & st & sy). destruct (cell_scope _ _ _ _ at_) as (lc & sB & sa & sb). destruct (ends_scope _ _ _ _ _ _ at_ ends) as [sp sq]. destruct (end_var _ _ _ _ _ _ _ _ _ e at_ ends py) as [ly _].
  assert (chs : ~ In c hs).
  { intros h. destruct (elim_solved s hs e c h) as (B' & a' & b' & _ & _ & k). rewrite kc in k. pose proof (refl_no_var cell (subst_ty B' s) (subst_tm a' s)) as v. rewrite <- k in v. discriminate. }
  destruct hm as [<-|hm].
  - exists s, y, (subst_tm q s), (refl_ (subst_ty (subst_ty B s) (set_var n y (subst_tm q s))) (subst_tm q s)). constructor; auto using refl_no_var, refl_has.
    + intros d [<-|h] nd; [contradiction|now apply (elim_solved s hs e)].
    + now exists B, a, b, p, q.
    + intros i li. now rewrite compose_at by lia.
  - assert (cm : c <> m) by (intros ->; contradiction). destruct (IH m hm) as (t & z & w & r & W).
    (* what a variable of s was in t *)
    assert (back : forall t0 z0 w0, without s hs m t0 z0 w0 r -> forall v x, tm_in n v = true -> subst_tm v s = var x -> x <> z0 /\ (subst_tm v t0 = var x /\ x <> m \/ subst_tm v t0 = var z0 /\ w0 = var x)).
    { intros t0 z0 w0 [L0 sc0 ww lz zm tm no nm rv wr oth _ ts] v x hv h. rewrite (through_tm s t0 (put n z0 m w0 r)) in h by assumption. destruct (var_before _ _ _ h) as [j [h1 h2]]. rewrite h1.
      assert (lj : j < n) by (assert (k : tm_in n (subst_tm v t0) = true) by (apply subst_in; now rewrite ?L0); rewrite h1 in k; now apply Nat.ltb_lt in k). rewrite put_at in h2 by exact lj.
      destruct (Nat.eqb_spec j m) as [->|]; [now subst r|]. destruct (Nat.eqb_spec j z0) as [->|nz]; [|injection h2 as <-; now split; [|left]]. split; [|now right]. intros ->. apply no. rewrite h2. now left. }
    assert (kc' : subst_tm (var c) s = var c) by exact kc. assert (vc : tm_in n (var (K := K) c) = true) by now apply Nat.ltb_lt.
    assert (good : forall t0 z0 w0, without s hs m t0 z0 w0 r -> (subst_tm p t0 = var y /\ y <> m) -> sub_lookup t0 c = var c -> exists (t' : Sub K) z' (w' r' : Tm K), without (compose s (step_ y c (subst_ty B s) (subst_tm q s))) (c :: hs) m t' z' w' r').
    { intros t0 z0 w0 W0 [h1 h2] h3. destruct (without_step s hs m t0 z0 w0 r c B a b p q y e W0) as (t' & w' & r' & W'); auto; [now apply (back _ _ _ W0 p y)|now apply (back _ _ _ W0 (var c) c)|now exists t', z0, w', r']. }
    destruct (back _ _ _ W p y sp py) as [yz [[p1 p2]|[p1 p2]]]; destruct (back _ _ _ W (var c) c vc kc') as [cz [[c1 c2]|[c1 c2]]]; cbn [subst_tm] in c1.
    + now apply (good t z w W).
    + subst w. destruct (without_swap _ _ _ _ _ _ _ W) as (t' & W' & h1 & h2). apply (good t' z _ W'); [split; [|exact p2]|now apply h1].
      destruct (var_before _ _ _ p1) as [j [-> h]]. cbn [subst_tm]. apply h2; auto. cbn in sp. now apply Nat.ltb_lt in sp.
    + subst w. destruct (without_swap _ _ _ _ _ _ _ W) as (t' & W' & h1 & h2). assert (ym : y <> m) by (intros ->; destruct W; apply w_nm0; now left). apply (good t' z _ W'); [split; [|exact ym]|apply h2; auto].
      destruct (var_before _ _ _ p1) as [j [-> h]]. cbn [subst_tm]. apply h1; [|exact h]. cbn in sp. now apply Nat.ltb_lt in sp.
    + rewrite p2 in c2. injection c2 as ->. contradiction.
Qed.

(* The cells to contract are the chosen ones. The coherence rule chooses all, and
   the second form displays its choice. A chosen cell of type A is taken only when
   no chosen cell between cells of type A is left. *)
Context (chosen : nat -> bool).
Definition kept_cell s c := exists B a b, lookup D c = Some (eqv B a b) /\ sub_lookup s c = var c.
Definition ready s c A := lookup D c = Some A /\ sub_lookup s c = var c /\ forall d a b, lookup D d = Some (eqv A a b) -> chosen d = true -> sub_lookup s d <> var d.
(* A chosen variable is never replaced by one that is not. *)
Definition keeps s := forall x y, x < n -> sub_lookup s x = var y -> chosen x = true -> chosen y = true.

Lemma solved_same s c d A : lookup D c = Some A -> lookup D d = Some A -> sub_lookup s c = sub_lookup s d -> solved D s d -> solved D s c.
Proof. intros h1 h2 e (B & a & b & h3 & e1 & e2). rewrite h2 in h3. injection h3 as ->. exists B, a, b. split; [exact h1|]. split; congruence. Qed.
Lemma solved_no_var s c x : solved D s c -> sub_lookup s c = var x -> False.
Proof. intros (B & a & b & _ & _ & e) h. rewrite h in e. pose proof (refl_no_var cell (subst_ty B s) (subst_tm a s)) as v. rewrite <- e in v. discriminate. Qed.
Lemma linked_var_type hs A x y : lookup D x = Some A -> linked hs A (var x) (var y) -> lookup D y = Some A.
Proof. intros h l. destruct (linked_typed _ _ _ _ l) as [d]; [constructor; now constructor|]. now apply var_type. Qed.
(* A cell of the highest dimension that is left is such a cell. *)
Definition cell_left s c : bool := match lookup D c, sub_lookup s c with Some (eqv _ _ _), var d => Nat.eqb d c | _, _ => false end.
Lemma cell_left_ok s c : cell_left s c = true <-> kept_cell s c.
Proof.
  unfold cell_left, kept_cell. destruct (lookup D c) as [[| |B a b]|]; try (split; [discriminate|now intros (? & ? & ? & [= ] & _)]).
  destruct (sub_lookup s c) as [d| |]; [|split; [discriminate|intros (? & ? & ? & _ & [= ])]..]. rewrite Nat.eqb_eq. split; [intros ->; now exists B, a, b|intros (? & ? & ? & _ & [= ->]); reflexivity].
Qed.
Lemma ready_top s c A : kept_cell s c -> lookup D c = Some A -> (forall d, chosen d = true -> kept_cell s d -> level D d <= level D c) -> ready s c A.
Proof.
  intros (B & a & b & at_ & kc) at' top. split; [exact at'|]. split; [exact kc|]. intros d a' b' atd hd kd. specialize (top d hd ltac:(now exists A, a', b')). unfold level in top. rewrite atd, at' in top. cbn [dim] in top. lia.
Qed.
Section Against.
(* Some elimination of chosen cells leaves none of them. *)
Context (k : Sub K) (hk : list nat) (ek : eliminates k hk) (hk_chosen : forall c, In c hk -> chosen c = true) (kk : keeps k) (all_gone : forall c, chosen c = true -> ~ kept_cell k c).

(* Going down: when no chosen variable of type A is left in s, s solves the cells of
   type A that k contracts. *)
Lemma going_down s hs A m : eliminates s hs -> keeps s -> (forall c, In c hs -> solved D k c) -> In m hk -> lookup D m = Some A ->
  (forall d, lookup D d = Some A -> chosen d = true -> sub_lookup s d <> var d) -> solved D s m.
Proof.
  intros e keep ks hm at_ none. destruct (elim_linked s hs e m A at_) as [f [j r]].
  assert (es : sub_lookup s m = subst_tm f s) by (apply (linked_same _ _ _ _ s j); intros; now apply (elim_solved s hs e)).
  assert (ek_ : sub_lookup k m = subst_tm f k) by (apply (linked_same _ _ _ _ k j); intros; now apply ks).
  destruct r as [[r _]|[[d [-> [hd _]]]|[d [-> vd]]]].
  - destruct (elim_solved k hk ek m hm) as (B & a & b & at' & _ & here). rewrite at_ in at'. injection at' as ->. destruct (linked_typed _ _ _ _ j) as [df]; [constructor; now constructor|].
    rewrite ek_ in here. destruct f as [|D0 A0 s0|h ix s0]; [discriminate r|inversion df|]. cbn [subst_tm] in here. symmetry in here. destruct (sphere_subst B k (lD _ _ _ _ at_)) as [p1 g1].
    destruct (refl_typed_as cell T plain D (subst_ty B k) _ _ _ _ B a b _ ltac:(first [eapply lD; eassumption | apply lists_subst; eapply lD; eassumption | apply lists_subst; apply lists_subst; eapply lD; eassumption]) here ltac:(congruence) ltac:(congruence) df) as [<- ef]. exists B, a, a. split; [exact at_|]. split; [reflexivity|]. rewrite es, ef. apply refl_subst. eapply lD; eassumption.
  - apply (solved_same s m d A at_ (linked_var_type _ _ _ _ at_ j) es). now apply (elim_solved s hs e).
  - exfalso. apply (none d (linked_var_type _ _ _ _ at_ j)); [exact (keep m d (lookup_below _ _ _ at_) vd (hk_chosen m hm))|]. apply (proj1 (proj2 (elim_scope s hs e)) m d (lookup_below _ _ _ at_)). rewrite vd. now left.
Qed.

(* c is joined to a cell that k contracts, through cells that k contracts and s
   solves. *)
Definition twin_of s c A := exists m L, In m hk /\ incl L hk /\ linked L A (var c) (var m) /\ forall d a b, In d L -> lookup D d = Some (eqv A a b) -> solved D s d.
(* What s has contracted, k solves too, and each of its cells has a twin. *)
Record follows s hs : Prop := {
  follow_solved : forall c, In c hs -> solved D k c;
  follow_twin : forall c A, In c hs -> lookup D c = Some A -> twin_of s c A }.
Lemma twin s hs c A : eliminates s hs -> keeps s -> follows s hs -> chosen c = true -> ready s c A -> (exists B a b, A = eqv B a b) -> twin_of s c A.
Proof.
  intros e keep F hc (at_ & kc & none) (B & a & b & ->). destruct (elim_linked k hk ek c _ at_) as [f [j r]].
  assert (links : forall d a' b', In d hk -> lookup D d = Some (eqv (eqv B a b) a' b') -> solved D s d).
  { intros d a' b' hd at'. apply (going_down s hs _ d e keep (follow_solved _ _ F) hd at'). intros d' at''. eapply none. exact at''. }
  pose proof (linked_same _ _ _ _ s j links) as es. cbn [subst_tm] in es. rewrite kc in es.
  destruct r as [[r _]|[[m [-> [hm _]]]|[d [-> vd]]]].
  - symmetry in es. destruct (var_before _ _ _ es) as [? [-> _]]. discriminate r.
  - exists m, hk. repeat split; auto using incl_refl.
  - exfalso. apply (all_gone d (kk c d (lookup_below _ _ _ at_) vd hc)). exists B, a, b. split; [exact (linked_var_type _ _ _ _ at_ j)|]. apply (proj1 (proj2 (elim_scope k hk ek)) c d (lookup_below _ _ _ at_)). rewrite vd. now left.
Qed.

Lemma types_in_boundary_at mid (B : Ty K) : incl (ty_vars B) (sub_vars (snd (sphere_at mid B))).
Proof.
  revert mid. induction B as [|B IH t u g|B IH t u]; intros mid; [intros x []|..].
  - destruct (sphere_arrg_cases mid B t u g) as [(k0 & ix & l & _ & -> & -> & ->) | ->]; [cbn [snd sub_vars ty_vars tm_vars]; intros x; rewrite !in_app_iff; idtac; (intros [[]|h]; exact h)|].
    specialize (IH (match g with S (S _) => true | _ => mid end)). destruct (sphere_at _ B) as [[P G] r]. cbn [snd sub_vars ty_vars] in *.
    intros x. rewrite !in_app_iff. intros [h|[h|h]]; auto.
  - specialize (IH mid). cbn [sphere_at]. destruct (sphere_at mid B) as [[P G] r]. cbn [snd sub_vars ty_vars] in *. intros x. rewrite !in_app_iff. intros [h|[h|h]]; auto.
Qed.
Lemma types_in_boundary B : inhabited (ok_ty D B) -> incl (ty_vars B) (sub_vars (boundary B)).
Proof. intros _. apply types_in_boundary_at. Qed.
Lemma refl_weight B u : weights (boundary B) + weight u < weight (refl_ B u).
Proof. unfold Contract.refl_. cbn [refl_at]. match goal with |- context [coherence cell ?r ?D ?A ?s] => destruct (coherence_form cell r D A s) as [[? [? [? [_ ->]]]]| ->] end; cbn [weight weights]; lia. Qed.

(* Every step that has the form of one can be made, and some step has it. *)
Theorem never_stuck s hs c B a b : eliminates s hs -> follows s hs -> lookup D c = Some (eqv B a b) -> sub_lookup s c = var c -> twin_of s c (eqv B a b) ->
  (exists p q y, two_ends a b p q /\ subst_tm p s = var y) /\
  forall p q y, two_ends a b p q -> subst_tm p s = var y -> let s' := compose s (step_ y c (subst_ty B s) (subst_tm q s)) in
    eliminates s' (c :: hs) /\ follows s' (c :: hs) /\ ~ In y (tm_vars (subst_tm q s)) /\ ~ In c (tm_vars (subst_tm q s)) /\ ~ In c (ty_vars (subst_ty B s)) /\ y <> c.
Proof.
  intros e F at_ kc tw. pose proof tw as (m & Lk & hm & iL & j & links). pose proof (linked_var_type _ _ _ _ at_ j) as am.
  destruct (cell_scope _ _ _ _ at_) as (lc & sB & sa & sb).
  assert (sm : sub_lookup s m = var c) by (rewrite <- kc; symmetry; exact (linked_same _ _ _ _ s j links)).
  assert (kc_ : sub_lookup k c = sub_lookup k m) by (apply (linked_same _ _ _ _ k j); intros; apply (elim_solved k hk ek); now apply iL).
  assert (kcs : solved D k c) by (apply (solved_same k c m _ at_ am kc_); now apply (elim_solved k hk ek)).
  destruct (independent k hk ek m hm) as (t & z & w & r & W).
  assert (ts : forall d, In d hs -> solved D t d).
  { intros d hd. destruct (elim_solved s hs e d hd) as (Bd & ad & bd & atd & ed). destruct (follow_twin _ _ F d _ hd atd) as (m' & L' & hm' & iL' & j' & links'). pose proof (linked_var_type _ _ _ _ atd j') as am'.
    assert (no_m : forall x, solved D s x -> x <> m) by (intros x hx ->; exact (solved_no_var s m c hx sm)).
    assert (sm' : solved D s m') by (apply (solved_same s m' d _ am' atd); [symmetry; exact (linked_same _ _ _ _ s j' links')|exact (elim_solved s hs e d hd)]).
    apply (solved_same t d m' _ atd am'); [|apply (w_others _ _ _ _ _ _ _ W); auto]. apply (linked_same _ _ _ _ t j'). intros x a' b' hx atx. apply (w_others _ _ _ _ _ _ _ W); [now apply iL'|]. apply no_m. eapply links'; eassumption. }
  assert (through_t : forall v, tm_in n v = true -> subst_tm (subst_tm v s) t = subst_tm v t).
  { intros v hv. rewrite (then_tm s hs) by assumption. apply (proj2 (agree_in n _ _ (fun i li => eq_trans (compose_at s t i ltac:(rewrite (proj1 (elim_in s hs e)); exact li)) (elim_factors s hs t e ts i li)))). exact hv. }
  assert (through_k : forall v, tm_in n v = true -> subst_tm (subst_tm v s) k = subst_tm v k).
  { intros v hv. rewrite (then_tm s hs) by assumption. apply (proj2 (agree_in n _ _ (fun i li => eq_trans (compose_at s k i ltac:(rewrite (proj1 (elim_in s hs e)); exact li)) (elim_factors s hs k e (follow_solved _ _ F) i li)))). exact hv. }
  destruct (w_ends _ _ _ _ _ _ _ W) as (B' & a' & b' & p0 & q0 & am' & ends0 & pz & qw). rewrite am in am'. injection am' as <- <- <-.
  assert (differ : subst_tm p0 t <> subst_tm q0 t) by (rewrite pz, qw; intros h; apply (w_no _ _ _ _ _ _ _ W); rewrite <- h; now left).
  split.
  - destruct (ends_scope _ _ _ _ _ _ at_ ends0) as [sp0 _]. exists p0, q0. rewrite <- (through_t p0 sp0) in pz. destruct (var_before _ _ _ pz) as [y [ey _]]. now exists y.
  - intros p q y ends py s'. destruct (ends_scope _ _ _ _ _ _ at_ ends) as [sp sq]. set (u := subst_tm q s) in *.
    assert (ne : subst_tm p t <> subst_tm q t) by (destruct ends as [[-> ->]|[-> ->]]; destruct ends0 as [[-> ->]|[-> ->]]; congruence).
    assert (yu : u <> var y) by (intros h; apply ne; rewrite <- (through_t p sp), <- (through_t q sq); fold u; congruence).
    destruct (solved_ends _ _ _ _ _ _ _ kcs at_ ends) as [pq rc].
    assert (uk : sub_lookup k y = subst_tm u k) by (rewrite <- (through_k p sp), <- (through_k q sq), py in pq; exact pq).
    pose proof (refl_weight (subst_ty B k) (subst_tm q k)) as wr_. rewrite <- rc, <- (through_k q sq) in wr_. fold u in wr_.
    assert (yn : ~ In y (tm_vars u)).
    { intros h. assert (vu : is_var u = false) by (destruct u as [x| |]; [destruct h as [->|[]]; contradiction|reflexivity..]). pose proof (part_smaller u k y vu h) as l. rewrite uk in l. lia. }
    assert (cu : ~ In c (tm_vars u)) by (intros h; pose proof (proj1 weight_in u k c h); lia).
    assert (cB : ~ In c (ty_vars (subst_ty B s))).
    { intros h. apply (proj1 vars_through) in h as [i [h1 h2]].
      assert (dB : inhabited (ok_ty D B)) by (pose proof (typed_type K T _ _ _ wD (ok_var K T D c _ at_)) as d; inversion d; subst; now constructor).
      pose proof (types_in_boundary B dB i h1) as h3. pose proof (proj2 weight_in _ k i h3) as l1. rewrite <- boundary_subst in l1 by (eapply lD; eassumption).
      assert (li : i < n) by (pose proof (proj1 (proj1 vars_below _ _) sB) as f; rewrite Forall_forall in f; now apply f).
      pose proof (proj1 weight_in _ k c h2) as l2. rewrite (elim_factors s hs k e (follow_solved _ _ F) i li) in l2. lia. }
    assert (yc : y <> c) by (intros ->; rewrite uk in wr_; lia).
    assert (e' : eliminates s' (c :: hs)) by (unfold s', u; eapply steps; eassumption). refine (conj e' (conj _ (conj yn (conj cu (conj cB yc))))).
    assert (more : forall d, solved D s d -> solved D s' d) by (intros d; apply solved_then; [exact lD|exact iD|exact (proj1 (elim_in s hs e))]).
    constructor; [intros d [<-|h]; [exact kcs|now apply (follow_solved _ _ F)]|].
    intros d A [<-|h] atd; [rewrite at_ in atd; injection atd as <-; exists m, Lk; repeat split; auto; intros; eapply more, links; eassumption|].
    destruct (follow_twin _ _ F d A h atd) as (m' & L' & h1 & h2 & h3 & h4). exists m', L'. repeat split; auto. intros; eapply more, h4; eassumption.
Qed.
Lemma follows_start : follows (ids n) []. Proof. split; intros c; [intros []|intros A []]. Qed.
End Against.
End Elimination.
