(* Computing a contraction (Core/Contract.v): what is left when no cell is to go,
   and one step. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require PasteOrder.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.Variables.
Import ListNotations.
Local Ltac parts := repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.

Lemma index_seq n i : i < n -> index_in i (seq 0 n) = i.
Proof.
  intros lt. pose proof (index_nth (seq 0 n) i (seq_NoDup n 0) ltac:(now rewrite length_seq)) as h. now rewrite seq_nth in h by exact lt.
Qed.

Lemma context_nth {K} (As : list (Ty K)) i : i < length As -> lookup (context As) i = Some (nth i As star).
Proof.
  induction As as [|A As IH] using rev_ind; cbn [length]; [lia|]. rewrite length_app. cbn [length]. intros lt. rewrite context_snoc. cbn [lookup]. rewrite context_len.
  destruct (Nat.eqb_spec i (length As)) as [->|]; [now rewrite app_nth2, Nat.sub_diag by lia|]. rewrite app_nth1 by lia. apply IH. lia.
Qed.

Section Run.
Context {K : Type} (r : Ty K -> Tm K -> Tm K) (chosen : nat -> bool).
Implicit Types (D G : Ctx K) (s k l : Sub K).
Local Notation to_go := (to_go chosen). Local Notation next := (next chosen). Local Notation take := (take r chosen). Local Notation reduce := (reduce r chosen). Local Notation contract := (contract r chosen).

Lemma is_left_ok (s : Sub K) x : is_left s x = true <-> sub_lookup s x = var x.
Proof. unfold is_left. destruct (sub_lookup s x); [rewrite Nat.eqb_eq|..]; split; congruence. Qed.
Lemma to_go_ok D s c : to_go D s c = true <-> chosen c = true /\ sub_lookup s c = var c /\ exists B a b, lookup D c = Some (eqv B a b).
Proof.
  unfold Contract.to_go. rewrite !andb_true_iff, is_left_ok. destruct (lookup D c) as [[|B a b|B a b]|]; split; intros (h1 & h2 & h3); repeat split; auto; try discriminate; try (destruct h3 as (? & ? & ? & [= ])). now exists B, a, b.
Qed.
Lemma highest_ok (D : Ctx K) cs : match highest D cs with None => cs = [] | Some c => In c cs /\ forall d, In d cs -> level D d <= level D c end.
Proof.
  induction cs as [|c cs IH]; [reflexivity|]. cbn [highest]. destruct (highest D cs) as [d|]; [|subst cs; split; [now left|intros d [<-|[]]; lia]]. destruct IH as [h1 h2].
  destruct (Nat.ltb_spec (level D c) (level D d)); (split; [cbn; auto|]); intros e [<-|he]; try lia; specialize (h2 e he); lia.
Qed.
Lemma next_ok D s : match next D s with None => forall c, c < len D -> to_go D s c = false | Some c => c < len D /\ to_go D s c = true /\ forall d, d < len D -> to_go D s d = true -> level D d <= level D c end.
Proof.
  unfold Contract.next. pose proof (highest_ok D (filter (to_go D s) (seq 0 (len D)))) as h. destruct (highest _ _) as [c|].
  - destruct h as [h1 h2]. apply filter_In in h1 as [h1 h3]. apply in_seq in h1. repeat split; [lia|exact h3|]. intros d ld hd. apply h2, filter_In. split; [apply in_seq; lia|exact hd].
  - intros c lc. destruct (to_go D s c) eqn:e; [|reflexivity]. assert (k : In c (filter (to_go D s) (seq 0 (len D)))) by (apply filter_In; split; [apply in_seq; lia|exact e]). now rewrite h in k.
Qed.
Lemma next_none D s : (forall c, c < len D -> to_go D s c = false) -> next D s = None.
Proof. intros h. pose proof (next_ok D s) as k. destruct (next D s) as [c|]; [|reflexivity]. destruct k as [k1 [k2 _]]. now rewrite h in k2. Qed.
Lemma next_one D s c : c < len D -> to_go D s c = true -> (forall d, d < len D -> to_go D s d = true -> d = c) -> next D s = Some c.
Proof. intros lc hc h. pose proof (next_ok D s) as k. destruct (next D s) as [d|]; [|now rewrite k in hc]. destruct k as [k1 [k2 _]]. f_equal. now apply h. Qed.
Lemma reduce_done fuel D s : next D s = None -> reduce fuel D s = Some s.
Proof. intros h. destruct fuel; cbn [Contract.reduce]; now rewrite h. Qed.

Lemma contract_result D s xs : reduce (len D) D (ids (len D)) = Some s -> filter (is_left s) (seq 0 (len D)) = xs ->
  contract D = Some (let k := compose s (arguments (map (fun i => var (index_in i xs)) (seq 0 (len D)))) in (context (map (fun x => subst_ty (entry D x) k) xs), k, arguments (map var xs))).
Proof. intros e f. unfold Contract.contract, left_over. now rewrite e, f. Qed.
Lemma contract_names D G k l : contract D = Some (G, k, l) -> exists s xs, reduce (len D) D (ids (len D)) = Some s /\ l = arguments (map (var (K := K)) xs) /\ NoDup xs /\
  (forall x, In x xs <-> x < len D /\ is_left s x = true) /\ k = compose s (arguments (map (fun i => var (index_in i xs)) (seq 0 (len D)))) /\ G = context (map (fun x => subst_ty (entry D x) k) xs).
Proof.
  unfold Contract.contract. destruct (reduce _ D _) as [s|] eqn:e; [|discriminate]. intros [= <- <- <-]. exists s, (left_over D s). unfold left_over.
  split; [reflexivity|]. split; [reflexivity|]. split; [apply NoDup_filter, seq_NoDup|]. split; [|now split].
  intros x. rewrite filter_In, in_seq. split; intros [h1 h2]; (split; [lia|exact h2]).
Qed.
(* No cell to contract *)
Lemma contract_nothing D : (forall c, c < len D -> to_go D (ids (len D)) c = false) -> contract D = Some (D, ids (len D), ids (len D)).
Proof.
  intros h. set (n := len D).
  assert (f : filter (is_left (ids (K := K) n)) (seq 0 n) = seq 0 n) by (rewrite (filter_ext_in _ (fun _ => true)); [apply filter_true|]; intros x _; apply is_left_ok, ids_lookup).
  assert (new : arguments (map (fun i => var (index_in i (seq 0 n))) (seq 0 n)) = ids (K := K) n).
  { apply arguments_ids. intros i lt. now rewrite index_seq. }
  rewrite (contract_result D (ids n) (seq 0 n)); [|apply reduce_done, next_none, h|exact f].
  cbn zeta. fold n. rewrite new, (proj2 (proj2 (subst_ids n))). rewrite (map_ext _ (entry D)) by (intros x; apply (subst_ids n)). unfold n. now rewrite context_entries, arguments_ids by reflexivity.
Qed.
(* The order of Γ₀ *)
Lemma reordering_vars ys xs : reordering (arguments (map (var (K := K)) ys)) (arguments (map var xs)) = arguments (map (fun y => var (index_in y xs)) ys).
Proof. unfold reordering. now rewrite !vars_arguments. Qed.
Lemma reordering_same ys : NoDup ys -> reordering (arguments (map (var (K := K)) ys)) (arguments (map var ys)) = ids (length ys).
Proof. intros nd. rewrite reordering_vars, <- (map_map (fun y => index_in y ys) var), index_in_seq by exact nd. now apply arguments_ids. Qed.
Lemma plain_length G : Old.len (plain_ctx G) = len G. Proof. induction G; cbn; auto. Qed.
Definition laid_out D k (l keep : Sub K) xs : Ctx K := context (map (fun y => subst_ty (subst_ty (entry D y) k) (reordering l keep)) xs).
Lemma arranged_pasting G k l : is_pasting G = true -> arranged (G, k, l) = (G, k, l). Proof. intros h. unfold arranged. now rewrite h. Qed.
Lemma arranged_ok D G k l G0 k0 keep : contract D = Some (G, k, l) -> arranged (G, k, l) = (G0, k0, keep) ->
  k0 = compose k (reordering l keep) /\ exists ys xs, l = arguments (map (var (K := K)) ys) /\ NoDup ys /\ (forall y, In y ys -> y < len D) /\
    keep = arguments (map var xs) /\ length xs = length ys /\ length xs = len G0 /\ NoDup xs /\ incl ys xs /\ incl xs ys /\ G0 = laid_out D k l keep xs.
Proof.
  intros c. destruct (contract_names _ _ _ _ c) as (s & ys & _ & el & nd & left_ & _ & eG). assert (lG : len G = length ys) by (now rewrite eG, context_len, length_map).
  assert (below : forall y, In y ys -> y < len D) by (intros y h; now apply left_ in h). unfold arranged. destruct (is_pasting G || negb (pure_ctx G)).
  - intros [= <- <- <-]. assert (r_ : reordering l l = ids (length ys)) by (rewrite el; now apply reordering_same). rewrite r_. split; [symmetry; apply subst_ids|].
    exists ys, ys. repeat split; auto using incl_refl. rewrite eG at 1. unfold laid_out. rewrite r_. f_equal. apply map_ext. intros y. symmetry. apply subst_ids.
  - set (order := PasteOrder.canonical no_name (plain_ctx G)). pose proof (PasteOrder.canonical_lists no_name (plain_ctx G)) as all_. apply PasteOrder.lists_all_spec in all_ as [lo [no io]]. fold order in lo, no, io. rewrite plain_length, lG in lo, io.
    set (xs := map (fun i => nth i ys 0) order). assert (ek : arguments (map (sub_lookup l) order) = arguments (map (var (K := K)) xs)).
    { f_equal. unfold xs. rewrite map_map. apply map_ext_in. intros i ii. rewrite el. apply lookup_arguments. now apply io. }
    rewrite ek. cbn zeta. rewrite vars_arguments. intros [= <- <- <-]. split; [reflexivity|].
    assert (lx : length xs = length ys) by (unfold xs; now rewrite length_map).
    assert (i1 : incl ys xs) by (intros y h; destruct (In_nth _ _ 0 h) as [i [li e]]; unfold xs; rewrite <- e; apply (in_map (fun i => nth i ys 0)); now apply io).
    exists ys, xs. split; [exact el|]. split; [exact nd|]. split; [exact below|]. split; [reflexivity|]. split; [exact lx|]. split; [now rewrite context_len, length_map|].
    split; [apply (NoDup_incl_NoDup nd); [lia|exact i1]|]. split; [exact i1|]. assert (i2 : incl xs ys) by (apply NoDup_length_incl; [exact nd|lia|exact i1]). split; [exact i2|].
    unfold laid_out. f_equal. apply map_ext_in. intros y h. apply i2 in h. rewrite el at 1. rewrite vars_arguments. destruct (In_nth _ _ 0 h) as [i [li e]]. rewrite <- e, index_nth by assumption.
    rewrite eG, context_nth by (now rewrite length_map). now rewrite (nth_indep _ star (subst_ty (entry D 0) k)), (map_nth (fun x => subst_ty (entry D x) k)) by (now rewrite length_map).
Qed.
End Run.

(* The contraction of the first form, whose Γ₀ is in its order *)
Section Full.
Context {K : Type} (cell : coh_name -> K).
Lemma full_ok (D : Ctx K) G0 k0 keep : full_contraction cell D = Some (G0, k0, keep) -> exists G k l, contraction cell all D = Some (G, k, l) /\ k0 = compose k (reordering l keep) /\
  exists ys xs, l = arguments (map (var (K := K)) ys) /\ NoDup ys /\ (forall y, In y ys -> y < len D) /\
    keep = arguments (map var xs) /\ length xs = length ys /\ length xs = len G0 /\ NoDup xs /\ incl ys xs /\ incl xs ys /\ G0 = laid_out D k l keep xs.
Proof. unfold full_contraction. destruct (contraction cell all D) as [[[G k] l]|] eqn:c; [|discriminate]. cbn [option_map]. intros [= e]. exists G, k, l. split; [reflexivity|]. exact (arranged_ok _ _ _ _ _ _ _ _ _ c e). Qed.
Lemma full_pasting (D : Ctx K) G k l : contraction cell all D = Some (G, k, l) -> is_pasting G = true -> full_contraction cell D = Some (G, k, l).
Proof. intros c p. unfold full_contraction. rewrite c. cbn [option_map]. now rewrite arranged_pasting. Qed.
Lemma coh_pasting (D : Ctx K) G k l A s : contraction cell all D = Some (G, k, l) -> is_pasting G = true -> coh_ cell D A s = former (cell plain_name) (index D A G (subst_ty A k) l) s.
Proof. intros c p. unfold coh_, coherence. change (option_map arranged _) with (full_contraction cell D). now rewrite (full_pasting D G k l c p). Qed.
(* A context with multimaps keeps the order of Δ. *)
Lemma full_impure (D : Ctx K) G k l : contraction cell all D = Some (G, k, l) -> pure_ctx G = false -> full_contraction cell D = Some (G, k, l).
Proof. intros c p. unfold full_contraction. rewrite c. cbn [option_map]. unfold arranged. now rewrite p, orb_true_r. Qed.
End Full.

(* The set C of the general form, as a list ([listed] of Core/Contract.v) *)
Lemma labels_eqb_refl ls : labels_eqb ls ls = true.
Proof. induction ls as [|i ls IH]; cbn; [reflexivity|]. now rewrite Nat.eqb_refl. Qed.
Lemma filter_one c n : c < n -> filter (Nat.eqb c) (seq 0 n) = [c].
Proof.
  intros lt. replace n with (c + S (n - S c)) by lia. rewrite seq_app, filter_app. cbn [plus seq filter]. rewrite Nat.eqb_refl.
  assert (no : forall l, ~ In c l -> filter (Nat.eqb c) l = []).
  { induction l as [|x l IH]; [reflexivity|]. intros h. cbn [filter]. destruct (Nat.eqb_spec c x) as [->|_]; [destruct h; now left|]. apply IH. intros i. apply h. now right. }
  rewrite !no; [reflexivity|rewrite in_seq; lia..].
Qed.
Lemma listed_one {K} (D : Ctx K) c B a b : lookup D c = Some (eqv B a b) -> listed D [c] = true.
Proof.
  intros at_. unfold listed. rewrite (filter_ext_in _ (Nat.eqb c)); [rewrite filter_one by (now apply lookup_below in at_); apply labels_eqb_refl|].
  intros x _. cbn [marked existsb]. rewrite orb_false_r, (Nat.eqb_sym x c). destruct (Nat.eqb_spec c x) as [<-|]; [|reflexivity]. unfold eqv_entry. now rewrite at_.
Qed.
Lemma listed_same {K K'} (D : Ctx K) (D' : Ctx K') ls : len D = len D' -> (forall c, eqv_entry D c = eqv_entry D' c) -> listed D ls = listed D' ls.
Proof. intros L same. unfold listed. rewrite L. f_equal. apply filter_ext. intros c. now rewrite same. Qed.
(* The list is determined by the set of its entries *)
Lemma listed_set {K} (D : Ctx K) xs ys : listed D xs = true -> listed D ys = true -> (forall c, In c xs <-> In c ys) -> xs = ys.
Proof.
  intros h1 h2 same. apply labels_eqb_sound in h1, h2. rewrite h1, h2. apply filter_ext. intros c. f_equal.
  apply eq_true_iff_eq. unfold marked. rewrite !existsb_exists. split; intros [d [h e]]; exists d; (split; [now apply same|exact e]).
Qed.
