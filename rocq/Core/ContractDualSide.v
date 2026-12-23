(* The side condition of the coherence rule for ≡ under the duality D of
   Core/ContractDual.v: if what is left after a contraction is accepted, so is
   its dual. The condition reads supports only (GrayDualRaw.v), so the proof
   says that the reading of D t is, for supports, the reading of t with its
   variables renamed. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax TypingWith Pasting PastingCheck GraySupport Duality PasteDual GrayDual GrayDualRaw DualShapes Pure.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.CellsNatural Core.DualCoh Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractArrange Core.ContractInduction Core.ContractInverse Core.ContractNatural Core.ContractDual.
Import ListNotations.
Local Notation E := Empty_set.
Local Notation seteq := GrayDual.seteq.
Local Notation tops_ := (@GraySupport.sub_tops E).
Local Notation top_ := (@GraySupport.top_support E).
Local Notation ren := GrayDual.ren.

(* Types of cells over ⋆: first levels of →, then levels of ≡ *)
Fixpoint proper {K} (A : Ty K) : bool := match A with star => true | arr B _ _ => all_arrows B | eqv B _ _ => proper B | arrg _ _ _ (S _) => false end.
Lemma proper_arrows {K} (A : Ty K) : all_arrows A = true -> proper A = true. Proof. now destruct A as [|? ? ? []|]. Qed.
Lemma proper_last {K} (A : Ty K) : proper A = true -> last_gaps A = true.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; auto; try discriminate; intros h; exact (all_last B h). Qed.
(* the shapes are of the last gap (Cells.v, last_gaps) *)
Lemma typed_proper {K} (T : table K) G A : ok_ty K T G A -> last_gaps A = true -> proper A = true.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; cbn [proper last_gaps]; auto; intros d l; try discriminate; inversion d; subst; [|auto].
  now apply (arrows_below T G).
Qed.
(* The facts about shapes that the proof uses. Core/ContractShapes.v has them. *)
Record shapes_good {K} (cell : coh_name -> K) (T : table K) : Type := {
  shape_refl : forall A, proper A = true -> refl_good cell T A;
  shape_pattern : forall A, proper A = true -> is_star A = false -> pattern_good cell T A;
  shape_poles : forall A, proper A = true -> ok_ctx K T (poles A) * ok_ty K T (poles A) (generic A) }.

Section Side.
Context {K : Type} (cell : coh_name -> K) (T : table K).
(* The heads besides coherences that a pattern may hold, and the acceptance test
   of the first form: for Core/ContractTable.v none and globular_accept, for the
   kernel the multimap heads and the planar test (Core/Kernel.v). *)
Context (extra : K -> bool) (accept : Ctx K -> Ty K -> bool).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows_with cell (same_name K T) extra accept c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Context (facts : shapes_good cell T).
Context (name_of : K -> option coh_name) (name_of_cell : forall c, name_of (cell c) = Some c) (name_of_sound : forall k c, name_of k = Some c -> k = cell c).
Context (terms : K -> Data K -> Data K -> option (nat * Tm K)).
Local Notation same := (same_name K T).
Local Notation refl_ := (refl_ cell).
Local Notation arrow_of := (arrow_of cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation dual := (dual cell T name_of terms).
Local Notation D_ty := (map_ty dual). Local Notation D_tm := (map_tm dual). Local Notation D_ctx := (map_ctx dual).
Local Notation D_sub := (map_sub dual). Local Notation D_data := (map_data dual).

(* What the row of the first form says about its index *)
Record plain_facts D A G0 A0 keep (r : row K) : Prop := {
  pf_row : exists G k l ys, contraction cell all D = Some (G, k, l) /\ l = arguments (map (var (K := K)) ys) /\ NoDup ys /\ Forall (fun y => y < len D) ys /\
    exists xs, keep = arguments (map (var (K := K)) xs) /\ length xs = length ys /\ length xs = len G0 /\ incl ys xs /\ A0 = subst_ty A (compose k (reordering l keep)) /\
    r = {| premises := [is_sub G0 (compose k (reordering l keep)) D]; arity := D; result := A |} /\ G0 = laid_out D k l keep xs;
  pf_mixed : mixed_ctx_with cell same extra D = true /\ mixed_ctx_with cell same extra G0 = true /\ mixed_ty_with cell same extra A = true;
  pf_accept : pure_ctx G0 = true /\ is_pasting G0 = true /\ side G0 A0 = true }.
(* A pattern that the acceptance test takes and the globular rule does not *)
Record planar_facts D A G0 A0 keep (r : row K) : Prop := {
  pl_row : exists G k l, full_contraction cell D = Some (G, k, l) /\ G = G0 /\ keep = l /\ A0 = subst_ty A k /\
    r = {| premises := [is_sub G0 k D]; arity := D; result := A |};
  pl_mixed : mixed_ctx_with cell same extra D = true /\ mixed_ctx_with cell same extra G0 = true /\ mixed_ty_with cell same extra A = true;
  pl_accept : accept G0 A0 = true /\ globular_accept G0 A0 = false }.
Lemma plain_facts_of D A G0 A0 keep r : coh_rows_with cell same extra accept plain_name (index D A G0 A0 keep) = Some r -> globular_accept G0 A0 = true -> plain_facts D A G0 A0 keep r.
Proof.
  unfold index. cbn [coh_rows_with]. destruct (full_contraction cell D) as [[[G1 k0] keep1]|] eqn:f; [|discriminate]. destruct (_ && _) eqn:e; [|discriminate]. intros [= <-] ga.
  unfold globular_accept in ga. rewrite !andb_true_iff in e. rewrite !andb_true_iff in ga. destruct e as (e1 & e2 & e3 & m1 & m2 & m3 & _). destruct ga as (a1 & a2 & a3). apply (eqb_sound K same (same_name_sound K T)) in e1, e2, e3. subst keep1 G1.
  destruct (full_ok cell D _ _ _ f) as (G & k & l & c & -> & ys & xs & el & nd & below & ek & l1 & l2 & _ & inc & _ & e0). constructor; auto. exists G, k, l, ys.
  split; [exact c|]. split; [exact el|]. split; [exact nd|]. split; [now apply Forall_forall|]. exists xs. repeat split; auto.
Qed.
Lemma planar_facts_of D A G0 A0 keep r : coh_rows_with cell same extra accept plain_name (index D A G0 A0 keep) = Some r -> globular_accept G0 A0 = false -> planar_facts D A G0 A0 keep r.
Proof.
  unfold index. cbn [coh_rows_with]. destruct (full_contraction cell D) as [[[G1 k0] keep1]|] eqn:f; [|discriminate]. destruct (_ && _) eqn:e; [|discriminate]. intros [= <-] ga.
  rewrite !andb_true_iff in e. destruct e as (e1 & e2 & e3 & m1 & m2 & m3 & ac). apply (eqb_sound K same (same_name_sound K T)) in e1, e2, e3. subst keep1 G1.
  constructor; [|now auto|now auto]. exists G0, k0, keep. now repeat split.
Qed.
Lemma pf_perm D A G0 A0 keep r (p : plain_facts D A G0 A0 keep r) : exists xs, keep = arguments (map (var (K := K)) xs) /\ length xs = len G0 /\ NoDup xs /\ Forall (fun y => y < len D) xs.
Proof.
  destruct p as [[G [k [l [ys [_ [_ [nd [below [xs [e [l1 [l2 [inc _]]]]]]]]]]]]] _ _]. exists xs. split; [exact e|]. split; [exact l2|].
  assert (back_ : incl xs ys) by (apply NoDup_length_incl; [exact nd|lia|exact inc]). split; [|rewrite Forall_forall in *; auto].
  refine (NoDup_incl_NoDup nd _ inc). lia.
Qed.

(* Terms whose coherences are accepted, all the way down *)
Fixpoint good_ty (A : Ty K) : Prop := match A with
  | star => True | arrg B t u _ | eqv B t u => good_ty B /\ good_tm t /\ good_tm u end
with good_tm (t : Tm K) : Prop := match t with
  | var _ => True
  | coh D A s => deep_ctx D = true /\ deep_ty A = true /\ is_pasting D = true /\ good_ty A /\ sub_len s = len D /\ good_sub s
  | former k ix s => (extra k = true /\ good_sub s) \/ match ix with
    | d_ctx D ls (d_ty A (d_ctx G0 ms (d_ty A0 (d_sub keep d)))) =>
      k = cell plain_name /\ ls = [] /\ ms = [] /\ d = d_nil /\
      ((proper A = true /\ (exists r, plain_facts D A G0 A0 keep r) /\ deep_ctx G0 = true /\ good_ty A0) \/ (exists r, planar_facts D A G0 A0 keep r)) /\
      sub_len s = len D /\ good_sub s
    | _ => False end end
with good_sub (s : Sub K) : Prop := match s with sub_empty => True | sub_extend s t => good_sub s /\ good_tm t end.
Lemma good_at s i : good_sub s -> good_tm (sub_lookup s i).
Proof. induction s as [|s IH t]; intros h; [exact I|]. cbn [sub_lookup]. destruct h as [a b]. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Lemma good_subst : (forall A s, good_ty A -> good_sub s -> good_ty (subst_ty A s)) /\ (forall t s, good_tm t -> good_sub s -> good_tm (subst_tm t s)) /\
  (forall r s, good_sub r -> good_sub s -> good_sub (compose r s)).
Proof.
  apply syntax_ind; intros; gap_cases; cbn [subst_ty subst_tm compose good_ty good_sub] in *; auto; try tauto; try (now intuition auto).
  - now apply good_at.
  - cbn [good_tm] in *. rewrite compose_len. intuition auto.
  - cbn [good_tm] in *. destruct H0 as [[e g]|H0]; [left; split; [exact e|now apply H]|right].
    destruct ix as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; try tauto. rewrite compose_len. intuition auto.
Qed.
Lemma good_arguments (f : nat -> nat) l : good_sub (arguments (map (fun i => var (f i)) l)).
Proof. induction l as [|i l IH] using rev_ind; [exact I|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. now split. Qed.
Lemma mixed_deep : (forall A : Ty K, deep_ty A = true -> mixed_ty cell same A = true) /\ (forall t : Tm K, deep_tm t = true -> mixed_tm cell same t = true).
Proof.
  destruct (syntax_data_ind K (fun A => deep_ty A = true -> mixed_ty cell same A = true) (fun t => deep_tm t = true -> mixed_tm cell same t = true) (fun _ => True)
    (fun s => deep_sub s = true -> mixed_sub cell same s = true) (fun _ => True)) as [a [b _]]; try (split; assumption); intros; gap_cases; auto; cbn [deep_ty deep_tm deep_sub mixed_ty] in *; try discriminate; parts.
  - now rewrite H, H0, H1.
  - change (mixed_sub cell same s = true). auto.
  - change (mixed_sub cell same s && mixed_tm cell same t = true). now rewrite H, H0.
Qed.
(* No extra head is needed where there is none *)
Lemma mixed_widen : (forall A, mixed_ty cell same A = true -> mixed_ty_with cell same extra A = true) /\ (forall t, mixed_tm cell same t = true -> mixed_tm_with cell same extra t = true) /\
  (forall s, mixed_sub cell same s = true -> mixed_sub_with cell same extra s = true).
Proof.
  apply syntax_ind; intros; gap_cases; cbn [mixed_ty mixed_tm mixed_sub mixed_ty_with mixed_tm_with mixed_sub_with] in *; rewrite ?andb_true_iff in *; try tauto; try (now intuition auto).
  all: try (destruct H0 as [p q]; rewrite p; cbn [orb]; auto).
Qed.
(* What a premise gives *)
Definition good_premise (p : premise K) : Prop := match p with
  | is_ctx _ => True | is_ty _ A => mixed_ty_with cell same extra A = true -> good_ty A | is_tm _ t _ => mixed_tm_with cell same extra t = true -> good_tm t
  | is_sub _ s _ => mixed_sub_with cell same extra s = true -> good_sub s end.
Fixpoint good_all hs : Prop := match hs with [] => True | p :: hs => good_premise p /\ good_all hs end.
Fixpoint typed_good_ty G A (d : ok_ty G A) {struct d} : mixed_ty_with cell same extra A = true -> good_ty A
with typed_good_tm G t A (d : ok_tm G t A) {struct d} : mixed_tm_with cell same extra t = true -> good_tm t
with typed_good_sub G s D (d : ok_sub G s D) {struct d} : mixed_sub_with cell same extra s = true -> good_sub s
with typed_good_premise p (d : ok_premise K T p) {struct d} : good_premise p
with typed_good_all hs (d : ok_all K T hs) {struct d} : good_all hs.
Proof.
  - destruct d as [|G A t u ? a b c|G A t u a b c|G A t u g ? a b c]; cbn [mixed_ty_with]; [exact (fun _ => I)|..]; intros h;
      apply andb_true_iff in h as [h1 h]; apply andb_true_iff in h as [h2 h3]; exact (conj (typed_good_ty _ _ a h1) (conj (typed_good_tm _ _ _ b h2) (typed_good_tm _ _ _ c h3))).
  - destruct d as [|G D A t u s pas pc pt side_ wd ty args|G k ix r s found all args]; [exact (fun _ => I)|..].
    + intros h. pose proof (deep_ok_ctx T D wd pc) as dc. pose proof (deep_ok_ty T D _ ty pt) as dt. pose proof (typed_good_ty _ _ ty (proj1 mixed_widen _ (proj1 mixed_deep _ dt))) as gA.
      split; [exact dc|]. split; [exact dt|]. split; [destruct sides as [e _]; now rewrite e in pas|]. split; [exact gA|]. split; [exact (sub_length T _ _ _ args)|exact (typed_good_sub _ _ _ args h)].
    + intros h. change ((is_plain cell same k || extra k) && mixed_sub_with cell same extra s = true) in h. apply andb_true_iff in h as [n h].
      destruct (extra k) eqn:xk; [left; exact (conj xk (typed_good_sub _ _ _ args h))|right]. rewrite orb_false_r in n.
      unfold is_plain in n. apply (same_name_sound K T) in n. subst k. rewrite rows in found.
      assert (shape : exists D A G0 A0 keep, ix = index D A G0 A0 keep) by (destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate found; repeat eexists).
      destruct shape as [D [A [G0 [A0 [keep ->]]]]]. pose proof (sub_length T _ _ _ args) as L.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      destruct (globular_accept G0 A0) eqn:ga.
      2:{ pose proof (planar_facts_of _ _ _ _ _ _ found ga) as pl. assert (ar : arity r = D) by (destruct pl as [(? & ? & ? & _ & _ & _ & _ & ->) _ _]; reflexivity).
          rewrite ar in L. split; [right; exists r; exact pl|exact (conj L (typed_good_sub _ _ _ args h))]. }
      pose proof (plain_facts_of _ _ _ _ _ _ found ga) as pf. pose proof pf as [(G1 & k & l & ys & c & el & _ & _ & xs & ek & _ & _ & _ & eA & er & _) [m1 [m2 m3]] [a1 a3]]. subst r.
      pose proof (typed_good_all _ all) as [gA [gk _]]. cbn [good_premise arity result] in *.
      assert (mk : mixed_sub_with cell same extra (compose k (reordering l keep)) = true) by (apply (mixed_subst_w cell same extra); [exact (mixed_contraction_w cell same name_refl extra _ _ _ _ _ m1 c)|unfold reordering; apply (mixed_arguments_w cell same extra); intros; reflexivity]).
      split; [left; split|exact (conj L (typed_good_sub _ _ _ args h))].
      { inversion all as [|? ? one _]; subst. inversion one; subst. apply (typed_proper T D); [assumption|].
        destruct a3 as [_ sd]. unfold side in sd. apply andb_true_iff in sd as [lA0 _]. rewrite last_subst in lA0. exact lA0. }
      split; [eexists; exact pf|]. split.
      { assert (wG : ok_ctx G0) by (inversion all as [|? ? _ all1]; subst; inversion all1 as [|? ? one _]; subst; now inversion one). exact (deep_ok_ctx T G0 wG a1). }
      rewrite eA. now apply good_subst; auto.
  - destruct d as [|G s D t A a b]; [exact (fun _ => I)|]. intros h. change (mixed_sub_with cell same extra s && mixed_tm_with cell same extra t = true) in h. apply andb_true_iff in h as [h1 h2].
    exact (conj (typed_good_sub _ _ _ a h1) (typed_good_tm _ _ _ b h2)).
  - destruct d; cbn [good_premise]; [exact I|eauto..].
  - destruct d; [exact I|]. split; eauto.
Qed.

(* Readings *)
Lemma up_deep : (forall A, deep_ty (up_ty (K := K) A) = true) /\ (forall t, deep_tm (up_tm (K := K) t) = true) /\ (forall G, deep_ctx (up_ctx (K := K) G) = true) /\ (forall s, deep_sub (up_sub (K := K) s) = true).
Proof. apply Old.syntax_ind; intros; try (now destruct k); cbn; rewrite ?andb_true_iff; auto. Qed.
Lemma read_up G : read_ctx (up_ctx (K := K) G) = G.
Proof. rewrite (proj1 (proj2 (proj2 read_plain)) _ (proj1 (proj2 (proj2 up_deep)) G)). apply plain_up. Qed.
Lemma read_at s i : Old.sub_lookup E (read_sub s) i = read_tm (sub_lookup (K := K) s i).
Proof.
  assert (length_ : forall r : Sub K, Old.sub_len E (read_sub r) = sub_len r) by (induction r; cbn; auto).
  induction s as [|s IH t]; [reflexivity|]. cbn [read_sub sub_lookup Old.sub_lookup]. rewrite length_. now destruct (Nat.eqb i (sub_len s)).
Qed.
Lemma read_len s : Old.sub_len E (read_sub (K := K) s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma nth_tops q i : nth i (tops_ q) [] = if Nat.ltb i (Old.sub_len E q) then top_ (Old.sub_lookup E q i) else [].
Proof.
  destruct (Nat.ltb_spec i (Old.sub_len E q)) as [lt|ge]; [now apply GrayDual.nth_sub_tops|]. apply nth_overflow. now rewrite GrayDual.sub_tops_length.
Qed.
Lemma pick_len keep q : Old.sub_len E (pick (K := K) keep q) = sub_len keep. Proof. induction keep; cbn; auto. Qed.
Lemma pick_at (f : nat -> nat) l q i : i < length l -> Old.sub_lookup E (pick (K := K) (arguments (map (fun j => var (f j)) l)) q) i = Old.sub_lookup E q (f (nth i l 0)).
Proof.
  induction l as [|j l IH] using rev_ind; cbn [length]; [lia|]. rewrite length_app, map_app. cbn [length map]. rewrite arguments_snoc. intros below. cbn [pick Old.sub_lookup].
  rewrite pick_len, arguments_length, length_map. destruct (Nat.eqb_spec i (length l)) as [->|other]; [now rewrite app_nth2, Nat.sub_diag by lia|]. rewrite app_nth1 by lia. apply IH. lia.
Qed.

(* Reordering a list of variables *)
Lemma reorder_arguments q xs : (forall i, i < length xs -> q i < length xs) -> reorder q (arguments (map (var (K := K)) xs)) = arguments (map (fun j => var (nth (q j) xs 0)) (seq 0 (length xs))).
Proof.
  intros small. assert (L : sub_len (arguments (map (var (K := K)) xs)) = length xs) by (now rewrite arguments_length, length_map). unfold reorder. rewrite L.
  assert (all : forall n, n <= length xs -> reorder_upto q (arguments (map (var (K := K)) xs)) n = arguments (map (fun j => var (nth (q j) xs 0)) (seq 0 n))); [|now apply all].
  induction n as [|n IH]; intros le; [reflexivity|]. rewrite seq_S, map_app. cbn [map plus reorder_upto]. rewrite arguments_snoc, IH by lia. f_equal.
  rewrite L, (proj2 (Nat.ltb_lt _ _) (small n ltac:(lia))). apply lookup_arguments. apply small. lia.
Qed.

(* refl and |c| have the value of an identity. *)
Lemma side_value (G0 : Ctx K) (B : Ty K) (t u : Tm K) q : pure_ctx G0 = true -> side G0 (eqv B t u) = true -> B <> star -> top_ (Old.coh (read_ctx G0) (read_ty (eqv B t u)) q) = [].
Proof.
  intros _ h other_. destruct B as [|C a b [|g]|C a b]; [congruence| | |]; try (unfold side in h; cbn [last_gaps] in h; discriminate h);
    cbn [read_ty]; rewrite GrayDual.top_coh_arr; unfold side in h; apply andb_true_iff in h as [_ h]; unfold side_cells in h; unfold GraySupport.gray_coherence, GraySupport.term_support in h; cbn [read_ty] in h; now rewrite h.
Qed.
Definition identity_value (n : nat) : GraySupport.support := match n with 0 => [[]] | _ => [] end.
Lemma refl_value A u ix s0 : proper A = true -> refl_ A u = former (cell plain_name) ix s0 -> forall s, top_ (read_tm (former (cell plain_name) ix s)) = identity_value (dim A).
Proof.
  intros shape e s. destruct (Nat.eq_dec (dim A) 0) as [zero|pos].
  - destruct A; try discriminate. injection e as <- <-. reflexivity.
  - pose proof (shape_refl cell T facts A shape) as typed. unfold refl_good in typed. revert e typed. unfold Contract.refl_. rewrite generic_dim. cbn [refl_at]. destruct (generic_shape A) as [-> [-> ->]].
    set (D := extend (poles A) (generic A)). set (v := var (len (poles A))).
    destruct (coherence_form cell (refl_at cell (dim A)) D (eqv (generic A) v v) (sub_extend (boundary A) u)) as [[G0 [k [l [c ->]]]]| ->]; [|discriminate]. intros [= <- <-].
    unfold coherence. rewrite c. intros typed.
    match type of typed with ok_tm _ (former ?k' ?ix' ?s') _ => assert (g : good_tm (former k' ix' s')) end.
    { apply (typed_good_tm _ _ _ typed). change (is_plain cell same (cell plain_name) && mixed_sub cell same (sub_extend (ids (len (poles A))) (top A)) = true). unfold is_plain. rewrite name_refl. cbn [andb].
      rewrite (mixed_snoc cell same). rewrite andb_true_iff. split; [|reflexivity]. clear. induction (len (poles A)) as [|n IH]; [reflexivity|]. cbn [ids]. rewrite (mixed_snoc cell same), IH. reflexivity. }
    destruct g as [_ [_ [_ [_ [_ [[r pf] _]]]]]]. destruct pf as [_ _ [a1 [_ a3]]]. cbn [read_tm index]. cbn [subst_ty] in *. rewrite side_value; [|exact a1|exact a3|].
    + destruct (dim A); [congruence|reflexivity].
    + intros none. apply pos. rewrite <- generic_dim, <- (dim_subst (generic A) k), none. reflexivity.
Qed.
Lemma arrow_value A a b c ix s0 : all_arrows A = true -> arrow_of A a b c = former (cell plain_name) ix s0 -> forall s, top_ (read_tm (former (cell plain_name) ix s)) = identity_value (dim A).
Proof.
  intros arrows e s. pose proof (proper_arrows A arrows) as shape. pose proof (shape_refl cell T facts A shape) as good.
  assert (has : has_arrows A = true) by (now destruct A as [|? ? ? []|]). destruct (shape_poles cell T facts A shape) as [wP dH].
  rewrite (arrow_term cell T A arrows good wP dH) in e. injection e as <- <-. cbn [read_tm arrow_ix index].
  destruct (pure_sphere A arrows) as [pc pt]. destruct (deep_sphere A arrows) as [dc dt].
  assert (dD : deep_ctx (disk A) = true) by (unfold disk; cbn [deep_ctx]; now rewrite dc, dt).
  destruct (read_plain (K := K)) as [ty [_ [cx _]]]. rewrite (cx _ dD). cbn [read_ty read_tm]. rewrite (ty _ dt). destruct (plain_sphere A arrows) as [e1 [e2 e3]]. unfold disk. rewrite e1, e2, e3.
  pose proof (DesIdentity.disk_identity_coherence (K := E)) as id. destruct (dim A) as [|n]; [reflexivity|]. specialize (id n). cbn [DesArity.disk_ty] in *. rewrite GrayDual.top_coh_arr.
  unfold GraySupport.gray_coherence, GraySupport.term_support in id. now rewrite id.
Qed.

(* D keeps the shape of a type of cells. *)
Lemma proper_dual A : (all_arrows A = true -> all_arrows (D_ty A) = true) /\ (proper A = true -> proper (D_ty A) = true).
Proof.
  induction A as [|B [IH1 IH2] t u [|g]|B [IH1 IH2] t u]; [now split|..]; rewrite ?step_arr, ?step_gap, ?step_eqv; destruct (back (dim B)); split; cbn [all_arrows proper]; auto; discriminate.
Qed.
Lemma dim_D A : dim (D_ty A) = dim A. Proof. apply dual_dim_. Qed.
Lemma good_proper A : good_ty A -> A <> star -> back (dim A) = true.
Proof. destruct A; cbn; intros; [congruence|reflexivity|reflexivity]. Qed.
Lemma pasting_of (G : Ctx K) : deep_ctx G = true -> is_pasting G = true -> inhabited (Pasting.pasting (plain_ctx G)).
Proof. intros _ h. constructor. apply PastingCheck.check_pasting_sound in h; [exact h|intros []]. Qed.
Definition names_to (r : Sub K) (s : nat -> nat) := forall i, sub_lookup r i = var (s i).
Lemma turned_up (G : Ctx K) : turned G = up_sub (Duality.reorder (pcq (pcd (plain_ctx G))) (Old.id_sub_n E (Old.len (plain_ctx G)))).
Proof. unfold turned. rewrite up_reorder, plain_len. f_equal. generalize (len G) as n. induction n; cbn; congruence. Qed.
Lemma turned_names (G : Ctx K) : inhabited (Pasting.pasting (plain_ctx G)) -> names_to (turned G) (pcq (pcd (plain_ctx G))).
Proof.
  intros p i. rewrite turned_up, <- up_at. now rewrite (GrayDual.renames_pct _ p i).
Qed.
Lemma dual_reading_ctx G : read_ctx (dual_ctx (K := K) G) = pcd (plain_ctx G). Proof. apply read_up. Qed.
Lemma reorder_at q (r : Sub K) i : i < sub_len r -> q i < sub_len r -> sub_lookup (reorder q r) i = sub_lookup r (q i).
Proof.
  unfold reorder. intros b1 b2. assert (all : forall n, i < n -> sub_len (reorder_upto q r n) = n /\ sub_lookup (reorder_upto q r n) i = sub_lookup r (q i)).
  { induction n as [|n IH]; [lia|]. intros lt. assert (L : sub_len (reorder_upto q r n) = n) by (clear; induction n; cbn; auto). cbn [reorder_upto sub_len sub_lookup]. rewrite L. split; [reflexivity|].
    destruct (Nat.eqb_spec i n) as [->|other_]; [now rewrite (proj2 (Nat.ltb_lt _ _) b2)|]. apply IH. lia. }
  now apply all.
Qed.
Lemma reorder_len q (r : Sub K) : sub_len (reorder q r) = sub_len r.
Proof. unfold reorder. generalize (sub_len r) as n. intros n. induction n; cbn; auto. Qed.

(* Corresponding arguments *)
Lemma tops_dual (G : Old.Ctx E) s q' q : inhabited (Pasting.pasting G) -> Old.sub_len E q' = Old.len G -> Old.sub_len E q = Old.len G ->
  (forall v, v < Old.len G -> GrayDualRaw.dual_cells s (Old.sub_lookup E q' (pcq (pcd G) v)) (Old.sub_lookup E q v)) ->
  forall v, seteq (nth (pcq (pcd G) v) (tops_ q') []) (ren s (nth v (tops_ q) [])).
Proof.
  intros p l1 l2 at_ v. rewrite !nth_tops, l1, l2. destruct (Nat.ltb_spec v (Old.len G)) as [lt|ge].
  - rewrite (proj2 (Nat.ltb_lt _ _) (GrayDual.sg_range G p v lt)). exact (proj1 (at_ v lt)).
  - rewrite GrayDual.pcq_beyond; [|exact (inhabits (PasteDual.pcd_pasting G))|now rewrite (PasteDual.pcd_len G p)].
    rewrite (proj2 (Nat.ltb_ge _ _) ge). apply GrayDual.seteq_refl.
Qed.

Local Notation dual_types := (GrayDualRaw.dual_types (K := E)).
Local Notation dual_cells := (GrayDualRaw.dual_cells (K := E)).
(* D reverses the ends of a cell in a gap other than the last, and the reading forgets the gap, so the reading is read only at the last gap *)
Definition type_reads (A : Ty K) : Prop := good_ty A -> last_gaps A = true -> forall r s, names_to r s -> GrayDual.injective s -> dual_types s (read_ty (subst_ty (D_ty A) r)) (read_ty A).
Definition cell_reads (t : Tm K) : Prop := good_tm t -> forall r s, names_to r s -> GrayDual.injective s -> dual_cells s (read_tm (subst_tm (D_tm t) r)) (read_tm t).
Fixpoint sub_reads (q : Sub K) : Prop := match q with sub_empty => True | sub_extend q t => sub_reads q /\ cell_reads t end.
Fixpoint data_reads (d : Data K) : Prop := match d with d_nil => True | d_ctx _ _ d | d_tm _ d | d_sub _ d => data_reads d | d_ty A d => type_reads A /\ data_reads d end.
Lemma var_reads i r s : names_to r s -> GrayDual.injective s -> dual_cells s (read_tm (subst_tm (D_tm (var i)) r)) (read_tm (K := K) (var i)).
Proof.
  intros names_ inj. change (dual_cells s (read_tm (sub_lookup r i)) (Old.var i)). rewrite names_. split; [apply GrayDual.seteq_refl|]. intros o fixed_. cbn.
  destruct (Nat.eqb_spec (s i) o) as [e|e], (Nat.eqb_spec i o) as [e'|e']; try reflexivity; [|congruence]. exfalso. apply e', inj. congruence.
Qed.
Lemma sub_reads_at q : sub_reads q -> good_sub q -> forall r s, names_to r s -> GrayDual.injective s -> forall i, dual_cells s (read_tm (subst_tm (D_tm (sub_lookup q i)) r)) (read_tm (sub_lookup q i)).
Proof.
  intros all good r s names_ inj i. induction q as [|q IH t]; [now apply var_reads|]. destruct all as [a1 a2], good as [g1 g2]. cbn [sub_lookup]. destruct (Nat.eqb i (sub_len q)); [now apply a2|now apply IH].
Qed.
Lemma refl_former A u : proper A = true -> exists ix s0, refl_ A u = former (cell plain_name) ix s0 /\ forall q o, GraySupport.var_at (read_tm (former (cell plain_name) ix q)) o = false.
Proof.
  intros shape. pose proof (shape_refl cell T facts A shape) as typed. unfold refl_good in typed. revert typed. unfold Contract.refl_. rewrite generic_dim. cbn [refl_at]. destruct (generic_shape A) as [-> [-> ->]].
  set (D := extend (poles A) (generic A)). set (v := var (len (poles A))). unfold coherence.
  destruct (option_map arranged (contract (refl_at cell (dim A)) all D)) as [[[G0 k] l]|].
  - intros _. eexists. eexists. split; [reflexivity|]. intros q o. reflexivity.
  - intros typed. exfalso. inversion typed; subst.
Qed.
Lemma arrow_former A a b c : all_arrows A = true -> exists ix s0, arrow_of A a b c = former (cell plain_name) ix s0 /\ forall q o, GraySupport.var_at (read_tm (former (cell plain_name) ix q)) o = false.
Proof.
  intros arrows. pose proof (proper_arrows A arrows) as shape. pose proof (shape_refl cell T facts A shape) as good.
  assert (has : has_arrows A = true) by (now destruct A as [|? ? ? []|]). destruct (shape_poles cell T facts A shape) as [wP dH].
  rewrite (arrow_term cell T A arrows good wP dH). eexists. eexists. split; [reflexivity|]. intros q o. reflexivity.
Qed.
Lemma dual_values (t' t : Old.Tm E) s : (forall o, GraySupport.var_at t' o = false) -> (forall o, GraySupport.var_at t o = false) -> seteq (top_ t') (ren s (top_ t)) -> dual_cells s t' t.
Proof. intros a b c. split; [exact c|]. intros o _. now rewrite a, b. Qed.
Lemma identity_ren s n : seteq (identity_value n) (ren s (identity_value n)). Proof. destruct n; apply GrayDual.seteq_refl. Qed.
Theorem reads_dual : (forall A, type_reads A) /\ (forall t, cell_reads t) /\ (forall G : Ctx K, True) /\ (forall q, sub_reads q) /\ (forall d, data_reads d).
Proof.
  apply syntax_data_ind.
  - intros _ _ r s _ _. exact I.
  - intros A IA t It u Iu [|g] [gA [gt gu]] lw r s nm inj; [|discriminate]. rewrite step_arr. pose proof (good_proper A gA) as nonstar. pose proof (IA gA lw r s nm inj) as a. pose proof (It gt r s nm inj) as b. pose proof (Iu gu r s nm inj) as c.
    destruct A as [|B x y [|g]|B x y]; [split; [exact a|split; [exact b|exact c]]| |cbn in lw; discriminate|]; rewrite (nonstar ltac:(discriminate)); (split; [exact a|split; [exact c|exact b]]).
  - intros A IA t It u Iu [gA [gt gu]] lw r s nm inj. rewrite step_eqv. pose proof (good_proper A gA) as nonstar. pose proof (IA gA lw r s nm inj) as a. pose proof (It gt r s nm inj) as b. pose proof (Iu gu r s nm inj) as c.
    destruct A as [|B x y [|g]|B x y]; [split; [exact a|split; [exact b|exact c]]| |cbn in lw; discriminate|]; rewrite (nonstar ltac:(discriminate)); (split; [exact a|split; [exact c|exact b]]).
  - intros i _ r s. apply var_reads.
  - intros D _ A IA q Iq [dc [dA [ps_ [gA [L gq]]]]] r s nm inj. pose proof (pasting_of D dc ps_) as p. pose proof (IA gA (deep_last _ dA) _ _ (turned_names D p) (GrayDual.sg_inj _)) as rel.
    assert (dt : D_tm (coh D A q) = coh (dual_ctx D) (subst_ty (D_ty A) (turned D)) (reorder (pcq (plain_ctx D)) (D_sub q))).
    { change (D_tm (coh D A q)) with (coh_dual D A (D_sub q)). unfold coh_dual. unfold PasteDual.pct. rewrite up_subst, turned_up. change (D_ty A) with (map_ty (dual_map (dual_image cell T name_of terms)) A). now rewrite (proj1 (dual_deep (dual_image cell T name_of terms)) A dA). }
    rewrite dt. cbn [subst_tm read_tm]. rewrite dual_reading_ctx, (proj1 (proj2 (proj2 read_plain)) D dc). apply dual_values; [reflexivity|reflexivity|].
    apply GrayDualRaw.top_support_raw; [exact p|exact rel|]. apply tops_dual; [exact p|now rewrite read_len, compose_len, reorder_len, map_sub_len, plain_len|now rewrite read_len, plain_len|].
    intros v lt. rewrite !read_at. pose proof (GrayDual.sg_range _ p v lt) as lt'. rewrite plain_len in lt, lt'. rewrite lookup_compose by (rewrite reorder_len, map_sub_len; lia).
    rewrite reorder_at; rewrite ?map_sub_len, ?(GrayDual.pi_sg _ p) by (now rewrite plain_len); try lia. rewrite <- map_at. now apply sub_reads_at.
  - intros k ix Iix q Iq good r s nm inj. destruct ix as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; try (now destruct good).
    destruct good as [-> [-> [-> [-> [pA [[row pf] [dc [gA0 [L gq]]]]]]]]]. change (d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil))))) with (index D A G0 A0 keep) in *. set (ix := index D A G0 A0 keep) in *.
    destruct (refl_shape cell T ix) eqn:e1; [|destruct (arrow_shape cell T ix) eqn:e2].
    + destruct (refl_shape_spec cell T ix e1) as [H [ls' [rest [e [g f]]]]]. pose proof e as e'. unfold ix, index in e'. injection e' as eD _ eA _. assert (pH : proper H = true) by (rewrite eA in pA; exact pA).
      rewrite e in e1 |- *. rewrite eD in L. rewrite (refl_image cell T name_of name_of_cell terms H ls' _ q e1 g L), <- e.
      destruct (refl_former (D_ty H) (var (len (poles H))) (proj2 (proper_dual H) pH)) as [ix' [q' [e3 there]]]. rewrite e3. cbn [subst_tm].
      apply dual_values; [exact (there _)|intros o; reflexivity|]. rewrite (refl_value _ _ _ _ (proj2 (proper_dual H) pH) e3), (refl_value _ _ _ _ pH f), dim_D. apply identity_ren.
    + destruct (arrow_shape_spec cell T ix e2) as [H [ls' [rest [e [g f]]]]]. pose proof e as e'. unfold ix, index in e'. injection e' as eD _ eA _. assert (pH : all_arrows H = true) by (rewrite eA in pA; exact pA).
      rewrite e in e1, e2 |- *. rewrite eD in L. rewrite (arrow_image cell T name_of name_of_cell terms H _ ls' _ q e1 e2 g L), <- e.
      pose proof (proj1 (proper_dual H) pH) as pH'.
      assert (form : exists ix' q', turned_arrow cell (D_ty H) (var (len (poles H))) (var (S (len (poles H)))) (var (S (S (len (poles H))))) = former (cell plain_name) ix' q' /\
        (forall q'' o, GraySupport.var_at (read_tm (former (cell plain_name) ix' q'')) o = false) /\ forall q'', top_ (read_tm (former (cell plain_name) ix' q'')) = identity_value (dim (D_ty H))).
      { unfold turned_arrow. destruct (back (dim (D_ty H))); match goal with |- context [arrow_of _ ?a ?b ?c] => destruct (arrow_former (D_ty H) a b c pH') as [ix' [q' [e3 there]]]; exists ix', q'; split; [exact e3|]; split; [exact there|exact (arrow_value _ _ _ _ _ _ pH' e3)] end. }
      destruct form as [ix' [q' [e3 [there value]]]]. rewrite e3. cbn [subst_tm].
      apply dual_values; [exact (there _)|intros o; reflexivity|]. rewrite value, (arrow_value _ _ _ _ _ _ pH f), dim_D. apply identity_ren.
    + pose proof (general_image cell T name_of name_of_cell terms _ _ _ _ _ _ e1 e2 L) as im. fold ix in im. rewrite im. clear im. cbn [subst_tm read_tm index].
      pose proof pf as [_ _ [a1 [a2 a3]]]. pose proof (pasting_of G0 dc a2) as p. destruct Iix as [_ [IA0 _]].
      assert (lA0 : last_gaps A0 = true) by (unfold side in a3; apply andb_true_iff in a3 as [l _]; exact l). pose proof (IA0 gA0 lA0 _ _ (turned_names G0 p) (GrayDual.sg_inj _)) as rel.
      rewrite dual_reading_ctx. unfold ix, index. cbn iota beta. rewrite (proj1 (proj2 (proj2 read_plain)) G0 dc).
      destruct (pf_perm _ _ _ _ _ _ pf) as [xs [ek [lx [_ below]]]]. assert (lk : sub_len keep = len G0) by (rewrite ek, arguments_length, length_map; exact lx).
      apply dual_values; [reflexivity|reflexivity|]. apply GrayDualRaw.top_support_raw; [exact p|exact rel|].
      apply tops_dual; [exact p|now rewrite pick_len, reorder_len, plain_len|now rewrite pick_len, plain_len|].
      intros v lt. pose proof (GrayDual.sg_range _ p v lt) as lt'. rewrite plain_len in lt, lt'.
      assert (moved : reorder (pcq (plain_ctx G0)) keep = arguments (map (fun j => var (nth (pcq (plain_ctx G0) j) xs 0)) (seq 0 (len G0)))).
      { rewrite ek. rewrite <- lx. apply reorder_arguments. rewrite lx. intros i lt2. rewrite <- plain_len in lt2 |- *. exact (PasteDual.pcq_range _ i p lt2). }
      rewrite moved, pick_at by (now rewrite length_seq). rewrite seq_nth by exact lt'. cbn [plus]. rewrite (GrayDual.pi_sg _ p) by (now rewrite plain_len).
      rewrite ek, (pick_at (fun j => j)) by (now rewrite lx). rewrite !read_at. set (y := nth v xs 0).
      assert (ly : y < len D) by (rewrite Forall_forall in below; apply below, nth_In; now rewrite lx).
      rewrite lookup_compose by (rewrite map_sub_len; lia). rewrite <- map_at. now apply sub_reads_at.
  - exact I.
  - exact (fun _ _ _ _ => I).
  - exact I.
  - intros q Iq t It. now split.
  - exact I.
  - intros G _ ms d Id. exact Id.
  - intros A IA d Id. now split.
  - intros t _ d Id. exact Id.
  - intros q _ d Id. exact Id.
Qed.
End Side.
