(* The result of a contraction does not depend on the labels, nor on the order in
   which the entries that are left are listed (`contraction_unique`): two
   accepted indexes over the same Δ and A have the same Γ₀, the same
   substitution κ and the same A₀.

   Each contraction is a most general solution of its own equations, a = b and
   c = refl for each contracted cell c : a ≡ b. The two sets of contracted cells
   can differ: a cell of type ≡ may also be removed as the end of a higher one.
   So first, the two contractions send the same cells to refl (`same_solved`), by
   induction from the highest dimension down. A cell that is not contracted by
   the second one is joined there, by contracted cells one dimension up, to a
   contracted cell or to a term that is not a variable. If the first one sends
   the cell to refl, then it sends that term to refl, and so does the second.
   Then each substitution factors through the other, so they differ by a renaming
   of two pasting contexts, and that is the identity (PasteRigid.v). *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Bool.Bool Lists.List Lia.
From CaTTExp Require PasteRigid PastingCheck.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Maps Core.DualCoh Core.Contract Core.ContractInduction Core.ContractNatural Core.ContractDual Core.ContractDualSide Core.ContractDualRow Core.ContractDualCells.
Import ListNotations.

Local Ltac by_vars := intros; cbn [subst_ty subst_tm compose ty_vars tm_vars sub_vars] in *; try reflexivity; try (f_equal;
  match goal with h : forall i, In i _ -> _ |- _ => first [apply h; now left | match goal with IH : _ |- _ => apply IH; intros; apply h; rewrite ?in_app_iff; tauto end] end).
(* Substitutions that agree on the variables of a term *)
Lemma agree {K : Type} : (forall (A : Ty K) r s, (forall i, In i (ty_vars A) -> sub_lookup r i = sub_lookup s i) -> subst_ty A r = subst_ty A s) /\
  (forall (t : Tm K) r s, (forall i, In i (tm_vars t) -> sub_lookup r i = sub_lookup s i) -> subst_tm t r = subst_tm t s) /\
  (forall (q : Sub K) r s, (forall i, In i (sub_vars q) -> sub_lookup r i = sub_lookup s i) -> compose q r = compose q s).
Proof. apply syntax_ind; by_vars; intros; match goal with h : _ |- _ => apply h; now left end. Qed.
Lemma fixes {K : Type} : (forall (A : Ty K) s, (forall i, In i (ty_vars A) -> sub_lookup s i = var i) -> subst_ty A s = A) /\
  (forall (t : Tm K) s, (forall i, In i (tm_vars t) -> sub_lookup s i = var i) -> subst_tm t s = t) /\
  (forall (q : Sub K) s, (forall i, In i (sub_vars q) -> sub_lookup s i = var i) -> compose q s = q).
Proof. apply syntax_ind; by_vars; intros; match goal with h : _ |- _ => apply h; now left end. Qed.
Lemma agree_in {K : Type} n (r s : Sub K) : (forall i, i < n -> sub_lookup r i = sub_lookup s i) ->
  (forall A, ty_in n A = true -> subst_ty A r = subst_ty A s) /\ (forall t, tm_in n t = true -> subst_tm t r = subst_tm t s).
Proof.
  intros e. split; intros x h; apply vars_below in h; rewrite Forall_forall in h; [apply (proj1 agree)|apply (proj1 (proj2 agree))]; auto.
Qed.
Definition is_var {K} (t : Tm K) : bool := match t with var _ => true | _ => false end.
Lemma var_before {K} (t : Tm K) s i : subst_tm t s = var i -> exists j, t = var j /\ sub_lookup s j = var i.
Proof. destruct t; try discriminate. intros e. eauto. Qed.
Lemma still_no_var {K} (t : Tm K) s : is_var t = false -> is_var (subst_tm t s) = false. Proof. now destruct t. Qed.
Lemma lookup_scope {K} (G : Ctx K) i A : ctx_in G = true -> lookup G i = Some A -> ty_in (len G) A = true.
Proof.
  induction G as [|G IH B]; [discriminate|]. cbn [ctx_in lookup len]. intros h. apply andb_true_iff in h as [a b].
  destruct (Nat.eqb_spec i (len G)); [intros [= <-]|intros e; specialize (IH a e)]; eapply (proj1 (in_more (len G) _ (Nat.le_succ_diag_r _))); assumption.
Qed.
Lemma lookup_up {K} (G : Ctx K) A i B : lookup G i = Some B -> lookup (extend G A) i = Some B.
Proof. intros e. pose proof (lookup_below G i B e). cbn [lookup]. destruct (Nat.eqb_spec i (len G)); [lia|exact e]. Qed.
Lemma lookup_down {K} (G : Ctx K) A i : i < len G -> lookup (extend G A) i = lookup G i.
Proof. intros h. cbn [lookup]. destruct (Nat.eqb_spec i (len G)); [lia|reflexivity]. Qed.
Lemma lookup_top {K} (G : Ctx K) A : lookup (extend G A) (len G) = Some A. Proof. cbn [lookup]. now rewrite Nat.eqb_refl. Qed.
Lemma compose_at {K} (r s : Sub K) i : i < sub_len r -> sub_lookup (compose r s) i = subst_tm (sub_lookup r i) s. Proof. apply lookup_compose. Qed.
Lemma snoc_old {K} (s : Sub K) t i : i < sub_len s -> sub_lookup (sub_extend s t) i = sub_lookup s i.
Proof. intros h. cbn [sub_lookup]. destruct (Nat.eqb_spec i (sub_len s)); [lia|reflexivity]. Qed.
Lemma snoc_last {K} (s : Sub K) t i : i = sub_len s -> sub_lookup (sub_extend s t) i = t. Proof. intros ->. cbn [sub_lookup]. now rewrite Nat.eqb_refl. Qed.
Lemma lookup_vars {K} (s : Sub K) i : i < sub_len s -> incl (tm_vars (sub_lookup s i)) (sub_vars s).
Proof. induction s as [|s IH t]; cbn [sub_len sub_lookup sub_vars]; [lia|]. intros h. destruct (Nat.eqb_spec i (sub_len s)); [apply incl_appr, incl_refl|apply incl_appl, IH; lia]. Qed.

Section Order.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Local Notation same := (same_name K T).
Local Notation refl_ := (refl_ cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).

Lemma boundary_subst (A : Ty K) s : boundary (subst_ty A s) = compose (boundary A) s.
Proof.
  unfold boundary. induction A as [|B IH t u|B IH t u|]; cbn [subst_ty sphere]; auto; destruct (sphere B) as [[P G] r], (sphere (subst_ty B s)) as [[P' G'] r']; cbn in *; now rewrite IH.
Qed.
Lemma refl_subst B u s : subst_tm (refl_ B u) s = refl_ (subst_ty B s) (subst_tm u s).
Proof.
  unfold Contract.refl_. rewrite dim_subst. cbn [refl_at]. rewrite coherence_subst. destruct (sphere_subst B s) as [-> ->]. rewrite boundary_subst. reflexivity.
Qed.
Lemma refl_no_var B u : is_var (refl_ B u) = false.
Proof. unfold Contract.refl_. cbn [refl_at]. unfold coherence. now destruct (contract _ _ _) as [[[? ?] ?]|]. Qed.

(* One run *)
Definition hit (ls : labels) c := exists b, label_at ls c = Some (gone b).
Definition solved (D : Ctx K) (s : Sub K) c := exists B a b, lookup D c = Some (eqv B a b) /\ subst_tm a s = subst_tm b s /\ sub_lookup s c = refl_ (subst_ty B s) (subst_tm a s).
Lemma solved_agree D r s c : ctx_in D = true -> (forall i, i < len D -> sub_lookup r i = sub_lookup s i) -> solved D r c -> solved D s c.
Proof.
  intros inside e (B & a & b & at_ & same_ & here). exists B, a, b. split; [exact at_|]. pose proof (lookup_scope _ _ _ inside at_) as sc. cbn [ty_in] in sc. apply andb_true_iff in sc as [sB sc]. apply andb_true_iff in sc as [sa sb].
  destruct (agree_in _ _ _ e) as [et em]. rewrite <- (em a sa), <- (em b sb), <- (et B sB), <- e by (now apply lookup_below in at_). now split.
Qed.
Lemma solved_then D r s c : ctx_in D = true -> sub_len r = len D -> solved D r c -> solved D (compose r s) c.
Proof.
  intros inside L (B & a & b & at_ & same_ & here). exists B, a, b. split; [exact at_|]. pose proof (lookup_scope _ _ _ inside at_) as sc. cbn [ty_in] in sc. apply andb_true_iff in sc as [sB sc]. apply andb_true_iff in sc as [sa sb]. rewrite <- L in *.
  rewrite <- !(proj1 (proj2 assoc)), <- (proj1 assoc) by assumption. rewrite <- same_. split; [reflexivity|]. rewrite compose_at by (rewrite L; now apply lookup_below in at_). rewrite here. apply refl_subst.
Qed.
Lemma solved_up D A s c : solved D s c -> solved (extend D A) s c.
Proof. intros (B & a & b & at_ & rest). exists B, a, b. split; [now apply lookup_up|exact rest]. Qed.

(* What one step does *)
Lemma step_cases D A ls st : run refl_ (extend D A) ls = Some st -> exists s0, run refl_ D ls = Some s0 /\
  ((~ hit ls (len D) /\ st = leave s0 (len D) (subst_ty A (image s0))) \/
   (hit ls (len D) /\ exists B a b t0 t1 y, A = eqv B a b /\ ((t0 = a /\ t1 = b) \/ (t0 = b /\ t1 = a)) /\ subst_tm t0 (image s0) = var y /\
     is_kept s0 y = true /\ ~ In y (tm_vars (subst_tm t1 (image s0))) /\ st = remove refl_ s0 (len D) y (subst_tm t1 (image s0)) (subst_ty B (image s0)))).
Proof.
  cbn [run]. destruct (run refl_ D ls) as [s0|]; [|discriminate]. intros h. exists s0. split; [reflexivity|]. unfold take_entry in h.
  assert (go : forall y u B st', (if is_kept s0 y && negb (is_in y (tm_vars u)) then Some (remove refl_ s0 (len D) y u B) else None) = Some st' ->
    is_kept s0 y = true /\ ~ In y (tm_vars u) /\ st' = remove refl_ s0 (len D) y u B).
  { intros y u B st'. destruct (is_kept s0 y); [|discriminate]. destruct (is_in y (tm_vars u)) eqn:no; [discriminate|]. intros [= <-]. repeat split.
    intros i. apply not_true_iff_false in no. apply no. unfold is_in. apply existsb_exists. exists y. split; [exact i|apply Nat.eqb_refl]. }
  destruct (label_at ls (len D)) as [[| | |back_]|] eqn:e; try discriminate.
  2: { left. split; [intros [b e']; congruence|]. now injection h as <-. }
  right. split; [now exists back_|]. destruct A as [|B a b|B a b|]; try (destruct back_; discriminate). cbn [subst_ty] in h. exists B, a, b.
  destruct back_.
  - destruct (subst_tm b (image s0)) as [y| |] eqn:eb; try discriminate. apply go in h as [k [v ->]]. exists b, a, y. repeat split; auto.
  - destruct (subst_tm a (image s0)) as [y| |] eqn:ea; try discriminate. apply go in h as [k [v ->]]. exists a, b, y. repeat split; auto.
Qed.
Lemma image_scope D ls st : ctx_in D = true -> run refl_ D ls = Some st -> sub_len (image st) = len D /\ sub_in (len D) (image st) = true /\
  forall i x, i < len D -> In x (tm_vars (sub_lookup (image st) i)) -> is_kept st x = true.
Proof.
  intros inside ran. destruct (run_vars cell D ls inside st ran) as [L v]. destruct (run_names cell D ls st ran) as [_ below]. split; [exact L|]. split.
  - apply vars_below, Forall_forall. intros x h. apply v in h. apply in_map_iff in h as [e [<- h]]. rewrite Forall_forall in below. now apply below.
  - intros i x lt h. apply (lookup_vars _ i) in h; [|lia]. apply v in h. apply in_map_iff in h as [e [<- h]]. unfold is_kept. apply existsb_exists. exists e. split; [exact h|apply Nat.eqb_refl].
Qed.
Lemma kept_below D ls st x : run refl_ D ls = Some st -> is_kept st x = true -> x < len D.
Proof. intros ran h. destruct (run_names cell D ls st ran) as [_ below]. unfold is_kept in h. apply existsb_exists in h as [e [i e']]. apply Nat.eqb_eq in e' as ->. rewrite Forall_forall in below. now apply below. Qed.
Lemma kept_leave (st : @state K) c A x : is_kept (leave st c A) x = is_kept st x || Nat.eqb x c.
Proof. unfold is_kept. cbn [leave kept]. rewrite existsb_app. cbn. now rewrite orb_false_r. Qed.
Lemma kept_remove (st : @state K) c y u B x : is_kept (remove refl_ st c y u B) x = is_kept st x && negb (Nat.eqb x y).
Proof.
  unfold is_kept. cbn [remove kept]. induction (kept st) as [|[z A] es IH]; [reflexivity|]. cbn [filter fst]. destruct (Nat.eqb_spec y z) as [->|ne]; cbn [negb map existsb fst].
  - rewrite IH. destruct (Nat.eqb x z); cbn; [now rewrite andb_false_r|reflexivity].
  - rewrite IH. destruct (Nat.eqb_spec x z) as [->|]; cbn; [|reflexivity]. destruct (Nat.eqb_spec z y); [congruence|reflexivity].
Qed.

(* The contracted cells are solved, and the variables that are left are kept. *)
Lemma run_solved D ls : ctx_in D = true -> forall st, run refl_ D ls = Some st -> (forall c, c < len D -> hit ls c -> solved D (image st) c) /\
  (forall x, is_kept st x = true -> sub_lookup (image st) x = var x).
Proof.
  induction D as [|D IH A]; intros inside st h; [injection h as <-; split; [cbn; lia|discriminate]|].
  pose proof inside as whole. cbn [ctx_in] in inside. apply andb_true_iff in inside as [iD iA].
  destruct (step_cases _ _ _ _ h) as [s0 [ran step]]. destruct (IH iD s0 ran) as [sol keep]. destruct (image_scope D ls s0 iD ran) as [L [sc _]].
  destruct step as [[no ->]|[yes (B & a & b & t0 & t1 & y & -> & ends & e0 & ky & vy & ->)]].
  - split.
    + intros c lt hc. cbn [len] in lt. destruct (Nat.eq_dec c (len D)) as [->|]; [contradiction|]. apply solved_up. apply (solved_agree D (image s0)); [exact iD| |apply sol; [lia|exact hc]].
      intros i li. cbn [leave image]. symmetry. apply snoc_old. lia.
    + intros x. rewrite kept_leave. destruct (Nat.eqb_spec x (len D)) as [->|]; intros k; cbn [leave image]; [now apply snoc_last|]. rewrite orb_false_r in k. rewrite snoc_old; [auto|]. rewrite L. eapply kept_below; eassumption.
  - set (u := subst_tm t1 (image s0)) in *. assert (yD : y < len D) by (eapply kept_below; eassumption).
    set (one := set_var (len D) y u). assert (at_one : forall i, sub_lookup one i = if Nat.eqb i y then u else var i) by (intros; now apply lookup_set).
    assert (u1 : subst_tm u one = u). { apply (proj1 (proj2 fixes)). intros i hi. rewrite at_one. destruct (Nat.eqb_spec i y) as [->|]; [contradiction|reflexivity]. }
    assert (y1 : subst_tm (var y) one = u) by (cbn [subst_tm]; now rewrite at_one, Nat.eqb_refl).
    cbn [remove image]. fold one. pose proof (compose_len (image s0) one) as Lc.
    assert (old : forall i, i < len D -> sub_lookup (compose (image s0) one) i = sub_lookup (sub_extend (compose (image s0) one) (refl_ (subst_ty (subst_ty B (image s0)) one) u)) i) by (intros i li; symmetry; apply snoc_old; lia).
    split.
    + intros c lt hc. cbn [len] in lt. destruct (Nat.eq_dec c (len D)) as [->|].
      * apply (solved_agree (extend D (eqv B a b)) (sub_extend (compose (image s0) one) (refl_ (subst_ty (subst_ty B (image s0)) one) u))); [exact whole|reflexivity|].
        cbn [ty_in] in iA. apply andb_true_iff in iA as [sB s_]. apply andb_true_iff in s_ as [sa sb].
        destruct (agree_in _ _ _ old) as [et em]. exists B, a, b. split; [apply lookup_top|]. rewrite <- (em a sa), <- (em b sb), <- (et B sB). rewrite <- L in sa, sb, sB.
        rewrite <- !(proj1 (proj2 assoc)), <- (proj1 assoc) by assumption. rewrite (snoc_last _ _ (len D)) by lia.
        assert (both : subst_tm (subst_tm a (image s0)) one = u /\ subst_tm (subst_tm b (image s0)) one = u) by (destruct ends as [[-> ->]|[-> ->]]; rewrite e0; split; assumption).
        destruct both as [-> ->]. now split.
      * apply solved_up. apply (solved_agree D (compose (image s0) one)); [exact iD|exact old|]. apply solved_then; [exact iD|exact L|apply sol; [lia|exact hc]].
    + intros x. pose proof (kept_remove s0 (len D) y u (subst_ty B (image s0)) x) as kr. rewrite kr. intros k. apply andb_true_iff in k as [k ne]. assert (xD : x < len D) by (eapply kept_below; eassumption).
      rewrite <- old by exact xD. rewrite compose_at by lia. rewrite keep by exact k. cbn [subst_tm]. rewrite at_one. destruct (Nat.eqb_spec x y); [discriminate|reflexivity].
Qed.

(* Every solution of the equations of a run factors through its substitution. *)
Lemma run_factors D ls s : ctx_in D = true -> forall st, run refl_ D ls = Some st -> (forall c, c < len D -> hit ls c -> solved D s c) ->
  forall i, i < len D -> subst_tm (sub_lookup (image st) i) s = sub_lookup s i.
Proof.
  induction D as [|D IH A]; intros inside st h sol i li; [cbn in li; lia|].
  cbn [ctx_in] in inside. apply andb_true_iff in inside as [iD iA].
  destruct (step_cases _ _ _ _ h) as [s0 [ran step]]. destruct (image_scope D ls s0 iD ran) as [L [sc _]].
  assert (sol0 : forall c, c < len D -> hit ls c -> solved D s c).
  { intros c lt hc. destruct (sol c) as (B & a & b & e & rest); [cbn; lia|exact hc|]. exists B, a, b. split; [now rewrite lookup_down in e|exact rest]. }
  specialize (IH iD s0 ran sol0). cbn [len] in li.
  assert (thro : (forall A, ty_in (len D) A = true -> subst_ty (subst_ty A (image s0)) s = subst_ty A s) /\ (forall t, tm_in (len D) t = true -> subst_tm (subst_tm t (image s0)) s = subst_tm t s)).
  { destruct (agree_in (len D) (compose (image s0) s) s) as [et em]; [intros j lj; rewrite compose_at by lia; now apply IH|]. split; intros x hx; [rewrite (proj1 assoc), et|rewrite (proj1 (proj2 assoc)), em]; rewrite ?L; auto. }
  destruct step as [[no ->]|[yes (B & a & b & t0 & t1 & y & -> & ends & e0 & ky & vy & ->)]].
  - cbn [leave image]. destruct (Nat.eq_dec i (len D)) as [->|]; [now rewrite snoc_last|]. rewrite snoc_old by lia. apply IH. lia.
  - set (u := subst_tm t1 (image s0)) in *. assert (yD : y < len D) by (eapply kept_below; eassumption).
    set (one := set_var (len D) y u). assert (at_one : forall i, sub_lookup one i = if Nat.eqb i y then u else var i) by (intros; now apply lookup_set).
    cbn [ty_in] in iA. apply andb_true_iff in iA as [sB s_]. apply andb_true_iff in s_ as [sa sb].
    destruct (sol (len D)) as (B' & a' & b' & e & ab & here); [cbn; lia|exact yes|]. rewrite lookup_top in e. injection e as <- <- <-.
    assert (us : subst_tm u s = subst_tm a s /\ sub_lookup s y = subst_tm a s).
    { change (sub_lookup s y) with (subst_tm (var y) s). rewrite <- e0. unfold u. destruct ends as [[-> ->]|[-> ->]]; rewrite !(proj2 thro) by assumption; split; congruence. }
    assert (Lone : sub_len one = len D) by (unfold one, set_var; now rewrite arguments_length, length_map, length_seq).
    assert (one_s : forall j, j < len D -> sub_lookup (compose one s) j = sub_lookup s j).
    { intros j lj. rewrite compose_at by lia. rewrite at_one. destruct (Nat.eqb_spec j y) as [->|]; [destruct us; congruence|reflexivity]. }
    destruct (agree_in _ _ _ one_s) as [et em]. destruct (@subst_in K (len D)) as [st_ [sm_ _]].
    cbn [remove image]. fold one. destruct (Nat.eq_dec i (len D)) as [->|].
    + rewrite snoc_last by (rewrite compose_len; lia). rewrite refl_subst, here. f_equal; [|apply us].
      rewrite (proj1 assoc) by (rewrite Lone; apply st_; rewrite ?L; assumption). rewrite et by (apply st_; rewrite ?L; assumption). now apply thro.
    + rewrite snoc_old by (rewrite compose_len; lia). rewrite compose_at by lia. assert (si : tm_in (len D) (sub_lookup (image s0) i) = true) by (change (sub_lookup (image s0) i) with (subst_tm (var i) (image s0)); apply sm_; [cbn; apply Nat.ltb_lt; lia|exact sc]).
      rewrite (proj1 (proj2 assoc)) by now rewrite Lone. rewrite em by exact si. apply IH. lia.
Qed.

(* Joined by contracted cells whose type is over cells of dimension n *)
Inductive joined (D : Ctx K) (ls : labels) (n : nat) : Tm K -> Tm K -> Prop :=
| joined_here t : joined D ls n t t
| joined_on t c B a b v : joined D ls n t a -> c < len D -> hit ls c -> lookup D c = Some (eqv B a b) -> dim B = n -> (v = b) -> joined D ls n t v
| joined_back t c B a b v : joined D ls n t b -> c < len D -> hit ls c -> lookup D c = Some (eqv B a b) -> dim B = n -> (v = a) -> joined D ls n t v.
Lemma joined_trans D ls n t u v : joined D ls n t u -> joined D ls n u v -> joined D ls n t v.
Proof. intros h k. induction k as [|u c B a b v k IH lt hc at_ d e|u c B a b v k IH lt hc at_ d e]; [exact h|exact (joined_on _ _ _ _ c B a b v (IH h) lt hc at_ d e)|exact (joined_back _ _ _ _ c B a b v (IH h) lt hc at_ d e)]. Qed.
Lemma joined_sym D ls n t u : joined D ls n t u -> joined D ls n u t.
Proof.
  intros h. induction h as [|t c B a b v h IH lt hc at_ d ->|t c B a b v h IH lt hc at_ d ->]; [constructor|..]; eapply joined_trans; try exact IH.
  - eapply joined_back; eauto. constructor.
  - eapply joined_on; eauto. constructor.
Qed.
Lemma joined_up D A ls n t u : joined D ls n t u -> joined (extend D A) ls n t u.
Proof. intros h. induction h; [constructor|eapply joined_on|eapply joined_back]; eauto using lookup_up; cbn; lia. Qed.
Lemma cell_ends D c B a b : ok_ctx D -> lookup D c = Some (eqv B a b) -> ok_tm D a B * ok_tm D b B * ok_ty D B.
Proof. intros w e. pose proof (typed_type K T _ _ _ w (ok_var K T D c _ e)) as d. inversion d; subst. now repeat split. Qed.
Definition level (D : Ctx K) x := match lookup D x with Some A => dim A | None => 0 end.
Lemma var_level D x B : ok_tm D (var x) B -> level D x = dim B. Proof. intros d. inversion d as [? ? ? e| |]; subst. unfold level. now rewrite e. Qed.
Lemma level_up D A x : x < len D -> level (extend D A) x = level D x. Proof. intros h. unfold level. now rewrite lookup_down. Qed.
Lemma joined_level D ls n x y : ok_ctx D -> joined D ls n (var x) (var y) -> x = y \/ level D y = n.
Proof.
  intros w h. inversion h as [|? c B a b ? _ _ _ at_ d e|? c B a b ? _ _ _ at_ d e]; subst; [now left|right..]; destruct (cell_ends _ _ _ _ _ w at_) as [[da db] _]; now apply var_level.
Qed.
Lemma var_in D x B : ok_tm D (var x) B -> x < len D. Proof. intros d. inversion d; subst. eapply lookup_below; eassumption. Qed.

(* Every variable is joined to a contracted cell, to a term that is no variable,
   or to a variable that is left, which is then its value. *)
Definition ends_at (D : Ctx K) ls (st : @state K) (v e : Tm K) : Prop :=
  (is_var e = false /\ is_var v = false) \/ (exists m, e = var m /\ m < len D /\ hit ls m /\ is_var v = false) \/ (exists k, e = var k /\ is_kept st k = true /\ v = var k).
Lemma run_joined D ls : ok_ctx D -> forall st, run refl_ D ls = Some st -> forall x, x < len D -> exists e, joined D ls (level D x) (var x) e /\ ends_at D ls st (sub_lookup (image st) x) e.
Proof.
  intros w. induction w as [|D A w IH dA]; intros st h x lt; [cbn in lt; lia|]. cbn [len] in lt.
  destruct (step_cases _ _ _ _ h) as [s0 [ran step]]. specialize (IH s0 ran). pose proof (ctx_scope K T D w) as iD. destruct (image_scope D ls s0 iD ran) as [L [sc _]].
  destruct step as [[no ->]|[yes (B & a & b & t0 & t1 & y & -> & ends & e0 & ky & vy & ->)]].
  - destruct (Nat.eq_dec x (len D)) as [->|].
    + exists (var (len D)). split; [constructor|]. right. right. exists (len D). split; [reflexivity|]. rewrite kept_leave, Nat.eqb_refl, orb_true_r. split; [reflexivity|]. cbn [leave image]. now apply snoc_last.
    + destruct (IH x) as [e [j r]]; [lia|]. exists e. rewrite level_up by lia. split; [now apply joined_up|]. cbn [leave image]. rewrite snoc_old by lia.
      destruct r as [r|[[m [-> [lm [hm r]]]]|[k [-> [kk r]]]]]; [now left|right; left; exists m; cbn; repeat split; auto; lia|right; right; exists k; rewrite kept_leave, kk; now repeat split].
  - set (u := subst_tm t1 (image s0)) in *. assert (yD : y < len D) by (eapply kept_below; eassumption).
    set (one := set_var (len D) y u). assert (at_one : forall i, sub_lookup one i = if Nat.eqb i y then u else var i) by (intros; now apply lookup_set).
    cbn [remove image]. fold one. set (st' := remove refl_ s0 (len D) y u (subst_ty B (image s0))). set (D' := extend D (eqv B a b)). pose proof (compose_len (image s0) one) as Lc.
    destruct (Nat.eq_dec x (len D)) as [->|].
    { exists (var (len D)). split; [constructor|]. right. left. exists (len D). rewrite snoc_last by lia. repeat split; [cbn; lia|exact yes|apply refl_no_var]. }
    rewrite snoc_old by lia. rewrite compose_at by lia. unfold D'. rewrite level_up by lia. fold D'.
    destruct (IH x) as [e [j r]]; [lia|]. apply (joined_up D (eqv B a b)) in j. fold D' in j.
    destruct r as [[r1 r2]|[[m [-> [lm [hm r]]]]|[k [-> [kk r]]]]].
    { exists e. split; [exact j|]. left. split; [exact r1|now apply still_no_var]. }
    { exists (var m). split; [exact j|]. right. left. exists m. repeat split; [cbn; lia|exact hm|now apply still_no_var]. }
    destruct (Nat.eq_dec k y) as [->|ne].
    2: { exists (var k). split; [exact j|]. right. right. exists k. split; [reflexivity|]. unfold st'. rewrite kept_remove, kk, r. cbn [subst_tm]. rewrite at_one. destruct (Nat.eqb_spec k y); [contradiction|now split]. }
    (* x has the value y, which is replaced now: go on along the new cell *)
    inversion dA as [| |? ? ? ? _ _ da db|]; subst.
    destruct (var_before _ _ _ e0) as [b0 [et0 eb0]].
    assert (tb0 : inhabited (ok_tm D (var b0) B)) by (rewrite <- et0; destruct ends as [[-> _]|[-> _]]; now constructor). destruct tb0 as [tb0].
    pose proof (var_in _ _ _ tb0) as lb0. pose proof (var_level _ _ _ tb0) as nb0.
    destruct (IH b0 lb0) as [e' [j' r']]. rewrite eb0 in r'. destruct r' as [[_ r']|[[m [_ [_ [_ r']]]]|[k [-> [_ r']]]]]; [discriminate r'..|]. injection r' as <-.
    assert (ny : level D y = dim B) by (destruct (joined_level _ _ _ _ _ w j') as [->|]; congruence).
    assert (nx : level D x = dim B). { destruct (IH x ltac:(lia)) as [e2 [j2 r2]]. rewrite r in r2. destruct r2 as [[_ r2]|[[m [_ [_ [_ r2]]]]|[k [-> [_ r2]]]]]; [discriminate r2..|]. injection r2 as <-. destruct (joined_level _ _ _ _ _ w j2) as [->|]; congruence. }
    assert (across : joined D' ls (dim B) (var x) t1).
    { eapply joined_trans; [rewrite <- nx; exact j|]. eapply joined_trans; [apply joined_sym, joined_up; rewrite <- nb0; exact j'|]. rewrite <- et0.
      destruct ends as [[-> ->]|[-> ->]]; [eapply joined_on|eapply joined_back]; try constructor; try exact yes; try apply lookup_top; try reflexivity; cbn; lia. }
    rewrite nx. rewrite r. cbn [subst_tm]. rewrite at_one, Nat.eqb_refl.
    destruct (is_var t1) eqn:v1.
    2: { exists t1. split; [exact across|]. left. split; [exact v1|now apply still_no_var]. }
    destruct t1 as [a0| |]; try discriminate.
    assert (ta0 : inhabited (ok_tm D (var a0) B)) by (destruct ends as [[_ ->]|[_ ->]]; now constructor). destruct ta0 as [ta0].
    destruct (IH a0 (var_in _ _ _ ta0)) as [e2 [j2 r2]]. rewrite (var_level _ _ _ ta0) in j2. exists e2. split; [eapply joined_trans; [exact across|now apply joined_up]|].
    change (sub_lookup (image s0) a0) with u in r2. destruct r2 as [r2|[[m [-> [lm [hm r2]]]]|[k [-> [kk' r2]]]]]; [now left|right; left; exists m; cbn; repeat split; auto; lia|].
    right. right. exists k. split; [reflexivity|]. split; [|exact r2]. unfold st'. rewrite kept_remove, kk'. destruct (Nat.eqb_spec k y) as [->|]; [|reflexivity]. exfalso. apply vy. rewrite r2. now left.
Qed.

(* A typed term with the head of refl is refl. *)
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell same c ix.
Hypothesis name_refl : forall k, same k k = true.
Lemma refl_head B1 u1 k R s1 B2 u2 : refl_ B1 u1 = former k R s1 -> generic B1 = generic B2 -> poles B1 = poles B2 -> refl_ B2 u2 = former k R (sub_extend (boundary B2) u2).
Proof.
  unfold Contract.refl_. intros e g p. assert (d : dim B1 = dim B2) by (rewrite <- (generic_dim B1), <- (generic_dim B2), g; reflexivity). rewrite d in e. cbn [refl_at] in *. rewrite g, p in e. unfold coherence in *.
  destruct (contract _ _ _) as [[[? ?] ?]|]; [|discriminate]. injection e as <- <- _. reflexivity.
Qed.
Lemma refl_result B1 u1 k R s1 r : refl_ B1 u1 = former k R s1 -> term_rows K T k R = Some r -> let v := var (len (poles B1)) in arity r = disk B1 /\ result r = eqv (generic B1) v v.
Proof.
  unfold Contract.refl_. cbn [refl_at]. unfold coherence. match goal with |- context [contract ?r ?D ?l] => destruct (contract r D l) as [[[G0 k0] l0]|]; [|discriminate] end. intros [= <- <- _] row. rewrite rows in row.
  destruct (plain_facts_of cell T _ _ _ _ _ _ _ row) as [(G & k1 & l1 & ys & _ & _ & _ & _ & xs & _ & _ & _ & _ & _ & ->) _ _]. now split.
Qed.
Lemma refl_typed_as G B1 u1 k R s1 B2 a b s2 : refl_ B1 u1 = former k R s1 -> generic B1 = generic B2 -> poles B1 = poles B2 -> ok_tm G (former k R s2) (eqv B2 a b) -> a = b /\ former k R s2 = refl_ B2 a.
Proof.
  intros e g p d. rewrite (refl_head _ _ _ _ _ B2 a e g p). inversion d as [| |? ? ? r ? row _ args eG ek eA]; subst.
  destruct (refl_result _ _ _ _ _ _ e row) as [er eres]. rewrite er in args. rewrite eres in eA. inversion args as [|? s ? t ? ds dt]; subst. pose proof (sub_length T _ _ _ ds) as Ls.
  cbn [subst_ty subst_tm] in eA. rewrite snoc_last in eA by congruence. injection eA as eB ea eb. subst a b. split; [reflexivity|]. f_equal. f_equal. rewrite <- eB, boundary_subst.
  destruct (generic_shape B1) as [_ [_ ->]]. rewrite ids_past by lia. rewrite <- Ls. symmetry. apply compose_ids.
Qed.

(* Accepted contractions: Γ₀ has no cell of type ≡. *)
Record accepted_run (D : Ctx K) (ls : labels) (st : @state K) (G : Ctx K) (k : Sub K) (xs : list nat) : Type := {
  ran : run refl_ D ls = Some st;
  typed_k : ok_sub G k D;
  wf_left : ok_ctx G;
  clean : pure_ctx G = true;
  left_len : length xs = len G;
  left_nodup : NoDup xs;
  left_kept : forall y, is_kept st y = true <-> In y xs;
  through : forall i, i < len D -> sub_lookup k i = subst_tm (sub_lookup (image st) i) (arguments (map (fun y => var (index_in y xs)) (seq 0 (len D)))) }.
Lemma pure_lookup (G : Ctx K) i A : pure_ctx G = true -> lookup G i = Some A -> pure_ty A = true.
Proof. induction G as [|G IH B]; [discriminate|]. cbn [pure_ctx lookup]. intros h. apply andb_true_iff in h as [a b]. destruct (Nat.eqb _ _); [intros [= <-]; exact b|auto]. Qed.
Lemma names_at (f : nat -> nat) n i : i < n -> sub_lookup (arguments (map (fun y => var (K := K) (f y)) (seq 0 n))) i = var (f i).
Proof.
  intros h. rewrite <- (map_map f var), lookup_arguments by (now rewrite length_map, length_seq). f_equal. rewrite (nth_indep _ 0 (f 0)) by (now rewrite length_map, length_seq). rewrite (map_nth f). now rewrite seq_nth.
Qed.
Section Accepted.
Context (D : Ctx K) (wD : ok_ctx D).
Local Notation iD := (ctx_scope K T D wD).
Section One.
Context (ls : labels) (st : @state K) (G : Ctx K) (k : Sub K) (xs : list nat) (acc : accepted_run D ls st G k xs).
Local Notation nu := (arguments (map (fun y => var (K := K) (index_in y xs)) (seq 0 (len D)))).
Lemma k_len : sub_len k = len D. Proof. exact (sub_length T _ _ _ (typed_k _ _ _ _ _ _ acc)). Qed.
Lemma nu_at y : y < len D -> sub_lookup nu y = var (index_in y xs). Proof. apply names_at. Qed.
Lemma k_through : forall i, i < len D -> sub_lookup k i = sub_lookup (compose (image st) nu) i.
Proof. intros i lt. rewrite compose_at; [now apply (through _ _ _ _ _ _ acc)|]. now rewrite (proj1 (image_scope D ls st iD (ran _ _ _ _ _ _ acc))). Qed.
Lemma k_solved c : c < len D -> hit ls c -> solved D k c.
Proof.
  intros lt hc. pose proof (ran _ _ _ _ _ _ acc) as r. apply (solved_agree D (compose (image st) nu)); [exact iD|intros; symmetry; now apply k_through|].
  apply solved_then; [exact iD|apply (image_scope D ls st iD r)|]. now apply (run_solved D ls iD st r).
Qed.
Lemma k_joined n t u : joined D ls n t u -> (forall c, c < len D -> hit ls c -> level D c = S n -> solved D k c) -> subst_tm t k = subst_tm u k.
Proof.
  intros h sol. induction h as [|t c B a b v h IH lt hc at_ d ->|t c B a b v h IH lt hc at_ d ->]; [reflexivity|..]; rewrite IH;
    (destruct (sol c lt hc) as (B' & a' & b' & at' & e & _); [unfold level; rewrite at_; cbn [dim]; congruence|]); rewrite at_ in at'; injection at' as <- <- <-; congruence.
Qed.
(* A kept variable has no type ≡. *)
Lemma no_cell_left c B a b : lookup D c = Some (eqv B a b) -> is_kept st c = false.
Proof.
  intros at_. destruct (is_kept st c) eqn:kc; [|reflexivity]. exfalso. pose proof (lookup_below _ _ _ at_) as lt. pose proof (ran _ _ _ _ _ _ acc) as r.
  pose proof (var_subst K T D G k (typed_k _ _ _ _ _ _ acc) iD c _ at_) as d. rewrite k_through in d by exact lt. rewrite compose_at in d by (now rewrite (proj1 (image_scope D ls st iD r))).
  rewrite (proj2 (run_solved D ls iD st r) c kc) in d. cbn [subst_tm] in d. rewrite nu_at in d by exact lt. inversion d as [? ? ? e| |]; subst. apply (pure_lookup _ _ _ (clean _ _ _ _ _ _ acc)) in e. discriminate.
Qed.
End One.

(* Two of them send the same cells to refl. *)
Lemma solved_step ls1 st1 G1 k1 xs1 ls2 st2 G2 k2 xs2 (acc1 : accepted_run D ls1 st1 G1 k1 xs1) (acc2 : accepted_run D ls2 st2 G2 k2 xs2) c B a b : lookup D c = Some (eqv B a b) ->
  (forall m, m < len D -> level D m = S (level D c) -> solved D k2 m -> solved D k1 m) -> solved D k1 c -> solved D k2 c.
Proof.
  intros at_ higher sol. pose proof (lookup_below _ _ _ at_) as lt. pose proof (ran _ _ _ _ _ _ acc2) as r2.
  destruct (run_joined D ls2 wD st2 r2 c lt) as [e [j end_]].
  pose proof (k_joined ls2 k2 _ _ _ j (fun m lm hm _ => k_solved _ _ _ _ _ acc2 m lm hm)) as same2.
  pose proof (k_joined ls2 k1 _ _ _ j (fun m lm hm nm => higher m lm nm (k_solved _ _ _ _ _ acc2 m lm hm))) as same1. cbn [subst_tm] in same1, same2.
  destruct sol as (B' & a' & b' & at' & _ & here). rewrite at_ in at'. injection at' as <- <- <-.
  pose proof (var_subst K T D G2 k2 (typed_k _ _ _ _ _ _ acc2) iD c _ at_) as d2. cbn [subst_ty] in d2.
  destruct end_ as [[ne _]|[[m [-> [lm [hm _]]]]|[x [-> [kx vx]]]]].
  - rewrite same1 in here. rewrite same2 in d2. destruct e as [|D0 A0 s0|h ix s0]; [discriminate ne| |].
    + exfalso. cbn [subst_tm] in here. unfold Contract.refl_ in here. cbn [refl_at] in here. unfold coherence in here. destruct (contract _ _ _) as [[[? ?] ?]|]; [discriminate|]. injection here as -> -> _.
      cbn [subst_tm] in d2. inversion d2.
    + cbn [subst_tm] in here, d2, same2. symmetry in here. destruct (sphere_subst B k1) as [p1 g1], (sphere_subst B k2) as [p2 g2].
      destruct (refl_typed_as G2 _ _ _ _ _ (subst_ty B k2) (subst_tm a k2) (subst_tm b k2) _ here ltac:(congruence) ltac:(congruence) d2) as [ab e]. exists B, a, b. split; [exact at_|]. split; [exact ab|congruence].
  - destruct (k_solved _ _ _ _ _ acc2 m lm hm) as (Bm & am & bm & atm & em & hm'). cbn [subst_tm] in same2.
    pose proof (var_subst K T D G2 k2 (typed_k _ _ _ _ _ _ acc2) iD m _ atm) as dm. rewrite <- same2 in dm. pose proof (ok_unique K T _ _ _ _ d2 dm) as ty. cbn [subst_ty] in ty. injection ty as tB ta tb.
    exists B, a, b. split; [exact at_|]. split; [congruence|]. rewrite same2, hm'. congruence.
  - exfalso. (* c would have the type of a variable of Γ₀ *)
    pose proof (k_through _ _ _ _ _ acc2 c lt) as e. rewrite compose_at in e by (now rewrite (proj1 (image_scope D ls2 st2 iD r2))). rewrite vx in e. cbn [subst_tm] in e. rewrite nu_at in e by (now apply (kept_below D ls2 st2)).
    rewrite e in d2. inversion d2 as [? ? ? e'| |]; subst. apply (pure_lookup _ _ _ (clean _ _ _ _ _ _ acc2)) in e'. discriminate.
Qed.
Lemma level_bound : exists N, forall c, c < len D -> level D c <= N.
Proof.
  assert (all : forall n, exists N, forall c, c < n -> level D c <= N); [|apply all]. induction n as [|n [N IH]]; [exists 0; lia|]. exists (Nat.max N (level D n)). intros c lt. destruct (Nat.eq_dec c n) as [->|]; [lia|]. specialize (IH c). lia.
Qed.
Lemma same_solved ls1 st1 G1 k1 xs1 ls2 st2 G2 k2 xs2 (acc1 : accepted_run D ls1 st1 G1 k1 xs1) (acc2 : accepted_run D ls2 st2 G2 k2 xs2) c : c < len D -> solved D k1 c <-> solved D k2 c.
Proof.
  destruct level_bound as [N bound]. remember (N - level D c) as d eqn:ed. revert c ed. induction (lt_wf d) as [d _ IH]. intros c -> lt.
  assert (higher : forall m, m < len D -> level D m = S (level D c) -> solved D k1 m <-> solved D k2 m).
  { intros m lm e. apply (IH (N - level D m)); [|reflexivity|exact lm]. pose proof (bound m lm). lia. }
  split; intros h; pose proof h as (B & a & b & at_ & _).
  - apply (solved_step _ _ _ _ _ _ _ _ _ _ acc1 acc2 c B a b at_); [|exact h]. intros m lm e. now apply higher.
  - apply (solved_step _ _ _ _ _ _ _ _ _ _ acc2 acc1 c B a b at_); [|exact h]. intros m lm e. now apply higher.
Qed.

(* So each factors through the other, and what they leave is the same up to a renaming. *)
Definition renamed (k2 : Sub K) (xs1 : list nat) (j : nat) : nat := match sub_lookup k2 (nth j xs1 0) with var i => i | _ => 0 end.
Lemma left_at ls st G k xs (acc : accepted_run D ls st G k xs) y : In y xs -> y < len D /\ sub_lookup k y = var (index_in y xs) /\ index_in y xs < len G /\ nth (index_in y xs) xs 0 = y.
Proof.
  intros here. pose proof (ran _ _ _ _ _ _ acc) as r. apply (left_kept _ _ _ _ _ _ acc) in here as ky. pose proof (kept_below D ls st y r ky) as lt. split; [exact lt|]. split.
  - rewrite (through _ _ _ _ _ _ acc) by exact lt. rewrite (proj2 (run_solved D ls iD st r) y ky). cbn [subst_tm]. now apply nu_at.
  - destruct (In_nth _ _ 0 here) as [i [li <-]]. rewrite index_nth by (exact (left_nodup _ _ _ _ _ _ acc) || exact li). rewrite <- (left_len _ _ _ _ _ _ acc). now split.
Qed.
Lemma value_left ls st G k xs (acc : accepted_run D ls st G k xs) i s : i < len D -> sub_lookup k i = var s -> exists w, sub_lookup (image st) i = var w /\ In w xs /\ s = index_in w xs.
Proof.
  intros lt e. pose proof (ran _ _ _ _ _ _ acc) as r. rewrite (through _ _ _ _ _ _ acc) in e by exact lt. destruct (var_before _ _ _ e) as [w [ew e']]. exists w. split; [exact ew|].
  assert (kw : is_kept st w = true) by (apply (proj2 (proj2 (image_scope D ls st iD r)) i w lt); rewrite ew; now left). split; [now apply (left_kept _ _ _ _ _ _ acc)|].
  rewrite nu_at in e' by (now apply (kept_below D ls st)). now injection e'.
Qed.
Section Two.
Context ls1 st1 G1 k1 xs1 ls2 st2 G2 k2 xs2 (acc1 : accepted_run D ls1 st1 G1 k1 xs1) (acc2 : accepted_run D ls2 st2 G2 k2 xs2).
Lemma factors i : i < len D -> subst_tm (sub_lookup (image st1) i) k2 = sub_lookup k2 i.
Proof.
  apply (run_factors D ls1 k2 iD st1 (ran _ _ _ _ _ _ acc1)). intros c lt hc. apply (same_solved _ _ _ _ _ _ _ _ _ _ acc1 acc2 c lt). now apply (k_solved _ _ _ _ _ acc1).
Qed.
End Two.
Section Three.
Context ls1 st1 G1 k1 xs1 ls2 st2 G2 k2 xs2 (acc1 : accepted_run D ls1 st1 G1 k1 xs1) (acc2 : accepted_run D ls2 st2 G2 k2 xs2).
Local Notation f := (renamed k2 xs1).
Lemma partner j : j < len G1 -> let y := nth j xs1 0 in y < len D /\ sub_lookup k1 y = var j /\ sub_lookup k2 y = var (f j) /\ f j < len G2 /\ renamed k1 xs2 (f j) = j.
Proof.
  intros lt y. rewrite <- (left_len _ _ _ _ _ _ acc1) in lt. assert (here : In y xs1) by (now apply nth_In). destruct (left_at _ _ _ _ _ acc1 y here) as [yD [e1 _]]. unfold y in e1 at 2. rewrite index_nth in e1 by (exact (left_nodup _ _ _ _ _ _ acc1) || exact lt).
  split; [exact yD|]. split; [exact e1|]. pose proof (factors _ _ _ _ _ _ _ _ _ _ acc2 acc1 y yD) as e. rewrite e1 in e. destruct (var_before _ _ _ e) as [z [ez kz]].
  pose proof (ran _ _ _ _ _ _ acc2) as r2. assert (hz : In z xs2) by (apply (left_kept _ _ _ _ _ _ acc2), (proj2 (proj2 (image_scope D ls2 st2 iD r2)) y z yD); rewrite ez; now left).
  destruct (left_at _ _ _ _ _ acc2 z hz) as [zD [e2 [l2 n2]]]. assert (ey : sub_lookup k2 y = var (index_in z xs2)) by (rewrite (through _ _ _ _ _ _ acc2), ez by exact yD; cbn [subst_tm]; now apply nu_at).
  assert (fj : f j = index_in z xs2) by (unfold renamed; fold y; now rewrite ey). rewrite fj. split; [exact ey|]. split; [exact l2|]. unfold renamed. now rewrite n2, kz.
Qed.
Lemma carried i s : i < len D -> sub_lookup k1 i = var s -> sub_lookup k2 i = var (f s).
Proof.
  intros lt e. destruct (value_left _ _ _ _ _ acc1 i s lt e) as [w [ew [hw ->]]]. destruct (left_at _ _ _ _ _ acc1 w hw) as [_ [_ [l n]]]. destruct (partner _ l) as [_ [_ [e2 _]]]. rewrite n in e2.
  rewrite <- (factors _ _ _ _ _ _ _ _ _ _ acc1 acc2 i lt), ew. exact e2.
Qed.
Lemma entry j : j < len G1 -> exists A, lookup D (nth j xs1 0) = Some A /\ lookup G1 j = Some (subst_ty A k1) /\ lookup G2 (f j) = Some (subst_ty A k2).
Proof.
  intros lt. destruct (partner j lt) as [yD [e1 [e2 _]]]. destruct (lookup D (nth j xs1 0)) as [A|] eqn:e.
  - exists A. split; [reflexivity|]. pose proof (var_subst K T D _ _ (typed_k _ _ _ _ _ _ acc1) iD _ _ e) as d1. pose proof (var_subst K T D _ _ (typed_k _ _ _ _ _ _ acc2) iD _ _ e) as d2. rewrite e1 in d1. rewrite e2 in d2. inversion d1; inversion d2; subst. now split.
  - exfalso. clear -yD e. induction D as [|G IH B]; cbn [len lookup] in *; [lia|]. destruct (Nat.eqb_spec (nth j xs1 0) (len G)); [discriminate|]. apply IH; [lia|exact e].
Qed.
End Three.
Lemma plain_lookup (G : Ctx K) i : Old.lookup (plain_ctx G) i = option_map plain_ty (lookup G i).
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [plain_ctx Old.lookup lookup]. rewrite plain_len. now destruct (Nat.eqb i (len G)). Qed.
Lemma renames ls1 st1 G1 k1 xs1 ls2 st2 G2 k2 xs2 (acc1 : accepted_run D ls1 st1 G1 k1 xs1) (acc2 : accepted_run D ls2 st2 G2 k2 xs2) :
  PasteRigid.renaming (plain_ctx G1) (plain_ctx G2) (renamed k2 xs1) (renamed k1 xs2).
Proof.
  assert (le : forall l1 s1 H1 q1 ys1 l2 s2 H2 q2 ys2, accepted_run D l1 s1 H1 q1 ys1 -> accepted_run D l2 s2 H2 q2 ys2 -> len H1 <= len H2).
  { intros l1 s1 H1 q1 ys1 l2 s2 H2 q2 ys2 a1 a2. pose proof (NoDup_incl_length (l := map (renamed q2 ys1) (seq 0 (len H1))) (l' := seq 0 (len H2))) as h. rewrite length_map, !length_seq in h. apply h.
    - apply (NoDup_map_inv (renamed q1 ys2)). rewrite map_map. erewrite map_ext_in; [rewrite map_id; apply seq_NoDup|]. intros j hj. apply in_seq in hj. now apply (partner _ _ _ _ _ _ _ _ _ _ a1 a2 j).
    - intros x hx. apply in_map_iff in hx as [j [<- hj]]. apply in_seq in hj. apply in_seq. destruct (partner _ _ _ _ _ _ _ _ _ _ a1 a2 j) as [_ [_ [_ [l _]]]]; lia. }
  constructor; rewrite ?plain_len.
  - apply Nat.le_antisymm; eapply le; eassumption.
  - intros p lt. now apply (partner _ _ _ _ _ _ _ _ _ _ acc1 acc2 p).
  - intros p lt. now apply (partner _ _ _ _ _ _ _ _ _ _ acc1 acc2 p).
  - intros p s t [B e]. rewrite plain_lookup in e. destruct (lookup G1 p) as [A1|] eqn:e1; [|discriminate]. pose proof (lookup_below _ _ _ e1) as lt.
    destruct (entry _ _ _ _ _ _ _ _ _ _ acc1 acc2 p lt) as [A [eA [e1' e2]]]. rewrite e1 in e1'. injection e1' as ->. pose proof (pure_lookup _ _ _ (clean _ _ _ _ _ _ acc1) e1) as pA.
    injection e as e. destruct A as [|C a b|C a b|]; try discriminate. cbn [subst_ty plain_ty pure_ty] in e, pA. apply andb_true_iff in pA as [_ pA]. apply andb_true_iff in pA as [pa pb].
    injection e as _ ea eb. pose proof (lookup_scope _ _ _ iD eA) as sc. cbn [ty_in] in sc. apply andb_true_iff in sc as [_ sc]. apply andb_true_iff in sc as [sa sb].
    assert (one : forall t i, tm_in (len D) t = true -> pure_tm (subst_tm t k1) = true -> plain_tm (subst_tm t k1) = Old.var i -> subst_tm t k2 = var (renamed k2 xs1 i)).
    { intros t0 i st_ pt h. destruct (subst_tm t0 k1) as [i'|? ? ?|? ? ?] eqn:e0; try discriminate. injection h as ->. destruct (var_before _ _ _ e0) as [w [-> ew]]. cbn [tm_in] in st_. apply Nat.ltb_lt in st_. now apply (carried _ _ _ _ _ _ _ _ _ _ acc1 acc2). }
    exists (plain_ty (subst_ty C k2)). rewrite plain_lookup, e2. cbn [option_map subst_ty plain_ty]. now rewrite (one a s sa pa ea), (one b t sb pb eb).
Qed.
Lemma ctx_ext (G H : Ctx K) : len G = len H -> (forall i, i < len G -> lookup G i = lookup H i) -> G = H.
Proof.
  revert H. induction G as [|G IH A]; intros [|H B] l e; try discriminate; [reflexivity|]. cbn [len] in *. injection l as l. f_equal.
  - apply IH; [exact l|]. intros i lt. specialize (e i ltac:(lia)). now rewrite !lookup_down in e by lia.
  - specialize (e (len G) ltac:(lia)). rewrite lookup_top in e. rewrite l, lookup_top in e. now injection e.
Qed.
Theorem runs_unique ls1 st1 G1 k1 xs1 ls2 st2 G2 k2 xs2 (acc1 : accepted_run D ls1 st1 G1 k1 xs1) (acc2 : accepted_run D ls2 st2 G2 k2 xs2) :
  is_pasting G1 = true -> is_pasting G2 = true -> G1 = G2 /\ k1 = k2.
Proof.
  intros p1 p2. pose proof (renames _ _ _ _ _ _ _ _ _ _ acc1 acc2) as there. pose proof (renames _ _ _ _ _ _ _ _ _ _ acc2 acc1) as here.
  destruct (PasteRigid.pasting_rigid no_name (fun k => match k with end) _ _ _ _ p1 p2 there here) as [_ idf]. rewrite plain_len in idf.
  assert (ek : k1 = k2).
  { apply sub_ext; [now rewrite (k_len _ _ _ _ _ acc1), (k_len _ _ _ _ _ acc2)|]. rewrite (k_len _ _ _ _ _ acc1). intros i lt. rewrite <- (factors _ _ _ _ _ _ _ _ _ _ acc1 acc2 i lt), (through _ _ _ _ _ _ acc1) by exact lt.
    apply (proj1 (proj2 agree)). intros w hw. pose proof (ran _ _ _ _ _ _ acc1) as r1. apply (proj2 (proj2 (image_scope D ls1 st1 iD r1)) i w lt) in hw. rewrite nu_at by (now apply (kept_below D ls1 st1)). apply (left_kept _ _ _ _ _ _ acc1) in hw.
    destruct (left_at _ _ _ _ _ acc1 w hw) as [wD' [e1 [l _]]]. rewrite (carried _ _ _ _ _ _ _ _ _ _ acc1 acc2 w _ wD' e1). now rewrite idf. }
  split; [|exact ek]. apply ctx_ext; [pose proof (PasteRigid.same_len _ _ _ _ there) as l; now rewrite !plain_len in l|].
  intros j lt. destruct (entry _ _ _ _ _ _ _ _ _ _ acc1 acc2 j lt) as [A [_ [-> e2]]]. rewrite idf in e2 by exact lt. now rewrite e2, ek.
Qed.
End Accepted.

(* The accepted indexes of the first form *)
Lemma place_nth y (es : list (nat * Ty K)) : In y (map fst es) -> nth (place y es) (map fst es) 0 = y /\ place y es < length es.
Proof.
  induction es as [|[x A] es IH]; [intros []|]. cbn [map place fst length]. destruct (Nat.eqb_spec x y) as [->|ne]; [intros _; split; [reflexivity|lia]|]. intros [e|h]; [contradiction|]. destruct (IH h) as [a b]. split; [exact a|lia].
Qed.
Lemma accepted_index D ls A G0 A0 keep r : ok_ctx D -> coh_rows cell same plain_name (index D ls A G0 A0 keep) = Some r -> ok_all K T (premises r) ->
  exists st k xs, inhabited (accepted_run D ls st G0 k xs) /\ is_pasting G0 = true /\ A0 = subst_ty A k /\ keep = arguments (map var xs) /\ r = {| premises := [is_sub G0 k D]; arity := D; result := A |}.
Proof.
  intros wD found given_. destruct (pf_perm cell T _ _ _ _ _ _ _ (plain_facts_of cell T _ _ _ _ _ _ _ found)) as [xs' [ek' [_ [nd' _]]]].
  destruct (plain_facts_of cell T _ _ _ _ _ _ _ found) as [(G & k & l & ys & c & el & nd & below & xs & ek & l1 & l2 & inc & eA & er) _ [a1 [a2 a3]]].
  assert (xs' = xs) as -> by (rewrite <- (vars_arguments (K := K) xs), <- ek, ek'; symmetry; apply vars_arguments).
  destruct (contraction_parts cell _ _ _ _ _ c) as [st [r0 [_ [ec el']]]]. exists st, (compose k (reordering l keep)), xs. split; [|now repeat split].
  subst r. cbn [premises] in given_. inversion given_ as [|? ? one _]; subst. inversion one; subst. constructor.
  destruct (image_scope D ls st (ctx_scope K T D wD) r0) as [L [sc kin]].
  assert (eys : ys = map fst (kept st)). { rewrite <- (vars_arguments (K := K) ys), <- (vars_arguments (K := K) (map fst (kept st))), map_map. now f_equal. }
  assert (kin' : forall y, is_kept st y = true <-> In y (map fst (kept st))).
  { intros y. unfold is_kept. rewrite existsb_exists. split; [intros [e [i e']]; apply Nat.eqb_eq in e' as ->; now apply in_map|]. intros h. apply in_map_iff in h as [e [<- i]]. exists e. split; [exact i|apply Nat.eqb_refl]. }
  constructor; auto.
  - intros y. rewrite kin', <- eys. split; [apply inc|]. apply NoDup_length_incl; [exact nd|lia|exact inc].
  - intros i lt. set (new := arguments (map (fun i => var (place i (kept st))) (seq 0 (len D)))) in *. assert (Ln : sub_len new = len D) by (unfold new; now rewrite arguments_length, length_map, length_seq).
    rewrite (proj2 (proj2 assoc)) by (rewrite Ln; exact sc). rewrite compose_at by lia. apply (proj1 (proj2 agree)). intros w hw. apply (kin i w lt) in hw. pose proof (kept_below D ls st w r0 hw) as wD'. apply kin' in hw.
    rewrite names_at by exact wD'. rewrite compose_at by (rewrite Ln; exact wD'). unfold new. rewrite names_at by exact wD'. cbn [subst_tm].
    rewrite reordering_vars, <- (map_map (fun y => index_in y xs) (var (K := K))).
    destruct (place_nth w (kept st) hw) as [pn pl]. rewrite <- eys in pn. assert (ly : length ys = length (kept st)) by (rewrite eys; apply length_map). rewrite lookup_arguments by (rewrite length_map; lia). f_equal. rewrite (nth_indep _ 0 (index_in 0 xs)) by (rewrite length_map; lia). rewrite (map_nth (fun y => index_in y xs)). now rewrite pn.
Qed.
Theorem contraction_unique D A ls1 G1 A1 keep1 r1 ls2 G2 A2 keep2 r2 : ok_ctx D ->
  coh_rows cell same plain_name (index D ls1 A G1 A1 keep1) = Some r1 -> ok_all K T (premises r1) ->
  coh_rows cell same plain_name (index D ls2 A G2 A2 keep2) = Some r2 -> ok_all K T (premises r2) -> G1 = G2 /\ A1 = A2 /\ r1 = r2.
Proof.
  intros wD f1 g1 f2 g2.
  destruct (accepted_index _ _ _ _ _ _ _ wD f1 g1) as (s1 & k1 & xs1 & [acc1] & p1 & e1 & _ & er1). destruct (accepted_index _ _ _ _ _ _ _ wD f2 g2) as (s2 & k2 & xs2 & [acc2] & p2 & e2 & _ & er2).
  destruct (runs_unique D wD _ _ _ _ _ _ _ _ _ _ acc1 acc2 p1 p2) as [eG ek]. subst. now repeat split.
Qed.
End Order.
