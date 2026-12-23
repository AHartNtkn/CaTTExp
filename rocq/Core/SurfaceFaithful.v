(* Related words of T_≈ have one normal form (notes/drafts/surface-normal-form-converse.md §5–§6).

   Every clause of ≈ relates only terms that have the same value wherever both are at home
   ([clauses_sound]). Hence terms that are ≈ in T_≈ have one value in every environment
   that fits their context ([surface_sound]). In the generic environment a word over the
   variables of the context has its normal form as value ([word_value]). So words that are
   ≈ have one normal form ([surface_words]).

   Clause (i′) has the equality of V_∞ as a parameter, [same_value]. What is asked of it is
   [same_value_sound]: it relates terms over contexts of T, with the same value in every
   environment that fits. Core/FreeValue.v proves this for the equality of V_∞. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.ContractOrder Core.Collapse Core.Words Core.SortedWords Core.SurfaceTheory Core.SurfaceClauses Core.SortedForms.
From CaTTExp Require Surface.Words Surface.TwoSorts Surface.WordTerms Surface.NormalForm Surface.NormalFormSound.
From CaTTExp Require Import Surface.Values Core.SurfaceValue Core.SurfaceSound Core.SurfaceComposites Core.SurfaceWords Core.SurfaceLinear Core.SurfaceArrows Surface.RenameAtoms.
Import ListNotations.
Local Abbreviation goods := (Forall good).

Section Faithful.
Context {K : Type} (T : table K) (comparable : K -> Data K -> Data K -> Prop) (same_value : Ctx K -> Tm K -> Tm K -> Prop).
Context (rule : coh_name -> K) (rule_name : K -> option bool).
Hypothesis plain_is : rule_name (rule plain_name) = Some true.
Hypothesis via_is : rule_name (rule (via_name false)) = Some false.
Hypothesis rule_rows : forall k b D ms A d r, rule_name k = Some b -> term_rows K T k (d_ctx D ms (d_ty A d)) = Some r -> arity r = D /\ result r = A /\ is_arrow A.
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation tm_value := (tm_value rule_name). Local Abbreviation sub_value := (sub_value rule_name).
Local Abbreviation bind := (bind rule_name). Local Abbreviation generic_env := (generic_env rule_name). Local Abbreviation fits := (fits rule_name).
Local Abbreviation ty_home := (ty_home rule_name). Local Abbreviation tm_home := (tm_home rule_name). Local Abbreviation sub_home := (sub_home rule_name).
Local Abbreviation args_home := (args_home rule_name). Local Abbreviation head := (head rule_name).
Local Abbreviation full := (full rule_name). Local Abbreviation valof := (value_of rule_name). Local Abbreviation wordy := (wordy rule_name).
Local Abbreviation in_T G t A := (inhabited (ok_tm K T G t A)).
(* The values read a cell through the sphere of a disk, which is its sphere when each
   gap is the first or the last (Cells.v, sphere_at). A table whose sources have one
   input gives that (CellsTyped.v, typed_low); a middle gap of a wider table keeps the
   map's list of inputs, which the values do not read (open-issues.md, S127). *)
Hypothesis narrow : forall t, width K T t <= 1.
Section Low.
Context (P0 : Tm K -> Tm K -> Prop).
Lemma lookups_low (G : Ctx K) : Typing.ok_ctx K T G -> forall i (A : Ty K), Core.Syntax.lookup G i = Some A -> low_gaps A = true.
Proof. intros w i A h. apply (typed_low T narrow G A). exact (Subst.typed_type K T G (var i) A w (Typing.ok_var K T G i A h)). Qed.
Lemma sf_low G (A : Ty K) : sf_ty K T P0 comparable G A -> low_gaps A = true.
Proof.
  revert G. induction A as [|B IH t u g|B IH t u]; intros G d; [reflexivity| |inversion d; subst; cbn; eauto].
  assert (dB : sf_ty K T P0 comparable G B) by (inversion d; assumption). pose proof (IH G dB) as lB. cbn [low_gaps]. rewrite lB, andb_true_r.
  destruct g as [|[|g]]; [reflexivity|reflexivity|exfalso]. inversion d as [| | |? ? ? ? ? gB]; subst.
  destruct B as [|B0 t0 u0 g0|B0 t0 u0]; cbn [gap_ok] in gB; try discriminate.
  destruct B0; [apply Nat.leb_le in gB; pose proof (narrow t0); lia|..];
    apply Nat.eqb_eq in gB; subst g0; cbn [low_gaps] in lB; apply andb_true_iff in lB as [l _]; discriminate.
Qed.
Lemma sf_lookups G : sf_ctx K T P0 comparable G -> forall i (A : Ty K), Core.Syntax.lookup G i = Some A -> low_gaps A = true.
Proof. induction 1 as [|G B w IH d]; intros i A; cbn [Core.Syntax.lookup]; [discriminate|]. destruct (Nat.eqb i (len G)); [intros [= <-]; exact (sf_low G B d)|apply IH]. Qed.
End Low.
Lemma flat_lookups (G : Ctx K) : forall i (A : Ty K), Core.Syntax.lookup (flat_ctx G) i = Some A -> low_gaps A = true.
Proof.
  assert (fl : forall A : Ty K, low_gaps (flat_ty A) = true) by (induction A as [|B IH t u|B IH t u]; cbn [flat_ty low_gaps]; auto).
  induction G as [|G IH B]; cbn [flat_ctx lookup]; [discriminate|]. intros i A. destruct (Nat.eqb i (len (flat_ctx G))); [intros [= <-]; apply fl|apply IH].
Qed.
Hypothesis same_value_sound : forall G A B l r, same_value G l r -> in_T G l A -> in_T G r B -> inhabited (ok_ctx K T G) /\ forall e, fits G e -> valof e (A, l) = valof e (B, r).

Lemma head_subst t b D A q s : head t = Some (b, D, A, q) -> head (subst_tm t s) = Some (b, D, A, compose q s).
Proof.
  destruct t as [i|D' A' q'|k ix q']; cbn; [discriminate|now intros [= <- <- <- <-]|]. destruct (rule_name k); [|discriminate].
  destruct ix as [|E ms d|B d|v d|v d]; try discriminate; destruct d as [|E' ms' d|B d|v d|v d]; try discriminate. now intros [= <- <- <- <-].
Qed.
Lemma flat_home (A : Ty K) r : ty_home (flat_ty A) r <-> ty_home A r.
Proof.
  induction A as [|B IH t u|B IH t u]; cbn [flat_ty]; [reflexivity|..]; rewrite (home_ends rule_name _ t u r _ (or_introl (ex_intro _ _ eq_refl))).
  - rewrite (home_ends rule_name B t u r _ (or_introl (ex_intro _ _ eq_refl))), flat_value. tauto.
  - rewrite (home_ends rule_name B t u r _ (or_intror eq_refl)), flat_value. tauto.
Qed.

(* ** Clauses (i) and (i′)

   Two terms with one value in every environment that fits G have one value at every
   arguments, once both are at home. *)
Definition rigid (t : Tm K) : Prop := (exists i, t = var i) \/ (exists h, head t = Some h).
Lemma rigid_wordy t : wordy t -> rigid t.
Proof.
  intros w. destruct t as [i|D A s|k ix s]; [left; eauto|right; eexists; reflexivity|]. right. cbn in w |- *. destruct (rule_name k); [|easy].
  destruct ix as [|E ms d|B d|v d|v d]; try easy; destruct d as [|E' ms' d|B d|v d|v d]; try easy. eexists. reflexivity.
Qed.
Lemma instance_sound G A B t u s r p : (forall e, fits G e -> full e (A, t) /\ full e (B, u) /\ valof e (A, t) = valof e (B, u)) -> rigid t -> rigid u -> sub_len s = len G -> goods r ->
  tm_home (subst_tm t s) r p -> tm_home (subst_tm u s) r p -> tm_value (subst_tm t s) r p = tm_value (subst_tm u s) r p.
Proof.
  intros all rt ru size g ht hu. set (e := bind G (sub_value s r)). assert (f : fits G e) by now apply sub_fits. destruct (all e f) as ((hA & ft) & (hB & fu) & eq). cbn [fst snd] in *.
  unfold value_of in eq. cbn [fst snd] in eq. injection eq as eT eV.
  assert (at_head : forall t A, tm_home t e (ty_value A e) -> (exists h, head t = Some h) -> tm_home (subst_tm t s) r p -> p = ty_value A e).
  { intros t0 A0 h0 [[[[b D] C] q] h] h1. pose proof (subst_head rule_name G s r size t0 b D C q _ h h0) as [e1 _]. apply (home_head rule_name _ _ _ _ _ _ _ h) in h0. apply (home_head rule_name _ _ _ _ _ _ _ (head_subst _ _ _ _ _ s h)) in h1.
    destruct h0 as (_ & _ & _ & _ & <-), h1 as (_ & _ & _ & _ & <-). now rewrite e1. }
  assert (goal : p = ty_value A e -> tm_value (subst_tm t s) r p = tm_value (subst_tm u s) r p).
  { intros ->. rewrite (proj1 (proj1 (proj2 (subst_value rule_name G s r size)) t _ ft)). rewrite eT in *. now rewrite (proj1 (proj1 (proj2 (subst_value rule_name G s r size)) u _ fu)). }
  destruct rt as [[i ->]|rt]; [|apply goal; now apply (at_head t)]. destruct ru as [[j ->]|ru]; [|apply goal; rewrite eT; now apply (at_head u)].
  destruct (all _ (generic_fits rule_name G)) as ((_ & (c & ec & fc)) & (_ & (d & ed & fd)) & eq0). assert (eV0 : tm_value (var i) (generic_env G) (ty_value A (generic_env G)) = tm_value (var j) (generic_env G) (ty_value B (generic_env G))) by exact (f_equal snd eq0). cbn [fst snd] in *.
  rewrite (proj1 (var_value rule_name i _ c _ ec fc)), (proj1 (var_value rule_name j _ d _ ed fd)) in eV0. apply generic_entry in ec, ed. rewrite ec, ed in eV0. apply leaf_inj in eV0. injection eV0 as -> _. reflexivity.
Qed.

(* ** Clause (ii): an identity has the filler of its sphere as value *)
Lemma unit_fill u (c : @Words.cell K) r p : low_gaps (fst c) = true -> goods r -> tm_home (snd (unit_ rule u c)) r p -> tm_value (snd (unit_ rule u c)) r p = fill p.
Proof.
  intros lc g h. destruct (unit_home rule rule_name plain_is u c r (p, tm_value (snd (unit_ rule u c)) r p) lc g h eq_refl) as (x & _ & e). unfold unit in e. injection e as e1 e2. cbn [fst snd] in *. rewrite e2, e1.
  unfold fill. now rewrite ends_snoc, (proj2 (same_value_iff _ _) eq_refl).
Qed.
Lemma trivial_is b (A : Ty K) l s : trivial K rule b A l s = snd (unit_ rule b (subst_ty A s, subst_tm l s)).
Proof. destruct b; cbn [trivial unit_]; [apply one_subst|reflexivity]. Qed.
(* A term of the coherence rule whose ends have one value is the filler *)
Lemma coherence_fill t b0 b D A l r s e p : head t = Some (b0, D, between K b A l r, s) -> goods e -> tm_home t e p ->
  (forall e, fits D e -> tm_value l e (ty_value A e) = tm_value r e (ty_value A e)) -> tm_value t e p = fill p.
Proof.
  intros h g home same. rewrite (value_head rule_name _ _ _ _ _ _ _ h). unfold head_value. destruct b0; [|reflexivity]. apply (home_head rule_name _ _ _ _ _ _ _ h) in home as (_ & _ & _ & _ & ->). rewrite fit_pair.
  unfold coherence_value. assert (a : agree (ty_value (between K b A l r) (generic_env D)) = true); [|now rewrite a].
  destruct b; cbn [between]; rewrite ?value_arr, ?value_eqv, agree_snoc; apply same_value_iff, same, generic_fits.
Qed.

(* ** Clause (i) for unbiased composites *)
Lemma bind_ids D r : fits D r -> bind D (sub_value (ids (len D)) r) = r.
Proof.
  assert (e : forall n, ids n = vars (K := K) (seq 0 n)) by (induction n as [|n IH]; [reflexivity|]; now rewrite seq_S, vars_snoc, <- IH).
  intros f. rewrite e. apply (bind_vars rule_name D _ r r f); [apply length_seq|]. intros i lt. now rewrite seq_nth.
Qed.
Lemma over_head D A t : over K rule D A t -> head t = Some (true, D, A, ids (len D)).
Proof. intros [->|(G0 & A0 & keep & ->)]; cbn; [reflexivity|now rewrite plain_is]. Qed.

(* ** All clauses *)
Section Level.
Context (P : Tm K -> Tm K -> Prop) (sound : clause_sound rule_name P).
Lemma typed_full G A t e : sf_ctx K T P comparable G -> sf_tm K T P comparable G t A -> fits G e -> full e (A, t).
Proof. intros w d f. exact (typed_home T rule_name rule_rows P comparable sound G t A e w d f). Qed.
Lemma ends_agree D A l r : ok_ctx K T D -> approx K T P comparable D A l r -> forall e, fits D e -> tm_value l e (ty_value A e) = tm_value r e (ty_value A e).
Proof. intros w a e f. apply (approx_sound T rule_name rule_rows P comparable sound D A l r e); auto. now apply T_ctx. Qed.
Theorem clauses_sound : clause_sound rule_name (clauses K T same_value rule (context_with K T comparable P) (typed_with K T comparable P) (approx K T P comparable)).
Proof.
  intros t u e p c g ht hu. destruct c as [G c d s [wG] eq size|D A l r s [d] rel size|G A B l r s pG pl pr [dl] [dr] same size|G c d s [wG] eq size|D A h s lin [wD] o [dt] [dw] [dw'] size|b D A l r G0 A0 keep s k [wD] [dk] rel size|b D ls A l r G0 P0 B l0 r0 p0 q s k [wD] [dk] rel _ size].
  - (* words of arrows *)
    pose proof (out_equal rule G _ _ _ eq) as eq'. rewrite !out_in in eq'. destruct (word_eq_ends rule _ _ _ _ eq') as [[wc (c' & ec & c1 & e1 & [d1])] [wd (d' & ed & d2 & e2 & [d3])]].
    assert (fulls : forall e, fits G e -> forall x, (exists c, x = out_cell c /\ exists c0, c = in_cell c0 /\ typed_with K T comparable P G (snd c0) (fst c0)) -> full e x).
    { intros e' f x (y & -> & c0 & -> & [d0]). rewrite out_in. destruct (typed_full G _ _ e' wG d0 f) as [a b]. split; cbn [fst snd] in *; [now apply flat_home|now rewrite flat_value]. }
    apply (instance_sound G (flat_ty (fst c)) (flat_ty (fst d)) (snd c) (snd d) s e p); auto.
    + intros e' f. split; [|split].
      * apply (fulls e' f). now apply (word_eq_ends rule _ _ _ _ eq').
      * apply (fulls e' f). now apply (word_eq_ends rule _ _ _ _ eq').
      * apply (word_eq_value rule rule_name T plain_is rows plain name_refl (flat_ctx G) _ e' _ _ (flat_lookups G) (fits_good rule_name _ _ f) (fulls e' f) eq').
    + apply rigid_wordy. exact (word_wordy rule rule_name T plain_is rows plain name_refl _ _ (flat_lookups G) wc).
    + apply rigid_wordy. exact (word_wordy rule rule_name T plain_is rows plain name_refl _ _ (flat_lookups G) wd).
  - (* a coherence u → v, over a context without ≡ *)
    assert (w : ok_ctx K T D) by now inversion d. rewrite one_subst in hu |- *. pose proof (unit_fill true (subst_ty A s, subst_tm l s) e p ltac:(pose proof (typed_low T narrow D _ (Subst.typed_type K T D _ _ w d)) as lw; cbn [low_gaps fst] in lw |- *; rewrite low_subst; exact (proj2 (proj1 (andb_true_iff _ _) lw))) g hu) as v. cbn [unit_] in v. rewrite v.
    exact (coherence_fill (coh D (arr A l r) s) true true D A l r s e p eq_refl g ht (ends_agree D A l r w rel)).
  - (* pure terms *)
    destruct (same_value_sound G A B l r same (inhabits dl) (inhabits dr)) as [[w] val]. pose proof (T_ctx K T P comparable G w) as w'.
    apply (instance_sound G A B l r s e p); auto.
    + intros e' f. split; [|split; [|now apply val]]; apply (typed_full G); auto; now apply T_tm.
    + destruct l; [left; eauto|right; eexists; reflexivity|discriminate].
    + destruct r; [left; eauto|right; eexists; reflexivity|discriminate].
  - (* words of both sorts *)
    destruct (word_eq_ends rule _ _ _ _ eq) as [[wc [dc]] [wd [dd]]]. destruct c as [A c], d as [B d]. cbn [fst snd] in *.
    apply (instance_sound G A B c d s e p); auto.
    + intros e' f. split; [now apply (typed_full G)|]. split; [now apply (typed_full G)|].
      apply (word_eq_value rule rule_name T plain_is rows plain name_refl G _ e' _ _ (sf_lookups P G wG) (fits_good rule_name _ _ f)) with (2 := eq). intros [A' c'] [d']. now apply (typed_full G).
    + apply rigid_wordy. exact (word_wordy rule rule_name T plain_is rows plain name_refl _ _ (sf_lookups P G wG) wc).
    + apply rigid_wordy. exact (word_wordy rule rule_name T plain_is rows plain name_refl _ _ (sf_lookups P G wG) wd).
  - (* an unbiased composite over a linear pasting context *)
    pose proof (T_ctx K T P comparable D wD) as cD. pose proof (over_head D A h o) as hh. pose proof (tree_wordy rule rule_name T plain_is rows plain name_refl D _ (proj2 (proj1 (andb_true_iff _ _) lin))) as ww.
    apply (instance_sound D A A h (snd (tree_word K rule D (tree_of (dims D)))) s e p); auto.
    + intros e' f. pose proof (typed_full D A h e' cD (T_tm K T P comparable D h A dt) f) as ft. pose proof (typed_full D A _ e' cD dw' f) as fw. split; [exact ft|]. split; [exact fw|]. unfold value_of. cbn [fst snd]. f_equal.
      apply (linear_value rule rule_name T plain_is rows plain name_refl D A h (ids (len D)) lin); auto.
      * exact (typed_ctx T rule_name rule_rows P comparable sound D cD).
      * intros r fr. split; [exact (typed_full D _ _ r cD dw fr)|]. exact (proj2 (typed_full D A _ r cD dw' fr)).
      * intros r fr. now apply bind_ids.
    + right. eauto.
    + now apply rigid_wordy.
  - (* the coherence rule, first form *)
    rewrite trivial_is in hu |- *. rewrite (unit_fill b (subst_ty A s, subst_tm l s) e p ltac:(cbn [fst]; rewrite low_subst; pose proof (typed_low T narrow D _ (Subst.typed_type K T D _ _ wD dk)) as lw; destruct b; cbn [between low_gaps] in lw; [exact (proj2 (proj1 (andb_true_iff _ _) lw))|exact lw]) g hu). apply (coherence_fill _ true b D A l r s e p); auto; [subst k; cbn; now rewrite plain_is|now apply ends_agree].
  - (* and second form *)
    rewrite trivial_is in hu |- *. rewrite (unit_fill b (subst_ty A s, subst_tm l s) e p ltac:(cbn [fst]; rewrite low_subst; pose proof (typed_low T narrow D _ (Subst.typed_type K T D _ _ wD dk)) as lw; destruct b; cbn [between low_gaps] in lw; [exact (proj2 (proj1 (andb_true_iff _ _) lw))|exact lw]) g hu). apply (coherence_fill _ false b D A l r s e p); auto; [subst k; cbn; now rewrite via_is|now apply ends_agree].
Qed.
End Level.
Local Abbreviation level := (level K T comparable same_value rule).
Theorem level_sound n : clause_sound rule_name (level n).
Proof. induction n as [|n IH]; [intros t u r p []|exact (clauses_sound (level n) IH)]. Qed.
(* Terms that are ≈ have one value in every environment that fits their context *)
Local Abbreviation surface := (surface K T comparable same_value rule).
Lemma surface_clauses : clause_sound rule_name surface.
Proof. intros t u r p [n c]. exact (level_sound n t u r p c). Qed.
Theorem surface_sound G A t u e : sf_ctx K T surface comparable G -> approx K T surface comparable G A t u -> fits G e -> tm_value t e (ty_value A e) = tm_value u e (ty_value A e).
Proof. intros w a f. exact (approx_sound T rule_name rule_rows surface comparable surface_clauses G A t u e w a f). Qed.

(* ** Words over the variables of a context *)
Section Over.
Context (G : Ctx K).
Local Abbreviation adim := (WordTerms.adim (SortedForms.at_ rule T G)).
Local Abbreviation nf := (NormalForm.nf adim).
Local Abbreviation composites := (NormalFormSound.composites adim).
Local Abbreviation has := (has rule_name).
Definition generic_of (x : variable_of G) : atom := generic (proj1_sig x) (dim (entry_of G (proj1_sig x))).
Lemma generic_of_injective x y : generic_of x = generic_of y -> x = y.
Proof. destruct x as [i a], y as [j b]. unfold generic_of. cbn. intros [= -> _]. f_equal. apply Eqdep_dec.UIP_dec, bool_dec. Qed.
Lemma generic_of_dim x : SurfaceValue.adim (generic_of x) = adim x.
Proof. unfold generic_of, WordTerms.adim. symmetry. apply (plain_cdim rule T). Qed.
Lemma composable_of (v w : TwoSorts.word (Atom := variable_of G)) : composites (TwoSorts.erase (TwoSorts.WComp v w)) ->
  SortedWords.composable (pred (Nat.min (Words.cdim (term_of rule G v)) (Words.cdim (term_of rule G w)))) (term_of rule G v) (term_of rule G w).
Proof.
  cbn [TwoSorts.erase NormalFormSound.composites]. intros (cv & cw & pv & pw). rewrite <- (term_dim rule T rows plain name_refl G v cv) in pv. rewrite <- (term_dim rule T rows plain name_refl G w cw) in pw. unfold SortedWords.composable. lia.
Qed.
(* The words over a context of low gaps are of low gaps (SortedWords.v, word_low) *)
Lemma term_low (lG : forall i (A : Ty K), Core.Syntax.lookup G i = Some A -> low_gaps A = true) (w : TwoSorts.word (Atom := variable_of G)) : low_gaps (fst (term_of rule G w)) = true.
Proof.
  induction w as [x|w IH|w IH|a IHa b IHb|w IH]; cbn [term_of].
  - destruct x as [i lt]. unfold typed_var, entry_of. cbn [fst proj1_sig]. destruct (Core.Syntax.lookup G i) eqn:e; [exact (lG i _ e)|reflexivity].
  - exact (unit_low rule true _ IH).
  - exact (unit_low rule false _ IH).
  - apply last_low, join_last.
  - now rewrite bar_low.
Qed.
Lemma term_wordy (lG : forall i (A : Ty K), Core.Syntax.lookup G i = Some A -> low_gaps A = true) (w : TwoSorts.word (Atom := variable_of G)) : composites (TwoSorts.erase w) -> wordy (snd (term_of rule G w)).
Proof.
  induction w as [x|w IH|w IH|a IHa b IHb|w IH]; intros cp.
  - exact I.
  - apply (unit_wordy rule rule_name plain_is true _ (term_low lG w)). now apply IH.
  - apply (unit_wordy rule rule_name plain_is false _ (term_low lG w)). now apply IH.
  - pose proof (composable_of a b cp) as on. cbn [term_of]. apply (joins_wordy rule rule_name T plain_is rows plain name_refl _ _ _ on). destruct cp as (ca & cb & _). now split; [apply IHa|apply IHb].
  - apply (bar_wordy rule rule_name plain_is _ (term_low lG w)). now apply IH.
Qed.
(* In the generic environment, a word has its normal form as value *)
Theorem word_value (lG : forall i (A : Ty K), Core.Syntax.lookup G i = Some A -> low_gaps A = true) (w : TwoSorts.word (Atom := variable_of G)) z : composites (TwoSorts.erase w) -> has (generic_env G) (term_of rule G w) z -> snd z = map_value generic_of (nf (TwoSorts.erase w)).
Proof.
  pose proof (fits_good rule_name _ _ (generic_fits rule_name G)) as g. revert z. induction w as [x|w IH|w IH|a IHa b IHb|w IH]; intros z cp h.
  - destruct h as ((c & e & fc) & v & d & _). cbn [term_of typed_var snd] in v. destruct (var_value rule_name _ _ _ _ e fc) as [v' _]. rewrite v, v'. rewrite (generic_entry rule_name G _ _ e). cbn [TwoSorts.erase NormalForm.nf].
    rewrite (map_leaf generic_of adim SurfaceValue.adim x (generic_of_dim x)). assert (dc : Values.cdim c = dim (entry_of G (proj1_sig x))) by (unfold Values.cdim in *; rewrite fc; exact d). rewrite dc. reflexivity.
  - destruct (unit_has rule rule_name plain_is true _ _ _ (term_low lG w) g h) as (y & hy & ->). cbn. f_equal. now apply IH.
  - destruct (unit_has rule rule_name plain_is false _ _ _ (term_low lG w) g h) as (y & hy & ->). cbn. f_equal. now apply IH.
  - pose proof (composable_of a b cp) as on. cbn [term_of] in h. destruct (joins rule rule_name T plain_is rows plain name_refl _ _ _ _ _ g on h) as (x & y & hx & hy & _ & ->). destruct cp as (ca & cb & _).
    rewrite join_top by exact (on_values rule_name _ _ _ _ _ _ hx hy on). cbn [TwoSorts.erase NormalForm.nf]. rewrite map_cmp. f_equal; [now apply IHa|now apply IHb].
  - apply (bar_has rule rule_name plain_is _ _ _ (term_low lG w) g) in h. now apply IH.
Qed.
(* Typed words that are ≈ have one normal form *)
Local Abbreviation typed_word w := (inhabited (sf_tm K T surface comparable G (snd (term_of rule G w)) (fst (term_of rule G w)))).
Theorem surface_words (v w : TwoSorts.word (Atom := variable_of G)) A : inhabited (sf_ctx K T surface comparable G) -> composites (TwoSorts.erase v) -> composites (TwoSorts.erase w) -> typed_word v -> typed_word w ->
  approx K T surface comparable G A (snd (term_of rule G v)) (snd (term_of rule G w)) -> nf (TwoSorts.erase v) = nf (TwoSorts.erase w).
Proof.
  intros [cG] cv cw [dv] [dw] a. pose proof (sf_lookups surface G cG) as lG. pose proof (generic_fits rule_name G) as f. pose proof (fits_good rule_name _ _ f) as g. pose proof (surface_sound G A _ _ _ cG a f) as e.
  assert (ends : inhabited (sf_tm K T surface comparable G (snd (term_of rule G v)) A) /\ inhabited (sf_tm K T surface comparable G (snd (term_of rule G w)) A)).
  { revert a. generalize (snd (term_of rule G v)) as t. generalize (snd (term_of rule G w)) as u. clear. intros u t a. induction a as [t d|t u v d one rest IH]; [now split|]. split; [exact d|apply IH]. }
  destruct ends as [[av] [aw]]. pose proof (fun t B d => typed_full surface surface_clauses G B t (generic_env G) cG d f) as homes.
  pose proof (homes _ _ dv) as hv. pose proof (homes _ _ dw) as hw. destruct (homes _ _ av) as [_ hv']. destruct (homes _ _ aw) as [_ hw'].
  apply (map_injective generic_of generic_of_injective). rewrite <- (word_value lG v _ cv (full_has rule_name _ (term_of rule G v) g hv)), <- (word_value lG w _ cw (full_has rule_name _ (term_of rule G w) g hw)). unfold value_of. cbn [snd fst] in *.
  assert (ev : ty_value A (generic_env G) = ty_value (fst (term_of rule G v)) (generic_env G)) by exact (wordy_one rule_name _ _ _ _ (term_wordy lG v cv) hv' (proj2 hv)).
  assert (ew : ty_value A (generic_env G) = ty_value (fst (term_of rule G w)) (generic_env G)) by exact (wordy_one rule_name _ _ _ _ (term_wordy lG w cw) hw' (proj2 hw)).
  rewrite <- ev, <- ew. exact e.
Qed.
End Over.
End Faithful.
