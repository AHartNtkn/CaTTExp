(* Comparing normal forms decides ≈ for words, over the kernel's one table with definitions.

   Words of arrows and cells of type ≡ over the variables of a context G of T_≈ that are
   typed in T_≈ and related by ≈ have one normal form ([kernel_surface_words]). For words
   that are typed in the sense of Surface/TwoSorts.v the converse is [kernel_read_equal],
   so for them ≈ is equality of normal forms ([kernel_words_iff]), also for words over a chosen
   set of variables, so that a cell whose type is not sorted, such as one in a middle gap, can be left
   out ([kernel_words_chosen]). These assume that [same_value] in
   clause (i′) respects values. The equality of V_∞ does ([free_respects]), so with it nothing is
   assumed of clause (i′) ([kernel_words_free]). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Core.Subst Surface.NormalForm Surface.NormalFormSound Surface.WordTerms Surface.TwoSorts Surface.RenameAtoms.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractDeep Core.ContractOrder Core.PlanarTree Core.Definitions Core.Words Core.SortedWords Core.SortedTyped Core.SortedForms Core.SurfaceTheory Core.SurfaceClauses Core.SortedSurface Core.Kernel Core.KernelContraction Core.KernelComposites.
From CaTTExp Require Import Surface.Values Core.SurfaceValue Core.SurfaceFaithful Core.FreeValue.
Import ListNotations.
Section Faithful.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation K := (Kernel.head N).
Context (defs : @definitions K) (apart : separate (kernel eq_name eq_sound) defs).
Local Abbreviation T := (with_definitions (kernel eq_name eq_sound) defs).
Local Abbreviation rule := (@Kernel.rule N).
(* The two names of the coherence rule *)
Definition rule_name (k : K) : option bool := match k with Kernel.rule plain_name => Some true | Kernel.rule (via_name false) => Some false | _ => None end.
Lemma star_rejected G : accept eq_name G star = false.
Proof. unfold accept, Generic.tree_accept, PlanarRule.globular_half_with, globular_accept. cbn. now rewrite !andb_false_r. Qed.
Lemma rule_rows k b D ms A d r : rule_name k = Some b -> term_rows K T k (d_ctx D ms (d_ty A d)) = Some r -> arity r = D /\ result r = A /\ is_arrow A.
Proof.
  destruct k as [c| | | | | | | | |]; try discriminate. intros named. cbn [term_rows with_definitions]. destruct (rule_has_row eq_name eq_sound c) as [iy [r' found]]. rewrite (proj1 apart _ _ _ found). clear iy r' found. cbn [term_rows kernel kernel_rows].
  destruct c as [|[|]| |]; try discriminate; cbn [coh_rows_with].
  - destruct ms; [|discriminate]. destruct d as [|G0 ms0 d| | |]; try discriminate. destruct ms0; [|discriminate]. destruct d as [| |A0 d| |]; try discriminate. destruct d as [| | | |keep d]; try discriminate. destruct d; [|discriminate..].
    destruct (full_contraction _ D) as [[[G k] l]|]; [|discriminate]. destruct (_ && _) eqn:test; [|discriminate]. intros [= <-]. cbn. repeat split.
    apply andb_true_iff in test as [_ test]. apply andb_true_iff in test as [_ test]. apply andb_true_iff in test as [same test]. repeat (apply andb_true_iff in test as [_ test]).
    destruct A; [|exact I..]. apply (proj1 (eqb_sound K (same_name K T) (same_name_sound K T))) in same. cbn in same. subst A0. now rewrite star_rejected in test.
  - destruct d as [|G0 ms0 d| | |]; try discriminate. destruct ms0; [|discriminate]. destruct d as [|P ms1 d| | |]; try discriminate. destruct ms1; [|discriminate]. destruct d as [| |B d| |]; try discriminate. destruct d as [| | |b0 d|]; try discriminate.
    destruct d as [| | | |r0 d]; try discriminate. destruct d; [|discriminate..]. destruct (contraction rule (marked ms) D) as [[[G k] l]|]; [|discriminate]. destruct (_ && _) eqn:test; [|discriminate]. intros [= <-]. cbn. repeat split.
    apply andb_true_iff in test as [_ test]. apply andb_true_iff in test as [_ test]. apply andb_true_iff in test as [test _]. destruct A; [|exact I..]. discriminate.
Qed.
Context (comparable : K -> Data K -> Data K -> Prop) (same_value : Ctx K -> Tm K -> Tm K -> Prop).
Local Abbreviation surface := (surface K T comparable same_value rule).
(* What is asked of the equality of V_∞ in clause (i′) *)
Definition respects_values : Prop := forall G A B l r, same_value G l r -> inhabited (ok_tm K T G l A) -> inhabited (ok_tm K T G r B) ->
  inhabited (ok_ctx K T G) /\ forall e, fits rule_name G e -> SurfaceWords.value_of rule_name e (A, l) = SurfaceWords.value_of rule_name e (B, r).
Hypothesis values : respects_values.
Context (G : Ctx K) (G_ok : inhabited (sf_ctx K T surface comparable G)).
Theorem kernel_surface_sound A t u e : approx K T surface comparable G A t u -> fits rule_name G e -> tm_value rule_name t e (ty_value rule_name A e) = tm_value rule_name u e (ty_value rule_name A e).
Proof.
  destruct G_ok as [w]. exact (surface_sound T comparable same_value rule rule_name eq_refl eq_refl rule_rows (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_) values G A t u e w).
Qed.
Local Abbreviation at_ := (typed_var G). Local Abbreviation adim := (SortedSurface.adim at_). Local Abbreviation read := (SortedSurface.read rule at_). Local Abbreviation nf := (NormalForm.nf adim).
Local Abbreviation typed_cell := (typed_cell T surface comparable G).
Theorem kernel_surface_words (v w : TwoSorts.word (Atom := variable_of G)) A : NormalFormSound.composites adim (TwoSorts.erase v) -> NormalFormSound.composites adim (TwoSorts.erase w) ->
  typed_cell (read v) -> typed_cell (read w) -> approx K T surface comparable G A (snd (read v)) (snd (read w)) -> nf (TwoSorts.erase v) = nf (TwoSorts.erase w).
Proof.
  assert (d : forall x, WordTerms.adim (SortedForms.at_ rule T G) x = adim x) by (intros x; exact (plain_cdim rule T (typed_var G x))).
  assert (c : forall e, NormalFormSound.composites adim e -> NormalFormSound.composites (WordTerms.adim (SortedForms.at_ rule T G)) e).
  { assert (ed : forall e, NormalForm.edim (WordTerms.adim (SortedForms.at_ rule T G)) e = NormalForm.edim adim e) by (induction e; cbn; congruence || apply d). induction e as [x|e IH|a IHa b IHb]; cbn [NormalFormSound.composites]; auto. intros (ca & cb & pa & pb). rewrite <- ed in pa, pb. auto. }
  intros cv cw [_ tv] [_ tw] a. rewrite <- !(nf_same _ _ _ d).
  exact (surface_words T comparable same_value rule rule_name eq_refl eq_refl rule_rows (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_) values G v w A G_ok (c _ cv) (c _ cw) tv tw a).
Qed.

(* ** Words over a chosen set of variables.
   The atoms are variables picked from G, so the hypotheses on atoms below need not hold at
   every variable of G: a cell in a middle gap, whose type is not of the last gap and so not
   [sorted], can be left out. *)
Section Chosen.
Context {Atom : Type} (pick : Atom -> variable_of G) (pick_inj : forall x y, pick x = pick y -> x = y).
Context (comparable_refl' : forall k ix, comparable k ix ix) (comparable_sym' : forall k ix iy, comparable k ix iy -> comparable k iy ix).
Local Abbreviation at_c := (fun x : Atom => at_ (pick x)). Local Abbreviation adim_c := (SortedSurface.adim at_c).
Local Abbreviation read_c := (SortedSurface.read rule at_c). Local Abbreviation nf_c := (NormalForm.nf adim_c).
Fixpoint wmap (w : TwoSorts.word (Atom := Atom)) : TwoSorts.word (Atom := variable_of G) := match w with
  | TwoSorts.WLeaf x => TwoSorts.WLeaf (pick x) | TwoSorts.WOne e => TwoSorts.WOne (wmap e) | TwoSorts.WRefl e => TwoSorts.WRefl (wmap e)
  | TwoSorts.WComp a b => TwoSorts.WComp (wmap a) (wmap b) | TwoSorts.WBar e => TwoSorts.WBar (wmap e) end.
Fixpoint emap (e : @NormalForm.expr Atom) : @NormalForm.expr (variable_of G) := match e with
  | NormalForm.Leaf x => NormalForm.Leaf (pick x) | NormalForm.One e => NormalForm.One (emap e) | NormalForm.Comp a b => NormalForm.Comp (emap a) (emap b) end.
Lemma read_wmap w : read (wmap w) = read_c w.
Proof. induction w as [x|e IH|e IH|a IHa b IHb|e IH]; cbn [wmap SortedSurface.read]; first [reflexivity|congruence]. Qed.
Lemma erase_wmap w : TwoSorts.erase (wmap w) = emap (TwoSorts.erase w).
Proof. induction w; cbn [wmap TwoSorts.erase emap]; first [reflexivity|congruence]. Qed.
Lemma edim_emap e : NormalForm.edim adim (emap e) = NormalForm.edim adim_c e.
Proof. induction e; cbn [emap NormalForm.edim]; first [reflexivity|congruence]. Qed.
Lemma composites_emap e : NormalFormSound.composites adim_c e -> NormalFormSound.composites adim (emap e).
Proof. induction e as [x|e IH|a IHa b IHb]; cbn [emap NormalFormSound.composites]; auto. rewrite !edim_emap. intros (ca & cb & pa & pb). auto. Qed.
Lemma nf_emap e : nf (emap e) = RenameAtoms.map_value pick (nf_c e).
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn [emap NormalForm.nf].
  - symmetry. now apply RenameAtoms.map_leaf.
  - now rewrite IH.
  - rewrite RenameAtoms.map_cmp. congruence.
Qed.
Context (asort : Atom -> nat) (aface : bool -> Atom -> TwoSorts.word (Atom := Atom)).
Local Abbreviation eface_c := (TwoSorts.eface aface).
Hypothesis at_typed_c : forall x, typed_cell (at_c x).
Hypothesis at_sorted_c : forall x, sorted (asort x) (fst (at_c x)) = true.
Hypothesis asort_bounds_c : forall x, 1 <= asort x <= S (adim_c x).
Hypothesis at_faces_c : forall l x, 1 <= adim_c x -> same_cell T surface comparable G (end_ l (at_c x)) (read_c (aface l x)).
Hypothesis aface_sorted_c : forall l x, 1 <= adim_c x -> TwoSorts.sorted adim_c asort (Nat.min (asort x) (adim_c x)) (aface l x).
Hypothesis eface_dim_c : forall l x, NormalForm.edim adim_c (eface_c l x) = pred (adim_c x).
Hypothesis eface_typed_c : forall l x, 1 <= adim_c x -> NormalFormSound.typed adim_c eface_c (eface_c l x).
Hypothesis eface_globular_c : forall l x, 2 <= adim_c x -> nf_c (NormalForm.face adim_c eface_c l (eface_c true x)) = nf_c (NormalForm.face adim_c eface_c l (eface_c false x)).
Local Abbreviation typed_c := (TwoSorts.typed adim_c asort aface).
(* ≈ is equality of normal forms for typed words over the chosen variables *)
Theorem kernel_words_chosen m v w : typed_c m v -> typed_c m w ->
  (approx K T surface comparable G (fst (read_c v)) (snd (read_c v)) (snd (read_c w)) <-> nf_c (TwoSorts.erase v) = nf_c (TwoSorts.erase w)).
Proof.
  assert (at_word : forall x, word rule G (at_c x)).
  { intros x. destruct (pick x) as [i lt]. unfold typed_var, entry_of. cbn. apply PeanoNat.Nat.ltb_lt in lt. destruct (lookup_some G i lt) as [B e]. rewrite e. now constructor. }
  pose proof (fun m v tv => kernel_read_typed eq_name eq_sound eq_refl_ defs apart comparable comparable_refl' comparable_sym' same_value G G_ok at_c asort aface at_word at_typed_c at_sorted_c asort_bounds_c at_faces_c aface_sorted_c eface_dim_c eface_typed_c eface_globular_c m v tv) as rt.
  intros tv tw. split.
  - intros a. apply (RenameAtoms.map_injective pick pick_inj). rewrite <- !nf_emap, <- !erase_wmap.
    apply (kernel_surface_words (wmap v) (wmap w) (fst (read_c v))); rewrite ?erase_wmap, ?read_wmap.
    + apply composites_emap, NormalFormSound.typed_composites with eface_c, (proj2 tv).
    + apply composites_emap, NormalFormSound.typed_composites with eface_c, (proj2 tw).
    + exact (rt m v tv).
    + exact (rt m w tw).
    + exact a.
  - intros e. apply (kernel_read_equal eq_name eq_sound eq_refl_ defs apart comparable comparable_refl' comparable_sym' same_value G G_ok at_c asort aface at_word at_typed_c at_sorted_c asort_bounds_c at_faces_c aface_sorted_c eface_dim_c eface_typed_c eface_globular_c m v w tv tw e).
Qed.
End Chosen.

(* Both directions *)
Context (comparable_refl : forall k ix, comparable k ix ix) (comparable_sym : forall k ix iy, comparable k ix iy -> comparable k iy ix).
Context (asort : variable_of G -> nat) (aface : bool -> variable_of G -> TwoSorts.word (Atom := variable_of G)).
Local Abbreviation eface := (TwoSorts.eface aface).
Hypothesis at_typed : forall x, typed_cell (at_ x).
Hypothesis at_sorted : forall x, sorted (asort x) (fst (at_ x)) = true.
Hypothesis asort_bounds : forall x, 1 <= asort x <= S (adim x).
Hypothesis at_faces : forall l x, 1 <= adim x -> same_cell T surface comparable G (end_ l (at_ x)) (read (aface l x)).
Hypothesis aface_sorted : forall l x, 1 <= adim x -> TwoSorts.sorted adim asort (Nat.min (asort x) (adim x)) (aface l x).
Hypothesis eface_dim : forall l x, NormalForm.edim adim (eface l x) = pred (adim x).
Hypothesis eface_typed : forall l x, 1 <= adim x -> NormalFormSound.typed adim eface (eface l x).
Hypothesis eface_globular : forall l x, 2 <= adim x -> nf (NormalForm.face adim eface l (eface true x)) = nf (NormalForm.face adim eface l (eface false x)).
Local Abbreviation typed := (TwoSorts.typed adim asort aface).
Theorem kernel_words_iff m v w : typed m v -> typed m w ->
  (approx K T surface comparable G (fst (read v)) (snd (read v)) (snd (read w)) <-> nf (TwoSorts.erase v) = nf (TwoSorts.erase w)).
Proof.
  assert (at_word : forall x, word rule G (at_ x)).
  { intros [i lt]. unfold typed_var, entry_of. cbn. apply PeanoNat.Nat.ltb_lt in lt. destruct (lookup_some G i lt) as [B e]. rewrite e. now constructor. }
  intros tv tw. split.
  - intros a. apply (kernel_surface_words v w (fst (read v))); try exact a.
    + apply NormalFormSound.typed_composites with eface, (proj2 tv).
    + apply NormalFormSound.typed_composites with eface, (proj2 tw).
    + apply (kernel_read_typed eq_name eq_sound eq_refl_ defs apart comparable comparable_refl comparable_sym same_value G G_ok at_ asort aface at_word at_typed at_sorted asort_bounds at_faces aface_sorted eface_dim eface_typed eface_globular m v tv).
    + apply (kernel_read_typed eq_name eq_sound eq_refl_ defs apart comparable comparable_refl comparable_sym same_value G G_ok at_ asort aface at_word at_typed at_sorted asort_bounds at_faces aface_sorted eface_dim eface_typed eface_globular m w tw).
  - intros e. apply (kernel_read_equal eq_name eq_sound eq_refl_ defs apart comparable comparable_refl comparable_sym same_value G G_ok at_ asort aface at_word at_typed at_sorted asort_bounds at_faces aface_sorted eface_dim eface_typed eface_globular m v w tv tw e).
Qed.
End Faithful.

(* ** With the equality of V_∞ in clause (i′)
   [free_value] (FreeValue.v) respects values, so the results above hold for it with no assumption on clause (i′). *)
Section FreeEquality.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation K := (Kernel.head N).
Context (defs : @definitions K) (apart : separate (kernel eq_name eq_sound) defs).
Local Abbreviation T := (with_definitions (kernel eq_name eq_sound) defs).
Theorem free_respects : respects_values eq_name eq_sound defs (free_value T).
Proof.
  exact (free_sound T (fun _ _ _ => True) (@Kernel.rule N) rule_name eq_refl eq_refl (rule_rows eq_name eq_sound defs apart) (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_)).
Qed.
Definition kernel_words_free comparable := kernel_words_iff eq_name eq_sound eq_refl_ defs apart comparable (free_value T) free_respects.
End FreeEquality.

(* An example: for c, d : x ≡ x, the composites c · d and d · c are not ≈ in T_≈ *)
Section Exchange.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation K := (Kernel.head N).
Context (defs : @definitions K) (apart : separate (kernel eq_name eq_sound) defs).
Local Abbreviation T := (with_definitions (kernel eq_name eq_sound) defs).
Local Abbreviation rule := (@Kernel.rule N).
Context (comparable : K -> Data K -> Data K -> Prop) (same_value : Ctx K -> Tm K -> Tm K -> Prop) (values : respects_values eq_name eq_sound defs same_value).
Local Abbreviation surface := (surface K T comparable same_value rule).
Definition loops : Ctx K := extend (extend (extend empty star) (eqv star (var 0) (var 0))) (eqv star (var 0) (var 0)).
Definition loop i : @Core.Words.cell K := (eqv star (var 0) (var 0), var i).
Lemma loops_ok : ok_ctx K T loops. Proof. repeat (first [apply ok_extend|apply ok_empty|apply ok_star|apply ok_eqv]; try reflexivity); constructor; reflexivity. Qed.
Lemma loops_typed i j : (i = 1 \/ i = 2) -> (j = 1 \/ j = 2) -> typed_cell T surface comparable loops (SortedWords.join rule 0 (loop i) (loop j)).
Proof.
  intros hi hj.
  assert (d : inhabited (ok_tm K T loops (snd (SortedWords.join rule 0 (loop i) (loop j))) (fst (SortedWords.join rule 0 (loop i) (loop j))))).
  { destruct hi as [-> | ->], hj as [-> | ->]; constructor; apply (kernel_composite eq_name eq_sound eq_refl_ defs apart 1 0 1 1); auto; cbn; repeat econstructor. }
  destruct d as [d]. split; constructor; [apply T_ty; exact (Subst.typed_type K T _ _ _ loops_ok d)|now apply T_tm].
Qed.
Theorem exchange_fails A : ~ approx K T surface comparable loops A (snd (SortedWords.join rule 0 (loop 1) (loop 2))) (snd (SortedWords.join rule 0 (loop 2) (loop 1))).
Proof.
  intros a. set (x1 := exist (fun i => Nat.ltb i (len loops) = true) 1 eq_refl : variable_of loops). set (x2 := exist (fun i => Nat.ltb i (len loops) = true) 2 eq_refl : variable_of loops).
  assert (h := kernel_surface_words eq_name eq_sound eq_refl_ defs apart comparable same_value values loops (inhabits (T_ctx K T surface comparable _ loops_ok))
    (TwoSorts.WComp (TwoSorts.WLeaf x1) (TwoSorts.WLeaf x2)) (TwoSorts.WComp (TwoSorts.WLeaf x2) (TwoSorts.WLeaf x1)) A ltac:(cbn; auto) ltac:(cbn; auto) (loops_typed 1 2 ltac:(auto) ltac:(auto)) (loops_typed 2 1 ltac:(auto) ltac:(auto)) a).
  vm_compute in h. discriminate h.
Qed.
End Exchange.
Print Assumptions exchange_fails.
Print Assumptions kernel_surface_sound.
Print Assumptions kernel_surface_words.
Print Assumptions kernel_words_iff.
Print Assumptions kernel_words_free.
