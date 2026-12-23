(* Comparing normal forms decides ≈ for words, over the kernel's one table with definitions.

   Words of arrows and cells of type ≡ over the variables of a context G of T_≈ that are
   typed in T_≈ and related by ≈ have one normal form ([kernel_surface_words]). For words
   that are typed in the sense of Surface/TwoSorts.v the converse is [kernel_read_equal],
   so for them ≈ is equality of normal forms ([kernel_words_iff]). These assume that [same_value] in
   clause (i′) respects values. The equality of V_∞ does ([free_respects]), so with it nothing is
   assumed of clause (i′) ([kernel_words_free]). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Core.Subst Surface.NormalForm Surface.NormalFormSound Surface.WordTerms Surface.TwoSorts.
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
  destruct k as [c| | | | | | |]; try discriminate. intros named. cbn [term_rows with_definitions]. destruct (rule_has_row eq_name eq_sound c) as [iy [r' found]]. rewrite (proj1 apart _ _ _ found). clear iy r' found. cbn [term_rows kernel kernel_rows].
  destruct c as [|[|]|]; try discriminate; cbn [coh_rows_with].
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
(* refl and |·| are read in the first and last gaps (Core/SurfaceClauses.v, clause_sorted) *)
Hypothesis G_low : Cells.low_ctx G = true.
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
  exact (surface_words T comparable same_value rule rule_name eq_refl eq_refl rule_rows (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_) values G v w A G_low G_ok (c _ cv) (c _ cw) tv tw a).
Qed.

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
    + apply (kernel_read_typed eq_name eq_sound eq_refl_ defs apart comparable comparable_refl comparable_sym same_value G G_ok G_low at_ asort aface at_word at_typed at_sorted asort_bounds at_faces aface_sorted eface_dim eface_typed eface_globular m v tv).
    + apply (kernel_read_typed eq_name eq_sound eq_refl_ defs apart comparable comparable_refl comparable_sym same_value G G_ok G_low at_ asort aface at_word at_typed at_sorted asort_bounds at_faces aface_sorted eface_dim eface_typed eface_globular m w tw).
  - intros e. apply (kernel_read_equal eq_name eq_sound eq_refl_ defs apart comparable comparable_refl comparable_sym same_value G G_ok G_low at_ asort aface at_word at_typed at_sorted asort_bounds at_faces aface_sorted eface_dim eface_typed eface_globular m v w tv tw e).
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
  assert (h := kernel_surface_words eq_name eq_sound eq_refl_ defs apart comparable same_value values loops (inhabits (T_ctx K T surface comparable _ loops_ok)) eq_refl
    (TwoSorts.WComp (TwoSorts.WLeaf x1) (TwoSorts.WLeaf x2)) (TwoSorts.WComp (TwoSorts.WLeaf x2) (TwoSorts.WLeaf x1)) A ltac:(cbn; auto) ltac:(cbn; auto) (loops_typed 1 2 ltac:(auto) ltac:(auto)) (loops_typed 2 1 ltac:(auto) ltac:(auto)) a).
  vm_compute in h. discriminate h.
Qed.
End Exchange.
Print Assumptions exchange_fails.
Print Assumptions kernel_surface_sound.
Print Assumptions kernel_surface_words.
Print Assumptions kernel_words_iff.
Print Assumptions kernel_words_free.
