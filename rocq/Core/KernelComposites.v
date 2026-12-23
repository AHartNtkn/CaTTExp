(* The composites of SortedWords.v in the kernel's one table, with definitions: the composite
   of two typed cells that meet is typed, in every dimension, for arrows, for cells of type ≡, and for
   whiskers of cells of type ≡ by arrows. Words that are equal through typed words have the same normal form,
   and words of one sort with the same normal form are related by ≈ of T_≈. *)
From Stdlib Require Import Lia.
From CaTTExp Require Surface.NormalForm Surface.NormalFormSound Surface.WordTerms Surface.TwoSorts.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Definitions Core.Words Core.SortedWords Core.SortedTyped Core.SortedForms Core.SurfaceTheory Core.SurfaceClauses Core.SortedSurface Core.Kernel Core.KernelContraction.
Section Composites.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation K := (head N).
Context (defs : @definitions K) (apart : separate (kernel eq_name eq_sound) defs).
Local Abbreviation T := (with_definitions (kernel eq_name eq_sound) defs).
Local Abbreviation rule := (@Kernel.rule N).
Theorem kernel_composite m k p q G s : 0 < m -> k < p -> k < q -> p = S k \/ q = S k -> ok_sub K T G s (glued m k p q) ->
  ok_tm K T G (composite rule m k p q s) (subst_ty (glued_type rule m k p q) s).
Proof.
  apply (composite_typed rule T (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_)); reflexivity.
Qed.
Theorem kernel_join G k (c d : @cell K) : ok_ctx K T G -> SortedWords.composable k c d -> sorted (join_sort c d) (fst c) = true -> sorted (join_sort c d) (fst d) = true ->
  ok_ty K T G (fst c) -> ok_tm K T G (snd c) (fst c) -> ok_ty K T G (fst d) -> ok_tm K T G (snd d) (fst d) -> meet k c d ->
  ok_tm K T G (snd (join rule k c d)) (fst (join rule k c d)).
Proof.
  apply (join_typed rule T (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_)); reflexivity.
Qed.
(* The words of Surface/TwoSorts.v over the variables of G, whose faces are words; the variables are in the last gap (Cells.v, last_ctx) *)
Theorem kernel_equal_words G (aface : bool -> variable_of G -> @NormalForm.expr (variable_of G)) (v w : TwoSorts.word (Atom := variable_of G)) :
  Cells.last_ctx G = true -> let at_ := at_ rule T G in (forall l x, WordTerms.exact at_ (aface l x) /\ WordTerms.raw at_ (aface l x) = WordTerms.edge l (at_ x)) ->
  NormalFormSound.composites (WordTerms.adim at_) (TwoSorts.erase v) -> NormalFormSound.composites (WordTerms.adim at_) (TwoSorts.erase w) ->
  word_eq rule G (typed_in T G) (term_of rule G v) (term_of rule G w) -> NormalForm.nf (WordTerms.adim at_) (TwoSorts.erase v) = NormalForm.nf (WordTerms.adim at_) (TwoSorts.erase w).
Proof.
  intros lG at_ faces. exact (equal_words rule T (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_) G lG aface faces v w).
Qed.
(* The surface theory of SurfaceClauses.v over the kernel. The atoms are typed cells that are words. *)
Section Surface.
Context (comparable : K -> Data K -> Data K -> Prop) (comparable_refl : forall k ix, comparable k ix ix) (comparable_sym : forall k ix iy, comparable k ix iy -> comparable k iy ix).
Context (same_value : Ctx K -> Tm K -> Tm K -> Prop) (G : Ctx K).
Local Abbreviation surface := (surface K T comparable same_value rule).
Local Abbreviation typed_cell := (typed_cell T surface comparable G). Local Abbreviation same_cell := (same_cell T surface comparable G).
Hypothesis G_ok : inhabited (sf_ctx K T surface comparable G).
(* refl and |·| are read in the first and last gaps (Core/SurfaceClauses.v, clause_sorted) *)
Hypothesis G_low : Cells.low_ctx G = true.
Context {Atom : Type} (at_ : Atom -> @cell K) (asort : Atom -> nat) (aface : bool -> Atom -> TwoSorts.word (Atom := Atom)).
Local Abbreviation adim := (adim at_). Local Abbreviation eface := (TwoSorts.eface aface). Local Abbreviation read := (read rule at_). Local Abbreviation nf := (NormalForm.nf adim).
Hypothesis at_word : forall x, word rule G (at_ x).
Hypothesis at_typed : forall x, typed_cell (at_ x).
Hypothesis at_sorted : forall x, sorted (asort x) (fst (at_ x)) = true.
Hypothesis asort_bounds : forall x, 1 <= asort x <= S (adim x).
Hypothesis at_faces : forall l x, 1 <= adim x -> same_cell (end_ l (at_ x)) (read (aface l x)).
Hypothesis aface_sorted : forall l x, 1 <= adim x -> TwoSorts.sorted adim asort (Nat.min (asort x) (adim x)) (aface l x).
Hypothesis eface_dim : forall l x, NormalForm.edim adim (eface l x) = pred (adim x).
Hypothesis eface_typed : forall l x, 1 <= adim x -> NormalFormSound.typed adim eface (eface l x).
Hypothesis eface_globular : forall l x, 2 <= adim x -> nf (NormalForm.face adim eface l (eface true x)) = nf (NormalForm.face adim eface l (eface false x)).
Local Abbreviation typed := (TwoSorts.typed adim asort aface).
Lemma surface_words D c d s : inhabited (sf_ctx K T surface comparable D) -> Cells.low_ctx D = true -> word_eq rule D (fun c => inhabited (sf_tm K T surface comparable D (snd c) (fst c))) c d -> sub_len s = len D -> surface (subst_tm (snd c) s) (subst_tm (snd d) s).
Proof. intros g lD e size. apply surface_fixed. now apply (clause_sorted K T same_value rule _ _ _ D). Qed.
Theorem kernel_read_typed m w : typed m w -> typed_cell (read w).
Proof.
  exact (read_typed T surface comparable (surface_subst K T comparable same_value rule) comparable_refl comparable_sym rule (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_)
    (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) G surface_words G_ok G_low at_ asort aface at_word at_typed at_sorted asort_bounds aface_sorted eface_dim eface_typed eface_globular at_faces m w).
Qed.
Theorem kernel_read_equal m v w : typed m v -> typed m w -> nf (TwoSorts.erase v) = nf (TwoSorts.erase w) ->
  approx_ty K T surface comparable G (fst (read v)) (fst (read w)) /\ approx K T surface comparable G (fst (read v)) (snd (read v)) (snd (read w)).
Proof.
  intros tv tw e. assert (r := read_equal T surface comparable (surface_subst K T comparable same_value rule) comparable_refl comparable_sym rule (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_)
    (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) G surface_words G_ok G_low at_ asort aface at_word at_typed at_sorted asort_bounds aface_sorted eface_dim eface_typed eface_globular at_faces m v w tv tw e).
  split; [exact (cell_types T surface comparable G _ _ r)|exact (cell_terms T surface comparable comparable_sym G _ _ r)].
Qed.
End Surface.
End Composites.
Print Assumptions kernel_composite.
Print Assumptions kernel_join.
Print Assumptions kernel_equal_words.
Print Assumptions kernel_read_typed.
Print Assumptions kernel_read_equal.
