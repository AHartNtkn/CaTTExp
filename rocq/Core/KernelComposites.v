(* The composites of SortedWords.v in the kernel's one table, with definitions: the composite
   of two typed cells that meet is typed, in every dimension, for arrows, for cells of type ≡, and for
   whiskers of cells of type ≡ by arrows. Words that are equal through typed words have the same normal form. *)
From Stdlib Require Import Lia.
From CaTTExp Require Surface.NormalForm Surface.NormalFormSound Surface.WordTerms Surface.TwoSorts.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Definitions Core.Words Core.SortedWords Core.SortedTyped Core.SortedForms Core.Kernel Core.KernelContraction.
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
(* The words of Surface/TwoSorts.v over the variables of G, whose faces are words *)
Theorem kernel_equal_words G (aface : bool -> variable_of G -> @NormalForm.expr (variable_of G)) (v w : TwoSorts.word (Atom := variable_of G)) :
  let at_ := at_ rule T G in (forall l x, WordTerms.exact at_ (aface l x) /\ WordTerms.raw at_ (aface l x) = WordTerms.edge l (at_ x)) ->
  NormalFormSound.composites (WordTerms.adim at_) (TwoSorts.erase v) -> NormalFormSound.composites (WordTerms.adim at_) (TwoSorts.erase w) ->
  word_eq rule G (typed_in T G) (term_of rule G v) (term_of rule G w) -> NormalForm.nf (WordTerms.adim at_) (TwoSorts.erase v) = NormalForm.nf (WordTerms.adim at_) (TwoSorts.erase w).
Proof.
  intros at_ faces. exact (equal_words rule T (defined_globular eq_name eq_sound defs apart) (kernel_reads eq_name eq_sound defs apart) (same_head_refl eq_name eq_refl_) G aface faces v w).
Qed.
End Composites.
Print Assumptions kernel_composite.
Print Assumptions kernel_join.
Print Assumptions kernel_equal_words.
