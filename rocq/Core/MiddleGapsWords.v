(* ≈ is equality of normal forms for words over chosen variables of a context that also has
   cells in a middle gap ([kernel_words_chosen], S127 (i)).

   The context has the cells a, b in gap 2 of a binary map and c₀ : a ≡ b (MiddleGapsJ.v,
   G 2), whose types are not [sorted], and then a point x with c, d : x ≡ x. The words are
   over x, c, d; as in KernelWordsExample.v:
   - [yes]: (c · d) · c ≈ c · (d · c), since the normal forms agree.
   - [no]: c · d is not ≈ d · c, since they differ. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From CaTTExp Require Surface.NormalForm Surface.NormalFormSound Surface.TwoSorts.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Definitions Core.Words Core.SortedWords Core.SortedTyped Core.SortedForms Core.SurfaceTheory Core.SurfaceClauses Core.SortedSurface Core.Kernel Core.Multimap Core.FreeValue Core.KernelFaithful.
From CaTTExp Require Core.MiddleGapsJ Core.Subst.
Import ListNotations.
Definition none : @definitions (Kernel.head nat) := fun _ => None.
Lemma apart : separate (kernel Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b))) none. Proof. split; [reflexivity|discriminate]. Qed.
Abbreviation es := (fun a b => proj1 (Nat.eqb_eq a b)).
Abbreviation T := (with_definitions (kernel Nat.eqb es) none).
Abbreviation K := (Kernel.head nat).
Definition cmp : K -> Data K -> Data K -> Prop := fun _ _ _ => True.
Definition loop : Ty K := eqv star (var 8) (var 8).
Definition GM : Ctx K := MiddleGapsJ.cx (repeat star 3 ++ [MiddleGapsJ.H; MiddleGapsJ.H; MiddleGapsJ.B 2; MiddleGapsJ.B 2; eqv (MiddleGapsJ.B 2) (var 5) (var 6); star; loop; loop]).
(* The cells of gap 2 are not sorted, so [kernel_words_iff] does not apply *)
Example middle_unsorted : forall m, sorted m (MiddleGapsJ.B 2) = false.
Proof. intros m. cbn. destruct (m <=? 1); reflexivity. Qed.
Lemma GM_ok : (ok_ctx K T GM * ok_tm K T GM (var 9) loop * ok_tm K T GM (var 10) loop * ok_tm K T GM (var 8) star)%type.
Proof.
  destruct (checks_sound K T 40 GM (var 9) loop ltac:(vm_compute; reflexivity)) as [g c].
  destruct (checks_sound K T 40 GM (var 10) loop ltac:(vm_compute; reflexivity)) as [_ d].
  destruct (checks_sound K T 40 GM (var 8) star ltac:(vm_compute; reflexivity)) as [_ x].
  exact (g, c, d, x).
Qed.
Section W. Context (sv : Ctx K -> Tm K -> Tm K -> Prop) (v : respects_values Nat.eqb es none sv).
Local Abbreviation surface := (surface K T cmp sv (@Kernel.rule nat)).
(* The atoms x, c, d *)
Definition vr i (h : Nat.ltb i 11 = true) : variable_of GM := exist (fun i => Nat.ltb i (len GM) = true) i h.
Inductive atom := ax | ac | ad.
Definition pick (a : atom) : variable_of GM := match a with ax => vr 8 eq_refl | ac => vr 9 eq_refl | ad => vr 10 eq_refl end.
Lemma pick_inj a b : pick a = pick b -> a = b. Proof. destruct a, b; cbn; intros h; try reflexivity; inversion h. Qed.
Definition af (l : bool) (a : atom) : TwoSorts.word (Atom := atom) := TwoSorts.WLeaf ax.
Definition so (a : atom) := 1.
Lemma typed_ a : typed_cell T surface cmp GM (typed_var GM (pick a)).
Proof.
  destruct GM_ok as [[[g c] d] x]. destruct a; split; constructor; cbn.
  - apply T_ty. exact (Subst.typed_type K T _ _ _ g x).
  - apply T_tm. exact x.
  - apply T_ty. exact (Subst.typed_type K T _ _ _ g c).
  - apply T_tm. exact c.
  - apply T_ty. exact (Subst.typed_type K T _ _ _ g d).
  - apply T_tm. exact d.
Qed.
Lemma G_ok : inhabited (sf_ctx K T surface cmp GM). Proof. destruct GM_ok as [[[g _] _] _]. exact (inhabits (T_ctx K T _ cmp _ g)). Qed.
Definition iff m a b := kernel_words_chosen Nat.eqb es Nat.eqb_refl none apart cmp sv v GM G_ok pick pick_inj (fun _ _ => I) (fun _ _ _ _ => I) so af typed_
  ltac:(intros [| |]; reflexivity) ltac:(intros [| |]; cbn; unfold so; lia)
  ltac:(intros l [| |] le; [cbn in le; lia| |]; destruct l; apply cell_refl, (typed_ ax))
  ltac:(intros l [| |] le; try (cbn in le; lia); cbn; reflexivity)
  ltac:(intros l [| |]; reflexivity) ltac:(intros l [| |]; intros; cbn; exact I) ltac:(intros l [| |] le; cbn in le; lia) m a b.
Definition c := TwoSorts.WLeaf ac. Definition d := TwoSorts.WLeaf ad.
Notation "a ** b" := (TwoSorts.WComp a b) (at level 40).
Ltac ty := split; [cbn; unfold so; repeat split; lia|cbn; repeat split; try lia; reflexivity].
Local Abbreviation r := (SortedSurface.read (@Kernel.rule nat) (fun a => typed_var GM (pick a))).
Example yes : approx K T surface cmp GM (fst (r ((c ** d) ** c))) (snd (r ((c ** d) ** c))) (snd (r (c ** (d ** c)))).
Proof. apply (iff 1); [ty|ty|vm_compute; reflexivity]. Qed.
Example no : ~ approx K T surface cmp GM (fst (r (c ** d))) (snd (r (c ** d))) (snd (r (d ** c))).
Proof. intros a. apply (iff 1) in a; [vm_compute in a; discriminate a|ty|ty]. Qed.
End W.
Definition no_free := no (free_value T) (free_respects Nat.eqb es Nat.eqb_refl none apart).
Print Assumptions yes.
Print Assumptions no_free.
