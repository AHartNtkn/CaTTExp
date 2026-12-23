(* An example that meets all the hypotheses of [kernel_words_iff] together.

   The context has a point x and c, d : x ≡ x, and the table is the kernel's with no definitions.
   - [yes]: (c · d) · c ≈ c · (d · c), since the normal forms agree.
   - [no]: c · d is not ≈ d · c, since they differ.
   Both hold for every [same_value] that respects values: the empty relation does, and so does the
   largest one that keeps values ([no_small], [no_large]). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From CaTTExp Require Surface.NormalForm Surface.NormalFormSound Surface.TwoSorts Core.SurfaceValue Core.SurfaceWords.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Definitions Core.Words Core.SortedWords Core.SortedTyped Core.SortedForms Core.SurfaceTheory Core.SurfaceClauses Core.SortedSurface Core.Kernel Core.KernelComposites Core.FreeValue Core.KernelFaithful.
Import ListNotations.
Definition none : @definitions (Kernel.head nat) := fun _ => None.
Lemma apart : separate (kernel Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b))) none. Proof. split; [reflexivity|discriminate]. Qed.
Abbreviation es := (fun a b => proj1 (Nat.eqb_eq a b)).
Abbreviation T := (with_definitions (kernel Nat.eqb es) none).
Abbreviation K := (Kernel.head nat).
Definition cmp : K -> Data K -> Data K -> Prop := fun _ _ _ => True.
(* The smallest and the largest choice of same_value *)
Definition small : Ctx K -> Tm K -> Tm K -> Prop := fun _ _ _ => False.
Definition large : Ctx K -> Tm K -> Tm K -> Prop := fun G l r => inhabited (ok_ctx K T G) /\ forall A B e, inhabited (ok_tm K T G l A) -> inhabited (ok_tm K T G r B) -> SurfaceValue.fits rule_name G e -> SurfaceWords.value_of rule_name e (A, l) = SurfaceWords.value_of rule_name e (B, r).
Lemma small_values : respects_values Nat.eqb es none small. Proof. intros ? ? ? ? ? []. Qed.
Lemma large_values : respects_values Nat.eqb es none large. Proof. intros G A B l r [g h] a b. split; [exact g|intros e f; now apply h]. Qed.
Abbreviation G := (@loops nat).
Section W. Context (sv : Ctx K -> Tm K -> Tm K -> Prop) (v : respects_values Nat.eqb es none sv).
Definition vr i (h : Nat.ltb i 3 = true) : variable_of G := exist (fun i => Nat.ltb i (len G) = true) i h.
Definition x0 := vr 0 eq_refl.
Definition af (l : bool) (x : variable_of G) : TwoSorts.word (Atom := variable_of G) := TwoSorts.WLeaf x0.
Definition so (x : variable_of G) := 1.
Lemma cases (P : variable_of G -> Prop) : P x0 -> P (vr 1 eq_refl) -> P (vr 2 eq_refl) -> forall x, P x.
Proof. intros a b c [i h]. destruct i as [|[|[|i]]]; [| | |discriminate h]; rewrite (Eqdep_dec.UIP_dec Bool.bool_dec h eq_refl); assumption. Qed.
Lemma typed_ x : typed_cell T (surface K T cmp sv (@Kernel.rule nat)) cmp G (typed_var G x).
Proof. revert x. apply cases; split; constructor; cbn; [apply T_ty|apply T_tm|apply T_ty|apply T_tm|apply T_ty|apply T_tm]; repeat constructor. Qed.
Definition iff m a b := kernel_words_iff Nat.eqb es Nat.eqb_refl none apart cmp sv v G (inhabits (T_ctx K T _ cmp _ (loops_ok Nat.eqb es none))) eq_refl (fun _ _ => I) (fun _ _ _ _ => I) so af typed_ ltac:(apply cases; reflexivity) ltac:(apply cases; cbn; unfold so; lia)
  ltac:(intros l; apply (cases (fun x => _ -> _)); intros le; [cbn in le; lia|..]; destruct l; apply cell_refl, (typed_ x0)) ltac:(intros l; apply (cases (fun x => _ -> _)); intros le; try (cbn in le; lia); cbn; reflexivity)
  ltac:(intros l; apply cases; reflexivity) ltac:(intros l; apply (cases (fun x => _ -> _)); intros; cbn; exact I) ltac:(intros l; apply (cases (fun x => _ -> _)); intros le; cbn in le; lia) m a b.
Definition c := TwoSorts.WLeaf (vr 1 eq_refl). Definition d := TwoSorts.WLeaf (vr 2 eq_refl).
Notation "a ** b" := (TwoSorts.WComp a b) (at level 40).
Ltac ty := split; [cbn; unfold so; repeat split; lia|cbn; repeat split; try lia; reflexivity].
Example yes : let r := SortedSurface.read (@Kernel.rule nat) (typed_var G) in approx K T (surface K T cmp sv (@Kernel.rule nat)) cmp G (fst (r ((c ** d) ** c))) (snd (r ((c ** d) ** c))) (snd (r (c ** (d ** c)))).
Proof. apply (iff 1); [ty|ty|vm_compute; reflexivity]. Qed.
Example no : let r := SortedSurface.read (@Kernel.rule nat) (typed_var G) in ~ approx K T (surface K T cmp sv (@Kernel.rule nat)) cmp G (fst (r (c ** d))) (snd (r (c ** d))) (snd (r (d ** c))).
Proof. cbv zeta. intros a. apply (iff 1) in a; [vm_compute in a; discriminate a|ty|ty]. Qed.
End W.
Definition no_small := no small small_values.
Definition no_large := no large large_values.

(* The equality of V_∞ relates different terms. Over the pasting context (x, y, f : x → y, z, g : y → z) let
   h : x → z be the composite. By (ii) the coherence at h → h is the identity of h, which is the unit of
   another context, substituted. *)
Definition P : Ctx K := extend (extend (extend (extend (extend empty star) star) (arr star (var 0) (var 1))) star) (arr star (var 1) (var 3)).
Definition h : Tm K := coh P (arr star (var 0) (var 3)) (ids 5).
Definition loop_h : Tm K := coh P (arr (arr star (var 0) (var 3)) h h) (ids 5).
Definition unit_h : Tm K := subst_tm (snd (Core.Words.one (arr star (var 0) (var 3), h))) (ids 5).
Lemma different : loop_h <> unit_h. Proof. vm_compute. discriminate. Qed.
Lemma related : free_value T P loop_h unit_h.
Proof.
  assert (ch : ok_ctx K (pure T) P * ok_tm K (pure T) P h (arr star (var 0) (var 3))) by (apply (checks_sound K (pure T) 1); vm_compute; reflexivity).
  assert (cl : ok_ctx K (pure T) P * ok_tm K (pure T) P loop_h (arr (arr star (var 0) (var 3)) h h)) by (apply (checks_sound K (pure T) 1); vm_compute; reflexivity).
  assert (cu : ok_ctx K (pure T) P * ok_tm K (pure T) P unit_h (arr (arr star (var 0) (var 3)) h h)) by (apply (checks_sound K (pure T) 1); vm_compute; reflexivity).
  split; [reflexivity|]. split; [constructor; exact (fst ch)|]. exists 1, (arr (arr star (var 0) (var 3)) h h).
  apply approx_next with unit_h; [constructor; apply T_tm; exact (snd cl)|apply step_clause|apply approx_refl; constructor; apply T_tm; exact (snd cu)].
  apply (free_unit T _ P (arr star (var 0) (var 3)) h h (ids 5)); [constructor; exact (snd cl)|apply approx_refl; constructor; apply T_tm; exact (snd ch)|reflexivity].
Qed.
(* So the examples above hold with it in clause (i′) *)
Definition no_free := no (free_value T) (free_respects Nat.eqb es Nat.eqb_refl none apart).

Print Assumptions related.
Print Assumptions no_free.
Print Assumptions no_small.
Print Assumptions no_large.
Print Assumptions yes.
