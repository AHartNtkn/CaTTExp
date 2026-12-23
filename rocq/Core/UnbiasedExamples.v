(* Unbiased composites as words (S135), in the table of ContractExamples.v.

   - [three_arrows]: comp(f, g, h) ≈ (f · g) · h for 1-cells.
   - [three_equal]: the same for p : x ≡ y, q : y ≡ z, r : z ≡ w, where the unbiased composite is
     the coherence rule over a context with entries of type ≡.
   - [whiskered]: the unbiased f · α · h for α : g → g'. Its boundary is unbiased and that of the word
     is binary, so the word has the type of the coherence only by conversion along [three_arrows].
   - [horizontal_filler]: the unbiased composite of two 3-cells side by side along an arrow is not linear. It
     is a head, with a filler as value, while f · α · h has a composite of generic cells as value. For two
     2-cells side by side along an object the kernel has no such term ([horizontal_refused]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.SurfaceTheory Core.SurfaceClauses Core.SortedWords Core.PastingTree.
From CaTTExp Require Core.Words Core.ContractExamples Core.FreeValue Core.SurfaceValue.
Module E := CaTTExp.Core.ContractExamples.
Import ListNotations.
Local Abbreviation K := E.name.
Local Abbreviation T := E.T.
Local Abbreviation v := (@var K).
Local Abbreviation word D := (tree_word K E.rule_ D (tree_of (dims D))).
Definition ctx (l : list (Ty K)) : Ctx K := fold_left (fun D A => extend D A) l empty.
Definition F : Ctx K := ctx [star; star; arr star (v 0) (v 1); star; arr star (v 1) (v 3); star; arr star (v 3) (v 5)].
Definition FA : Ty K := arr star (v 0) (v 5).
Definition three : Tm K := coh F FA (ids 7).
Definition Q : Ctx K := ctx [star; star; eqv star (v 0) (v 1); star; eqv star (v 1) (v 3); star; eqv star (v 3) (v 5)].
Definition QA : Ty K := eqv star (v 0) (v 5).
Definition three' : Tm K := coh_ E.rule_ Q QA (ids 7).
Definition V : Ctx K := ctx [star; star; arr star (v 0) (v 1); star; arr star (v 1) (v 3); arr star (v 1) (v 3); arr (arr star (v 1) (v 3)) (v 4) (v 5); star; arr star (v 3) (v 7)].
Definition at_f i : Sub K := arguments [v 0; v 1; v 2; v 3; v i; v 7; v 8].
Definition VA : Ty K := arr (arr star (v 0) (v 7)) (subst_tm three (at_f 4)) (subst_tm three (at_f 5)).
Definition whisker : Tm K := coh V VA (ids 9).
(* Two 2-cells side by side, along an object, and two 3-cells side by side, along an arrow *)
Definition H : Ctx K := ctx [star; star; arr star (v 0) (v 1); arr star (v 0) (v 1); arr (arr star (v 0) (v 1)) (v 2) (v 3); star; arr star (v 1) (v 5); arr star (v 1) (v 5); arr (arr star (v 1) (v 5)) (v 6) (v 7)].
Definition S : Ty K := arr star (v 0) (v 1).
Definition H' : Ctx K := ctx [star; star; S; S; arr S (v 2) (v 3); arr S (v 2) (v 3); arr (arr S (v 2) (v 3)) (v 4) (v 5); S; arr S (v 3) (v 7); arr S (v 3) (v 7); arr (arr S (v 3) (v 7)) (v 8) (v 9)].

Example three_word : word F = SortedWords.join E.rule_ 0 (SortedWords.join E.rule_ 0 (arr star (v 0) (v 1), v 2) (arr star (v 1) (v 3), v 4)) (arr star (v 3) (v 5), v 6). Proof. reflexivity. Qed.
Example different : three <> snd (word F). Proof. vm_compute. discriminate. Qed.
Example not_linear : linear H = false /\ linear H' = false. Proof. split; reflexivity. Qed.

Section Examples.
Context (comparable : K -> Data K -> Data K -> Prop) (comparable_refl : forall k ix, comparable k ix ix) (same_value : Ctx K -> Tm K -> Tm K -> Prop).
Local Abbreviation surface := (surface K T comparable same_value E.rule_).
Local Abbreviation typed := (typed_with K T comparable surface).
Lemma T_in G t A : checks K T 40 G t A = true -> typed G t A.
Proof. intros h. constructor. apply T_tm. exact (snd (checks_sound K T 40 G t A h)). Qed.
Local Ltac kernel := cbv beta; first [apply T_in|constructor; eapply (fun D t A c => fst (checks_sound K T 40 D t A c))|constructor; eapply (fun D t A c => snd (checks_sound K T 40 D t A c))]; vm_compute; reflexivity.
Lemma three_clause s : sub_len s = 7 -> surface (subst_tm three s) (subst_tm (snd (word F)) s).
Proof.
  intros size. apply surface_fixed. apply (clause_linear K T same_value E.rule_ _ _ _ F FA three s); [reflexivity| |left; reflexivity| | | |exact size].
  - constructor. exact (fst (checks_sound K T 40 F three FA ltac:(vm_compute; reflexivity))).
  - constructor. exact (snd (checks_sound K T 40 F three FA ltac:(vm_compute; reflexivity))).
  - kernel.
  - kernel.
Qed.
Example three_arrows : approx K T surface comparable F FA three (snd (word F)).
Proof.
  apply approx_next with (snd (word F)); [apply T_in; vm_compute; reflexivity| |apply approx_refl; apply T_in; vm_compute; reflexivity].
  apply step_clause. pose proof (three_clause (ids 7) eq_refl) as c. now rewrite !(proj1 (proj2 (subst_ids 7))) in c.
Qed.
Example three_equal : approx K T surface comparable Q QA three' (snd (word Q)).
Proof.
  apply approx_next with (snd (word Q)); [apply T_in; vm_compute; reflexivity| |apply approx_refl; apply T_in; vm_compute; reflexivity].
  apply step_clause. rewrite <- (proj1 (proj2 (subst_ids 7)) three'), <- (proj1 (proj2 (subst_ids 7)) (snd (word Q))).
  apply surface_fixed. apply (clause_linear K T same_value E.rule_ _ _ _ Q QA three' (ids 7)); [reflexivity| |right; do 3 eexists; vm_compute; reflexivity| | | |reflexivity].
  - constructor. exact (fst (checks_sound K T 40 Q three' QA ltac:(vm_compute; reflexivity))).
  - constructor. exact (snd (checks_sound K T 40 Q three' QA ltac:(vm_compute; reflexivity))).
  - kernel.
  - kernel.
Qed.
(* The word of f · α · h has the unbiased boundary only in T_≈ *)
Lemma not_in_T : checks K T 40 V (snd (word V)) VA = false. Proof. vm_compute. reflexivity. Qed.
Lemma word_typed : typed V (snd (word V)) VA.
Proof.
  constructor. apply sf_convert with (fst (word V)).
  - apply T_tm. exact (snd (checks_sound K T 40 V (snd (word V)) (fst (word V)) ltac:(vm_compute; reflexivity))).
  - apply T_ty. exact (coh_type K T V V VA (ids 9) VA (snd (checks_sound K T 40 V whisker VA ltac:(vm_compute; reflexivity)))).
  - replace (fst (word V)) with (arr (arr star (v 0) (v 7)) (subst_tm (snd (word F)) (at_f 4)) (subst_tm (snd (word F)) (at_f 5))) by (vm_compute; reflexivity).
    apply step_arr; [apply step_arr; [apply step_star|apply step_var|apply step_var]|apply step_back; now apply three_clause|apply step_back; now apply three_clause].
Qed.
Example whiskered : approx K T surface comparable V VA whisker (snd (word V)).
Proof.
  apply approx_next with (snd (word V)); [apply T_in; vm_compute; reflexivity| |apply approx_refl, word_typed].
  apply step_clause. rewrite <- (proj1 (proj2 (subst_ids 9)) whisker), <- (proj1 (proj2 (subst_ids 9)) (snd (word V))).
  apply surface_fixed. apply (clause_linear K T same_value E.rule_ _ _ _ V VA whisker (ids 9)); [reflexivity| |left; reflexivity| | |exact word_typed|reflexivity].
  - constructor. exact (fst (checks_sound K T 40 V whisker VA ltac:(vm_compute; reflexivity))).
  - constructor. exact (snd (checks_sound K T 40 V whisker VA ltac:(vm_compute; reflexivity))).
  - kernel.
Qed.
End Examples.

(* ** The values, in the generic environment *)
Definition names (k : K) : option bool := None.
Definition two : Tm K := coh (ctx [star; star; arr star (v 0) (v 1); star; arr star (v 1) (v 3)]) (arr star (v 0) (v 3)) (ids 5).
Definition HA : Ty K := arr (arr star (v 0) (v 5)) (subst_tm two (arguments [v 0; v 1; v 2; v 5; v 6])) (subst_tm two (arguments [v 0; v 1; v 3; v 5; v 7])).
(* Side by side along an object there is no such 2-cell in the kernel, whose side condition is that of the Gray tensor *)
Example horizontal_refused : checks K T 40 H (coh H HA (ids 9)) HA = false. Proof. vm_compute. reflexivity. Qed.
Definition two' : Tm K := coh (ctx [star; star; S; S; arr S (v 2) (v 3); S; arr S (v 3) (v 5)]) (arr S (v 2) (v 5)) (ids 7).
Definition HA' : Ty K := arr (arr S (v 2) (v 7)) (subst_tm two' (arguments [v 0; v 1; v 2; v 3; v 4; v 7; v 8])) (subst_tm two' (arguments [v 0; v 1; v 2; v 3; v 5; v 7; v 9])).
Definition horizontal : Tm K := coh H' HA' (ids 11).
Example horizontal_typed : checks K T 40 H' horizontal HA' = true. Proof. vm_compute. reflexivity. Qed.
Definition value_in D (t : Tm K) A := let e := SurfaceValue.generic_env names D in SurfaceValue.tm_value names t e (SurfaceValue.ty_value names A e).
Example horizontal_filler : value_in H' horizontal HA' = SurfaceValue.leaf (SurfaceValue.filler 3). Proof. vm_compute. reflexivity. Qed.
Example whisker_value : value_in V whisker VA = value_in V (snd (word V)) (fst (word V)) /\ value_in V whisker VA <> SurfaceValue.leaf (SurfaceValue.filler 2).
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.

(* ** In the equality of V_∞ *)
Example free_three : FreeValue.free_value T F three (snd (FreeValue.plain_word F (tree_of (dims F)))).
Proof.
  set (w := snd _). assert (cw : ok_ctx K (FreeValue.pure T) F * ok_tm K (FreeValue.pure T) F w FA) by (apply (checks_sound K _ 1); vm_compute; reflexivity).
  assert (ct : ok_ctx K (FreeValue.pure T) F * ok_tm K (FreeValue.pure T) F three FA) by (apply (checks_sound K _ 1); vm_compute; reflexivity).
  split; [reflexivity|]. split; [constructor; exact (fst cw)|]. exists 1, FA.
  apply approx_next with w; [constructor; apply T_tm; exact (snd ct)|apply step_clause|apply approx_refl; constructor; apply T_tm; exact (snd cw)].
  rewrite <- (proj1 (proj2 (subst_ids 7)) w). apply (FreeValue.free_linear T _ F FA (ids 7)); try reflexivity; [constructor; exact (fst cw)|constructor; exact (snd ct)|..].
  all: constructor; apply T_tm; exact (snd cw).
Qed.
Print Assumptions three_arrows.
Print Assumptions three_equal.
Print Assumptions whiskered.
Print Assumptions free_three.
