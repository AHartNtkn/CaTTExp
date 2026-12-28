(* A universe that is closed under sums, for Design/OverSort.v:

     μ( X full over ⋆;   z : ⊤ → X  over N;   sum : Core{a : X, c : El_a → X} → X  over (a, c) ↦ ∫(c ; El) )

   {a : X, c : El_a → X} is the last structure Pairs below, with c an entry out of ⊤ ↓ W. The value of sum is the total
   object of a family over the total object of a family over the core, both of the form t ; El.
   Checked: the rows of Pairs, and for the universe its context, its signature and its generators. Not checked: (lift), (unit) and (nat)
   at sum. Their types are too large to be written out. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators Design.OverSortFull.
Import ListNotations.
Local Notation v := (@var name).
(* over X and El (0 to 8): W, a : W → X, c : a ; El → X *)
Definition pairs_sig : Ctx name := fold_left extend [star; arr star (v 9) (v 0); arr star (pull n_st (v 1) (v 0) (v 2) (v 9) (v 10)) (v 0)]
  (fib_ctx n_st n_cell (extend empty star) (v 0)).
Definition pairs_ k i x : Tm name := at_head n_st k false 9 i (sig_ix pairs_sig) (subs (map v (seq x 9))).
(* the first point, S → X, and the two families: F over S := Core(Pairs) has the fibre El_a, and over F the family c ; El *)
Section Sum.
Context (x : nat).
Let X := v x. Let e := v (S x). Let p := v (2 + x). Let Z := pairs_ s_form 9 x. Let a := pairs_ s_gen 10 x. Let c := pairs_ s_gen 11 x.
Definition sum_S := core_of Z. Definition sum_a : Tm name := comp sum_S Z (core_map Z) X a.
Definition sum_F := pull n_st e X p sum_S sum_a. Definition sum_pF := p_down n_st e X p sum_S sum_a.
(* F → a ; El over Pairs, from ι on the base *)
Definition sum_in : Tm name := let up := p_up n_st e X p sum_S sum_a in
  let q := path n_cell (eqn sum_F X (comp sum_F e up X p) (comp sum_F sum_S sum_pF X sum_a) (p_cell n_st e X p sum_S sum_a))
    [turn n_cell (assoc n_cell (mp sum_F sum_S sum_pF) (mp sum_S Z (core_map Z)) (mp Z X a))] in
  pair_ n_st e X p Z a sum_F up (comp sum_F sum_S sum_pF Z (core_map Z)) (pf q).
Definition sum_c : Tm name := comp sum_F (pull n_st e X p Z a) sum_in X c.
Definition sum_W := pull n_st e X p sum_F sum_c.
Definition sum_pW : Tm name := comp sum_W sum_F (p_down n_st e X p sum_F sum_c) sum_S sum_pF.
End Sum.
Example pairs_signature : ok_ctx_ pairs_sig && last_signature 9 pairs_sig = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example pairs_rows : ok_last s_form 9 9 (sig pairs_sig) && forallb (fun i => ok_last s_gen i 9 (sig pairs_sig)) [10; 11] && forallb (fun i => ok_last s_lift_cell i 9 (sig pairs_sig)) [10; 11] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition V2 := op_ V1 2 (sum_S 2) (sum_W 2) (sum_pW 2).
(* o_d for any S, W and p_w, over El and these three; and at given ones *)
Definition Over : Ctx name := op_ (fold_left extend [star; star; arr star (v 10) (v 9)] (fib_ctx n_st n_cell (extend empty star) (v 0))) 0 (v 9) (v 10) (v 11).
Example over_context : ok_ctx_ Over = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Definition at_ : Sub name := subs (map v (seq 2 9) ++ [sum_S 2; sum_W 2; sum_pW 2]).
Example at_typed : remembers star_table [is_sub V1 at_ (Brep.take 12 Over)] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma V2_is : V2 = instantiate V1 12 at_ Over. Proof. vm_cast_no_check (eq_refl V2). Qed.
Lemma ctx_of T (G : Ctx name) : remembers T [is_ctx G] = true -> ok_ctx name T G.
Proof. intros h%remembers_sound. inversion h as [|? ? p _]; subst. now inversion p. Qed.
Lemma sub_of T (G : Ctx name) s D : remembers T [is_sub G s D] = true -> ok_ctx name T G * ok_sub name T G s D.
Proof. intros h%remembers_sound. inversion h as [|? ? p _]; subst. inversion p; subst. now split. Qed.
Lemma below : 12 <= len Over. Proof. vm_compute. repeat constructor. Qed.
Theorem sum_context : ok_ctx name star_table V2.
Proof.
  rewrite V2_is. destruct (sub_of star_table V1 at_ (Brep.take 12 Over) at_typed) as [w d].
  exact (fst (instantiate_ok name star_table V1 12 at_ Over w (ctx_of star_table Over over_context) below d)).
Qed.
Example sum_signature : star_signature 2 V2 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem sum_generators : ok_sub name star_table G1 (gens true 2 V2) V2.
Proof.
  apply (generators_ok true 2 V2).
  - exact sum_context.
  - exact sum_signature.
  - intros k i [->| ->]; vm_compute; reflexivity.
Qed.
