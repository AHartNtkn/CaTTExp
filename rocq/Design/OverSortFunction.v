(* Function objects as values of an operation into X over ⋆, for Design/OverSort.v.

   1. A universe closed under them:
        μ( X full over ⋆;   z : ⊤ → X  over N;   pi : Core{a : X, c : El_a → X} → X  over (a, c) ↦ ∏(El_a; c ; El) )
      The value is the last structure [fun_sig] at the two families of Design/OverSortSum.v.
   2. The map of a morphism at such a value, on the smaller example a ↦ (El_a → El_a) over Core(X). El stands in a source
      there. A morphism preserves El, so (nat) at C := (W[σ] ≡ S(h)*W[τ]), a type ≡ between terms of ⋆, gives an equivalence, and W(h) is its
      arrow followed by the projection. No rule is added for it. [value_map_ok] is its typing.
   Not checked, because the terms are too large: (lift), (unit) and (nat) at pi, and W(1) ≡ 1 ([value_one]) as a whole. Its parts were
   checked in review: the ends of its two cells fit together and give W(h) at 1_σ ≡ 1. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators Design.OverSortFull Design.OverSortSum.
From CaTTExp Require Design.CartesianIdentity Design.AlongIdentity.
Import ListNotations.
Local Notation v := (@var name).
Example fun_signature : ok_ctx_ fun_sig && last_signature 5 fun_sig = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example fun_rows : ok_last s_form 5 5 (sig fun_sig) && forallb (fun i => ok_last s_gen i 5 (sig fun_sig) && ok_last s_lift_cell i 5 (sig fun_sig)) [6; 7; 8] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* 1. *)
Definition pi_args x : list (Tm name) :=
  [pairs_ s_form 9 x; sum_F x; sum_pF x; sum_W x; p_down n_st (v (S x)) (v x) (v (2 + x)) (sum_F x) (sum_c x)].
Definition pi_W x := fun_head s_form 5 (pi_args x). Definition pi_pW x := fun_head s_gen 6 (pi_args x).
Definition V3 := op_ V1 2 (sum_S 2) (pi_W 2) (pi_pW 2).
Definition at3 : Sub name := subs (map v (seq 2 9) ++ [sum_S 2; pi_W 2; pi_pW 2]).
Example at3_typed : remembers star_table [is_sub V1 at3 (Brep.take 12 Over)] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma V3_is : V3 = instantiate V1 12 at3 Over. Proof. vm_cast_no_check (eq_refl V3). Qed.
Theorem pi_context : ok_ctx name star_table V3.
Proof.
  rewrite V3_is. destruct (sub_of star_table V1 at3 (Brep.take 12 Over) at3_typed) as [w d].
  exact (fst (instantiate_ok name star_table V1 12 at3 Over w (ctx_of star_table Over over_context) below d)).
Qed.
Example pi_signature : star_signature 2 V3 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem pi_generators : ok_sub name star_table G1 (gens true 2 V3) V3.
Proof.
  apply (generators_ok true 2 V3); [exact pi_context|exact pi_signature|]. intros k i [->| ->]; vm_compute; reflexivity.
Qed.

(* 2. *)
Definition B0 := over_star_ (ctx []).
Definition S0 := core_of (v 0). Definition i0 := core_map (v 0).
Definition F0 := pull n_st (v 1) (v 0) (v 2) S0 i0. Definition b0 := p_down n_st (v 1) (v 0) (v 2) S0 i0.
Definition g0 : Tm name := comp F0 S0 b0 (v 0) i0.
Definition G0 := pull n_st (v 1) (v 0) (v 2) F0 g0. Definition a0 := p_down n_st (v 1) (v 0) (v 2) F0 g0.
Definition W0 := fun_head s_form 5 [v 0; F0; b0; G0; a0]. Definition w0 := fun_head s_gen 6 [v 0; F0; b0; G0; a0].
Definition Endo := op_ B0 0 S0 W0 w0.
Example endo_context : ok_ctx_ Endo && star_signature 0 Endo = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* C, its row, and the value of the recursion at 1_σ *)
Definition Vc := value_C 0 B0 W0 S0 w0.
Definition ix0 : Data name := d_ctx B0 [] (d_ty Vc d_nil).
Definition N0 := ncx_x 0 B0.
Definition C1 := subst_ty Vc (one_sub_x 0 B0).
Example C_accepted : value_covariant 0 B0 Vc = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Definition S1 := get (shat_e 0 B0 (ids 9) (ids 9) (fun k => one (v k)) (one_x 0 B0) S0).
Definition cl1 := pf (EquationCells.turn n_cell (eqn S0 S0 S1 (one S0) (get (one_cell_e 0 B0 S0)))).
Definition al : Sub name := subs [W0; S0; w0; S1; cl1].
Lemma tm_of G t A : remembers star_table [is_tm G t A] = true -> ok_ctx name star_table G * ok_tm name star_table G t A.
Proof. intros h%remembers_sound. inversion h as [|? ? p _]; subst. inversion p; subst. now split. Qed.
Example along_typed : remembers star_table [is_tm CartesianIdentity.Along CartesianIdentity.along CartesianIdentity.along_ty] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example al_typed : remembers star_table [is_sub B0 al CartesianIdentity.Along] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma base_type : subst_ty CartesianIdentity.along_ty al = C1. Proof. vm_cast_no_check (eq_refl C1). Qed.
Definition base_ := subst_tm CartesianIdentity.along al.
Theorem base_ok : ok_ctx name star_table B0 * ok_tm name star_table B0 base_ C1.
Proof.
  destruct (sub_of star_table B0 al _ al_typed) as [w d]. destruct (tm_of _ _ _ along_typed) as [w' t]. split; [exact w|]. rewrite <- base_type.
  exact (tm_subst name star_table _ _ _ d (ctx_scope name star_table _ w') _ _ t).
Qed.
(* W(h) over σ, τ, h and any p : C[1_σ] (the last entry of the arity of (nat)), and then at the value above *)
Definition map_from (p : Tm name) : Tm name := value_from 0 B0 W0 S0 w0 p (ids 9) (tsub 0 9) (hvx 0 B0 9) (hvx 0 B0 9).
Definition A1 : Ctx name := extend N0 C1.
Definition W1 := subst_tm W0 (tsub 0 9).
Example map_from_typed : remembers star_table [is_tm A1 (map_from (v 23)) (arr star W0 W1)] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma map_from_at b : subst_tm (map_from (v 23)) (sub_extend (ids 23) b) = map_from b. Proof. vm_compute. reflexivity. Qed.
Example first_part : remembers star_table [is_sub N0 (ids 9) B0] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma base_fixed : subst_ty C1 (ids 9) = C1. Proof. vm_cast_no_check (eq_refl C1). Qed.
Lemma target_fixed b : subst_ty (arr star W0 W1) (sub_extend (ids 23) b) = arr star W0 W1. Proof. vm_compute. reflexivity. Qed.
Lemma C1_wk : subst_ty C1 (ids 23) = C1. Proof. vm_cast_no_check (eq_refl C1). Qed.
Theorem value_map_ok : ok_tm name star_table N0 (map_from (subst_tm base_ (ids 9))) (arr star W0 W1).
Proof.
  destruct (tm_of _ _ _ map_from_typed) as [wA t]. destruct base_ok as [wB d]. destruct (sub_of star_table N0 (ids 9) B0 first_part) as [wN i].
  rewrite <- map_from_at, <- (target_fixed (subst_tm base_ (ids 9))).
  apply (tm_subst name star_table A1); [|exact (ctx_scope name star_table _ wA)|exact t].
  constructor; [change 23 with (len N0); apply (ids_into name star_table); [auto|exact wN]|]. rewrite C1_wk, <- base_fixed. exact (tm_subst name star_table B0 _ _ i (ctx_scope name star_table _ wB) _ _ d).
Qed.
(* this is the map W(h) of Design/OverSort.v *)
Lemma it_is_value_hat : value_hat 0 B0 (one_x 0 B0) W0 S0 w0 (ids 9) (tsub 0 9) (hvx 0 B0 9) (hvx 0 B0 9) =
  map_from (subst_tm (value_base 0 B0 (one_x 0 B0) W0 S0 w0) (ids 9)).
Proof. reflexivity. Qed.
