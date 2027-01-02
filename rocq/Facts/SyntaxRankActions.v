(* Bounds for building ranked syntax from a fixed template. A traversal
   whose variable images cost at most k multiplies the template's cost by
   at most k. This also bounds weakening when k is one. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank TypingSignatureGeometry Substitution.

Section Scale.
Context (cost : nat -> nat) (k : nat) (positive : 1 <= k).
Context {V : Type} (v : V -> nat -> tm) (up : nat -> V -> V).

Local Definition variables_fit f := forall i, term_rank cost (v f i) <= k.
Context (lift_fits : forall width f, variables_fit f -> variables_fit (up width f)).
Local Definition costs_scale {X} (rank : X -> nat) (act : V -> X -> X) x :=
  forall f, variables_fit f -> rank (act f x) <= rank x * k.

Local Abbreviation act_tm := (tr_tm V v up).
Local Abbreviation act_ty := (tr_ty V v up).
Local Abbreviation term_scales := (costs_scale (term_rank cost) act_tm).
Local Abbreviation entry_scales := (costs_scale (entry_rank cost) (tr_entry V v up)).

Local Lemma fixed_cost_scales n : n <= n * k.
Proof. rewrite <- (Nat.mul_1_r n) at 1. apply Nat.mul_le_mono_l; exact positive. Qed.

Local Lemma sum_costs_scale a b a' b' : a' <= a * k -> b' <= b * k -> a' + b' <= (a + b) * k.
Proof. rewrite Nat.mul_add_distr_r; apply Nat.add_le_mono. Qed.

Local Lemma term_list_scales f ts :
  list_all tm term_scales ts -> variables_fit f ->
  sum_sizes (term_rank cost) (map (act_tm f) ts) <= sum_sizes (term_rank cost) ts * k.
Proof.
  intros each images. induction each as [|t at_t ts _ IH]; [apply Nat.le_refl|].
  change (term_rank cost (act_tm f t) + sum_sizes (term_rank cost) (map (act_tm f) ts) <=
    (term_rank cost t + sum_sizes (term_rank cost) ts) * k).
  apply sum_costs_scale; auto.
Qed.

Local Lemma face_list_scales f bs :
  list_all (tm * tm) (prod_all tm term_scales tm term_scales) bs -> variables_fit f ->
  sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b))
    (map (fun b => (act_tm f (fst b), act_tm f (snd b))) bs) <=
  sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b)) bs * k.
Proof.
  intros each images. induction each as [|p [t at_t u at_u] bs _ IH]; [apply Nat.le_refl|].
  cbn [map sum_sizes fold_right fst snd] in *.
  apply sum_costs_scale; [apply sum_costs_scale; auto|exact IH].
Qed.

Local Lemma prefix_charge_scales e own own' prefix prefix' :
  own' <= own * k -> prefix' <= prefix * k ->
  entry_prefix_charge_basis e own' prefix' <= entry_prefix_charge_basis e own prefix * k.
Proof.
  intros subject earlier. destruct e; cbn [entry_prefix_charge_basis].
  all: match goal with |- S ?a <= S ?b * k => change (1+a <= (1+b)*k) end.
  all: apply sum_costs_scale; [apply fixed_cost_scales|try assumption].
  apply sum_costs_scale; assumption.
Qed.

Local Lemma entry_list_scales d es f :
  list_all entry entry_scales es -> variables_fit f ->
  signature_prefix_rank (entry_rank cost) (entries (tr_sg V v up f (Sg d es))) <=
  signature_prefix_rank (entry_rank cost) es * k.
Proof.
  intros each images. induction each as [|e at_e es _ IH]; [apply Nat.le_refl|].
  change (signature_prefix_rank (entry_rank cost)
    (tr_entry V v up (up (total entry_size es) f) e :: entries (tr_sg V v up f (Sg d es))) <=
    signature_prefix_rank (entry_rank cost) (e :: es) * k).
  cbn [signature_prefix_rank]. rewrite traversed_prefix_multiplier, traversed_prefix_charge_basis.
  apply sum_costs_scale; [|exact IH].
  apply sum_costs_scale; [apply at_e, lift_fits, images|].
  rewrite <- Nat.mul_assoc. apply Nat.mul_le_mono_l.
  apply prefix_charge_scales; [apply at_e, lift_fits, images|exact IH].
Qed.

Local Lemma natural_reserve_scales a b :
  a <= b * k -> natural_family_reserve a <= natural_family_reserve b * k.
Proof.
  intro below. unfold natural_family_reserve. rewrite <- Nat.mul_assoc.
  apply Nat.mul_le_mono_l, sum_costs_scale; [apply fixed_cost_scales|exact below].
Qed.

Local Opaque natural_family_reserve arrow_telescope_multiplier.

Local Ltac solve_scale :=
  first [solve [assumption]
    | match goal with |- ?n <= ?n * _ => apply fixed_cost_scales end
    | lazymatch goal with
      | |- natural_family_reserve _ <= natural_family_reserve _ * _ => apply natural_reserve_scales; solve_scale
      | |- _ + _ <= (_ + _) * _ => apply sum_costs_scale; solve_scale
      | |- ?scale * _ <= (?scale * _) * _ => rewrite <- Nat.mul_assoc;
          apply Nat.mul_le_mono_l; solve_scale
      | |- term_rank _ (act_tm (up _ _) _) <= _ => eapply lift_fits; solve_scale
      end
    | solve [eapply term_list_scales; [eassumption|solve [auto using lift_fits]]]
    | solve [eapply face_list_scales; eassumption]
    | solve [eapply entry_list_scales; eassumption]
    | solve [eauto 3 using lift_fits]].

Lemma syntax_costs_scale :
  (forall A, costs_scale (type_rank cost) act_ty A) /\
  (forall t, term_scales t) /\
  (forall E, costs_scale (telescope_rank cost) (tr_tel V v up) E) /\
  (forall P, costs_scale (signature_rank cost) (tr_sg V v up) P) /\
  (forall e, entry_scales e) /\
  (forall w, costs_scale (value_rank cost) (tr_value V v up) w) /\
  (forall F, costs_scale (family_rank cost) (tr_fam V v up) F) /\
  (forall M, costs_scale (motive_rank cost) (tr_motive V v up) M) /\
  (forall w, costs_scale (motive_value_rank cost) (tr_motive_value V v up) w).
Proof.
  apply syntax_ind; unfold costs_scale in *; intros.
  all: cbn [tr_ty tr_tm tr_tel tr_entry tr_value tr_fam tr_motive tr_motive_value
    type_rank term_rank telescope_rank signature_rank entry_rank value_rank
    family_rank motive_rank motive_value_rank] in |- *.
  (* Keep recursive calls named after reducing the constructor cases. *)
  all: fold (tr_ty V v up) (tr_tm V v up) (tr_tel V v up) (tr_entry V v up)
    (tr_value V v up) (tr_fam V v up) (tr_motive V v up) (tr_motive_value V v up).
  all: fold (type_rank cost) (term_rank cost) (telescope_rank cost) (signature_rank cost)
    (entry_rank cost) (value_rank cost) (family_rank cost) (motive_rank cost)
    (motive_value_rank cost).
  all: rewrite ?length_map, ?(checker_telescope_scale_tr V v up).
  all: cbn [sum_sizes fold_right map fst snd] in |- *.
  all: try solve [solve_scale].
  all: try solve [rewrite Nat.mul_1_l; apply H].
  all: try solve [apply sum_costs_scale; [apply fixed_cost_scales|now eapply entry_list_scales]].
  Unshelve.
  all: first [exact First|assumption].
Qed.
End Scale.

Local Lemma renaming_cost_bounds cost :
  (forall t f, term_rank cost (ren f t) <= term_rank cost t) /\
  (forall A f, type_rank cost (ren_ty f A) <= type_rank cost A) /\
  (forall e m, entry_rank cost (lower_entry m e) <= entry_rank cost e).
Proof.
  pose proof (@syntax_costs_scale cost 1 (Nat.le_refl 1) (nat -> nat) (fun f i => var (f i)) up_ren
    (fun _ _ _ _ => Nat.le_refl 1)) as (ty_scale & tm_scale & _ & _ & entry_scale & _).
  repeat split; intros.
  - pose proof (tm_scale t f (fun _ => Nat.le_refl 1)) as below.
    rewrite Nat.mul_1_r in below. exact below.
  - pose proof (ty_scale A f (fun _ => Nat.le_refl 1)) as below.
    rewrite Nat.mul_1_r in below. exact below.
  - pose proof (entry_scale e (fun n => m - 1 - n) (fun _ => Nat.le_refl 1)) as below.
    rewrite Nat.mul_1_r in below. exact below.
Qed.

Lemma weakening_term_rank cost m t : term_rank cost (wk m t) <= term_rank cost t.
Proof. exact (Logic.proj1 (renaming_cost_bounds cost) t (Nat.add m)). Qed.

Lemma weakening_type_rank cost m A : type_rank cost (wk_ty m A) <= type_rank cost A.
Proof. exact (Logic.proj1 (Logic.proj2 (renaming_cost_bounds cost)) A (Nat.add m)). Qed.

Local Lemma lifted_substitution_images_fit cost k width f :
  1 <= k -> (forall i, term_rank cost (f i) <= k) ->
  forall i, term_rank cost (up_sub width f i) <= k.
Proof.
  intros positive fits i. unfold up_sub. destruct (i <? width); [exact positive|].
  eapply Nat.le_trans; [apply weakening_term_rank|apply fits].
Qed.

Lemma substituted_term_rank cost k t f :
  1 <= k -> (forall i, term_rank cost (f i) <= k) ->
  term_rank cost (sub f t) <= term_rank cost t * k.
Proof.
  intros positive fits.
  exact (Logic.proj1 (Logic.proj2 (@syntax_costs_scale cost k positive (nat -> tm)
    (fun f i => f i) up_sub (fun width f => lifted_substitution_images_fit cost k width f positive)))
    t f fits).
Qed.

Lemma argument_at_rank cost args i :
  term_rank cost (at_ args i) <= 1 + arguments_rank cost args.
Proof.
  unfold at_. destruct (Nat.lt_ge_cases i (length args)) as [inside|outside].
  - pose proof (member_size_le_sum (term_rank cost) _ args (nth_In args (var (i - length args)) inside)) as lower.
    unfold arguments_rank. lia.
  - rewrite nth_overflow by exact outside. change (1 <= 1 + arguments_rank cost args). lia.
Qed.

Lemma substituted_type_rank cost k A f :
  1 <= k -> (forall i, term_rank cost (f i) <= k) ->
  type_rank cost (sub_ty f A) <= type_rank cost A * k.
Proof.
  intros positive fits.
  exact (Logic.proj1 (@syntax_costs_scale cost k positive (nat -> tm)
    (fun f i => f i) up_sub (fun width f => lifted_substitution_images_fit cost k width f positive))
    A f fits).
Qed.

Lemma substituted_signature_rank cost k P f :
  1 <= k -> (forall i, term_rank cost (f i) <= k) ->
  signature_rank cost (sub_sg f P) <= signature_rank cost P * k.
Proof.
  intros positive fits.
  pose proof (@syntax_costs_scale cost k positive (nat -> tm)
    (fun f i => f i) up_sub (fun width f => lifted_substitution_images_fit cost k width f positive))
    as (_ & _ & _ & signature_scale & _).
  exact (signature_scale P f fits).
Qed.

Lemma lowered_entry_rank cost width e : entry_rank cost (lower_entry width e) <= entry_rank cost e.
Proof. exact (Logic.proj2 (Logic.proj2 (renaming_cost_bounds cost)) e width). Qed.
