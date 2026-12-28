(* The types of the components of Design/OverSort.v commute with substitution: S(h), S(h) ; c and the type of c at an entry, for a
   substitution s that fixes the parameters. As in Core/StructuresSubst.v for the kernel's rows; what differs is that a morphism has
   components at some entries only ([comps]) and that (nat) is used over an initial part of E that is meant to have whole families ([top_x]; it does not always, S151 (i)).
   There are two hypotheses on the source S of the entry e ([source_ok]). S is not a function object ([fun_value]), and [top_x] of S is
   at most e. That the second follows when S lies over the first e entries is not proved. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Core.StructuresNatural.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Typing Core.Subst Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.StructuresExamples Core.StructuresSubst Design.OverSort.
Import ListNotations.
Module N := Core.StructuresNatural.
Local Notation v := (@var name).
Local Notation same := Kernel.bare_same. Local Notation mm := Kernel.multimap.
Lemma subs_subst l s : compose (subs l) s = subs (map (fun t => subst_tm t s) l).
Proof.
  unfold subs. assert (h : forall r, compose (fold_left (@sub_extend name) l r) s = fold_left (@sub_extend name) (map (fun t => subst_tm t s) l) (compose r s)); [|exact (h sub_empty)].
  induction l as [|t l IH]; intros r; [reflexivity|]. cbn [fold_left map]. now rewrite IH.
Qed.
Lemma subs_in n l : sub_in n (subs l) = forallb (tm_in n) l.
Proof.
  unfold subs. assert (h : forall r, sub_in n (fold_left (@sub_extend name) l r) = sub_in n r && forallb (tm_in n) l); [|exact (h sub_empty)].
  induction l as [|t l IH]; intros r; [now rewrite andb_true_r|]. cbn [fold_left forallb]. rewrite IH. cbn [sub_in]. now rewrite andb_assoc.
Qed.
Section Act.
Context (q e : nat) (E : Ctx name) (src tgt : Sub name) (hm hc : nat -> Tm name).
Hypothesis l_src : e <= sub_len src. Hypothesis l_tgt : e <= sub_len tgt. Hypothesis qe : q <= e.
Lemma in_comps j k : In k (comps q E j) -> q <= k < j.
Proof. unfold comps. intros [h _]%filter_In. apply in_seq in h. lia. Qed.
Lemma sort_part t k : classify q E t = Some (p_sort k) -> t = v k /\ sort_at q E k = true.
Proof.
  unfold classify. cbn [classify_f]. destruct (Structures.classify n_st same mm q E t) as [c|] eqn:c0.
  - intros [= ->]. exact (N.classify_sort _ _ _ _ _ _ _ c0).
  - destruct (_ || _); discriminate.
Qed.
(* the sources of an entry: read by [classify], with their initial part before e *)
Definition source_ok (A : Ty name) : Prop := match cshape_of A with
  | Some (c_op Sr _) | Some (c_cells _ Sr _) => fun_value q E Sr = None /\ top_x q E Sr <= e | _ => True end.
Section Move.
Context (s : Sub name) (hm' hc' : nat -> Tm name).
Hypothesis fixed : forall k, k < q -> sub_lookup s k = v k.
Hypothesis hm_s : forall k, q <= k < e -> subst_tm (hm k) s = hm' k.
Hypothesis hc_s : forall k, q <= k < e -> subst_tm (hc k) s = hc' k.
Lemma prefix_x_subst j p : j <= e -> compose (prefix_x q E j src tgt hm hc p) s = prefix_x q E j (compose src s) (compose tgt s) hm' hc' (subst_tm p s).
Proof.
  intros le. unfold prefix_x. rewrite subs_subst, !map_app, !map_map. cbn [map]. apply (f_equal (fun l : list (Tm name) => subs l)). refine (f_equal2 _ _ (f_equal2 _ _ (f_equal2 _ _ (f_equal2 _ _ eq_refl)))).
  - apply map_ext_in. intros k ik. apply in_seq in ik. cbn [subst_tm]. apply fixed. lia.
  - apply map_ext_in. intros k ik. apply in_seq in ik. cbn [subst_tm]. symmetry. apply lookup_compose. lia.
  - apply map_ext_in. intros k ik. apply in_seq in ik. cbn [subst_tm]. symmetry. apply lookup_compose. lia.
  - apply map_ext_in. intros k ik. apply in_comps in ik. destruct (lookup E k) as [[| |]|]; first [apply hm_s|apply hc_s]; lia.
Qed.
Lemma shat_e_subst t : tm_in e t = true -> top_x q E t <= e -> option_map (fun h => subst_tm h s) (shat_e q E src tgt hm hc t) = shat_e q E (compose src s) (compose tgt s) hm' hc' t.
Proof.
  intros it te. unfold shat_e. destruct (classify q E t) as [[k| |]|] eqn:c; try reflexivity; cbn [option_map].
  - destruct (sort_part _ _ c) as [-> so]. f_equal. apply hm_s. now apply (sort_in q e E).
  - cbn [subst_tm]. rewrite prefix_x_subst by exact te. cbn [subst_tm sub_in]. do 3 f_equal.
    change (subst_tm (one (subst_tm t src)) s) with (one (subst_tm (subst_tm t src) s)). now rewrite tm_assoc by exact (tm_more _ _ _ l_src it).
Qed.
Lemma shat_x_subst on t : fun_value q E t = None -> tm_in e t = true -> top_x q E t <= e ->
  option_map (fun h => subst_tm h s) (shat_x q E on src tgt hm hc t) = shat_x q E on (compose src s) (compose tgt s) hm' hc' t.
Proof. intros nv it te. unfold shat_x. rewrite nv. now apply shat_e_subst. Qed.
Lemma levels_tgt (ds : list (bool * Tm name * Tm name)) : levels_in e ds -> levels_in (sub_len tgt) ds.
Proof. induction 1 as [|[[d u] w] ds [a b] _ IH]; [constructor|]. constructor; [split; now apply (tm_more e)|exact IH]. Qed.
Theorem whisk_x_subst on A c : ty_in e A = true -> source_ok A ->
  subst_tm (whisk_x q E on src tgt hm hc A c) s = whisk_x q E on (compose src s) (compose tgt s) hm' hc' A (subst_tm c s).
Proof.
  intros iA so. unfold whisk_x, source_ok in *. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try reflexivity; destruct so as [nv te].
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. rewrite pre_subst, shat_x_subst, !tm_assoc by first [assumption|eapply tm_more; eassumption]. reflexivity.
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). apply levels_tgt in iD.
    rewrite <- (shat_x_subst on Sr nv iS te). destruct (shat_x q E on src tgt hm hc Sr); cbn [option_map]; [|reflexivity].
    rewrite whiskN_subst by now rewrite ends_dirs, dirs_at_tgt. rewrite ends_subst, at_tgt_subst, !tm_assoc by first [exact iD|eapply tm_more; eassumption]. reflexivity.
Qed.
Theorem ctype_x_subst on A : ty_in e A = true -> source_ok A ->
  subst_ty (ctype_x q E on src tgt hm hc A) s = ctype_x q E on (compose src s) (compose tgt s) hm' hc' A.
Proof.
  intros iA so. unfold ctype_x, source_ok in *. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try reflexivity; destruct so as [nv te].
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. cbn [subst_ty]. now rewrite !tm_assoc by (eapply tm_more; eassumption).
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). apply levels_tgt in iD. cbv zeta.
    rewrite (wtower_subst _ _ _ _ _ _ _ _ _ _ _ (fun x => pre_subst _ _ _ _ x s)). rewrite shat_x_subst, at_tgt_subst by assumption. cbn [subst_ty map]. now rewrite !tm_assoc by (eapply tm_more; eassumption).
Qed.
End Move.
Section Scope.
Context (n : nat).
Hypothesis i_src : sub_in n src = true. Hypothesis i_tgt : sub_in n tgt = true. Hypothesis qn : q <= n.
Hypothesis i_hm : forall k, q <= k < e -> tm_in n (hm k) = true.
Hypothesis i_hc : forall k, q <= k < e -> tm_in n (hc k) = true.
Let at_src t : tm_in e t = true -> tm_in n (subst_tm t src) = true. Proof. intros i. apply tm_scope; [exact (tm_more _ _ _ l_src i)|exact i_src]. Qed.
Let at_tgt_in t : tm_in e t = true -> tm_in n (subst_tm t tgt) = true. Proof. intros i. apply tm_scope; [exact (tm_more _ _ _ l_tgt i)|exact i_tgt]. Qed.
Lemma prefix_x_scope j p : j <= e -> tm_in n p = true -> sub_in n (prefix_x q E j src tgt hm hc p) = true.
Proof.
  intros le ip. unfold prefix_x. rewrite subs_in, !forallb_app. cbn [forallb]. rewrite ip, !andb_true_iff. repeat split; apply forallb_forall; intros x hx; apply in_map_iff in hx as (k & <- & ik).
  - apply in_seq in ik. apply Nat.ltb_lt. lia.
  - apply in_seq in ik. apply at_src, Nat.ltb_lt. lia.
  - apply in_seq in ik. apply at_tgt_in, Nat.ltb_lt. lia.
  - apply in_comps in ik. destruct (lookup E k) as [[| |]|]; first [apply i_hm|apply i_hc]; lia.
Qed.
Lemma shat_x_scope on t : fun_value q E t = None -> tm_in e t = true -> top_x q E t <= e -> opt_in n (shat_x q E on src tgt hm hc t).
Proof.
  intros nv it te. unfold shat_x. rewrite nv. unfold shat_e. destruct (classify q E t) as [[k| |]|] eqn:c; cbn [opt_in]; try exact I.
  - destruct (sort_part _ _ c) as [-> so]. now apply i_hm, (sort_in q e E).
  - cbn [tm_in]. apply prefix_x_scope; [exact te|]. cbn. now rewrite at_src.
Qed.
Lemma tgt_levels_x (ds : list (bool * Tm name * Tm name)) : levels_in e ds -> levels_in n (at_tgt tgt ds).
Proof. induction 1 as [|[[d u] w] ds [a b] _ IH]; [constructor|]. constructor; [split; now apply at_tgt_in|exact IH]. Qed.
Theorem whisk_x_scope on A c : ty_in e A = true -> source_ok A -> tm_in n c = true -> tm_in n (whisk_x q E on src tgt hm hc A c) = true.
Proof.
  intros iA so ic. unfold whisk_x, source_ok in *. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try exact ic; destruct so as [nv te].
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. pose proof (shat_x_scope on _ nv iS te) as ih. destruct (shat_x q E on src tgt hm hc Sr); [|exact ic]. cbn in *. now rewrite at_src, !at_tgt_in, ih, ic.
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). apply tgt_levels_x, ends_in in iD. pose proof (shat_x_scope on _ nv iS te) as ih.
    destruct (shat_x q E on src tgt hm hc Sr); [|exact ic]. cbn [opt_in] in ih. apply whiskN_scope; auto; [now rewrite ends_dirs, dirs_at_tgt|].
    cbn [forallb]. now rewrite at_src, !at_tgt_in, ih.
Qed.
Theorem ctype_x_scope on A : ty_in e A = true -> source_ok A -> ty_in n (ctype_x q E on src tgt hm hc A) = true.
Proof.
  intros iA so. unfold ctype_x, source_ok in *. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try reflexivity; destruct so as [nv te].
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. cbn [ty_in]. now rewrite at_src, at_tgt_in.
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). apply tgt_levels_x in iD. pose proof (shat_x_scope on _ nv iS te) as ih. cbv zeta.
    apply wtower_scope; auto; [constructor|cbn [ty_in]; now rewrite at_src, at_tgt_in|].
    intros x ix. destruct (shat_x q E on src tgt hm hc Sr); [|exact ix]. cbn in *. now rewrite at_src, !at_tgt_in, ih, ix.
Qed.
End Scope.
End Act.

(* The usual form of the cell at an operation f : S → T, and the square of a family. They are used at p : E → X only *)
Lemma post_subst Sa Ta f Tb hT s : subst_tm (post Sa Ta f Tb hT : Tm name) s = post (subst_tm Sa s) (subst_tm Ta s) (subst_tm f s) (subst_tm Tb s) (option_map (fun h => subst_tm h s) hT).
Proof. destruct hT; reflexivity. Qed.
Lemma post_scope n Sa Ta f Tb hT : tm_in n Sa = true -> tm_in n Ta = true -> tm_in n f = true -> tm_in n Tb = true -> opt_in n hT -> tm_in n (post Sa Ta f Tb hT : Tm name) = true.
Proof. intros a b c d h. destruct hT; cbn in *; now rewrite ?a, ?b, ?c, ?d, ?h. Qed.
Lemma trans_scope n (x y a b c p r : Tm name) : forallb (tm_in n) [x; y; a; b; c; p; r] = true -> tm_in n (trans_eq n_cell x y a b c p r) = true.
Proof. cbn. rewrite !andb_true_iff. intros (? & ? & ? & ? & ? & ? & ? & _). repeat split; assumption. Qed.
Lemma swap_scope n (S1 T1 bS bT : option (Tm name)) (Sr Tg f : Tm name) : opt_in n S1 -> opt_in n T1 -> opt_in n bS -> opt_in n bT -> forallb (tm_in n) [Sr; Tg; f] = true ->
  tm_in n (unit_swap_at n_cell S1 T1 bS bT Sr Tg f) = true.
Proof.
  intros a b c d h. cbn in h. rewrite !andb_true_iff in h. destruct h as (x & y & z & _).
  unfold unit_swap_at. destruct S1, T1, bS, bT; cbn in *; now rewrite ?a, ?b, ?c, ?d, ?x, ?y, ?z.
Qed.
Print Assumptions whisk_x_scope.
Print Assumptions ctype_x_subst.
