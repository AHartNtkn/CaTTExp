From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax Pasting GraySupport.
Import ListNotations.

(* The inclusion of the syntax without constants into the syntax over any
   set of names L. It changes no term, so substitution, lookup, pasting and
   the Gray side condition are preserved. *)
Ltac kill := repeat match goal with e : Empty_set |- _ => destruct e end.

Section Embed.
Context {L : Type}.

Fixpoint e_ty (A : Ty Empty_set) : Ty L :=
  match A with
  | star => star
  | arr B t u => arr (e_ty B) (e_tm t) (e_tm u)
  end
with e_tm (t : Tm Empty_set) : Tm L :=
  match t with
  | var i => var i
  | coh D A s => coh (e_ctx D) (e_ty A) (e_sub s)
  | cst k => match k with end
  | former k _ _ => match k with end
  end
with e_ctx (G : Ctx Empty_set) : Ctx L :=
  match G with
  | empty => empty
  | extend G A => extend (e_ctx G) (e_ty A)
  end
with e_sub (s : Sub Empty_set) : Sub L :=
  match s with
  | sub_empty => sub_empty
  | sub_extend s t => sub_extend (e_sub s) (e_tm t)
  end.

Lemma e_len G : len (e_ctx G) = len G.
Proof. induction G; cbn; congruence. Qed.

Lemma e_sub_len s : sub_len L (e_sub s) = sub_len Empty_set s.
Proof. induction s; cbn; congruence. Qed.

Lemma e_lookup G i : lookup (e_ctx G) i = option_map e_ty (lookup G i).
Proof.
  induction G; cbn; [reflexivity|]. rewrite e_len.
  destruct (Nat.eqb i (len G)); [reflexivity|exact IHG].
Qed.

Lemma e_sub_lookup s i : sub_lookup L (e_sub s) i = e_tm (sub_lookup Empty_set s i).
Proof.
  induction s; cbn; [reflexivity|]. rewrite e_sub_len.
  destruct (Nat.eqb i (sub_len Empty_set s)); [reflexivity|exact IHs].
Qed.

Lemma e_subst r :
  (forall A, e_ty (subst_ty A r) = subst_ty (e_ty A) (e_sub r)) /\
  (forall t, e_tm (subst_tm Empty_set t r) = subst_tm L (e_tm t) (e_sub r)) /\
  (forall G : Ctx Empty_set, True) /\
  (forall s, e_sub (compose Empty_set s r) = compose L (e_sub s) (e_sub r)).
Proof.
  apply syntax_ind; intros; kill; cbn; try congruence; auto.
  symmetry. apply e_sub_lookup.
Qed.

Lemma e_subst_ty A r : e_ty (subst_ty A r) = subst_ty (e_ty A) (e_sub r).
Proof. apply e_subst. Qed.

Lemma e_dim A : dim L (e_ty A) = dim Empty_set A.
Proof. induction A; cbn; congruence. Qed.

Lemma e_dangling G x A : dangling G x A -> dangling (e_ctx G) x (e_ty A).
Proof.
  induction 1 as [|G x A _ IH|G f A x y _ IH].
  - exact pss.
  - cbn. rewrite <- e_len. exact (pse _ _ _ IH).
  - exact (psd _ _ _ _ _ IH).
Qed.

Lemma e_pasting G : pasting G -> pasting (e_ctx G).
Proof. intros [G0 x d]. exact (ps _ x (e_dangling _ _ _ d)). Qed.

(* The Gray side condition reads no constant. *)
Lemma e_endpoints A : endpoints (e_ty A) =
  option_map (fun p => (e_tm (fst p), e_tm (snd p))) (endpoints A).
Proof.
  induction A as [|B IH t u]; [reflexivity|].
  destruct B; [reflexivity|]. exact IH.
Qed.

Lemma e_var_at t i : var_at (e_tm t) i = var_at t i.
Proof. destruct t; kill; reflexivity. Qed.
Lemma e_variable_endpoints G v : variable_endpoints (e_ctx G) v = variable_endpoints G v.
Proof.
  unfold variable_endpoints. rewrite e_lookup. destruct (lookup G v) as [A|]; [|reflexivity]. cbn [option_map]. rewrite e_endpoints.
  destruct (endpoints A) as [[t u]|]; [|reflexivity]. destruct t; kill; [|reflexivity]. destruct u; kill; reflexivity.
Qed.
Lemma e_hom_degree G v : hom_degree (e_ctx G) v = hom_degree G v.
Proof. unfold hom_degree. rewrite e_lookup. destruct (lookup G v) as [A|]; [|reflexivity]. cbn [option_map]. now rewrite e_dim. Qed.
Lemma e_coordinate_face G b v w : coordinate_face (e_ctx G) b v w = coordinate_face G b v w.
Proof.
  unfold coordinate_face. rewrite e_lookup. destruct (lookup G v) as [[|[|B a c] t u]|]; try reflexivity. destruct t; kill; [|reflexivity]. destruct u; kill; reflexivity.
Qed.
Lemma e_tensor_boundary G w : forall b, tensor_boundary (e_ctx G) b w = tensor_boundary G b w.
Proof. induction w as [|v w IH]; intros b; [reflexivity|]. cbn [tensor_boundary]. now rewrite e_coordinate_face, e_hom_degree, IH. Qed.
Lemma e_steps G : steps (e_ctx G) = steps G.
Proof. unfold steps. rewrite e_len. apply flat_map_ext. intros v. now rewrite e_variable_endpoints, e_hom_degree. Qed.
Lemma e_in_order G : in_order (e_ctx G) = in_order G /\ forall A, in_order (e_ctx (extend G A)) = in_order (extend G A).
Proof.
  induction G as [|G [IH step] B]; [split; [reflexivity|intros A; reflexivity]|]. split; [exact (step B)|]. intros [|C t u]; [exact (step B)|].
  destruct t; kill; [|exact (step B)]. cbn. now rewrite IH, e_len.
Qed.
Lemma e_later G rs xs : forall ys b, later (e_ctx G) rs b xs ys = later G rs b xs ys.
Proof. induction xs as [|x xs IH]; intros [|y ys] b; try reflexivity. cbn [later]. now rewrite e_hom_degree, IH. Qed.
Lemma e_last_first G l : last_first (e_ctx G) l = last_first G l.
Proof.
  unfold last_first, ranks. rewrite (proj1 (e_in_order G)), e_len. cbv zeta. induction l as [|w l IH]; [reflexivity|]. cbn [fold_right]. rewrite IH. generalize (fold_right (insert G (map (fun v => match position v (in_order G) with Some i => i | None => 0 end) (seq 0 (len G)))) [] l) as m.
  induction m as [|v m IHm]; [reflexivity|]. cbn [insert]. now rewrite e_later, IHm.
Qed.
Lemma e_generators G x y k : generators (e_ctx G) x y k = generators G x y k.
Proof. unfold generators. now rewrite e_steps, e_len. Qed.
Lemma e_only_cell G A t u st su : only_cell (e_ctx G) (e_ty A) (e_tm t) (e_tm u) st su = only_cell G A t u st su.
Proof.
  destruct A as [|B a b].
  - destruct t; kill; [|reflexivity]. destruct u; kill; [|reflexivity]. cbn [e_tm e_ty only_cell]. now rewrite e_generators.
  - unfold only_cell. change (e_ty (arr B a b)) with (arr (e_ty B) (e_tm a) (e_tm b)). cbv iota. change (arr (e_ty B) (e_tm a) (e_tm b)) with (e_ty (arr B a b)). rewrite e_endpoints, e_dim.
    destruct (endpoints (arr B a b)) as [[p q]|]; [|reflexivity]. cbn [option_map fst snd]. destruct p; kill; [|reflexivity]. destruct q; kill; [|reflexivity]. cbn [e_tm].
    unfold one_chain. rewrite e_generators, e_last_first.
    rewrite (map_ext (gen_of (e_ctx G)) (gen_of G)); [reflexivity|]. intros w. unfold gen_of. now rewrite !e_tensor_boundary.
Qed.

Lemma ts_arr {K} (B : Ty K) x y : type_support (arr B x y) =
  match B with star => [] | arr _ _ _ => type_support B ++ top_support x ++ top_support y end.
Proof. reflexivity. Qed.

Lemma top_coh {K} (D : Ctx K) B u v s : top_support (coh D (arr B u v) s) = image_support (sub_tops s) (value_between D B u v).
Proof. reflexivity. Qed.

Lemma tops_extend {K} (s : Sub K) t : sub_tops (sub_extend s t) = sub_tops s ++ [top_support t].
Proof. reflexivity. Qed.

Fixpoint e_type_support A : type_support (e_ty A) = type_support A
with e_top_support t : top_support (e_tm t) = top_support t
with e_sub_tops s : sub_tops (e_sub s) = sub_tops s.
Proof.
  - destruct A as [|B x y]; [reflexivity|].
    change (e_ty (arr B x y)) with (arr (e_ty B) (e_tm x) (e_tm y)).
    rewrite !ts_arr, (e_type_support B), (e_top_support x), (e_top_support y).
    destruct B; reflexivity.
  - destruct t as [i|D A s|k|k ix s]; [reflexivity| |destruct k|destruct k].
    destruct A as [|B u v]; [reflexivity|].
    change (e_tm (coh D (arr B u v) s)) with (coh (e_ctx D) (arr (e_ty B) (e_tm u) (e_tm v)) (e_sub s)).
    rewrite !top_coh, (e_sub_tops s). unfold value_between. now rewrite e_only_cell, (e_top_support u), (e_top_support v).
  - destruct s as [|r t]; [reflexivity|].
    change (e_sub (sub_extend r t)) with (sub_extend (e_sub r) (e_tm t)).
    rewrite !tops_extend, (e_sub_tops r), (e_top_support t). reflexivity.
Qed.

Lemma e_gray_side G A t u : gray_side (e_ctx G) (e_ty A) (e_tm t) (e_tm u) = gray_side G A t u.
Proof.
  unfold gray_side, gray_operation. now rewrite e_only_cell, !e_top_support.
Qed.

End Embed.
