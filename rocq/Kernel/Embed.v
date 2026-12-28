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

Lemma e_entries G : entries (e_ctx G) = map (fun e => (fst e, e_ty (snd e))) (entries G).
Proof. induction G; cbn; [reflexivity|]. now rewrite IHG, map_app, e_len. Qed.

Lemma e_objects G : objects (e_ctx G) = objects G.
Proof.
  unfold objects. rewrite e_entries. induction (entries G) as [|[v A] rest IH]; [reflexivity|].
  cbn. destruct A; cbn; [now rewrite IH|exact IH].
Qed.

Lemma e_cell_boundary A : cell_boundary (e_ty A) = cell_boundary A.
Proof.
  destruct A as [|B t u]; [reflexivity|]. destruct B; [reflexivity|].
  destruct t; kill; destruct u; kill; reflexivity.
Qed.

Lemma e_entry_cell os v A : entry_cell os (v, e_ty A) = entry_cell os (v, A).
Proof.
  unfold entry_cell. rewrite e_endpoints, e_cell_boundary, e_dim.
  destruct (endpoints A) as [[s t]|]; cbn; [|reflexivity].
  destruct t; kill; reflexivity.
Qed.

Lemma e_cells G : cells (e_ctx G) = cells G.
Proof.
  unfold cells. rewrite e_objects, e_entries, flat_map_concat_map, map_map, <- flat_map_concat_map.
  apply flat_map_ext. intros [v A]. apply e_entry_cell.
Qed.

Lemma e_homs G : homs (e_ctx G) = homs G.
Proof. unfold homs. now rewrite e_cells, e_objects. Qed.

Lemma e_down G xs : down (e_ctx G) xs = down G xs.
Proof. unfold down. now rewrite e_homs, e_cells. Qed.

Lemma e_var_at t i : var_at (e_tm t) i = var_at t i.
Proof. destruct t; kill; reflexivity. Qed.

Lemma e_ends_ok G A : ends_ok (e_ctx G) (e_ty A) = ends_ok G A.
Proof.
  unfold ends_ok. rewrite e_endpoints, e_objects.
  destruct (endpoints A) as [[s t]|]; cbn; [|reflexivity]. now rewrite !e_var_at.
Qed.

Lemma e_variable_full G xs : variable_full (e_ctx G) xs = variable_full G xs.
Proof. unfold variable_full. now rewrite e_objects, e_len. Qed.

Lemma e_coherence_case G A st su :
  coherence_case (e_ctx G) (e_ty A) st su = coherence_case G A st su.
Proof. unfold coherence_case. now rewrite e_ends_ok, !e_down, !e_variable_full. Qed.

Lemma ts_arr {K} (B : Ty K) x y : type_support (arr B x y) =
  match B with star => [] | arr _ _ _ => type_support B ++ top_support x ++ top_support y end.
Proof. reflexivity. Qed.

Lemma top_coh {K} (D : Ctx K) B u v s : top_support (coh D (arr B u v) s) =
  image_support (sub_tops s) (match B with
    | star => top_chain (homs D)
    | arr _ _ _ =>
        if coherence_case D B (top_support u ++ type_support B) (top_support v ++ type_support B)
        then [] else top_chain (homs D)
    end).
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
    rewrite !top_coh, (e_sub_tops s), e_homs, (e_top_support u), (e_top_support v), (e_type_support B).
    destruct B as [|B0 a b]; [reflexivity|]. rewrite e_coherence_case. reflexivity.
  - destruct s as [|r t]; [reflexivity|].
    change (e_sub (sub_extend r t)) with (sub_extend (e_sub r) (e_tm t)).
    rewrite !tops_extend, (e_sub_tops r), (e_top_support t). reflexivity.
Qed.

Lemma e_gray_side G A t u : gray_side (e_ctx G) (e_ty A) (e_tm t) (e_tm u) = gray_side G A t u.
Proof.
  unfold gray_side, gray_coherence, gray_operation, term_support.
  destruct A as [|B x y].
  - cbn [e_ty]. now rewrite e_homs, e_objects, !e_var_at.
  - change (e_ty (arr B x y)) with (e_ty (arr B x y)).
    rewrite !e_top_support, e_type_support, e_coherence_case, e_ends_ok, e_dim, e_homs, !e_down.
    reflexivity.
Qed.

End Embed.
