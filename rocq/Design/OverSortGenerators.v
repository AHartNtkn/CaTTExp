(* In an accepted signature of Design/OverSort.v the first or last structure is one: over a signature that is a
   well-typed context and passes the test, every carrier U_i and every generator has its type. The kernel's own
   table comes first in [star_table]. It can have a row at such a signature only when E is a last signature with entries of the kernel
   only, and then it is the same row ([star_here]). So nothing else is assumed.

   So for a universe the generators at "full" and at each of its entries need no check of their own, and their types, which are large,
   need not be written out. The proof is the same for first and last. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.Desc Core.StructuresExamples Design.OverSort.
Import ListNotations.
Local Notation v := (@var name).
(* A row (form) or (gen) over ⋆ is the one of [star_table]: if the kernel has a row there too, at a last signature with entries of the
   kernel only, it is the same row *)
Lemma star_here first q E k i r : k = s_form \/ k = s_gen -> star_rows (mk_st k first q i) (sig_ix E) = Some r ->
  term_rows name star_table (n_st (mk_st k first q i)) (sig_ix E) = Some r.
Proof.
  intros kk h. cbn [term_rows star_table]. change (term_rows name T (n_st (mk_st k first q i)) (sig_ix E)) with (st_rows n_st n_cell Kernel.bare_same Kernel.multimap (mk_st k first q i) (sig_ix E)).
  destruct (st_rows n_st n_cell Kernel.bare_same Kernel.multimap (mk_st k first q i) (sig_ix E)) as [r'|] eqn:e; [|exact h]. rewrite <- h, <- e.
  unfold st_rows, star_rows, sig_ix in *. destruct k; try (exfalso; destruct kk; discriminate); cbn [s_kind s_first s_q s_i] in *; cbv zeta in *.
  - unfold structure_sig in *. destruct (signature n_st n_cell Kernel.bare_same Kernel.multimap first q E); [|discriminate].
    destruct (any_direction first q E); [|discriminate]. change (sort_at q E i) with (sort_entry q E i) in *. destruct (sort_entry q E i); [reflexivity|discriminate].
  - unfold structure_sig in *. destruct (signature n_st n_cell Kernel.bare_same Kernel.multimap first q E); [|discriminate].
    destruct (lookup E i); [|discriminate]. destruct (any_direction first q E); [|discriminate]. destruct (op_entry q E i); [reflexivity|discriminate].
Qed.
Section Generators.
Context (first : bool) (q : nat) (E : Ctx name).
Hypothesis wE : ok_ctx name star_table E.
Hypothesis accepted_ : any_direction first q E = true.
Let P := Brep.take q E.
Let g j := gen_term n_st first q (sig_ix E) E j.
Let gs n : Sub name := fold_left (fun s j => sub_extend s (g j)) (seq q n) (ids q).
Lemma below_len : q <= len E.
Proof. destruct first; cbn [any_direction] in accepted_; unfold star_signature, last_signature in accepted_; repeat apply andb_true_iff in accepted_ as [accepted_ _]; now apply Nat.leb_le. Qed.
Lemma P_len : len P = q.
Proof. unfold P. apply BrepNatural.take_len, below_len. Qed.
Lemma gs_next n : gs (S n) = sub_extend (gs n) (g (q + n)).
Proof. unfold gs. now rewrite seq_S, fold_left_app. Qed.
Lemma gs_len n : sub_len (gs n) = q + n.
Proof. induction n as [|n IH]; [unfold gs; cbn; rewrite Nat.add_0_r; clear; induction q; cbn; congruence|]. rewrite gs_next. cbn [sub_len]. rewrite IH. lia. Qed.
Lemma gs_more A n m : n <= m -> ty_in (q + n) A = true -> subst_ty A (gs m) = subst_ty A (gs n).
Proof.
  intros l h. induction l as [|m l IH]; [reflexivity|]. rewrite gs_next, (proj1 unused); [exact IH|]. rewrite gs_len.
  exact (proj1 (in_more (q + n) (q + m) ltac:(lia)) A h).
Qed.
Lemma found j A : lookup E j = Some A -> ok_ty name star_table (Brep.take j E) A * (ty_in j A = true).
Proof.
  intros e. pose proof (take_ok star_table (S j) E wE) as w. rewrite (take_next _ _ _ e) in w. inversion w as [|? ? ? d]; subst. split; [exact d|].
  pose proof (ty_scope _ _ _ _ d) as h. pose proof (lookup_below _ _ _ e). now rewrite BrepNatural.take_len in h by lia.
Qed.
Lemma sort_found j A : lookup E j = Some A -> q <= j -> sort_at q E j = match A with star => true | _ => false end.
Proof. intros e l. unfold sort_at. rewrite e. now rewrite (proj2 (Nat.leb_le q j) l). Qed.
Lemma gs_ok n : q + n <= len E -> ok_sub name star_table P (gs n) (Brep.take (q + n) E).
Proof.
  assert (wP : ok_ctx name star_table P) by (apply take_ok; exact wE).
  induction n as [|n IH]; intros l.
  - rewrite Nat.add_0_r. unfold gs. cbn [seq fold_left]. replace (ids q) with (ids (K := name) (len P)) by (now rewrite P_len).
    apply ids_into; [auto|exact wP].
  - destruct (lookup E (q + n)) as [A|] eqn:e.
    2:{ exfalso. assert (h : q + n < len E) by lia. clear -e h. revert e h. generalize (q + n) as k. revert E. intros D. induction D as [|G IH A]; cbn; intros k e h; [lia|]. destruct (Nat.eqb_spec k (len G)); [discriminate|]. apply (IH k e). lia. }
    specialize (IH ltac:(lia)). replace (q + S n) with (S (q + n)) by lia. rewrite (take_next _ _ _ e), gs_next. destruct (found _ _ e) as [dA inA].
    assert (dT : ok_ty name star_table P (subst_ty A (gs n))) by (apply (ty_subst _ _ (Brep.take (q + n) E)); [exact IH|apply (ctx_scope _ star_table); now apply take_ok|exact dA]).
    constructor; [exact IH|]. pose proof below_len as ql.
    assert (full : gen_sub n_st first q (sig_ix E) E = gs (len E - q)) by reflexivity.
    assert (tyA : subst_ty A (gens first q E) = subst_ty A (gs n)) by (unfold gens; rewrite full; apply gs_more; [lia|exact inA]).
    assert (one : subst_ty (subst_ty A (gs n)) (ids q) = subst_ty A (gs n)) by apply (proj1 (subst_ids q)).
    unfold g, gen_term. rewrite e.
    assert (self : ok_sub name star_table P (ids q) P) by (replace (ids q) with (ids (K := name) (len P)) by (now rewrite P_len); apply ids_into; auto).
    pose proof (sort_found _ _ e ltac:(lia)) as so.
    destruct A as [|B a b w|B a b].
    + unfold at_head. change (subst_ty star (gs n)) with (subst_ty (@star name) (ids q)).
      apply (ok_former name star_table P _ _ (mk_row [is_ctx E] P star)).
      * apply star_here; [now left|]. cbn [star_rows s_kind s_q s_i s_first sig_ix]. now rewrite accepted_, so.
      * repeat constructor; assumption.
      * exact self.
    + rewrite <- one, <- tyA. unfold at_head. apply (ok_former name star_table P _ _ (mk_row [is_ctx E] P (subst_ty (arrg B a b w) (gens first q E)))).
      * apply star_here; [now right|]. cbn [star_rows s_kind s_q s_i s_first sig_ix]. unfold op_entry. rewrite e, accepted_. now rewrite (proj2 (Nat.leb_le q (q + n)) ltac:(lia)).
      * rewrite tyA. exact (ok_and _ _ _ _ (ok_is_ty _ _ _ _ wP dT) (ok_and _ _ _ _ (ok_is_ctx _ _ _ wE) (ok_none _ _))).
      * exact self.
    + rewrite <- one, <- tyA. unfold at_head. apply (ok_former name star_table P _ _ (mk_row [is_ctx E] P (subst_ty (eqv B a b) (gens first q E)))).
      * apply star_here; [now right|]. cbn [star_rows s_kind s_q s_i s_first sig_ix]. unfold op_entry. rewrite e, accepted_. now rewrite (proj2 (Nat.leb_le q (q + n)) ltac:(lia)).
      * rewrite tyA. exact (ok_and _ _ _ _ (ok_is_ty _ _ _ _ wP dT) (ok_and _ _ _ _ (ok_is_ctx _ _ _ wE) (ok_none _ _))).
      * exact self.
Qed.
(* υ : Σ[U], over the parameters *)
Theorem generators_ok : ok_sub name star_table P (gens first q E) E.
Proof.
  pose proof below_len as ql. pose proof (gs_ok (len E - q) ltac:(lia)) as d. replace (q + (len E - q)) with (len E) in d by lia.
  now rewrite take_all in d by lia.
Qed.
End Generators.
Print Assumptions generators_ok.
