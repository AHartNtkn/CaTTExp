(* The usual cell at p of a family of Design/OverSort.v, from which its square is made, written out, with its substitution and scope
   (S151). The step from it to [square], one more cell around it, is not done here.

   At the map p : E → X of a carrier X over ⋆ both ends are carriers, so S(h) and T(h) are components of the morphism, and the
   usual form of its cell ([usual_x]) is one expression in the components ([usual_at]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Core.StructuresNatural.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Typing Core.Subst Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.StructuresExamples Core.StructuresSubst Design.OverSort Design.OverSortSubst.
Import ListNotations.
Module N := Core.StructuresNatural.
Local Notation v := (@var name).
Local Notation same := Kernel.bare_same. Local Notation mm := Kernel.multimap.
Lemma sort_take q n (E : Ctx name) k : k < n -> sort_at q E k = true -> sort_at q (Brep.take n E) k = true.
Proof. intros l h. unfold sort_at in *. now rewrite N.lookup_take. Qed.
Lemma classify_carrier q E k : sort_at q E k = true -> classify q E (v k) = Some (p_sort k).
Proof. intros h. unfold classify. cbn [classify_f Structures.classify]. now rewrite h. Qed.
Lemma shat_carrier q E on src tgt hm hc k : sort_at q E k = true -> shat_x q E on src tgt hm hc (v k) = Some (hm k).
Proof. intros h. unfold shat_x, shat_e. cbn [fun_value args_of]. now rewrite classify_carrier. Qed.
Lemma one_cell_carrier q E on k : sort_at q E k = true -> one_cell_x q E on (v k) = None.
Proof. intros h. unfold one_cell_x, one_cell_e. cbn [fun_value args_of]. now rewrite classify_carrier. Qed.
Local Notation st_ k f q i := (n_st (mk_st k f q i)).
Lemma comp_scope m a b f c g : forallb (tm_in m) [a; b; f; c; g] = true -> tm_in m (comp a b f c g : Tm name) = true.
Proof. cbn. rewrite !andb_true_iff. intros (? & ? & ? & ? & ? & _). repeat split; assumption. Qed.
Lemma one_scope m a : tm_in m a = true -> tm_in m (one a : Tm name) = true. Proof. intros h. cbn. now rewrite h. Qed.
Section Map.
Context (q : nat) (E : Ctx name) (x : nat).
Hypothesis sX : sort_at q E x = true. Hypothesis sEl : sort_at q E (S x) = true.
Local Notation e := (2 + x). Local Notation n := (3 + x).
Local Notation A := (arr star (v (S x)) (v x)).
Lemma whisk_map F on src tgt hm hc c : sort_at q F (S x) = true ->
  whisk_x q F on src tgt hm hc A c = comp (subst_tm (v (S x)) src) (subst_tm (v (S x)) tgt) (hm (S x)) (subst_tm (v x) tgt) c.
Proof. intros h. unfold whisk_x. cbn [cshape_of tower]. now rewrite shat_carrier. Qed.
Lemma ctype_map F on src tgt hm hc : ctype_x q F on src tgt hm hc A = arr star (subst_tm (v (S x)) src) (subst_tm (v x) tgt).
Proof. reflexivity. Qed.
Definition map_head F : Data name := d_ctx (Brep.take e F) [] (d_ty (arr star (subst_tm (v (S x)) (ids e)) (subst_tm (v x) (tsub q e))) d_nil).
Lemma head_map F on : nat_head_x q F on e A = map_head F. Proof. reflexivity. Qed.
Section Usual.
Context (ones : nat -> Tm name) (src tgt : Sub name) (hm hc : nat -> Tm name).
Let Ee := Brep.take n E. Let i k := subst_tm (v k) (ids n). Let t k := subst_tm (v k) (tsub q n). Let one_ k : Tm name := one (v k). Let h := hvx q Ee n.
Let nat_ d s : Tm name := former (st_ s_nat true q 0) d s.
Definition p_one : Tm name := comp (i (S x)) (i (S x)) (one (v (S x))) (i x) (v e).
Definition p_here : Tm name := nat_ (map_head Ee) (prefix_x q Ee e (ids n) (ids n) one_ ones p_one).
Definition p_beta : Tm name := former (st_ s_nat_beta true q 0) (map_head Ee) (sub_extend (ids e) p_one).
Definition p_index : Data name := d_ctx Ee [] (d_ty (eqv (arr star (i (S x)) (t x))
  (nat_ (map_head Ee) (prefix_x q Ee e (ids n) (tsub q n) h h p_one)) (comp (v (S x)) (v x) (v e) (t x) (h x))) d_nil).
Definition p_start : Tm name := trans_eq n_cell (v (S x)) (v x) p_here p_one (comp (v (S x)) (v x) (v e) (v x) (one (v x))) p_beta
  (unit_swap_at n_cell (Some (one (v (S x)))) (Some (one (v x))) None None (v (S x)) (v x) (v e)).
Definition usual_at (first cell : Tm name) : Tm name :=
  let s k := subst_tm (v k) src in let t k := subst_tm (v k) tgt in
  back_eq n_cell (s (S x)) (t x) (comp (s (S x)) (s x) (s e) (t x) (hm x)) first (comp (s (S x)) (t (S x)) (hm (S x)) (t x) (t e)) 
    (nat_ p_index (prefix_x q Ee n src tgt hm hc (subst_tm p_start src))) cell.
Definition p_first : Tm name := let s k := subst_tm (v k) src in
  nat_ (map_head E) (prefix_x q E e src tgt hm hc (comp (s (S x)) (s (S x)) (one (s (S x))) (s x) (s e))).
Theorem usual_map : usual_x q E e A ones src tgt hm hc = usual_at p_first (hc e).
Proof.
  assert (a : sort_at q Ee x = true) by (apply sort_take; [lia|exact sX]). assert (b : sort_at q Ee (S x) = true) by (apply sort_take; [lia|exact sEl]).
  unfold usual_x. change (S (S (S x))) with n. fold Ee. cbv zeta. rewrite !head_map, !whisk_map, !ctype_map, !shat_carrier, !one_cell_carrier by assumption. reflexivity.
Qed.
End Usual.
Lemma in_ids m k : k < m -> subst_tm (v k) (ids m) = v k. Proof. intros l. cbn [subst_tm]. now apply ids_lookup. Qed.
Hypothesis qx : q <= x.
Lemma p_one_eq : p_one = comp (v (S x)) (v (S x)) (one (v (S x))) (v x) (v e). Proof. unfold p_one. now rewrite !in_ids by lia. Qed.
Lemma ids_in_ m k : m <= k -> sub_in k (@ids name m) = true.
Proof. induction m as [|m IH]; intros l; [reflexivity|]. cbn [ids sub_in tm_in]. rewrite IH by lia. apply Nat.ltb_lt. lia. Qed.
Lemma start_in ones : (forall k, q <= k < e -> tm_in n (ones k) = true) -> tm_in n (p_start ones) = true.
Proof.
  intros io. assert (lt : forall k, k < n -> tm_in n (v k) = true) by (intros k l; now apply Nat.ltb_lt).
  assert (p1 : tm_in n (p_one) = true) by (rewrite p_one_eq; apply comp_scope; cbn [forallb]; rewrite one_scope, !lt by (try apply lt; lia); reflexivity).
  apply trans_scope. cbn [forallb]. rewrite p1, !lt by lia. rewrite !andb_true_iff. repeat split.
  - unfold p_here. cbn [tm_in]. apply (prefix_x_scope q e) ; try lia; try (rewrite ids_len; lia); try (apply ids_in_; lia); try exact p1; [|exact io].
    intros k l. apply one_scope, lt. lia.
  - apply comp_scope. cbn [forallb]. now rewrite one_scope, !lt by (try apply lt; lia).
  - unfold p_beta. cbn [tm_in sub_in]. rewrite p1, ids_in_ by lia. reflexivity.
  - apply swap_scope; cbn [opt_in forallb]; try exact I; try (apply one_scope, lt; lia). now rewrite !lt by lia.
Qed.
Section Move.
Context (ones : nat -> Tm name) (src tgt s : Sub name) (hm hc hm' hc' : nat -> Tm name).
Hypothesis l_src : n <= sub_len src. Hypothesis l_tgt : n <= sub_len tgt.
Hypothesis fixed : forall k, k < q -> sub_lookup s k = v k.
Hypothesis hm_s : forall k, q <= k < n -> subst_tm (hm k) s = hm' k.
Hypothesis hc_s : forall k, q <= k < n -> subst_tm (hc k) s = hc' k.
Hypothesis io : forall k, q <= k < e -> tm_in n (ones k) = true.
Lemma src_at k : k < n -> sub_lookup (compose src s) k = subst_tm (sub_lookup src k) s. Proof. intros l. apply lookup_compose. lia. Qed.
Lemma tgt_at k : k < n -> sub_lookup (compose tgt s) k = subst_tm (sub_lookup tgt k) s. Proof. intros l. apply lookup_compose. lia. Qed.
Lemma first_subst : subst_tm (p_first src tgt hm hc) s = p_first (compose src s) (compose tgt s) hm' hc'.
Proof.
  unfold p_first. cbv zeta. cbn [subst_tm]. rewrite !src_at by lia.
  rewrite (prefix_x_subst q n E src tgt hm hc l_src l_tgt ltac:(lia) s hm' hc' fixed hm_s hc_s) by lia. reflexivity.
Qed.
Theorem usual_subst a b : subst_tm (usual_at ones src tgt hm hc a b) s = usual_at ones (compose src s) (compose tgt s) hm' hc' (subst_tm a s) (subst_tm b s).
Proof.
  unfold usual_at. cbv zeta. cbn [subst_tm]. rewrite !src_at, !tgt_at by lia. rewrite <- (hm_s x), <- (hm_s (S x)) by lia.
  rewrite <- (tm_assoc (p_start ones) src s) by exact (tm_more _ _ _ l_src (start_in _ io)).
  rewrite <- (prefix_x_subst q n (Brep.take n E) src tgt hm hc l_src l_tgt ltac:(lia) s hm' hc' fixed hm_s hc_s) by lia. reflexivity.
Qed.
End Move.
Section Scope.
Context (ones : nat -> Tm name) (src tgt : Sub name) (hm hc : nat -> Tm name) (m : nat).
Hypothesis l_src : n <= sub_len src. Hypothesis l_tgt : n <= sub_len tgt.
Hypothesis i_src : sub_in m src = true. Hypothesis i_tgt : sub_in m tgt = true. Hypothesis qm : q <= m.
Hypothesis i_hm : forall k, q <= k < n -> tm_in m (hm k) = true.
Hypothesis i_hc : forall k, q <= k < n -> tm_in m (hc k) = true.
Hypothesis io : forall k, q <= k < e -> tm_in n (ones k) = true.
Lemma src_in k : k < n -> tm_in m (subst_tm (v k) src) = true. Proof. intros l. apply tm_scope; [apply Nat.ltb_lt; lia|exact i_src]. Qed.
Lemma tgt_in k : k < n -> tm_in m (subst_tm (v k) tgt) = true. Proof. intros l. apply tm_scope; [apply Nat.ltb_lt; lia|exact i_tgt]. Qed.
Lemma first_in : tm_in m (p_first src tgt hm hc) = true.
Proof.
  unfold p_first. cbv zeta. cbn [tm_in]. apply (prefix_x_scope q n); auto; try lia. apply comp_scope. cbn [forallb]. now rewrite one_scope, !src_in by (try apply src_in; lia).
Qed.
Lemma back_scope k a b c d f g h : forallb (tm_in k) [a; b; c; d; f; g; h] = true -> tm_in k (back_eq n_cell a b c d f g h : Tm name) = true.
Proof. cbn. rewrite !andb_true_iff. intros (? & ? & ? & ? & ? & ? & ? & _). repeat split; assumption. Qed.
Theorem usual_in a b : tm_in m a = true -> tm_in m b = true -> tm_in m (usual_at ones src tgt hm hc a b) = true.
Proof.
  intros ia ib. unfold usual_at. cbv zeta. apply back_scope. cbn [forallb]. rewrite ia, ib, !comp_scope, src_in, tgt_in by (try lia; cbn [forallb]; now rewrite !src_in, !tgt_in, i_hm by lia).
  cbn [tm_in]. rewrite (prefix_x_scope q n); auto; try lia. apply tm_scope; [|exact i_src]. exact (tm_more _ _ _ l_src (start_in _ io)).
Qed.
End Scope.
End Map.
Print Assumptions usual_in.
Print Assumptions usual_subst.
