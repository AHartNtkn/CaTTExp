(* The fuel wsize is enough for wty and wtm (PlanarTree.v): any two fuels at least the size give the same
   result, so word_reading does not depend on a budget (ledger S145; written by the review of PR 4184) *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Contract Core.Multimap Core.PlanarTree.
Import ListNotations.
Section F.
Context {K : Type} (rule_ : coh_name -> K) (same : K -> K -> bool) (view_ : K -> option mm_name).
Local Abbreviation zty := (@Generic.wsize_ty K). Local Abbreviation ztm := (@Generic.wsize_tm K).
Local Abbreviation zsub := (@Generic.wsize_sub K). Local Abbreviation zctx := (@Generic.wsize_ctx K). Local Abbreviation zdata := (@Generic.wsize_data K).
Lemma pos : (forall A, 1 <= zty A) /\ (forall t, 1 <= ztm t) /\ (forall G, 1 <= zctx G) /\ (forall s, 1 <= zsub s) /\ (forall d, 1 <= zdata d).
Proof. apply syntax_data_ind; intros; simpl; lia. Qed.
Lemma look s i : ztm (sub_lookup s i) <= zsub s.
Proof. induction s as [|s IH t]; simpl; [lia|]. destruct (Nat.eqb _ _); lia. Qed.
Lemma in_sub s : forall i a, nth_error (sub_terms s) i = Some a -> ztm a <= zsub s.
Proof.
  induction s as [|s IH t]; intros i a e; [destruct i; discriminate|]. cbn [sub_terms] in e. simpl.
  destruct (Nat.lt_ge_cases i (length (sub_terms s))) as [l|g].
  - rewrite nth_error_app1 in e by exact l. specialize (IH _ _ e). lia.
  - rewrite nth_error_app2 in e by exact g. destruct (i - _) as [|[|]]; cbn in e; try discriminate. injection e as <-. lia.
Qed.
Lemma in_ctx G i A : lookup G i = Some A -> zty A <= zctx G.
Proof. induction G as [|G IH B]; simpl; [discriminate|]. destruct (Nat.eqb _ _); [intros [= <-]; lia|]. intros e. specialize (IH e). lia. Qed.
(* substitution adds at most the size of the substitution, less one *)
Lemma sub_size s : (forall A, S (zty (subst_ty A s)) <= zty A + zsub s) /\ (forall t, S (ztm (subst_tm t s)) <= ztm t + zsub s) /\
  (forall r, S (zsub (compose r s)) <= zsub r + zsub s).
Proof.
  pose proof (proj1 (proj2 (proj2 (proj2 pos))) s) as p.
  assert (h : (forall A, S (zty (subst_ty A s)) <= zty A + zsub s) /\ (forall t, S (ztm (subst_tm t s)) <= ztm t + zsub s) /\ (forall G : Ctx K, True) /\
    (forall r, S (zsub (compose r s)) <= zsub r + zsub s) /\ (forall d : Data K, True)).
  { apply syntax_data_ind; intros; try exact I; simpl; try lia. match goal with |- context [sub_lookup s ?i] => pose proof (look s i) end; lia. }
  tauto.
Qed.

Local Abbreviation wty := (Generic.wty rule_ same view_). Local Abbreviation wtm := (Generic.wtm rule_ same view_).
Lemma all_ext {A B : Type} (f g : A -> option B) l : (forall x, In x l -> f x = g x) -> Generic.all_some (map f l) = Generic.all_some (map g l).
Proof. intros h. f_equal. now apply map_ext_in. Qed.
Lemma in_entries (D : Ctx K) i B : In (i, B) (Multimap.entries D) -> True.
Proof. trivial. Qed.
Theorem enough f : (forall G env B f', zty B <= f -> zty B <= f' -> wty f G env B = wty f' G env B) /\
  (forall G env t f', ztm t <= f -> ztm t <= f' -> wtm f G env t = wtm f' G env t).
Proof.
  induction f as [|f [IHA IHt]]; (split; [intros G env B f' l l'; pose proof (proj1 pos B)|intros G env t f' l l'; pose proof (proj1 (proj2 pos) t)]).
  1,2: exfalso; lia.
  - destruct f' as [|f']; [lia|]. destruct B as [|C a b g|C a b]; [reflexivity|..]; simpl in l, l'; cbn [Generic.wty]; fold wtm; fold wty;
      pose proof (IHA G env C f' ltac:(lia) ltac:(lia)) as e1; pose proof (IHt G env a f' ltac:(lia) ltac:(lia)) as e2; pose proof (IHt G env b f' ltac:(lia) ltac:(lia)) as e3.
    + destruct C, g; rewrite ?e1, ?e2, ?e3; reflexivity.
    + rewrite e1, e2, e3. reflexivity.
  - destruct f' as [|f']; [lia|]. destruct t as [p|D A s|k ix s]; [reflexivity|..]; simpl in l, l'; cbn [Generic.wtm]; fold wty; fold wtm;
      (destruct (Generic.vvalue _ _ _ _ _) eqn:vv; [reflexivity|]).
    + f_equal. apply all_ext. intros [i B] _. pose proof (proj1 pos A). pose proof (proj1 (proj2 (proj2 pos)) D).
      assert (arg : forall i t, nth_error (sub_terms s) i = Some t -> wtm f G env t = wtm f' G env t).
      { intros j u e. pose proof (in_sub s j u e). apply IHt; lia. }
      destruct B as [|C a b g|C a b].
      * destruct (find _ _) as [[j [|C a b g|C a b]]|]; try reflexivity. destruct C, a as [a| |], b as [b| |], g; try reflexivity.
        pose proof (proj1 (sub_size s) (arr star (var a) (var b))) as sz. simpl in sz. rewrite (IHA G env _ f'); [reflexivity|simpl; lia..].
      * destruct (nth_error _ _) eqn:e; [now apply (arg i)|reflexivity].
      * destruct (nth_error _ _) eqn:e; [now apply (arg i)|reflexivity].
    + destruct ix as [|D ms [|? ? ?|A d|? ?|? ?]|? ?|? ?|? ?]; try reflexivity. destruct ms; [|reflexivity]. destruct (Generic.is_plain _ _ _); [|reflexivity]. simpl in l, l'.
      cbv zeta. destruct (Generic.wparts_of view_ D) as [pD|]; [|reflexivity].
      assert (arg : forall i t, nth_error (sub_terms s) i = Some t -> wtm f G env t = wtm f' G env t).
      { intros j u e. pose proof (in_sub s j u e). apply IHt; lia. }
      assert (ent : forall i B, lookup D i = Some B -> wty f G env (subst_ty B s) = wty f' G env (subst_ty B s) /\ forall e, wty f D e B = wty f' D e B).
      { intros i B e. pose proof (in_ctx D i B e). pose proof (proj1 (sub_size s) B). split; [apply IHA; lia|intros; apply IHA; lia]. }
      match goal with |- match Generic.all_some (map ?F ?l) with _ => _ end = match Generic.all_some (map ?F' ?l) with _ => _ end =>
        replace (Generic.all_some (map F l)) with (Generic.all_some (map F' l)) end.
      2:{ apply all_ext. intros y _. f_equal. destruct (Generic.rep_of view_ D y) as [[n io]|]; [|reflexivity]. destruct (lookup D n) as [Bn|] eqn:e; [|reflexivity].
          destruct (nth_error _ n) as [an|]; [|reflexivity]. rewrite (proj1 (ent n Bn e)). reflexivity. }
      destruct (Generic.all_some _) as [sps|]; [|reflexivity]. destruct (_ && _); [|reflexivity].
      match goal with |- match Generic.all_some (map ?F ?l) with _ => _ end = match Generic.all_some (map ?F' ?l) with _ => _ end =>
        replace (Generic.all_some (map F l)) with (Generic.all_some (map F' l)) end.
      2:{ apply all_ext. intros [j|e] _; [reflexivity|]. destruct (lookup D e) eqn:le; [symmetry; now apply (ent e)|reflexivity]. }
      destruct (Generic.all_some _) as [Ts|]; [|reflexivity]. rewrite (IHA D _ A f') by lia. destruct (wty f' D _ A) as [A'|]; [|reflexivity].
      match goal with |- match Generic.all_some (map ?F ?l) with _ => _ end = match Generic.all_some (map ?F' ?l) with _ => _ end =>
        replace (Generic.all_some (map F l)) with (Generic.all_some (map F' l)) end.
      2:{ apply all_ext. intros [j|e] _; [reflexivity|]. destruct (nth_error (sub_terms s) e) eqn:ne; [symmetry; now apply (arg e)|reflexivity]. }
      reflexivity.
Qed.
End F.
Print Assumptions enough.
