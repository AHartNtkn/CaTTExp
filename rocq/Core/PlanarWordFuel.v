(* The fuel of the word reading is enough (notes/open-issues.md S140).

   [wty]/[wtm] of Core/PlanarTree.v read a type or a term with a fuel. The input word
   ([word_reading]) gives them [wfuel G A], the largest depth ([ydepth], [cdepth]) of the
   context and the type. Here: at any two fuels at least the depth of what is read, the
   two results are equal ([wty_enough], [wtm_enough]). So no reading is refused, or read
   another way, for want of fuel. Before 2026-12-28 the fuel was 60. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From CaTTExp Require Import Core.Syntax Core.Multimap Core.PlanarTree.
Import ListNotations.

Section Fuel.
Context {K : Type} (rule_ : Contract.coh_name -> K) (same : K -> K -> bool) (view_ : K -> option mm_name).
Local Abbreviation wty := (Generic.wty rule_ same view_).
Local Abbreviation wtm := (Generic.wtm rule_ same view_).
Local Abbreviation ydepth := (@Generic.ydepth K). Local Abbreviation mdepth := (@Generic.mdepth K).
Local Abbreviation cdepth := (@Generic.cdepth K). Local Abbreviation udepth := (@Generic.udepth K).
Local Abbreviation ddepth := (@Generic.ddepth K).

Lemma ydepth_pos A : 1 <= ydepth A. Proof. destruct A; cbn; lia. Qed.
Lemma mdepth_pos t : 1 <= mdepth t. Proof. destruct t; cbn; lia. Qed.
Lemma sub_lookup_depth (s : Sub K) i : mdepth (sub_lookup s i) <= Nat.max 1 (udepth s).
Proof. induction s as [|s IH t]; cbn [sub_lookup udepth]; [cbn; lia|]. destruct (Nat.eqb i (sub_len s)); lia. Qed.
Lemma subst_depth (s : Sub K) :
  (forall A, ydepth (subst_ty A s) <= ydepth A + udepth s) /\ (forall t, mdepth (subst_tm t s) <= mdepth t + udepth s) /\
  (forall r, udepth (compose r s) <= udepth r + udepth s).
Proof.
  apply (syntax_ind K (fun A => ydepth (subst_ty A s) <= ydepth A + udepth s) (fun t => mdepth (subst_tm t s) <= mdepth t + udepth s)
    (fun r => udepth (compose r s) <= udepth r + udepth s)); intros; cbn [subst_ty subst_tm compose Generic.ydepth Generic.mdepth Generic.udepth] in *; try lia.
  pose proof (sub_lookup_depth s i). lia.
Qed.
Lemma lookup_depth (D : Ctx K) n B : lookup D n = Some B -> ydepth B < cdepth D.
Proof. induction D as [|D IH A]; cbn [lookup Generic.cdepth]; [discriminate|]. destruct (Nat.eqb n (len D)); [intros [= <-]; lia|intros e; specialize (IH e); lia]. Qed.
Lemma sub_terms_mdepth (s : Sub K) a : In a (Generic.sub_terms s) -> mdepth a <= udepth s.
Proof. induction s as [|s IH t]; cbn [Generic.sub_terms Generic.udepth]; [intros []|]. rewrite in_app_iff. intros [i|[<-|[]]]; [specialize (IH i)|]; lia. Qed.
Lemma nth_args_depth (s : Sub K) e a : nth_error (Generic.sub_terms s) e = Some a -> mdepth a <= udepth s.
Proof. intros h. apply sub_terms_mdepth. exact (nth_error_In _ _ h). Qed.
Lemma entries_nonempty (D : Ctx K) x : In x (Multimap.entries D) -> 1 <= cdepth D.
Proof. destruct D; cbn; [intros []|lia]. Qed.

(* The arguments that are kept are arguments *)
Lemma sub_terms_args (l : list (Tm K)) : Generic.sub_terms (fold_left (@sub_extend K) l sub_empty) = l.
Proof. induction l as [|a l IH] using rev_ind; [reflexivity|]. rewrite fold_left_app. cbn [fold_left Generic.sub_terms]. now rewrite IH. Qed.
Lemma udepth_bound (s : Sub K) n : (forall a, In a (Generic.sub_terms s) -> mdepth a <= n) -> udepth s <= n.
Proof. induction s as [|s IH t]; cbn [Generic.sub_terms Generic.udepth]; intros h; [lia|]. pose proof (IH (fun a i => h a (in_or_app _ _ _ (or_introl i)))). assert (mdepth t <= n) by (apply h, in_or_app; right; now left). lia. Qed.
Lemma kept_args keep (s : Sub K) ns args : Generic.all_some (map (Generic.kept keep s) ns) = Some args -> forall a, In a args -> In a (Generic.sub_terms s).
Proof.
  revert args. induction ns as [|n ns IH]; cbn [map Generic.all_some]; intros args e a i; [injection e as <-; destruct i|].
  destruct (Generic.kept keep s n) as [b|] eqn:k; [|discriminate]. destruct (Generic.all_some _) as [bs|]; [|discriminate]. injection e as <-.
  destruct i as [<-|i]; [exact (Generic.kept_in _ _ _ _ k)|exact (IH bs eq_refl a i)].
Qed.
Lemma kept_depth keep (s : Sub K) ns args : Generic.all_some (map (Generic.kept keep s) ns) = Some args -> udepth (fold_left (@sub_extend K) args sub_empty) <= udepth s.
Proof. intros e. apply udepth_bound. rewrite sub_terms_args. intros a i. apply sub_terms_mdepth. exact (kept_args keep s ns args e a i). Qed.

Theorem enough f : (forall f' G env B, ydepth B <= f -> ydepth B <= f' -> wty f G env B = wty f' G env B) /\
  (forall f' G env t, mdepth t <= f -> mdepth t <= f' -> wtm f G env t = wtm f' G env t).
Proof.
  induction f as [|f [IHy IHm]]; split; intros f' G env x l l'.
  - pose proof (ydepth_pos x). lia.
  - pose proof (mdepth_pos x). lia.
  - destruct f' as [|f']; [pose proof (ydepth_pos x); lia|].
    destruct x as [|C a b g|C a b]; [reflexivity| |].
    + destruct C as [|C0 a0 b0 g0|C0 a0 b0]; [destruct g; [reflexivity|]|..];
      cbn [Generic.wty]; cbn [Generic.ydepth] in l, l';
      rewrite (IHy f'), (IHm f' _ _ a), (IHm f' _ _ b) by (cbn [Generic.ydepth] in *; lia); reflexivity.
    + cbn [Generic.wty]; cbn [Generic.ydepth] in l, l'.
      rewrite (IHy f'), (IHm f' _ _ a), (IHm f' _ _ b) by lia; reflexivity.
  - destruct f' as [|f']; [pose proof (mdepth_pos x); lia|].
    destruct x as [p|D A s|k ix s]; [reflexivity| |].
    + cbn [Generic.wtm]. destruct (Generic.vvalue rule_ same view_ G (coh D A s)); [reflexivity|]. fold wty wtm.
      cbn [Generic.mdepth] in l, l'. pose proof (ydepth_pos A).
      f_equal. f_equal. apply map_ext_in. intros [i B] inE. pose proof (entries_nonempty D _ inE) as cd.
      destruct B as [|B0 t0 u0 g0|B0 t0 u0]; cbv beta iota.
      * destruct (find _ (Multimap.entries D)) as [[j C]|]; [|reflexivity].
        destruct C as [|C0 a0 b0 [|g0]|C0 a0 b0]; try reflexivity.
        destruct C0; try reflexivity. destruct a0 as [a| |]; try reflexivity. destruct b0 as [b| |]; try reflexivity.
        pose proof (proj1 (subst_depth s) (arr star (var a) (var b))). cbn [Generic.ydepth Generic.mdepth] in *.
        rewrite (IHy f'); [reflexivity|lia|lia].
      * destruct (nth_error (Generic.sub_terms s) i) eqn:na; [|reflexivity]. apply nth_args_depth in na. apply IHm; lia.
      * destruct (nth_error (Generic.sub_terms s) i) eqn:na; [|reflexivity]. apply nth_args_depth in na. apply IHm; lia.
    + cbn [Generic.wtm]. destruct (Generic.vvalue rule_ same view_ G (former k ix s)); [reflexivity|]. fold wty wtm.
      destruct ix as [|D1 [|? ?] [| | A1 [|D [|? ?] [| | A [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try reflexivity.
      cbn [Generic.mdepth Generic.ddepth] in l, l'.
      destruct (Generic.is_plain rule_ same k); [|reflexivity].
      destruct (Generic.all_some (map (Generic.kept keep s) (seq 0 (sub_len keep)))) as [args|] eqn:ka; [|reflexivity]. apply kept_depth in ka.
      set (s1 := fold_left (@sub_extend K) args sub_empty) in *. clearbody s1.
      destruct (Generic.wparts_of view_ D) as [pD|]; [|reflexivity].
      match goal with |- ?L = ?R => match L with context [map ?F1 (Generic.w_outs pD)] => match R with context [map ?F2 (Generic.w_outs pD)] =>
        replace (map F1 (Generic.w_outs pD)) with (map F2 (Generic.w_outs pD)) end end end.
      2: { apply map_ext_in. intros y _. cbv beta. f_equal.
           destruct (Generic.rep_of view_ D y) as [[n ?]|]; [|reflexivity].
           destruct (lookup D n) as [Bn|] eqn:lk; [|reflexivity].
           destruct (nth_error (Generic.sub_terms s1) n); [|reflexivity].
           apply lookup_depth in lk. pose proof (proj1 (subst_depth s1) Bn).
           rewrite (IHy f'); [reflexivity|lia|lia]. }
      match goal with |- match ?X with _ => _ end = match ?X with _ => _ end => destruct X as [sps|]; [|reflexivity] end.
      match goal with |- (if ?c then _ else _) = (if ?c then _ else _) => destruct c; [|reflexivity] end.
      rewrite (IHy f' D _ A) by lia.
      do 2 match goal with |- ?L = ?R => match L with context [map ?F1 ?ll] => match R with context [map ?F2 ll] =>
        assert_fails (constr_eq F1 F2);
        replace (map F1 ll) with (map F2 ll) by (apply map_ext_in; intros [?|e] _; cbv beta iota; [reflexivity|];
          first [destruct (lookup D e) as [Be|] eqn:lk; [|reflexivity]; apply lookup_depth in lk; symmetry; apply IHy; lia
                |destruct (nth_error (Generic.sub_terms s1) e) as [a|] eqn:na; [|reflexivity]; apply nth_args_depth in na; symmetry; apply IHm; lia]) end end end.
      reflexivity.
Qed.

Corollary wty_enough f f' G env B : ydepth B <= f -> ydepth B <= f' -> wty f G env B = wty f' G env B.
Proof. apply (proj1 (enough f)). Qed.
Corollary wtm_enough f f' G env t : mdepth t <= f -> mdepth t <= f' -> wtm f G env t = wtm f' G env t.
Proof. apply (proj2 (enough f)). Qed.
(* What [word_reading] reads at [wfuel G A], the type and the types of the context, it
   reads the same at any larger fuel *)
Corollary wfuel_enough G A env f B : Generic.wfuel G A <= f -> (B = A \/ exists e, lookup G e = Some B) ->
  wty (Generic.wfuel G A) G env B = wty f G env B.
Proof.
  unfold Generic.wfuel. intros le [->|[e lk]]; apply wty_enough; try lia. all: apply lookup_depth in lk; lia.
Qed.

End Fuel.
