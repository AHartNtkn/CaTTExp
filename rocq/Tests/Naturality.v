From CaTTExp.Tests Require Import OverStar.
Import ListNotations.

(* A total object by itself permits a syntactic family witness. The typing premises can still fail. *)
Local Definition P := Sg First [].
Local Definition C := cell Eq 0 star (var 0) (var 0).
Local Definition bad_part := j_tm [] (var 0) star.
Local Lemma family_shape N F : family_ok [] [] None N F -> exists v s G, F = Fam v s G.
Proof. intros H; inversion H; [eauto|discriminate|contradiction]. Qed.
Local Lemma value_premise S W g fs : value_at P S W g fs -> W = var 0 -> In bad_part (families_ok [] fs).
Proof.
  intros H; destruct H as [w vis Hterm Hscope | w S f vis Hterm Hscope].
  - intro E; destruct w as [X t N F|N F|Z Q]; try discriminate E.
    assert (HF : family_ok [] [] None N F) by (inversion Hterm; subst; assumption).
    destruct (family_shape N F HF) as (v & s & G & ->).
    change (part_of G 0 = var 0) in E. left.
    change (j_tm [] (part_of G 0) star = j_tm [] (var 0) star).
    now rewrite E.
  - discriminate.
Qed.
Local Lemma natural_premise A fs : natural P A fs -> A = C -> In bad_part (families_ok [] fs).
Proof.
  intros H; destruct H as [A vis Hmaps Hsrc Htgt | S W W' sg sg' fs fs' A Heq W1 W2 Hss | S W W' sg sg' fs fs' A Hbase Heq W1 W2 Hss | S W sg fs A Hbase Heq W1]; intros ->.
  - exact (False_rect _ Hmaps).
  - change (Some (var 0, var 0) = Some (W, W')) in Heq.
    inversion Heq; subst.
    unfold families_ok. rewrite flat_map_app. apply in_or_app. left.
    eapply value_premise; eauto.
  - discriminate Hbase.
  - discriminate Hbase.
Qed.
Example unbound_total_is_not_natural : ~ derivable [] (j_natural [] P C).
Proof.
  intro H; inversion H as [cycle_goal ps R Hps]; subst.
  inversion R; subst.
  rewrite Forall_forall in Hps.
  specialize (Hps bad_part).
  assert (HD : derivable [] bad_part) by (apply Hps; eapply natural_premise; eauto).
  inversion HD as [cycle_goal' ps' R' Hps']; subst; inversion R'; discriminate.
Qed.

Example the_checker_rejects_the_unbound_total :
  run [] 4 [] (j_natural [] P C) = side_fails (j_natural [] P C).
Proof. reflexivity. Qed.

(* Both pulls use the projection of the hidden El. Only the second uses its total object. *)
Local Definition hidden_el := [el Cocart After fib_size; carrier].

Example fixed_pull_requires_the_total_of_the_detected_family :
  fixed_b 3 [] hidden_el (Some top) (pull top top (var 8) (var 6) (var 9)) = false /\
  fixed_b 3 [] hidden_el (Some top) (pull (var 7) top (var 8) (var 6) (var 9)) = true.
Proof. vm_compute. auto. Qed.

Local Definition ambient_family := FC Cocart After.
Local Definition ambient_equality := eqT star (var 7) (var 7).
Local Definition malformed_family := ambient_family ++ [maps [var 0] (var 0)].
Local Definition malformed_naturality := j_natural malformed_family P ambient_equality.

Definition complete_family_naturality : test := J (j_natural ambient_family P ambient_equality).
Definition missing_family_naturality : list test :=
  [J (j_natural (skipn 1 ambient_family) P (eqT star (var 6) (var 6)));
   J malformed_naturality;
   J (j_natural [] P C)].

(* The declarations still match a family. Typing its total object exposes the bad context. *)
Example malformed_family_has_candidate_premises :
  natural_premises malformed_family P ambient_equality <> [].
Proof. vm_compute. discriminate. Qed.

Example unknown_premises_survive_another_failure :
  any_fine (fun ps => match ps with [] => out_of_fuel | X :: _ => side_fails X end)
    [[]; [j_ctx []]] (side_fails (j_ctx [])) = out_of_fuel.
Proof. reflexivity. Qed.

Example the_ordinary_map_case_has_no_typing_premises :
  derivable [] (j_natural [] P (maps [var 0] (var 0))).
Proof.
  eapply derive; [apply (r_natural [] _ _ _ [])|constructor].
  apply natural_maps. exact I.
  - constructor; [exists (var 0); reflexivity|constructor].
  - apply cov_fixed, fixed_over. exists (var 0). reflexivity.
Qed.

(* All five edges belong to the unrestricted rule table. An algorithm that checks
   every family witness cannot use a rank that decreases along every such edge. *)
Local Definition g := [star].
Local Definition cycle_goal := j_natural g P C.
Local Definition q := con (eMor P []) C (refl (view star) (var 0)) [].
Local Definition t := coh [C;star] (maps [var 1] (var 1)) [q;var 0].
Local Definition G := repeat (var 0) 6 ++ [t;var 0].
Local Definition fb := Fibration (var 0) Cocart After G.
Local Definition v := itself (var 0) (Fam Cocart After G).
Local Definition edge (x y : judgment) := exists ps, rule [] x ps /\ In y ps.
Local Lemma v_at : value_at P (var 0) (var 0) (Some (Cocart, After)) [fb].
Proof.
  change (value_at P (val_source v) (val_total v) (value_sign v) (value_families v)).
  apply value_itself.
  - apply itself_ok. apply family_over.
    + exists (var 0). reflexivity.
    + apply Forall_forall. intros u Hu. cbn [G repeat app In] in Hu.
      assert (Hu' : u = var 0 \/ u = t) by (intuition congruence).
      destruct Hu' as [E | E]; subst u; [exists (var 0) | exists t]; reflexivity.
    + reflexivity.
  - exists (var 0). reflexivity.
Qed.
Local Lemma j_to_t : edge cycle_goal (j_tm g t (maps [var 0] (var 0))).
Proof.
  exists (families_ok g ([fb] ++ [fb])). split.
  - unfold cycle_goal. apply r_natural.
    eapply natural_values; [reflexivity|exact v_at|exact v_at|reflexivity].
  - right. left. reflexivity.
Qed.
Local Lemma t_to_sub : edge (j_tm g t (maps [var 0] (var 0))) (j_sub g [q;var 0] [C;star]).
Proof. eexists; split. apply r_tm. reflexivity. right; right; left; reflexivity. Qed.
Local Lemma sub_to_args : edge (j_sub g [q;var 0] [C;star]) (j_args g [q;var 0] [C;star]).
Proof. eexists; split. apply r_sub. right; left; reflexivity. Qed.
Local Lemma args_to_q : edge (j_args g [q;var 0] [C;star]) (j_tm g q C).
Proof. eexists; split. apply r_args_ext. right; left; reflexivity. Qed.
Local Lemma q_to_j : edge (j_tm g q C) cycle_goal.
Proof. eexists; split. apply r_tm. reflexivity. right; right; right; right; left; reflexivity. Qed.

Example no_rank_for_all_rule_premises :
  ~ exists rank : judgment -> nat, forall x y, edge x y -> rank y < rank x.
Proof.
  intros (rank & lt).
  apply (Nat.lt_irrefl (rank cycle_goal)).
  eapply Nat.lt_trans; [apply lt, q_to_j|].
  eapply Nat.lt_trans; [apply lt, args_to_q|].
  eapply Nat.lt_trans; [apply lt, sub_to_args|].
  eapply Nat.lt_trans; [apply lt, t_to_sub|].
  apply lt, j_to_t.
Qed.

(* The context declares the six lift terms. The total object, base and projection are terms. *)
Local Definition identity_family_context v s :=
  sub_ctx (at_ [id_ob top; top; top]) (firstn 6 (sg_ctx [el v s 8; carrier])).
Local Definition identity_family v s :=
  itself top (Fam v s (vs 0 6 ++ [id_ob top; top])).
Local Definition identity_equality := eqT star top top.

Example identity_family_witness v s :
  value_at P top top (Some (v, s)) (value_families (identity_family v s)).
Proof.
  change (value_at P (val_source (identity_family v s)) (val_total (identity_family v s))
    (value_sign (identity_family v s)) (value_families (identity_family v s))).
  apply value_itself.
  - apply itself_ok, family_over.
    + exists top. reflexivity.
    + change (Forall (over_ctx 0) [var 0; var 1; var 2; var 3; var 4; var 5; id_ob top; top]).
      repeat match goal with |- Forall _ (?t :: _) => constructor; [exists t; reflexivity|] end.
      constructor.
    + reflexivity.
  - exists top. reflexivity.
Qed.

Definition identity_family_naturality (_ : unit) : list test :=
  all_four (fun v s => [J (j_natural (identity_family_context v s) P identity_equality)]).
