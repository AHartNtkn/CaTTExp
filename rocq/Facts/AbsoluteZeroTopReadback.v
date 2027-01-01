(* Read the terminal comparison of absolute zero truncation. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping AbsoluteZeroDeltaComparison
  AbsoluteZeroPrecompose AbsoluteZeroAssociativity AbsolutePositiveDelta CompleteSubstitution Presupposition SubstitutionJudgment TermFormation EqualityPathTransport EqualityPointElimination RunSound UnaryArrowTransport PasteSubstitution ProductProjectionTyping.
Import ListNotations.
Local Abbreviation v := var.
Local Definition native_arr g P X a b z :=
  Cel (Hom (Some ([P],X)) g [(To,a,b)]) z.

Local Definition unwhisk_id g P X a b z :=
  let l := thenm P P X (id_ob P) a in let r := thenm P P X (id_ob P) b in
  move_unary_arrow g P X l r a b
    (reverse_map_equality P X l a (unit_l P X a))
    (reverse_map_equality P X r b (unit_l P X b))
    (term (pre P (id_ob P) (native_arr g P X a b z))).

Local Definition unwhisk_id_path g P X a b z :=
  gencoh [star;star;maps [v 0] (v 1);maps [v 0] (v 1);
    unary_arrow g (v 0) (v 1) (v 2) (v 3)]
    (unary_arrow_eq g (v 0) (v 1) (v 2) (v 3)
      (unwhisk_id g (v 0) (v 1) (v 2) (v 3) (v 4)) (v 4)) [P;X;a;b;z].

Local Definition unwhisk_comparison g P X a b z t q :=
  let Z := native_arr g P X a b z in let T := native_arr g P X a b t in
  let l := thenm P P X (id_ob P) a in let r := thenm P P X (id_ob P) b in
  let left := unwhisk_id g P X a b z in let right := unwhisk_id g P X a b t in
  let moved := move_comparison g P X l r a b
    (reverse_map_equality P X l a (unit_l P X a))
    (reverse_map_equality P X r b (unit_l P X b))
    (term (pre P (id_ob P) Z)) (term (pre P (id_ob P) T)) q in
  glue (hom_of Z) [z;left;right;t]
    [(1,0,unwhisk_id_path g P X a b z); (1,2,moved); (2,3,unwhisk_id_path g P X a b t)] 0 3.

Local Definition comparison_at_unit g P X a b z t h e q :=
  let family := wh_cmp g (wk 1 P) (wk 1 P) (wk 1 X) (v 0) (wk 1 a) (wk 1 b) (wk 1 z) (wk 1 t) in
  equality_point_transport true 1 (maps [P] P) h (id_ob P) e family q.

Local Definition transport_args g :=
  [star;star;maps [v 0] (v 1);maps [v 0] (v 1);
    unary_arrow g (v 0) (v 1) (v 2) (v 3); unary_arrow g (v 0) (v 1) (v 2) (v 3);
    maps [v 0] (v 0); eqT (maps [v 0] (v 0)) (v 6) (id_ob (v 0));
    wh_cmp g (v 0) (v 0) (v 1) (v 6) (v 2) (v 3) (v 4) (v 5)].

Local Definition transport_template g :=
  comparison_at_unit g (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Lemma transport_template_typed g :
  (g = 0 \/ g = 1) ->
  derivable [] (j_tm (tel_ctx (transport_args g)) (transport_template g)
    (wh_cmp g (v 8) (v 8) (v 7) (id_ob (v 8)) (v 6) (v 5) (v 4) (v 3))).
Proof.
  intros [-> | ->].
  all: assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  all: apply (run_sound [] 55 [] _ empty); vm_compute; reflexivity.
Qed.

Local Definition unit_args g :=
  [star;star;maps [v 0] (v 1);maps [v 0] (v 1);
    unary_arrow g (v 0) (v 1) (v 2) (v 3); unary_arrow g (v 0) (v 1) (v 2) (v 3);
    wh_cmp g (v 0) (v 0) (v 1) (id_ob (v 0)) (v 2) (v 3) (v 4) (v 5)].

Local Definition unit_template g :=
  unwhisk_comparison g (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Lemma unit_template_typed g :
  (g = 0 \/ g = 1) ->
  derivable [] (j_tm (tel_ctx (unit_args g)) (unit_template g)
    (unary_arrow_eq g (v 6) (v 5) (v 4) (v 3) (v 2) (v 1))).
Proof.
  intros [-> | ->].
  all: assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  all: apply (run_sound [] 55 [] _ empty); vm_compute; reflexivity.
Qed.

Local Definition zero_top_comparison_at_unit g P X a b z t h e q :=
  sub (at_ [q;e;h;t;z;b;a;X;P]) (transport_template g).

Local Lemma zero_top_comparison_at_unit_typed Sigma Gamma g P X a b z t h e q :
  definitions_ok Sigma -> (g = 0 \/ g = 1) ->
  derivable Sigma (j_tm Gamma P star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [P] X)) -> derivable Sigma (j_tm Gamma b (maps [P] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g P X a b)) ->
  derivable Sigma (j_tm Gamma t (unary_arrow g P X a b)) ->
  derivable Sigma (j_tm Gamma h (maps [P] P)) ->
  derivable Sigma (j_tm Gamma e (eqT (maps [P] P) h (id_ob P))) ->
  derivable Sigma (j_tm Gamma q (wh_cmp g P P X h a b z t)) ->
  derivable Sigma (j_tm Gamma (zero_top_comparison_at_unit g P X a b z t h e q)
    (wh_cmp g P P X (id_ob P) a b z t)).
Proof.
  intros checked gap Pt Xt atype bt zt tt ht et qt.
  pose proof (derivable_registry_extension [] Sigma _ (transport_template_typed g gap)) as templ.
  assert (typed_args : derivable Sigma (j_sub Gamma [q;e;h;t;z;b;a;X;P] (tel_ctx (transport_args g)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ templ)|].
    destruct gap as [-> | ->];
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Pt). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ typed_args templ) as image.
  destruct gap as [-> | ->]; exact image.
Qed.

Local Definition zero_top_without_unit g P X a b z t q :=
  sub (at_ [q;t;z;b;a;X;P]) (unit_template g).

Local Lemma zero_top_without_unit_typed Sigma Gamma g P X a b z t q :
  definitions_ok Sigma -> (g = 0 \/ g = 1) ->
  derivable Sigma (j_tm Gamma P star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [P] X)) -> derivable Sigma (j_tm Gamma b (maps [P] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g P X a b)) ->
  derivable Sigma (j_tm Gamma t (unary_arrow g P X a b)) ->
  derivable Sigma (j_tm Gamma q (wh_cmp g P P X (id_ob P) a b z t)) ->
  derivable Sigma (j_tm Gamma (zero_top_without_unit g P X a b z t q)
    (unary_arrow_eq g P X a b z t)).
Proof.
  intros checked gap Pt Xt atype bt zt tt qt.
  pose proof (derivable_registry_extension [] Sigma _ (unit_template_typed g gap)) as templ.
  assert (typed_args : derivable Sigma (j_sub Gamma [q;t;z;b;a;X;P] (tel_ctx (unit_args g)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ templ)|].
    destruct gap as [-> | ->];
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Pt). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ typed_args templ) as image.
  destruct gap as [-> | ->]; exact image.
Qed.

Definition absolute_zero_top_readback g C s e :=
  let P := absolute_parallel_apex g 2 C in
  let a := absolute_parallel_left g 2 C 0 in let b := absolute_parallel_right g 2 C 0 in
  let z := absolute_parallel_left g 2 C 1 in let t := absolute_parallel_right g 2 C 1 in
  let d := delta g 2 C in let h := thenm P C P s d in
  let q := unary_precompose_comparison g P C P C s d a b z t (zero_delta_top_comparison g C) in
  let q_at_id := zero_top_comparison_at_unit g P C a b z t h e q in
  zero_top_without_unit g P C a b z t q_at_id.

Local Opaque unary_precompose_comparison zero_top_comparison_at_unit zero_top_without_unit zero_delta_top_comparison.

Theorem absolute_zero_top_readback_typed Sigma Gamma g C s e :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (fst (trunc g 2 C))) ->
  derivable Sigma (j_tm Gamma e (snd (trunc g 2 C) s)) ->
  derivable Sigma (j_tm Gamma (absolute_zero_top_readback g C s e) (absolute_parallel_cmp g 2 C 1)).
Proof.
  intros checked gap Ct st et.
  assert (valid : g = 0 \/ g = 1) by lia.
  destruct (absolute_parallel_generators_typed Sigma Gamma g 2 C checked gap Ct) as [Pt legs].
  destruct (legs 0 ltac:(lia)) as [atyp bt].
  destruct (legs 1 ltac:(lia)) as [zt tt].
  set (P := absolute_parallel_apex g 2 C).
  set (a := absolute_parallel_left g 2 C 0).
  set (b := absolute_parallel_right g 2 C 0).
  set (z := absolute_parallel_left g 2 C 1).
  set (t := absolute_parallel_right g 2 C 1).
  set (d := delta g 2 C).
  set (h := thenm P C P s d).
  change (derivable Sigma (j_tm Gamma a (maps [P] C))) in atyp.
  change (derivable Sigma (j_tm Gamma b (maps [P] C))) in bt.
  change (derivable Sigma (j_tm Gamma z (unary_arrow g P C a b))) in zt.
  change (derivable Sigma (j_tm Gamma t (unary_arrow g P C a b))) in tt.
  change (derivable Sigma (j_tm Gamma s (maps [P] C))) in st.
  change (derivable Sigma (j_tm Gamma e (eqT (maps [P] P) h (id_ob P)))) in et.
  pose proof (absolute_positive_delta_typed Sigma Gamma g 0 C checked gap Ct) as dt.
  change (derivable Sigma (j_tm Gamma d (maps [C] P))) in dt.
  assert (ht : derivable Sigma (j_tm Gamma h (maps [P] P))).
  { unfold h. now apply thenm_typed. }
  pose proof (zero_delta_top_comparison_typed Sigma Gamma g C checked gap Ct) as delta_cmp.
  change (derivable Sigma (j_tm Gamma (zero_delta_top_comparison g C) (wh_cmp g C P C d a b z t))) in delta_cmp.
  pose proof (unary_precompose_comparison_typed Sigma Gamma g P C P C s d a b z t _
    checked valid Pt Ct Pt Ct st dt atyp bt zt tt delta_cmp) as prefixed.
  pose proof (zero_top_comparison_at_unit_typed Sigma Gamma g P C a b z t h e _
    checked valid Pt Ct atyp bt zt tt ht et prefixed) as at_unit.
  unfold absolute_zero_top_readback. fold P a b z t d h.
  change (absolute_parallel_cmp g 2 C 1) with (unary_arrow_eq g P C a b z t).
  exact (zero_top_without_unit_typed Sigma Gamma g P C a b z t _
    checked valid Pt Ct atyp bt zt tt at_unit).
Qed.
