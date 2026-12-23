(* |coh t ≡ u| ≡ coh t → u for every pure coherence in the coherence case: the
   arrow of a coherence cell is CaTT's coherence. Both have the value of an
   identity, so CaTT's condition accepts the cell between them. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax GraySupport GraySupportFacts GrayDual.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractInverse Core.ContractNatural Core.ContractDualSide Core.ContractDualImages Core.ContractDuality.
Import ListNotations.
Local Notation E := Empty_set.

(* The closure under faces is monotone. *)
Lemma close_faces_mono fuel cs X Y : incl X Y -> incl (GraySupport.close_faces fuel cs X) (GraySupport.close_faces fuel cs Y).
Proof.
  revert X Y. induction fuel as [|fuel IH]; intros X Y inc; cbn [GraySupport.close_faces]; [exact inc|]. apply IH. intros w. rewrite !GraySupportFacts.dedup_in, !in_app_iff, !in_flat_map.
  intros [h|[x [h1 h2]]]; [left; now apply inc|right; exists x; split; [now apply inc|exact h2]].
Qed.
Lemma down_mono (D : Old.Ctx E) X Y : incl X Y -> incl (GraySupport.down D X) (GraySupport.down D Y).
Proof. intros inc. apply close_faces_mono. intros w. rewrite !GraySupportFacts.dedup_in. apply inc. Qed.
Lemma full_mono (D : Old.Ctx E) X Y : incl X Y -> GraySupport.variable_full D X = true -> GraySupport.variable_full D Y = true.
Proof.
  intros inc. unfold GraySupport.variable_full. rewrite !forallb_forall. intros h i r. specialize (h i r). apply orb_true_iff in h as [h|h]; apply orb_true_iff; [now left|right].
  apply GraySupportFacts.uses_variable_spec in h as [x [h1 h2]]. apply GraySupportFacts.uses_variable_spec. exists x. split; [now apply inc|exact h2].
Qed.
(* Two terms of the type t → u with the same support are joined where t and u are. *)
Lemma join_above (D : Old.Ctx E) C a b t u X Y : let B := Old.arr C a b in GraySupport.gray_coherence D B t u = true -> GraySupport.top_support X = GraySupport.top_support Y ->
  GraySupport.gray_coherence D (Old.arr B t u) X Y = true.
Proof.
  intros B h e. unfold GraySupport.gray_coherence, GraySupport.coherence_case in *. cbn [B] in h. apply andb_true_iff in h as [ends h]. apply andb_true_iff in h as [_ h]. apply andb_true_iff in h as [full _].
  unfold GraySupport.term_support in *. rewrite <- e. rewrite !andb_true_iff. split; [exact ends|]. split; [apply GraySupportFacts.support_eqb_spec; tauto|].
  assert (f : GraySupport.variable_full D (GraySupport.down D (GraySupport.top_support X ++ GraySupport.type_support (Old.arr B t u))) = true); [|now split].
  refine (full_mono _ _ _ _ full). apply down_mono. intros w. cbn [GraySupport.type_support B]. rewrite !in_app_iff. tauto.
Qed.

Section Paths.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Local Notation same := (same_name K T).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).

Theorem path_ok D B t u G s (c := coh_ cell D (eqv B t u) (ids (len D))) (g := coh D (arr B t u) (ids (len D))) :
  is_pasting D = true -> pure_ctx D = true -> pure_ty (arr B t u) = true -> gray_coherence D B t u = true -> ok_ctx D -> ok_ty D (arr B t u) -> ok_sub G s D ->
  ok_tm G (coh_ cell D (eqv (arr B t u) (arrow_of cell B t u c) g) s) (subst_ty (eqv (arr B t u) (arrow_of cell B t u c) g) s).
Proof.
  intros ps pc pt case wD dA args. pose proof (deep_ok_ctx T D wD pc) as dc. pose proof (deep_ok_ty T D _ dA pt) as dt.
  assert (into : ok_sub D (ids (len D)) D) by now apply ids_into.
  assert (parts_ : has_arrows B = true /\ all_arrows B = true) by (inversion dA; subst; split; [assumption|eapply (arrows_below T); eassumption]). destruct parts_ as [shape below].
  inversion dA as [|? ? ? ? sh dB dt_ du_| |]; subst.
  assert (dc_ : ok_tm D c (eqv B t u)).
  { rewrite <- (proj1 (subst_ids (len D)) (eqv B t u)). apply (pure_eqv_ok cell T rows name_refl); auto. apply eqv_ok; auto. now apply arrows_cells. }
  assert (dg : ok_tm D g (arr B t u)).
  { rewrite <- (proj1 (subst_ids (len D)) (arr B t u)). destruct sides as [s1 [s2 s3]]. apply ok_coh; auto; [now rewrite s1|now rewrite s2, case]. }
  assert (good := shape_refl _ _ (shapes cell T rows name_refl sides) B (proper_arrows B below)).
  assert (da : ok_tm D (arrow_of cell B t u c) (arr B t u)) by now apply (arrow_ok cell T rows name_refl).
  apply (clean_ok cell T rows name_refl); auto; [| |apply eqv_ok; auto].
  - pose proof (pure_mixed_ty cell T (arr B t u) pt) as m. assert (idm : forall n, mixed_sub cell same (ids n) = true) by apply (ContractShapes.mixed_ids cell T).
    cbn [Contract.mixed_ty] in *. rewrite m. cbn [andb]. rewrite andb_true_iff. split; [|exact (idm (len D))].
    apply andb_true_iff in m as [mB m]. apply andb_true_iff in m as [mt mu]. unfold arrow_of, coh_. apply (mixed_coherence cell same name_refl). rewrite !mixed_snoc, (mixed_boundary cell same) by exact mB. rewrite mt, mu. cbn [andb].
    unfold c, coh_. apply (mixed_coherence cell same name_refl), idm.
  - destruct (arrow_former cell T (shapes cell T rows name_refl sides) B t u c below) as [ix [q [e _]]]. pose proof (arrow_value cell T (shapes cell T rows name_refl sides) B t u c ix q below e) as value.
    assert (pos : B <> star) by (intros ->; discriminate case).
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [d1 dt]. apply andb_true_iff in dt as [d2 d3]. destruct (read_plain (K := K)) as [ty [tm [cx _]]].
    unfold side. cbn [read_ty]. rewrite (cx D dc), (ty B d1), (tm t d2), (tm u d3). unfold gray_coherence in case. destruct B as [|C a b| |]; [now destruct pos|..|discriminate|discriminate].
    cbn [plain_ty] in *. apply join_above; [exact case|]. rewrite e, value. unfold g. cbn [read_tm read_ty]. rewrite (cx D dc). cbn [deep_ty] in d1. apply andb_true_iff in d1 as [d4 d5]. apply andb_true_iff in d5 as [d5 d6].
    rewrite (ty C d4), (tm a d5), (tm b d6), (tm t d2), (tm u d3), GrayDual.top_coh_arr. unfold GraySupport.gray_coherence, GraySupport.term_support in case. rewrite case. cbn [dim identity_value]. unfold GraySupport.image_support. reflexivity.
Qed.
(* Between objects a coherence x ≡ x is refl over a point, and its arrow is 1_x. *)
Theorem path_object G x : ok_ctx G -> ok_tm G x star -> let A := eqv (arr star (var 0) (var 0)) (arrow_of cell star (var 0) (var 0) (refl_ cell star (var 0))) (unit_ star (var 0)) in
  ok_tm G (coh_ cell (extend empty star) A (sub_extend sub_empty x)) (subst_ty A (sub_extend sub_empty x)).
Proof.
  intros wG dx A. assert (w : ok_ctx (extend empty star)) by (repeat constructor). assert (v0 : ok_tm (extend empty star) (var 0) star) by (now constructor).
  assert (good := shape_refl _ _ (shapes cell T rows name_refl sides) star eq_refl).
  assert (r : ok_tm (extend empty star) (refl_ cell star (var 0)) (eqv star (var 0) (var 0))) by (apply (refl_typed cell T); auto; constructor).
  assert (a : ok_tm (extend empty star) (arrow_of cell star (var 0) (var 0) (refl_ cell star (var 0))) (arr star (var 0) (var 0))) by (apply (arrow_ok cell T rows name_refl); auto; constructor).
  assert (o : ok_tm (extend empty star) (unit_ star (var 0)) (arr star (var 0) (var 0))) by (apply (unit_ok T); auto; [apply unit_shape_; exact sides|constructor]).
  apply (clean_ok cell T rows name_refl); auto; [cbn; unfold is_plain; now rewrite !name_refl|now apply eqv_ok|constructor; [constructor|exact dx]].
Qed.
End Paths.
