(* The arrow of an invertible cell and the operation (eqv), for every type of
   cells in every context (spec chapter 3 §3.2):
     coh t ≡ u wherever CaTT has coh t → u in the coherence case ([pure_eqv_ok]);
     |c| : a → b for c : a ≡ b, a coherence;
     eqv(t; s, s′, l, r) : a ≡ b for t : a → b with a left inverse s and a right
     inverse s′, and |eqv(t; …)| ≡ t.
   refl at the generic cell of the shape is a hypothesis, [refl_good]. It is
   checked up to dimension 6 in Core/ContractExamples.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Contract Core.Variables Core.ContractRun Core.ContractDeep Core.ContractInduction.
From CaTTExp Require GraySupport.
Import ListNotations.

Section Contraction.
Context {K : Type} (cell : coh_name -> K).
(* A context without ≡ has nothing to contract. *)
Lemma pure_lookup (G : Ctx K) i A : pure_ctx G = true -> lookup G i = Some A -> pure_ty A = true.
Proof. induction G as [|G IH B]; [discriminate|]. cbn [pure_ctx lookup]. intros h. apply andb_true_iff in h as [a b]. destruct (Nat.eqb _ _); [intros [= <-]; exact b|auto]. Qed.
Lemma contraction_pure chosen (G : Ctx K) : pure_ctx G = true -> contraction cell chosen G = Some (G, ids (len G), ids (len G)).
Proof.
  intros pure. apply contract_nothing. intros c lc. destruct (to_go chosen G _ c) eqn:g; [|reflexivity]. apply to_go_ok in g as (_ & _ & B & a & b & e). now apply pure_lookup in e.
Qed.
Lemma pure_fits (P : Ctx K) (B : Ty K) k : pure_ctx P = true -> pure_ty B = true -> motive_labels_fit P B (var k) all.
Proof.
  intros p b. split; [|split; [now destruct B|now split]]. intros c _. destruct (lookup P c) as [A|] eqn:e; [|reflexivity]. apply pure_lookup in e; [|exact p]. now destruct A.
Qed.
End Contraction.

(* The reading of the side condition is CaTT's own term when nothing is contracted. *)
Lemma read_plain {K : Type} : (forall A : Ty K, deep_ty A = true -> read_ty A = plain_ty A) /\ (forall t : Tm K, deep_tm t = true -> read_tm t = plain_tm t) /\
  (forall G : Ctx K, deep_ctx G = true -> read_ctx G = plain_ctx G) /\ (forall s : Sub K, deep_sub s = true -> read_sub s = plain_sub s) /\ (forall d : Data K, True).
Proof.
  apply syntax_data_ind; intros; gap_cases; cbn [deep_ty deep_tm deep_ctx deep_sub] in *; try discriminate; try exact I; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; simpl;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => rewrite (H h); clear H end; reflexivity.
Qed.
Lemma deep_sphere {K : Type} (A : Ty K) : all_arrows A = true -> deep_ctx (poles A) = true /\ deep_ty (generic A) = true.
Proof.
  unfold poles, generic. induction A as [|B IH t u [|g]|B IH t u]; cbn [all_arrows sphere_at]; try discriminate; try (intros; discriminate); [now split|]. intros below.
  specialize (IH below). destruct (sphere B) as [[P H] s]. cbn [fst snd] in *. destruct IH as [a b]. cbn [deep_ctx deep_ty deep_tm]. now rewrite a, b.
Qed.

Section Typed.
Ltac subs L := cbn [subst_ty subst_tm sub_lookup sub_len]; rewrite ?L; decide_eqs.
Ltac by_lookup := constructor; cbn [lookup len disk]; decide_eqs; reflexivity.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Local Notation same := (same_name K T).

Lemma pure_mixed : (forall t : Tm K, pure_tm t = true -> mixed_tm cell same t = true) /\ (forall s : Sub K, pure_sub s = true -> mixed_sub cell same s = true).
Proof. destruct (syntax_ind K (fun _ => True) (fun t => pure_tm t = true -> mixed_tm cell same t = true) (fun s => pure_sub s = true -> mixed_sub cell same s = true)) as [_ all]; try exact all; auto; intros; cbn in *; try discriminate; parts; rewrite ?andb_true_iff; auto. Qed.
Lemma pure_mixed_ty A : pure_ty A = true -> mixed_ty cell same A = true.
Proof. induction A as [|A IHA t u [|g]|A IHA t u]; cbn [pure_ty mixed_ty]; try discriminate; auto. intros h. parts. now rewrite IHA, !(proj1 pure_mixed). Qed.
Lemma pure_mixed_ctx G : pure_ctx G = true -> mixed_ctx cell same G = true.
Proof. induction G; cbn [pure_ctx mixed_ctx]; auto. intros h. parts. now rewrite IHG, pure_mixed_ty. Qed.

(* A coherence whose context has no cell to contract *)
Theorem clean_ok D A G s : is_pasting D = true -> pure_ctx D = true -> pdeep_ty cell same A = true -> side D A = true ->
  ok_ctx D -> ok_ty D A -> ok_sub G s D -> ok_tm G (coh_ cell D A s) (subst_ty A s).
Proof.
  intros ps pc deep sd wD dA args. pose proof (proj1 (pdeep_mixed cell same) A deep) as m.
  pose proof (contraction_pure cell all D pc) as c. rewrite (coh_pasting cell _ _ _ _ _ _ c ps), (proj1 (subst_ids (len D))).
  pose proof (plain_row cell same name_refl globular_accept _ A _ _ _ (full_pasting cell _ _ _ _ c ps)) as row. rewrite (proj1 (subst_ids (len D))) in row.
  unfold globular_accept in row. rewrite (pure_mixed_ctx D pc), pc, ps, sd, m in row.
  eapply (by_row T).
  - apply rows; [exact row|]. cbn [deep_index index]. now rewrite (proj2 (proj2 (pdeep_deep cell same)) D (deep_ok_ctx T D wD pc)), deep.
  - exact dA.
  - exact wD.
  - repeat constructor; try assumption. now apply ids_into.
  - exact args.
  - reflexivity.
Qed.
(* t ≡ u for every pure coherence in the coherence case *)
Theorem pure_eqv_ok D B u v G s : is_pasting D = true -> pure_ctx D = true -> pure_ty (arr B u v) = true ->
  deep_ctx D = true -> deep_ty (arr B u v) = true -> gray_coherence D B u v = true ->
  ok_ctx D -> ok_ty D (eqv B u v) -> ok_sub G s D -> ok_tm G (coh_ cell D (eqv B u v) s) (subst_ty (eqv B u v) s).
Proof.
  intros ps pc pt dc dt case wD dA args. apply clean_ok; auto; [exact (proj1 (pdeep_deep cell same) (arr B u v) dt)|].
  pose proof (deep_last _ dt) as lB. cbn [deep_ty] in dt. apply andb_true_iff in dt as [d1 dt]. apply andb_true_iff in dt as [d2 d3]. destruct (read_plain (K := K)) as [ty [tm [cx _]]].
  unfold side. change (last_gaps (eqv B u v)) with (last_gaps (arr B u v)). rewrite lB. cbn [andb]. unfold side_cells. destruct B; [discriminate case|..]; rewrite ?(cx D dc), (ty _ d1), (tm _ d2), (tm _ d3); exact case.
Qed.

Section Arrow.
Context (A : Ty K) (shape : has_arrows A = true) (below : all_arrows A = true) (good : refl_good cell T A).
Local Notation H := (generic A). Local Notation n := (len (@poles K A)).
Local Notation D := (motive_ctx (disk A) H (var n)).
Local Notation B := (arr H (var n) (var (S n))).
Context (wP : ok_ctx (poles A)) (dH : ok_ty (poles A) H).
Lemma good_generic : refl_good cell T H.
Proof. unfold refl_good, disk, top in *. destruct (generic_shape A) as [-> [-> _]]. exact good. Qed.
Lemma wdisk : ok_ctx (disk A). Proof. now constructor. Qed.
Lemma ddisk : ok_ty (disk A) H. Proof. now apply wk_ty. Qed.
Lemma dtop : ok_tm (disk A) (var n) H. Proof. apply last_ok. Qed.
Lemma shapeH : has_arrows H = true.
Proof. now rewrite has_arrows_generic. Qed.
Lemma lowH : low_gaps H = true. Proof. rewrite low_generic. now apply last_low, all_last. Qed.
Lemma into_disk : ok_sub (disk A) (start cell (disk A) H (var n)) D.
Proof. exact (start_ok cell T (disk A) H (var n) wdisk ddisk dtop (refl_typed_at cell T (disk A) H (var n) good_generic lowH ddisk dtop)). Qed.
Lemma wD : ok_ctx D. Proof. apply motive_ok; [exact wdisk|exact ddisk|exact dtop]. Qed.
Lemma dB : ok_ty D B.
Proof.
  pose proof wD as w. unfold motive_ctx in *. inversion w as [|? ? w1 t1]; subst. apply ok_arr; [exact shapeH| |by_lookup|by_lookup].
  apply wk_ty; [exact w1|]. apply wk_ty; [exact wdisk|exact ddisk].
Qed.
Lemma at_disk : subst_ty B (start cell (disk A) H (var n)) = arr H (var n) (var n).
Proof.
  pose proof (ty_scope K T _ _ dH) as inside. unfold start. cbn [subst_ty len disk]. rewrite !(proj1 unused); [|cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more n _ _) _ inside); lia..].
  rewrite (proj1 (subst_ids _)). f_equal; cbn [subst_tm sub_lookup sub_len]; rewrite ids_len; cbn [ids sub_lookup]; rewrite ?ids_len; decide_eqs; reflexivity.
Qed.

Definition arrow_ix : Data K := index D B (disk A) (arr H (var n) (var n)) (ids (len (disk A))).
Lemma arrow_contracted : contraction cell all D = Some (disk A, start cell (disk A) H (var n), ids (len (disk A))).
Proof.
  apply contraction_motive; [exact (ctx_scope K T _ wdisk)|exact (ty_scope K T _ _ ddisk)|exact (tm_scope K T _ _ _ dtop)|..].
  - exact (tm_scope K T _ _ _ (refl_typed cell T _ _ _ good_generic lowH wdisk ddisk dtop)).
  - destruct (pure_sphere A below) as [pc pt]. apply pure_fits; [unfold disk; cbn [pure_ctx]; now rewrite pc, pt|exact pt].
Qed.
Lemma arrow_row : term_rows K T (cell plain_name) arrow_ix = Some {| premises := [is_sub (disk A) (start cell (disk A) H (var n)) D]; arity := D; result := B |}.
Proof.
  destruct (deep_sphere A below) as [dc0 dt0]. apply rows.
  2:{ cbn [deep_index arrow_ix index]. destruct (pdeep_deep cell same) as (h1 & _ & h3). unfold motive_ctx, disk. deepen. now rewrite (h1 _ dt0), (h3 _ dc0). }
  unfold arrow_ix, coh_rows. rewrite <- at_disk, (plain_row cell same name_refl _ _ _ _ _ _ (full_pasting cell _ _ _ _ arrow_contracted (proj1 (Side.unit_shape A below)))), at_disk.
  destruct (pure_sphere A below) as [pc pt]. destruct (deep_sphere A below) as [dc dt].
  assert (pD : pure_ctx (disk A) = true) by (unfold disk; cbn [pure_ctx]; now rewrite pc, pt).
  assert (dD : deep_ctx (disk A) = true) by (unfold disk; cbn [deep_ctx]; now rewrite dc, dt).
  assert (mD : mixed_ctx cell same D = true).
  { unfold motive_ctx. cbn [mixed_ctx mixed_ty mixed_tm]. now rewrite (pure_mixed_ctx _ pD), (pure_mixed_ty _ pt). }
  assert (mB : mixed_ty cell same B = true) by (cbn [mixed_ty mixed_tm]; now rewrite (pure_mixed_ty _ pt)).
  destruct (Side.unit_shape A below) as [ps op].
  assert (condition : side (disk A) (arr H (var n) (var n)) = true).
  { unfold side. cbn [last_gaps]. rewrite last_generic, (all_last A below). cbn [andb]. unfold side_cells. destruct (read_plain (K := K)) as [ty [_ [cx _]]]. rewrite (cx _ dD), (ty _ dt). exact op. }
  unfold globular_accept. rewrite mD, mB, (pure_mixed_ctx _ pD), pD, condition. unfold disk at 1. rewrite ps. reflexivity.
Qed.
Lemma arrow_given : ok_all K T (given {| premises := [is_sub (disk A) (start cell (disk A) H (var n)) D]; arity := D; result := B |}).
Proof. apply ok_and; [exact (ok_is_ty K T _ _ wD dB)|]. apply ok_and; [exact (ok_is_sub K T _ _ _ wdisk into_disk)|constructor]. Qed.
Lemma arrow_term a b c : arrow_of cell A a b c = former (cell plain_name) arrow_ix (sub_extend (sub_extend (sub_extend (boundary A) a) b) c).
Proof.
  unfold arrow_of. change (extend (extend (extend (poles A) H) H) (eqv H (var n) (var (S n)))) with D.
  rewrite (coh_pasting cell _ _ _ _ _ _ arrow_contracted (proj1 (Side.unit_shape A below))), at_disk. reflexivity.
Qed.
End Arrow.

(* |c| : a → b *)
Theorem arrow_ok G A a b c : refl_good cell T A -> ok_ctx G -> has_arrows A = true -> ok_ty G A -> ok_tm G a A -> ok_tm G b A -> ok_tm G c (eqv A a b) ->
  ok_tm G (arrow_of cell A a b c) (arr A a b).
Proof.
  intros good wfG shape dA da db dc. pose proof (arrows_below T G A shape dA) as below. destruct (sphere_ok T G A dA (low_of_arrows T G A shape dA)) as [[[wP tP] args] back].
  pose proof (sub_length T _ _ _ args) as L.
  assert (off : forall r t, len (poles A) <= sub_len r -> subst_ty (generic A) (sub_extend r t) = subst_ty (generic A) r).
  { intros r t le. apply unused. apply (proj1 (in_more _ _ le)). exact (ty_scope K T _ _ tP). }
  rewrite (arrow_term A below good wP tP).
  replace (arr A a b) with (subst_ty (arr (generic A) (var (len (poles A))) (var (S (len (poles A))))) (sub_extend (sub_extend (sub_extend (boundary A) a) b) c)).
  - eapply (ok_former K T G _ _ _ _ (arrow_row A below good wP tP) (arrow_given A shape below good wP tP)).
    unfold motive_ctx, disk. cbn [arity]. repeat (apply ok_snoc; [|]); try exact args; cbn [subst_ty]; rewrite ?off by (cbn [sub_len]; lia); rewrite ?back; cbn [len]; subs L; assumption.
  - cbn [subst_ty]. rewrite !off by (cbn [sub_len]; lia). rewrite back. now subs L.
Qed.
Lemma arrow_subst A a b c s : over A s -> subst_tm (arrow_of cell (generic A) a b c) s = arrow_of cell A (subst_tm a s) (subst_tm b s) (subst_tm c s).
Proof. intros o. unfold arrow_of, coh_. rewrite coherence_subst. destruct (generic_shape A) as [-> [-> ->]]. cbn [compose]. now rewrite o. Qed.

(* (eqv) *)
Hypothesis unit_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (extend (poles A) (generic A)) = true /\
  coherence_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) ||
  operation_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) = true.
Hypothesis then_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (then_ctx A) = true /\
  coherence_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) || operation_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) = true.
Section Inverse.
Context (G : Ctx K) (A : Ty K) (a b t s s' l r : Tm K) (wfG : ok_ctx G) (shape : has_arrows A = true) (dA : ok_ty G A)
  (da : ok_tm G a A) (db : ok_tm G b A) (dt : ok_tm G t (arr A a b)) (ds : ok_tm G s (arr A b a)) (ds' : ok_tm G s' (arr A b a))
  (dl : ok_tm G l (eqv (arr A b b) (then_ A b a b s t) (unit_ A b))) (dr : ok_tm G r (eqv (arr A a a) (then_ A a b a t s') (unit_ A a))).
Local Notation H := (generic A). Local Notation n := (len (@poles K A)).
Local Notation inverse := (data_sub A a b t s s' l r).
Lemma sphere_here : ok_ctx (poles A) * ok_ty (poles A) H * ok_sub G (boundary A) (poles A) * (subst_ty H (boundary A) = A) * (has_arrows H = true).
Proof.
  destruct (sphere_ok T G A dA (low_of_arrows T G A shape dA)) as [[[u v] w] z]. repeat split; auto.
  now rewrite has_arrows_generic.
Qed.
Lemma inverse_ok : ok_ctx (inverse_ctx H) * ok_ty (inverse_ctx H) H * (len (inverse_ctx H) = n + 7) *
  ok_tm (inverse_ctx H) (var n) H * ok_tm (inverse_ctx H) (var (n + 1)) H * ok_tm (inverse_ctx H) (var (n + 2)) (arr H (var n) (var (n + 1))) *
  ok_sub G inverse (inverse_ctx H) * over A inverse * (subst_ty H inverse = A) * (sub_len inverse = n + 7).
Proof.
  destruct (data_ctx_ok T unit_shape then_shape G A shape dA) as [[[[[w tH] e] ta] tb] tt].
  destruct (data_sub_ok T G A shape dA a b t s s' l r da db dt ds ds' dl dr) as [[[u o] back] L]. repeat split; assumption.
Qed.
Lemma eqv_row co : term_rows K T (cell (eqv_name co)) (cell_ix A) = Some {| premises := [is_ty (poles A) H]; arity := inverse_ctx H;
  result := if co then eqv (arr H (var n) (var (n + 1))) (arrow_of cell H (var n) (var (n + 1)) (former (cell (eqv_name false)) (cell_ix A) (ids (n + 7)))) (var (n + 2))
            else eqv H (var n) (var (n + 1)) |}.
Proof.
  apply rows; [|reflexivity]. unfold cell_ix, coh_rows. cbn [coh_rows_with]. destruct (generic_shape A) as [-> [-> _]]. rewrite (proj1 (eqb_refl K same name_refl)), (snd sphere_here). reflexivity.
Qed.
Lemma eqv_here : ok_tm (inverse_ctx H) (former (cell (eqv_name false)) (cell_ix A) (ids (n + 7))) (eqv H (var n) (var (n + 1))).
Proof.
  destruct inverse_ok as [[[[[[[[[w tH] e] ta] tb] tt] _] _] _] _]. destruct sphere_here as [[[[wP tP] _] _] shapeH_].
  eapply by_row; [exact (eqv_row false)| | | | |apply subst_ids]; cbn [arity result premises]; [now apply eqv_ok|exact w|repeat constructor; assumption|].
  rewrite <- e. now apply ids_into.
Qed.
Theorem eqv_of_ok : ok_tm G (eqv_of cell A inverse) (eqv A a b).
Proof.
  destruct inverse_ok as [[[[[[[[[w tH] e] ta] tb] tt] u] o] back] L]. destruct sphere_here as [[[[wP tP] args] _] shapeH_]. pose proof (sub_length T _ _ _ args) as L0.
  eapply by_row; [exact (eqv_row false)| | | |exact u|]; cbn [arity result premises]; [now apply eqv_ok|exact w|repeat constructor; assumption|].
  cbn [subst_ty]. rewrite back. unfold data_sub. now subs L0.
Qed.
Theorem eqv_arrow_ok : refl_good cell T A -> ok_tm G (eqv_arrow cell A inverse) (eqv (arr A a b) (arrow_of cell A a b (eqv_of cell A inverse)) t).
Proof.
  intros good. destruct inverse_ok as [[[[[[[[[w tH] e] ta] tb] tt] u] o] back] L]. destruct sphere_here as [[[[wP tP] args] _] shapeH_]. pose proof (sub_length T _ _ _ args) as L0.
  eapply by_row; [exact (eqv_row true)| | | |exact u|]; cbn [arity result premises].
  - apply eqv_ok; [exact w| |exact tt]. apply arrow_ok; try assumption; [now apply good_generic|exact eqv_here].
  - exact w.
  - repeat constructor; assumption.
  - cbn [subst_ty]. rewrite back, (arrow_subst _ _ _ _ _ o). cbn [subst_tm]. rewrite (ids_through _ _ L). unfold eqv_of, data_sub. now subs L0.
Qed.
End Inverse.
End Typed.
