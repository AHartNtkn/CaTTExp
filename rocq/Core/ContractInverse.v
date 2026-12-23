(* The arrow of an invertible cell and the operation (eqv), for every type of
   cells in every context (spec chapter 3 §3.2):
     coh t ≡ u wherever CaTT has coh t → u in the coherence case ([pure_eqv_ok]);
     |c| : a → b for c : a ≡ b, a coherence;
     eqv(t; s, s′, l, r) : a ≡ b for t : a → b with a left inverse s and a right
     inverse s′, and |eqv(t; …)| ≡ t.
   refl at the generic cell of the shape is a hypothesis, [refl_good]. It is
   checked up to dimension 6 in Core/ContractExamples.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Contract Core.ContractInduction.
From CaTTExp Require GraySupport.
Import ListNotations.

Section Contraction.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).
(* A context without ≡ has nothing to contract. *)
Lemma plan_leaves (G : Ctx K) : pure_ctx G = true -> plan refl_ G = Some ({| kept := numbered G; image := ids (len G) |}, []).
Proof.
  induction G as [|G IH A]; intros pure; [reflexivity|]. cbn [pure_ctx] in pure. apply andb_true_iff in pure as [p q]. cbn [plan len]. rewrite (IH p). cbn [image].
  rewrite (proj1 (subst_ids (len G))). destruct A; try discriminate; reflexivity.
Qed.
Section Motive.
Context (P : Ctx K) (B : Ty K).
Local Notation n := (len P).
(* Θ, y : B, c : a ≡ y contracts to Θ. *)
Theorem contraction_motive (a : Tm K) : ctx_in P = true -> ty_in (len P) B = true -> tm_in (len P) a = true ->
  tm_in (len P) (refl_ B a) = true -> contraction cell (motive_ctx P B a) (ind_labels P) = Some (P, start cell P B a, ids (len P)).
Proof.
  intros inP inB ina inr.  unfold contraction, contract, motive_ctx. cbn [run len].
  assert (none : forall i, i <> S n -> label_at (ind_labels P) i = None) by (intros i other; unfold label_at, ind_labels; cbn; destruct (Nat.eqb_spec i (S n)); [lia|reflexivity]).
  rewrite run_leaves by (intros; apply none; lia). cbn [take_entry]. rewrite (none n) by lia. cbn [take_entry leave kept image].
  replace (label_at (ind_labels P) (S n)) with (Some (gone true)) by (unfold label_at, ind_labels; cbn; now rewrite Nat.eqb_refl).
  rewrite !(proj1 (subst_ids n)). change (sub_extend (ids n) (var n)) with (@ids K (S n)). rewrite (proj1 (subst_ids (S n))). cbn [take_entry].
  assert (has : forall im, is_kept {| kept := numbered P ++ [(n, B)]; image := im |} n = true).
  { intros im. unfold is_kept. cbn [kept]. rewrite existsb_app. cbn. rewrite Nat.eqb_refl. apply orb_true_r. }
  unfold leave at 1 2. cbn [kept image]. rewrite has, (proj1 (proj2 vars_in) a n ina). cbn [negb andb].
  assert (one : set_var (S n) n a = sub_extend (ids n) a).
  { unfold set_var. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc, Nat.eqb_refl, arguments_ids; [reflexivity|]. intros i below. destruct (Nat.eqb_spec i n); [lia|reflexivity]. }
  unfold remove. rewrite one. cbn [kept image]. rewrite (proj1 (fixed P a) B inB), filter_app, (filter_below n) by apply numbered_below.
  cbn [filter fst]. rewrite Nat.eqb_refl. cbn [negb]. rewrite app_nil_r, (numbered_map (fun T => subst_ty T (sub_extend (ids n) a))).
  2: { intros i A' below inside. apply (fixed P a). apply (proj1 (in_more i n ltac:(lia))). exact inside. }
  2: exact inP.
  cbn [ids compose subst_tm]. rewrite (proj2 (proj2 unused)) by (rewrite ids_len; now apply ids_in). rewrite (proj2 (proj2 (subst_ids n))).
  replace (sub_lookup (sub_extend (ids n) a) n) with a by (cbn [sub_lookup]; now rewrite ids_len, Nat.eqb_refl).
  rewrite !seq_S, !map_app. cbn [map plus]. rewrite !arguments_snoc, arguments_ids by (intros; now apply f_equal, (proj2 (numbered_has P _ ltac:(eassumption)))).
  set (x := var (place n _)). set (y := var (place (S n) _)). set (new_ := sub_extend (sub_extend (ids n) x) y).
  assert (keeps : forall A, ty_in n A = true -> subst_ty A new_ = A).
  { intros A' inside. unfold new_. rewrite !(proj1 unused); [apply (subst_ids n)|..]; cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more n _ _) _ inside); lia. }
  assert (same : map (fun e => subst_ty (snd e) new_) (numbered P) = map snd (numbered P)).
  { rewrite <- (numbered_map (fun T => subst_ty T new_) P) at 2; [now rewrite map_map| |exact inP].
    intros i A' below inside. apply keeps. apply (proj1 (in_more i n ltac:(lia))). exact inside. }
  rewrite same, context_numbered, names. unfold start. cbn [compose subst_tm].
  assert (keep_tm : forall t : Tm K, tm_in n t = true -> subst_tm t new_ = t).
  { intros t inside. unfold new_. rewrite !(proj1 (proj2 unused)); [apply (subst_ids n)|..]; cbn [sub_len]; rewrite ids_len; refine (proj1 (proj2 (in_more n _ _)) _ inside); lia. }
  rewrite (keep_tm a ina), (keep_tm _ inr). unfold new_. rewrite !ids_past by (cbn [sub_len]; rewrite ids_len; lia). now rewrite (proj2 (proj2 (subst_ids n))).
Qed.

Lemma labels_motive k : pure_ctx P = true -> pure_ty B = true -> k < len P -> labels_for refl_ (motive_ctx P B (var k)) = ind_labels P.
Proof.
  intros p b below.  unfold labels_for, motive_ctx. cbn [plan]. rewrite (plan_leaves P p). cbn [image len]. rewrite (proj1 (subst_ids (len P))).
  assert (plainly : forall st c, choose st c B = None) by (intros; now destruct B). rewrite (proj1 (subst_ids n)) || idtac. rewrite plainly. cbn [take_entry]. unfold leave. cbn [kept image].
  change (sub_extend (ids n) (var n)) with (@ids K (S n)); rewrite (proj1 (subst_ids (S n)) (eqv _ (var k) (var n))); cbn [choose].
  match goal with |- context [is_kept ?st n] => assert (hn : is_kept st n = true) by (unfold is_kept; cbn [kept]; rewrite existsb_app; cbn; rewrite Nat.eqb_refl; apply orb_true_r);
    assert (hk : is_kept st k = true) by (unfold is_kept; cbn [kept]; rewrite existsb_app; now rewrite (proj1 (numbered_has P k below))) end.
  assert (e1 : Nat.eqb n k = false) by (apply Nat.eqb_neq; lia). assert (e2 : Nat.eqb k n = false) by (apply Nat.eqb_neq; lia).
  rewrite hn, hk. cbn [tm_vars is_in existsb kept]. rewrite e1, e2, numbered_lacks, numbered_keeps by lia. replace (Nat.ltb (n + place n [(n, B)]) k) with false by (symmetry; apply Nat.ltb_ge; lia).
  cbn [negb andb orb take_entry]. rewrite hn. cbn [tm_vars is_in existsb]. rewrite e1. reflexivity.
Qed.
End Motive.
End Contraction.

(* The reading of the side condition is CaTT's own term when nothing is contracted. *)
Lemma read_plain {K : Type} : (forall A : Ty K, deep_ty A = true -> read_ty A = plain_ty A) /\ (forall t : Tm K, deep_tm t = true -> read_tm t = plain_tm t) /\
  (forall G : Ctx K, deep_ctx G = true -> read_ctx G = plain_ctx G) /\ (forall s : Sub K, deep_sub s = true -> read_sub s = plain_sub s) /\ (forall d : Data K, True).
Proof.
  apply syntax_data_ind; intros; cbn [deep_ty deep_tm deep_ctx deep_sub] in *; try discriminate; try exact I; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; simpl;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => rewrite (H h); clear H end; reflexivity.
Qed.
Lemma deep_sphere {K : Type} (A : Ty K) : all_arrows A = true -> deep_ctx (poles A) = true /\ deep_ty (generic A) = true.
Proof.
  unfold poles, generic. induction A as [|B IH t u|B IH t u|k ix s]; cbn [all_arrows sphere]; try discriminate; [now split|]. intros below.
  specialize (IH below). destruct (sphere B) as [[P H] s]. cbn [fst snd] in *. destruct IH as [a b]. cbn [deep_ctx deep_ty deep_tm]. now rewrite a, b.
Qed.

Section Typed.
Ltac subs L := cbn [subst_ty subst_tm sub_lookup sub_len]; rewrite ?L; decide_eqs.
Ltac by_lookup := constructor; cbn [lookup len disk]; decide_eqs; reflexivity.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Local Notation same := (same_name K T).

Lemma pure_mixed : (forall t : Tm K, pure_tm t = true -> mixed_tm cell same t = true) /\ (forall s : Sub K, pure_sub s = true -> mixed_sub cell same s = true).
Proof. destruct (syntax_ind K (fun _ => True) (fun t => pure_tm t = true -> mixed_tm cell same t = true) (fun s => pure_sub s = true -> mixed_sub cell same s = true)) as [_ all]; try exact all; auto; intros; cbn in *; try discriminate; parts; rewrite ?andb_true_iff; auto. Qed.
Lemma pure_mixed_ty A : pure_ty A = true -> mixed_ty cell same A = true.
Proof. induction A; cbn [pure_ty mixed_ty]; try discriminate; auto. intros h. parts. now rewrite IHA, !(proj1 pure_mixed). Qed.
Lemma pure_mixed_ctx G : pure_ctx G = true -> mixed_ctx cell same G = true.
Proof. induction G; cbn [pure_ctx mixed_ctx]; auto. intros h. parts. now rewrite IHG, pure_mixed_ty. Qed.

(* A coherence whose context has no cell to contract *)
Theorem clean_ok D A G s : is_pasting D = true -> pure_ctx D = true -> mixed_ty cell same A = true -> side D A = true ->
  ok_ctx D -> ok_ty D A -> ok_sub G s D -> ok_tm G (coh_ cell D A s) (subst_ty A s).
Proof.
  intros ps pc m sd wD dA args.
  pose proof (run_leaves cell D [] (fun _ _ => eq_refl)) as r.
  assert (new : arguments (map (fun i => var (K := K) (place i (numbered D))) (seq 0 (len D))) = ids (len D)).
  { apply arguments_ids. intros i below. now rewrite (proj2 (numbered_has D i below)). }
  assert (c : contraction cell D [] = Some (D, ids (len D), ids (len D))).
  { unfold contraction, contract. rewrite r. cbn [kept image]. rewrite new, names, (proj2 (proj2 (subst_ids (len D)))).
    replace (map (fun e => subst_ty (snd e) (ids (len D))) (numbered D)) with (map snd (numbered D)); [now rewrite context_numbered|].
    apply map_ext. intros e. symmetry. apply (subst_ids (len D)). }
  assert (l : labels_for refl_ D = []) by (unfold labels_for; now rewrite (plan_leaves cell D pc)).
  unfold coh_, coherence. rewrite l. change (contract refl_ D []) with (contraction cell D []). rewrite c, (proj1 (subst_ids (len D))).
  pose proof (plain_row cell same name_refl globular_accept _ _ A _ _ _ c) as row. rewrite (proj1 (subst_ids (len D))) in row.
  unfold globular_accept in row. rewrite (pure_mixed_ctx D pc), pc, ps, sd, m in row.
  eapply (by_row T).
  - rewrite rows. exact row.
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
  intros ps pc pt dc dt case wD dA args. apply clean_ok; auto; [exact (pure_mixed_ty (arr B u v) pt)|].
  cbn [deep_ty] in dt. apply andb_true_iff in dt as [d1 dt]. apply andb_true_iff in dt as [d2 d3]. destruct (read_plain (K := K)) as [ty [tm [cx _]]].
  unfold side. destruct B; [discriminate case|..]; rewrite ?(cx D dc), (ty _ d1), (tm _ d2), (tm _ d3); exact case.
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
Lemma shapeH : has_arrows H = true /\ of_cells H = true.
Proof. destruct (has_arrows_generic A (arrows_cells A shape)) as [-> h]. now split. Qed.
Lemma into_disk : ok_sub (disk A) (start cell (disk A) H (var n)) D.
Proof. exact (start_ok cell T (disk A) H (var n) wdisk (proj2 shapeH) ddisk dtop good_generic). Qed.
Lemma wD : ok_ctx D. Proof. apply motive_ok; [exact (proj2 shapeH)|exact wdisk|exact ddisk|exact dtop]. Qed.
Lemma dB : ok_ty D B.
Proof.
  pose proof wD as w. unfold motive_ctx in *. inversion w as [|? ? w1 t1]; subst. apply ok_arr; [exact (proj1 shapeH)| |by_lookup|by_lookup].
  apply wk_ty; [exact w1|]. apply wk_ty; [exact wdisk|exact ddisk].
Qed.
Lemma at_disk : subst_ty B (start cell (disk A) H (var n)) = arr H (var n) (var n).
Proof.
  pose proof (ty_scope K T _ _ dH) as inside. unfold start. cbn [subst_ty len disk]. rewrite !(proj1 unused); [|cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more n _ _) _ inside); lia..].
  rewrite (proj1 (subst_ids _)). f_equal; cbn [subst_tm sub_lookup sub_len]; rewrite ids_len; cbn [ids sub_lookup]; rewrite ?ids_len; decide_eqs; reflexivity.
Qed.

Definition arrow_ix : Data K := index D (ind_labels (disk A)) B (disk A) (arr H (var n) (var n)) (ids (len (disk A))).
Lemma arrow_contracted : contraction cell D (ind_labels (disk A)) = Some (disk A, start cell (disk A) H (var n), ids (len (disk A))).
Proof.
  apply contraction_motive; [exact (ctx_scope K T _ wdisk)|exact (ty_scope K T _ _ ddisk)|exact (tm_scope K T _ _ _ dtop)|].
  exact (tm_scope K T _ _ _ (refl_typed cell T _ _ _ (proj2 shapeH) good_generic wdisk ddisk dtop)).
Qed.
Lemma arrow_row : term_rows K T (cell plain_name) arrow_ix = Some {| premises := [is_sub (disk A) (start cell (disk A) H (var n)) D]; arity := D; result := B |}.
Proof.
  rewrite rows. unfold arrow_ix, coh_rows. rewrite <- at_disk, (plain_row cell same name_refl _ _ _ _ _ _ _ arrow_contracted), at_disk.
  destruct (pure_sphere A below) as [pc pt]. destruct (deep_sphere A below) as [dc dt].
  assert (pD : pure_ctx (disk A) = true) by (unfold disk; cbn [pure_ctx]; now rewrite pc, pt).
  assert (dD : deep_ctx (disk A) = true) by (unfold disk; cbn [deep_ctx]; now rewrite dc, dt).
  assert (mD : mixed_ctx cell same D = true).
  { unfold motive_ctx. cbn [mixed_ctx mixed_ty mixed_tm]. now rewrite (pure_mixed_ctx _ pD), (pure_mixed_ty _ pt). }
  assert (mB : mixed_ty cell same B = true) by (cbn [mixed_ty mixed_tm]; now rewrite (pure_mixed_ty _ pt)).
  destruct (Side.unit_shape A below) as [ps op].
  assert (condition : side (disk A) (arr H (var n) (var n)) = true).
  { unfold side. destruct (read_plain (K := K)) as [ty [_ [cx _]]]. rewrite (cx _ dD), (ty _ dt). exact op. }
  unfold globular_accept. rewrite mD, mB, (pure_mixed_ctx _ pD), pD, condition. unfold disk at 1. rewrite ps. reflexivity.
Qed.
Lemma arrow_given : ok_all K T (given {| premises := [is_sub (disk A) (start cell (disk A) H (var n)) D]; arity := D; result := B |}).
Proof. apply ok_and; [exact (ok_is_ty K T _ _ wD dB)|]. apply ok_and; [exact (ok_is_sub K T _ _ _ wdisk into_disk)|constructor]. Qed.
Lemma arrow_term a b c : arrow_of cell A a b c = former (cell plain_name) arrow_ix (sub_extend (sub_extend (sub_extend (boundary A) a) b) c).
Proof.
  unfold arrow_of, coh_, coherence. change (extend (extend (extend (poles A) H) H) (eqv H (var n) (var (S n)))) with D.
  destruct (pure_sphere A below) as [pc pt]. rewrite labels_motive; [|unfold disk; cbn [pure_ctx]; now rewrite pc, pt|exact pt|unfold disk; cbn [len]; lia].
  change (contract refl_ D (ind_labels (disk A))) with (contraction cell D (ind_labels (disk A))). rewrite arrow_contracted, at_disk. reflexivity.
Qed.
End Arrow.

(* |c| : a → b *)
Theorem arrow_ok G A a b c : refl_good cell T A -> ok_ctx G -> has_arrows A = true -> ok_ty G A -> ok_tm G a A -> ok_tm G b A -> ok_tm G c (eqv A a b) ->
  ok_tm G (arrow_of cell A a b c) (arr A a b).
Proof.
  intros good wfG shape dA da db dc. pose proof (arrows_below T G A shape dA) as below. destruct (sphere_ok T G A (arrows_cells A shape) dA) as [[[wP tP] args] back].
  pose proof (sub_length T _ _ _ args) as L.
  assert (off : forall r t, len (poles A) <= sub_len r -> subst_ty (generic A) (sub_extend r t) = subst_ty (generic A) r).
  { intros r t le. apply unused. apply (proj1 (in_more _ _ le)). exact (ty_scope K T _ _ tP). }
  rewrite (arrow_term A shape below good wP tP).
  replace (arr A a b) with (subst_ty (arr (generic A) (var (len (poles A))) (var (S (len (poles A))))) (sub_extend (sub_extend (sub_extend (boundary A) a) b) c)).
  - eapply (ok_former K T G _ _ _ _ (arrow_row A shape below good wP tP) (arrow_given A shape good wP tP)).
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
  destruct (sphere_ok T G A (arrows_cells A shape) dA) as [[[u v] w] z]. repeat split; auto.
  destruct (has_arrows_generic A (arrows_cells A shape)) as [-> _]. exact shape.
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
  rewrite rows. unfold cell_ix, coh_rows. cbn [coh_rows_with]. destruct (generic_shape A) as [-> [-> _]]. rewrite (proj1 (eqb_refl K same name_refl)), (snd sphere_here). reflexivity.
Qed.
Lemma eqv_here : ok_tm (inverse_ctx H) (former (cell (eqv_name false)) (cell_ix A) (ids (n + 7))) (eqv H (var n) (var (n + 1))).
Proof.
  destruct inverse_ok as [[[[[[[[[w tH] e] ta] tb] tt] _] _] _] _]. destruct sphere_here as [[[[wP tP] _] _] shapeH_].
  eapply by_row; [exact (eqv_row false)| | | | |apply subst_ids]; cbn [arity result premises]; [apply eqv_ok; [now apply arrows_cells|assumption..]|exact w|repeat constructor; assumption|].
  rewrite <- e. now apply ids_into.
Qed.
Theorem eqv_of_ok : ok_tm G (eqv_of cell A inverse) (eqv A a b).
Proof.
  destruct inverse_ok as [[[[[[[[[w tH] e] ta] tb] tt] u] o] back] L]. destruct sphere_here as [[[[wP tP] args] _] shapeH_]. pose proof (sub_length T _ _ _ args) as L0.
  eapply by_row; [exact (eqv_row false)| | | |exact u|]; cbn [arity result premises]; [apply eqv_ok; [now apply arrows_cells|assumption..]|exact w|repeat constructor; assumption|].
  cbn [subst_ty]. rewrite back. unfold data_sub. now subs L0.
Qed.
Theorem eqv_arrow_ok : refl_good cell T A -> ok_tm G (eqv_arrow cell A inverse) (eqv (arr A a b) (arrow_of cell A a b (eqv_of cell A inverse)) t).
Proof.
  intros good. destruct inverse_ok as [[[[[[[[[w tH] e] ta] tb] tt] u] o] back] L]. destruct sphere_here as [[[[wP tP] args] _] shapeH_]. pose proof (sub_length T _ _ _ args) as L0.
  eapply by_row; [exact (eqv_row true)| | | |exact u|]; cbn [arity result premises].
  - apply eqv_ok; [reflexivity|exact w| |exact tt]. apply arrow_ok; try assumption; [now apply good_generic|exact eqv_here].
  - exact w.
  - repeat constructor; assumption.
  - cbn [subst_ty]. rewrite back, (arrow_subst _ _ _ _ _ o). cbn [subst_tm]. rewrite (ids_through _ _ L). unfold eqv_of, data_sub. now subs L0.
Qed.
End Inverse.
End Typed.
