(* Operations on cells of type ≡ and on their arrows that commute with every
   substitution, for any type of cells W in any context:
     div         from p : x ≡ y and q : x ≡ z the cell y ≡ z, by induction on p;
     right_cell  f ; |refl| ≡ f,  left_cell  |refl| ; f ≡ f,  one_cell  |refl| ≡ 1.
   The last three are coherences over a disk, in every dimension. Core/SameArrow.v
   uses them. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery Core.ContractLater.
From CaTTExp Require GraySupport DesArity DesUnits DesUnitLaws.
Import ListNotations.
Ltac subs L := cbn [subst_ty subst_tm sub_lookup sub_len]; rewrite ?L; decide_eqs.

Lemma wider {K} n m (A : Ty K) : n <= m -> ty_in n A = true -> ty_in m A = true. Proof. intros le. exact (proj1 (in_more n m le) A). Qed.
Lemma wider_tm {K} n m (t : Tm K) : n <= m -> tm_in n t = true -> tm_in m t = true. Proof. intros le. exact (proj1 (proj2 (in_more n m le)) t). Qed.
(* The operations used below commute with every substitution. *)
Section Stable.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).
Lemma generic_subst W s : generic (subst_ty W s) = @generic K W. Proof. apply sphere_subst. Qed.
Lemma poles_subst W s : poles (subst_ty W s) = @poles K W. Proof. apply sphere_subst. Qed.
Lemma boundary_subst W s : boundary (subst_ty W s) = compose (@boundary K W) s.
Proof.
  unfold boundary. induction W as [|B IH t u|B IH t u|]; cbn [subst_ty sphere]; auto; destruct (sphere B) as [[P G] r], (sphere (subst_ty B s)) as [[P' G'] r']; cbn [snd compose] in *; now rewrite IH.
Qed.
Lemma dim_subst W s : dim (subst_ty W s) = @dim K W. Proof. induction W; cbn [subst_ty dim]; congruence. Qed.
Lemma refl_subst W u s : subst_tm (refl_ W u) s = refl_ (subst_ty W s) (subst_tm u s).
Proof. unfold Contract.refl_. cbn [refl_at]. rewrite coherence_subst, dim_subst, generic_subst, poles_subst, boundary_subst. reflexivity. Qed.
Lemma then_subst_any W x y z p q s : subst_tm (then_ W x y z p q) s = then_ (subst_ty W s) (subst_tm x s) (subst_tm y s) (subst_tm z s) (subst_tm p s) (@subst_tm K q s).
Proof. unfold then_, then_ctx. rewrite generic_subst, poles_subst, boundary_subst. reflexivity. Qed.
Lemma unit_subst_any W x s : subst_tm (unit_ W x) s = unit_ (subst_ty W s) (@subst_tm K x s).
Proof. unfold unit_. rewrite generic_subst, poles_subst, boundary_subst. reflexivity. Qed.
Lemma arrow_subst_any W a b c s : subst_tm (arrow_of cell W a b c) s = arrow_of cell (subst_ty W s) (subst_tm a s) (subst_tm b s) (subst_tm c s).
Proof. unfold arrow_of, coh_. rewrite coherence_subst, generic_subst, poles_subst, boundary_subst. reflexivity. Qed.
Definition eqv_at W a b t s s' l r : Tm K := eqv_of cell W (data_sub W a b t s s' l r).
Lemma eqv_at_subst W a b t s s' l r q : subst_tm (eqv_at W a b t s s' l r) q =
  eqv_at (subst_ty W q) (subst_tm a q) (subst_tm b q) (subst_tm t q) (subst_tm s q) (subst_tm s' q) (subst_tm l q) (subst_tm r q).
Proof. unfold eqv_at, eqv_of, cell_ix, data_sub. rewrite generic_subst, boundary_subst. reflexivity. Qed.
(* From p : x ≡ y and q : x ≡ z the cell y ≡ z, by induction on p *)
Definition fork (W : Ty K) : Ctx K := let G := generic W in let n := len (poles W) in extend (extend (extend (poles W) G) G) (eqv G (var n) (var (S n))).
Definition div (W : Ty K) (x y z p q : Tm K) : Tm K := let G := generic W in let n := len (poles W) in
  J cell (fork W) G (var n) (eqv G (var (n + 3)) (var (S n))) (sub_extend (sub_extend (sub_extend (boundary W) x) z) q) q y p.
End Stable.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Local Notation div := (div cell).

Section Div.
Context (G : Ctx K) (W : Ty K) (cW : of_cells W = true) (dW : ok_ty G W).
Local Notation H := (generic W). Local Notation n := (len (poles W)).
Local Notation F := (extend (extend (extend (poles W) H) H) (eqv H (var n) (var (S n)))).
Local Notation A := (eqv H (var (n + 3)) (var (S n))).
Lemma gens : ok_ctx (poles W) * ok_ty (poles W) H * ok_sub G (boundary W) (poles W) * (subst_ty H (boundary W) = W) * (of_cells H = true).
Proof. destruct (sphere_ok T G W cW dW) as [[[a b] c] d]. destruct (has_arrows_generic W cW) as [_ e]. repeat split; auto. Qed.
Lemma L : sub_len (boundary W) = n. Proof. destruct gens as [[[[_ _] b] _] _]. exact (sub_length T _ _ _ b). Qed.
Lemma off (r : Sub K) t : n <= sub_len r -> subst_ty H (sub_extend r t) = subst_ty H r.
Proof. intros le. destruct gens as [[[[_ t0] _] _] _]. apply (proj1 unused). exact (proj1 (in_more n _ le) _ (ty_scope K T _ _ t0)). Qed.
Lemma fork_ok : ok_ctx F * ok_ty F H * ok_tm F (var n) H * ok_tm F (var (S n)) H * ok_tm F (var (n + 2)) (eqv H (var n) (var (S n))).
Proof.
  destruct gens as [[[[w t] _] _] cH]. destruct (pair_ok T _ _ w t) as [[[a b] c] d]. assert (e : ok_ty (extend (extend (poles W) H) H) (eqv H (var n) (var (S n)))) by now constructor.
  repeat split; [now constructor|now apply wk_ty|now apply wk_tm|now apply wk_tm|]. replace (n + 2) with (len (extend (extend (poles W) H) H)) by (cbn; lia). apply last_ok.
Qed.
Lemma fork_motive : ok_ty (motive_ctx F H (var n)) A.
Proof.
  destruct fork_ok as [[[[w t] x] z] _]. destruct gens as [_ cH]. pose proof (motive_ok T F H (var n) cH w t x) as wM. unfold motive_ctx in *. inversion wM; subst.
  assert (w1 : ok_ctx (extend F H)) by now constructor.
  assert (y : ok_tm (extend F H) (var (n + 3)) H) by (replace (n + 3) with (len F) by (cbn; lia); apply last_ok).
  assert (z1 : ok_tm (extend F H) (var (S n)) H) by exact (wk_tm T F H _ _ w z).
  constructor; [exact cH|exact (wk_ty T _ _ _ w1 (wk_ty T _ _ _ w t))|exact (wk_tm T _ _ _ _ w1 y)|exact (wk_tm T _ _ _ _ w1 z1)].
Qed.
Lemma fork_sub x z q : ok_tm G x W -> ok_tm G z W -> ok_tm G q (eqv W x z) -> ok_sub G (sub_extend (sub_extend (sub_extend (boundary W) x) z) q) F.
Proof.
  intros dx dz dq. destruct gens as [[[[w t] b] back] _]. pose proof L as l. repeat (constructor; [|]); auto; rewrite ?off by (cbn [sub_len]; lia); rewrite ?back; auto.
  cbn [subst_ty]. rewrite !off by (cbn [sub_len]; lia). rewrite back. now subs l.
Qed.
Lemma fork_refl : at_refl cell F H (var n) A = eqv H (var n) (var (S n)).
Proof.
  assert (inH : ty_in n H = true) by (destruct gens as [[[[_ t] _] _] _]; exact (ty_scope K T _ _ t)).
  unfold at_refl. cbn [len subst_ty subst_tm]. do 2 rewrite (proj1 unused) by (cbn [sub_len]; rewrite ids_len; apply (wider n); [lia|exact inH]).
  rewrite (proj1 (subst_ids _)). f_equal; cbn [sub_lookup sub_len]; rewrite ids_len; decide_eqs; [reflexivity|]. apply ids_lookup.
Qed.
Theorem div_ok x y z p q : ok_ctx G -> ok_tm G x W -> ok_tm G y W -> ok_tm G z W -> ok_tm G p (eqv W x y) -> ok_tm G q (eqv W x z) -> ok_tm G (div W x y z p q) (eqv W y z).
Proof.
  intros wG dx dy dz dp dq. destruct fork_ok as [[[[w t] vx] _] _]. destruct gens as [[_ back] cH]. pose proof L as l. pose proof (fork_sub x z q dx dz dq) as args.
  assert (e : eqv W y z = subst_ty A (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary W) x) z) q) y) p)).
  { cbn [subst_ty]. rewrite !off by (cbn [sub_len]; lia). rewrite back. now subs l. }
  rewrite e. unfold ArrowLaws.div. apply (J_ok cell T rows name_refl F H (var n) A w cH t vx eq_refl eq_refl fork_motive); [exact args|rewrite fork_refl| |];
    cbn [subst_ty]; rewrite ?off by (cbn [sub_len]; lia); rewrite ?back; now subs l.
Qed.
Lemma refl_fork x z q : subst_tm (refl_ H (var n)) (sub_extend (sub_extend (sub_extend (boundary W) x) z) q) = refl_ W x.
Proof. rewrite refl_subst, !off by (cbn [sub_len]; rewrite L; lia). destruct gens as [[_ ->] _]. f_equal. pose proof L as l. now subs l. Qed.
Theorem div_comp x z q : ok_ctx G -> ok_tm G x W -> ok_tm G z W -> ok_tm G q (eqv W x z) -> { t & ok_tm G t (eqv (eqv W x z) (div W x x z (refl_ W x) q) q) }.
Proof.
  intros wG dx dz dq. destruct fork_ok as [[[[w t] vx] _] _]. destruct gens as [[_ back] cH]. pose proof L as l. pose proof (fork_sub x z q dx dz dq) as args.
  assert (e : subst_ty (at_refl cell F H (var n) A) (sub_extend (sub_extend (sub_extend (boundary W) x) z) q) = eqv W x z).
  { rewrite fork_refl. cbn [subst_ty]. rewrite !off by (cbn [sub_len]; lia). rewrite back. now subs l. }
  pose proof (J_comp_ok cell T rows name_refl F H (var n) A w cH t vx eq_refl eq_refl fork_motive G _ q args ltac:(rewrite e; exact dq)) as c. rewrite e, refl_fork in c.
  eexists. unfold ArrowLaws.div. cbn [subst_tm] in c. replace (sub_lookup _ n) with x in c by (now subs l). exact c.
Qed.
Lemma div_subst x y z p q s : subst_tm (div W x y z p q) s = div (subst_ty W s) (subst_tm x s) (subst_tm y s) (subst_tm z s) (subst_tm p s) (subst_tm q s).
Proof.
  destruct fork_ok as [[[[w t] vx] _] _]. destruct gens as [_ cH]. unfold ArrowLaws.div, fork. rewrite generic_subst, poles_subst, boundary_subst. unfold J, ind, via.
  rewrite (contracted cell T F H (var n) A w cH t vx fork_motive (refl_any cell T rows name_refl F H cH t)). reflexivity.
Qed.
End Div.

(* f ; |refl| ≡ f,  |refl| ; f ≡ f  and  |refl| ≡ 1, for every type of cells that
   arrows live over: coherences over a disk *)
Hypothesis unit_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (extend (poles A) (generic A)) = true /\
  coherence_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) ||
  operation_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) = true.
Hypothesis then_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (then_ctx A) = true /\
  coherence_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) || operation_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) = true.
Definition idc (W : Ty K) (x : Tm K) : Tm K := arrow_of cell W x x (refl_ W x).
Lemma idc_ok G W x : ok_ctx G -> has_arrows W = true -> ok_ty G W -> ok_tm G x W -> ok_tm G (idc W x) (arr W x x).
Proof.
  intros wG h dW dx. pose proof (arrows_cells _ h) as c. apply (arrow_ok cell T rows name_refl); auto; [exact (refl_any cell T rows name_refl G W c dW)|now apply refl_ok].
Qed.
Lemma idc_subst W x s : subst_tm (idc W x) s = idc (subst_ty W s) (subst_tm x s).
Proof. unfold idc. now rewrite arrow_subst_any, refl_subst. Qed.
Section UnitLaws.
Context (m : nat).
Local Notation H := (arrows (K := K) m). Local Notation x := (var (K := K) (m + m)). Local Notation y := (var (K := K) (S (m + m))). Local Notation f := (var (K := K) (S m + S m)).
Lemma H_parts : poles H = poles (shape m 0) /\ generic H = H /\ boundary H = ids (m + m) /\ len (poles H) = m + m /\ all_arrows H = true.
Proof. destruct (sphere_arrows (K := K) m) as [e l]. unfold poles, generic, boundary in *. rewrite e in *. cbn [fst snd shape] in *. rewrite e. repeat split; auto. clear. induction m; cbn; auto. Qed.
Lemma H_has : has_arrows H = true. Proof. now destruct m. Qed.
Lemma read_idc (v : Tm K) : exists b, read_tm (idc H v) = DesArity.identity m b (read_tm v).
Proof.
  destruct H_parts as (_ & g & b & l & all). destruct (shape_ok T m 0) as [w t]. cbn [shape] in *. unfold idc.
  rewrite (arrow_term cell T H H_has all (refl_every cell T rows name_refl m 0) w ltac:(rewrite g; exact t)). unfold arrow_ix, index. cbn [read_tm]. rewrite g, b, l.
  exists (old_ids (m + m)). unfold DesArity.identity. rewrite <- (read_base (K := K)), <- (read_arrows (K := K)). f_equal.
  unfold disk. cbn [len]. rewrite l. cbn [read_sub ids pick]. f_equal.
  - apply pick_ids. intros i lt. cbn [Old.sub_lookup Old.sub_len]. rewrite read_len, ids_len. destruct (Nat.eqb_spec i (S (S (m + m)))); [lia|]. destruct (Nat.eqb_spec i (S (m + m))); [lia|]. destruct (Nat.eqb_spec i (m + m)); [lia|]. apply read_ids_lookup.
  - cbn [Old.sub_lookup Old.sub_len]. rewrite read_len, ids_len. now decide_eqs.
Qed.
Lemma read_unit (v : Tm K) : exists b, read_tm (unit_ H v) = DesArity.identity m b (read_tm v).
Proof.
  destruct H_parts as (_ & g & b & l & all). unfold unit_. rewrite g, b, l. eexists. cbn [read_tm read_sub]. unfold DesArity.identity. rewrite <- (read_base (K := K)), <- (read_arrows (K := K)). f_equal.
  unfold tower_ctx, disk. now rewrite g.
Qed.
Lemma D_eq : tower_ctx (K := K) (S m) 0 = extend (extend (extend (poles H) H) H) (arr H x y).
Proof.
  unfold tower_ctx, disk. pose proof (generic_of (K := K) (S m) 0) as g. cbn [shape] in g. rewrite g. unfold poles at 1. cbn [arrows sphere]. now rewrite (proj1 (sphere_arrows m)).
Qed.
Lemma read_then (a b c p q : Tm K) : exists d, Old.sub_len Empty_set d = m + m /\ read_tm (then_ H a b c p q) = DesArity.composition m d (read_tm a) (read_tm b) (read_tm p) (read_tm c) (read_tm q).
Proof.
  destruct H_parts as (_ & g & bd & l & all). unfold then_. exists (read_sub (ids (K := K) (m + m))). split; [now rewrite read_len, ids_len|]. rewrite bd, l. cbn [read_tm read_sub]. unfold DesArity.composition. f_equal.
  - unfold then_ctx. rewrite g, l. unfold DesArity.composition_context. rewrite <- (read_base (K := K) (S m)), D_eq.
    cbn [read_ctx read_ty read_tm]. rewrite read_arrows. now replace (m + m + 3) with (3 + (m + m)) by lia.
  - cbn [read_ty read_tm]. rewrite g, read_arrows. now replace (m + m + 3) with (3 + (m + m)) by lia.
Qed.
Local Notation mixed := (mixed_tm cell (same_name K T)).
Lemma mixed_former ix s : mixed (former (cell plain_name) ix s) = mixed_sub cell (same_name K T) s.
Proof. change (is_plain cell (same_name K T) (cell plain_name) && mixed_sub cell (same_name K T) s = mixed_sub cell (same_name K T) s). unfold is_plain. now rewrite name_refl. Qed.
Lemma mixed_coh X A s : mixed (coh X A s) = mixed_sub cell (same_name K T) s. Proof. reflexivity. Qed.
Lemma mixed_more s t : mixed_sub cell (same_name K T) (sub_extend s t) = mixed_sub cell (same_name K T) s && mixed t. Proof. reflexivity. Qed.
Lemma mixed_var i : mixed (var i) = true. Proof. reflexivity. Qed.
Lemma mixed_eqv A t u : mixed_ty cell (same_name K T) (eqv A t u) = mixed_ty cell (same_name K T) A && (mixed t && mixed u). Proof. reflexivity. Qed.
Lemma mixed_arr A t u : mixed_ty cell (same_name K T) (arr A t u) = mixed_ty cell (same_name K T) A && (mixed t && mixed u). Proof. reflexivity. Qed.
Ltac mix := repeat rewrite ?mixed_former, ?mixed_coh, ?mixed_more, ?mixed_var, ?mixed_eqv, ?mixed_arr.
Lemma refl_mixed (v : Tm K) : mixed_tm cell (same_name K T) v = true -> mixed_tm cell (same_name K T) (refl_ H v) = true.
Proof.
  intros h. destruct H_parts as (_ & g & b & l & _). rewrite (refl_of_shape cell H m 0 v g eq_refl (shape_dim m 0)). unfold coh_. rewrite coherence_tower by (first [exact (refl_in cell)|intros _; exact (refl_steady_ cell)]). mix. now rewrite b, h, (mixed_ids cell T).
Qed.
Lemma idc_mixed (v : Tm K) : mixed_tm cell (same_name K T) v = true -> mixed_tm cell (same_name K T) (idc H v) = true.
Proof.
  intros h. destruct H_parts as (_ & g & b & l & all). destruct (shape_ok T m 0) as [w t]. cbn [shape] in *. unfold idc.
  rewrite (arrow_term cell T H H_has all (refl_every cell T rows name_refl m 0) w ltac:(rewrite g; exact t)). mix. now rewrite b, h, (refl_mixed v h), (mixed_ids cell T).
Qed.
Definition right_law : Ty K := eqv (arr H x y) (then_ H x y y f (idc H y)) f.
Definition left_law : Ty K := eqv (arr H x y) (then_ H x x y (idc H x) f) f.
Definition one_law : Ty K := eqv (arr H x x) (idc H x) (unit_ H x).
Local Notation D := (tower_ctx (K := K) (S m) 0).
Lemma D_ok : ok_ctx D * ok_ty D H * ok_tm D x H * ok_tm D y H * ok_tm D f (arr H x y).
Proof.
  destruct (shape_ok T m 0) as [w t]. cbn [shape] in *. destruct (pair_ok T _ _ w t) as [[[a b] c] d]. destruct H_parts as (_ & _ & _ & l & _). rewrite l in c, d. rewrite D_eq.
  assert (e : ok_ty (extend (extend (poles H) H) H) (arr H x y)) by (constructor; auto using H_has).
  repeat split; [now constructor|now apply wk_ty|now apply wk_tm|now apply wk_tm|]. replace (S m + S m) with (len (extend (extend (poles H) H) H)) by (cbn [len]; lia). apply last_ok.
Qed.
Lemma over_disk A G s : side D A = true -> mixed_ty cell (same_name K T) A = true -> ok_ty D A -> ok_sub G s D -> ok_tm G (coh_ cell D A s) (subst_ty A s).
Proof.
  intros side_ mixed dA args. apply (tower_coherence cell T rows name_refl); auto; [apply (kappa_ok cell T rows name_refl)|]. cbn [kappa_at]. now rewrite (proj1 (subst_ids _)).
Qed.
Lemma side_laws t u : GraySupport.top_support (read_tm t) = [[S m + S m]] -> GraySupport.top_support (read_tm u) = [[S m + S m]] -> side D (eqv (arr H x y) t u) = true.
Proof.
  intros e1 e2. cbn [side]. rewrite read_base. apply (join cell (S m) 0); [lia|now rewrite e1, e2|]. intros _. rewrite e1. now left.
Qed.
Lemma mixed_H : mixed_ty cell (same_name K T) H = true. Proof. exact (mixed_shape cell T m 0). Qed.
Lemma right_term_ok G s : ok_sub G s D -> ok_tm G (coh_ cell D right_law s) (subst_ty right_law s).
Proof.
  intros args. destruct D_ok as [[[[w t] dx] dy] df]. apply over_disk; [| | |exact args].
  - apply side_laws; [|reflexivity]. destruct (read_idc y) as [b e]. destruct (read_then x y y f (idc H y)) as (d & l & ->). rewrite e. now apply DesUnitLaws.right_unit_top.
  - unfold right_law, left_law, then_. destruct H_parts as (_ & _ & b & _). mix. rewrite b, (mixed_ids cell T), (idc_mixed y eq_refl), mixed_H. reflexivity.
  - apply eqv_ok; [reflexivity|exact w| |exact df]. apply (then_ok T then_shape); auto using H_has. apply idc_ok; auto using H_has.
Qed.
Lemma left_term_ok G s : ok_sub G s D -> ok_tm G (coh_ cell D left_law s) (subst_ty left_law s).
Proof.
  intros args. destruct D_ok as [[[[w t] dx] dy] df]. apply over_disk; [| | |exact args].
  - apply side_laws; [|reflexivity]. destruct (read_idc x) as [b e]. destruct (read_then x x y (idc H x) f) as (d & l & ->). rewrite e. now apply DesUnitLaws.left_unit_top.
  - unfold right_law, left_law, then_. destruct H_parts as (_ & _ & b & _). mix. rewrite b, (mixed_ids cell T), (idc_mixed x eq_refl), mixed_H. reflexivity.
  - apply eqv_ok; [reflexivity|exact w| |exact df]. apply (then_ok T then_shape); auto using H_has. apply idc_ok; auto using H_has.
Qed.
Lemma one_law_ok G s : ok_sub G s (tower_ctx m 0) -> { t & ok_tm G t (subst_ty one_law s) }.
Proof.
  intros args. eexists. pose proof (tower_ok T m 0) as w. destruct (top_ok T m 0) as [t dx]. cbn [shape] in *. rewrite Nat.add_0_r in dx.
  unfold one_law. apply (tower_coherence cell T rows name_refl m 0); [apply (kappa_ok cell T rows name_refl)| | | |exact args].
  - unfold unit_. destruct H_parts as (_ & _ & b & _). mix. rewrite (idc_mixed x eq_refl), mixed_H. now rewrite b, (mixed_ids cell T).
  - cbn [kappa_at]. rewrite (proj1 (subst_ids _)). cbn [side]. rewrite read_base. change (arr H x x) with (arr (type_at refl_ m 0) x x).
    destruct (read_idc x) as [b e]. destruct (read_unit x) as [b' e']. apply (join cell m 1); [lia| |discriminate]. now rewrite e, e', !DesUnitLaws.identity_top.
  - apply eqv_ok; [reflexivity|exact w|apply idc_ok; auto using H_has|apply (unit_ok T unit_shape); auto using H_has].
Qed.
End UnitLaws.

(* The two unit laws at any type of cells that arrows live over *)
Definition arrow_disk (W : Ty K) : Ctx K := let H := generic W in let n := len (poles W) in extend (extend (extend (poles W) H) H) (arr H (var n) (var (S n))).
Definition right_cell (W : Ty K) (x y f : Tm K) : Tm K := let H := generic W in let n := len (poles W) in let Y := var (S n) in let g := var (n + 2) in
  coh_ cell (arrow_disk W) (eqv (arr H (var n) Y) (then_ H (var n) Y Y g (idc H Y)) g) (sub_extend (sub_extend (sub_extend (boundary W) x) y) f).
Definition left_cell (W : Ty K) (x y f : Tm K) : Tm K := let H := generic W in let n := len (poles W) in let X := var n in let g := var (n + 2) in
  coh_ cell (arrow_disk W) (eqv (arr H X (var (S n))) (then_ H X X (var (S n)) (idc H X) g) g) (sub_extend (sub_extend (sub_extend (boundary W) x) y) f).
Lemma right_cell_subst W x y f s : subst_tm (right_cell W x y f) s = right_cell (subst_ty W s) (subst_tm x s) (subst_tm y s) (subst_tm f s).
Proof. unfold right_cell, arrow_disk, coh_. now rewrite coherence_subst, generic_subst, poles_subst, boundary_subst. Qed.
Lemma left_cell_subst W x y f s : subst_tm (left_cell W x y f) s = left_cell (subst_ty W s) (subst_tm x s) (subst_tm y s) (subst_tm f s).
Proof. unfold left_cell, arrow_disk, coh_. now rewrite coherence_subst, generic_subst, poles_subst, boundary_subst. Qed.
Section AnyLaw.
Context (G : Ctx K) (W : Ty K) (hW : has_arrows W = true) (dW : ok_ty G W).
Lemma arrow_code : { m | generic W = arrows m /\ poles W = poles (arrows (K := K) m) /\ len (poles W) = m + m }.
Proof.
  pose proof (arrows_below T G W hW dW) as all. destruct (arrows_code W all) as [g l]. exists (dim W). cbn [shape] in g. repeat split; auto. rewrite <- g. symmetry. apply generic_shape.
Qed.
Lemma at_arrow x y f : ok_tm G x W -> ok_tm G y W -> ok_tm G f (arr W x y) ->
  let s := sub_extend (sub_extend (sub_extend (boundary W) x) y) f in ok_sub G s (arrow_disk W) * (subst_ty (generic W) s = W) *
  (subst_tm (var (len (poles W))) s = x) * (subst_tm (var (S (len (poles W)))) s = y) * (subst_tm (var (len (poles W) + 2)) s = f).
Proof.
  intros dx dy df s. pose proof (arrows_cells _ hW) as cW. destruct (gens G W cW dW) as [[[[w t] b] back] _]. pose proof (L G W cW dW) as l. unfold s.
  assert (e1 : subst_ty (generic W) (sub_extend (sub_extend (boundary W) x) y) = W) by (rewrite !(off G W cW dW) by (cbn [sub_len]; lia); exact back).
  repeat split; [|now rewrite (off G W cW dW) by (cbn [sub_len]; lia)|now subs l|now subs l|now subs l].
  unfold arrow_disk. repeat (constructor; [|]); auto; [now rewrite back|rewrite (off G W cW dW) by (cbn [sub_len]; lia); now rewrite back|]. cbn [subst_ty]. rewrite e1. now subs l.
Qed.
Lemma right_cell_ok x y f : ok_tm G x W -> ok_tm G y W -> ok_tm G f (arr W x y) -> ok_tm G (right_cell W x y f) (eqv (arr W x y) (then_ W x y y f (idc W y)) f).
Proof.
  intros dx dy df. destruct (at_arrow x y f dx dy df) as [[[[args eW] ex] ey] ef]. destruct arrow_code as (m & g & p & l).
  assert (e : arrow_disk W = tower_ctx (S m) 0) by (unfold arrow_disk; rewrite D_eq, g, p, <- p, l; reflexivity). pose proof (right_term_ok m G _ ltac:(rewrite <- e; exact args)) as d.
  unfold right_cell. rewrite e, g, l. replace (m + m + 2) with (S m + S m) by lia. change (eqv (arr (arrows m) _ _) _ _) with (right_law m). refine (eq_rect _ (fun X => ok_tm G _ X) d _ _).
  unfold right_law. cbn [subst_ty]. rewrite then_subst_any, idc_subst, <- g, eW. rewrite l in ex, ey, ef. replace (m + m + 2) with (S m + S m) in ef by lia. now rewrite ex, ey, ef.
Qed.
Lemma left_cell_ok x y f : ok_tm G x W -> ok_tm G y W -> ok_tm G f (arr W x y) -> ok_tm G (left_cell W x y f) (eqv (arr W x y) (then_ W x x y (idc W x) f) f).
Proof.
  intros dx dy df. destruct (at_arrow x y f dx dy df) as [[[[args eW] ex] ey] ef]. destruct arrow_code as (m & g & p & l).
  assert (e : arrow_disk W = tower_ctx (S m) 0) by (unfold arrow_disk; rewrite D_eq, g, p, <- p, l; reflexivity). pose proof (left_term_ok m G _ ltac:(rewrite <- e; exact args)) as d.
  unfold left_cell. rewrite e, g, l. replace (m + m + 2) with (S m + S m) by lia. change (eqv (arr (arrows m) _ _) _ _) with (left_law m). refine (eq_rect _ (fun X => ok_tm G _ X) d _ _).
  unfold left_law. cbn [subst_ty]. rewrite then_subst_any, idc_subst, <- g, eW. rewrite l in ex, ey, ef. replace (m + m + 2) with (S m + S m) in ef by lia. now rewrite ex, ey, ef.
Qed.
Lemma one_cell x : ok_tm G x W -> { t & ok_tm G t (eqv (arr W x x) (idc W x) (unit_ W x)) }.
Proof.
  intros dx. pose proof (arrows_cells _ hW) as cW. destruct (gens G W cW dW) as [[[[w t] b] back] _]. pose proof (L G W cW dW) as l0. destruct arrow_code as (m & g & p & l).
  assert (args : ok_sub G (sub_extend (boundary W) x) (tower_ctx m 0)) by (unfold tower_ctx, disk; rewrite <- p, <- g, (proj1 (generic_shape W)); constructor; [exact b|now rewrite back]).
  destruct (one_law_ok m G _ args) as [u d]. exists u. refine (eq_rect _ (fun X => ok_tm G _ X) d _ _). unfold one_law. cbn [subst_ty]. rewrite unit_subst_any, idc_subst, <- g, (off G W cW dW), back by lia. rewrite <- l. now subs l0.
Qed.
End AnyLaw.
End Typed.
