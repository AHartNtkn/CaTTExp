(* The rows of Core/Structures.v do not see definitions: a row computed from
   mapped data is the mapped row (Core/Definitions.v, [natural]), for a map that
   keeps coherences, the direction of arrows, the coherence rule's formers and
   the formers of Core/Structures.v. This matters for (nat) and (unit) above all, whose
   type C may contain opaque definitions. The counterpart for BREP is
   Core/BrepNatural.v.

   [st_natural]: for every name b and index ix, if rows b ix = Some r and the
   contexts among r's premises mention only their own variables (which a typed
   premise does), then rows b (map ix) = Some (map r). It covers (form), (gen),
   (lift), the lift cell, (unit) and (unit-β) by contraction, (nat) and (nat-β),
   for first and last signatures, with or without a base (first only), for C with or
   without a frame, with sources that are extended carriers N ↓ X, X ↓ N (which go to
   themselves), and with list sources ⟪…⟫, for a map that fixes the multimap heads of
   Core/Multimap.v (the list formers and planar substitution, [mm_image]). The table's test of equal heads is sound and reflexive. Its hypotheses on the coherence rule are
   those of Core/ContractNatural.v, with any extra heads and any test on
   patterns, and a table T in which the rule has its rows (T is the table itself
   with the definitions). Cells of every dimension are in: the whiskering of an
   entry's tower ([whiskN]) is raw coherences at its levels of →, which the map
   keeps, and inductions on ≡ at its levels of ≡ (Core/ContractInduction.v), whose
   rows need no side condition. [fixed_wlvl] proves at every level that the map
   fixes it: refl at a type of cells has the index of refl at the generic cell,
   which is typed in T (Core/ContractShapes.v), and each induction has a row and an
   index fixed by the map ([level_via]).

   [st_table]: the coherence rule (globular), the rows of Core/Structures.v and the rows of
   the multimap heads.
   [st_table_natural] and [st_definitions_conservative]: definitions on top of it
   prove nothing new (Core/Registry.v).

   Not covered: the rows that the kernel's table uses for structures,
   Core/StructuresGrpd.v, which read grade data. Those see definitions, so the
   premise [structures] of [kernel_natural] (Core/Kernel.v) is false for them:
   Core/GrpdSeesDefinitions.v. At an index with no data they are the rows here. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.CellsNatural Core.ContractShapes Core.ContractDualSide Core.ContractDuality.
From CaTTExp Require Import Core.Variables Core.ContractRun Core.Syntax Core.Typing Core.Subst Core.Pure Core.Side Core.Maps Core.Definitions Core.Registry Core.Cells Core.CellsTyped Core.ContractInduction Core.Contract Core.ContractNatural Core.ContractTable Core.ContractDeep Core.Brep Core.BrepNatural Core.Multimap Core.MultimapNatural Core.Structures.
From CaTTExp Require Core.PullbackShape.
Import ListNotations.

Section Natural.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (same : K -> K -> bool) (mm : Multimap.mm_name -> K).
Hypothesis same_refl : forall k, same k k = true.
Hypothesis same_sound : forall k l, same k l = true -> k = l.
(* The coherence rule of the table: its extra heads and its test on patterns *)
Context (extra : K -> bool) (accept : Ctx K -> Ty K -> bool).
Context (m : @table_map K K).
Hypothesis kept : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Hypothesis cell_image : forall c ix0 ix r, coh_rows_with cell same extra accept c ix = Some r ->
  tm_image m (cell c) ix0 ix = Some (len (arity r), former (cell c) ix (ids (len (arity r)))).
(* A table in which the coherence rule has its rows, such as the table itself with
   definitions. The shapes of cells are typed there (Core/ContractShapes.v), so the
   map fixes refl at every type of cells and the pattern of every induction of the
   whiskering ([typed_settled]). *)
Context (T : table K).
Hypothesis rowsT : forall ix, term_rows K T (cell plain_name) ix = coh_rows_with cell same extra accept plain_name ix.
Hypothesis extra_fixed : forall k ix r s, extra k = true -> term_rows K T k ix = Some r -> sub_len s = len (arity r) ->
  map_tm m (former k ix s) = former k ix (map_sub m s).
Hypothesis same_T : same_name K T = same.
Hypothesis paste_empty : pasting K T empty = false.
Hypothesis globular : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Local Notation proper := (@ContractDualSide.proper K).
(* An index that the map fixes, at which the rule has a row of the given arity *)
Definition via_fixed (t : Tm K) (n : nat) : Prop := match t with
  | former k ix _ => exists c r, k = cell c /\ map_data m ix = ix /\ coh_rows_with cell same extra accept c ix = Some r /\ len (arity r) = n
  | _ => False end.
Hypothesis st_image : forall b ix0 ix r, st_rows st cell same mm b ix = Some r ->
  tm_image m (st b) ix0 ix = Some (len (arity r), former (st b) ix (ids (len (arity r)))).
(* The multimap heads, the list former and planar substitution, are fixed by the map *)
Hypothesis mm_image : forall p ix0 r, Multimap.mm_rows mm p d_nil = Some r ->
  tm_image m (mm p) ix0 d_nil = Some (len (arity r), former (mm p) d_nil (ids (len (arity r)))).
Local Notation rows := (st_rows st cell same mm).
Implicit Types (E D : Ctx K) (t a b c : Tm K) (A B C : Ty K) (s src tgt : Sub K) (ix : Data K).
Local Notation mt := (map_tm m). Local Notation mT := (map_ty m). Local Notation mC := (map_ctx m). Local Notation mS := (map_sub m).

Lemma m_arr A t u : mT (arr A t u) = arr (mT A) (mt t) (mt u).
Proof. cbn [map_ty]. now rewrite kept. Qed.
Lemma m_arrg A t u g : mT (arrg A t u g) = arrg (mT A) (mt t) (mt u) g.
Proof. destruct g; cbn [map_ty]; [|unfold directed_gap]; now rewrite kept. Qed.
Lemma m_eqv A t u : mT (eqv A t u) = eqv (mT A) (mt t) (mt u).
Proof. cbn [map_ty]. unfold directed_eqv. now rewrite kept. Qed.
Lemma m_coh D A s : mt (coh D A s) = coh (mC D) (mT A) (mS s).
Proof. apply to_coherence. Qed.
Lemma m_star : mT star = star. Proof. reflexivity. Qed.
Lemma m_var i : mt (var i) = var i. Proof. reflexivity. Qed.
Lemma m_ext G A : mC (extend G A) = extend (mC G) (mT A). Proof. reflexivity. Qed.
Lemma m_subx s t : mS (sub_extend s t) = sub_extend (mS s) (mt t). Proof. reflexivity. Qed.
Lemma m_rel d B a b : mT (rel d B a b) = rel d (mT B) (mt a) (mt b).
Proof. destruct d; cbn [rel]; [apply m_arr|apply m_eqv]. Qed.
Lemma m_one a : mt (Structures.one a) = Structures.one (mt a).
Proof. unfold Structures.one, unit_. rewrite m_coh. cbn. now rewrite kept. Qed.
Lemma map_sb ts : mS (sb ts) = sb (map mt ts).
Proof.
  unfold sb. change (@sub_empty K) with (mS (@sub_empty K)) at 2. generalize (@sub_empty K). induction ts as [|t ts IH]; intros r; [reflexivity|].
  cbn [fold_left map]. rewrite IH. reflexivity.
Qed.
Local Notation mcomp := (map_comp m kept to_coherence).
Lemma sb_len (ts : list (Tm K)) : sub_len (sb ts) = length ts.
Proof. unfold sb. rewrite <- (Nat.add_0_r (length ts)). change 0 with (sub_len (@sub_empty K)). generalize (@sub_empty K). induction ts as [|t ts IH]; intros r; [reflexivity|]. cbn [fold_left length]. rewrite IH. cbn. lia. Qed.
Lemma cx_len (As : list (Ty K)) : len (cx As) = length As.
Proof. unfold cx. rewrite <- (Nat.add_0_r (length As)). change 0 with (len (@empty K)). generalize (@empty K). induction As as [|A As IH]; intros r; [reflexivity|]. cbn [fold_left length]. rewrite IH. cbn. lia. Qed.
Lemma flat_len2 {X Y : Type} (f : X -> list Y) (l : list X) : (forall x, length (f x) = 2) -> length (flat_map f l) = length l + length l.
Proof. intros h. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map length]. rewrite length_app, h, IH. cbn. lia. Qed.
Definition map_pair (uv : Tm K * Tm K) : Tm K * Tm K := let '(u, v) := uv in (mt u, mt v).
Lemma map_via_former k ix s0 s n : via_fixed (former k ix s0) n -> sub_len s = n -> mt (former k ix s) = former k ix (mS s).
Proof.
  intros (c & r & -> & fx & found & l) ls. change (mt (former (cell c) ix s)) with (put_tm (tm_image m (cell c) ix (map_data m ix)) (mS s)).
  rewrite fx, (cell_image _ _ _ _ found). cbn [put_tm]. rewrite map_sub_len, ls, <- l, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite l, <- ls, <- (map_sub_len m). now rewrite compose_ids.
Qed.
Lemma map_wtys dirs k : mT (wtys dirs k) = wtys dirs k.
Proof. induction k as [|k IH]; cbn [wtys]; [unfold obs2; now rewrite m_arr, m_star|]. now rewrite m_rel, IH. Qed.
Lemma map_cx As : Forall (fun A => mT A = A) As -> mC (cx As) = cx As.
Proof.
  unfold cx. intros f. change (@empty K) with (mC (@empty K)) at 2. generalize (@empty K) as G.
  induction f as [|A l eA f IH]; intros G; [reflexivity|]. cbn [fold_left]. rewrite IH. change (mC (extend G A)) with (extend (mC G) (mT A)). now rewrite eA.
Qed.
Lemma map_wctx dirs : mC (wctx dirs) = wctx dirs.
Proof.
  unfold wctx. apply map_cx. apply Forall_app; split; [repeat constructor; unfold obs2; now rewrite ?m_arr, ?m_star|].
  apply Forall_app; split; [|constructor; [apply map_wtys|constructor]].
  apply Forall_forall. intros A hA. apply in_flat_map in hA as (j & _ & hj). destruct hj as [<-|[<-|[]]]; apply map_wtys.
Qed.
Lemma upright_before dirs i j : upright dirs = true -> i < j -> j < length dirs -> nth j dirs true = true -> nth i dirs true = true.
Proof.
  revert i j. induction dirs as [|d dirs IH]; intros i j up ij jl nj; [cbn in jl; lia|]. destruct i as [|i].
  - destruct d; [reflexivity|]. exfalso. destruct j as [|j]; [lia|]. cbn [upright nth] in up, nj. apply forallb_forall with (x := true) in up; [discriminate|].
    rewrite <- nj. apply nth_In. cbn in jl. lia.
  - destruct j as [|j]; [lia|]. cbn [nth] in nj |- *. destruct d.
    + exact (IH i j up ltac:(lia) ltac:(cbn in jl; lia) nj).
    + exfalso. cbn [upright] in up. apply forallb_forall with (x := true) in up; [discriminate|]. rewrite <- nj. apply nth_In. cbn in jl. lia.
Qed.
Lemma ind_former P B a A co s s' : (exists k ix s0, ind cell P B a A co s = former k ix s0) -> exists k ix, ind cell P B a A co s = former k ix s /\ ind cell P B a A co s' = former k ix s'.
Proof. unfold ind, via. destruct (contraction cell _ _) as [[[? ?] ?]|]; [eauto|]. intros (? & ? & ? & e). discriminate. Qed.
(* The whiskering of Core/Structures.v at every dimension. Its levels of → are raw
   coherences, which the map fixes as they are; its levels of ≡ are inductions on ≡
   (Core/ContractInduction.v), whose rows need no side condition. *)
Lemma name_reflT k : same_name K T k k = true. Proof. rewrite same_T. apply same_refl. Qed.
Local Notation shapesT := (ContractDuality.shapes cell T globular name_reflT).
Lemma settled_subst t s : is_var t = false -> settled cell same accept extra m t -> settled cell same accept extra m (subst_tm t s).
Proof. destruct t; cbn; auto; discriminate. Qed.
(* refl at a type of cells has the index of refl at the generic cell, which is typed *)
Lemma refl_settled B u : proper B = true -> settled cell same accept extra m (refl_ cell B u).
Proof.
  intros p. pose proof (ContractDualSide.shape_refl cell T shapesT B p) as good. unfold refl_good in good.
  pose proof (typed_settled cell same same_refl same_sound accept extra m kept to_coherence cell_image T rowsT paste_empty extra_fixed _ _ _ good) as typed.
  rewrite <- (refl_generic cell B u) by (apply ids_through; apply CellsNatural.boundary_len).
  apply settled_subst; [apply refl_no_var|exact typed].
Qed.
Lemma ty_more n n' (A : Ty K) : n <= n' -> ty_in n A = true -> ty_in n' A = true.
Proof. intros le. exact (proj1 (in_more n n' le) A). Qed.
Lemma boundary_in_at mid n (B : Ty K) : ty_in n B = true -> sub_in n (snd (sphere_at mid B)) = true.
Proof.
  revert mid. induction B as [|B IH t u g|B IH t u]; intros mid h; [reflexivity|..]; cbn [ty_in] in h; apply andb_true_iff in h as [hB h]; apply andb_true_iff in h as [ht hu].
  - destruct (sphere_arrg_cases mid B t u g) as [(k0 & ix & l & _ & -> & -> & ->) | ->]; [cbn [snd sub_in]; cbn [tm_in] in ht; now rewrite ht, hu|].
    specialize (IH (match g with S (S _) => true | _ => mid end) hB). revert IH. destruct (sphere_at _ B) as [[P G] s]. cbn [snd sub_in]. intros IH. now rewrite IH, ht, hu.
  - specialize (IH mid hB). cbn [sphere_at]. revert IH. destruct (sphere_at mid B) as [[P G] s]. cbn [snd sub_in]. intros IH. now rewrite IH, ht, hu.
Qed.
Lemma boundary_in n (B : Ty K) : ty_in n B = true -> sub_in n (boundary B) = true.
Proof. apply boundary_in_at. Qed.
Lemma sphere_facts (A : Ty K) : low_gaps A = true -> sub_len (boundary A) = len (poles A) /\ ty_in (len (poles A)) (generic A) = true /\ subst_ty (generic A) (boundary A) = A.
Proof.
  unfold boundary, poles, generic. induction A as [|B IH t u gg|B IH t u]; intros lw; [now repeat split|..]; cbn [low_gaps] in lw;
    [apply andb_true_iff in lw as [lg lw]; rewrite sphere_step by (intros [h _]; discriminate);
     replace (match gg with S (S _) => true | _ => false end) with false by (destruct gg as [|[|gg]]; [reflexivity|reflexivity|discriminate]); clear lg|cbn [sphere_at]];
    specialize (IH lw); revert IH; destruct (sphere B) as [[P G] s]; cbn [fst snd]; intros (l & g & e);
    assert (g1 : ty_in (S (len P)) G = true) by (apply (ty_more (len P)); [lia|exact g]);
    assert (g2 : ty_in (S (S (len P))) G = true) by (apply (ty_more (len P)); [lia|exact g]);
    cbn [sub_len len ty_in tm_in subst_ty subst_tm]; rewrite l; (split; [reflexivity|split]);
    [rewrite g2; cbn [andb]; apply andb_true_iff; split; apply Nat.ltb_lt; lia| |rewrite g2; cbn [andb]; apply andb_true_iff; split; apply Nat.ltb_lt; lia|];
    (rewrite (proj1 unused) by (cbn [sub_len]; rewrite l; exact g1); rewrite (proj1 unused) by (rewrite l; exact g); rewrite e;
     rewrite sub_before by (cbn [sub_len]; lia); rewrite sub_last by exact l; rewrite sub_last by (cbn [sub_len]; lia); reflexivity).
Qed.
Lemma sb_in n (ts : list (Tm K)) : sub_in n (sb ts) = forallb (tm_in n) ts.
Proof.
  unfold sb. change (forallb (tm_in n) ts) with (sub_in n (@sub_empty K) && forallb (tm_in n) ts). generalize (@sub_empty K) as r.
  induction ts as [|t ts IH]; intros r; cbn [fold_left forallb]; [now rewrite andb_true_r|]. rewrite IH. cbn [sub_in]. now rewrite andb_assoc.
Qed.
Lemma vars_in n (i0 l : nat) : i0 + l <= n -> forallb (tm_in n) (map (@var K) (seq i0 l)) = true.
Proof. intros h. apply forallb_forall. intros x hx. apply in_map_iff in hx as (i & <- & hi). apply in_seq in hi. apply Nat.ltb_lt. lia. Qed.
Lemma ind_in P B a A co s n : sub_in n s = true -> tm_in n (ind cell P B a A co s) = true.
Proof. intros h. unfold ind, via. now destruct (contraction cell _ _) as [[[? ?] ?]|]. Qed.
Lemma wtys_in dirs j : ty_in (4 + 2 * j) (@wtys K dirs j) = true.
Proof.
  induction j as [|j IH]; [reflexivity|]. cbn [wtys]. unfold rel. destruct (nth j dirs true); cbn [ty_in tm_in];
    rewrite (ty_more (4 + 2 * j) (4 + 2 * S j) _ ltac:(lia) IH); cbn [andb]; apply andb_true_iff; split; apply Nat.ltb_lt; lia.
Qed.
Lemma wtys_shape dirs j : upright dirs = true -> j <= length dirs ->
  ((forall i, i < j -> nth i dirs true = true) -> all_arrows (@wtys K dirs j) = true) /\ proper (wtys dirs j) = true.
Proof.
  intros up. induction j as [|j IH]; intros jl; [now split|]. destruct (IH ltac:(lia)) as [aW pW]. cbn [wtys]. unfold rel. destruct (nth j dirs true) eqn:dj.
  - cbn [all_arrows ContractDualSide.proper]. assert (aW' : all_arrows (@wtys K dirs j) = true) by (apply aW; intros i ij; exact (upright_before dirs i j up ij ltac:(lia) dj)). now split.
  - cbn [all_arrows ContractDualSide.proper]. split; [|exact pW]. intros all. specialize (all j ltac:(lia)). congruence.
Qed.
Lemma cx_snoc As A : @cx K (As ++ [A]) = extend (cx As) A. Proof. unfold cx. now rewrite fold_left_app. Qed.
Lemma cx_snoc2 As A A' : @cx K (As ++ [A; A']) = extend (extend (cx As) A) A'. Proof. unfold cx. now rewrite fold_left_app. Qed.
Lemma wctx_facts dirs : ctx_in (@wctx K dirs) = true /\ len (@wctx K dirs) = 5 + 2 * length dirs.
Proof.
  set (f := fun j => [@wtys K dirs j; wtys dirs j]).
  assert (pre : forall k, ctx_in (cx ([star; star; obs2 0 1; star] ++ flat_map f (seq 0 k))) = true /\ len (cx ([star; star; obs2 0 1; star] ++ flat_map f (seq 0 k))) = 4 + 2 * k).
  { induction k as [|k [IH l]]; [now split|].
    replace (flat_map f (seq 0 (S k))) with (flat_map f (seq 0 k) ++ [wtys dirs k; @wtys K dirs k]) by (rewrite seq_S, flat_map_app; cbn; rewrite ?app_nil_r; reflexivity).
    rewrite app_assoc, cx_snoc2. cbn [ctx_in len]. rewrite IH, l.
    rewrite (ty_more (4 + 2 * k) (S (4 + 2 * k)) _ ltac:(lia) (wtys_in dirs k)), wtys_in. split; [reflexivity|lia]. }
  unfold wctx. fold f. rewrite app_assoc, cx_snoc. destruct (pre (length dirs)) as [i l]. cbn [ctx_in len]. rewrite i, l, wtys_in. split; [reflexivity|lia].
Qed.
Lemma map_via_ix D ls A G0 P B b r : map_data m (via_ix D ls A G0 P B b r) = via_ix (mC D) ls (mT A) (mC G0) (mC P) (mT B) (mt b) (mS r).
Proof. reflexivity. Qed.
(* The induction at a level of ≡: its index is fixed, and it has a row *)
(* Induction on ≡ at the last entry u of a context P, into eqv R (W u) (W v): its index is
   fixed, and it has a row *)
Lemma ind_level P B R W s : ctx_in P = true -> 1 <= len P -> proper B = true -> mC P = P -> mT B = B -> ty_in (len P) B = true ->
  proper R = true -> mT R = R -> (forall t, mt (W t) = W (mt t)) ->
  ty_in (len P) R = true -> (forall n t, len P <= n -> tm_in n t = true -> tm_in n (W t) = true) ->
  via_fixed (ind cell P B (var (len P - 1)) (eqv R (W (var (len P - 1))) (W (var (len P)))) false s) (len P + 3).
Proof.
  intros inP lP pB mP mB inB pR mR mW iR iW.
  set (a := @var K (len P - 1)). set (A := eqv R (W a) (W (var (len P)))).
  assert (ina : tm_in (len P) a = true) by (apply Nat.ltb_lt; lia).
  assert (inr : tm_in (len P) (refl_ cell B a) = true) by (apply ContractShapes.refl_in; [lia|now apply boundary_in|exact ina]).
  assert (inA : ty_in (S (S (len P))) A = true).
  { unfold A. cbn [ty_in]. rewrite (ty_more (len P) (S (S (len P))) _ ltac:(lia) iR), !iW; [reflexivity|lia|apply Nat.ltb_lt; lia|lia|apply Nat.ltb_lt; lia]. }
  pose proof (contraction_ind cell P B a A inP inB ina inr inA) as con.
  destruct (ContractDualSide.shape_pattern cell T shapesT A pR eq_refl) as [isp dp]. rewrite same_T in isp. unfold pattern in isp, dp.
  set (base := subst_ty A (start cell P B a)).
  set (ix := via_ix (ind_ctx cell P B a A) (ind_labels P) A (extend P base) (ContractInduction.disk A) (generic A) (coh_ cell (ContractInduction.disk A) (generic A) (ids (len (ContractInduction.disk A)))) (sub_extend (boundary base) (var (len P)))).
  assert (e : ind cell P B a A false s = former (cell (via_name false)) ix s) by (unfold ind, via; rewrite con; reflexivity).
  rewrite e. cbn [via_fixed].
  assert (mA : mT A = A) by (unfold A; rewrite m_eqv, mR, !mW; reflexivity).
  assert (mr : mt (refl_ cell B a) = refl_ cell B a) by (rewrite (map_refl cell same accept extra m kept to_coherence cell_image) by (now apply refl_settled); now rewrite mB).
  assert (ms : mS (start cell P B a) = start cell P B a) by (unfold start; rewrite !m_subx, map_ids, mr; reflexivity).
  assert (mbase : mT base = base) by (unfold base; now rewrite map_subst, mA, ms).
  assert (kap : subst_ty A (sub_extend (start cell P B a) (var (len P))) = base).
  { unfold base. rewrite (proj1 unused); [reflexivity|]. unfold start. cbn [sub_len]. rewrite ids_len. exact inA. }
  assert (rho : subst_ty (generic A) (sub_extend (boundary base) (var (len P))) = base).
  { destruct (sphere_subst A (start cell P B a) (low_lists A ltac:(unfold A; cbn [low_gaps]; now apply ContractDualSide.proper_low))) as [ep eg]. fold base in ep, eg. rewrite <- eg. destruct (sphere_facts base ltac:(unfold base; rewrite low_subst; unfold A; cbn [low_gaps]; now apply ContractDualSide.proper_low)) as (l & g & b).
    rewrite (proj1 unused); [exact b|]. now rewrite l. }
  pose proof (typed_settled cell same same_refl same_sound accept extra m kept to_coherence cell_image T rowsT paste_empty extra_fixed _ _ _ dp) as sp.
  assert (lowA : low_gaps A = true) by (unfold A; cbn [low_gaps]; now apply ContractDualSide.proper_low).
  exists (via_name false). eexists. split; [reflexivity|]. split; [|split].
  - assert (mD : mC (ind_ctx cell P B a A) = ind_ctx cell P B a A)
      by (unfold ind_ctx, motive_ctx; fold base; rewrite !m_ext, mP, mB, m_eqv, mB, mbase; unfold a; rewrite !m_var; reflexivity).
    assert (mdisk : mC (ContractInduction.disk A) = ContractInduction.disk A)
      by (unfold ContractInduction.disk; rewrite m_ext, (proj1 (CellsNatural.low_fixed m kept A lowA)), (proj2 (CellsNatural.low_fixed m kept A lowA)); reflexivity).
    assert (mpat : mt (coh_ cell (ContractInduction.disk A) (generic A) (ids (len (ContractInduction.disk A)))) = coh_ cell (ContractInduction.disk A) (generic A) (ids (len (ContractInduction.disk A))))
      by (unfold coh_; rewrite (map_coherence cell same accept extra m cell_image); [now rewrite map_ids|exact sp|now rewrite ids_len]).
    unfold ix. rewrite map_via_ix, mD, mA, mdisk, m_ext, mP, mbase, (proj2 (CellsNatural.low_fixed m kept A lowA)), mpat, m_subx, <- (CellsNatural.map_boundary m kept to_coherence base (CellsNatural.low_plain m base ltac:(unfold base; rewrite low_subst; exact lowA))), mbase, m_var. reflexivity.
  - unfold ix, via_ix. cbn [coh_rows_with]. rewrite con. cbn beta iota zeta. rewrite kap, rho.
    assert (ns : eqb_ty K same A star = false) by reflexivity.
    pose proof (listed_one (ind_ctx cell P B a A) (S (len P)) B a (var (len P)) (lookup_up _ _ _ _ (lookup_top (extend P B) _))) as lC. change [S (len P)] with (ind_labels P) in lC.
    rewrite (proj1 (proj2 (proj2 (eqb_refl K same same_refl)))), (proj1 (eqb_refl K same same_refl)), ns, lC, isp. reflexivity.
  - cbn [arity]. unfold ind_ctx, motive_ctx. cbn [len]. lia.
Qed.
Lemma level_via dirs j R W s : upright dirs = true -> j < length dirs -> proper R = true -> mT R = R -> (forall t, mt (W t) = W (mt t)) ->
  ty_in (4 + 2 * j) R = true -> (forall n t, 4 + 2 * j <= n -> tm_in n t = true -> tm_in n (W t) = true) ->
  via_fixed (ind cell (wctx (firstn j dirs)) (wtys dirs j) (var (4 + 2 * j)) (eqv R (W (var (4 + 2 * j))) (W (var (5 + 2 * j)))) false s) (8 + 2 * j).
Proof.
  intros up jl pR mR mW iR iW. destruct (wctx_facts (firstn j dirs)) as [inP lP]. rewrite length_firstn, Nat.min_l in lP by lia.
  pose proof (ind_level (wctx (firstn j dirs)) (wtys dirs j) R W s inP ltac:(lia) (proj2 (wtys_shape dirs j up ltac:(lia))) (map_wctx _) (map_wtys _ _)
    ltac:(rewrite lP; apply (ty_more (4 + 2 * j)); [lia|apply wtys_in]) pR mR mW ltac:(rewrite lP; apply (ty_more (4 + 2 * j)); [lia|exact iR])
    ltac:(intros n t le; apply iW; lia)) as h.
  rewrite lP in h. replace (5 + 2 * j - 1) with (4 + 2 * j) in h by lia. replace (5 + 2 * j + 3) with (8 + 2 * j) in h by lia. exact h.
Qed.
(* The generic whiskering at level k is fixed by the map, with its type, which has no → above ≡ *)
Lemma fixed_wlvl dirs k : upright dirs = true -> k <= length dirs ->
  ((forall i, i < k -> nth i dirs true = true) -> all_arrows (fst (wlvl cell dirs k)) = true) /\
  proper (fst (wlvl cell dirs k)) = true /\ mT (fst (wlvl cell dirs k)) = fst (wlvl cell dirs k) /\
  (forall t, mt (snd (wlvl cell dirs k) t) = snd (wlvl cell dirs k) (mt t)) /\ ty_in (4 + 2 * k) (fst (wlvl cell dirs k)) = true /\
  (forall n t, 4 + 2 * k <= n -> tm_in n t = true -> tm_in n (snd (wlvl cell dirs k) t) = true).
Proof.
  intros up. induction k as [|j IH]; intros kl.
  - cbn [wlvl fst snd]. unfold obs2. repeat split; [rewrite m_arr, m_star; reflexivity| |].
    + intros t. now rewrite mcomp.
    + intros n t le it. unfold comp, composition. cbn [tm_in sub_in]. rewrite it. repeat (apply andb_true_iff; split); try reflexivity; apply Nat.ltb_lt; lia.
  - destruct (IH ltac:(lia)) as (aR & uR & mR & mW & iR & iW). cbn [wlvl]. destruct (wlvl cell dirs j) as [R W] eqn:wl. cbn [fst snd] in *.
    assert (iu : forall n, 6 + 2 * j <= n -> tm_in n (W (var (4 + 2 * j))) = true) by (intros n le; apply iW; [lia|apply Nat.ltb_lt; lia]).
    assert (iv : forall n, 6 + 2 * j <= n -> tm_in n (W (var (5 + 2 * j))) = true) by (intros n le; apply iW; [lia|apply Nat.ltb_lt; lia]).
    assert (iR' : ty_in (4 + 2 * S j) R = true) by (apply (ty_more (4 + 2 * j)); [lia|exact iR]).
    destruct (nth j dirs true) eqn:dj.
    + cbn [fst snd]. assert (aR' : all_arrows R = true) by (apply aR; intros i ij; exact (upright_before dirs i j up ij ltac:(lia) dj)).
      repeat split.
      * intros _. cbn [all_arrows]. exact aR'.
      * cbn [ContractDualSide.proper]. exact aR'.
      * now rewrite m_arr, mR, !mW.
      * intros t. rewrite m_coh, map_wctx, m_arr, mR, !mW, map_sb, !map_app, map_map. reflexivity.
      * cbn [ty_in]. rewrite iR', iu, iv by lia. reflexivity.
      * intros n t le it. cbn [tm_in]. rewrite sb_in, !forallb_app, vars_in by lia. cbn [forallb tm_in]. rewrite it.
        repeat (apply andb_true_iff; split); try reflexivity; apply Nat.ltb_lt; lia.
    + cbn [fst snd]. repeat split.
      * intros all. specialize (all j ltac:(lia)). congruence.
      * cbn [ContractDualSide.proper]. exact uR.
      * now rewrite m_eqv, mR, !mW.
      * intros t. pose proof (level_via dirs j R W (sub_extend (sub_extend (sub_extend (ids (5 + 2 * j)) (var (5 + 2 * j))) (var (6 + 2 * j))) (refl_ cell R (W (var (4 + 2 * j)))))
          up ltac:(lia) uR mR mW iR iW) as vf.
        destruct (ind_former (wctx (firstn j dirs)) (wtys dirs j) (var (4 + 2 * j)) (eqv R (W (var (4 + 2 * j))) (W (var (5 + 2 * j)))) false
          (sub_extend (sub_extend (sub_extend (ids (5 + 2 * j)) (var (5 + 2 * j))) (var (6 + 2 * j))) (refl_ cell R (W (var (4 + 2 * j)))))
          (sub_extend (sub_extend (sub_extend (ids (5 + 2 * j)) (var (5 + 2 * j))) t) (refl_ cell R (W (var (4 + 2 * j)))))) as (k & ix & e1 & e2).
        { destruct (ind cell _ _ _ _ false _) as [| |k ix s0]; [destruct vf|destruct vf|now exists k, ix, s0]. }
        destruct (ind_former (wctx (firstn j dirs)) (wtys dirs j) (var (4 + 2 * j)) (eqv R (W (var (4 + 2 * j))) (W (var (5 + 2 * j)))) false
          (sub_extend (sub_extend (sub_extend (ids (5 + 2 * j)) (var (5 + 2 * j))) (var (6 + 2 * j))) (refl_ cell R (W (var (4 + 2 * j)))))
          (sub_extend (sub_extend (sub_extend (ids (5 + 2 * j)) (var (5 + 2 * j))) (mt t)) (refl_ cell R (W (var (4 + 2 * j)))))) as (k' & ix' & e1' & e3).
        { rewrite e1. eauto. }
        rewrite e1 in e1'. injection e1' as <- <-. rewrite e2, e3. rewrite e1 in vf.
        rewrite (map_via_former _ _ _ _ _ vf) by (cbn [sub_len]; rewrite ids_len; lia). f_equal. cbn [map_sub]. rewrite map_ids.
        rewrite (map_refl cell same accept extra m kept to_coherence cell_image) by (apply refl_settled; exact uR). now rewrite mR, mW.
      * cbn [ty_in]. rewrite iR', iu, iv by lia. reflexivity.
      * intros n t le it. apply ind_in. cbn [sub_in]. rewrite it, ids_in by lia. cbn [andb tm_in].
        rewrite ContractShapes.refl_in; [|lia|apply boundary_in, (ty_more (4 + 2 * j) n _ ltac:(lia) iR)|apply iu; lia].
        repeat (apply andb_true_iff; split); try reflexivity; apply Nat.ltb_lt; lia.
Qed.
Lemma map_whiskN dirs w x h y uvs c : upright dirs = true -> length uvs = length dirs -> mt (whiskN cell dirs w x h y uvs c) =
  whiskN cell dirs (mt w) (mt x) (mt h) (mt y) (map map_pair uvs) (mt c).
Proof.
  intros up _. unfold whiskN. rewrite map_subst_tm. destruct (fixed_wlvl dirs (length dirs) up (le_n _)) as (_ & _ & _ & mW & _).
  rewrite mW, map_sb. f_equal. f_equal. rewrite !map_app. f_equal. f_equal. clear. induction uvs as [|[u v] uvs IH]; [reflexivity|]. cbn [flat_map map map_pair app]. now rewrite IH.
Qed.
(* The tower of ≡ over a base (Core/Structures.v, [elvl]): each level is an induction on ≡
   whose index is fixed, when the base is *)
Lemma cx_in (As : list (Ty K)) : ctx_in (cx As) = true <-> forall i A, nth_error As i = Some A -> ty_in i A = true.
Proof.
  induction As as [|A As IH] using rev_ind; [split; [intros _ i A e; now destruct i|reflexivity]|].
  rewrite cx_snoc. cbn [ctx_in]. rewrite andb_true_iff, IH, cx_len. split.
  - intros [h hA] i B e. destruct (Nat.lt_ge_cases i (length As)) as [lt|ge].
    + rewrite nth_error_app1 in e by exact lt. exact (h i B e).
    + rewrite nth_error_app2 in e by exact ge. destruct (i - length As) eqn:d; [|now destruct n]. injection e as <-.
      replace i with (length As) by lia. exact hA.
  - intros h. split; [intros i B e; apply h; rewrite nth_error_app1; [exact e|now apply nth_error_Some; rewrite e]|].
    apply h. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Section Etower.
Context (pre : list (Ty K)) (B0 R0 : Ty K) (W0 : Tm K -> Tm K).
Hypothesis pre_in : ctx_in (cx pre) = true.
Hypothesis pre_fixed : Forall (fun A => mT A = A) pre.
Hypothesis B0_in : ty_in (length pre) B0 = true.
Hypothesis B0_fixed : mT B0 = B0.
Hypothesis B0_proper : proper B0 = true.
Hypothesis R0_proper : proper R0 = true.
Hypothesis R0_fixed : mT R0 = R0.
Hypothesis W0_map : forall t, mt (W0 t) = W0 (mt t).
Hypothesis R0_in : ty_in (length pre) R0 = true.
Hypothesis W0_in : forall n t, length pre <= n -> tm_in n t = true -> tm_in n (W0 t) = true.
Lemma etys_in j : ty_in (length pre + 2 * j) (etys (length pre) B0 j) = true.
Proof.
  induction j as [|j IH]; [now rewrite Nat.add_0_r|]. cbn [etys ty_in tm_in].
  rewrite (ty_more (length pre + 2 * j) (length pre + 2 * S j) _ ltac:(lia) IH). cbn [andb]. apply andb_true_iff; split; apply Nat.ltb_lt; lia.
Qed.
Lemma etys_fixed j : mT (etys (length pre) B0 j) = etys (length pre) B0 j.
Proof. induction j as [|j IH]; [exact B0_fixed|]. cbn [etys]. now rewrite m_eqv, IH, !m_var. Qed.
Lemma etys_proper j : proper (etys (length pre) B0 j) = true.
Proof. induction j as [|j IH]; [exact B0_proper|]. exact IH. Qed.
Lemma ectx_facts k : ctx_in (ectx pre B0 k) = true /\ len (ectx pre B0 k) = S (length pre + 2 * k) /\ mC (ectx pre B0 k) = ectx pre B0 k.
Proof.
  unfold ectx. set (f := fun j => [etys (length pre) B0 j; etys (length pre) B0 j]). split; [|split].
  - apply cx_in. intros i A e. destruct (Nat.lt_ge_cases i (length pre)) as [lt|ge].
    + rewrite nth_error_app1 in e by exact lt. apply (proj1 (cx_in pre) pre_in i A e).
    + rewrite nth_error_app2 in e by exact ge. set (i' := i - length pre) in e.
      assert (lf : length (flat_map f (seq 0 k)) = 2 * k) by (rewrite flat_len2 by reflexivity; rewrite length_seq; lia).
      destruct (Nat.lt_ge_cases i' (2 * k)) as [lt'|ge'].
      * rewrite nth_error_app1 in e by lia.
        assert (nth_error (flat_map f (seq 0 k)) i' = Some (etys (length pre) B0 (i' / 2))) as e'.
        { clear e. assert (forall k0 i0, i0 < 2 * k0 -> nth_error (flat_map f (seq 0 k0)) i0 = Some (etys (length pre) B0 (i0 / 2))) as g; [|now apply g].
          induction k0 as [|k0 IH]; intros i0 l0; [lia|]. rewrite seq_S, flat_map_app. cbn [flat_map]. rewrite app_nil_r.
          destruct (Nat.lt_ge_cases i0 (2 * k0)) as [l1|g1].
          - rewrite nth_error_app1 by (rewrite flat_len2 by reflexivity; rewrite length_seq; lia). now apply IH.
          - rewrite nth_error_app2 by (rewrite flat_len2 by reflexivity; rewrite length_seq; lia). rewrite flat_len2, length_seq by reflexivity.
            unfold f. destruct (i0 - (k0 + k0)) as [|[|]] eqn:d; cbn [nth_error];
              [rewrite <- (Nat.div_unique i0 2 k0 0) by lia|rewrite <- (Nat.div_unique i0 2 k0 1) by lia|lia]; reflexivity. }
        rewrite e' in e. injection e as <-. apply (ty_more (length pre + 2 * (i' / 2))); [|apply etys_in].
        pose proof (Nat.div_mod_eq i' 2). lia.
      * rewrite nth_error_app2 in e by lia. destruct (i' - length (flat_map f (seq 0 k))) eqn:d; [|now destruct n]. injection e as <-.
        apply (ty_more (length pre + 2 * k)); [lia|apply etys_in].
  - rewrite cx_len, !length_app, flat_len2 by reflexivity. rewrite length_seq. cbn [length]. lia.
  - apply map_cx. apply Forall_app; split; [exact pre_fixed|]. apply Forall_app; split; [|constructor; [apply etys_fixed|constructor]].
    apply Forall_forall. intros A hA. apply in_flat_map in hA as (j & _ & hj). destruct hj as [<-|[<-|[]]]; apply etys_fixed.
Qed.
Lemma fixed_elvl k :
  proper (fst (elvl cell pre B0 R0 W0 k)) = true /\ mT (fst (elvl cell pre B0 R0 W0 k)) = fst (elvl cell pre B0 R0 W0 k) /\
  (forall t, mt (snd (elvl cell pre B0 R0 W0 k) t) = snd (elvl cell pre B0 R0 W0 k) (mt t)) /\
  ty_in (length pre + 2 * k) (fst (elvl cell pre B0 R0 W0 k)) = true /\
  (forall n t, length pre + 2 * k <= n -> tm_in n t = true -> tm_in n (snd (elvl cell pre B0 R0 W0 k) t) = true).
Proof.
  induction k as [|j IH].
  - cbn [elvl fst snd]. rewrite Nat.add_0_r. auto.
  - destruct IH as (uR & mR & mW & iR & iW). cbn [elvl]. destruct (elvl cell pre B0 R0 W0 j) as [R W] eqn:wl. cbn [fst snd] in *.
    set (l := length pre + 2 * j) in *.
    assert (iu : forall n, S (S l) <= n -> tm_in n (W (var l)) = true) by (intros n le; apply iW; [lia|apply Nat.ltb_lt; lia]).
    assert (iv : forall n, S (S l) <= n -> tm_in n (W (var (S l))) = true) by (intros n le; apply iW; [lia|apply Nat.ltb_lt; lia]).
    assert (iR' : ty_in (length pre + 2 * S j) R = true) by (apply (ty_more l); [unfold l; lia|exact iR]).
    destruct (ectx_facts j) as (inP & lP & mP). repeat split.
    + cbn [ContractDualSide.proper]. exact uR.
    + now rewrite m_eqv, mR, !mW, !m_var.
    + intros t. set (P := ectx pre B0 j). set (B := etys (length pre) B0 j). set (A := eqv R (W (var l)) (W (var (S l)))).
      assert (eP : len P - 1 = l) by (unfold P, l; lia). assert (eP' : len P = S l) by (unfold P, l; lia).
      pose proof (ind_level P B R W (sub_extend (sub_extend (sub_extend (ids (S l)) (var (S l))) (var (S (S l)))) (refl_ cell R (W (var l))))
        inP ltac:(lia) (etys_proper j) mP (etys_fixed j) ltac:(rewrite eP'; apply (ty_more l); [lia|apply etys_in]) uR mR mW
        ltac:(rewrite eP'; apply (ty_more l); [lia|exact iR]) ltac:(intros n0 t0 le; apply iW; lia)) as vf.
      rewrite eP, eP' in vf. fold A in vf.
      destruct (ind_former P B (var l) A false
        (sub_extend (sub_extend (sub_extend (ids (S l)) (var (S l))) (var (S (S l)))) (refl_ cell R (W (var l))))
        (sub_extend (sub_extend (sub_extend (ids (S l)) (var (S l))) t) (refl_ cell R (W (var l))))) as (k & ix & e1 & e2).
      { destruct (ind cell _ _ _ _ false _) as [| |k ix s0]; [destruct vf|destruct vf|now exists k, ix, s0]. }
      destruct (ind_former P B (var l) A false
        (sub_extend (sub_extend (sub_extend (ids (S l)) (var (S l))) (var (S (S l)))) (refl_ cell R (W (var l))))
        (sub_extend (sub_extend (sub_extend (ids (S l)) (var (S l))) (mt t)) (refl_ cell R (W (var l))))) as (k' & ix' & e1' & e3).
      { rewrite e1. eauto. }
      rewrite e1 in e1'. injection e1' as <- <-. rewrite e2, e3. rewrite e1 in vf.
      rewrite (map_via_former _ _ _ _ _ vf) by (cbn [sub_len]; rewrite ids_len; lia). f_equal. cbn [map_sub]. rewrite map_ids, ?m_var.
      rewrite (map_refl cell same accept extra m kept to_coherence cell_image) by (apply refl_settled; exact uR). now rewrite mR, mW, m_var.
    + cbn [ty_in]. rewrite iR', iu, iv by (unfold l; lia). reflexivity.
    + intros n t le it. apply ind_in. cbn [sub_in]. rewrite it, ids_in by (unfold l in *; lia). cbn [andb tm_in].
      rewrite ContractShapes.refl_in; [|lia|apply boundary_in, (ty_more l n _ ltac:(unfold l in *; lia) iR)|apply iu; unfold l in *; lia].
      repeat (apply andb_true_iff; split); try reflexivity; apply Nat.ltb_lt; unfold l in *; lia.
Qed.
End Etower.
Lemma map_pre Sa Sb hS Tb g : mt (pre Sa Sb hS Tb g) = pre (mt Sa) (mt Sb) (option_map mt hS) (mt Tb) (mt g).
Proof. destruct hS; cbn [pre option_map]; [apply mcomp|reflexivity]. Qed.
Lemma lookup_map E j : lookup (mC E) j = option_map mT (lookup E j).
Proof. induction E as [|E IH A]; cbn; [reflexivity|]. rewrite map_len. now destruct (Nat.eqb j (len E)). Qed.

(* A former of Core/Structures.v whose row exists at the mapped index goes to itself *)
Lemma map_st (b : st_name) ix s r : rows b (map_data m ix) = Some r -> sub_len s = len (arity r) ->
  mt (former (st b) ix s) = former (st b) (map_data m ix) (mS s).
Proof.
  intros found length. change (mt (former (st b) ix s)) with (put_tm (tm_image m (st b) ix (map_data m ix)) (mS s)).
  rewrite (st_image _ _ _ _ found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m). now rewrite compose_ids.
Qed.
Lemma map_mm p s r : Multimap.mm_rows mm p d_nil = Some r -> sub_len s = len (arity r) ->
  mt (former (mm p) d_nil s) = former (mm p) d_nil (mS s).
Proof.
  intros found length. change (mt (former (mm p) d_nil s)) with (put_tm (tm_image m (mm p) d_nil (map_data m d_nil)) (mS s)).
  rewrite (mm_image _ _ _ found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m). now rewrite compose_ids.
Qed.

(* The extended carriers N ↓ X and X ↓ N go to themselves *)
Lemma map_ext_sig dir : mC (ext_sig (K := K) dir) = ext_sig dir.
Proof. apply (proj1 (proj2 (proj2 (deep_fixed m kept to_coherence)))). destruct dir; reflexivity. Qed.
Lemma ext_sig_row dir : exists r, rows (mk_st s_form false 5 5) (d_ctx (ext_sig dir) [] d_nil) = Some r /\ len (arity r) = 5.
Proof. destruct dir; eexists; split; reflexivity. Qed.
Lemma map_ext_head dir N P n X x : mt (ext_head st dir N P n X x) = ext_head st dir (mt N) (mt P) (mt n) (mt X) (mt x).
Proof.
  destruct (ext_sig_row dir) as [r [found l]]. unfold ext_head.
  rewrite (map_st _ _ _ r); [|cbn [map_data]; rewrite map_ext_sig; exact found|cbn; lia].
  cbn [map_data]. now rewrite map_ext_sig.
Qed.
Lemma map_pullback_signature dir :
  mC (PullbackShape.pullback_signature_at (K := K) dir) = PullbackShape.pullback_signature_at dir.
Proof.
  destruct dir; unfold PullbackShape.pullback_signature_at; cbn [fold_left];
    rewrite !m_ext, m_eqv, !m_arr, !m_star, !mcomp, !m_var; reflexivity.
Qed.

Definition map_pullback_span (b : PullbackShape.pullback_span) : PullbackShape.pullback_span :=
  PullbackShape.span_at (PullbackShape.reverse_comparison b)
     (mt (PullbackShape.left_object b)) (mt (PullbackShape.base_object b))
     (mt (PullbackShape.left_map b)) (mt (PullbackShape.right_object b)) (mt (PullbackShape.right_map b)).

Lemma map_pullback_term (b : PullbackShape.pullback_span (K := K)) :
  mt (PullbackShape.pullback_term st b) = PullbackShape.pullback_term st (map_pullback_span b).
Proof.
  destruct b as [dir A P f B g].
  set (Sg := PullbackShape.pullback_signature_at (K := K) dir).
  assert (fixed_index : map_data m (sig_ix Sg) = sig_ix Sg).
  { change (d_ctx (mC Sg) [] d_nil = d_ctx Sg [] d_nil). unfold Sg; now rewrite map_pullback_signature. }
  unfold PullbackShape.pullback_term, at_head. cbn [PullbackShape.reverse_comparison].
  fold Sg.
  rewrite (map_st _ _ _ (mk_row [is_ctx Sg] (Brep.take 5 Sg) star)).
  - rewrite fixed_index, map_subs. reflexivity.
  - rewrite fixed_index. destruct dir; reflexivity.
  - destruct dir; reflexivity.
Qed.
Lemma uses_ext dir N P n X x q : uses_from q (ext_head st dir N P n X x) =
  uses_from q N || uses_from q P || uses_from q n || uses_from q X || uses_from q x.
Proof. unfold ext_head. cbn [uses_from sub_uses]. reflexivity. Qed.

(* List sources ⟪…⟫ go to themselves *)
Lemma map_sub_list s : sub_list (mS s) = map mt (sub_list s).
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_list]. rewrite m_subx. cbn [sub_list]. now rewrite IH, map_app. Qed.
Lemma list_args_form t ts : list_args same mm t = Some ts ->
  exists s, t = former (mm (Multimap.mm_list (sub_len s - 2))) d_nil s /\ 2 <= sub_len s /\ ts = sub_list s.
Proof.
  destruct t as [|D A s|h ix s]; try discriminate. destruct ix; try discriminate. unfold list_args.
  destruct (Nat.leb 2 (sub_len s)) eqn:l; [|discriminate]. destruct (same h _) eqn:e; [|discriminate]. cbn [andb].
  apply same_sound in e as ->. intros [= <-]. exists s. apply Nat.leb_le in l. auto.
Qed.
Lemma map_list_args t ts : list_args same mm t = Some ts -> list_args same mm (mt t) = Some (map mt ts) /\
  mt t = former (mm (Multimap.mm_list (sub_len (mS (match t with former _ _ s => s | _ => sub_empty end)) - 2))) d_nil
           (mS (match t with former _ _ s => s | _ => sub_empty end)).
Proof.
  intros h. destruct (list_args_form _ _ h) as (s & -> & l & ->).
  assert (mt (former (mm (Multimap.mm_list (sub_len s - 2))) d_nil s) = former (mm (Multimap.mm_list (sub_len s - 2))) d_nil (mS s)) as e.
  { apply (map_mm _ _ _ (eq_refl : Multimap.mm_rows mm (Multimap.mm_list (sub_len s - 2)) d_nil = Some _)). cbn [arity]. rewrite Multimap.stars_len. lia. }
  rewrite e, map_sub_len. split; [|reflexivity]. unfold list_args. rewrite map_sub_len, same_refl, (proj2 (Nat.leb_le _ _) l). cbn [andb].
  now rewrite map_sub_list.
Qed.
Lemma sub_uses_list q s : sub_uses q s = existsb (uses_from q) (sub_list s).
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_uses sub_list]. rewrite existsb_app, IH. cbn [existsb]. now rewrite orb_false_r. Qed.
(* Shapes of entries *)
Definition map_levels (ds : list (bool * Tm K * Tm K)) : list (bool * Tm K * Tm K) := map (fun '(d, u, v) => (d, mt u, mt v)) ds.
Definition map_cshape (sh : cshape) : cshape := match sh with
  | c_sort => c_sort | c_op Sr Tg => c_op (mt Sr) (mt Tg)
  | c_cells ds Sr Tg => c_cells (map_levels ds) (mt Sr) (mt Tg) end.
Lemma map_star_iff B : mT B = star <-> B = star.
Proof. split; [|now intros ->]. destruct B; [reflexivity|rewrite m_arrg|rewrite m_eqv]; discriminate. Qed.
Lemma tower_gap B u v g : tower (arrg B u v (S g)) = None.
Proof. now destruct B. Qed.
Lemma tower_arr_ B u v : B <> star -> tower (arr B u v) = option_map (fun '(ds, Sr, Tg) => (ds ++ [(true, u, v)], Sr, Tg)) (tower B).
Proof. destruct B; [intros h; now contradiction h|reflexivity|reflexivity]. Qed.
Lemma map_tower A : tower (mT A) = option_map (fun '(ds, Sr, Tg) => (map_levels ds, mt Sr, mt Tg)) (tower A).
Proof.
  induction A as [|B IH u v [|g]|B IH u v]; [reflexivity| | |].
  2: now rewrite m_arrg, !tower_gap.
  - rewrite m_arr. assert (B = star \/ B <> star) as [->|nb] by (destruct B; [now left|right; discriminate..]); [reflexivity|].
    rewrite (tower_arr_ (mT B)) by (rewrite map_star_iff; exact nb). rewrite (tower_arr_ B) by exact nb. rewrite IH.
    destruct (tower B) as [[[ds S] Tg]|]; [|reflexivity]. cbn. unfold map_levels. now rewrite map_app.
  - rewrite m_eqv. cbn [tower]. rewrite IH. destruct (tower B) as [[[ds S] Tg]|]; [|reflexivity]. cbn. unfold map_levels. now rewrite map_app.
Qed.
Lemma map_levels_dirs ds : dirs_of (map_levels ds) = dirs_of ds.
Proof. unfold dirs_of, map_levels. rewrite map_map. apply map_ext. now intros [[? ?] ?]. Qed.
Definition mkshape (ds : list (bool * Tm K * Tm K)) (Sr Tg : Tm K) : option cshape :=
  if match ds with [] => true | _ => false end then Some (c_op Sr Tg) else if upright (dirs_of ds) then Some (c_cells ds Sr Tg) else None.
Lemma cshape_mk X : X <> star -> cshape_of X = match tower X with Some (ds, Sr, Tg) => mkshape ds Sr Tg | None => None end.
Proof. intros nx. destruct X; [now contradiction nx| |]; unfold cshape_of; destruct (tower _) as [[[[|x ds] Sr] Tg]|]; reflexivity. Qed.
Lemma map_cshape_of A sh : cshape_of A = Some sh -> cshape_of (mT A) = Some (map_cshape sh).
Proof.
  intros h. assert (A = star \/ A <> star) as [->|na] by (destruct A; [now left|right; discriminate..]); [now injection h as <-|].
  rewrite cshape_mk in h by exact na. rewrite cshape_mk by (rewrite map_star_iff; exact na). rewrite map_tower.
  destruct (tower A) as [[[ds Sr] Tg]|]; [|discriminate]. cbn [option_map]. unfold mkshape in *.
  replace (match map_levels ds with [] => true | _ => false end) with (match ds with [] => true | _ => false end) by now destruct ds.
  rewrite map_levels_dirs. destruct (match ds with [] => true | _ => false end); [now injection h as <-|]. destruct (upright _); [now injection h as <-|discriminate].
Qed.
(* The nested signature of a former applied to carriers *)
Lemma m_mentions j t : mentions j t = false -> mentions j (mt t) = false.
Proof.
  unfold mentions. intros h. apply not_true_iff_false. intros e. apply existsb_exists in e as [x [i e]]. apply not_true_iff_false in h. apply h.
  apply existsb_exists. exists x. split; [exact (proj1 (map_vars m to_coherence) t x i)|exact e].
Qed.
Lemma m_ty_mentions j A : ty_mentions j A = false -> ty_mentions j (mT A) = false.
Proof.
  unfold ty_mentions. intros h. apply not_true_iff_false. intros e. apply existsb_exists in e as [x [i e]]. apply not_true_iff_false in h. apply h.
  apply existsb_exists. exists x. split; [exact (map_ty_vars m to_coherence A x i)|exact e].
Qed.
(* The former of a nested signature goes to itself, at the mapped index, when the mapped
   signature is a signature *)
Lemma map_open_former_sig f i E' s : signature st same mm f (sub_len s) (mC E') = true -> sub_len s <= len E' -> sort_entry (sub_len s) E' i = true ->
  mt (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) =
  former (st (mk_st s_form f (sub_len s) i)) (d_ctx (mC E') [] d_nil) (mS s).
Proof.
  intros sg ql se. change (d_ctx (mC E') [] d_nil) with (map_data m (d_ctx E' [] d_nil)). apply (map_st _ _ _ (mk_row [is_ctx (mC E')] (Brep.take (sub_len s) (mC E')) star)).
  - change (map_data m (d_ctx E' [] d_nil)) with (d_ctx (mC E') [] d_nil). cbn [st_rows s_kind s_first s_q s_i structure_sig].
    rewrite sg. assert (se' : sort_entry (sub_len s) (mC E') i = true) by exact (map_sort_at m _ _ _ se). now rewrite se'.
  - cbn [arity mk_row]. symmetry. apply BrepNatural.take_len. rewrite map_len. exact ql.
Qed.
(* The nested signatures and their open parameters are kept, at every level *)
Lemma m_himg f i E' s : nested_sig st same mm f (sub_len s) E' = true -> nested_sig st same mm f (sub_len s) (mC E') = true -> sort_entry (sub_len s) E' i = true ->
  exists s', mt (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (mC E') [] d_nil) s' /\
    sub_list s' = map mt (sub_list s).
Proof.
  intros n n' se. exists (mS s). split; [|apply map_sub_list].
  exact (map_open_former_sig f i E' s (nested_signature st same mm _ _ _ n') (nested_sig_len st same mm _ _ _ n) se).
Qed.
Lemma m_nested_sig f q' E' : nested_sig st same mm f q' E' = true -> nested_sig st same mm f q' (mC E') = true.
Proof.
  exact (g_nested_sig st same mm same_sound same_refl mt mT mC map_levels m_var (proj1 (map_vars m to_coherence)) (map_ty_vars m to_coherence)
    lookup_map (map_len m) map_cshape_of (fun t ts la => proj1 (map_list_args t ts la)) (fun q E i h => map_sort_at m q E i h) m_himg f q' E').
Qed.
Lemma m_param_open f q' E' j : param_open st same mm f q' E' j = true -> param_open st same mm f q' (mC E') j = true.
Proof.
  exact (g_param_open_top st same mm same_sound same_refl mt mT mC map_levels m_var (proj1 (map_vars m to_coherence)) (map_ty_vars m to_coherence)
    lookup_map (map_len m) map_cshape_of (fun t ts la => proj1 (map_list_args t ts la)) (fun q E i h => map_sort_at m q E i h) m_himg f q' E' j).
Qed.
(* The former of a nested signature goes to itself, at the mapped index *)
Lemma map_open_former f i E' s : nested_sig st same mm f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  mt (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) =
  former (st (mk_st s_form f (sub_len s) i)) (d_ctx (mC E') [] d_nil) (mS s).
Proof. intros ns se. exact (map_open_former_sig f i E' s (nested_signature st same mm _ _ _ (m_nested_sig _ _ _ ns)) (nested_sig_len st same mm _ _ _ ns) se). Qed.
Lemma m_gf f i E' s : nested_sig st same mm f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  exists s', mt (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (mC E') [] d_nil) s' /\
    sub_list s' = map mt (sub_list s).
Proof. intros ns se. exists (mS s). split; [exact (map_open_former f i E' s ns se)|apply map_sub_list]. Qed.
Lemma m_open_head leaf fixed leaf' fixed' t : open_head st same mm leaf fixed t = true ->
  (forall a, fixed a = true -> fixed' (mt a) = true) ->
  (forall a, In a (match t with former _ _ r => sub_list r | _ => [] end) -> leaf a = true -> leaf' (mt a) = true) ->
  open_head st same mm leaf' fixed' (mt t) = true.
Proof. exact (g_open_head st same mm same_sound same_refl mt mC m_gf m_nested_sig m_param_open (fun q E i h => map_sort_at m q E i h) (map_len m) leaf fixed leaf' fixed' t). Qed.
Lemma m_oleaf leaf fixed leaf' fixed' : (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' (mt a) = true) ->
  forall t, oleaf st same mm leaf fixed t = true -> oleaf st same mm leaf' fixed' (mt t) = true.
Proof. exact (g_oleaf st same mm same_sound same_refl mt mC m_var m_gf m_nested_sig m_param_open (fun q E i h => map_sort_at m q E i h) (map_len m) leaf fixed leaf' fixed'). Qed.
Lemma m_oleaf_vars leaf fixed (apart : forall a k, fixed a = true -> In k (tm_vars a) -> leaf (var k) = false) t :
  oleaf st same mm leaf fixed t = true -> forall k, In k (tm_vars t) -> leaf (var k) = true -> In k (tm_vars (mt t)).
Proof. exact (g_oleaf_vars st same mm same_sound mt mC m_var m_gf leaf fixed apart t). Qed.
(* At a carrier leaf the fixed arguments are over the parameters *)
Lemma carrier_apart q E a k : negb (uses_from q a) = true -> In k (tm_vars a) -> carrier_leaf q E (var k) = false.
Proof.
  intros fa ka. apply negb_true_iff in fa. rewrite (proj1 (proj2 (uses_vars q))) in fa. cbn [carrier_leaf]. unfold sort_at.
  destruct (Nat.leb q k) eqn:qk; [|reflexivity]. exfalso. assert (existsb (Nat.leb q) (tm_vars a) = true) as e by (apply existsb_exists; now exists k).
  rewrite e in fa. discriminate.
Qed.
Lemma m_open_leaf q E a : open_leaf st same mm q E a = true -> open_leaf st same mm q (mC E) (mt a) = true.
Proof.
  apply m_oleaf; [intros k; cbn [carrier_leaf]; apply (map_sort_at m)|].
  intros a0 fa. apply negb_true_iff in fa. apply negb_true_iff. now apply (map_uses m to_coherence).
Qed.
(* a former applied to carriers uses the carriers after the map too *)
Lemma m_open_uses q E t : open_head st same mm (open_leaf st same mm q E) (fun a => negb (uses_from q a)) t = true -> uses_from q t = true ->
  uses_from q (mt t) = true.
Proof.
  intros oh u. assert (ol : oleaf st same mm (carrier_leaf q E) (fun a => negb (uses_from q a)) t = true).
  { destruct t as [|D A r|h ix r]; try discriminate. rewrite oleaf_former. exact oh. }
  rewrite (proj1 (proj2 (uses_vars q))) in u |- *. apply existsb_exists in u as [k [ik qk]].
  assert (ck : carrier_leaf q E (var k) = true).
  { assert (hv : forall j, carrier_leaf q E (var j) = true -> j < q \/ carrier_leaf q E (var j) = true) by (intros j l; now right).
    assert (hf : forall a j, negb (uses_from q a) = true -> In j (tm_vars a) -> j < q \/ carrier_leaf q E (var j) = true).
    2:{ destruct (oleaf_vars st same mm _ _ (fun k => k < q \/ carrier_leaf q E (var k) = true) hv hf t ol k ik) as [l|l]; [apply Nat.leb_le in qk; lia|exact l]. }
    intros a j fa ja. left. apply negb_true_iff in fa. rewrite (proj1 (proj2 (uses_vars q))) in fa. apply Nat.leb_gt. destruct (Nat.leb q j) eqn:e; [|reflexivity].
      assert (existsb (Nat.leb q) (tm_vars a) = true) as e' by (apply existsb_exists; now exists j). rewrite e' in fa. discriminate. }
  apply existsb_exists. exists k. split; [|exact qk]. exact (m_oleaf_vars _ _ (carrier_apart q E) t ol k ik ck).
Qed.
(* Classifying an end *)
Lemma classify_const q E (t : Tm K) : uses_from q t = false -> classify st same mm q E t = Some p_const.
Proof.
  destruct t as [j| |]; cbn [classify]; intros u; [|now rewrite u..].
  cbn [uses_from] in u. unfold sort_at. rewrite u. cbn [andb]. apply Nat.leb_gt in u. destruct (Nat.ltb_spec j q); [reflexivity|lia].
Qed.
(* The free variables at or above q are exactly variables read from
   carrier-map entries. Unfolding can erase fixed arguments without
   changing this part of the support. *)
Lemma fixed_base_leg_map q E (A P f : Tm K) :
  PullbackShape.fixed_base_leg same q E A P f = true ->
  PullbackShape.fixed_base_leg same q (mC E) (mt A) (mt P) (mt f) = true /\
  (forall k, q <= k -> In k (tm_vars A ++ tm_vars f) ->
    In k (tm_vars (mt A) ++ tm_vars (mt f))).
Proof.
  unfold PullbackShape.fixed_base_leg. intros h.
  apply orb_true_iff in h as [fixed|moving].
  - apply negb_true_iff, orb_false_iff in fixed as [a f0]. split.
    + apply orb_true_iff. left. apply negb_true_iff, orb_false_iff.
      split; now apply (map_uses m to_coherence).
    + intros k qk i. exfalso. rewrite in_app_iff in i.
      assert (absent : forall t, uses_from q t = false -> ~ In k (tm_vars t)).
      { intros t no ik. rewrite (proj1 (proj2 (uses_vars q))) in no.
        assert (existsb (Nat.leb q) (tm_vars t) = true) as yes
          by (apply existsb_exists; exists k; split; [exact ik|now apply Nat.leb_le]).
        congruence. }
      destruct i; [now apply (absent A a)|now apply (absent f f0)].
  - destruct (PullbackShape.carrier_map_entry_sound same same_sound _ _ _ _ _ moving)
      as (k & d & -> & -> & carrier & earlier & found).
    rewrite !m_var. split; [|auto]. apply orb_true_iff. right.
    cbn [PullbackShape.carrier_map_entry].
    rewrite (map_sort_at m q E k carrier), (proj2 (Nat.ltb_lt _ _) earlier),
      lookup_map, found. cbn [option_map].
    rewrite m_arr, m_star, m_var, (proj1 (eqb_refl K same same_refl)).
    reflexivity.
Qed.

Lemma fixed_base_pullback_map q E t :
  PullbackShape.fixed_base_pullback st same q E t = true ->
  PullbackShape.fixed_base_pullback st same q (mC E) (mt t) = true /\
  (forall k, q <= k -> In k (tm_vars t) -> In k (tm_vars (mt t))).
Proof.
  intros recognized.
  destruct (PullbackShape.fixed_base_pullback_sound st same same_sound _ _ _ recognized)
    as ([dir A P f B g] & -> & scoped & base & left & right).
  cbn [PullbackShape.reverse_comparison PullbackShape.left_object PullbackShape.base_object PullbackShape.left_map
    PullbackShape.right_object PullbackShape.right_map] in *.
  destruct (fixed_base_leg_map _ _ _ _ _ left) as [left' left_vars].
  destruct (fixed_base_leg_map _ _ _ _ _ right) as [right' right_vars].
  rewrite map_pullback_term. unfold map_pullback_span, PullbackShape.span_at. cbn [PullbackShape.reverse_comparison PullbackShape.left_object
    PullbackShape.base_object PullbackShape.left_map PullbackShape.right_object
    PullbackShape.right_map].
  split.
  - unfold PullbackShape.fixed_base_pullback.
    rewrite PullbackShape.read_pullback_term by exact same_refl.
    cbn [PullbackShape.reverse_comparison PullbackShape.left_object PullbackShape.base_object PullbackShape.left_map
      PullbackShape.right_object PullbackShape.right_map].
    rewrite left', right', (map_uses m to_coherence _ _ base), map_len.
    assert (moved : tm_in (len E) (mt (PullbackShape.pullback_term st
      {| PullbackShape.reverse_comparison := dir; PullbackShape.left_object := A; PullbackShape.base_object := P;
         PullbackShape.left_map := f; PullbackShape.right_object := B;
         PullbackShape.right_map := g |})) = true).
    { apply vars_below, Forall_forall. apply (proj1 (proj2 vars_below)) in scoped.
      rewrite Forall_forall in scoped. intros k ik.
      apply scoped. exact (proj1 (map_vars m to_coherence) _ _ ik). }
    rewrite map_pullback_term in moved. unfold map_pullback_span, PullbackShape.span_at in moved.
    cbn [PullbackShape.reverse_comparison PullbackShape.left_object PullbackShape.base_object PullbackShape.left_map
      PullbackShape.right_object PullbackShape.right_map] in moved. now rewrite moved.
  - intros k qk. unfold PullbackShape.pullback_term, at_head in *.
    cbn [tm_vars sub_vars subs fold_left PullbackShape.reverse_comparison PullbackShape.left_object PullbackShape.base_object
      PullbackShape.left_map PullbackShape.right_object PullbackShape.right_map].
    rewrite !in_app_iff. cbn [In].
    assert (no_base : ~ In k (tm_vars P)).
    { intros i. rewrite (proj1 (proj2 (uses_vars q))) in base.
      assert (existsb (Nat.leb q) (tm_vars P) = true) as used
        by (apply existsb_exists; exists k; split; [exact i|now apply Nat.leb_le]).
      congruence. }
    (* Split the two pairs of leg arguments before reassembling the support. *)
    intros i.
    assert (l : In k (tm_vars A) \/ In k (tm_vars f) ->
                  In k (tm_vars (mt A)) \/ In k (tm_vars (mt f))).
    { intros h. apply in_app_iff, left_vars; [exact qk|now apply in_app_iff]. }
    assert (r : In k (tm_vars B) \/ In k (tm_vars g) ->
                  In k (tm_vars (mt B)) \/ In k (tm_vars (mt g))).
    { intros h. apply in_app_iff, right_vars; [exact qk|now apply in_app_iff]. }
    tauto.
Qed.

Lemma fixed_base_pullback_top_map q E t :
  PullbackShape.fixed_base_pullback st same q E t = true ->
  open_top q (mC E) (mt t) = open_top q E t.
Proof.
  intros h. destruct (fixed_base_pullback_map _ _ _ h) as [_ support].
  apply Nat.le_antisymm; apply open_top_lub; intros k ik qk.
  - exact (proj1 (map_vars m to_coherence) _ _ ik).
  - now apply support.
Qed.

Lemma map_classify q E t p : classify st same mm q E t = Some p -> classify st same mm q (mC E) (mt t) = Some p.
Proof.
  destruct p as [k|k d| |].
  - intros c. destruct (classify_sort st same mm _ _ _ _ c) as [-> so]. rewrite m_var. cbn [classify]. now rewrite (map_sort_at m q E k so).
  - intros c. destruct (classify_ext st same mm same_sound _ _ _ _ _ c) as (dir & N & P & n & -> & uN & uP & un & sk & kd & qd & l).
    rewrite map_ext_head, !m_var. unfold classify.
    assert (uses_from q (ext_head st dir (mt N) (mt P) (mt n) (var k) (var d)) = true) as u.
    { rewrite uses_ext. cbn [uses_from]. apply Nat.leb_le in qd. now rewrite qd, !orb_true_r. }
    unfold ext_head in u |- *. rewrite u. cbn [negb]. fold (ext_head st dir (mt N) (mt P) (mt n) (var k) (var d)).
    pose proof (ext_args_head st same same_refl dir (mt N) (mt P) (mt n) (var k) (var d)) as ea.
    unfold open_source. rewrite ext_not_pullback, orb_false_r.
    rewrite (ext_not_open st same mm same_sound _ _ _ _ _ _ _ _ ea) by (cbn [uses_from negb]; apply Nat.leb_le in qd; apply negb_false_iff; apply Nat.leb_le; unfold sort_at in sk; apply andb_true_iff in sk as [sk _]; now apply Nat.leb_le).
    rewrite ext_args_head by exact same_refl.
    rewrite !(map_uses m to_coherence) by assumption. rewrite (map_sort_at m q E k sk), lookup_map, l. cbn [option_map].
    rewrite m_arr, m_star, m_var. apply Nat.ltb_lt in kd. apply Nat.leb_le in qd.
    rewrite kd, qd, Nat.eqb_refl, (proj1 (proj2 (eqb_refl K same same_refl))). reflexivity.
  - intros c. destruct t as [j|D A r|h ix r].
    + cbn [classify] in c |- *. rewrite m_var. cbn [classify]. destruct (sort_at q E j) eqn:so; [discriminate|].
      destruct (Nat.ltb j q) eqn:lt; [|discriminate]. apply Nat.ltb_lt in lt.
      assert (sort_at q (mC E) j = false) as -> by (unfold sort_at; now rewrite (proj2 (Nat.leb_gt q j) lt)).
      destruct (Nat.ltb_spec j q); [reflexivity|lia].
    + apply classify_const, (map_uses m to_coherence). cbn [classify] in c. destruct (uses_from q (coh D A r)) eqn:u; [|reflexivity].
      cbn in c. discriminate.
    + apply classify_const, (map_uses m to_coherence). unfold classify in c. destruct (uses_from q (former h ix r)) eqn:u; [|reflexivity].
      cbn [negb] in c. destruct (open_source _ _ _ _ _ _); [discriminate|].
      destruct (ext_args st same (former h ix r)) as [[[[[? ?] ?] [| |]] [| |]]|]; try discriminate. destruct (_ && _); discriminate.
  - intros c. destruct (classify_open st same mm _ _ _ c) as [u source].
    apply orb_true_iff in source as [oh|pullback].
    + pose proof (m_open_uses _ _ _ oh u) as u'.
      assert (oh' := m_open_head _ _ (open_leaf st same mm q (mC E)) (fun a => negb (uses_from q a)) _ oh
        ltac:(intros a fa; apply negb_true_iff in fa; apply negb_true_iff; now apply (map_uses m to_coherence)) ltac:(intros a _; apply m_open_leaf)).
      apply classify_open_intro; [exact u'|]. unfold open_source. now rewrite oh'.
    + destruct (fixed_base_pullback_map _ _ _ pullback) as [mapped support].
      apply classify_open_intro.
      * rewrite !(proj1 (proj2 (uses_vars q))) in u |- *.
        apply existsb_exists in u as [k [inside qk]].
        apply existsb_exists. exists k. split; [apply support; [now apply Nat.leb_le|exact inside]|exact qk].
      * unfold open_source. now rewrite mapped, orb_true_r.
Qed.
Lemma classify_sort q E t k : classify st same mm q E t = Some (p_sort k) -> t = var k /\ sort_at q E k = true.
Proof. apply classify_sort. Qed.

Lemma map_all_parts q E ts ps : all_parts st same mm q E ts = Some ps -> all_parts st same mm q (mC E) (map mt ts) = Some ps.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h; [exact h|]. cbn [all_parts map] in h |- *.
  destruct (classify st same mm q E t) as [[k|k d| |]|] eqn:c; try discriminate;
    (destruct (all_parts st same mm q E ts) as [ps'|] eqn:a; [|discriminate]); injection h as <-;
    rewrite (map_classify _ _ _ _ c), (IH _ eq_refl); reflexivity.
Qed.
Lemma map_list_parts q E t ps : list_parts st same mm q E t = Some ps -> list_parts st same mm q (mC E) (mt t) = Some ps.
Proof.
  unfold list_parts. destruct (list_args same mm t) as [ts|] eqn:la; [|discriminate]. intros h.
  rewrite (proj1 (map_list_args _ _ la)). now apply map_all_parts.
Qed.
Lemma classify_list q E t ts : list_args same mm t = Some ts -> classify st same mm q E t = if uses_from q t then None else Some p_const.
Proof. intros h. destruct (list_args_form _ _ h) as (s & -> & _ & _). unfold classify. now destruct (uses_from q _). Qed.
Lemma classify_const_uses q E t : classify st same mm q E t = Some p_const -> uses_from q t = false.
Proof. exact (Structures.classify_const_uses st same mm q E t). Qed.
Lemma open_uses q E t : classify st same mm q E t = Some p_open -> uses_from q t = true.
Proof.
  destruct t as [j| |]; cbn [classify]; [destruct (sort_at q E j); [discriminate|destruct (Nat.ltb j q); discriminate]|..];
    destruct (uses_from q _); [reflexivity|discriminate|reflexivity|discriminate].
Qed.
Lemma all_parts_in q E ts ps t : all_parts st same mm q E ts = Some ps -> In t ts ->
  exists p, classify st same mm q E t = Some p /\ forall k d, p <> p_ext k d.
Proof.
  revert ps. induction ts as [|t' ts IH]; intros ps h i; [destruct i|]. cbn [all_parts] in h.
  destruct (classify st same mm q E t') as [p|] eqn:c; [|discriminate]. destruct (all_parts st same mm q E ts) eqn:a; [|destruct p; discriminate].
  destruct i as [<-|i]; [exists p; split; [exact c|]; destruct p; try discriminate; intros ? ? [=]|].
  destruct p; try discriminate; exact (IH _ eq_refl i).
Qed.
Lemma map_classify_none q E t ps : list_parts st same mm q E t = Some ps -> classify st same mm q E t = None -> classify st same mm q (mC E) (mt t) = None.
Proof.
  unfold list_parts. destruct (list_args same mm t) as [ts|] eqn:h; [|discriminate]. intros ap c.
  pose proof (proj1 (map_list_args _ _ h)) as h'. rewrite (classify_list _ _ _ _ h) in c. rewrite (classify_list _ _ _ _ h').
  destruct (uses_from q t) eqn:u; [|discriminate]. destruct (list_args_form _ _ h) as (s & et & _ & ets). destruct (list_args_form _ _ h') as (s' & et' & _ & ets').
  assert (uses_from q (mt t) = true) as ->; [|reflexivity].
  rewrite et in u. cbn [uses_from] in u. rewrite sub_uses_list, existsb_exists in u. destruct u as [x [ix ux]]. rewrite <- ets in ix.
  destruct (all_parts_in _ _ _ _ _ ap ix) as [p [cx ne]]. pose proof (map_classify _ _ _ _ cx) as cx'.
  rewrite et'. cbn [uses_from]. rewrite sub_uses_list, existsb_exists. exists (mt x). split; [rewrite <- ets'; now apply in_map|].
  destruct p as [k|k d| |].
  - destruct (classify_sort _ _ _ _ cx') as [-> so]. cbn [uses_from]. apply Nat.leb_le. unfold sort_at in so. apply andb_true_iff in so as [l _]. now apply Nat.leb_le.
  - now destruct (ne k d).
  - rewrite (classify_const_uses _ _ _ cx) in ux. discriminate.
  - exact (open_uses _ _ _ cx').
Qed.
Lemma map_hat q E (hmap hmap' : nat -> Tm K) t : classify st same mm q E t <> None ->
  (forall k, sort_at q E k = true -> mt (hmap k) = hmap' k) ->
  hat st same mm q (mC E) hmap' (mt t) = option_map mt (hat st same mm q E hmap t).
Proof.
  intros c hm. unfold hat. destruct (classify st same mm q E t) as [[k|k d| |]|] eqn:e; [|now rewrite (map_classify _ _ _ _ e)..|easy].
  rewrite (map_classify _ _ _ _ e). cbn [option_map]. f_equal. symmetry. apply hm. exact (proj2 (classify_sort _ _ _ _ e)).
Qed.

Lemma covariant_shape q E A : covariant_entry st same mm true q E A = true -> exists sh, cshape_of A = Some sh /\
  match sh with c_sort => True
  | c_op Sr Tg => (classify st same mm q E Sr <> None \/ list_parts st same mm q E Sr <> None) /\
      classify st same mm q E Tg <> None /\ forall k d, classify st same mm q E Tg <> Some (p_ext k d)
  | c_cells ds Sr Tg =>
    (classify st same mm q E Sr <> None \/ list_parts st same mm q E Sr <> None /\ all_eqv ds = true) /\
      classify st same mm q E Tg <> None /\ forall k d, classify st same mm q E Tg <> Some (p_ext k d) end.
Proof.
  unfold covariant_entry, op_covariant_ends, covariant_ends. destruct (cshape_of A) as [sh|]; [|discriminate]. intros h. exists sh. split; [reflexivity|].
  destruct sh as [|Sr Tg|ds Sr Tg]; [exact I| |apply andb_true_iff in h as [cs h]; unfold cell_source_ok in cs];
    destruct (classify st same mm q E Sr) as [[]|], (classify st same mm q E Tg) as [[]|]; try discriminate h;
    try (split; [left; discriminate|split; [discriminate|intros ? ? [=]]]);
    destruct (list_parts st same mm q E Sr); try discriminate h;
    (split; [first [right; discriminate|right; split; [discriminate|exact cs]]|split; [discriminate|intros ? ? [=]]]).
Qed.

(* Scoping *)
Lemma uses_in q : (forall A : Ty K, True) /\ (forall t : Tm K, uses_from q t = negb (tm_in q t)) /\ (forall s : Sub K, sub_uses q s = negb (sub_in q s)).
Proof.
  apply syntax_ind; intros; cbn [uses_from sub_uses tm_in sub_in]; auto.
  - destruct (Nat.leb_spec q i), (Nat.ltb_spec i q); try reflexivity; lia.
  - rewrite H, H0. now destruct (sub_in q s), (tm_in q t).
Qed.
Lemma in_not_uses q t : tm_in q t = true -> uses_from q t = false.
Proof. rewrite (proj1 (proj2 (uses_in q)) t). now intros ->. Qed.
Lemma not_uses_in q t : uses_from q t = false -> tm_in q t = true.
Proof. rewrite (proj1 (proj2 (uses_in q)) t). now destruct (tm_in q t). Qed.
Lemma extend_sub_lookup_low (s0 : Sub K) n k i : i < sub_len s0 -> sub_lookup (extend_sub s0 n k) i = sub_lookup s0 i.
Proof. intros l. induction k as [|k IH]; cbn [extend_sub sub_lookup]; [reflexivity|]. rewrite extend_sub_len. destruct (Nat.eqb_spec i (sub_len s0 + k)); [lia|exact IH]. Qed.
Lemma extend_sub_lookup_high (s0 : Sub K) n k i : sub_len s0 <= i < sub_len s0 + k -> sub_lookup (extend_sub s0 n k) i = var (n + (i - sub_len s0)).
Proof.
  intros l. induction k as [|k IH]; [lia|]. cbn [extend_sub sub_lookup]. rewrite extend_sub_len.
  destruct (Nat.eqb_spec i (sub_len s0 + k)); [f_equal; lia|apply IH; lia].
Qed.
Lemma subst_extend_ids q n k t : tm_in q t = true -> subst_tm t (extend_sub (ids q) n k) = t.
Proof.
  intros h. induction k as [|k IH]; cbn [extend_sub]; [apply subst_ids|].
  rewrite (proj1 (proj2 unused)); [exact IH|]. rewrite extend_sub_len, ids_len. apply (proj1 (proj2 (in_more q (q + k) ltac:(lia)))), h.
Qed.
Lemma lookup_take n E j : j < n -> lookup (Brep.take n E) j = lookup E j.
Proof. induction E as [|E IH B]; [reflexivity|]. intros h. cbn [Brep.take]. destruct (Nat.leb_spec (len (extend E B)) n); [reflexivity|].
  rewrite IH by exact h. cbn in *. destruct (Nat.eqb_spec j (len E)); [lia|reflexivity]. Qed.
Lemma sub_in_list e s : sub_in e s = forallb (tm_in e) (sub_list s).
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_in sub_list]. rewrite forallb_app, IH. cbn [forallb]. now rewrite andb_true_r. Qed.
Lemma fixed_base_leg_take q E j a p f :
  tm_in j a = true -> tm_in j f = true ->
  PullbackShape.fixed_base_leg same q (Brep.take j E) a p f =
    PullbackShape.fixed_base_leg same q E a p f.
Proof.
  intros ina inf. unfold PullbackShape.fixed_base_leg, PullbackShape.carrier_map_entry.
  destruct a as [k|D A args|h ix args]; [|reflexivity..].
  destruct f as [d|D A args|h ix args]; [|reflexivity..].
  cbn [tm_in] in ina, inf. apply Nat.ltb_lt in ina, inf.
  unfold sort_at. now rewrite !lookup_take by assumption.
Qed.

Lemma fixed_base_pullback_take_eq q E j t :
  tm_in j t = true ->
  PullbackShape.fixed_base_pullback st same q (Brep.take j E) t =
  PullbackShape.fixed_base_pullback st same q E t.
Proof.
  intros scoped.
  destruct (Nat.le_gt_cases j (len E)) as [bound|above].
  2:{ assert (all : forall G : Ctx K, len G <= j -> Brep.take j G = G).
      { intros G lower. destruct G as [|G A]; [reflexivity|].
        cbn [len] in lower. cbn [Brep.take len]. now rewrite (proj2 (Nat.leb_le _ _) lower). }
      now rewrite all by lia. }
  unfold PullbackShape.fixed_base_pullback.
  destruct (PullbackShape.read_pullback st same t) as [b|] eqn:read; [|reflexivity].
  rewrite BrepNatural.take_len by exact bound. rewrite scoped.
  rewrite (proj1 (proj2 (in_more _ _ bound)) _ scoped).
  apply (PullbackShape.read_pullback_sound st same same_sound) in read as ->.
  destruct b as [dir A P f B g].
  unfold PullbackShape.pullback_term, at_head in scoped.
  cbn [tm_in sub_in subs fold_left andb PullbackShape.left_object PullbackShape.base_object
    PullbackShape.left_map PullbackShape.right_object PullbackShape.right_map] in scoped.
  rewrite !andb_true_iff in scoped.
  destruct scoped as [[[[ina _] inf] inb] ing].
  cbn [PullbackShape.left_object PullbackShape.left_map
    PullbackShape.right_object PullbackShape.right_map].
  now rewrite !fixed_base_leg_take by assumption.
Qed.

Lemma fixed_base_pullback_take q E j t :
  j <= len E -> tm_in j t = true ->
  PullbackShape.fixed_base_pullback st same q E t = true ->
  PullbackShape.fixed_base_pullback st same q (Brep.take j E) t = true.
Proof. intros _ scoped. now rewrite fixed_base_pullback_take_eq. Qed.

Lemma classify_take q E e t : tm_in e t = true -> classify st same mm q (Brep.take e E) t = classify st same mm q E t.
Proof.
  intros h. destruct t as [j|D A r|k ix r].
  - cbn [classify]. cbn [tm_in] in h. apply Nat.ltb_lt in h. unfold sort_at. rewrite (lookup_take e E j h). reflexivity.
  - reflexivity.
  - unfold classify. destruct (negb (uses_from q (former k ix r))); [reflexivity|].
    unfold open_source. rewrite fixed_base_pullback_take_eq by exact h.
    rewrite (open_head_ext st same mm (open_leaf st same mm q (Brep.take e E)) (open_leaf st same mm q E)).
    2:{ intros a i. apply oleaf_ext. intros j ja. cbn [tm_in] in h. rewrite sub_in_list, forallb_forall in h.
        specialize (h _ i). apply (proj1 (proj2 (vars_below (K := K))) a e) in h. rewrite Forall_forall in h. specialize (h j ja).
        cbn [carrier_leaf]. unfold sort_at. now rewrite (lookup_take e E j h). }
    destruct (_ || _); [reflexivity|].
    destruct (ext_args st same (former k ix r)) as [[[[[N P] n] X] x]|] eqn:a; [|reflexivity].
    destruct X as [k'| |]; try reflexivity. destruct x as [d'| |]; try reflexivity.
    destruct (ext_args_sound st same same_sound _ _ _ _ _ _ a) as [dir et]. rewrite et in h. unfold ext_head in h.
    cbn [tm_in sub_in] in h. rewrite !andb_true_iff, !Nat.ltb_lt in h. destruct h as [[_ hk] hd].
    unfold sort_at. rewrite !lookup_take by lia. reflexivity.
Qed.
Lemma all_parts_take q E e ts : forallb (tm_in e) ts = true -> all_parts st same mm q (Brep.take e E) ts = all_parts st same mm q E ts.
Proof.
  induction ts as [|t ts IH]; [reflexivity|]. cbn [forallb all_parts]. rewrite andb_true_iff. intros [h hs].
  now rewrite classify_take, IH.
Qed.
Lemma list_parts_take q E e t : tm_in e t = true -> list_parts st same mm q (Brep.take e E) t = list_parts st same mm q E t.
Proof.
  intros h. unfold list_parts. destruct (list_args same mm t) as [ts|] eqn:la; [|reflexivity].
  destruct (list_args_form _ _ la) as (s & -> & _ & ->). cbn [tm_in] in h. rewrite sub_in_list in h. now apply all_parts_take.
Qed.

(* (nat) and (nat-β) at the prefix before an entry *)
Lemma m_dctx G C : map_data m (d_ctx G [] (d_ty C d_nil)) = d_ctx (mC G) [] (d_ty (mT C) d_nil). Proof. reflexivity. Qed.
Lemma map_tsub q j : mS (tsub q j) = tsub q j.
Proof. unfold tsub. now rewrite map_extend_sub, map_ids. Qed.
Lemma map_bottom_of C a b : bottom_of C = Some (a, b) -> bottom_of (mT C) = Some (mt a, mt b).
Proof.
  induction C as [|B IH u v [|g]|B IH u v]; try discriminate; try (destruct B; discriminate); [rewrite m_arr|rewrite m_eqv];
    (destruct B as [|B' u' v' [|g']|B' u' v']; [rewrite m_star; cbn [bottom_of]; now intros [= <- <-]
      |rewrite m_arr in IH |- *|destruct B'; discriminate|rewrite m_eqv in IH |- *]); cbn [bottom_of] in IH |- *; exact IH.
Qed.

Lemma map_open_head leaf fixed leaf' fixed' t : (forall a, fixed a = true -> fixed' (mt a) = true) ->
  (forall a, leaf a = true -> leaf' (mt a) = true) -> open_head st same mm leaf fixed t = true -> open_head st same mm leaf' fixed' (mt t) = true.
Proof.
  intros hf hl oh. destruct (open_head_elim st same mm same_sound _ _ _ oh) as (f & i & E' & s & -> & ns & se & oa).
  rewrite (map_open_former f i E' s ns se). rewrite <- (map_sub_len m s).
  assert (lt : length (sub_list s) = sub_len s) by apply length_sub_list.
  assert (se0 := se). unfold sort_entry in se0. apply andb_true_iff in se0 as [qi li].
  assert (il : i < len E') by (destruct (lookup E' i) eqn:e; [now apply lookup_below in e|discriminate]).
  apply open_head_intro; [exact same_refl|rewrite map_len; exact il|rewrite map_sub_len; now apply Nat.leb_le|
    rewrite map_sub_len; now apply m_nested_sig|rewrite map_sub_len; exact (map_sort_at m _ _ _ se)|].
  rewrite map_sub_len, map_sub_list. apply open_args_iff; [now rewrite length_map|]. intros j a e.
  rewrite nth_error_map in e. destruct (nth_error (sub_list s) j) as [a0|] eqn:e0; [|discriminate]. injection e as <-.
  destruct (proj1 (open_args_iff st same mm _ _ _ _ _ _ lt) oa j a0 e0) as [fa|[po la]]; [left; now apply hf|right; split; [now apply m_param_open|now apply hl]].
Qed.
Lemma map_has_map_bottom A : has_map_bottom (mT A) = has_map_bottom A.
Proof.
  induction A as [|B IH u v g|B IH u v].
  - reflexivity.
  - rewrite m_arrg. destruct B.
    + destruct g; reflexivity.
    + rewrite m_arrg in IH |- *. destruct g; exact IH.
    + rewrite m_eqv in IH |- *. destruct g; exact IH.
  - rewrite m_eqv. exact IH.
Qed.

Lemma map_tau_pullback p r q E t :
  (forall a, tau_carrier p r q E a = true -> tau_carrier p r q (mC E) (mt a) = true) ->
  tau_pullback st same p r q E t = true ->
  tau_pullback st same p r q (mC E) (mt t) = true.
Proof.
  intros carrier. unfold tau_pullback.
  destruct (PullbackShape.read_pullback st same t) as [b|] eqn:read; [|discriminate].
  apply (PullbackShape.read_pullback_sound st same same_sound) in read as ->.
  rewrite map_pullback_term, PullbackShape.read_pullback_term by exact same_refl.
  cbn [map_pullback_span PullbackShape.span_at PullbackShape.base_object PullbackShape.left_object
    PullbackShape.left_map PullbackShape.right_object PullbackShape.right_map].
  unfold tau_pullback_leg. rewrite !andb_true_iff.
  intros [[base left] right]. split; [split|].
  - apply negb_true_iff in base. apply negb_true_iff. now apply (map_uses m to_coherence).
  - apply orb_true_iff in left as [fixed|varying]; apply orb_true_iff.
    + left. apply negb_true_iff in fixed. apply negb_true_iff. apply orb_false_iff in fixed as [a f].
      apply orb_false_iff. split; now apply (map_uses m to_coherence).
    + right. now apply carrier.
  - apply orb_true_iff in right as [fixed|varying]; apply orb_true_iff.
    + left. apply negb_true_iff in fixed. apply negb_true_iff. apply orb_false_iff in fixed as [a f].
      apply orb_false_iff. split; now apply (map_uses m to_coherence).
    + right. now apply carrier.
Qed.

(* Moving either leg along the target substitution keeps its base fixed. *)
Lemma fixed_base_pullback_tau q E t :
  q <= len E -> PullbackShape.fixed_base_pullback st same q E t = true ->
  tau_pullback st same q q q E (subst_tm t (tsub q (len E))) = true.
Proof.
  intros qe recognized.
  destruct (PullbackShape.fixed_base_pullback_sound st same same_sound _ _ _ recognized)
    as (b & -> & _ & base & l & r).
  assert (fixed : forall a, uses_from q a = false -> subst_tm a (tsub q (len E)) = a).
  { intros a h. apply subst_extend_ids, not_uses_in, h. }
  assert (leg : forall (A P f : Tm K), PullbackShape.fixed_base_leg same q E A P f = true ->
    tau_pullback_leg q q q E (subst_tm A (tsub q (len E))) (subst_tm f (tsub q (len E))) = true).
  { intros A P f good. unfold PullbackShape.fixed_base_leg in good.
    apply orb_true_iff in good as [constant|moving].
    - apply negb_true_iff, orb_false_iff in constant as [ua uf].
      unfold tau_pullback_leg. rewrite !fixed by assumption. now rewrite ua, uf.
    - destruct (PullbackShape.carrier_map_entry_sound same same_sound _ _ _ _ _ moving)
        as (k & d & -> & -> & carrier & kd & found).
      assert (q <= k) as qk by
        (unfold sort_at in carrier; apply andb_true_iff in carrier as [h _]; now apply Nat.leb_le).
      pose proof (lookup_below _ _ _ found) as de.
      unfold tau_pullback_leg. apply orb_true_iff; right.
      unfold tsub. cbn [subst_tm].
      rewrite extend_sub_lookup_high by (rewrite ids_len; lia). rewrite ids_len.
      unfold tau_carrier. replace (q + (len E - q)) with (len E) by lia.
      rewrite (proj2 (Nat.leb_le (len E) (len E + (k - q))) ltac:(lia)),
        (proj2 (Nat.ltb_lt (len E + (k - q)) (len E + (len E - q))) ltac:(lia)).
      cbn [andb]. replace (len E + (k - q) - len E + q) with k by lia.
      exact carrier. }
  set (shift := tsub q (len E)) in *.
  destruct b as [dir A P f B g].
  change (tau_pullback st same q q q E
    (PullbackShape.pullback_term st
      {| PullbackShape.reverse_comparison := dir; PullbackShape.left_object := subst_tm A shift; PullbackShape.base_object := subst_tm P shift;
         PullbackShape.left_map := subst_tm f shift; PullbackShape.right_object := subst_tm B shift;
         PullbackShape.right_map := subst_tm g shift |}) = true).
  unfold tau_pullback. rewrite PullbackShape.read_pullback_term by exact same_refl.
  cbn [PullbackShape.reverse_comparison PullbackShape.left_object PullbackShape.base_object PullbackShape.left_map
       PullbackShape.right_object PullbackShape.right_map] in *.
  rewrite (fixed P base), base, (leg A P f l), (leg B P g r). reflexivity.
Qed.

Lemma fixed_base_pullback_motive q E t :
  q <= len E -> PullbackShape.fixed_base_pullback st same q E t = true ->
  c_covariant st same mm q q q E (arr star t (subst_tm t (tsub q (len E)))) = true.
Proof.
  intros qe recognized.
  unfold c_covariant. cbn [bottom_of].
  replace (q + (len E - q)) with (len E) by lia.
  rewrite (in_not_uses _ _ (PullbackShape.fixed_base_pullback_scoped _ _ _ _ _ recognized)).
  cbn [negb andb]. apply orb_true_iff. right. apply orb_true_iff. right.
  cbn [has_map_bottom andb]. now apply fixed_base_pullback_tau.
Qed.

Lemma fixed_base_pullback_top q E t :
  q <= len E -> PullbackShape.fixed_base_pullback st same q E t = true ->
  open_top q E t <= len E.
Proof.
  intros qe good. apply open_top_le; [exact qe|].
  destruct (PullbackShape.fixed_base_pullback_sound st same same_sound _ _ _ good)
    as (_ & _ & scoped & _).
  apply (proj1 (proj2 vars_below)) in scoped.
  now rewrite Forall_forall in scoped.
Qed.

Lemma fixed_base_pullback_motive_at_top q E t :
  q <= len E -> PullbackShape.fixed_base_pullback st same q E t = true ->
  let j := open_top q E t in
  c_covariant st same mm q q q (Brep.take j E)
    (arr star t (subst_tm t (tsub q j))) = true.
Proof.
  intros qe good j.
  pose proof (fixed_base_pullback_top _ _ _ qe good) as bound. fold j in bound.
  assert (scoped : tm_in j t = true).
  { apply vars_below, Forall_forall. intros k ik. exact (open_top_in q E t k ik). }
  pose proof (fixed_base_pullback_take _ _ _ _ bound scoped good) as prefix.
  pose proof (BrepNatural.take_len j E bound) as size.
  assert (q <= len (Brep.take j E)) as qj by (rewrite size; apply open_top_ge).
  pose proof (fixed_base_pullback_motive _ _ _ qj prefix) as motive.
  now rewrite size in motive.
Qed.

(* The guards of (nat) and (nat-β) hold of mapped data *)
Lemma map_c_covariant p r q E C : c_covariant st same mm p r q E C = true -> c_covariant st same mm p r q (mC E) (mT C) = true.
Proof.
  unfold c_covariant. rewrite map_len. destruct (bottom_of C) as [[a b]|] eqn:bt; [|discriminate]. rewrite (map_bottom_of _ _ _ bt).
  rewrite !andb_true_iff, !orb_true_iff, !negb_true_iff. intros [ua ub]. split; [now apply (map_uses m to_coherence)|].
  assert (tc : forall X, tau_carrier p r q E X = true -> tau_carrier p r q (mC E) (mt X) = true).
  { intros X t. destruct X as [x| |]; try discriminate. rewrite m_var. unfold tau_carrier in *. rewrite map_len.
    rewrite !andb_true_iff in t |- *. destruct t as [[l1 l2] so]. repeat split; [exact l1|exact l2|now apply map_sort_at]. }
  destruct ub as [[[ub|ub]|ub]|ub]; [left; left; left; now apply (map_uses m to_coherence)|left; left; right; now apply tc| |].
  2:{ right. destruct ub as [ub|ub]; [left|right].
      2:{ apply andb_true_iff in ub as [shape pullback].
          rewrite map_has_map_bottom, shape. now apply map_tau_pullback. }
      assert (fx : forall a0, negb (uses_from p a0) = true -> negb (uses_from p (mt a0)) = true)
          by (intros a0 fa; apply negb_true_iff in fa; apply negb_true_iff; now apply (map_uses m to_coherence)).
        revert ub. apply map_open_head; [exact fx|]. apply m_oleaf; [|exact fx]. intros k; exact (tc (var k)). }
  left; right.
  destruct (ext_args st same b) as [[[[[N P] n] X] x]|] eqn:ea; [|discriminate].
  destruct (ext_args_sound st same same_sound _ _ _ _ _ _ ea) as [dir ->]. rewrite map_ext_head, ext_args_head by exact same_refl.
  rewrite andb_true_iff, negb_true_iff, !orb_false_iff in ub |- *. destruct ub as [[[uN uP] un] t].
  repeat split; try (apply (map_uses m to_coherence); assumption). now apply tc.
Qed.
Lemma map_covariant_ends ext q E Sr Tg : covariant_ends st same mm ext q E Sr Tg = true -> covariant_ends st same mm ext q (mC E) (mt Sr) (mt Tg) = true.
Proof.
  unfold covariant_ends. intros cv.
  destruct (classify st same mm q E Sr) as [p1|] eqn:c1; [rewrite (map_classify _ _ _ _ c1)|destruct (classify st same mm q E Tg) as [[]|]; discriminate].
  destruct (classify st same mm q E Tg) as [p2|] eqn:c2; [rewrite (map_classify _ _ _ _ c2); exact cv|destruct p1; discriminate].
Qed.
Lemma map_op_covariant_ends ext q E Sr Tg : op_covariant_ends st same mm ext q E Sr Tg = true -> op_covariant_ends st same mm ext q (mC E) (mt Sr) (mt Tg) = true.
Proof.
  unfold op_covariant_ends. intros cv. destruct (classify st same mm q E Sr) as [p1|] eqn:c1.
  - rewrite (map_classify _ _ _ _ c1). now apply map_covariant_ends.
  - destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|discriminate]. rewrite (map_classify_none _ _ _ _ lp c1), (map_list_parts _ _ _ _ lp).
    destruct (classify st same mm q E Tg) as [p2|] eqn:c2; [|discriminate]. now rewrite (map_classify _ _ _ _ c2).
Qed.
Lemma map_all_eqv ds : all_eqv (map_levels ds) = all_eqv ds.
Proof. unfold all_eqv, map_levels. induction ds as [|[[d u] v] ds IH]; [reflexivity|]. cbn [map forallb]. now rewrite IH. Qed.
Lemma map_cell_source_ok q E ds Sr : cell_source_ok st same mm q E ds Sr = true -> cell_source_ok st same mm q (mC E) (map_levels ds) (mt Sr) = true.
Proof.
  unfold cell_source_ok. destruct (classify st same mm q E Sr) as [p1|] eqn:c1; [now rewrite (map_classify _ _ _ _ c1)|].
  intros a. destruct (classify st same mm q (mC E) (mt Sr)); [reflexivity|]. now rewrite map_all_eqv.
Qed.
Lemma map_covariant_entry_x ext q E A : covariant_entry st same mm ext q E A = true -> covariant_entry st same mm ext q (mC E) (mT A) = true.
Proof.
  unfold covariant_entry. intros cv. destruct (cshape_of A) as [sh|] eqn:e; [|discriminate]. rewrite (map_cshape_of _ _ e).
  destruct sh; cbn [map_cshape]; [reflexivity|now apply map_op_covariant_ends|].
  apply andb_true_iff in cv as [c1 c2]. apply andb_true_iff. split; [now apply map_cell_source_ok|now apply map_op_covariant_ends].
Qed.
Lemma map_covariant_entry q E A : covariant_entry st same mm true q E A = true -> covariant_entry st same mm true q (mC E) (mT A) = true.
Proof. apply map_covariant_entry_x. Qed.
Lemma map_any_signature_x ext q E : any_signature st same mm ext q E = true -> any_signature st same mm ext q (mC E) = true.
Proof.
  unfold any_signature. rewrite map_len, !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). rewrite lookup_map. destruct (lookup E j); [|discriminate]. now apply map_covariant_entry_x.
Qed.
Lemma map_any_signature q E : any_signature st same mm true q E = true -> any_signature st same mm true q (mC E) = true.
Proof. apply map_any_signature_x. Qed.
Lemma any_ext_true q E : any_signature st same mm false q E = true -> any_signature st same mm true q E = true.
Proof.
  unfold any_signature. rewrite !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). destruct (lookup E j) as [A|]; [|discriminate]. revert h. unfold covariant_entry, op_covariant_ends, covariant_ends.
  destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; try easy; [|intros h; apply andb_true_iff in h as [h0 h]; rewrite h0; cbn [andb]; revert h];
    destruct (classify st same mm q E Sr) as [[]|], (classify st same mm q E Tg) as [[]|]; try easy; destruct (list_parts st same mm q E Sr); easy.
Qed.
Lemma cshape_gen X : X <> star -> cshape_of X = match tower X with
  | Some ([], Sr, Tg) => Some (c_op (K := K) Sr Tg)
  | Some (ds, Sr, Tg) => if upright (dirs_of ds) then Some (c_cells (K := K) ds Sr Tg) else None
  | None => None end.
Proof. intros nx. destruct X; [now contradiction nx|reflexivity|reflexivity]. Qed.
Lemma cshape_ends A sh : cshape_of A = Some sh -> match sh with c_sort => A = star | c_op Sr Tg | c_cells _ Sr Tg => exists ds, tower A = Some (ds, Sr, Tg) end.
Proof.
  intros h. destruct A as [|B u v|B u v]; [now injection h as <-| |]; rewrite cshape_gen in h by discriminate.
  all: destruct (tower _) as [[[ds Sr] Tg]|]; [|discriminate]; destruct ds as [|x ds]; [injection h as <-; now exists []|];
    destruct (upright _); [|discriminate]; injection h as <-; now exists (x :: ds).
Qed.
Lemma cshape_upright A ds Sr Tg : cshape_of A = Some (c_cells ds Sr Tg) -> upright (dirs_of ds) = true.
Proof.
  intros h. destruct A as [|B u v|B u v]; [discriminate| |]; rewrite cshape_gen in h by discriminate.
  all: destruct (tower _) as [[[ds' S'] T']|]; [|discriminate]; destruct ds' as [|x ds']; [discriminate|];
    destruct (upright _) eqn:u'; [|discriminate]; injection h as <- _ _; exact u'.
Qed.
Lemma tower_in e A ds Sr Tg : tower A = Some (ds, Sr, Tg) -> ty_in e A = true -> tm_in e Sr = true /\ tm_in e Tg = true.
Proof.
  revert ds Sr Tg. induction A as [|B IH u v [|g]|B IH u v]; intros ds Sr Tg h i; [discriminate| |rewrite tower_gap in h; discriminate|]; cbn [ty_in] in i;
    apply andb_true_iff in i as [iB i]; apply andb_true_iff in i as [iu iv].
  - assert (B = star \/ B <> star) as [->|nb] by (destruct B; [now left|right; discriminate..]); [injection h as _ <- <-; now split|].
    rewrite tower_arr_ in h by exact nb. destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as _ <- <-. exact (IH _ _ _ eq_refl iB).
  - cbn [tower] in h. destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as _ <- <-. exact (IH _ _ _ eq_refl iB).
Qed.
Ltac shapes h := unfold cshape_of in h;
  repeat match type of h with context [match ?X with _ => _ end] => is_var X; destruct X end; try discriminate h.
Lemma covariant_take_x ext q E e B : ty_in e B = true -> covariant_entry st same mm ext q (Brep.take e E) B = covariant_entry st same mm ext q E B.
Proof.
  intros h. unfold covariant_entry, cell_source_ok, op_covariant_ends, covariant_ends. destruct (cshape_of B) as [sh|] eqn:e'; [|reflexivity].
  pose proof (cshape_ends _ _ e') as en. destruct sh as [|Sr Tg|ds Sr Tg]; [reflexivity|..]; destruct en as [ds' t]; destruct (tower_in _ _ _ _ _ t h) as [i1 i2];
    rewrite ?list_parts_take, !classify_take by assumption; reflexivity.
Qed.
Lemma covariant_take q E e B : ty_in e B = true -> covariant_entry st same mm true q (Brep.take e E) B = covariant_entry st same mm true q E B.
Proof. apply covariant_take_x. Qed.
Lemma any_signature_take_x ext q E e : any_signature st same mm ext q E = true -> ctx_in E = true -> q <= e <= len E -> any_signature st same mm ext q (Brep.take e E) = true.
Proof.
  unfold any_signature. rewrite !andb_true_iff, !forallb_forall. intros [_ h] sc r. rewrite BrepNatural.take_len by lia.
  split; [now apply Nat.leb_le|]. intros j inj. apply in_seq in inj. rewrite lookup_take by lia.
  assert (In j (seq q (len E - q))) as inj' by (apply in_seq; lia). specialize (h j inj').
  destruct (lookup E j) as [B|] eqn:l; [|discriminate]. rewrite covariant_take_x; [exact h|].
  apply (proj1 (in_more j e ltac:(lia))). exact (lookup_in _ _ _ sc l).
Qed.
Lemma any_signature_take q E e : any_signature st same mm true q E = true -> ctx_in E = true -> q <= e <= len E -> any_signature st same mm true q (Brep.take e E) = true.
Proof. apply any_signature_take_x. Qed.
Lemma all_parts_len q E ts ps : all_parts st same mm q E ts = Some ps -> length ps = length ts.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h; cbn [all_parts] in h; [now injection h as <-|].
  destruct (classify st same mm q E t) as [[k|k d| |]|]; try discriminate; destruct (all_parts st same mm q E ts) eqn:a; try discriminate;
    injection h as <-; cbn [length]; now rewrite (IH _ eq_refl).
Qed.
(* The list type at a list source: its bottom is the cell's own *)
Lemma sb_lookup (ts : list (Tm K)) i : i < length ts -> sub_lookup (sb ts) i = nth i ts (var 0).
Proof.
  induction ts as [|t ts IH] using rev_ind; intros l; [cbn in l; lia|]. unfold sb in *. rewrite fold_left_app. cbn [fold_left sub_lookup].
  fold (sb ts). rewrite sb_len, length_app in *. cbn [length] in l. destruct (Nat.eqb_spec i (length ts)) as [->|ne].
  - rewrite app_nth2, Nat.sub_diag by lia. reflexivity.
  - rewrite app_nth1 by lia. apply IH. lia.
Qed.
Lemma compose_sb (ts : list (Tm K)) r : compose (sb ts) r = sb (map (fun t => subst_tm t r) ts).
Proof.
  induction ts as [|t ts IH] using rev_ind; [reflexivity|]. unfold sb in *. rewrite map_app, !fold_left_app. cbn [fold_left map compose]. now rewrite IH.
Qed.
Lemma sb_sub_list (s : Sub K) : sb (sub_list s) = s.
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_list]. unfold sb in *. rewrite fold_left_app. cbn [fold_left]. now rewrite IH. Qed.
Lemma bottom_subst (A : Ty K) r : bottom_of (subst_ty A r) = option_map (fun '(a, b) => (subst_tm a r, subst_tm b r)) (bottom_of A).
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; [reflexivity|..];
    destruct B as [|B' t' u' [|g']|B' t' u']; cbn [subst_ty bottom_of] in *; try reflexivity; exact IH.
Qed.
Lemma nth_map_seq {X : Type} (f : nat -> X) n i d : i < n -> nth i (map f (seq 0 n)) d = f i.
Proof. intros l. rewrite (nth_indep _ d (f 0)) by (rewrite length_map, length_seq; exact l). rewrite map_nth, seq_nth by exact l. reflexivity. Qed.
Lemma seq_nth_map (l : list (Tm K)) d : map (fun i => nth i l d) (seq 0 (length l)) = l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [length seq map nth]. rewrite <- seq_shift, map_map. cbn. now rewrite IH. Qed.
Lemma elvl_bottom pre B0 R0 W0 k : R0 <> star -> fst (elvl cell pre B0 R0 W0 k) <> star /\ bottom_of (fst (elvl cell pre B0 R0 W0 k)) = bottom_of R0.
Proof.
  intros nr. induction k as [|j [IH1 IH2]]; [now split|]. cbn [elvl]. destruct (elvl cell pre B0 R0 W0 j) as [R W]. cbn [fst] in *.
  split; [discriminate|]. rewrite <- IH2. destruct R; [now contradiction IH1|reflexivity..].
Qed.
Lemma list_lgen t ts : list_args same mm t = Some ts -> t = lgen mm (length ts) ts.
Proof. intros h. destruct (list_args_form _ _ h) as (s & -> & _ & ->). unfold lgen. now rewrite length_sub_list, sb_sub_list. Qed.
Lemma linst_len ps (sa sb_ : list (Tm K)) hm Z : length (linst ps sa sb_ hm Z) = S (3 * length ps).
Proof. unfold linst. rewrite !length_app, !length_map, length_seq. cbn [length]. lia. Qed.
Lemma ltype_bottom Sr ts ps src tgt hm Z uvs : list_args same mm Sr = Some ts -> length ps = length ts ->
  bottom_of (ltype cell mm ps (map (fun t => subst_tm t src) ts) (map (fun t => subst_tm t tgt) ts) hm Z uvs) = Some (subst_tm Sr src, Z).
Proof.
  intros la lp. unfold ltype, llvl. rewrite bottom_subst, (proj2 (elvl_bottom _ _ (arr star (lgen mm (length ps) (lsrc ps)) (var (3 * length ps))) _ _ ltac:(discriminate))). cbn [bottom_of option_map].
  set (sa := map (fun t => subst_tm t src) ts). set (n := length ps).
  set (L := linst ps sa (map (fun t => subst_tm t tgt) ts) hm Z ++ _).
  assert (lL : forall i, i < S (3 * n) -> nth i L (var 0) = nth i (linst ps sa (map (fun t => subst_tm t tgt) ts) hm Z) (var 0))
    by (intros i il; unfold L; rewrite app_nth1; [reflexivity|rewrite linst_len; exact il]).
  assert (lenL : S (3 * n) <= length L) by (unfold L; rewrite length_app, linst_len; lia).
  assert (lsa : length sa = n) by (unfold sa, n; now rewrite length_map).
  f_equal. f_equal.
  - rewrite (list_lgen _ _ la). unfold lgen. cbn [subst_tm]. rewrite !compose_sb, <- lp. fold n. f_equal. f_equal.
    transitivity (map (fun i => nth i sa (var 0)) (seq 0 n)); [|rewrite <- lsa; apply seq_nth_map].
    unfold lsrc. rewrite map_map. fold n. apply map_ext_in. intros i ii. apply in_seq in ii.
    assert (lA : length (map (fun i => if carries (nth i ps p_const) then nth i (map (fun t => subst_tm t tgt) ts) (var 0) else nth i sa (var 0)) (seq 0 n)) = n)
      by now rewrite length_map, length_seq.
    destruct (carries (nth i ps p_const)) eqn:pi; cbn [subst_tm]; rewrite sb_lookup by lia; rewrite lL by lia; unfold linst; fold n.
    1: { rewrite app_nth2 by lia. rewrite lA. replace (n + i - n) with i by lia. rewrite app_nth1 by (rewrite length_map, length_seq; lia).
      now rewrite nth_map_seq by lia. }
    rewrite app_nth1 by lia; rewrite nth_map_seq by lia; now rewrite pi.
  - cbn [subst_tm]. rewrite sb_lookup by lia. rewrite lL by lia. unfold linst. fold n.
    rewrite !app_nth2 by (rewrite ?length_map, ?length_seq; lia). rewrite !length_map, !length_seq. replace (3 * n - n - n - n) with 0 by lia. reflexivity.
Qed.
Lemma ctype_bottom q E src tgt hm hc A sh : cshape_of A = Some sh -> match sh with c_sort => True
  | c_op Sr Tg | c_cells _ Sr Tg =>
      bottom_of (ctype st cell same mm q E src tgt hm hc A) = Some (subst_tm Sr src, subst_tm Tg tgt) end.
Proof.
  intros e. unfold ctype. rewrite e. destruct sh as [|Sr Tg|ds Sr Tg]; [exact I|reflexivity|].
  assert (wb : forall Sa Sb hS Tb rest done R W, R <> star -> bottom_of (wtower cell Sa Sb hS Tb done rest R W) = bottom_of R).
  { intros Sa Sb hS Tb rest. induction rest as [|[[d a] b] rest IH]; intros done R W nr; [reflexivity|]. cbn [wtower].
    rewrite IH by (destruct d; discriminate). destruct d, R; cbn [rel bottom_of]; try reflexivity; now contradiction nr. }
  destruct (classify st same mm q E Sr), (list_parts st same mm q E Sr) as [ps|] eqn:lp, (list_args same mm Sr) as [ts|] eqn:la; cbv zeta;
    try (apply (ltype_bottom _ _ _ _ _ _ _ _ la); unfold list_parts in lp; rewrite la in lp; exact (all_parts_len _ _ _ _ lp)).
  all: rewrite wb by discriminate; reflexivity.
Qed.
Lemma ltype_has_map_bottom ps sa sb_ hm Z uvs :
  has_map_bottom (ltype cell mm ps sa sb_ hm Z uvs) = true.
Proof.
  unfold ltype, llvl.
  set (args := sb (linst ps sa sb_ hm Z ++ flat_map (fun '(u, v) => [u; v]) uvs)).
  generalize (length uvs) args. intros n s. revert s.
  induction n as [|n IH]; intros s; [reflexivity|].
  cbn [elvl]. destruct (elvl cell _ _ _ _ n) as [R W] eqn:level.
  cbn [fst subst_ty]. specialize (IH s). cbn [fst] in IH.
  destruct (subst_ty R s); exact IH.
Qed.

Lemma ctype_has_map_bottom q E src tgt hm hc A sh :
  cshape_of A = Some sh -> sh <> c_sort ->
  has_map_bottom (ctype st cell same mm q E src tgt hm hc A) = true.
Proof.
  intros shape nonsort. unfold ctype. rewrite shape. destruct sh as [|Sr Tg|ds Sr Tg].
  - now contradiction nonsort.
  - reflexivity.
  - assert (tower : forall Sa Sb hS Tb done rest R W, has_map_bottom R = true ->
        has_map_bottom (wtower cell Sa Sb hS Tb done rest R W) = true).
    { intros Sa Sb hS Tb done rest. revert done.
      induction rest as [|[[d u] v] rest IH]; intros done R W good; [exact good|].
      cbn [wtower]. apply IH. destruct d, R; try reflexivity; exact good. }
    destruct (classify st same mm q E Sr), (list_parts st same mm q E Sr),
      (list_args same mm Sr); cbv zeta; try (apply tower; reflexivity).
    apply ltype_has_map_bottom.
Qed.

Lemma ctype_covariant q E A : len E = len E -> q <= len E -> ty_in (len E) A = true -> covariant_entry st same mm true q E A = true -> A <> star ->
  c_covariant st same mm q q q E (ctype st cell same mm q E (ids (len E)) (tsub q (len E)) (hv q (len E)) (hv q (len E)) A) = true.
Proof.
  intros _ qe sc cv ns. set (e := len E) in *. destruct (covariant_shape _ _ _ cv) as [sh [es parts]].
  pose proof (ctype_bottom q E (ids e) (tsub q e) (hv q e) (hv q e) A sh es) as bt.
  assert (exists Sr Tg, bottom_of (ctype st cell same mm q E (ids e) (tsub q e) (hv q e) (hv q e) A) = Some (subst_tm Sr (ids e), subst_tm Tg (tsub q e)) /\
    classify st same mm q E Tg <> None /\ (forall k d, classify st same mm q E Tg <> Some (p_ext k d)) /\
    tm_in e Sr = true /\ tm_in e Tg = true) as [Sr [Tg [b [cT [nT [iS iT]]]]]].
  { pose proof (cshape_ends _ _ es) as en. destruct sh as [|Sr Tg|ds Sr Tg]; [now contradiction ns|..]; exists Sr, Tg;
      destruct en as [ds' t]; destruct (tower_in _ _ _ _ _ t sc) as [i1 i2]; repeat split; try exact bt; try apply parts; assumption. }
  assert (not_sort : sh <> c_sort).
  { intros ->. apply ns. exact (cshape_ends _ _ es). }
  unfold c_covariant. replace (q + (len E - q)) with e by lia. rewrite b. rewrite (proj1 (proj2 (subst_ids e))), (in_not_uses _ _ iS). cbn [negb andb].
  assert (tcar : forall k, sort_at q E k = true -> tau_carrier q q q E (subst_tm (var k) (tsub q e)) = true).
  { intros k so. unfold tsub. cbn [subst_tm].
    assert (q <= k < e) as kr by (unfold sort_at in so; apply andb_true_iff in so as [l so]; apply Nat.leb_le in l;
      destruct (lookup E k) eqn:lk; [|discriminate]; pose proof (lookup_below _ _ _ lk); unfold e; lia).
    rewrite extend_sub_lookup_high; rewrite ids_len; [|lia]. unfold tau_carrier. replace (q + (len E - q)) with e by lia. rewrite !andb_true_iff. repeat split.
    + apply Nat.leb_le. lia.
    + apply Nat.ltb_lt. lia.
    + fold e. replace (e + (k - q) - e + q) with k by lia. exact so. }
  destruct (classify st same mm q E Tg) as [[k|k d| |]|] eqn:c; [|now destruct (nT k d)|clear cT|clear cT|easy].
  - destruct (classify_sort _ _ _ _ c) as [-> so]. apply orb_true_iff. left. apply orb_true_iff. left. apply orb_true_iff. right. exact (tcar k so).
  - assert (tm_in q Tg = true) as iq by (apply not_uses_in; exact (classify_const_uses _ _ _ c)).
    unfold tsub. rewrite (subst_extend_ids _ _ _ _ iq). apply orb_true_iff. left. apply orb_true_iff. left. apply orb_true_iff. left. apply negb_true_iff, in_not_uses.
    apply (proj1 (proj2 (in_more q e qe))), iq.
  - destruct (classify_open st same mm _ _ _ c) as [_ source].
    apply orb_true_iff in source as [oh|pullback].
    2:{ apply orb_true_iff. right. apply orb_true_iff. right.
        rewrite (ctype_has_map_bottom _ _ _ _ _ _ _ _ es not_sort).
        cbn [andb]. now apply fixed_base_pullback_tau. }
    apply orb_true_iff. right. apply orb_true_iff. left.
    destruct (open_head_elim st same mm same_sound _ _ _ oh) as (f & i & E' & s & et & _). rewrite et in oh |- *. cbn [subst_tm].
    revert oh. apply (open_head_map st same mm _ _ _ _ (fun t => subst_tm t (tsub q e))); [apply sub_list_compose| |].
    + intros a fa. cbv beta in fa |- *. apply negb_true_iff in fa. apply not_uses_in in fa as ia. unfold tsub. rewrite (subst_extend_ids _ _ _ _ ia). now apply negb_true_iff.
    + intros a _. apply oleaf_subst; [|intros a0 fa; cbv beta in fa |- *; apply negb_true_iff in fa; apply not_uses_in in fa as ia;
        unfold tsub; rewrite (subst_extend_ids _ _ _ _ ia); now apply negb_true_iff].
      intros k la. cbn [carrier_leaf] in la. pose proof (tcar k la) as tk. revert tk. generalize (subst_tm (@var K k) (tsub q e)).
      intros [x| |] tk; [exact tk|discriminate..].
Qed.

(* Folds over the entries of a signature *)
Lemma map_fold_sub (f g : nat -> Tm K) l s0 : (forall j, In j l -> mt (f j) = g j) ->
  mS (fold_left (fun s j => sub_extend s (f j)) l s0) = fold_left (fun s j => sub_extend s (g j)) l (mS s0).
Proof.
  revert s0. induction l as [|j l IH]; intros s0 fg; [reflexivity|]. cbn [fold_left]. rewrite IH by (intros; apply fg; now right).
  rewrite m_subx, (fg j (or_introl eq_refl)). reflexivity.
Qed.
Lemma map_fold_ctx (f g : nat -> Ty K) l G0 : (forall j, In j l -> mT (f j) = g j) ->
  mC (fold_left (fun G j => extend G (f j)) l G0) = fold_left (fun G j => extend G (g j)) l (mC G0).
Proof.
  revert G0. induction l as [|j l IH]; intros G0 fg; [reflexivity|]. cbn [fold_left]. rewrite IH by (intros; apply fg; now right).
  rewrite m_ext, (fg j (or_introl eq_refl)). reflexivity.
Qed.
Lemma fold_sub_len (f : nat -> Tm K) l s0 : sub_len (fold_left (fun s j => sub_extend s (f j)) l s0) = sub_len s0 + length l.
Proof. revert s0. induction l as [|j l IH]; intros s0; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma fold_ctx_len (f : nat -> Ty K) l G0 : len (fold_left (fun G j => extend G (f j)) l G0) = len G0 + length l.
Proof. revert G0. induction l as [|j l IH]; intros G0; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma take_all n E : len E <= n -> Brep.take n E = E.
Proof. destruct E; [reflexivity|]. intros h. cbn [Brep.take]. apply Nat.leb_le in h. now rewrite h. Qed.
Lemma ncx_len q E j : q <= j <= len E -> len (ncx st cell same mm q E j) = j + (j - q) + (j - q).
Proof.
  intros r. unfold ncx. rewrite fold_ctx_len, length_seq, instantiate_len; rewrite BrepNatural.take_len by lia; lia.
Qed.
Lemma one_sub_len q E j : q <= j -> sub_len (one_sub st cell same mm q E j) = j + (j - q) + (j - q).
Proof. intros r. unfold one_sub. rewrite !fold_sub_len, ids_len, length_seq. lia. Qed.
Lemma prefix_args_len q E e src tgt hm hc p : q <= e -> sub_len (prefix_args q E e src tgt hm hc p) = S (e + (e - q) + (e - q)).
Proof. intros r. unfold prefix_args. cbn [sub_len]. rewrite !fold_sub_len, ids_len, length_seq. lia. Qed.

(* (nat) and (nat-β) at an index whose guards hold *)
Definition nat_ix E C : Data K := d_ctx E [] (d_ty C d_nil).
(* A frame of C, and an inserted substitution, commute with the map *)
Lemma map_framed q E rest G g prem C : framed q E rest = Some (G, g, prem, C) ->
  framed q (mC E) (map_data m rest) = Some (mC G, mS g, map (map_premise m) prem, mT C).
Proof.
  destruct rest as [|D ls d|C' d|? ?|? ?]; try discriminate; cbn [framed].
  - destruct ls; [|discriminate]. destruct d as [| | | |g' d]; try discriminate. destruct d as [| |C' d| |]; try discriminate. destruct d; try discriminate.
    change (map_data m (d_ctx D [] (d_sub g' (d_ty C' d_nil)))) with (d_ctx (mC D) [] (d_sub (mS g') (d_ty (mT C') d_nil))).
    cbn [framed]. rewrite map_sub_len, map_len. destruct (_ && _); [|discriminate]. intros [= <- <- <- <-]. cbn [map map_premise]. rewrite map_take. reflexivity.
  - destruct d; try discriminate. intros [= <- <- <- <-]. change (map_data m (d_ty C' d_nil)) with (d_ty (mT C') d_nil). cbn [map framed]. rewrite map_take, map_ids. reflexivity.
Qed.
Lemma framed_len q (E : Ctx K) rest G g prem C : framed q E rest = Some (G, g, prem, C) -> q <= len E -> q <= sub_len g <= len E.
Proof.
  destruct rest as [|D ls d|C' d|? ?|? ?]; try discriminate; cbn [framed]; intros fr l.
  - destruct ls; [|discriminate]. destruct d as [| | | |g' d]; try discriminate. destruct d as [| |C' d| |]; try discriminate. destruct d; try discriminate.
    destruct (_ && _) eqn:b; [|discriminate]. injection fr as <- <- <- <-. apply andb_true_iff in b as [a b]. apply Nat.leb_le in a, b. lia.
  - destruct d; try discriminate. injection fr as <- <- <- <-. rewrite ids_len. lia.
Qed.
Lemma place_len E G g (s : Sub K) : sub_len (place E G g s) = len G + (len E - sub_len g) + (sub_len s - len E).
Proof. unfold place. cbv zeta. now rewrite fold_sub_len, ids_len, length_seq. Qed.
Lemma map_place E G g (s : Sub K) : mS (place E G g s) = place (mC E) (mC G) (mS g) (mS s).
Proof.
  unfold place. cbv zeta. rewrite (map_fold_sub _ (fun j => subst_tm (sub_lookup (mS s) j) (extend_sub (mS g) (len G) (len E - sub_len g)))).
  - now rewrite map_ids, !map_len, !map_sub_len.
  - intros j _. now rewrite map_subst_tm, map_extend_sub, map_at.
Qed.
(* (nat) and (nat-β) with a frame *)
Lemma nat_rows_framed q E rest G g prem C : framed q E rest = Some (G, g, prem, C) -> any_signature st same mm true q E = true -> c_covariant st same mm (len G) (sub_len g) q E C = true ->
  (exists r, rows (mk_st s_nat true q 0) (d_ctx E [] rest) = Some r /\ len (arity r) = S (len G + (len E - sub_len g) + (len E - q) + (len E - q))) /\
  (exists r, rows (mk_st s_nat_beta true q 0) (d_ctx E [] rest) = Some r /\ len (arity r) = S (len G + (len E - sub_len g))).
Proof.
  intros fr sg cv. assert (q <= len E) as l by (unfold any_signature in sg; apply andb_true_iff in sg as [l _]; now apply Nat.leb_le).
  pose proof (framed_len _ _ _ _ _ _ _ fr l) as fl.
  unfold st_rows; cbn [s_kind s_first s_q s_i]; rewrite fr, sg, cv; cbn [andb Nat.eqb]; split; (eexists; split; [reflexivity|]);
    cbn [arity Structures.mk_row len]; rewrite instantiate_len; try rewrite ncx_len by lia; lia.
Qed.
Lemma map_framed_former q E rest G g prem C s : framed q E rest = Some (G, g, prem, C) -> any_signature st same mm true q E = true -> c_covariant st same mm (len G) (sub_len g) q E C = true ->
  sub_len s = S (len G + (len E - sub_len g) + (len E - q) + (len E - q)) ->
  mt (former (st (mk_st s_nat true q 0)) (d_ctx E [] rest) s) = former (st (mk_st s_nat true q 0)) (map_data m (d_ctx E [] rest)) (mS s).
Proof.
  intros fr sg cv l. pose proof (map_c_covariant _ _ _ _ _ cv) as cv'. rewrite <- (map_len m G), <- (map_sub_len m g) in cv'.
  destruct (proj1 (nat_rows_framed q (mC E) (map_data m rest) _ _ _ _ (map_framed _ _ _ _ _ _ _ fr) (map_any_signature _ _ sg) cv')) as [r [found lr]].
  apply (map_st _ (d_ctx E [] rest) _ r found). rewrite lr, !map_len, map_sub_len. exact l.
Qed.
Lemma nat_rows q E C : any_signature st same mm true q E = true -> c_covariant st same mm q q q E C = true ->
  (exists r, rows (mk_st s_nat true q 0) (nat_ix E C) = Some r /\ len (arity r) = S (len E + (len E - q) + (len E - q))) /\
  (exists r, rows (mk_st s_nat_beta true q 0) (nat_ix E C) = Some r /\ len (arity r) = S (len E)).
Proof.
  intros sg cv. assert (q <= len E) as l by (unfold any_signature in sg; apply andb_true_iff in sg as [l _]; now apply Nat.leb_le).
  assert (len (Brep.take q E) = q) as lt by (apply BrepNatural.take_len; exact l).
  destruct (nat_rows_framed q E (d_ty C d_nil) _ _ _ _ eq_refl sg ltac:(rewrite lt, ids_len; exact cv)) as [[r [a b]] [r' [a' b']]]. rewrite lt, ids_len in b, b'.
  split; [exists r|exists r']; (split; [assumption|lia]).
Qed.
(* A recognized source gives both rows used by open_action and
   open_action_beta at the prefix determined by that source. *)
Lemma fixed_base_pullback_action_rows q E t :
  any_signature st same mm true q E = true -> ctx_in E = true ->
  PullbackShape.fixed_base_pullback st same q E t = true ->
  let j := open_top q E t in
  (exists r, rows (mk_st s_nat true q 0) (open_index q E t) = Some r /\
    len (arity r) = S (j + (j - q) + (j - q))) /\
  (exists r, rows (mk_st s_nat_beta true q 0) (open_index q E t) = Some r /\
    len (arity r) = S j).
Proof.
  intros signature scoped recognized j.
  assert (qe : q <= len E).
  { unfold any_signature in signature. apply andb_true_iff in signature as [bound _].
    now apply Nat.leb_le. }
  assert (bounds : q <= j <= len E).
  { split; [apply open_top_ge|now apply (fixed_base_pullback_top q E t)]. }
  pose proof (any_signature_take q E j signature scoped bounds) as prefix.
  pose proof (fixed_base_pullback_motive_at_top q E t qe recognized) as motive.
  pose proof (nat_rows _ _ _ prefix motive) as found.
  unfold open_index. fold j. now rewrite (BrepNatural.take_len j E) in found by lia.
Qed.

Lemma map_nat_former q E C s : any_signature st same mm true q E = true -> c_covariant st same mm q q q E C = true -> sub_len s = S (len E + (len E - q) + (len E - q)) ->
  mt (former (st (mk_st s_nat true q 0)) (nat_ix E C) s) = former (st (mk_st s_nat true q 0)) (nat_ix (mC E) (mT C)) (mS s).
Proof.
  intros sg cv l. destruct (proj1 (nat_rows q (mC E) (mT C) (map_any_signature _ _ sg) (map_c_covariant _ _ _ _ _ cv))) as [r [found lr]].
  apply (map_st _ (nat_ix E C) _ r found). rewrite lr, map_len. exact l.
Qed.
Lemma map_nat_beta_former q E C s : any_signature st same mm true q E = true -> c_covariant st same mm q q q E C = true -> sub_len s = S (len E) ->
  mt (former (st (mk_st s_nat_beta true q 0)) (nat_ix E C) s) = former (st (mk_st s_nat_beta true q 0)) (nat_ix (mC E) (mT C)) (mS s).
Proof.
  intros sg cv l. destruct (proj2 (nat_rows q (mC E) (mT C) (map_any_signature _ _ sg) (map_c_covariant _ _ _ _ _ cv))) as [r [found lr]].
  apply (map_st _ (nat_ix E C) _ r found). rewrite lr, map_len. exact l.
Qed.

(* The guards at the head over the prefix before an entry *)
Lemma ctx_in_take n E : ctx_in E = true -> ctx_in (Brep.take n E) = true.
Proof. induction E as [|E IH B]; [reflexivity|]. cbn [Brep.take ctx_in]. intros h. parts. destruct (Nat.leb _ n); [cbn [ctx_in]; now rewrite H, H0|now apply IH]. Qed.
Definition entry_guard q E e A := any_signature st same mm true q E = true /\ ctx_in E = true /\ q <= e /\ lookup E e = Some A /\ A <> star.
Lemma head_parts q E e A : entry_guard q E e A ->
  any_signature st same mm true q (Brep.take e E) = true /\ covariant_entry st same mm true q (Brep.take e E) A = true /\ len (Brep.take e E) = e /\
  c_covariant st same mm q q q (Brep.take e E) (ctype st cell same mm q (Brep.take e E) (ids e) (tsub q e) (hv q e) (hv q e) A) = true.
Proof.
  intros [sg [sc [qe [l ns]]]]. pose proof (lookup_below _ _ _ l) as el. pose proof (lookup_in _ _ _ sc l) as ai.
  assert (covariant_entry st same mm true q E A = true) as cv.
  { unfold any_signature in sg. apply andb_true_iff in sg as [_ h]. rewrite forallb_forall in h.
    specialize (h e ltac:(apply in_seq; lia)). now rewrite l in h. }
  assert (len (Brep.take e E) = e) as le by (apply BrepNatural.take_len; lia).
  assert (covariant_entry st same mm true q (Brep.take e E) A = true) as cv' by now rewrite covariant_take.
  repeat split; [apply any_signature_take; auto; lia|exact cv'|exact le|].
  pose proof (ctype_covariant q (Brep.take e E) A eq_refl) as h. rewrite le in h. apply h; auto.
Qed.
(* The type of a morphism, the context of (nat) and 1_σ commute with the map *)
Lemma entry_covariant_at q E k B : any_signature st same mm true q E = true -> q <= k -> lookup E k = Some B -> covariant_entry st same mm true q E B = true.
Proof.
  intros sg qk l. pose proof (lookup_below _ _ _ l). unfold any_signature in sg. apply andb_true_iff in sg as [_ h].
  rewrite forallb_forall in h. specialize (h k ltac:(apply in_seq; lia)). now rewrite l in h.
Qed.
Lemma map_not_star q E B : covariant_entry st same mm true q E B = true -> B <> star -> mT B <> star.
Proof.
  intros cv ns. destruct (covariant_shape _ _ _ cv) as [sh [e _]]. pose proof (map_cshape_of _ _ e) as e'.
  intros h. rewrite h in e'. pose proof (cshape_ends _ _ e) as en. destruct sh; [now contradiction ns|..]; discriminate e'.
Qed.
Lemma lookup_map_star q E k B : any_signature st same mm true q E = true -> q <= k -> lookup E k = Some B ->
  lookup (mC E) k = Some (mT B) /\ (B = star <-> mT B = star).
Proof.
  intros sg qk l. split; [exact (map_lookup m E k B l)|]. split; [now intros ->|]. intros h.
  destruct (B) eqn:eB; [reflexivity| |]; subst B; exfalso; refine (map_not_star q E _ (entry_covariant_at _ _ _ _ sg qk l) _ h); discriminate.
Qed.

Lemma map_prefix_args q E src tgt hm hm' hc hc' e p : any_signature st same mm true q E = true ->
  (forall k, sort_at q E k = true -> mt (hm k) = hm' k) ->
  (forall k, q <= k < e -> lookup E k <> Some star -> mt (hc k) = hc' k) ->
  mS (prefix_args q E e src tgt hm hc p) = prefix_args q (mC E) e (mS src) (mS tgt) hm' hc' (mt p).
Proof.
  intros sg hm_map hc_map. unfold prefix_args. rewrite m_subx.
  rewrite (map_fold_sub _ (fun k => match lookup (mC E) k with Some star => hm' k | _ => hc' k end)).
  - rewrite (map_fold_sub _ (fun k => subst_tm (var k) (mS tgt))) by (intros; rewrite map_subst_tm; reflexivity).
    rewrite (map_fold_sub _ (fun k => subst_tm (var k) (mS src))) by (intros; rewrite map_subst_tm; reflexivity).
    now rewrite map_ids.
  - intros k ink. apply in_seq in ink. destruct (lookup E k) as [B|] eqn:l.
    + destruct (lookup_map_star q E k B sg ltac:(lia) l) as [-> iff]. destruct B eqn:eB.
      * rewrite (proj1 iff eq_refl). apply hm_map. unfold sort_at. rewrite l. now rewrite (proj2 (Nat.leb_le q k) ltac:(lia)).
      * destruct (mT _) eqn:mB; [discriminate (proj2 iff eq_refl)|..]; (apply hc_map; [lia|rewrite l; discriminate]).
      * destruct (mT _) eqn:mB; [discriminate (proj2 iff eq_refl)|..]; (apply hc_map; [lia|rewrite l; discriminate]).
    + rewrite lookup_map, l. cbn [option_map]. apply hc_map; [lia|]. rewrite l. discriminate.
Qed.

(* S(h) at an extended carrier: (nat) over the prefix up to its entry x, at C := S(A) ▸ S(B),
   whose guard holds *)
Lemma uses_more q j t : uses_from q t = false -> q <= j -> uses_from j t = false.
Proof. intros u l. apply in_not_uses, (proj1 (proj2 (in_more q j l))), not_uses_in, u. Qed.
Lemma subst_ext_head dir N P n X x s : subst_tm (ext_head st dir N P n X x) s =
  ext_head st dir (subst_tm N s) (subst_tm P s) (subst_tm n s) (subst_tm X s) (subst_tm x s).
Proof. reflexivity. Qed.
Lemma ext_covariant q E t k d : classify st same mm q E t = Some (p_ext k d) ->
  c_covariant st same mm q q q (Brep.take (S d) E) (arr star t (subst_tm t (tsub q (S d)))) = true.
Proof.
  intros c. destruct (classify_ext st same mm same_sound _ _ _ _ _ c) as (dir & N & P & n & -> & uN & uP & un & sk & kd & qd & l).
  pose proof (lookup_below _ _ _ l) as dl. assert (len (Brep.take (S d) E) = S d) as le by (apply BrepNatural.take_len; lia).
  assert (q <= k) as qk by (unfold sort_at in sk; apply andb_true_iff in sk as [qk _]; now apply Nat.leb_le).
  assert (forall t, uses_from q t = false -> subst_tm t (tsub q (S d)) = t) as fix_.
  { intros t' u. unfold tsub. apply subst_extend_ids, not_uses_in, u. }
  assert (forall j, q <= j < S d -> subst_tm (var (K := K) j) (tsub q (S d)) = var (S d + (j - q))) as mv.
  { intros j r. unfold tsub. cbn [subst_tm]. rewrite extend_sub_lookup_high; rewrite ids_len; [reflexivity|lia]. }
  unfold c_covariant. rewrite le. replace (q + (S d - q)) with (S d) by lia. cbn [bottom_of]. rewrite subst_ext_head, !fix_ by assumption. rewrite !mv by lia.
  rewrite uses_ext, !(uses_more q (S d)) by (assumption || lia). cbn [uses_from].
  rewrite (proj2 (Nat.leb_gt (S d) k) ltac:(lia)), (proj2 (Nat.leb_gt (S d) d) ltac:(lia)). cbn [orb negb andb].
  rewrite ext_args_head by exact same_refl. rewrite uN, uP, un. cbn [orb negb andb].
  unfold tau_carrier. rewrite le. replace (q + (S d - q)) with (S d) by lia. rewrite (proj2 (Nat.leb_le (S d) (S d + (k - q))) ltac:(lia)),
    (proj2 (Nat.ltb_lt (S d + (k - q)) (S d + (S d - q))) ltac:(lia)). cbn [andb].
  replace (S d + (k - q) - S d + q) with k by lia. unfold sort_at in sk |- *. rewrite lookup_take by lia. rewrite sk. now rewrite orb_true_r.
Qed.
(* At a former applied to carriers, (nat) at C := (S(A) ▸ S(B)) over its free-variable prefix *)
Lemma open_covariant q E t : classify st same mm q E t = Some p_open -> q <= len E ->
  c_covariant st same mm q q q (Brep.take (open_top q E t) E) (arr star t (subst_tm t (tsub q (open_top q E t)))) = true.
Proof.
  intros c qe. destruct (classify_open st same mm _ _ _ c) as [_ source].
  apply orb_true_iff in source as [oh|pullback]; [|now apply fixed_base_pullback_motive_at_top].
  set (j := open_top q E t). assert (qj : q <= j) by apply open_top_ge. assert (je : j <= len E) by (now apply (open_source_top_le st same mm)).
  assert (vj : forall k, In k (tm_vars t) -> k < j) by apply open_top_in.
  destruct (open_head_elim st same mm same_sound _ _ _ oh) as (f & i & E' & s & et & _ & _ & oa). rewrite et in oh, vj |- *. fold j.
  assert (le : len (Brep.take j E) = j) by (apply BrepNatural.take_len; lia).
  unfold c_covariant. rewrite le. replace (q + (j - q)) with j by lia. cbn [bottom_of].
  apply andb_true_iff. split.
  - apply negb_true_iff. rewrite (proj1 (proj2 (uses_vars j))). apply not_true_iff_false. intros u. apply existsb_exists in u as [k [ik uk]].
    specialize (vj k ik). apply Nat.leb_le in uk. lia.
  - apply orb_true_iff. right. apply orb_true_iff. left. cbn [subst_tm]. revert oh.
    apply (open_head_map st same mm _ _ _ _ (fun a => subst_tm a (tsub q j))); [apply sub_list_compose| |].
    + intros a fa. cbv beta in fa |- *. apply negb_true_iff in fa. apply not_uses_in in fa as ia. unfold tsub. rewrite (subst_extend_ids _ _ _ _ ia). now apply negb_true_iff.
    + intros a ia la. cbv beta.
      assert (la' : oleaf st same mm (fun x => carrier_leaf q E x && match x with var k => Nat.ltb k j | _ => false end) (fun a => negb (uses_from q a)) a = true).
      { rewrite <- la. apply oleaf_ext. intros k ka. cbn [carrier_leaf]. destruct (sort_at q E k) eqn:so; [|reflexivity]. cbn [andb].
        apply Nat.ltb_lt. apply vj. cbn [tm_vars]. exact (sub_list_vars _ _ _ ia ka). }
      revert la'. apply oleaf_subst; [|intros a0 fa; cbv beta in fa |- *; apply negb_true_iff in fa; apply not_uses_in in fa as ia0;
        unfold tsub; rewrite (subst_extend_ids _ _ _ _ ia0); now apply negb_true_iff].
      intros k lk. cbn [carrier_leaf] in lk. apply andb_true_iff in lk as [la0 kj]. apply Nat.ltb_lt in kj.
      assert (qk : q <= k) by (unfold sort_at in la0; apply andb_true_iff in la0 as [l _]; now apply Nat.leb_le).
      unfold tsub. cbn [subst_tm]. rewrite extend_sub_lookup_high; rewrite ids_len; [|lia]. unfold oleaf. cbn [oleaf_at].
      unfold tau_carrier. rewrite le. replace (q + (j - q)) with j by lia. rewrite !andb_true_iff. repeat split.
      * apply Nat.leb_le. lia.
      * apply Nat.ltb_lt. lia.
      * replace (j + (k - q) - j + q) with k by lia. unfold sort_at in la0 |- *. rewrite lookup_take by lia. exact la0.
Qed.
Lemma open_top_map q E t : classify st same mm q E t = Some p_open -> open_top q (mC E) (mt t) = open_top q E t.
Proof.
  intros c. destruct (classify_open st same mm _ _ _ c) as [_ source].
  apply orb_true_iff in source as [oh|pullback]; [|now apply fixed_base_pullback_top_map].
  assert (ol : oleaf st same mm (carrier_leaf q E) (fun a => negb (uses_from q a)) t = true).
  { destruct t as [|D A r|h ix r]; try discriminate. rewrite oleaf_former. exact oh. }
  apply Nat.le_antisymm; apply open_top_lub; intros k ik qk.
  - exact (proj1 (map_vars m to_coherence) t k ik).
  - apply (m_oleaf_vars _ _ (carrier_apart q E) t ol k ik).
    destruct (open_source_variables st same mm _ _ _ oh k ik) as [l|so]; [lia|exact so].
Qed.

(* Planar substitution into each carrier slot of a list source commutes with the map *)
Lemma map_nth0 l i : nth i (map mt l) (var 0) = mt (nth i l (var 0)).
Proof. rewrite <- m_var. apply map_nth. Qed.
Lemma map_psub_at i n cur sa Z f g : length cur = n -> i < n ->
  mt (psub_at mm i n cur sa Z f g) = psub_at mm i n (map mt cur) (map mt sa) (mt Z) (mt f) (mt g).
Proof.
  intros l il. unfold psub_at. rewrite (map_mm _ _ _ (eq_refl : Multimap.mm_rows mm (Multimap.mm_psub i 0 (n - S i)) d_nil = Some _)).
  - rewrite map_sb, !map_app, firstn_map, skipn_map. cbn [map]. now rewrite !map_nth0.
  - rewrite sb_len. cbn [arity Multimap.psub_arity len]. rewrite Multimap.stars_len. unfold Multimap.psub_objects.
    rewrite !length_app, length_firstn, length_skipn. cbn [length]. lia.
Qed.
Lemma map_lpre ps sa sb_ hs hs' Z g : (forall i, carries (nth i ps p_const) = true -> mt (hs i) = hs' i) -> length sb_ = length ps ->
  mt (lpre mm ps sa sb_ hs Z g) = lpre mm ps (map mt sa) (map mt sb_) hs' (mt Z) (mt g).
Proof.
  intros hmap l. unfold lpre. set (n := length ps) in *.
  assert (forall xs cur f, length cur = n -> (forall i, In i xs -> i < n) ->
    let r := fold_left (fun (cf : list (Tm K) * Tm K) i => let '(cur, f) := cf in
         if carries (nth i ps p_const) then (firstn i cur ++ [nth i sa (var 0)] ++ skipn (S i) cur, psub_at mm i n cur sa Z f (hs i))
         else (cur, f)) xs (cur, f) in
    (map mt (fst r), mt (snd r)) = fold_left (fun (cf : list (Tm K) * Tm K) i => let '(cur, f) := cf in
         if carries (nth i ps p_const) then (firstn i cur ++ [nth i (map mt sa) (var 0)] ++ skipn (S i) cur, psub_at mm i n cur (map mt sa) (mt Z) f (hs' i))
         else (cur, f)) xs (map mt cur, mt f)) as gen.
  { induction xs as [|i xs IH]; intros cur f lc below; [reflexivity|]. cbn [fold_left].
    destruct (carries (nth i ps p_const)) eqn:pi; [|apply IH; [exact lc|intros; apply below; now right]].
    rewrite <- (hmap _ pi), <- (map_psub_at _ _ _ _ _ _ _ lc (below i (or_introl eq_refl))).
    replace (firstn i (map mt cur) ++ [nth i (map mt sa) (var 0)] ++ skipn (S i) (map mt cur))
      with (map mt (firstn i cur ++ [nth i sa (var 0)] ++ skipn (S i) cur))
      by (rewrite !map_app, firstn_map, skipn_map; cbn [map]; now rewrite map_nth0).
    apply IH; [|intros; apply below; now right].
    pose proof (below i (or_introl eq_refl)). rewrite !length_app, length_firstn, length_skipn. cbn [length]. lia. }
  specialize (gen (seq 0 n) sb_ g l ltac:(intros i ii; apply in_seq in ii; lia)). cbn zeta in gen.
  rewrite <- gen. reflexivity.
Qed.

Lemma all_parts_sort q E ts ps i k : all_parts st same mm q E ts = Some ps -> nth i ps p_const = p_sort k -> sort_at q E k = true.
Proof.
  revert ps i. induction ts as [|t ts IH]; intros ps i h; cbn [all_parts] in h; [injection h as <-; now destruct i|].
  destruct (classify st same mm q E t) as [p|] eqn:c; [|discriminate]; destruct (all_parts st same mm q E ts) eqn:a; [|destruct p; discriminate].
  destruct p as [k'|k' d| |]; try discriminate; injection h as <-; (destruct i as [|i]; cbn [nth]; [|exact (IH _ _ eq_refl)]); try discriminate.
  intros [= <-]. exact (proj2 (classify_sort _ _ _ _ c)).
Qed.

(* The base of [llvl], at a list of n ≥ 2 slots, is fixed by the map, and so is the tower *)
Lemma map_lgen n vs : 2 <= n -> length vs = n -> mt (lgen mm n vs) = lgen mm n (map mt vs).
Proof.
  intros two l. unfold lgen. rewrite (map_mm _ _ _ (eq_refl : Multimap.mm_rows mm (Multimap.mm_list (n - 2)) d_nil = Some _)); [now rewrite map_sb|].
  cbn [arity]. rewrite Multimap.stars_len, sb_len. lia.
Qed.
Lemma tm_in_lgen n0 n vs : tm_in n0 (lgen mm n vs) = forallb (tm_in n0) vs.
Proof. unfold lgen. cbn [tm_in]. apply sb_in. Qed.
Lemma lslots_in n : ctx_in (cx (lslots (K := K) n)) = true.
Proof.
  apply cx_in. intros i A e. unfold lslots in e.
  destruct (Nat.lt_ge_cases i n) as [l1|g1]; [rewrite nth_error_app1 in e by (rewrite repeat_length; lia); apply nth_error_In, repeat_spec in e; now subst|].
  rewrite nth_error_app2 in e by (rewrite repeat_length; lia). rewrite repeat_length in e.
  destruct (Nat.lt_ge_cases (i - n) n) as [l2|g2]; [rewrite nth_error_app1 in e by (rewrite repeat_length; lia); apply nth_error_In, repeat_spec in e; now subst|].
  rewrite nth_error_app2 in e by (rewrite repeat_length; lia). rewrite repeat_length in e.
  destruct (Nat.lt_ge_cases (i - n - n) n) as [l3|g3].
  - rewrite nth_error_app1 in e by (rewrite length_map, length_seq; lia). rewrite nth_error_map, nth_error_seq in e.
    destruct (Nat.ltb_spec (i - n - n) n); [|lia]. cbn [option_map] in e. injection e as <-. unfold obs2. cbn [ty_in tm_in].
    repeat (apply andb_true_iff; split); try reflexivity; apply Nat.ltb_lt; lia.
  - rewrite nth_error_app2 in e by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq in e.
    destruct (i - n - n - n) as [|]; [|destruct n0]; cbn in e; try discriminate. now injection e as <-.
Qed.
Lemma lslots_fixed n : Forall (fun A => mT A = A) (lslots (K := K) n).
Proof.
  unfold lslots. repeat (apply Forall_app; split); try (apply Forall_forall; intros A hA; apply repeat_spec in hA; now subst).
  - apply Forall_forall. intros A hA. apply in_map_iff in hA as (i & <- & _). unfold obs2. now rewrite m_arr, m_star, !m_var.
  - repeat constructor.
Qed.
Lemma lslots_len n : length (lslots (K := K) n) = S (3 * n).
Proof. unfold lslots. rewrite !length_app, !repeat_length, length_map, length_seq. cbn [length]. lia. Qed.
Lemma lpre_in ps sa sb_ hs Z g n0 : length sa = length ps -> length sb_ = length ps -> forallb (tm_in n0) sa = true -> forallb (tm_in n0) sb_ = true ->
  tm_in n0 Z = true -> (forall i, carries (nth i ps p_const) = true -> tm_in n0 (hs i) = true) -> tm_in n0 g = true -> tm_in n0 (lpre mm ps sa sb_ hs Z g) = true.
Proof.
  intros la lb ia ib iZ ih ig. unfold lpre. set (n := length ps) in *.
  assert (forall xs cur f, length cur = n -> forallb (tm_in n0) cur = true -> tm_in n0 f = true -> (forall i, In i xs -> i < n) ->
    let r := fold_left (fun (cf : list (Tm K) * Tm K) i => let '(cur, f) := cf in
         if carries (nth i ps p_const) then (firstn i cur ++ [nth i sa (var 0)] ++ skipn (S i) cur, psub_at mm i n cur sa Z f (hs i))
         else (cur, f)) xs (cur, f) in tm_in n0 (snd r) = true) as gen.
  { induction xs as [|i xs IH]; intros cur f lc ic iff below; [exact iff|]. cbn [fold_left].
    pose proof (below i (or_introl eq_refl)) as il.
    assert (ina : tm_in n0 (nth i sa (var 0)) = true) by (rewrite forallb_forall in ia; apply ia, nth_In; lia).
    assert (inc : tm_in n0 (nth i cur (var 0)) = true) by (rewrite forallb_forall in ic; apply ic, nth_In; lia).
    assert (ifs : forallb (tm_in n0) (firstn i cur) = true /\ forallb (tm_in n0) (skipn (S i) cur) = true).
    { split; apply forallb_forall; intros x hx; apply (proj1 (forallb_forall _ _) ic);
        [rewrite <- (firstn_skipn i cur); apply in_or_app; now left|rewrite <- (firstn_skipn (S i) cur); apply in_or_app; now right]. }
    destruct (carries (nth i ps p_const)) eqn:pi; [|apply IH; auto; intros; apply below; now right].
    apply IH; [rewrite !length_app, length_firstn, length_skipn; cbn [length]; lia| | |intros; apply below; now right].
    - rewrite !forallb_app. cbn [forallb]. now rewrite (proj1 ifs), (proj2 ifs), ina.
    - unfold psub_at. cbn [tm_in]. rewrite sb_in, !forallb_app. cbn [forallb]. rewrite (proj1 ifs), (proj2 ifs), inc, ina, iZ, iff, (ih _ pi). reflexivity. }
  apply (gen (seq 0 n) sb_ g lb ib ig). intros i ii. apply in_seq in ii. lia.
Qed.
Section Lbase.
Context (ps : list part).
Hypothesis two : 2 <= length ps.
Local Notation n := (length ps).
Lemma lsrc_len : length (lsrc (K := K) ps) = n. Proof. unfold lsrc. now rewrite length_map, length_seq. Qed.
Lemma gparts_len : length (gparts ps) = n. Proof. unfold gparts. now rewrite length_map, length_seq. Qed.
Lemma lsrc_fixed : map mt (lsrc ps) = lsrc ps.
Proof. unfold lsrc. rewrite map_map. apply map_ext. intros i. now destruct (nth i ps p_const). Qed.
Lemma lsrc_in : forallb (tm_in (2 * n)) (lsrc (K := K) ps) = true.
Proof.
  apply forallb_forall. intros x hx. unfold lsrc in hx. apply in_map_iff in hx as (i & <- & hi). apply in_seq in hi.
  destruct (carries (nth i ps p_const)); apply Nat.ltb_lt; lia.
Qed.
Lemma gparts_carries i : carries (nth i (gparts ps) p_const) = true -> i < n.
Proof.
  unfold gparts. destruct (Nat.lt_ge_cases i n) as [l|g]; [easy|rewrite nth_overflow by (rewrite length_map, length_seq; lia); discriminate].
Qed.
Lemma fixed_llvl k :
  proper (fst (llvl cell mm ps k)) = true /\ mT (fst (llvl cell mm ps k)) = fst (llvl cell mm ps k) /\
  (forall t, mt (snd (llvl cell mm ps k) t) = snd (llvl cell mm ps k) (mt t)) /\
  ty_in (S (3 * n) + 2 * k) (fst (llvl cell mm ps k)) = true.
Proof.
  unfold llvl. rewrite <- (lslots_len n).
  assert (vl : length (map (@var K) (seq 0 n)) = n) by now rewrite length_map, length_seq.
  set (B0 := arr star (lgen mm n (map var (seq 0 n))) (var (3 * n))). set (R0 := arr star (lgen mm n (lsrc ps)) (var (3 * n))).
  set (W0 := fun t => lpre mm (gparts ps) (lsrc ps) (map var (seq 0 n)) (fun i => var (2 * n + i)) (var (3 * n)) t).
  assert (iB : ty_in (length (lslots (K := K) n)) B0 = true).
  { rewrite lslots_len. unfold B0. cbn [ty_in]. rewrite tm_in_lgen, vars_in by lia. cbn [andb]. apply Nat.ltb_lt. lia. }
  assert (mB : mT B0 = B0) by (unfold B0; rewrite m_arr, m_star, map_lgen, map_map by (exact two || exact vl); reflexivity).
  assert (mR : mT R0 = R0) by (unfold R0; rewrite m_arr, m_star, map_lgen, lsrc_fixed by (exact two || exact lsrc_len); reflexivity).
  assert (mW : forall t, mt (W0 t) = W0 (mt t)).
  { intros t. unfold W0. rewrite (map_lpre _ _ _ _ (fun i => var (2 * n + i))); [|intros; reflexivity|now rewrite gparts_len].
    rewrite lsrc_fixed, map_map. reflexivity. }
  assert (ls2 : forallb (tm_in (length (lslots (K := K) n))) (lsrc (K := K) ps) = true).
  { apply forallb_forall. intros x hx. rewrite lslots_len. apply (proj1 (proj2 (in_more (2 * n) (S (3 * n)) ltac:(lia)))).
    exact (proj1 (forallb_forall _ _) lsrc_in x hx). }
  assert (iR : ty_in (length (lslots (K := K) n)) R0 = true).
  { unfold R0. cbn [ty_in]. rewrite tm_in_lgen, ls2. rewrite lslots_len. cbn [andb]. apply Nat.ltb_lt. lia. }
  assert (iW : forall n0 t, length (lslots (K := K) n) <= n0 -> tm_in n0 t = true -> tm_in n0 (W0 t) = true).
  { intros n0 t le it. rewrite lslots_len in le. apply lpre_in; [rewrite lsrc_len, gparts_len; reflexivity|rewrite gparts_len; exact vl| | | | |exact it].
    + apply forallb_forall. intros x hx. apply (proj1 (proj2 (in_more (2 * n) n0 ltac:(lia)))). exact (proj1 (forallb_forall _ _) lsrc_in x hx).
    + apply vars_in. lia.
    + apply Nat.ltb_lt. lia.
    + intros i pi. pose proof (gparts_carries _ pi). apply Nat.ltb_lt. lia. }
  destruct (fixed_elvl (lslots (K := K) n) B0 R0 W0 (lslots_in n) (lslots_fixed n) iB mB eq_refl eq_refl mR mW iR iW k) as (pR & mR' & mW' & iR' & _).
  split; [exact pR|split; [exact mR'|split; [exact mW'|exact iR']]].
Qed.
Lemma map_linst (sa sb_ : list (Tm K)) hs hs' Z : (forall i, carries (nth i ps p_const) = true -> mt (hs i) = hs' i) ->
  map mt (linst ps sa sb_ hs Z) = linst ps (map mt sa) (map mt sb_) hs' (mt Z).
Proof.
  intros hmap. unfold linst. rewrite !map_app, !map_map. cbn [map]. f_equal; [|f_equal; [|f_equal]].
  - apply map_ext. intros i. destruct (carries (nth i ps p_const)); now rewrite map_nth0.
  - apply map_ext. intros i. now rewrite map_nth0.
  - apply map_ext. intros i. destruct (carries (nth i ps p_const)) eqn:pi; [now apply hmap|].
    rewrite map_nth0; change (unit_ star (nth i sa (var 0))) with (Structures.one (nth i sa (var 0))); now rewrite m_one.
Qed.
Lemma map_flat_pairs (uvs : list (Tm K * Tm K)) : map mt (flat_map (fun '(u, v) => [u; v]) uvs) = flat_map (fun '(u, v) => [u; v]) (map map_pair uvs).
Proof. induction uvs as [|[u v] uvs IH]; [reflexivity|]. cbn [flat_map map map_pair app]. now rewrite IH. Qed.
Lemma map_lwhisk sa sb_ hm hm' Z uvs c : (forall i, carries (nth i ps p_const) = true -> mt (hm i) = hm' i) ->
  mt (lwhisk cell mm ps sa sb_ hm Z uvs c) = lwhisk cell mm ps (map mt sa) (map mt sb_) hm' (mt Z) (map map_pair uvs) (mt c).
Proof.
  intros hmap. unfold lwhisk. rewrite map_subst_tm, (proj1 (proj2 (proj2 (fixed_llvl (length uvs))))), m_var, map_sb, length_map.
  f_equal. f_equal. rewrite !map_app, (map_linst _ _ _ hm'), map_flat_pairs by exact hmap. reflexivity.
Qed.
Lemma map_ltype sa sb_ hm hm' Z uvs : (forall i, carries (nth i ps p_const) = true -> mt (hm i) = hm' i) ->
  mT (ltype cell mm ps sa sb_ hm Z uvs) = ltype cell mm ps (map mt sa) (map mt sb_) hm' (mt Z) (map map_pair uvs).
Proof.
  intros hmap. unfold ltype. rewrite map_subst, (proj1 (proj2 (fixed_llvl (length uvs)))), map_sb, length_map.
  f_equal. rewrite map_app, (map_linst _ _ _ hm'), map_flat_pairs by exact hmap. reflexivity.
Qed.
End Lbase.
(* S(h) ; c and its type commute with the map *)
Section Whisk.
Context (q : nat) (E : Ctx K) (src tgt : Sub K) (hm hm' hc hc' : nat -> Tm K).
Hypothesis sg : any_signature st same mm true q E = true.
Hypothesis sc : ctx_in E = true.
Hypothesis hm_map : forall k, sort_at q E k = true -> mt (hm k) = hm' k.
Hypothesis hc_map : forall k, q <= k < len E -> lookup E k <> Some star -> mt (hc k) = hc' k.
Lemma map_shat t : classify st same mm q E t <> None ->
  shat st same mm q (mC E) (mS src) (mS tgt) hm' hc' (mt t) = option_map mt (shat st same mm q E src tgt hm hc t).
Proof.
  intros c. unfold shat. destruct (classify st same mm q E t) as [[k|k d| |]|] eqn:e; [| |now rewrite (map_classify _ _ _ _ e)| |easy];
    rewrite (map_classify _ _ _ _ e); cbn [option_map]; f_equal.
  - symmetry. apply hm_map. exact (proj2 (classify_sort _ _ _ _ e)).
  - destruct (classify_ext st same mm same_sound _ _ _ _ _ e) as (dir & N & P & n & et & _ & _ & _ & sk & kd & qd & l).
    pose proof (lookup_below _ _ _ l) as dl. unfold ext_index. symmetry.
    change (d_ctx (Brep.take (S d) E) [] (d_ty (arr star t (subst_tm t (tsub q (S d)))) d_nil))
      with (nat_ix (Brep.take (S d) E) (arr star t (subst_tm t (tsub q (S d))))).
    rewrite (map_nat_former q (Brep.take (S d) E)).
    + unfold nat_ix. rewrite map_take, m_arr, m_star, map_subst_tm, map_tsub.
      rewrite (map_prefix_args q E src tgt hm hm' hc hc') by (exact sg || exact hm_map || (intros; apply hc_map; [lia|assumption])).
      now rewrite m_one, map_subst_tm.
    + apply any_signature_take; auto; lia.
    + exact (ext_covariant _ _ _ _ _ e).
    + rewrite prefix_args_len by lia. rewrite BrepNatural.take_len by lia. lia.
  - assert (qe : q <= len E) by (unfold any_signature in sg; apply andb_true_iff in sg as [l _]; now apply Nat.leb_le).
    set (j := open_top q E t). assert (qj : q <= j) by apply open_top_ge.
    assert (je : j <= len E) by (now apply (open_source_top_le st same mm)).
    unfold open_action, open_index. rewrite (open_top_map _ _ _ e). fold j. symmetry.
    change (d_ctx (Brep.take j E) [] (d_ty (arr star t (subst_tm t (tsub q j))) d_nil))
      with (nat_ix (Brep.take j E) (arr star t (subst_tm t (tsub q j)))).
    rewrite (map_nat_former q (Brep.take j E)).
    + unfold nat_ix. rewrite map_take, m_arr, m_star, map_subst_tm, map_tsub.
      rewrite (map_prefix_args q E src tgt hm hm' hc hc') by (exact sg || exact hm_map || (intros; apply hc_map; [lia|assumption])).
      now rewrite m_one, map_subst_tm.
    + apply any_signature_take; auto.
    + exact (open_covariant _ _ _ e qe).
    + rewrite prefix_args_len by lia. rewrite BrepNatural.take_len by lia. lia.
Qed.
Lemma map_lmaps ts ps i : all_parts st same mm q E ts = Some ps -> carries (nth i ps p_const) = true ->
  mt (lmaps st same mm q E src tgt hm hc ts i) = lmaps st same mm q (mC E) (mS src) (mS tgt) hm' hc' (map mt ts) i.
Proof.
  intros a ci. destruct (Nat.lt_ge_cases i (length ps)) as [l|g]; [|rewrite nth_overflow in ci by exact g; discriminate].
  rewrite (all_parts_len _ _ _ _ a) in l.
  destruct (all_parts_in _ _ _ _ _ a (nth_In ts (var 0) l)) as (p & cp & _).
  unfold lmaps. rewrite map_nth0, map_shat by (rewrite cp; discriminate).
  destruct (shat st same mm q E src tgt hm hc (nth i ts (var 0))); cbn [option_map]; [reflexivity|apply m_var].
Qed.
Lemma upright_prefix (l1 l2 : list (bool * Tm K * Tm K)) : upright (dirs_of (l1 ++ l2)) = true -> upright (dirs_of l1) = true.
Proof.
  unfold dirs_of. rewrite map_app. induction l1 as [|[[x ?] ?] l1 IH]; [reflexivity|]. cbn [map app upright].
  destruct x; [exact IH|]. rewrite !forallb_app. now intros [-> _] %andb_true_iff.
Qed.
Lemma map_wtower Sa Sb hS Tb rest done R W W' : upright (dirs_of (done ++ rest)) = true -> (forall x, mt (W x) = W' (mt x)) ->
  mT (wtower cell Sa Sb hS Tb done rest R W) = wtower cell (mt Sa) (mt Sb) (option_map mt hS) (mt Tb) (map_levels done) (map_levels rest) (mT R) W'.
Proof.
  revert done R W W'. induction rest as [|[[d a] b] rest IH]; intros done R W W' up ww; [reflexivity|]. cbn [wtower].
  change (map_levels ((d, a, b) :: rest)) with ((d, mt a, mt b) :: map_levels rest). cbn [wtower].
  replace (map_levels done ++ [(d, mt a, mt b)]) with (map_levels (done ++ [(d, a, b)])) by (unfold map_levels; now rewrite map_app).
  rewrite (IH _ _ _ (wat cell (mt Sa) (mt Sb) (option_map mt hS) (mt Tb) (map_levels (done ++ [(d, a, b)])))).
  - rewrite m_rel, !ww. reflexivity.
  - now rewrite <- app_assoc.
  - intros x. unfold wat. destruct hS as [h|]; [|reflexivity]. cbn [option_map].
    rewrite map_whiskN by first [apply (upright_prefix _ rest); now rewrite <- app_assoc|unfold ends_of, dirs_of; now rewrite !length_map].
    rewrite map_levels_dirs. f_equal. unfold ends_of, map_levels. rewrite !map_map. apply map_ext. now intros [[? ?] ?].
Qed.
Lemma map_whisk A c : covariant_entry st same mm true q E A = true ->
  mt (whisk st cell same mm q E src tgt hm hc A c) = whisk st cell same mm q (mC E) (mS src) (mS tgt) hm' hc' (mT A) (mt c).
Proof.
  intros cv. destruct (covariant_shape _ _ _ cv) as [sh [e parts]]. unfold whisk. rewrite e, (map_cshape_of _ _ e).
  pose proof e as up. destruct sh as [|Sr Tg|ds Sr Tg]; cbn [map_cshape]; [reflexivity|..]; destruct parts as [cS [cT _]].
  - destruct (classify st same mm q E Sr) as [p1|] eqn:c1.
    + rewrite (map_classify _ _ _ _ c1), map_pre, !map_subst_tm, map_shat by (rewrite c1; discriminate). reflexivity.
    + destruct cS as [cS|cS]; [easy|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [clear cS|easy].
      rewrite (map_classify_none _ _ _ _ lp c1), (map_list_parts _ _ _ _ lp).
      unfold list_parts in lp. destruct (list_args same mm Sr) as [ts|] eqn:la; [|discriminate].
      rewrite (proj1 (map_list_args _ _ la)). rewrite (map_lpre _ _ _ _ (lmaps st same mm q (mC E) (mS src) (mS tgt) hm' hc' (map mt ts))).
      * rewrite !map_map, map_subst_tm. f_equal; apply map_ext; intros; now rewrite map_subst_tm.
      * intros i pi. exact (map_lmaps _ _ _ lp pi).
      * rewrite length_map. symmetry. exact (all_parts_len _ _ _ _ lp).
  - assert (ends : map map_pair (ends_of (at_tgt tgt ds)) = ends_of (at_tgt (mS tgt) (map_levels ds))).
    { unfold ends_of, at_tgt, map_levels. rewrite !map_map. apply map_ext. intros [[d a] b]. cbn. now rewrite !map_subst_tm. }
    destruct (classify st same mm q E Sr) as [p1|] eqn:c1.
    + rewrite (map_classify _ _ _ _ c1), (map_shat Sr) by (rewrite c1; discriminate).
      apply cshape_upright in up. destruct (shat st same mm q E src tgt hm hc Sr); cbn [option_map]; [|reflexivity].
      rewrite map_whiskN by (exact up || (unfold ends_of, dirs_of, at_tgt; now rewrite !length_map)). rewrite map_levels_dirs, !map_subst_tm.
      f_equal. exact ends.
    + destruct cS as [cS|[cS _]]; [easy|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [clear cS|easy].
      rewrite (map_classify_none _ _ _ _ lp c1), (map_list_parts _ _ _ _ lp).
      assert (lps := lp). unfold list_parts in lps. destruct (list_args same mm Sr) as [ts|] eqn:la; [|discriminate].
      rewrite (proj1 (map_list_args _ _ la)).
      assert (two : 2 <= length ps) by (rewrite (all_parts_len _ _ _ _ lps); destruct (list_args_form _ _ la) as (s0 & _ & l2 & ->); now rewrite length_sub_list).
      rewrite (map_lwhisk ps two _ _ _ (lmaps st same mm q (mC E) (mS src) (mS tgt) hm' hc' (map mt ts))) by (intros i pi; exact (map_lmaps _ _ _ lps pi)).
      rewrite ends, !map_map, map_subst_tm. f_equal; apply map_ext; intros; now rewrite map_subst_tm.
Qed.
Lemma map_ctype A : covariant_entry st same mm true q E A = true ->
  mT (ctype st cell same mm q E src tgt hm hc A) = ctype st cell same mm q (mC E) (mS src) (mS tgt) hm' hc' (mT A).
Proof.
  intros cv. destruct (covariant_shape _ _ _ cv) as [sh [e parts]]. unfold ctype. rewrite e, (map_cshape_of _ _ e).
  pose proof e as up. destruct sh as [|Sr Tg|ds Sr Tg]; cbn [map_cshape]; [reflexivity|..]; destruct parts as [cS [cT _]].
  - rewrite m_arr, m_star, !map_subst_tm. reflexivity.
  - destruct (classify st same mm q E Sr) as [p1|] eqn:c1.
    + rewrite (map_classify _ _ _ _ c1). assert (cS' : classify st same mm q E Sr <> None) by (rewrite c1; discriminate).
      apply cshape_upright in up. cbv zeta. rewrite (map_wtower _ _ _ _ _ [] _ _ (pre (mt (subst_tm Sr src)) (mt (subst_tm Sr tgt)) (option_map mt (shat st same mm q E src tgt hm hc Sr)) (mt (subst_tm Tg tgt)))).
      * rewrite m_arr, m_star, !map_subst_tm, (map_shat Sr cS'). f_equal. unfold map_levels, at_tgt. rewrite !map_map. apply map_ext. intros [[d a] b]. now rewrite !map_subst_tm.
      * cbn [app]. unfold at_tgt, dirs_of in *. rewrite map_map. rewrite <- up. f_equal. apply map_ext. now intros [[? ?] ?].
      * intros. apply map_pre.
    + destruct cS as [cS|[cS _]]; [easy|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [clear cS|easy].
      rewrite (map_classify_none _ _ _ _ lp c1), (map_list_parts _ _ _ _ lp).
      assert (lps := lp). unfold list_parts in lps. destruct (list_args same mm Sr) as [ts|] eqn:la; [|discriminate].
      rewrite (proj1 (map_list_args _ _ la)). cbv zeta.
      assert (two : 2 <= length ps) by (rewrite (all_parts_len _ _ _ _ lps); destruct (list_args_form _ _ la) as (s0 & _ & l2 & ->); now rewrite length_sub_list).
      rewrite (map_ltype ps two _ _ _ (lmaps st same mm q (mC E) (mS src) (mS tgt) hm' hc' (map mt ts))) by (intros i pi; exact (map_lmaps _ _ _ lps pi)).
      rewrite !map_map, map_subst_tm. f_equal; try (apply map_ext; intros; now rewrite map_subst_tm).
      unfold ends_of, at_tgt, map_levels. rewrite !map_map. apply map_ext. intros [[d a] b]. cbn. now rewrite !map_subst_tm.
Qed.
End Whisk.

Lemma map_nat_head q E e A : any_signature st same mm true q (Brep.take e E) = true -> ctx_in E = true ->
  covariant_entry st same mm true q (Brep.take e E) A = true ->
  map_data m (nat_head st cell same mm q E e A) = nat_head st cell same mm q (mC E) e (mT A).
Proof.
  intros sg sc cv. unfold nat_head. rewrite m_dctx.
  rewrite (map_ctype q (Brep.take e E) (ids e) (tsub q e) (hv q e) (hv q e) (hv q e) (hv q e)); [|exact sg|now apply ctx_in_take|intros; reflexivity|intros; reflexivity|exact cv].
  now rewrite map_take, map_ids, map_tsub.
Qed.
Lemma map_head_former q E e A s : entry_guard q E e A -> sub_len s = S (e + (e - q) + (e - q)) ->
  mt (former (st (mk_st s_nat true q 0)) (nat_head st cell same mm q E e A) s) = former (st (mk_st s_nat true q 0)) (nat_head st cell same mm q (mC E) e (mT A)) (mS s).
Proof.
  intros g l. destruct (head_parts _ _ _ _ g) as [sg [cv [le cc]]]. rewrite <- (map_nat_head _ _ _ _ sg (proj1 (proj2 g)) cv).
  apply (map_nat_former q (Brep.take e E) _ s sg cc). now rewrite le.
Qed.
Lemma map_head_beta_former q E e A s : entry_guard q E e A -> sub_len s = S e ->
  mt (former (st (mk_st s_nat_beta true q 0)) (nat_head st cell same mm q E e A) s) = former (st (mk_st s_nat_beta true q 0)) (nat_head st cell same mm q (mC E) e (mT A)) (mS s).
Proof.
  intros g l. destruct (head_parts _ _ _ _ g) as [sg [cv [le cc]]]. rewrite <- (map_nat_head _ _ _ _ sg (proj1 (proj2 g)) cv).
  apply (map_nat_beta_former q (Brep.take e E) _ s sg cc). now rewrite le.
Qed.

(* 1_σ, by recursion on the fuel *)
Lemma map_one_f f q E k : any_signature st same mm true q E = true -> ctx_in E = true -> q <= k ->
  mt (one_f st cell same mm f q E k) = one_f st cell same mm f q (mC E) k.
Proof.
  revert k. induction f as [|f IH]; intros k sg sc qk; cbn [one_f]; [reflexivity|].
  destruct (lookup E k) as [B|] eqn:l; [|now rewrite lookup_map, l].
  destruct (lookup_map_star q E k B sg qk l) as [-> iff]. destruct B eqn:eB; [rewrite m_star, m_one; reflexivity|..];
  (destruct (mT _) eqn:mB; [discriminate (proj2 iff eq_refl)|..]; rewrite <- mB, <- eB;
   (rewrite (map_head_beta_former q E k B); [|subst B; repeat split; auto; discriminate|cbn [sub_len]; now rewrite ids_len]);
   (rewrite m_subx, map_ids, (map_whisk q E (ids k) (ids k) (fun n => Structures.one (var n)) (fun n => Structures.one (var n))
      (one_f st cell same mm f q E) (one_f st cell same mm f q (mC E))), map_ids;
     [reflexivity|exact sg|exact sc|intros; apply m_one|intros j r _; apply IH; auto; lia|subst B; exact (entry_covariant_at _ _ _ _ sg qk l)])).
Qed.
Lemma map_one_at q E k : any_signature st same mm true q E = true -> ctx_in E = true -> q <= k -> mt (one_at st cell same mm q E k) = one_at st cell same mm q (mC E) k.
Proof. intros. unfold one_at. now apply map_one_f. Qed.

Section Morphism.
Context (q : nat) (E : Ctx K) (src tgt : Sub K) (hm hm' hc hc' : nat -> Tm K).
Hypothesis sg : any_signature st same mm true q E = true.
Hypothesis sc : ctx_in E = true.
Hypothesis hm_map : forall k, sort_at q E k = true -> mt (hm k) = hm' k.
Lemma map_comp_ty e A : entry_guard q E e A -> (forall k, q <= k < len E -> lookup E k <> Some star -> mt (hc k) = hc' k) ->
  mT (comp_ty st cell same mm q E e A src tgt hm hc) = comp_ty st cell same mm q (mC E) e (mT A) (mS src) (mS tgt) hm' hc'.
Proof.
  intros g hc_map. pose proof g as [_ [_ [qe [l ns]]]]. assert (covariant_entry st same mm true q E A = true) as cv by exact (entry_covariant_at _ _ _ _ sg qe l).
  unfold comp_ty. rewrite m_eqv, (map_ctype q E src tgt hm hm' hc hc' sg sc hm_map hc_map A cv), (map_head_former q E e A _ g) by (apply prefix_args_len; exact qe).
  rewrite (map_prefix_args q E src tgt hm hm' hc hc') by (exact sg || exact hm_map || (intros; apply hc_map; [pose proof (lookup_below _ _ _ l); lia|assumption])).
  rewrite (map_whisk q E src src (fun k => Structures.one (subst_tm (var k) src)) (fun k => Structures.one (subst_tm (var k) (mS src)))
    (fun k => subst_tm (one_at st cell same mm q E k) src) (fun k => subst_tm (one_at st cell same mm q (mC E) k) (mS src)));
    [|exact sg|exact sc|intros; now rewrite m_one, map_subst_tm|intros k r _; rewrite map_subst_tm, map_one_at by (auto; lia); reflexivity|exact cv].
  rewrite (map_whisk q E src tgt hm hm' hc hc' sg sc hm_map hc_map A _ cv), !map_subst_tm. reflexivity.
Qed.
End Morphism.

Lemma map_mor_ty q E j k : any_signature st same mm true q E = true -> ctx_in E = true -> len E = j -> q <= k ->
  mT (mor_ty st cell same mm q E j k) = mor_ty st cell same mm q (mC E) j k.
Proof.
  intros sg sc le qk. unfold mor_ty. destruct (lookup E k) as [B|] eqn:l; [|now rewrite lookup_map, l].
  destruct (lookup_map_star q E k B sg qk l) as [-> iff]. destruct B eqn:eB; [rewrite m_star, m_arr; reflexivity|..];
  (destruct (mT _) eqn:mB; [discriminate (proj2 iff eq_refl)|..]; rewrite <- mB, <- eB;
   (rewrite (map_comp_ty q E (ids j) (tsub q j) (hv q j) (hv q j) (hv q j) (hv q j)); [now rewrite map_ids, map_tsub|exact sg|exact sc|now intros|
     subst B; repeat split; auto; discriminate|now intros])).
Qed.
Lemma map_ncx q E j : any_signature st same mm true q E = true -> ctx_in E = true -> q <= j <= len E -> mC (ncx st cell same mm q E j) = ncx st cell same mm q (mC E) j.
Proof.
  intros sg sc r. unfold ncx. rewrite (map_fold_ctx _ (fun k => mor_ty st cell same mm q (Brep.take j (mC E)) j k)).
  - now rewrite map_instantiate, map_take, map_ids.
  - intros k ink. apply in_seq in ink. rewrite <- map_take. apply map_mor_ty; [apply any_signature_take; auto|apply ctx_in_take; exact sc|apply BrepNatural.take_len; lia|lia].
Qed.
Lemma map_one_sub q E j : any_signature st same mm true q E = true -> ctx_in E = true -> mS (one_sub st cell same mm q E j) = one_sub st cell same mm q (mC E) j.
Proof.
  intros sg sc. unfold one_sub. rewrite (map_fold_sub _ (one_at st cell same mm q (mC E))), (map_fold_sub _ var), map_ids; [reflexivity|intros; reflexivity|].
  intros k ink. apply in_seq in ink. apply map_one_at; auto. lia.
Qed.

Lemma map_prod_sig : mC (prod_sig (K := K)) = prod_sig.
Proof. apply (proj1 (proj2 (proj2 (deep_fixed m kept to_coherence)))). reflexivity. Qed.
Lemma map_prod_source q E t : classify st same mm q E t = Some p_open -> prod_source st same q E t = true -> prod_source st same q (mC E) (mt t) = true.
Proof.
  intros c ps. pose proof (classify_prod_open st same mm same_sound _ _ _ c ps) as oh.
  destruct (open_head_elim st same mm same_sound _ _ _ oh) as (f & i & E' & s & -> & ns & se & oa).
  rewrite (map_open_former f i E' s ns se). unfold prod_source in ps |- *. rewrite !andb_true_iff in ps |- *. destruct ps as [[[hs es] n1] fl].
  apply (proj1 (proj2 (proj2 (eqb_sound K same same_sound)))) in es as ->. rewrite map_prod_sig.
  assert (each : forall a, In a (sub_list s) -> carrier_leaf q (mC E) (mt a) = carrier_leaf q E a /\
    (carrier_leaf q (mC E) (mt a) || negb (uses_from q (mt a))) = true).
  { intros a ia. rewrite forallb_forall in fl. specialize (fl a ia). apply orb_true_iff in fl as [la|fa].
    - destruct a as [k| |]; try discriminate. cbn [carrier_leaf] in la |- *. rewrite m_var. cbn [carrier_leaf]. now rewrite la, (map_sort_at m _ _ _ la).
    - apply negb_true_iff in fa. rewrite !carrier_leaf_fixed by (exact fa || now apply (map_uses m to_coherence)). cbn [orb].
      split; [reflexivity|]. apply negb_true_iff. now apply (map_uses m to_coherence). }
  split; [split; [split; [exact hs|apply (proj1 (proj2 (proj2 (eqb_refl K same same_refl))))]|]|].
  - rewrite map_sub_list, (filter_leaf_map q E (mC E)); [exact n1|]. intros a ia. exact (proj1 (each a ia)).
  - rewrite map_sub_list, forallb_forall. intros b ib. apply in_map_iff in ib as (a & <- & ia). exact (proj2 (each a ia)).
Qed.
(* The signature that the rows read *)
Lemma map_ends_ok first q E Sr Tg : ends_ok st same mm first q E Sr Tg = true -> ends_ok st same mm first q (mC E) (mt Sr) (mt Tg) = true.
Proof.
  unfold ends_ok. destruct (classify st same mm q E Sr) as [p1|] eqn:c1; [|discriminate].
  destruct (classify st same mm q E Tg) as [p2|] eqn:c2; [|destruct p1; discriminate]. rewrite (map_classify _ _ _ _ c1), (map_classify _ _ _ _ c2).
  destruct p2; try discriminate; destruct first, p1; auto; cbn [negb andb]; intros h; now apply map_prod_source.
Qed.
Lemma map_entry_ok first q E A : Structures.entry_ok st same mm first q E A = true -> Structures.entry_ok st same mm first q (mC E) (mT A) = true.
Proof.
  unfold Structures.entry_ok. destruct (cshape_of A) as [sh|] eqn:e; [|discriminate]. rewrite (map_cshape_of _ _ e).
  assert (mo : forall Sr Tg, op_ends_ok st same mm first q E Sr Tg = true -> op_ends_ok st same mm first q (mC E) (mt Sr) (mt Tg) = true).
  { intros Sr Tg. unfold op_ends_ok. destruct (classify st same mm q E Sr) as [p1|] eqn:c1.
    - rewrite (map_classify _ _ _ _ c1). apply map_ends_ok.
    - destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|discriminate]. rewrite (map_classify_none _ _ _ _ lp c1), (map_list_parts _ _ _ _ lp).
      destruct (classify st same mm q E Tg) as [p2|] eqn:c2; [|discriminate]. now rewrite (map_classify _ _ _ _ c2). }
  destruct sh; cbn [map_cshape]; [reflexivity|now apply mo|].
  rewrite !andb_true_iff. intros [h1 h2]. split; [now apply map_cell_source_ok|now apply mo].
Qed.
Lemma map_signature first q E : signature st same mm first q E = true -> signature st same mm first q (mC E) = true.
Proof.
  unfold signature. rewrite map_len, !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). rewrite lookup_map. destruct (lookup E j); [|discriminate]. now apply map_entry_ok.
Qed.
Lemma signature_any first q E : signature st same mm first q E = true -> any_signature st same mm true q E = true.
Proof.
  unfold signature, any_signature. rewrite !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). destruct (lookup E j) as [A|]; [|discriminate]. revert h.
  unfold Structures.entry_ok, covariant_entry, op_ends_ok, op_covariant_ends, ends_ok, covariant_ends.
  destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; try easy; [|intros h; apply andb_true_iff in h as [h0 h]; rewrite h0; cbn [andb]; revert h]; destruct (classify st same mm q E Sr) as [[]|], (classify st same mm q E Tg) as [[]|]; destruct first; try easy; destruct (list_parts st same mm q E Sr); rewrite ?andb_false_r; easy.
Qed.
Lemma any_len q E : any_signature st same mm true q E = true -> q <= len E.
Proof. unfold any_signature. rewrite andb_true_iff. intros [l _]. now apply Nat.leb_le. Qed.
Lemma map_base_ok q E (t : Sub K) : base_ok q E t = true -> base_ok q (mC E) (mS t) = true.
Proof.
  unfold base_ok. rewrite map_len, map_sub_len, !andb_true_iff, !forallb_forall. intros [l [h1 h2]]. split; [exact l|split].
  - intros j inj. specialize (h1 j inj). rewrite <- map_at. destruct (sub_lookup t j); try discriminate. exact h1.
  - intros j inj. specialize (h2 j inj). rewrite <- map_at. apply negb_true_iff in h2. apply negb_true_iff. now apply (map_uses m to_coherence).
Qed.
Lemma take_fold (f : nat -> Ty K) l E0 : Brep.take (len E0) (fold_left (fun G j => extend G (f j)) l E0) = E0.
Proof.
  enough (forall G, Brep.take (len E0) G = E0 -> len E0 <= len G -> Brep.take (len E0) (fold_left (fun G j => extend G (f j)) l G) = E0)
    by (apply H; [apply take_all|]; lia).
  induction l as [|j l IH]; intros G h1 h2; [exact h1|]. cbn [fold_left]. apply IH; cbn [len]; [|lia].
  cbn [Brep.take]. destruct (Nat.leb_spec (len (extend G (f j))) (len E0)); [cbn in *; lia|exact h1].
Qed.
Lemma map_based q E (t : Sub K) : any_signature st same mm true q E = true -> ctx_in E = true -> mC (based st cell same mm q E t) = based st cell same mm q (mC E) (mS t).
Proof.
  intros sg sc. unfold based. rewrite map_len, (map_fold_ctx _ (bang_entry st cell same mm q (mC E) (mS t))); [reflexivity|].
  intros j inj. apply in_seq in inj. unfold bang_entry. destruct (lookup E j) as [B|] eqn:l; [|now rewrite lookup_map, l].
  destruct (lookup_map_star q E j B sg ltac:(lia) l) as [-> iff]. destruct B eqn:eB; [rewrite m_arr, m_star, map_at; reflexivity|..];
  (destruct (mT _) eqn:mB; [discriminate (proj2 iff eq_refl)|..]; rewrite <- mB, <- eB;
   (rewrite (map_comp_ty q E (ids (len E)) t (bang q E) (bang q E) (bang q E) (bang q E)); [unfold bang; now rewrite map_ids, map_len|exact sg|exact sc|now intros|
     subst B; repeat split; auto; try lia; discriminate|now intros])).
Qed.
Lemma map_app_ctx G D : mC (app_ctx G D) = app_ctx (mC G) (mC D).
Proof.
  induction D as [|D IH A]; [reflexivity|].
  cbn [app_ctx]. now rewrite !m_ext, IH.
Qed.

Lemma take_app_ctx_prefix (G D : Ctx K) : Brep.take (len G) (app_ctx G D) = G.
Proof.
  assert (long : forall H, Brep.take (len G) H = G -> len G <= len H ->
    Brep.take (len G) (app_ctx H D) = G).
  { induction D as [|D IH A]; intros H take below; [exact take|].
    assert (len G <= len (app_ctx H D)) by (rewrite len_app; lia).
    cbn [app_ctx Brep.take].
    destruct (Nat.leb_spec (len (extend (app_ctx H D) A)) (len G)); [cbn [len] in *; lia|].
    now apply IH. }
  apply long; [apply take_all; reflexivity|reflexivity].
Qed.

Lemma map_post_eq S0 X f g e P p :
  mt (post_eq cell S0 X f g e P p) = post_eq cell (mt S0) (mt X) (mt f) (mt g) (mt e) (mt P) (mt p).
Proof.
  assert (exists ix r,
    (forall s, coh_ cell post_eq_ctx post_eq_ty s = former (cell plain_name) ix s) /\
    coh_rows cell same plain_name ix = Some r /\
    deep_index cell same plain_name ix = true /\ arity r = post_eq_ctx /\
    map_data m ix = ix) as (ix & r & head & row & deep & size & fixed).
  { eexists _, _. split; [intros; reflexivity|].
    repeat split; try reflexivity.
    lazymatch goal with
    | |- map_data m ?ix = _ =>
        let literal := eval vm_compute in ix in
        lazymatch literal with
        | d_ctx ?D [] (d_ty ?A (d_ctx ?G [] (d_ty ?B (d_sub ?s d_nil)))) =>
            change (Contract.index (mC D) (mT A) (mC G) (mT B) (mS s) = literal)
        end
    end.
    repeat first [rewrite m_ext | rewrite m_arr | rewrite m_eqv | rewrite m_coh |
      rewrite m_subx | rewrite m_var | rewrite m_star].
    reflexivity. }
  assert (rows : coh_rows_with cell same extra accept plain_name ix = Some r).
  { rewrite <- rowsT. apply globular; now rewrite same_T. }
  unfold post_eq. rewrite !head.
  rewrite (ContractNatural.map_row_former cell same accept extra m cell_image plain_name ix _ r).
  - now rewrite fixed, map_sb.
  - now rewrite fixed.
  - now rewrite size.
Qed.

Lemma map_projected_entry q E (t : Sub K) j A B u :
  projected_entry cell q E t j A = Some (B, u) ->
  projected_entry cell q (mC E) (mS t) j (mT A) = Some (mT B, mt u).
Proof.
  destruct A as [|A Sr Tg gap|A f g]; [discriminate| |].
  - destruct A, Tg as [k| |], gap; try discriminate.
    cbn [projected_entry]. destruct (sort_at q E k) eqn:sort; [|discriminate].
    intros [= <- <-].
    rewrite m_arr, m_star, m_var. cbn [projected_entry].
    rewrite (map_sort_at m _ _ _ sort), m_arr, m_star, mcomp, !m_var, map_at.
    unfold bang. now rewrite map_len.
  - destruct A as [|A Sr Tg gap|A l r]; [discriminate| |discriminate].
    destruct A, Tg as [k| |], gap; try discriminate.
    cbn [projected_entry]. destruct (sort_at q E k) eqn:sort; [|discriminate].
    intros [= <- <-].
    rewrite m_eqv, m_arr, m_star, m_var. cbn [projected_entry].
    rewrite (map_sort_at m _ _ _ sort), m_eqv, m_arr, m_star, !mcomp, map_post_eq, !m_var, map_at.
    unfold bang. now rewrite map_len.
Qed.

Lemma map_based_comparison q E (t : Sub K) F j A :
  based_comparison cell same q E t F j A = true ->
  based_comparison cell same q (mC E) (mS t) (mC F) j (mT A) = true.
Proof.
  destruct A as [|A u v g|B u w]; try discriminate. destruct j as [|i]; [discriminate|].
  cbn [based_comparison]. rewrite m_eqv. cbn [based_comparison].
  rewrite lookup_map. destruct (lookup F i) as [C|] eqn:entry; [|rewrite !andb_false_r; discriminate].
  destruct (projected_entry cell q E t i C) as [[B' u']|] eqn:projected;
    [|rewrite andb_false_r; discriminate].
  cbn [option_map]. rewrite (map_projected_entry _ _ _ _ _ _ _ projected).
  rewrite !andb_true_iff. intros [scope [ty tm]].
  apply (proj1 (eqb_sound K same same_sound)) in ty as ->.
  apply (proj1 (proj2 (eqb_sound K same same_sound))) in tm as ->.
  rewrite (proj1 (eqb_refl K same same_refl)), (proj1 (proj2 (eqb_refl K same same_refl))).
  repeat split.
  apply vars_below, Forall_forall. apply (proj1 (proj2 vars_below)) in scope.
  rewrite Forall_forall in scope. intros k ik. apply scope. exact (proj1 (map_vars m to_coherence) _ _ ik).
Qed.

Lemma map_first_suffix q E (t : Sub K) D :
  any_signature st same mm true q E = true -> ctx_in E = true ->
  first_suffix st cell same mm q E t D = true ->
  first_suffix st cell same mm q (mC E) (mS t) (mC D) = true.
Proof.
  intros sg sc. unfold first_suffix.
  rewrite <- (map_based _ _ _ sg sc), !map_len, <- map_app_ctx, !forallb_forall.
  intros h j jD. specialize (h j jD). rewrite lookup_map.
  destruct (lookup (app_ctx (based st cell same mm q E t) D) j) as [A|] eqn:found; [|discriminate].
  cbn [option_map]. apply orb_true_iff in h as [ordinary|comparison]; apply orb_true_iff.
  - left. now apply map_entry_ok.
  - right. apply andb_true_iff in comparison as [after recognized].
    rewrite after. cbn [andb]. now apply map_based_comparison.
Qed.

Lemma based_signature_parts first q E0 (t : Sub K) D E :
  based_signature st cell same mm first q E0 t D = Some E -> ctx_in E = true ->
  any_signature st same mm true q E = true /\
  based_signature st cell same mm first q (mC E0) (mS t) (mC D) = Some (mC E).
Proof.
  intros h sc. unfold based_signature in h |- *.
  set (G := based st cell same mm q E0 t) in *.
  destruct (first && (Nat.leb q (len E0) && base_ok q E0 t && any_signature st same mm false q (app_ctx G D) && first_suffix st cell same mm q E0 t D)) eqn:guard;
    [injection h as <-|discriminate].
  rewrite !andb_true_iff in guard. destruct guard as [f [[[bound bo] sgf] suffix]].
  pose proof (any_ext_true _ _ sgf) as sg. split; [exact sg|].
  pose proof (proj1 (Nat.leb_le _ _) bound) as qE0.
  assert (extends : len E0 <= len G) by (unfold G, based; rewrite fold_ctx_len; lia).
  assert (any_signature st same mm true q G = true /\ ctx_in G = true) as [sgG scG].
  { pose proof (take_app_ctx_prefix G D) as prefix.
    rewrite <- prefix.
    split; [apply any_signature_take; [exact sg|exact sc|rewrite len_app; lia]|now apply ctx_in_take]. }
  assert (any_signature st same mm true q E0 = true /\ ctx_in E0 = true) as [sg0 sc0].
  { pose proof (take_fold (bang_entry st cell same mm q E0 t) (seq q (len E0 - q)) E0) as tk.
    fold G in tk.
    rewrite <- tk. split; [apply any_signature_take; auto; lia|now apply ctx_in_take]. }
  rewrite f, map_len, bound, (map_base_ok _ _ _ bo), (map_first_suffix _ _ _ _ sg0 sc0 suffix).
  rewrite <- (map_based _ _ _ sg0 sc0). fold G. rewrite <- map_app_ctx.
  now rewrite (map_any_signature_x _ _ _ sgf).
Qed.

Definition sig_ctx (ix : Data K) : option (Ctx K) := match ix with d_ctx E _ _ => Some E | _ => None end.
Lemma structure_parts first q ix E : structure_sig st cell same mm first q ix = Some E -> ctx_in E = true ->
  any_signature st same mm true q E = true /\ structure_sig st cell same mm first q (map_data m ix) = Some (mC E).
Proof.
  intros h sc. destruct ix as [|E0 ms d| | |]; try discriminate. destruct ms; [|discriminate].
  destruct d as [|? ?|? ?|? ?|t d]; try discriminate.
  - cbn [structure_sig] in h |- *. destruct (signature st same mm first q E0) eqn:sg; [|discriminate]. injection h as <-.
    split; [exact (signature_any _ _ _ sg)|]. change (map_data m (d_ctx E0 [] d_nil)) with (d_ctx (mC E0) [] d_nil). cbn [structure_sig].
    now rewrite (map_signature _ _ _ sg).
  - destruct d as [|D labels rest| | |]; try discriminate.
    + change (based_signature st cell same mm first q E0 t empty = Some E) in h.
      change (any_signature st same mm true q E = true /\
        based_signature st cell same mm first q (mC E0) (mS t) empty = Some (mC E)).
      exact (based_signature_parts _ _ _ _ _ _ h sc).
    + destruct labels, rest; try discriminate.
      change (based_signature st cell same mm first q E0 t D = Some E) in h.
      change (any_signature st same mm true q E = true /\
        based_signature st cell same mm first q (mC E0) (mS t) (mC D) = Some (mC E)).
      exact (based_signature_parts _ _ _ _ _ _ h sc).
Qed.

(* The formers of the structure at the same index *)
Section AtIndex.
Context (first : bool) (q : nat) (ix : Data K) (E : Ctx K).
Hypothesis found : structure_sig st cell same mm first q ix = Some E.
Hypothesis sc : ctx_in E = true.
Lemma sig_any : any_signature st same mm true q E = true. Proof. exact (proj1 (structure_parts _ _ _ _ found sc)). Qed.
Lemma sig_map : structure_sig st cell same mm first q (map_data m ix) = Some (mC E). Proof. exact (proj2 (structure_parts _ _ _ _ found sc)). Qed.
Lemma map_sort_entry k : sort_entry q E k = true -> sort_entry q (mC E) k = true.
Proof. exact (map_sort_at m q E k). Qed.
Lemma map_op_entry k : op_entry q E k = true -> op_entry q (mC E) k = true.
Proof.
  unfold op_entry. rewrite !andb_true_iff. intros [qk h]. split; [exact qk|]. apply Nat.leb_le in qk.
  destruct (lookup E k) as [B|] eqn:l; [|discriminate]. destruct (lookup_map_star q E k B sig_any qk l) as [-> iff].
  destruct B; [discriminate|..]; destruct (mT _) eqn:mB; try reflexivity; discriminate (proj2 iff eq_refl).
Qed.
Lemma map_form k s : sort_entry q E k = true -> sub_len s = q ->
  mt (at_head st s_form first q k ix s) = at_head st s_form first q k (map_data m ix) (mS s).
Proof.
  intros se l. unfold at_head. apply (map_st _ _ _ (Structures.mk_row [is_ctx (mC E)] (Brep.take q (mC E)) star)).
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. now rewrite sig_map, (map_sort_entry _ se).
  - cbn [arity Structures.mk_row]. rewrite BrepNatural.take_len; [exact l|]. rewrite map_len. exact (any_len _ _ sig_any).
Qed.
Lemma map_gen k s : op_entry q E k = true -> sub_len s = q ->
  mt (at_head st s_gen first q k ix s) = at_head st s_gen first q k (map_data m ix) (mS s).
Proof.
  intros oe l. destruct (lookup E k) as [B|] eqn:lk; [|unfold op_entry in oe; rewrite lk in oe; now rewrite andb_false_r in oe].
  unfold at_head. apply (map_st _ _ _ (Structures.mk_row [is_ctx (mC E)] (Brep.take q (mC E)) (subst_ty (mT B) (gen_sub st first q (map_data m ix) (mC E))))).
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. now rewrite sig_map, (map_lookup m E k B lk), (map_op_entry _ oe).
  - cbn [arity Structures.mk_row]. rewrite BrepNatural.take_len; [exact l|]. rewrite map_len. exact (any_len _ _ sig_any).
Qed.
Lemma map_lift k s : sort_entry q E k = true -> sub_len s = len E ->
  mt (at_head st s_lift first q k ix s) = at_head st s_lift first q k (map_data m ix) (mS s).
Proof.
  intros se l. unfold at_head. eapply (map_st _ _ _ (Structures.mk_row [is_ctx (mC E)] (mC E) _)).
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. now rewrite sig_map, (map_sort_entry _ se).
  - cbn [arity Structures.mk_row]. now rewrite map_len.
Qed.
Lemma map_lift_cell k s : op_entry q E k = true -> sub_len s = len E ->
  mt (at_head st s_lift_cell first q k ix s) = at_head st s_lift_cell first q k (map_data m ix) (mS s).
Proof.
  intros oe l. destruct (lookup E k) as [B|] eqn:lk; [|unfold op_entry in oe; rewrite lk in oe; now rewrite andb_false_r in oe].
  unfold at_head. eapply (map_st _ _ _ (Structures.mk_row [is_ctx (mC E)] (mC E) _)).
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. rewrite sig_map, (map_lookup m E k B lk), (map_op_entry _ oe). reflexivity.
  - cbn [arity Structures.mk_row]. now rewrite map_len.
Qed.
Lemma map_gen_sub : mS (gen_sub st first q ix E) = gen_sub st first q (map_data m ix) (mC E).
Proof.
  unfold gen_sub. rewrite map_len, (map_fold_sub _ (gen_term st first q (map_data m ix) (mC E))), map_ids; [reflexivity|].
  intros j inj. apply in_seq in inj. pose proof (any_len _ _ sig_any).
  assert (exists B, lookup E j = Some B) as [B lk].
  { destruct (lookup E j) eqn:e; [now eexists|]. exfalso. assert (j < len E) as jl by lia. clear -e jl. revert j e jl. generalize E as G.
    induction G as [|G IH A]; cbn; intros j e jl; [lia|]. destruct (Nat.eqb_spec j (len G)); [discriminate|]. apply (IH j e). lia. }
  unfold gen_term. destruct (lookup_map_star q E j B sig_any ltac:(lia) lk) as [-> iff]. rewrite lk.
  assert (sub_len (@ids K q) = q) as lq by apply ids_len.
  destruct B eqn:eB.
  1: rewrite (proj1 iff eq_refl), (map_form j (ids q)), map_ids; [reflexivity| |exact lq]. unfold sort_entry. rewrite lk. now rewrite (proj2 (Nat.leb_le q j) ltac:(lia)).
  all: destruct (mT _) eqn:mB; [discriminate (proj2 iff eq_refl)|..];
    (rewrite (map_gen j (ids q)), map_ids; [reflexivity| |exact lq]; unfold op_entry; rewrite lk; now rewrite (proj2 (Nat.leb_le q j) ltac:(lia))).
Qed.
Lemma gen_sub_len : sub_len (gen_sub st first q ix E) = len E.
Proof. unfold gen_sub. rewrite fold_sub_len, ids_len, length_seq. pose proof (any_len _ _ sig_any). lia. Qed.
Lemma lookup_some k : k < len E -> exists B, lookup E k = Some B.
Proof.
  intros kl. destruct (lookup E k) eqn:e; [now eexists|]. exfalso. clear -e kl. revert k e kl. generalize E as G.
  induction G as [|G IH A]; cbn; intros k e kl; [lia|]. destruct (Nat.eqb_spec k (len G)); [discriminate|]. apply (IH k e). lia.
Qed.
(* The context of (unit), Γ, τ, h with h the lift, and h itself *)
Lemma map_ucx : mC (ucx st cell same mm first q ix E) = ucx st cell same mm first q (map_data m ix) (mC E).
Proof.
  unfold ucx. cbv zeta. rewrite map_len, (map_fold_ctx _ (fun k => match lookup (mC E) k with
    | Some star => let U := at_head st s_form first q k (map_data m ix) (ids q) in if first then arr star U (var k) else arr star (var k) U
    | Some A => if first then comp_ty st cell same mm q (mC E) k A (gen_sub st first q (map_data m ix) (mC E)) (ids (len (mC E))) (uh (mC E) q) (uh (mC E) q)
                else comp_ty st cell same mm q (mC E) k A (ids (len (mC E))) (gen_sub st first q (map_data m ix) (mC E)) (uh (mC E) q) (uh (mC E) q)
    | None => star end)); [now rewrite map_len|].
  intros k ink. apply in_seq in ink. pose proof (any_len _ _ sig_any). destruct (lookup_some k ltac:(lia)) as [B lk].
  destruct (lookup_map_star q E k B sig_any ltac:(lia) lk) as [-> iff]. rewrite lk.
  assert (sub_len (@ids K q) = q) as lq by apply ids_len.
  destruct B eqn:eB.
  1: rewrite (proj1 iff eq_refl); assert (sort_entry q E k = true) as se by (unfold sort_entry; rewrite lk; now rewrite (proj2 (Nat.leb_le q k) ltac:(lia)));
     pose proof (map_form k (ids q) se lq) as mf. destruct first; rewrite m_arr, m_star, mf, map_ids; reflexivity.
  all: destruct (mT _) eqn:mB; [discriminate (proj2 iff eq_refl)|..]; rewrite <- mB, <- eB;
    (assert (entry_guard q E k B) as g by (subst B; unfold entry_guard; repeat split; auto; try exact sig_any; try lia; discriminate));
    pose proof map_gen_sub as mg; pose proof sig_any as sa; destruct first; (rewrite (map_comp_ty q E _ _ (uh E q) (uh E q) (uh E q) (uh E q) sa sc); [|now intros|exact g|now intros]);
    rewrite mg, map_ids; unfold uh; now rewrite map_len.
Qed.
Lemma ucx_len : len (ucx st cell same mm first q ix E) = len E + (len E - q).
Proof. unfold ucx. now rewrite fold_ctx_len, length_seq. Qed.
Lemma map_lift_sub : mS (lift_sub st first q ix E) = lift_sub st first q (map_data m ix) (mC E).
Proof.
  unfold lift_sub. rewrite map_len, (map_fold_sub _ (fun k => match lookup (mC E) k with
      | Some star => at_head st s_lift first q k (map_data m ix) (ids (len E))
      | _ => at_head st s_lift_cell first q k (map_data m ix) (ids (len E)) end)), map_ids; [reflexivity|].
  intros k ink. apply in_seq in ink. pose proof (any_len _ _ sig_any). destruct (lookup_some k ltac:(lia)) as [B lk].
  destruct (lookup_map_star q E k B sig_any ltac:(lia) lk) as [-> iff]. rewrite lk.
  destruct B eqn:eB.
  1: rewrite (proj1 iff eq_refl), (map_lift k), map_ids; [reflexivity|unfold sort_entry; rewrite lk; now rewrite (proj2 (Nat.leb_le q k) ltac:(lia))|apply ids_len].
  all: destruct (mT _) eqn:mB; [discriminate (proj2 iff eq_refl)|..];
    (rewrite (map_lift_cell k), map_ids; [reflexivity|unfold op_entry; rewrite lk; now rewrite (proj2 (Nat.leb_le q k) ltac:(lia))|apply ids_len]).
Qed.
Lemma lift_sub_len : sub_len (lift_sub st first q ix E) = len E + (len E - q).
Proof. unfold lift_sub. now rewrite fold_sub_len, ids_len, length_seq. Qed.
End AtIndex.

(* (unit) and (unit-β) *)
Lemma map_unit_parts rest base rest' : unit_parts rest = (base, rest') -> unit_parts (map_data m rest) = (map_data m base, map_data m rest').
Proof.
  destruct rest as [|? ? ?|C' d|? ?|t d]; try (intros [= <- <-]; reflexivity).
  destruct d as [|D labels tail| | |]; try (intros [= <- <-]; reflexivity).
  destruct labels, tail; intros [= <- <-]; reflexivity.
Qed.
Lemma unit_natural kind first q i ix r : kind = s_unit \/ kind = s_unit_beta ->
  st_rows st cell same mm (mk_st kind first q i) ix = Some r -> (forall D, In (is_ctx D) (premises r) -> ctx_in D = true) ->
  st_rows st cell same mm (mk_st kind first q i) (map_data m ix) = Some (map_row m r).
Proof.
  intros hk found hp.
  destruct ix as [|E0 ms rest| | |]; [destruct hk as [->| ->]; discriminate found| |destruct hk as [->| ->]; discriminate found..].
  destruct ms; [|destruct hk as [->| ->]; discriminate found].
  unfold st_rows in found |- *. cbn [s_kind s_first s_q s_i] in found |- *.
  change (map_data m (d_ctx E0 [] rest)) with (d_ctx (mC E0) [] (map_data m rest)).
  destruct hk as [->| ->]; cbn iota in found |- *;
  (destruct (unit_parts rest) as [base rest'] eqn:up; rewrite (map_unit_parts _ _ _ up);
   destruct (structure_sig st cell same mm first q (d_ctx E0 [] base)) as [E|] eqn:ss; [|discriminate found];
   destruct (framed q E rest') as [[[[G g] prem] C]|] eqn:fr; [|discriminate found];
   destruct (Nat.eqb i 0) eqn:i0; [|discriminate found]; injection found as <-;
   pose proof (hp E (or_introl eq_refl)) as sc;
   change (d_ctx (mC E0) [] (map_data m base)) with (map_data m (d_ctx E0 [] base));
   rewrite (proj2 (structure_parts _ _ _ _ ss sc)), (map_framed _ _ _ _ _ _ _ fr); unfold map_row, Structures.mk_row; cbn [premises arity result map map_premise]).
  - rewrite m_ext, map_instantiate, map_subst, map_place, (map_ucx _ _ _ _ ss sc), (map_lift_sub _ _ _ _ ss sc), map_sub_len. reflexivity.
  - rewrite m_ext, m_eqv, map_instantiate, map_subst, map_place, (map_lift_sub _ _ _ _ ss sc), map_sub_len, !map_len. f_equal. f_equal. f_equal.
    pose proof (any_len _ _ (sig_any _ _ _ _ ss sc)) as ql. pose proof (framed_len _ _ _ _ _ _ _ fr ql) as fl.
    erewrite (map_st _ _ _ _).
    + now rewrite m_subx, map_place, (map_lift_sub _ _ _ _ ss sc).
    + unfold st_rows. cbn [s_kind s_first s_q s_i]. change (map_data m (d_ctx E0 [] rest)) with (d_ctx (mC E0) [] (map_data m rest)). cbn iota.
      rewrite (map_unit_parts _ _ _ up). change (d_ctx (mC E0) [] (map_data m base)) with (map_data m (d_ctx E0 [] base)).
      rewrite (proj2 (structure_parts _ _ _ _ ss sc)), (map_framed _ _ _ _ _ _ _ fr). cbn [Nat.eqb]. reflexivity.
    + cbn [arity Structures.mk_row len sub_len]. rewrite place_len, instantiate_len, <- (map_ucx _ _ _ _ ss sc), !map_len, map_sub_len, ucx_len, lift_sub_len;
        rewrite <- ?(map_ucx _ _ _ _ ss sc), ?map_len, ?map_sub_len, ?ucx_len; lia.
Qed.

(* The rows are natural *)
Theorem st_natural (b : st_name) ix r : rows b ix = Some r -> (forall D, In (is_ctx D) (premises r) -> ctx_in D = true) ->
  rows b (map_data m ix) = Some (map_row m r).
Proof.
  intros found hp. destruct b as [kind first q i]. unfold st_rows in found |- *. cbn [s_kind s_first s_q s_i] in found |- *.
  destruct kind.
  - destruct (structure_sig st cell same mm first q ix) as [E|] eqn:ss; [|discriminate found].
    destruct (sort_entry q E i) eqn:se; [|discriminate found]. injection found as <-.
    pose proof (hp E (or_introl eq_refl)) as sc. rewrite (proj2 (structure_parts _ _ _ _ ss sc)), (map_sort_entry _ _ _ se).
    unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise]. now rewrite map_take.
  - destruct (structure_sig st cell same mm first q ix) as [E|] eqn:ss; [|discriminate found].
    destruct (lookup E i) as [A|] eqn:lk; [|discriminate found]. destruct (op_entry q E i) eqn:oe; [|discriminate found]. injection found as <-.
    pose proof (hp E (or_introl eq_refl)) as sc. rewrite (proj2 (structure_parts _ _ _ _ ss sc)), (map_lookup m E i A lk), (map_op_entry _ _ _ _ ss sc _ oe).
    unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise]. now rewrite map_take, map_subst, (map_gen_sub _ _ _ _ ss sc).
  - destruct (structure_sig st cell same mm first q ix) as [E|] eqn:ss; [|discriminate found].
    destruct (sort_entry q E i) eqn:se; [|discriminate found]. injection found as <-.
    pose proof (hp E (or_introl eq_refl)) as sc. rewrite (proj2 (structure_parts _ _ _ _ ss sc)), (map_sort_entry _ _ _ se).
    unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise].
    destruct first; rewrite m_arr, m_star, (map_form _ _ _ _ ss sc i (ids q) se (ids_len q)), map_ids; reflexivity.
  - destruct (structure_sig st cell same mm first q ix) as [E|] eqn:ss; [|discriminate found].
    destruct (lookup E i) as [A|] eqn:lk; [|discriminate found]. destruct (op_entry q E i) eqn:oe; [|discriminate found]. injection found as <-.
    pose proof (hp E (or_introl eq_refl)) as sc. pose proof (proj1 (structure_parts _ _ _ _ ss sc)) as sg.
    rewrite (proj2 (structure_parts _ _ _ _ ss sc)), (map_lookup m E i A lk), (map_op_entry _ _ _ _ ss sc _ oe).
    unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise]. f_equal. f_equal.
    assert (entry_guard q E i A) as g.
    { unfold op_entry in oe. rewrite lk in oe. apply andb_true_iff in oe as [qi ns]. apply Nat.leb_le in qi.
      repeat split; auto. intros ->. discriminate ns. }
    assert (forall k, sort_at q E k = true -> mt (at_head st s_lift first q k ix (ids (len E))) = at_head st s_lift first q k (map_data m ix) (ids (len (mC E)))) as hm_map
      by (intros k so; rewrite (map_lift _ _ _ _ ss sc k _ so (ids_len _)), map_ids, map_len; reflexivity).
    assert (forall k, q <= k < len E -> lookup E k <> Some star ->
      mt (at_head st s_lift_cell first q k ix (ids (len E))) = at_head st s_lift_cell first q k (map_data m ix) (ids (len (mC E)))) as hc_map.
    { intros k kr ns. pose proof (lookup_below _ _ _ lk) as il. rewrite (map_lift_cell _ _ _ _ ss sc k), map_ids, map_len; [reflexivity| |apply ids_len].
      unfold op_entry. rewrite (proj2 (Nat.leb_le q k) ltac:(lia)). cbn [andb].
      destruct (lookup E k) as [[]|] eqn:lk'; try reflexivity; [now destruct ns|].
      exfalso. assert (k < len E) as kl by lia. clear -lk' kl. revert k lk' kl. generalize E as G.
      induction G as [|G IH B]; cbn; intros k e kl; [lia|]. destruct (Nat.eqb_spec k (len G)); [discriminate|]. apply (IH k e). lia. }
    destruct first; (rewrite (map_comp_ty q E _ _ _ _ _ _ sg sc hm_map i A g hc_map), (map_gen_sub _ _ _ _ ss sc), map_ids, map_len; reflexivity).
  - exact (unit_natural s_unit first q i ix r (or_introl eq_refl) found hp).
  - destruct ix as [|E ms rest| | |]; try discriminate found. destruct ms; [|discriminate found].
    destruct (framed q E rest) as [[[[G g] prem] C]|] eqn:fr; [|discriminate found].
    destruct (any_signature st same mm true q E && (c_covariant st same mm (len G) (sub_len g) q E C && (Nat.eqb i 0 && first))) eqn:gu; [|discriminate found]. injection found as <-.
    pose proof (hp E (or_introl eq_refl)) as sc. rewrite !andb_true_iff in gu. destruct gu as [sg [cv others]].
    change (map_data m (d_ctx E [] rest)) with (d_ctx (mC E) [] (map_data m rest)). cbn iota. rewrite (map_framed _ _ _ _ _ _ _ fr), (map_len m G), (map_sub_len m g).
    rewrite (map_any_signature _ _ sg), (map_c_covariant _ _ _ _ _ cv), (proj2 (andb_true_iff _ _) others). cbn [andb].
    unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise]. rewrite m_ext, map_instantiate, map_subst, map_place, map_len.
    rewrite map_ncx, map_one_sub; auto. pose proof (any_len _ _ sg). lia.
  - destruct ix as [|E ms rest| | |]; try discriminate found. destruct ms; [|discriminate found].
    destruct (framed q E rest) as [[[[G g] prem] C]|] eqn:fr; [|discriminate found].
    destruct (any_signature st same mm true q E && (c_covariant st same mm (len G) (sub_len g) q E C && (Nat.eqb i 0 && first))) eqn:gu; [|discriminate found]. injection found as <-.
    pose proof (hp E (or_introl eq_refl)) as sc. rewrite !andb_true_iff in gu. destruct gu as [sg [cv others]].
    change (map_data m (d_ctx E [] rest)) with (d_ctx (mC E) [] (map_data m rest)). cbn iota. rewrite (map_framed _ _ _ _ _ _ _ fr), (map_len m G), (map_sub_len m g).
    rewrite (map_any_signature _ _ sg), (map_c_covariant _ _ _ _ _ cv), (proj2 (andb_true_iff _ _) others). cbn [andb].
    unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise].
    rewrite m_ext, m_eqv, map_instantiate, map_subst, map_place, map_len, map_one_sub by auto. f_equal. f_equal. f_equal.
    pose proof (any_len _ _ sg) as ql.
    rewrite (map_framed_former q E rest G g prem C); [|exact fr|exact sg|exact cv|cbn [sub_len]; rewrite place_len, one_sub_len; lia].
    now rewrite m_subx, map_place, map_one_sub by auto.
  - exact (unit_natural s_unit_beta first q i ix r (or_intror eq_refl) found hp).
Qed.
End Natural.

(* A check that the map fixes an index: it holds only coherences, and each of
   them has a row. [settled_by] gives the hypotheses on the whiskerings above
   from a computation. *)
Section Fixed.
Context {K : Type} (cell : coh_name -> K) (same : K -> K -> bool) (name_refl : forall k, same k k = true) (name_sound : forall k l, same k l = true -> k = l).
Context (extra : K -> bool) (accept : Ctx K -> Ty K -> bool) (m : @table_map K K).
Hypothesis kept : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Hypothesis cell_image : forall c ix0 ix r, coh_rows_with cell same extra accept c ix = Some r ->
  tm_image m (cell c) ix0 ix = Some (len (arity r), former (cell c) ix (ids (len (arity r)))).
Local Notation rows := (coh_rows_with cell same extra accept plain_name).
Definition row_fits (ix : Data K) (s : Sub K) : bool := match rows ix with Some r => Nat.eqb (sub_len s) (len (arity r)) | None => false end.
Fixpoint rowed_ty (A : Ty K) : bool := match A with
  | star => true | arrg B t u _ | eqv B t u => rowed_ty B && (rowed_tm t && rowed_tm u) end
with rowed_tm (t : Tm K) : bool := match t with
  | var _ => true | coh D A s => rowed_ctx D && (rowed_ty A && rowed_sub s)
  | former k ix s => plain_head cell same k && (rowed_data ix && (rowed_sub s && row_fits ix s)) end
with rowed_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => rowed_ctx G && rowed_ty A end
with rowed_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => rowed_sub s && rowed_tm t end
with rowed_data (d : Data K) : bool := match d with
  | d_nil => true | d_ctx G _ d => rowed_ctx G && rowed_data d | d_ty A d => rowed_ty A && rowed_data d
  | d_tm t d => rowed_tm t && rowed_data d | d_sub s d => rowed_sub s && rowed_data d end.
Lemma rowed_fixed : (forall A, rowed_ty A = true -> map_ty m A = A) /\ (forall t, rowed_tm t = true -> map_tm m t = t) /\
  (forall G, rowed_ctx G = true -> map_ctx m G = G) /\ (forall s, rowed_sub s = true -> map_sub m s = s) /\
  (forall d, rowed_data d = true -> map_data m d = d).
Proof.
  apply syntax_data_ind; intros; cbn [rowed_ty rowed_tm rowed_ctx rowed_sub rowed_data] in *; parts; try discriminate; try reflexivity.
  - rewrite (m_arrg m kept). now rewrite H, H0, H1.
  - rewrite (m_eqv m kept). now rewrite H, H0, H1.
  - change (coh_image m c t (map_ctx m c) (map_ty m t) (map_sub m s) = coh c t s). now rewrite to_coherence, H, H0, H1.
  - unfold plain_head in H1. apply name_sound in H1. subst k. unfold row_fits in H4. destruct (rows d) as [r|] eqn:e; [|discriminate].
    apply Nat.eqb_eq in H4. rewrite (map_row_former cell same accept extra m cell_image plain_name d s r); [now rewrite H, H0|now rewrite H|exact H4].
  - change (extend (map_ctx m c) (map_ty m t) = extend c t). now rewrite H, H0.
  - change (sub_extend (map_sub m s) (map_tm m t) = sub_extend s t). now rewrite H, H0.
  - change (d_ctx (map_ctx m c) l (map_data m d) = d_ctx c l d). now rewrite H, H0.
  - change (d_ty (map_ty m t) (map_data m d) = d_ty t d). now rewrite H, H0.
  - change (d_tm (map_tm m t) (map_data m d) = d_tm t d). now rewrite H, H0.
  - change (d_sub (map_sub m s) (map_data m d) = d_sub s d). now rewrite H, H0.
Qed.
Definition settle_check (t : Tm K) : bool := match t with
  | former k ix s => negb (plain_head cell same k) || (rowed_data ix && match rows ix with Some _ => true | None => false end)
  | coh empty _ _ => false | _ => true end.
Lemma settled_by t : settle_check t = true -> settled cell same accept extra m t.
Proof.
  destruct t as [|[|D B] A0 s0|k ix s]; cbn [settle_check settled]; auto; [discriminate|]. intros h ->. unfold plain_head in h. rewrite name_refl in h. cbn [negb orb] in h.
  apply andb_true_iff in h as [h e]. split; [exact (proj2 (proj2 (proj2 (proj2 rowed_fixed))) ix h)|].
  destruct (rows ix) as [r|]; [now exists r|discriminate].
Qed.
End Fixed.

(* The table of the coherence rule and the structures, with definitions on top.
   Definitions are conservative over it (Core/Registry.v). The multimap heads smm are named,
   since the structure rows read list sources by them, but have no rows here. *)
Inductive snamed {N : Type} := srule (c : coh_name) | sstruct (b : st_name) | smm (m : Multimap.mm_name) | sdefined (n : N).
Arguments snamed : clear implicits.
Section Table.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Definition same_snamed (a b : snamed N) : bool := match a, b with
  | srule c, srule d => coh_name_eqb c d | sstruct p, sstruct q => st_eqb p q | smm p, smm q => Multimap.mm_eqb p q | sdefined n, sdefined l => eq_name n l | _, _ => false end.
Lemma same_snamed_sound a b : same_snamed a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, st_eqb_sound, Multimap.mm_eqb_sound. Qed.
Lemma same_snamed_refl a : same_snamed a a = true.
Proof. destruct a as [c|b|m|n]; cbn; [now destruct c as [|[]|[]]| |apply Multimap.mm_eqb_refl|apply eq_refl_]. destruct b; unfold st_eqb; now rewrite ?eqb_reflx, !Nat.eqb_refl. Qed.
Definition st_table : table (snamed N) := {|
  term_rows := fun k ix => match k with srule c => coh_rows srule same_snamed c ix | sstruct b => st_rows sstruct srule same_snamed smm b ix | smm p => Multimap.mm_rows smm p ix | sdefined _ => None end;
  same_name := same_snamed; same_name_sound := same_snamed_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := one_input |}.
Definition is_rule (k : snamed N) : bool := match k with sdefined _ => false | _ => true end.

Lemma some_row : { ix & { r | term_rows (snamed N) st_table (srule plain_name) ix = Some r } }.
Proof. exists (index (extend empty star) (eqv star (var 0) (var 0)) (extend empty star) (eqv star (var 0) (var 0)) (sub_extend sub_empty (var 0))). eexists. reflexivity. Qed.
Lemma premise_in {L} (T : table L) ps D : ok_all L T ps -> In (is_ctx D) ps -> ctx_in D = true.
Proof.
  induction 1 as [|q qs here rest IH]; [intros []|]. intros [e|i]; [subst q|exact (IH i)].
  apply (ctx_scope L T). now inversion here.
Qed.
Theorem st_table_natural : natural st_table.
Proof.
  constructor.
  - intros defs apart [c|b|p|n] ix r found all; [| | |discriminate]; cbn [term_rows st_table] in *.
    + apply (coh_natural srule same_snamed same_snamed_refl same_snamed_sound globular_accept (unfold st_table defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) with (T := with_definitions st_table defs).
      * intros c' ix0 ix' r' here. exact (separate_itself st_table defs (srule c') ix0 ix' r' apart here).
      * intros k ix0 iy n t. now apply unfold_solid_image.
      * intros ix'. destruct some_row as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart _ _ _ here).
      * reflexivity.
      * exact found.
      * exact all.
    + assert (cell_image : forall c ix0 ix' r', coh_rows_with srule same_snamed (fun _ => false) globular_accept c ix' = Some r' ->
        tm_image (unfold st_table defs) (srule c) ix0 ix' = Some (len (arity r'), former (srule c) ix' (ids (len (arity r'))))).
      { intros c' ix0 ix' r' here. exact (separate_itself st_table defs (srule c') ix0 ix' r' apart here). }
      apply (st_natural sstruct srule same_snamed smm same_snamed_refl same_snamed_sound (fun _ => false) globular_accept (unfold st_table defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) cell_image (with_definitions st_table defs)).
      * intros ix'. destruct some_row as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart _ _ _ here).
      * intros k ix' r' s e. discriminate e.
      * reflexivity.
      * reflexivity.
      * intros c' ix' r' e _. cbn [term_rows with_definitions]. rewrite (proj1 apart (srule c') ix' r' e). exact e.
      * intros b' ix0 ix' r' here. exact (separate_itself st_table defs (sstruct b') ix0 ix' r' apart here).
      * intros p ix0 r' here. exact (separate_itself st_table defs (smm p) ix0 d_nil r' apart here).
      * exact found.
      * intros D inD. exact (premise_in _ _ D all (or_intror inD)).
    + exact (mm_natural st_table smm (fun _ _ => eq_refl) defs apart p ix r found).
  - intros defs D m dc. cbn. unfold is_pasting. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [_ [_ [cx _]]]. now rewrite (cx D dc).
  - intros defs D A t u m dc dt. cbn. unfold gray_coherence, gray_operation. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty A a), (tm t b), (tm u d).
  - intros; apply le_n.
Qed.
Lemma only_rules k ix : is_rule k = false -> term_rows (snamed N) st_table k ix = None.
Proof. now destruct k. Qed.
Definition st_definitions_conservative := registry_conservative st_table st_table_natural is_rule only_rules.
End Table.
