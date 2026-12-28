(* refl at types with levels of ≡ over a tower of cells in a nonzero gap (S127 (i)):
   the input word accepts the contracted type (EqLevels.v, MiddleEqWord.v), and refl is
   typed in the kernel at every such type, in every dimension. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Subst Core.Cells Core.Side Core.Variables Core.Contract Core.ContractRun Core.ContractInduction Core.ContractShapes Core.Multimap Core.PlanarTree Core.MiddleTowers Core.MiddleTowersKernel Core.EqLevels Core.MiddleEqWord Core.Kernel Core.Definitions Core.ContractStrict Core.InductionEvery Core.LaterEntries Core.ContractLater.
Import ListNotations.
Import PlanarTree.Generic.

Lemma nth_sub_terms {K : Type} (s : Sub K) j : j < sub_len s -> nth_error (sub_terms s) j = Some (sub_lookup s j).
Proof.
  assert (L : forall s : Sub K, length (sub_terms s) = sub_len s) by (induction s0 as [|s0 IH t]; [reflexivity|cbn [sub_terms sub_len]; rewrite length_app, IH; cbn; lia]).
  induction s as [|s IH t]; intros l; cbn [sub_len] in l; [lia|]. cbn [sub_terms sub_lookup]. destruct (Nat.eqb_spec j (sub_len s)) as [->|ne].
  - rewrite nth_error_app2 by (rewrite L; lia). rewrite L, Nat.sub_diag. reflexivity.
  - rewrite nth_error_app1 by (rewrite L; lia). apply IH. lia.
Qed.

Section Tower.
Context {K : Type} (view_ : K -> option mm_name) (mm : mm_name -> K) (view_mm : forall m, view_ (mm m) = Some m).
Context (rule_ : Contract.coh_name -> K) (same : K -> K -> bool).
Hypothesis same_refl : forall x, same x x = true.
Variables (n g k : nat).
Hypothesis valid : gap_valid n g = true.
Hypothesis first : 1 <= g.
Hypothesis k1 : 1 <= k.
Local Abbreviation tA := (tA mm n g). Local Abbreviation tl_ := (tl_ mm n g). Local Abbreviation tcs := (tcs mm n g).
Local Abbreviation b := (S n + 2 * k).
Hypothesis sph : sphere (tA k) = (vctx n (tl_ k), tA k, ids b).
Hypothesis lists : lists_at false (tA k) = true.
Lemma Lb : S n + S (length (tcs k)) = b. Proof. rewrite (tcs_len mm n g first k k1). lia. Qed.
Lemma plen : len (vctx n (tl_ k)) = b. Proof. rewrite vctx_len, (tl_len mm n g first). reflexivity. Qed.
Lemma base_dk : extend (vctx n (tl_ k)) (tA k) = dk mm n g k.
Proof. unfold dk, vctx. now rewrite app_assoc, (fold_left_app _ (repeat star (S n) ++ tl_ k) [tA k]). Qed.
Lemma dk_vctx : dk mm n g k = vctx n (hom_n mm n :: hom_n mm n :: tcs k). Proof. unfold dk. now rewrite (tower_disk mm n g first k k1). Qed.
Lemma base_no_eqv c B x y : lookup (extend (vctx n (tl_ k)) (tA k)) c <> Some (eqv B x y).
Proof.
  rewrite base_dk. intros e. destruct (dk_lookup mm n g first k c _ e) as [d|[j d]]; [discriminate|]. destruct (tA_form mm n g first j) as (C & t & u & h & e'). congruence.
Qed.
Lemma base_kept : is_pasting (extend (vctx n (tl_ k)) (tA k)) || negb (pure_ctx (extend (vctx n (tl_ k)) (tA k))) = true.
Proof. rewrite base_dk, (dk_pure mm n g first k k1). apply orb_true_r. Qed.
Hypothesis base_in : ctx_in (dk mm n g k) = true.
Local Abbreviation T_ := (etype (tA k) b (refl_ rule_)).
Local Abbreviation rho := (ecell (tA k) b (refl_ rule_)).
Theorem tower_eqv_word j : word_case rule_ same view_ (dk mm n g k) (T_ (S j)) = true.
Proof.
  assert (bin : ctx_in (extend (vctx n (tl_ k)) (tA k)) = true) by now rewrite base_dk.
  assert (cells : Forall (cell_n view_ n) (tcs k)) by (apply Forall_forall; intros B i; destruct (tcs_in mm n g first k B k1 i) as (j' & lj & ->); apply (tA_cell view_ mm view_mm n g first); lia).
  assert (some : tcs k <> []) by (intros e; pose proof (tcs_len mm n g first k k1) as L; rewrite e in L; cbn in L; lia).
  assert (rbs : Forall (rb mm n (tcs k)) (tcs k)) by (apply Forall_forall; intros B i; destruct (tcs_in mm n g first k B k1 i) as (j' & lj & ->); apply (tA_rb mm n g first); lia).
  assert (gaps : Forall (fun B => wgap B = Some g) (tcs k)) by (apply Forall_forall; intros B i; destruct (tcs_in mm n g first k B k1 i) as (j' & lj & ->); apply (tA_gap mm n g first); lia).
  destruct (G_parts view_ mm view_mm n (tcs k) cells) as [rep eP].
  rewrite dk_vctx. rewrite <- Lb.
  apply (tower_eq_word view_ mm view_mm rule_ same same_refl n g (tcs k) cells some rbs (tA k) (tA_rb mm n g first k k (le_n k)) rep eP).
  - intros i. rewrite Lb. pose proof (ecell_former (vctx n (tl_ k)) (tA k) b sph plen bin lists base_no_eqv rule_ base_kept i) as e.
    rewrite e. cbn [etower]. rewrite base_dk, dk_vctx. do 3 eexists. split; [reflexivity|]. intros j' l.
    rewrite nth_sub_terms by (rewrite (ekappa_len (vctx n (tl_ k)) (tA k) b plen); lia). f_equal. now apply (ekappa_first (vctx n (tl_ k)) (tA k) b plen).
  - rewrite (disk_read mm n g first k k1). apply base_pasting.
  - intros i. apply (gaccepted mm rule_ n g (tcs k) (tA k) first (S k) (disk_read mm n g first k k1) (tA_rd mm n g first k)); [|lia].
    rewrite Lb. cbn [rdt]. f_equal. lia.
  - exact gaps.
  - exact valid.
  - exact first.
  - apply (tA_base view_ mm view_mm n g first).
  - apply (tA_gap mm n g first k k1).
Qed.
End Tower.

Section InKernel.
Context {N : Type} (eqn : N -> N -> bool) (eqs : forall a b, eqn a b = true -> a = b) (eqr : forall a, eqn a a = true).
Context (defs : @definitions (head N)) (apart : separate (kernel eqn eqs) defs).
Local Abbreviation K := (head N).
Local Abbreviation T := (with_definitions (kernel eqn eqs) defs).
Local Abbreviation mm := (@multimap N).
Local Abbreviation vw := (@as_multimap N).
Local Abbreviation R := (@rule N).
Local Abbreviation mty := (mixed_ty_with R (same_head eqn) in_patterns).
Local Abbreviation mctx := (mixed_ctx_with R (same_head eqn) in_patterns).
Local Abbreviation mtm := (mixed_tm_with R (same_head eqn) in_patterns).
Variables (n g k : nat).
Hypothesis valid : gap_valid n g = true.
Hypothesis first : 1 <= g.
Hypothesis one : 1 <= n.
Hypothesis k1 : 1 <= k.
Local Abbreviation tA := (tA mm n g). Local Abbreviation tl_ := (tl_ mm n g).
Local Abbreviation b := (S n + 2 * k).
Local Abbreviation P0 := (vctx n (tl_ k)).
Hypothesis sph : sphere (tA k) = (P0, tA k, ids b).
Hypothesis lists : lists_at false (tA k) = true.
Local Abbreviation T_ := (etype (tA k) b (refl_ R)).
Local Abbreviation rho := (ecell (tA k) b (refl_ R)).
Local Abbreviation kap := (ekappa (tA k) b (refl_ R)).
Local Abbreviation E := (etower P0 (tA k) b).
Local Abbreviation S_ := (eshape (tA k) b).
Lemma pl : len P0 = b. Proof. exact (plen mm n g k first). Qed.
Lemma dk_ok : ok_ctx _ T (dk mm n g k). Proof. exact (dk_typed eqn eqs defs apart n g valid first one k). Qed.
Lemma bin : ctx_in (extend P0 (tA k)) = true. Proof. rewrite (base_dk mm n g k). exact (ctx_scope K T _ dk_ok). Qed.
Lemma E0 : E 0 = dk mm n g k. Proof. exact (base_dk mm n g k). Qed.
(* the disk with j levels is typed, and its top has type S_ j *)
Lemma etower_ok j : ok_ctx _ T (E j) * ok_ty _ T (E j) (S_ j) * (lookup (E j) (b + j + j) = Some (S_ j)).
Proof.
  induction j as [|j [[w t] l]].
  - cbn [etower eshape]. rewrite (base_dk mm n g k). split; [split; [exact dk_ok|exact (tA_dk eqn eqs defs apart n g valid first one k)]|]. rewrite !Nat.add_0_r. apply (top_lookup n g first k).
  - pose proof (etower_len P0 (tA k) b sph pl j) as L. cbn [etower].
    assert (w1 : ok_ctx _ T (extend (E j) (S_ j))) by now constructor.
    assert (t1 : ok_ty _ T (extend (E j) (S_ j)) (S_ (S j))).
    { cbn [eshape]. apply eqv_ok; [exact w1|constructor; now apply lookup_wk|constructor]. replace (S (b + j + j)) with (len (E j)) by lia. apply lookup_last. }
    split; [split; [now constructor|now apply wk_ty]|]. replace (b + S j + S j) with (len (extend (E j) (S_ j))) by (cbn [len]; lia). apply lookup_last.
Qed.
Lemma mixed_shape j : mty (S_ j) = true.
Proof. induction j as [|j IH]; [exact (mixed_tA eqn n g first k)|]. cbn [eshape mixed_ty_with mixed_tm_with]. now rewrite IH. Qed.
Lemma mixed_etower j : mctx (E j) = true.
Proof.
  induction j as [|j IH]; [cbn [etower]; rewrite (base_dk mm n g k); exact (mixed_dk eqn n g first k)|]. cbn [etower mixed_ctx_with]. now rewrite IH, !mixed_shape.
Qed.
Lemma wm_etype i : ContractStrict.wm_ty R (same_head eqn) true (T_ i) = false.
Proof.
  induction i as [|i IH].
  - unfold etype. cbn [etw fst]. destruct k as [|k']; [lia|]. rewrite (tA_S mm n g first). generalize first. destruct g as [|g']; [lia|]. intros _. reflexivity.
  - rewrite etype_step. cbn [ContractStrict.wm_ty]. now rewrite IH.
Qed.
Lemma accept_etype j : accept eqn (E 0) (T_ (S j)) = true.
Proof.
  rewrite E0. unfold accept, tree_accept. replace (classic R (same_head eqn) (dk mm n g k) (T_ (S j))) with false by (symmetry; unfold classic; apply andb_false_iff; right; apply wm_etype).
  apply orb_true_iff. right. cbn [negb andb]. pose proof (tower_eqv_word vw mm (fun _ => eq_refl) R (same_head eqn) (same_head_refl eqn eqr) n g k valid first k1 sph lists (ctx_scope K T _ dk_ok) j) as w.
  unfold tree_side. rewrite etype_step. cbv beta iota. rewrite <- etype_step, w. apply orb_true_r.
Qed.
Lemma steady_R : forall j, 0 < j -> steady (refl_ R). Proof. intros _ _. exact (refl_steady_ R). Qed.
Lemma full_etower j : full_contraction R (E j) = Some (E 0, kap j, ids (S b)).
Proof.
  unfold full_contraction, contraction. rewrite (contract_etower P0 (tA k) b sph pl bin lists (base_no_eqv mm n g k first) (refl_ R) (refl_in R) j (steady_R j)).
  cbn [option_map]. unfold arranged. cbn [etower]. now rewrite (base_kept mm n g k first k1).
Qed.
(* refl at the generic cell with j levels is typed, once κ_j is *)
Lemma refl_eshape j : ok_sub _ T (E 0) (kap j) (E j) -> refl_good R T (S_ j).
Proof.
  intros dk. unfold refl_good, top. rewrite (egeneric P0 (tA k) b sph pl), (edisk P0 (tA k) b sph pl), (epoles_len P0 (tA k) b sph pl).
  rewrite (erefl_generic P0 (tA k) b sph pl bin lists (base_no_eqv mm n g k first) R (base_kept mm n g k first k1) j).
  destruct (etower_ok j) as [[w t] l].
  assert (ids_ok : ok_sub _ T (E j) (ids (S (b + j + j))) (E j)) by (rewrite <- (etower_len P0 (tA k) b sph pl j); apply ids_into; [now intros|exact w]).
  apply (by_row T (E j) _ _ {| premises := [is_sub (E 0) (kap j) (E j)]; arity := E j; result := eqv (S_ j) (var (b + j + j)) (var (b + j + j)) |}).
  - cbn [term_rows with_definitions]. rewrite (no_def_rule eqn eqs defs apart). cbn [term_rows kernel kernel_rows].
    pose proof (plain_row_with R (same_head eqn) (same_head_refl eqn eqr) in_patterns (accept eqn) (E j) (eqv (S_ j) (var (b + j + j)) (var (b + j + j))) _ _ _ (full_etower j)) as e.
    rewrite (erefl_type P0 (tA k) b sph pl bin R j) in e. rewrite e, mixed_etower, mixed_etower, accept_etype.
    cbn [mixed_ty_with mixed_tm_with]. now rewrite mixed_shape.
  - apply eqv_ok; [exact w|constructor; exact l..].
  - exact w.
  - constructor. constructor; [exact (fst (fst (etower_ok 0)))|exact dk]. apply ok_none.
  - exact ids_ok.
  - apply (proj1 (subst_ids _)).
Qed.
(* κ_j, ρ_j and T_j are typed over the disk of the tower *)
Theorem ekappa_ok j : ok_sub _ T (E 0) (kap j) (E j) * ok_tm _ T (E 0) (rho j) (T_ j) * ok_ty _ T (E 0) (T_ j).
Proof.
  induction j as [|j [[dk dr] dT]].
  - destruct (etower_ok 0) as [[w t] l]. split; [split|].
    + cbn [ekappa]. replace (S b) with (len (E 0)) by (rewrite (etower_len P0 (tA k) b sph pl 0); lia). apply ids_into; [now intros|exact w].
    + unfold ecell, etype. cbn [etw fst snd]. constructor. rewrite !Nat.add_0_r in l. exact l.
    + unfold etype. cbn [etw fst]. exact t.
  - assert (next : ok_tm _ T (E 0) (rho (S j)) (T_ (S j))).
    { rewrite ecell_step, etype_step. apply (refl_typed_wide eqn eqs defs apart); [|exact dT|exact dr].
      apply (shape_facts R T (T_ j)). rewrite (proj1 (etype_shape P0 (tA k) b sph pl (refl_ R) j)). exact (refl_eshape j dk). }
    split; [split|].
    + cbn [ekappa etower]. constructor; [constructor; [exact dk|]|].
      * now rewrite (ekappa_shape P0 (tA k) b sph pl bin).
      * rewrite etype_step in next. cbn [eshape subst_ty subst_tm].
        rewrite (proj1 unused) by (rewrite (ekappa_len P0 (tA k) b pl); apply (eshape_in P0 (tA k) b pl bin); lia).
        rewrite (ekappa_shape P0 (tA k) b sph pl bin). rewrite sub_before by (rewrite (ekappa_len P0 (tA k) b pl); lia).
        rewrite (ekappa_last P0 (tA k) b sph pl), sub_last by apply (ekappa_len P0 (tA k) b pl). exact next.
    + exact next.
    + rewrite etype_step. apply eqv_ok; [exact (fst (fst (etower_ok 0)))|exact dr|exact dr].
Qed.
Theorem refl_good_levels j : refl_good R T (S_ j).
Proof. exact (refl_eshape j (fst (fst (ekappa_ok j)))). Qed.
End InKernel.

(* A type with levels of ≡ over a base: the base and the number of levels *)
Fixpoint eq_base {K : Type} (A : Ty K) : Ty K := match A with eqv B _ _ => eq_base B | _ => A end.
Fixpoint eq_depth {K : Type} (A : Ty K) : nat := match A with eqv B _ _ => S (eq_depth B) | _ => 0 end.
Lemma sphere_eqv_fst {K : Type} (X : Ty K) t u : fst (sphere (eqv X t u)) =
  let '(P, G) := fst (sphere X) in (extend (extend P G) G, eqv G (var (len P)) (var (S (len P)))).
Proof. cbn [sphere_at]. now destruct (sphere X) as [[P G] s]. Qed.
(* the generic type and the poles of A depend only on those of its base, so A has those
   of the generic cell with the same number of levels over the base's generic type *)
Lemma sphere_levels {K : Type} (A0 : Ty K) b A : fst (sphere (eq_base A)) = fst (sphere A0) ->
  fst (sphere A) = fst (sphere (eshape A0 b (eq_depth A))).
Proof.
  induction A as [| | B IH t u]; intros e; [exact e|exact e|]. cbn [eq_base eq_depth eshape] in *.
  rewrite !sphere_eqv_fst, (IH e). reflexivity.
Qed.

Section General.
Context {N : Type} (eqn : N -> N -> bool) (eqs : forall a b, eqn a b = true -> a = b) (eqr : forall a, eqn a a = true).
Context (defs : @definitions (head N)) (apart : separate (kernel eqn eqs) defs).
Local Abbreviation K := (head N).
Local Abbreviation T := (with_definitions (kernel eqn eqs) defs).
Local Abbreviation mm := (@multimap N).
Local Abbreviation R := (@rule N).
Lemma ok_base G A : ok_ty _ T G A -> ok_ty _ T G (eq_base A).
Proof. induction A as [| | B IH t u]; intros d; [exact d|exact d|]. cbn [eq_base]. apply IH. now inversion d. Qed.
Lemma low_base (A : Ty K) : low_gaps (eq_base A) = low_gaps A. Proof. induction A; cbn [eq_base low_gaps]; auto. Qed.
Lemma last_base (A : Ty K) : last_gaps (eq_base A) = last_gaps A. Proof. induction A; cbn [eq_base last_gaps]; auto. Qed.
Lemma good_levels G A n g k : ok_ty _ T G A -> gap_valid n g = true -> 1 <= g -> 1 <= n -> 1 <= k ->
  sphere (tA mm n g k) = (vctx n (tl_ mm n g k), tA mm n g k, ids (S n + 2 * k)) ->
  fst (sphere (eq_base A)) = (vctx n (tl_ mm n g k), tA mm n g k) -> refl_good R T A.
Proof.
  intros d v f o k1 sph e.
  pose proof (refl_good_levels eqn eqs eqr defs apart n g k v f o k1 sph (typed_lists T _ _ (tA_dk eqn eqs defs apart n g v f o k)) (eq_depth A)) as good.
  assert (e' : fst (sphere A) = fst (sphere (eshape (tA mm n g k) (S n + 2 * k) (eq_depth A)))) by (apply sphere_levels; now rewrite e, sph).
  unfold refl_good, disk, top, poles, generic in *. rewrite e'. exact good.
Qed.
(* refl at every cell of any typed type made of levels of ≡ over a type of cells, in
   every gap and every dimension: the last gaps by refl_ok (InductionEvery.v), the first
   and the middle ones over the towers above *)
Theorem refl_levels G A a : ok_ctx _ T G -> ok_ty _ T G A -> cells_only (eq_base A) = true -> ok_tm _ T G a A -> ok_tm _ T G (refl_ R A a) (eqv A a a).
Proof.
  intros w d co da. destruct (last_gaps A) eqn:la; [exact (refl_ok R T (rows_d eqn eqs defs apart) (name_refl_d eqn eqs eqr defs) G A a w d la da)|].
  apply (refl_typed_wide eqn eqs defs apart); [|exact d|exact da]. pose proof (ok_base G A d) as dB.
  destruct (low_gaps A) eqn:lw.
  - destruct (first_shape eqn eqs defs G (eq_base A) dB co (eq_trans (low_base A) lw) (eq_trans (last_base A) la)) as (k & k1 & _ & e).
    exact (good_levels G A 1 1 k d eq_refl (le_n 1) (le_n 1) k1 (sphere1 mm k) e).
  - destruct (mid_shape eqn eqs defs apart G (eq_base A) dB co (eq_trans (low_base A) lw)) as (n & g & k & v & tw & m2 & k1 & _ & e).
    exact (good_levels G A n g k d v (low1 m2) ltac:(lia) k1 (sphere_false mm n g tw (low1 m2) m2 k k1) e).
Qed.
End General.

Section Every.
Context {N : Type} (eqn : N -> N -> bool) (eqs : forall a b, eqn a b = true -> a = b) (eqr : forall a, eqn a a = true).
Context (defs : @definitions (head N)) (apart : separate (kernel eqn eqs) defs).
(* Every typed type is levels of ≡ over a type of cells: no cell stands over a level of ≡
   (`ok_arr` asks has_arrows, and `gap_ok` refuses a nonzero gap over ≡) *)
Lemma typed_levels (T : table (head N)) G (A : Ty (head N)) : ok_ty _ T G A -> cells_only (eq_base A) = true.
Proof.
  induction A as [|B IH t u g|B IH t u]; intros d; [reflexivity| |cbn [eq_base]; apply IH; now inversion d].
  cbn [eq_base cells_only]. assert (dB : ok_ty _ T G B) by (inversion d; subst; assumption). specialize (IH dB).
  destruct B as [|C c1 c2 h|C c1 c2]; [reflexivity|exact IH|].
  exfalso. inversion d; subst.
  - match goal with H : has_arrows _ = true |- _ => discriminate H end.
  - match goal with H : gap_ok _ _ _ = true |- _ => discriminate H end.
Qed.
(* refl is typed at every term of every typed type, in every gap and dimension *)
Theorem refl_every G A a : ok_ctx _ (with_definitions (kernel eqn eqs) defs) G -> ok_ty _ (with_definitions (kernel eqn eqs) defs) G A ->
  ok_tm _ (with_definitions (kernel eqn eqs) defs) G a A -> ok_tm _ (with_definitions (kernel eqn eqs) defs) G (refl_ (@rule N) A a) (eqv A a a).
Proof. intros w d da. exact (refl_levels eqn eqs eqr defs apart G A a w d (typed_levels _ G A d) da). Qed.
Local Abbreviation T := (with_definitions (kernel eqn eqs) defs).
Local Abbreviation R := (@rule N).
(* J and its comparison cell along c : a ≡_B y for every typed B, into every typed
   motive but ⋆ (InductionEvery.v, J_ok_at and J_comp_ok_at, with refl at a from refl_every) *)
Theorem induction_every P B a A : ok_ctx _ T P -> ok_ty _ T P B -> ok_tm _ T P a B -> is_star A = false -> ok_ty _ T (motive_ctx P B a) A ->
  forall G s d b c, ok_sub _ T G s P -> ok_tm _ T G d (subst_ty (at_refl R P B a A) s) -> ok_tm _ T G b (subst_ty B s) -> ok_tm _ T G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm _ T G (J R P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof. intros wP dB da sA dA. exact (J_ok_at R T (rows_d eqn eqs defs apart) (name_refl_d eqn eqs eqr defs) P B a A wP dB da sA dA (refl_every P B a wP dB da)). Qed.
Theorem induction_every_at_refl P B a A : ok_ctx _ T P -> ok_ty _ T P B -> ok_tm _ T P a B -> is_star A = false -> ok_ty _ T (motive_ctx P B a) A ->
  forall G s d, ok_sub _ T G s P -> ok_tm _ T G d (subst_ty (at_refl R P B a A) s) ->
  ok_tm _ T G (J_comp R P B a A s d) (eqv (subst_ty (at_refl R P B a A) s) (J R P B a A s d (subst_tm a s) (subst_tm (refl_ R B a) s)) d).
Proof. intros wP dB da sA dA. exact (J_comp_ok_at R T (rows_d eqn eqs defs apart) (name_refl_d eqn eqs eqr defs) P B a A wP dB da sA dA (refl_every P B a wP dB da)). Qed.
(* The same with entries after y and c (Core/LaterEntries.v), in any gap: from d : A[κ] over what is
   left, a term of A, and a cell from its value at κ to d *)
Theorem later_every P B a zs A d : ok_ctx _ T P -> ok_ty _ T P B -> ok_tm _ T P a B -> ok_ctx _ T (later_ctx P B a zs) -> is_star A = false -> ok_ty _ T (later_ctx P B a zs) A ->
  ok_tm _ T (later_base R P B a zs) d (subst_ty A (later_kap R P B a zs)) ->
  { p & (ok_tm _ T (later_ctx P B a zs) p A * { b & ok_tm _ T (later_base R P B a zs) b (eqv (subst_ty A (later_kap R P B a zs)) (subst_tm p (later_kap R P B a zs)) d) })%type }.
Proof.
  intros wP dB da w sA dA dd. rewrite later_tsub, later_up in *. rewrite later_ext in *.
  apply (entries R T (fun co ix r h => rows_d eqn eqs defs apart (con_name co) ix r h eq_refl) (name_refl_d eqn eqs eqr defs) (fun _ => true)) with (k := length zs); auto.
  - intros G C x wG dC _ dx. exact (refl_every G C x wG dC dx).
  - intros G C x s dC _. apply refl_subst. exact (proj1 (typed_lists_at _ G C dC)).
  - now apply forallb_forall.
Qed.
End Every.
