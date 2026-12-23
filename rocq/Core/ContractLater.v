(* Induction on c : a ≡_B y with later variables that depend on y and c, as one
   instance of the coherence rule. The context is Θ, y : B, c : a ≡ y, followed by
   any entries. c is contracted, and the entries that follow are kept. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery.
Import ListNotations.

Section Later.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).
Context (P : Ctx K) (B : Ty K) (a : Tm K).
Local Notation n := (len P).
(* The later entries, the last first. κ sends y to a, c to refl, and keeps the rest. *)
Fixpoint later_ctx (zs : list (Ty K)) : Ctx K := match zs with [] => motive_ctx P B a | A :: zs => extend (later_ctx zs) A end.
Fixpoint later_kap (zs : list (Ty K)) : Sub K := match zs with [] => start cell P B a | _ :: zs => sub_extend (later_kap zs) (var (n + length zs)) end.
Fixpoint later_base (zs : list (Ty K)) : Ctx K := match zs with [] => P | A :: zs => extend (later_base zs) (subst_ty A (later_kap zs)) end.
Lemma later_len zs : len (later_ctx zs) = S (S n) + length zs. Proof. induction zs as [|A zs IH]; cbn [later_ctx len length]; [cbn; lia|]. rewrite IH. lia. Qed.
Lemma later_base_len zs : len (later_base zs) = n + length zs. Proof. induction zs as [|A zs IH]; cbn [later_base len length]; lia. Qed.
Lemma later_kap_len zs : sub_len (later_kap zs) = len (later_ctx zs).
Proof. induction zs as [|A zs IH]; cbn [later_kap later_ctx sub_len len]; [unfold start; cbn [sub_len]; now rewrite ids_len|now rewrite IH]. Qed.

(* The state of the contraction, at the levels of the whole context *)
Fixpoint image_ (zs : list (Ty K)) : Sub K := match zs with [] => start cell P B a | _ :: zs => sub_extend (image_ zs) (var (len (later_ctx zs))) end.
Fixpoint rest (zs : list (Ty K)) : list (nat * Ty K) := match zs with [] => [] | A :: zs => rest zs ++ [(len (later_ctx zs), subst_ty A (image_ zs))] end.
Context (inP : ctx_in P = true) (inB : ty_in n B = true) (ina : tm_in n a = true) (inr : tm_in n (refl_ B a) = true).
Lemma label_none i : i <> S n -> label_at (ind_labels P) i = None.
Proof. intros other. unfold label_at, ind_labels. cbn. destruct (Nat.eqb_spec i (S n)); [lia|reflexivity]. Qed.
Lemma run_motive : run refl_ (motive_ctx P B a) (ind_labels P) = Some {| kept := numbered P; image := start cell P B a |}.
Proof.
  unfold motive_ctx. cbn [run len]. rewrite run_leaves by (intros; apply label_none; lia). cbn [take_entry]. rewrite (label_none n) by lia. cbn [take_entry leave kept image].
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
  replace (sub_lookup (sub_extend (ids n) a) n) with a by (cbn [sub_lookup]; now rewrite ids_len, Nat.eqb_refl). reflexivity.
Qed.
Lemma run_later zs : run refl_ (later_ctx zs) (ind_labels P) = Some {| kept := numbered P ++ rest zs; image := image_ zs |}.
Proof.
  induction zs as [|A zs IH]; [cbn [later_ctx rest image_]; rewrite app_nil_r; exact run_motive|]. cbn [later_ctx run rest image_]. rewrite IH. rewrite label_none by (rewrite later_len; lia).
  cbn [take_entry leave kept image]. now rewrite app_assoc.
Qed.

(* The names of what is left *)
Fixpoint renamed (x y : Tm K) (zs : list (Ty K)) : Sub K := match zs with [] => sub_extend (sub_extend (ids n) x) y | _ :: zs => sub_extend (renamed x y zs) (var (n + length zs)) end.
Lemma renamed_len x y zs : sub_len (renamed x y zs) = len (later_ctx zs).
Proof. induction zs as [|A zs IH]; cbn [renamed later_ctx sub_len len]; [cbn; now rewrite ids_len|now rewrite IH]. Qed.
Lemma kept_len zs : length (numbered P ++ rest zs) = n + length zs.
Proof. rewrite length_app, numbered_length. f_equal. induction zs as [|A zs IH]; [reflexivity|]. cbn [rest length]. rewrite length_app, IH. cbn. lia. Qed.
Lemma rest_below zs : Forall (fun e => S n < fst e < len (later_ctx zs)) (rest zs).
Proof.
  induction zs as [|A zs IH]; [constructor|]. cbn [rest later_ctx len]. apply Forall_app. split; [eapply Forall_impl; [|exact IH]; cbn; lia|]. constructor; [cbn; rewrite later_len; lia|constructor].
Qed.
Lemma kept_not zs : existsb (fun e => Nat.eqb (len (later_ctx zs)) (fst e)) (numbered P ++ rest zs) = false.
Proof.
  rewrite existsb_app, numbered_not by (rewrite later_len; lia). cbn [orb]. induction (rest_below zs) as [|e es b _ IH]; [reflexivity|]. cbn [existsb]. destruct (Nat.eqb_spec (len (later_ctx zs)) (fst e)); [lia|exact IH].
Qed.
Lemma new_names (f : nat -> Tm K) zs : (forall i, i < n -> f i = var i) -> (forall zs', (exists front, zs = front ++ zs') -> forall A, (exists front, zs = front ++ A :: zs') -> f (len (later_ctx zs')) = var (n + length zs')) ->
  arguments (map f (seq 0 (len (later_ctx zs)))) = renamed (f n) (f (S n)) zs.
Proof.
  intros low. induction zs as [|A zs IH]; intros high.
  - cbn [later_ctx len motive_ctx renamed]. unfold motive_ctx. cbn [len]. rewrite !seq_S, !map_app. cbn [map plus]. now rewrite !arguments_snoc, arguments_ids by exact low.
  - cbn [later_ctx len renamed]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc, IH.
    + f_equal. apply (high zs) with (A := A); [exists [A]|exists []]; reflexivity.
    + intros zs' [f1 e1] A' [f2 e2]. apply (high zs') with (A := A'); [exists (A :: f1); now rewrite e1|exists (A :: f2); now rewrite e2].
Qed.
Lemma place_kept zs' A front : place (len (later_ctx zs')) (numbered P ++ rest (front ++ A :: zs')) = n + length zs'.
Proof.
  assert (more : exists tail, numbered P ++ rest (front ++ A :: zs') = (numbered P ++ rest zs') ++ (len (later_ctx zs'), subst_ty A (image_ zs')) :: tail).
  { induction front as [|C front [tail IH]]; [exists []; cbn [app rest]; now rewrite app_assoc|]. cbn [app rest]. eexists (tail ++ [_]). rewrite app_assoc, IH, <- app_assoc. reflexivity. }
  destruct more as [tail ->]. rewrite place_app, kept_not, kept_len. cbn [place]. rewrite Nat.eqb_refl. lia.
Qed.
Context (zs : list (Ty K)) (inside : ctx_in (later_ctx zs) = true).
Lemma suffix_in front zs' : ctx_in (later_ctx (front ++ zs')) = true -> ctx_in (later_ctx zs') = true.
Proof. induction front as [|A front IH]; [auto|]. cbn [app later_ctx ctx_in]. intros h. apply IH. now apply andb_true_iff in h as [h _]. Qed.
Lemma image_renamed x y zs' : compose (image_ zs') (renamed x y zs') = later_kap zs' /\ sub_in (len (later_ctx zs')) (image_ zs') = true.
Proof.
  induction zs' as [|A zs' [IH scope]].
  - cbn [image_ renamed later_kap later_ctx]. unfold start, motive_ctx. cbn [compose sub_in len].
    assert (keep : forall t : Tm K, tm_in n t = true -> subst_tm t (sub_extend (sub_extend (ids n) x) y) = t).
    { intros t h. rewrite !(proj1 (proj2 unused)); [apply (subst_ids n)|..]; cbn [sub_len]; rewrite ids_len; refine (proj1 (proj2 (in_more n _ _)) _ h); lia. }
    split; [rewrite !ids_past by (cbn [sub_len]; rewrite ids_len; lia); now rewrite (proj2 (proj2 (subst_ids n))), !keep|].
    rewrite (proj2 (proj2 (in_more n (S (S n)) ltac:(lia))) _ (ids_in n n (Nat.le_refl _))), (proj1 (proj2 (in_more n (S (S n)) ltac:(lia))) _ ina), (proj1 (proj2 (in_more n (S (S n)) ltac:(lia))) _ inr). reflexivity.
  - cbn [image_ renamed later_kap later_ctx len]. split.
    + cbn [compose subst_tm]. rewrite (proj2 (proj2 unused)) by (rewrite renamed_len; exact scope). rewrite IH. f_equal. rewrite <- (renamed_len x y zs'). now apply sub_last.
    + cbn [sub_in tm_in]. rewrite (proj2 (proj2 (in_more _ _ (Nat.le_succ_diag_r _))) _ scope). cbn [andb]. apply Nat.ltb_lt. lia.
Qed.
Lemma context_left x y zs' (r : Sub K) : ctx_in (later_ctx zs') = true -> (forall A, ty_in (len (later_ctx zs')) A = true -> subst_ty A r = subst_ty A (renamed x y zs')) ->
  context (map (fun e => subst_ty (snd e) r) (numbered P ++ rest zs')) = later_base zs'.
Proof.
  induction zs' as [|A zs' IH]; intros scope same.
  - cbn [rest later_base]. rewrite app_nil_r. assert (keeps : forall A, ty_in n A = true -> subst_ty A r = A).
    { intros A h. rewrite same by (cbn; exact (proj1 (in_more n (S (S n)) ltac:(lia)) _ h)). cbn [renamed]. rewrite !(proj1 unused); [apply (subst_ids n)|..]; cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more n _ _) _ h); lia. }
    assert (e : map (fun e => subst_ty (snd e) r) (numbered P) = map snd (map (fun e => (fst e, subst_ty (snd e) r)) (numbered P))) by now rewrite map_map.
    rewrite e, (numbered_map (fun A => subst_ty A r)); [apply context_numbered| |exact inP]. intros i A below h. apply keeps. exact (proj1 (in_more i n ltac:(lia)) _ h).
  - cbn [later_ctx ctx_in] in scope. apply andb_true_iff in scope as [scope inA]. cbn [rest later_base]. rewrite app_assoc, map_app. unfold context. rewrite fold_left_app. cbn [map fold_left snd]. fold (context (map (fun e => subst_ty (snd e) r) (numbered P ++ rest zs'))).
    assert (below : forall A, ty_in (len (later_ctx zs')) A = true -> subst_ty A r = subst_ty A (renamed x y zs')).
    { intros A' h. rewrite same by (cbn [later_ctx len]; exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ h)). cbn [renamed]. apply (proj1 unused). rewrite renamed_len. exact h. }
    rewrite IH by assumption. f_equal. destruct (image_renamed x y zs') as [e scope']. rewrite <- e.
    assert (il : sub_len (image_ zs') = len (later_ctx zs')) by (clear; induction zs' as [|A' zs' IH]; cbn [image_ sub_len later_ctx len]; [unfold start; cbn; now rewrite ids_len|now rewrite IH]).
    rewrite <- (proj1 (assoc (K := K))) by (rewrite il; exact inA). apply below. apply (subst_in (len (later_ctx zs'))); [rewrite il; exact inA|exact scope'].
Qed.
Theorem contraction_later : { l | contraction cell (later_ctx zs) (ind_labels P) = Some (later_base zs, later_kap zs, l) }.
Proof.
  eexists. unfold contraction, contract. rewrite run_later. cbn [kept image]. rewrite new_names.
  - rewrite (context_left _ _ _ _ inside (fun A _ => eq_refl)), (proj1 (image_renamed _ _ zs)). reflexivity.
  - intros i below. now rewrite numbered_keeps.
  - intros zs' _ A [front ->]. now rewrite place_kept.
Qed.
End Later.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Context (P : Ctx K) (B : Ty K) (a : Tm K).
Hypothesis wP : ok_ctx P. Hypothesis cB : of_cells B = true. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Local Notation D zs := (later_ctx P B a zs).
Local Notation base zs := (later_base cell P B a zs).
Local Notation kap zs := (later_kap cell P B a zs).
Lemma later_kap_ok zs : ok_ctx (D zs) -> ok_ctx (base zs) * ok_sub (base zs) (kap zs) (D zs).
Proof.
  induction zs as [|A zs IH]; intros w.
  - split; [exact wP|]. exact (start_ok cell T P B a wP cB dB da (refl_any cell T rows name_refl P B cB dB)).
  - cbn [later_ctx] in w. inversion w as [|? ? w1 t1]; subst. destruct (IH w1) as [wb k]. pose proof (ty_subst K T _ _ _ k (ctx_scope K T _ w1) _ t1) as t2. cbn [later_base later_kap later_ctx].
    assert (w2 : ok_ctx (extend (base zs) (subst_ty A (kap zs)))) by now constructor. split; [exact w2|]. constructor; [now apply wk_sub_any|]. rewrite <- (later_base_len cell P B a zs). apply last_ok.
Qed.
(* From d : A[κ] over what is left, a term of A at any arguments *)
Theorem later_ok zs A d : ok_ctx (D zs) -> of_cells A = true -> is_star A = false -> ok_ty (D zs) A -> ok_tm (base zs) d (subst_ty A (kap zs)) ->
  forall G s, ok_sub G s (D zs) -> { t & ok_tm G t (subst_ty A s) }.
Proof.
  intros w cA sA dA dd G s args. destruct (later_kap_ok zs w) as [wb k].
  destruct (contraction_later cell P B a (ctx_scope K T _ wP) (ty_scope K T _ _ dB) (tm_scope K T _ _ _ da) (tm_scope K T _ _ _ (refl_ok cell T rows name_refl P B a wP cB dB da)) zs (ctx_scope K T _ w)) as [l found].
  pose proof (pattern_any cell T rows name_refl _ A cA sA dA) as [good dp]. pose proof (ty_subst K T _ _ _ k (ctx_scope K T _ w) _ dA) as dA0.
  set (A0 := subst_ty A (kap zs)) in *. assert (cells : of_cells A0 = true) by (unfold A0; now rewrite of_cells_subst).
  destruct (sphere_ok T _ A0 cells dA0) as [[[wp tp] b] back]. destruct (sphere_subst A (kap zs)) as [e1 e2]. fold A0 in e1, e2. rewrite e1 in wp, tp, b. rewrite e2 in tp, back. pose proof (sub_length T _ _ _ b) as L.
  set (r := sub_extend (boundary A0) d). assert (dr : ok_sub (base zs) r (disk A)) by (unfold r, disk; constructor; [exact b|now rewrite back]).
  assert (er : subst_ty (generic A) r = A0) by (unfold r; rewrite (proj1 unused); [exact back|rewrite L; exact (ty_scope K T _ _ tp)]).
  assert (wdisk : ok_ctx (disk A)) by (unfold disk; now constructor).
  exists (former (cell (via_name false)) (via_ix (D zs) (ind_labels P) A (base zs) (disk A) (generic A) (pattern cell A) r) s).
  assert (not_star : eqb_ty K (same_name K T) A star = false) by (now destruct A).
  eapply (by_row T) with (r := {| premises := [is_ty (D zs) A; is_sub (base zs) (kap zs) (D zs); is_sub (base zs) r (disk A); is_tm (disk A) (pattern cell A) (generic A)]; arity := D zs; result := A |}); cbn [arity result premises]; [|exact dA|exact w| |exact args|reflexivity].
  - rewrite rows. unfold via_ix, coh_rows. cbn [coh_rows_with]. rewrite found, (proj1 (proj2 (proj2 (eqb_refl K (same_name K T) name_refl)))). fold A0. rewrite er, (proj1 (eqb_refl K (same_name K T) name_refl)), cA, not_star, good. reflexivity.
  - apply ok_and; [now constructor|]. apply ok_and; [now constructor|]. apply ok_and; [now constructor|]. apply ok_and; [now constructor|constructor].
Qed.
End Typed.
