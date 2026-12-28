(* Induction on c : a ≡_B y with later variables that depend on y and c, as one
   instance of the coherence rule. The context is Θ, y : B, c : a ≡ y, followed by
   any entries. c is contracted, and the entries that follow are kept. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractRun Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery.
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

Context (inP : ctx_in P = true) (inB : ty_in n B = true) (ina : tm_in n a = true) (inr : tm_in n (refl_ B a) = true).
(* What is left: Θ and the later entries *)
Definition left_ (zs : list (Ty K)) : list nat := seq 0 n ++ seq (S (S n)) (length zs).
Lemma left_at zs i : i < len (later_ctx zs) -> i <> n -> i <> S n -> index_in i (left_ zs) = if Nat.ltb i n then i else i - 2.
Proof.
  intros lt n1 n2. rewrite later_len in lt. unfold left_.
  assert (nd : NoDup (seq 0 n ++ seq (S (S n)) (length zs))).
  { apply NoDup_app; [apply seq_NoDup|apply seq_NoDup|]. intros x h1 h2. apply in_seq in h1, h2. lia. }
  assert (at_ : nth (if Nat.ltb i n then i else i - 2) (seq 0 n ++ seq (S (S n)) (length zs)) 0 = i).
  { destruct (Nat.ltb_spec i n) as [l1|l1]; [rewrite app_nth1, seq_nth by (rewrite ?length_seq; lia); lia|]. rewrite app_nth2, length_seq, seq_nth by (rewrite ?length_seq; lia). lia. }
  rewrite <- at_ at 1. apply index_nth; [exact nd|]. rewrite length_app, !length_seq. destruct (Nat.ltb_spec i n) as [l1|l1]; lia.
Qed.
Lemma later_kap_at zs i : i < len (later_ctx zs) -> sub_lookup (later_kap zs) i = if Nat.eqb i (S n) then refl_ B a else if Nat.eqb i n then a else var (if Nat.ltb i n then i else i - 2).
Proof.
  induction zs as [|A zs IH]; cbn [later_ctx later_kap].
  - unfold start, motive_ctx. cbn [len sub_lookup sub_len]. rewrite ids_len. intros lt. destruct (Nat.eqb_spec i (S n)) as [_|ne1]; [reflexivity|]. destruct (Nat.eqb_spec i n) as [_|ne2]; [reflexivity|]. rewrite ids_lookup. now rewrite (proj2 (Nat.ltb_lt i n)) by lia.
  - cbn [len]. intros lt. destruct (Nat.eq_dec i (len (later_ctx zs))) as [->|ne].
    + rewrite snoc_last by (now rewrite later_kap_len). rewrite later_len. destruct (Nat.eqb_spec (S (S n) + length zs) (S n)) as [e|_]; [lia|]. destruct (Nat.eqb_spec (S (S n) + length zs) n) as [e|_]; [lia|]. destruct (Nat.ltb_spec (S (S n) + length zs) n) as [l1|_]; [lia|]. f_equal. lia.
    + rewrite snoc_old by (rewrite later_kap_len; lia). apply IH. lia.
Qed.
Lemma later_c zs : lookup (later_ctx zs) (S n) = Some (eqv B a (var n)).
Proof. induction zs as [|A zs IH]; [exact (lookup_top (extend P B) _)|]. cbn [later_ctx]. now apply lookup_up. Qed.
Lemma context_left (k : Sub K) zs : ctx_in (later_ctx zs) = true -> (forall i, i < len (later_ctx zs) -> sub_lookup k i = sub_lookup (later_kap zs) i) ->
  context (map (fun x => subst_ty (entry (later_ctx zs) x) k) (left_ zs)) = later_base zs.
Proof.
  unfold left_. induction zs as [|A zs IH]; intros scope same.
  - cbn [length seq later_base later_ctx]. rewrite app_nil_r. rewrite (types_kept P inP).
    + apply context_entries.
    + intros i lt. rewrite same by (cbn; lia). rewrite later_kap_at by (cbn; lia). destruct (Nat.eqb_spec i (S n)) as [e|_]; [lia|]. destruct (Nat.eqb_spec i n) as [e|_]; [lia|]. now rewrite (proj2 (Nat.ltb_lt i n)).
    + intros x lt. unfold entry. now rewrite lookup_motive_P.
  - cbn [later_ctx ctx_in len later_base length] in *. apply andb_true_iff in scope as [scope inA]. rewrite seq_S, app_assoc, map_app. cbn [map]. rewrite context_snoc.
    assert (low : forall i, i < len (later_ctx zs) -> sub_lookup k i = sub_lookup (later_kap zs) i) by (intros i lt; rewrite same by lia; cbn [later_kap]; rewrite snoc_old by (now rewrite later_kap_len); reflexivity).
    rewrite <- (IH scope low). f_equal.
    + f_equal. apply map_ext_in. intros x hx. unfold entry. rewrite lookup_down; [reflexivity|]. rewrite later_len. apply in_app_iff in hx as [hx|hx]; apply in_seq in hx; lia.
    + unfold entry. rewrite <- (later_len zs), lookup_top. apply (agree_in _ _ _ low). exact inA.
Qed.
Theorem contraction_later zs : ctx_in (later_ctx zs) = true -> { l | contraction cell (marked (ind_labels P)) (later_ctx zs) = Some (later_base zs, later_kap zs, l) }.
Proof.
  intros inside. set (D := later_ctx zs) in *. set (chosen := marked (ind_labels P)). assert (LD : len D = S (S n) + length zs) by apply later_len.
  set (s := put (len D) n (S n) a (refl_ B a)).
  assert (go : reduce refl_ chosen (len D) D (ids (len D)) = Some s).
  { apply (one_step cell P B a inB ina).
    - apply later_c.
    - intros c lc. rewrite to_go_ok, ids_lookup. unfold chosen. rewrite marked_ind, Nat.eqb_eq. split; [now intros [h _]|]. intros ->. repeat split. exists B, a, (var n). apply later_c.
    - exact (end_fits cell P B a ina inr chosen (ind_fit cell P B a inB ina inr)). }
  assert (xs : filter (is_left s) (seq 0 (len D)) = left_ zs).
  { assert (lf : forall x, x < len D -> is_left s x = negb (Nat.eqb x n) && negb (Nat.eqb x (S n))) by (intros x hx; apply (put_left P (len D)); [exact hx|apply refl_no_var|exact (a_no P a ina)]).
    rewrite (filter_ext_in _ (fun x => negb (Nat.eqb x n) && negb (Nat.eqb x (S n)))) by (intros x hx; apply in_seq in hx; apply lf; lia).
    rewrite LD, Nat.add_comm, Nat.add_succ_r, Nat.add_succ_r, Nat.add_comm. change (S (S (n + length zs))) with (S (S n) + length zs). rewrite (seq_app (S (S n))), filter_app, !seq_S, !filter_app. cbn [plus filter]. rewrite !Nat.eqb_refl, andb_false_r. cbn [negb andb]. rewrite !app_nil_r. unfold left_. f_equal.
    - rewrite (filter_ext_in _ (fun _ => true)); [apply filter_true|]. intros x hx. apply in_seq in hx. destruct (Nat.eqb_spec x n) as [e|_]; [lia|]. destruct (Nat.eqb_spec x (S n)) as [e|_]; [lia|reflexivity].
    - rewrite (filter_ext_in _ (fun _ => true)); [apply filter_true|]. intros x hx. apply in_seq in hx. destruct (Nat.eqb_spec x n) as [e|_]; [lia|]. destruct (Nat.eqb_spec x (S n)) as [e|_]; [lia|reflexivity]. }
  eexists. unfold contraction. rewrite (contract_result refl_ chosen D s (left_ zs) go xs). cbn zeta.
  set (new := arguments _). assert (sl : sub_len s = len D) by apply put_len.
  assert (ne : forall i, i < n -> sub_lookup new i = var i) by (intros i lt; unfold new; rewrite lookup_list, left_at by (fold D; lia); now rewrite (proj2 (Nat.ltb_lt i n))).
  assert (ek : compose s new = later_kap zs).
  { apply sub_ext; [rewrite compose_len, later_kap_len; exact sl|]. rewrite compose_len, sl. intros i lt. rewrite compose_at by lia. rewrite later_kap_at by exact lt. unfold s. rewrite put_at by exact lt.
    destruct (Nat.eqb_spec i (S n)) as [_|n1]; [now apply (fix_tm P)|]. destruct (Nat.eqb_spec i n) as [_|n2]; [now apply (fix_tm P)|]. cbn [subst_tm]. unfold new. rewrite lookup_list by exact lt. f_equal. now apply left_at. }
  rewrite ek. unfold D. now rewrite (context_left (later_kap zs) zs inside (fun _ _ => eq_refl)).
Qed.
End Later.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Context (P : Ctx K) (B : Ty K) (a : Tm K).
Hypothesis wP : ok_ctx P. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Hypothesis lB : last_gaps B = true.
Local Notation D zs := (later_ctx P B a zs).
Local Notation base zs := (later_base cell P B a zs).
Local Notation kap zs := (later_kap cell P B a zs).
Lemma later_kap_ok zs : ok_ctx (D zs) -> ok_ctx (base zs) * ok_sub (base zs) (kap zs) (D zs).
Proof.
  induction zs as [|A zs IH]; intros w.
  - split; [exact wP|]. exact (start_ok cell T P B a wP dB da (refl_typed_at cell T P B a (refl_any cell T rows name_refl P B dB lB) (last_low B lB) dB da)).
  - cbn [later_ctx] in w. inversion w as [|? ? w1 t1]; subst. destruct (IH w1) as [wb k]. pose proof (ty_subst K T _ _ _ k (ctx_scope K T _ w1) _ t1) as t2. cbn [later_base later_kap later_ctx].
    assert (w2 : ok_ctx (extend (base zs) (subst_ty A (kap zs)))) by now constructor. split; [exact w2|]. constructor; [now apply wk_sub_any|]. rewrite <- (later_base_len cell P B a zs). apply last_ok.
Qed.
(* From d : A[κ] over what is left, a term of A at any arguments *)
Theorem later_ok zs A d : ok_ctx (D zs) -> is_star A = false -> ok_ty (D zs) A -> last_gaps A = true -> ok_tm (base zs) d (subst_ty A (kap zs)) ->
  forall G s, ok_sub G s (D zs) -> { t & ok_tm G t (subst_ty A s) }.
Proof.
  intros w sA dA lA dd G s args. destruct (later_kap_ok zs w) as [wb k].
  destruct (contraction_later cell P B a (ctx_scope K T _ wP) (ty_scope K T _ _ dB) (tm_scope K T _ _ _ da) (tm_scope K T _ _ _ (refl_ok cell T rows name_refl P B a wP dB lB da)) zs (ctx_scope K T _ w)) as [l found].
  pose proof (pattern_any cell T rows name_refl _ A sA dA lA) as [good dp]. pose proof (ty_subst K T _ _ _ k (ctx_scope K T _ w) _ dA) as dA0.
  set (A0 := subst_ty A (kap zs)) in *.
  destruct (sphere_ok T _ A0 dA0 (last_low _ (eq_trans (last_subst _ _) lA))) as [[[wp tp] b] back]. destruct (sphere_subst A (kap zs) (low_lists A (last_low A lA))) as [e1 e2]. fold A0 in e1, e2. rewrite e1 in wp, tp, b. rewrite e2 in tp, back. pose proof (sub_length T _ _ _ b) as L.
  set (r := sub_extend (boundary A0) d). assert (dr : ok_sub (base zs) r (disk A)) by (unfold r, disk; constructor; [exact b|now rewrite back]).
  assert (er : subst_ty (generic A) r = A0) by (unfold r; rewrite (proj1 unused); [exact back|rewrite L; exact (ty_scope K T _ _ tp)]).
  assert (wdisk : ok_ctx (disk A)) by (unfold disk; now constructor).
  exists (former (cell (via_name false)) (via_ix (D zs) (ind_labels P) A (base zs) (disk A) (generic A) (pattern cell A) r) s).
  assert (not_star : eqb_ty K (same_name K T) A star = false) by (now destruct A).
  eapply (by_row T) with (r := {| premises := [is_ty (D zs) A; is_sub (base zs) (kap zs) (D zs); is_sub (base zs) r (disk A); is_tm (disk A) (pattern cell A) (generic A)]; arity := D zs; result := A |}); cbn [arity result premises]; [|exact dA|exact w| |exact args|reflexivity].
  - pose proof (listed_one _ _ _ _ _ (later_c P B a zs)) as lC. change [S (len P)] with (ind_labels P) in lC. apply rows; [|reflexivity]. unfold via_ix, coh_rows. cbn [coh_rows_with]. rewrite found, (proj1 (proj2 (proj2 (eqb_refl K (same_name K T) name_refl)))). fold A0. rewrite er, (proj1 (eqb_refl K (same_name K T) name_refl)), not_star, lC, good. reflexivity.
  - apply ok_and; [now constructor|]. apply ok_and; [now constructor|]. apply ok_and; [now constructor|]. apply ok_and; [now constructor|constructor].
Qed.
End Typed.
