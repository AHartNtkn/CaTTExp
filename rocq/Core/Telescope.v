(* A closed context E whose first q entries are parameters, placed over a
   context P along a substitution v for the parameters. This is [instantiate]
   of Core/Brep.v. Here it is proved well formed, stable under substitution in
   P, and stable under maps of tables, for every E at once.

   So a notion that is a finite list of entries over given terms, such as a
   fibration over an object X (Core/FibData.v), is one closed context, and its
   "commuting with substitution" is not proved again for each notion. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Maps Core.Definitions Core.Brep.
Import ListNotations.

Section Raw.
Context {K : Type}.
Implicit Types (P Q E : Ctx K) (v s : Sub K).
Lemma extend_sub_len v n m : sub_len (extend_sub v n m) = sub_len v + m.
Proof. induction m; cbn [extend_sub sub_len]; lia. Qed.
Lemma extend_sub_in v n m k : sub_in k v = true -> n + m <= k -> sub_in k (extend_sub v n m) = true.
Proof.
  intros h. induction m as [|m IH]; intros le; cbn [extend_sub sub_in tm_in]; [exact h|]. rewrite IH by lia. now apply Nat.ltb_lt; lia.
Qed.
(* A term over the first entries does not see the ones that are added. *)
Lemma unused_more v n m :
  (forall A, ty_in (sub_len v) A = true -> subst_ty A (extend_sub v n m) = subst_ty A v) /\
  (forall t, tm_in (sub_len v) t = true -> subst_tm t (extend_sub v n m) = subst_tm t v) /\
  (forall r, sub_in (sub_len v) r = true -> compose r (extend_sub v n m) = compose r v).
Proof.
  induction m as [|m (IA & It & Ir)]; [now repeat split|]. cbn [extend_sub].
  assert (le : sub_len v <= sub_len (extend_sub v n m)) by (rewrite extend_sub_len; lia).
  repeat split; intros x h.
  - rewrite (proj1 unused) by exact (proj1 (in_more _ _ le) x h). auto.
  - rewrite (proj1 (proj2 unused)) by exact (proj1 (proj2 (in_more _ _ le)) x h). auto.
  - rewrite (proj2 (proj2 unused)) by exact (proj2 (proj2 (in_more _ _ le)) x h). auto.
Qed.
Lemma lookup_added v n m i : i < m -> sub_lookup (extend_sub v n m) (sub_len v + i) = var (n + i).
Proof.
  induction m as [|m IH]; [lia|]. intros below. cbn [extend_sub sub_lookup]. rewrite extend_sub_len.
  destruct (Nat.eqb_spec (sub_len v + i) (sub_len v + m)) as [e|other]; [f_equal; lia|]. apply IH. lia.
Qed.
Lemma extend_sub_compose v s p d k n : sub_len s = p -> sub_in p v = true -> k <= n ->
  compose (extend_sub v p k) (extend_sub s d n) = extend_sub (compose v s) d k.
Proof.
  intros <- inside. induction k as [|k IH]; intros le; cbn [extend_sub compose subst_tm].
  - now apply unused_more.
  - rewrite IH by lia. f_equal. apply lookup_added. lia.
Qed.
Lemma extend_ids n m : extend_sub (ids n) n m = @ids K (n + m).
Proof. induction m as [|m IH]; [now rewrite Nat.add_0_r|]. rewrite Nat.add_succ_r. cbn [extend_sub ids]. now rewrite IH. Qed.

Lemma instantiate_len P q v E : len (instantiate P q v E) = len P + (len E - q).
Proof.
  induction E as [|E IH A]; cbn [instantiate len]; [lia|]. destruct (Nat.leb_spec (S (len E)) q); [lia|]. cbn [len]. rewrite IH. lia.
Qed.
Lemma instantiate_nothing P q v E : len E <= q -> instantiate P q v E = P.
Proof. destruct E as [|E A]; [reflexivity|]. cbn [instantiate len]. intros le. now rewrite (proj2 (Nat.leb_le _ _) le). Qed.
Lemma instantiate_snoc P q v E A : q <= len E -> instantiate P q v (extend E A) = extend (instantiate P q v E) (subst_ty A (model P q v E)).
Proof. intros le. cbn [instantiate len]. now rewrite (proj2 (Nat.leb_gt _ _)) by lia. Qed.
Lemma take_all q E : len E <= q -> take q E = E.
Proof. destruct E as [|E A]; [reflexivity|]. cbn [take]. intros le. now rewrite (proj2 (Nat.leb_le _ _) le). Qed.
Lemma take_snoc q E A : q <= len E -> take q (extend E A) = take q E.
Proof. intros le. cbn [take len]. now rewrite (proj2 (Nat.leb_gt _ _)) by lia. Qed.
Lemma instantiate_in P q v E : ctx_in P = true -> ctx_in E = true -> sub_in (len P) v = true -> sub_len v = q -> ctx_in (instantiate P q v E) = true.
Proof.
  intros cP cE cv lv. induction E as [|E IH A]; [exact cP|]. cbn [ctx_in] in cE. apply andb_true_iff in cE as [cE cA].
  destruct (Nat.le_gt_cases (S (len E)) q) as [le|gt]; [now rewrite instantiate_nothing|]. rewrite instantiate_snoc by lia. cbn [ctx_in]. rewrite IH by exact cE.
  apply (proj1 (subst_in _)); unfold model.
  - rewrite extend_sub_len, lv. now replace (q + (len E - q)) with (len E) by lia.
  - rewrite instantiate_len. apply extend_sub_in; [|lia]. apply (proj2 (proj2 (in_more (len P) (len P + (len E - q)) ltac:(lia)))). exact cv.
Qed.

(* Substitution. For s : Q → P, the context over P pulled back along s is the
   context over Q along v[s]. The left side is the general form of "the new
   entries with s substituted". *)
Theorem instantiate_subst P Q q v s E : sub_len s = len P -> sub_in (len P) v = true -> sub_len v = q -> ctx_in E = true ->
  instantiate Q (len P) s (instantiate P q v E) = instantiate Q q (compose v s) E.
Proof.
  intros ls cv lv. induction E as [|E IH A]; intros cE; [now rewrite instantiate_nothing by reflexivity|].
  cbn [ctx_in] in cE. apply andb_true_iff in cE as [cE cA].
  destruct (Nat.le_gt_cases (S (len E)) q) as [le|gt].
  { rewrite (instantiate_nothing P), (instantiate_nothing Q q) by exact le. now apply instantiate_nothing. }
  rewrite (instantiate_snoc P), (instantiate_snoc Q q) by lia. rewrite instantiate_snoc by (rewrite instantiate_len; lia).
  rewrite IH by exact cE. f_equal. unfold model. rewrite instantiate_len.
  rewrite (proj1 assoc) by (rewrite extend_sub_len, lv; now replace (q + (len E - q)) with (len E) by lia).
  f_equal. replace (len P + (len E - q) - len P) with (len E - q) by lia. now apply extend_sub_compose.
Qed.
(* The generic element over P, moved along s, is the generic element over Q. *)
Theorem model_subst P Q q v s E : sub_len s = len P -> sub_in (len P) v = true ->
  compose (model P q v E) (model Q (len P) s (instantiate P q v E)) = model Q q (compose v s) E.
Proof.
  intros ls cv. unfold model. rewrite instantiate_len. replace (len P + (len E - q) - len P) with (len E - q) by lia. now apply extend_sub_compose.
Qed.
(* Over its own parameters nothing changes. *)
Theorem instantiate_self q E : q <= len E -> instantiate (take q E) q (ids q) E = E.
Proof.
  induction E as [|E IH A]; intros le; [reflexivity|]. destruct (Nat.eq_dec q (S (len E))) as [->|other].
  - rewrite instantiate_nothing, take_all; cbn [len]; auto.
  - cbn [len] in le. rewrite take_snoc, instantiate_snoc, IH by lia. f_equal. unfold model.
    assert (l : len (take q E) = q). { clear - le other. assert (q <= len E) as h by lia. clear le other. induction E as [|E IH B]; cbn [take len] in *; [lia|].
      destruct (Nat.leb_spec (S (len E)) q); cbn [len]; [lia|]. apply IH. lia. }
    rewrite l, extend_ids. apply subst_ids.
Qed.
End Raw.

(* Typing, for every table *)
Section Typed.
Context (K : Type) (T : table K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Lemma weaken_sub G s D A : ok_ctx (extend G A) -> ok_ctx D -> ok_sub G s D -> ok_sub (extend G A) s D.
Proof.
  intros wf wD d. pose proof (sub_scope K T _ _ _ d) as [inside _]. inversion wf; subst.
  assert (w : ok_sub (extend G A) (ids (len G)) G).
  { apply ids_into; [|assumption]. intros i B found. cbn [lookup]. pose proof (lookup_below G i B found). destruct (Nat.eqb_spec i (len G)); [lia|exact found]. }
  rewrite <- (proj2 (proj2 (subst_ids (len G))) s). apply (sub_subst K T G); auto; now apply (ctx_scope K T).
Qed.
Theorem instantiate_ok P q v E : ok_ctx P -> ok_ctx E -> q <= len E -> ok_sub P v (take q E) ->
  ok_ctx (instantiate P q v E) * ok_sub (instantiate P q v E) (model P q v E) E.
Proof.
  intros wP wE le dv. induction wE as [|E A wE IH dA].
  - cbn [len] in le. replace q with 0 in * by lia. now split.
  - destruct (Nat.eq_dec q (S (len E))) as [->|other].
    + rewrite instantiate_nothing by reflexivity. rewrite take_all in dv by reflexivity. unfold model. cbn [len]. rewrite Nat.sub_diag. now split.
    + cbn [len] in le. rewrite take_snoc in dv by lia. destruct (IH ltac:(lia) dv) as [wI dI]. rewrite instantiate_snoc by lia.
      assert (dB : ok_ty (instantiate P q v E) (subst_ty A (model P q v E))) by (apply (ty_subst K T E); [assumption|now apply (ctx_scope K T)|assumption]).
      assert (wB : ok_ctx (extend (instantiate P q v E) (subst_ty A (model P q v E)))) by now constructor.
      split; [exact wB|]. unfold model at 2. cbn [len]. replace (S (len E) - q) with (S (len E - q)) by lia. cbn [extend_sub]. constructor.
      * now apply weaken_sub.
      * constructor. cbn [lookup]. now rewrite instantiate_len, Nat.eqb_refl.
Qed.
End Typed.

(* Maps of tables *)
Section Mapped.
Context {K L : Type} (m : @table_map K L).
Lemma map_extend_sub v n k : map_sub m (extend_sub v n k) = extend_sub (map_sub m v) n k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [extend_sub map_sub map_tm]. now rewrite IH. Qed.
Theorem map_instantiate P q v E : map_ctx m (instantiate P q v E) = instantiate (map_ctx m P) q (map_sub m v) (map_ctx m E).
Proof.
  induction E as [|E IH A]; [reflexivity|]. cbn [instantiate map_ctx len]. rewrite map_len. destruct (Nat.leb (S (len E)) q); [reflexivity|].
  cbn [map_ctx]. now rewrite IH, (map_subst m), map_extend_sub, map_len.
Qed.
End Mapped.

(* Unfolding definitions does not change a thing in which every former, at any
   depth and inside indices too, has a row with as many entries as it has
   arguments. This is a computation, so it settles each closed context. *)
Section Rooted.
Context {K : Type} (T : table K).
Fixpoint rooted_ty (A : Ty K) : bool := match A with
  | star => true | arr B t u | eqv B t u => rooted_ty B && (rooted_tm t && rooted_tm u) | tformer _ _ _ => false end
with rooted_tm (t : Tm K) : bool := match t with
  | var _ => true | coh D A s => rooted_ctx D && (rooted_ty A && rooted_sub s)
  | former k ix s => match term_rows K T k ix with Some r => Nat.eqb (sub_len s) (len (arity r)) | None => false end && (rooted_data ix && rooted_sub s) end
with rooted_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => rooted_ctx G && rooted_ty A end
with rooted_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => rooted_sub s && rooted_tm t end
with rooted_data (d : Data K) : bool := match d with
  | d_nil => true | d_ctx G _ d => rooted_ctx G && rooted_data d | d_ty A d => rooted_ty A && rooted_data d
  | d_tm t d => rooted_tm t && rooted_data d | d_sub s d => rooted_sub s && rooted_data d end.
(* Substitution keeps this *)
Lemma rooted_at s i : rooted_sub s = true -> rooted_tm (sub_lookup s i) = true.
Proof. induction s as [|s IH t]; cbn [rooted_sub sub_lookup]; [reflexivity|]. intros h. apply andb_true_iff in h as [a b]. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Theorem rooted_subst :
  (forall A, rooted_ty A = true -> forall s, rooted_sub s = true -> rooted_ty (subst_ty A s) = true) /\
  (forall t, rooted_tm t = true -> forall s, rooted_sub s = true -> rooted_tm (subst_tm t s) = true) /\
  (forall G : Ctx K, True) /\ (forall r, rooted_sub r = true -> forall s, rooted_sub s = true -> rooted_sub (compose r s) = true) /\ (forall d : Data K, True).
Proof.
  apply syntax_data_ind; intros; try exact I; cbn [rooted_ty rooted_tm rooted_sub subst_ty subst_tm compose] in *; try discriminate; try reflexivity;
    try (now apply rooted_at); repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
    rewrite ?compose_len; repeat (apply andb_true_iff; split); auto.
Qed.
Context (defs : @definitions K) (apart : separate T defs).
Local Notation m := (unfold T defs).
Theorem rooted_fixed :
  (forall A, rooted_ty A = true -> map_ty m A = A) /\ (forall t, rooted_tm t = true -> map_tm m t = t) /\
  (forall G, rooted_ctx G = true -> map_ctx m G = G) /\ (forall s, rooted_sub s = true -> map_sub m s = s) /\
  (forall d, rooted_data d = true -> map_data m d = d).
Proof.
  apply syntax_data_ind; intros; cbn [rooted_ty rooted_tm rooted_ctx rooted_sub rooted_data] in *; try discriminate; try reflexivity;
    repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => specialize (H h) end;
    try (simpl; congruence).
  match goal with |- _ = former ?k ?d ?s => change (put_tm (tm_image m k d (map_data m d)) (map_sub m s) = former k d s) end.
  rewrite H, H0. destruct (term_rows K T k d) as [r|] eqn:found; [|discriminate]. apply Nat.eqb_eq in H1.
  rewrite (separate_itself T defs _ _ _ _ apart found). cbn [put_tm]. rewrite H1, Nat.eqb_refl. cbn [tm_in]. rewrite ids_in by lia. cbn [andb subst_tm]. now rewrite <- H1, compose_ids.
Qed.
End Rooted.
