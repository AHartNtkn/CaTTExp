(* Later entries after a contraction, from the row (con) alone. Over Θ, y : B, c : a ≡ y and
   any entries zs, whose types may name y and c, a term of A comes from one of A at a and
   refl_a over Θ and the entries there, and it is joined to that term at a and refl_a
   ([entries]). The induction is on the number of entries: the type Z of the first is a
   retract of its type at a and refl_a (Core/LaterPoint.v), so it can be put before y. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractPoint Core.ContractInduction Core.LaterPaths Core.LaterPoint.
Import ListNotations.

(* Lists of entries, the last first *)
Section Lists.
Context {K : Type} (T : table K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Fixpoint ext (G : Ctx K) (zs : list (Ty K)) : Ctx K := match zs with [] => G | A :: zs => extend (ext G zs) A end.
(* s, then the k variables from m on *)
Fixpoint up (m : nat) (s : Sub K) (k : nat) : Sub K := match k with 0 => s | S k => sub_extend (up m s k) (var (m + k)) end.
Fixpoint tsub (m : nat) (s : Sub K) (zs : list (Ty K)) : list (Ty K) := match zs with [] => [] | A :: zs => subst_ty A (up m s (length zs)) :: tsub m s zs end.
Lemma ext_len G zs : len (ext G zs) = len G + length zs. Proof. induction zs as [|A zs IH]; cbn [ext len length]; lia. Qed.
Lemma up_len m s k : sub_len (up m s k) = sub_len s + k. Proof. induction k as [|k IH]; cbn [up sub_len]; lia. Qed.
Lemma tsub_len m s zs : length (tsub m s zs) = length zs. Proof. induction zs; cbn [tsub length]; congruence. Qed.
Lemma ext_app G zs Z : ext G (zs ++ [Z]) = ext (extend G Z) zs. Proof. induction zs as [|A zs IH]; [reflexivity|]. cbn [app ext]. now rewrite IH. Qed.
Lemma up_app m s k : up m s (S k) = up (S m) (sub_extend s (var m)) k.
Proof. induction k as [|k IH]; [cbn [up]; now rewrite Nat.add_0_r|]. change (up m s (S (S k))) with (sub_extend (up m s (S k)) (var (m + S k))). rewrite IH. cbn [up]. do 2 f_equal. lia. Qed.
Lemma tsub_app m s zs Z : tsub m s (zs ++ [Z]) = tsub (S m) (sub_extend s (var m)) zs ++ [subst_ty Z s].
Proof. induction zs as [|A zs IH]; [reflexivity|]. cbn [app tsub]. rewrite IH, length_app, Nat.add_1_r, up_app. reflexivity. Qed.
Lemma up_ids n k : up n (ids n) k = ids (n + k). Proof. induction k as [|k IH]; cbn [up]; [now rewrite Nat.add_0_r|]. now rewrite IH, Nat.add_succ_r. Qed.
Lemma compose_up m s m' t k : sub_in m s = true -> sub_len t = m -> compose (up m s k) (up m' t k) = up m' (compose s t) k.
Proof.
  intros i l. induction k as [|k IH]; [reflexivity|]. cbn [up compose subst_tm]. f_equal.
  - rewrite <- IH. apply unused. rewrite up_len, l. clear IH. induction k as [|k IH]; cbn [up sub_in tm_in]; [now rewrite Nat.add_0_r|]. rewrite Nat.add_succ_r. rewrite (proj2 (proj2 (in_more _ _ (Nat.le_succ_diag_r _))) _ IH). cbn [andb]. apply Nat.ltb_lt. lia.
  - apply sub_last. rewrite up_len. lia.
Qed.
Lemma ty_up A n m s m' t k : ty_in (n + k) A = true -> sub_len s = n -> sub_in m s = true -> sub_len t = m -> subst_ty (subst_ty A (up m s k)) (up m' t k) = subst_ty A (up m' (compose s t) k).
Proof. intros i l j e. rewrite (proj1 assoc) by (now rewrite up_len, l). now rewrite compose_up. Qed.
Lemma tm_up A n m s m' t k : tm_in (n + k) A = true -> sub_len s = n -> sub_in m s = true -> sub_len t = m -> subst_tm (subst_tm A (up m s k)) (up m' t k) = subst_tm A (up m' (compose s t) k).
Proof. intros i l j e. rewrite (proj1 (proj2 assoc)) by (now rewrite up_len, l). now rewrite compose_up. Qed.
Lemma tsub_up G zs m s m' t : ctx_in (ext G zs) = true -> sub_len s = len G -> sub_in m s = true -> sub_len t = m -> tsub m' t (tsub m s zs) = tsub m' (compose s t) zs.
Proof.
  intros i l j e. induction zs as [|A zs IH]; [reflexivity|]. cbn [ext ctx_in] in i. apply andb_true_iff in i as [i h]. cbn [tsub]. rewrite tsub_len, (IH i). f_equal.
  apply (ty_up A (len G)); auto. now rewrite ext_len in h.
Qed.
Lemma tsub_ids G zs : ctx_in (ext G zs) = true -> tsub (len G) (ids (len G)) zs = zs.
Proof. induction zs as [|A zs IH]; [reflexivity|]. cbn [ext ctx_in tsub]. intros h. apply andb_true_iff in h as [i h]. rewrite (IH i), up_ids. f_equal. apply subst_ids. Qed.
Lemma ty_ids n k (A : Ty K) : subst_ty A (up n (ids n) k) = A. Proof. rewrite up_ids. apply subst_ids. Qed.
Lemma tm_ids n k (A : Tm K) : subst_tm A (up n (ids n) k) = A. Proof. rewrite up_ids. apply (subst_ids (n + k)). Qed.
Lemma up_ok G s P zs : ok_ctx P -> ok_ctx G -> ok_sub G s P -> ok_ctx (ext P zs) -> ok_ctx (ext G (tsub (len G) s zs)) * ok_sub (ext G (tsub (len G) s zs)) (up (len G) s (length zs)) (ext P zs).
Proof.
  intros wP w ds. induction zs as [|A zs IH]; [now split|]. cbn [ext tsub up length]. intros h. inversion h as [|? ? h1 h2]; subst. destruct (IH h1) as [i j].
  assert (t : ok_ty (ext G (tsub (len G) s zs)) (subst_ty A (up (len G) s (length zs)))) by exact (ty_at T _ _ _ _ h1 h2 j).
  assert (w2 : ok_ctx (extend (ext G (tsub (len G) s zs)) (subst_ty A (up (len G) s (length zs))))) by now constructor.
  split; [exact w2|]. constructor; [now apply wk_sub_any|]. replace (len G + length zs) with (len (ext G (tsub (len G) s zs))) by (now rewrite ext_len, tsub_len). apply last_ok.
Qed.
Lemma over_ctx G s P zs : ok_ctx P -> ok_ctx G -> ok_sub G s P -> ok_ctx (ext P zs) -> ok_ctx (ext G (tsub (len G) s zs)).
Proof. intros a b c d. exact (fst (up_ok G s P zs a b c d)). Qed.
Lemma over_ty G s P zs A : ok_ctx P -> ok_ctx G -> ok_sub G s P -> ok_ctx (ext P zs) -> ok_ty (ext P zs) A -> ok_ty (ext G (tsub (len G) s zs)) (subst_ty A (up (len G) s (length zs))).
Proof. intros a b c d e. exact (ty_at T _ _ _ _ d e (snd (up_ok G s P zs a b c d))). Qed.
Lemma over_tm G s P zs t A : ok_ctx P -> ok_ctx G -> ok_sub G s P -> ok_ctx (ext P zs) -> ok_tm (ext P zs) t A ->
  ok_tm (ext G (tsub (len G) s zs)) (subst_tm t (up (len G) s (length zs))) (subst_ty A (up (len G) s (length zs))).
Proof. intros a b c d e. exact (tm_at T _ _ _ _ _ d e (snd (up_ok G s P zs a b c d))). Qed.
Lemma two_z Q G1 G2 s t zs : ok_ctx (ext Q zs) -> ok_sub G1 s Q -> ok_sub G2 t G1 -> tsub (len G2) t (tsub (len G1) s zs) = tsub (len G2) (compose s t) zs.
Proof. intros w a b. apply (tsub_up Q); [exact (ctx_scope K T _ w)|exact (sub_length T _ _ _ a)|exact (scope_sub T _ _ _ _ a (le_n _))|exact (sub_length T _ _ _ b)]. Qed.
Lemma two_T Q G1 G2 s t zs A k : ok_ty (ext Q zs) A -> length zs = k -> ok_sub G1 s Q -> ok_sub G2 t G1 -> subst_ty (subst_ty A (up (len G1) s k)) (up (len G2) t k) = subst_ty A (up (len G2) (compose s t) k).
Proof. intros d <- a b. apply (ty_up A (len Q)); [rewrite <- ext_len; exact (ty_scope K T _ _ d)|exact (sub_length T _ _ _ a)|exact (scope_sub T _ _ _ _ a (le_n _))|exact (sub_length T _ _ _ b)]. Qed.
Lemma two_t Q G1 G2 s t zs p A k : ok_tm (ext Q zs) p A -> length zs = k -> ok_sub G1 s Q -> ok_sub G2 t G1 -> subst_tm (subst_tm p (up (len G1) s k)) (up (len G2) t k) = subst_tm p (up (len G2) (compose s t) k).
Proof. intros d <- a b. apply (tm_up p (len Q)); [rewrite <- ext_len; exact (tm_scope K T _ _ _ d)|exact (sub_length T _ _ _ a)|exact (scope_sub T _ _ _ _ a (le_n _))|exact (sub_length T _ _ _ b)]. Qed.
Lemma eqv_ends G e X x y : ok_ctx G -> ok_tm G e (eqv X x y) -> ok_tm G x X * ok_tm G y X.
Proof. intros w d. apply (typed_type K T _ _ _ w) in d. now inversion d. Qed.
Context (fine : Ty K -> bool) (fine_subst : forall A s, fine (subst_ty A s) = fine A).
Lemma tsub_fine m s zs : forallb fine (tsub m s zs) = forallb fine zs. Proof. induction zs as [|A zs IH]; [reflexivity|]. cbn [tsub forallb]. now rewrite fine_subst, IH. Qed.
End Lists.

Section Entries.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall co ix r, coh_rows cell (same_name K T) (con_name co) ix = Some r -> term_rows K T (cell (con_name co)) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell). Local Notation start := (start cell).
(* The types at which refl is typed, and moves with a substitution *)
Context (fine : Ty K -> bool) (fine_subst : forall A s, fine (subst_ty A s) = fine A) (fine_eqv : forall A a b, fine (eqv A a b) = fine A) (fine_star : fine star = true)
  (refl_fine : forall G A a, ok_ctx G -> ok_ty G A -> fine A = true -> ok_tm G a A -> ok_tm G (refl_ A a) (eqv A a a))
  (refl_move : forall G A a s, ok_ty G A -> fine A = true -> subst_tm (refl_ A a) s = refl_ (subst_ty A s) (subst_tm a s)).

Ltac isfine := rewrite ?fine_eqv, ?fine_subst, ?fine_eqv; assumption.
Ltac mv A a s := let h := fresh in eassert (h : ok_ty _ A) by eassumption; rewrite (refl_move _ A a s h) by isfine; clear h.
Ltac nf := subst_nf mv. Ltac fit H := fit_by mv H. Ltac give H := give_by mv H.

Local Notation retr := (retr T). Local Notation undone := (undone T).
Local Notation tm_at := (tm_at T). Local Notation ty_at := (ty_at T). Local Notation snoc := (snoc T). Local Notation ids_sub := (ids_sub T). Local Notation pair_facts := (pair_facts T). Local Notation ext_facts := (ext_facts T).
Local Notation undone_at := (undone_at T). Local Notation retr_at := (retr_at T).
Local Notation elim := (elim cell T rows name_refl fine refl_fine refl_move). Local Notation eqv_trans := (eqv_trans cell T rows name_refl fine refl_fine refl_move).
Local Notation cong_here := (cong_here cell T rows name_refl fine fine_subst refl_fine refl_move). Local Notation undone_trans := (undone_trans cell T rows name_refl fine fine_subst refl_fine refl_move).
Local Notation retr_path := (retr_path cell T rows name_refl fine fine_subst refl_fine refl_move).
Local Notation retr_point := (retr_point cell T rows name_refl fine fine_subst fine_eqv refl_fine refl_move).
Local Notation at_ s y c := (sub_extend (sub_extend s y) c).

Lemma retr_first P B a Z : ok_ctx P -> ok_ty P B -> fine B = true -> ok_tm P a B -> ok_ty (pair_ctx true P B a) Z -> fine Z = true -> retr (pair_ctx true P B a) Z (subst_ty Z (start P B a)).
Proof.
  intros wP dB fB da dZ fZ. destruct (is_star Z) eqn:sZ; [|now apply retr_point].
  assert (Z = star) as -> by (now destruct Z). assert (wM : ok_ctx (pair_ctx true P B a)) by now apply pair_ok.
  destruct (ext_facts _ _ wM dZ) as [[[w1 i1] l1] t1]. set (n := len (pair_ctx true P B a)) in *. exists (var n), (var n), (refl_ star (var n)). repeat split; auto.
  apply (cast_tm T _ _ _ (eqv star (var n) (var n)) _ (refl_fine _ star (var n) w1 t1 fZ l1) eq_refl). cbn [subst_tm]. now rewrite sub_last by apply ids_len.
Qed.

(* A term of A over y, c and k later entries, and its value at a and refl_a *)
Definition holds k := forall P B a zs A d, length zs = k -> ok_ctx P -> ok_ty P B -> fine B = true -> ok_tm P a B ->
  ok_ctx (ext (pair_ctx true P B a) zs) -> forallb fine zs = true -> is_star A = false -> ok_ty (ext (pair_ctx true P B a) zs) A -> fine A = true ->
  ok_tm (ext P (tsub (len P) (start P B a) zs)) d (subst_ty A (up (len P) (start P B a) k)) ->
  { p & (ok_tm (ext (pair_ctx true P B a) zs) p A *
    { b & ok_tm (ext P (tsub (len P) (start P B a) zs)) b (eqv (subst_ty A (up (len P) (start P B a) k)) (subst_tm p (up (len P) (start P B a) k)) d) })%type }.

Section Step.
Context (k : nat) (IH : holds k).
Context (P : Ctx K) (B : Ty K) (a : Tm K) (Z : Ty K) (zs : list (Ty K)) (A : Ty K) (d : Tm K).
Local Notation n := (len P). Local Notation M := (pair_ctx true P B a). Local Notation Q := (extend M Z). Local Notation st := (start P B a). Local Notation Z0 := (subst_ty Z st).
Context (lz : length zs = k) (wP : ok_ctx P) (dB : ok_ty P B) (fB : fine B = true) (da : ok_tm P a B) (dZ : ok_ty M Z) (fZ : fine Z = true)
  (w : ok_ctx (ext Q zs)) (fzs : forallb fine zs = true) (sA : is_star A = false) (dA : ok_ty (ext Q zs) A) (fA : fine A = true)
  (dd : ok_tm (ext (extend P Z0) (tsub (S n) (sub_extend st (var n)) zs)) d (subst_ty A (up (S n) (sub_extend st (var n)) k))).
Context (f b h : Tm K) (df : ok_tm Q f Z0) (db : ok_tm (extend M Z0) b Z) (dh : ok_tm Q h (eqv Z (subst_tm b (sub_extend (ids (len M)) f)) (var (len M)))).

Lemma step_facts : ok_ctx M * ok_ctx Q * ok_ty P Z0 * ok_ctx (extend P Z0) * ok_sub P st M * ok_sub (extend P Z0) (sub_extend st (var n)) Q * ok_sub M (ids n) P * ok_sub Q (ids (S (S n))) M * ok_sub Q (ids n) P.
Proof.
  assert (wM : ok_ctx M) by now apply pair_ok. assert (ra : ok_tm P (refl_ B a) (eqv B a a)) by now apply refl_fine.
  assert (ds : ok_sub P st M) by exact (point_sub cell T true P B a wP dB da ra). assert (tZ : ok_ty P Z0) by exact (ty_at _ _ _ _ wM dZ ds).
  destruct (ext_facts _ _ wP tZ) as [[[w1 i1] l1] t1]. destruct (ext_facts _ _ wM dZ) as [[[w2 i2] l2] t2]. destruct (pair_facts true P B a wP dB da) as [[[[[_ iD] _] _] _] _].
  repeat split; auto; [|]. - apply snoc; [now apply wk_sub_any|exact l1]. - now apply wk_sub_any.
Qed.
Local Notation b0 := (subst_tm b (sub_extend st (var n))). Local Notation f0 := (subst_tm f (sub_extend st (var n))).
(* z moved to y and c and back *)
Local Notation bf := (subst_tm b (sub_extend (ids (S (S n))) f)).
Local Notation P1 := (extend P Z0). Local Notation M1 := (pair_ctx true P1 B a). Local Notation s1 := (sub_extend (at_ (ids n) (var (S n)) (var (S (S n)))) (subst_tm b (sub_extend (at_ (ids n) (var (S n)) (var (S (S n)))) (var n)))).
Lemma facts1 : ok_ty P1 B * ok_tm P1 a B * ok_ctx M1 * ok_sub M1 s1 Q * ok_tm P1 b0 Z0 * ok_tm P1 f0 Z0 * ok_sub P1 (sub_extend (ids n) b0) P1.
Proof.
  destruct step_facts as [[[[[[[[wM wQ] tZ] w1] ds] dz] iP] iM] iQ]. destruct (ext_facts _ _ wP tZ) as [[[_ i1] l1] t1].
  assert (tB1 : ok_ty P1 B) by now apply wk_ty. assert (ta1 : ok_tm P1 a B) by now apply wk_tm. assert (wM1 : ok_ctx M1) by now apply pair_ok.
  destruct (pair_facts true P1 B a w1 tB1 ta1) as [[[[[_ iD] vD] cD] tD] uD]. cbn [len] in iD, vD, cD.
  assert (iD1 : ok_sub M1 (ids n) P) by (inversion iD; assumption). assert (lD : ok_tm M1 (var n) Z0) by (inversion iD as [|? ? ? ? ? _ k0]; subst; fit k0).
  assert (sM : ok_sub M1 (at_ (ids n) (var (S n)) (var (S (S n)))) M) by (apply (pair_sub T true); auto; ids_off; auto).
  assert (wb : ok_ctx (extend M Z0)). { constructor; [exact wM|]. unfold pair_ctx in *. inversion wM; subst. apply wk_ty; [assumption|]. now apply wk_ty. }
  assert (ds1 : ok_sub P1 st M) by now apply wk_sub_any.
  assert (d0 : ok_tm P1 b0 Z0). { fit (tm_at _ _ _ P1 (sub_extend st (var n)) wb db ltac:(apply snoc; [exact ds1|fit l1])). }
  assert (d1 : ok_tm P1 f0 Z0). { fit (tm_at _ _ _ P1 (sub_extend st (var n)) wQ df dz). }
  repeat split; auto.
  - apply snoc; [exact sM|]. fit (tm_at _ _ _ M1 (sub_extend (at_ (ids n) (var (S n)) (var (S (S n)))) (var n)) wb db ltac:(apply snoc; [exact sM|fit lD])).
  - apply snoc; [exact i1|now ids_off].
Qed.
(* z put before y *)
Lemma first_ : { p1 & (ok_tm (ext M1 (tsub (len M1) s1 zs)) p1 (subst_ty A (up (len M1) s1 k)) *
  { e & ok_tm (ext P1 (tsub (len P1) (sub_extend st b0) zs)) e (eqv (subst_ty A (up (len P1) (sub_extend st b0) k)) (subst_tm p1 (up (len P1) (start P1 B a) k)) (subst_tm d (up (len P1) (sub_extend (ids n) b0) k))) })%type }.
Proof.
  destruct step_facts as [[[[[[[[wM wQ] tZ] w1] ds] dz] iP] iM] iQ]. destruct facts1 as [[[[[[tB1 ta1] wM1] ds1] d0] d1] db1].
  assert (st1 : ok_sub P1 (start P1 B a) M1) by exact (point_sub cell T true P1 B a w1 tB1 ta1 ltac:(now apply refl_fine)).
  assert (e1 : compose s1 (start P1 B a) = sub_extend st b0) by (nf; reflexivity).
  assert (e2 : compose (sub_extend st (var n)) (sub_extend (ids n) b0) = sub_extend st b0) by (nf; reflexivity).
  assert (wz := over_ctx T P1 _ Q zs wQ w1 dz w).
  pose proof (over_tm T P1 _ P1 _ _ _ w1 w1 db1 wz dd) as dd1. rewrite tsub_len, lz in dd1.
  change (S n) with (len P1) in dd1. rewrite (two_z T Q P1 P1 _ _ zs w dz db1), (two_T T Q P1 P1 _ _ zs A k dA lz dz db1), e2 in dd1.
  destruct (IH P1 B a (tsub (len M1) s1 zs) (subst_ty A (up (len M1) s1 k)) (subst_tm d (up (len P1) (sub_extend (ids n) b0) k))) as [p1 [dp1 [e de]]]; auto.
  - now rewrite tsub_len.
  - exact (over_ctx T M1 _ Q zs wQ wM1 ds1 w).
  - now rewrite (tsub_fine fine fine_subst).
  - now destruct A.
  - rewrite <- lz. exact (over_ty T M1 _ Q zs A wQ wM1 ds1 w dA).
  - now rewrite fine_subst.
  - rewrite (two_z T Q M1 P1 _ _ zs w ds1 st1), (two_T T Q M1 P1 _ _ zs A k dA lz ds1 st1), e1. exact dd1.
  - exists p1. split; [exact dp1|]. exists e. rewrite (two_z T Q M1 P1 _ _ zs w ds1 st1), (two_T T Q M1 P1 _ _ zs A k dA lz ds1 st1), e1 in de. exact de.
Qed.
(* and z back *)
Local Notation M2 := (pair_ctx true Q Z bf). Local Notation s2 := (sub_extend (ids (S (S n))) (var (S (S (S n))))). Local Notation t1 := (at_ (sub_extend (ids n) f) (var n) (var (S n))).
Lemma facts2 : ok_tm Q bf Z * ok_ty Q Z * ok_ctx M2 * ok_sub M2 s2 Q * ok_sub Q t1 M1 * ok_sub Q (start Q Z bf) M2 * ok_sub Q (sub_extend (ids (S (S n))) bf) Q.
Proof.
  destruct step_facts as [[[[[[[[wM wQ] tZ] w1] ds] dz] iP] iM] iQ]. destruct facts1 as [[[[[[tB1 ta1] wM1] ds1] d0] d1] db1].
  destruct (pair_facts true P B a wP dB da) as [[[[[_ _] vM] cM] _] _]. destruct (ext_facts _ _ wM dZ) as [[[_ _] lQ] tZQ].
  assert (wb : ok_ctx (extend M Z0)). { constructor; [exact wM|]. unfold pair_ctx in *. inversion wM; subst. apply wk_ty; [assumption|]. now apply wk_ty. }
  assert (dbf : ok_tm Q bf Z). { fit (tm_at _ _ _ Q (sub_extend (ids (S (S n))) f) wb db ltac:(apply snoc; [exact iM|fit df])). }
  assert (wM2 : ok_ctx M2) by now apply pair_ok. destruct (pair_facts true Q Z bf wQ tZQ dbf) as [[[[[_ iE] vE] cE] _] _]. cbn [len pair_ctx] in iE, vE, cE.
  assert (iME : ok_sub M2 (ids (S (S n))) M) by (inversion iE; assumption).
  repeat split; auto.
  - apply snoc; [exact iME|now ids_off].
  - apply (pair_sub T true); auto; [apply snoc; [exact iQ|now ids_off]|..].
    + fit (wk_tm T M Z (var n) B wM vM).
    + fit (wk_tm T M Z (var (S n)) _ wM cM).
  - exact (point_sub cell T true Q Z bf wQ tZQ dbf ltac:(now apply refl_fine)).
  - apply snoc; [exact iM|now ids_off].
Qed.
Lemma second_ p1 : ok_tm (ext M1 (tsub (len M1) s1 zs)) p1 (subst_ty A (up (len M1) s1 k)) ->
  { p2 & (ok_tm (ext M2 (tsub (len M2) s2 zs)) p2 (subst_ty A (up (len M2) s2 k)) *
  { e & ok_tm (ext Q (tsub (len Q) (sub_extend (ids (S (S n))) bf) zs)) e (eqv (subst_ty A (up (len Q) (sub_extend (ids (S (S n))) bf) k)) (subst_tm p2 (up (len Q) (start Q Z bf) k)) (subst_tm p1 (up (len Q) t1 k))) })%type }.
Proof.
  intros dp1. destruct step_facts as [[[[[[[[wM wQ] tZ] w1] ds] dz] iP] iM] iQ]. destruct facts1 as [[[[[[tB1 ta1] wM1] ds1] d0] d1] db1]. destruct facts2 as [[[[[[dbf tZQ] wM2] ds2] dt1] st2] dbq].
  assert (e1 : compose s1 t1 = sub_extend (ids (S (S n))) bf) by (nf; reflexivity).
  assert (e2 : compose s2 (start Q Z bf) = sub_extend (ids (S (S n))) bf) by (nf; reflexivity).
  assert (wz := over_ctx T M1 _ Q zs wQ wM1 ds1 w).
  pose proof (over_tm T Q _ M1 _ _ _ wM1 wQ dt1 wz dp1) as dd1. rewrite tsub_len, lz in dd1.
  rewrite (two_z T Q M1 Q _ _ zs w ds1 dt1), (two_T T Q M1 Q _ _ zs A k dA lz ds1 dt1), e1 in dd1.
  destruct (IH Q Z bf (tsub (len M2) s2 zs) (subst_ty A (up (len M2) s2 k)) (subst_tm p1 (up (len Q) t1 k))) as [p2 [dp2 [e de]]]; auto.
  - now rewrite tsub_len.
  - exact (over_ctx T M2 _ Q zs wQ wM2 ds2 w).
  - now rewrite (tsub_fine fine fine_subst).
  - now destruct A.
  - rewrite <- lz. exact (over_ty T M2 _ Q zs A wQ wM2 ds2 w dA).
  - now rewrite fine_subst.
  - rewrite (two_z T Q M2 Q _ _ zs w ds2 st2), (two_T T Q M2 Q _ _ zs A k dA lz ds2 st2), e2. exact dd1.
  - exists p2. split; [exact dp2|]. exists e. rewrite (two_z T Q M2 Q _ _ zs w ds2 st2), (two_T T Q M2 Q _ _ zs A k dA lz ds2 st2), e2 in de. exact de.
Qed.
Local Notation w0 := (sub_extend st (var n)).
(* The term over Q, and its value at the point *)
Lemma step_ : { p & (ok_tm (ext Q zs) p A * { e & ok_tm (ext P1 (tsub (len P1) (sub_extend st (var n)) zs)) e (eqv (subst_ty A (up (len P1) (sub_extend st (var n)) k)) (subst_tm p (up (len P1) (sub_extend st (var n)) k)) d) })%type }.
Proof.
  destruct first_ as [p1 [dp1 [b1 db1]]]. destruct (second_ p1 dp1) as [p2 [dp2 [b2 db2]]].
  destruct step_facts as [[[[[[[[wM wQ] tZ] w1] ds] dz] iP] iM] iQ]. destruct facts1 as [[[[[[tB1 ta1] wM1] ds1] d0] d1] dbz]. destruct facts2 as [[[[[[dbf tZQ] wM2] ds2] dt1] st2] dbq].
  assert (iq : ok_sub Q (ids (S (S (S n)))) Q) by exact (ids_sub _ wQ). destruct (ext_facts _ _ wM dZ) as [[[_ _] lQ] _]. cbn [len pair_ctx] in lQ.
  (* z' = z *)
  assert (du : ok_sub Q (at_ (ids (S (S (S n)))) (var (S (S n))) h) M2) by (apply (pair_sub T true); auto; now ids_off).
  assert (e1 : compose s2 (at_ (ids (S (S (S n)))) (var (S (S n))) h) = ids (S (S (S n)))) by (nf; reflexivity).
  assert (w2z := over_ctx T M2 _ Q zs wQ wM2 ds2 w).
  pose proof (over_tm T Q _ M2 _ _ _ wM2 wQ du w2z dp2) as dp. rewrite tsub_len, lz in dp.
  rewrite (two_z T Q M2 Q _ _ zs w ds2 du), (two_T T Q M2 Q _ _ zs A k dA lz ds2 du), e1 in dp.
  change (S (S (S n))) with (len Q) in dp. rewrite ty_ids, (tsub_ids Q zs (ctx_scope K T _ w)) in dp.
  exists (subst_tm p2 (up (len Q) (at_ (ids (len Q)) (var (S (S n))) h) k)). split; [exact dp|].
  set (b00 := subst_tm b (sub_extend st f0)).
  assert (db0 : ok_tm P1 b00 Z0) by (unfold b00; fit (tm_at _ _ _ _ _ wQ dbf dz)). assert (tZ1 : ok_ty P1 Z0) by now apply wk_ty. assert (fZ0 : fine Z0 = true) by now rewrite fine_subst.
  set (M3 := pair_ctx true P1 Z0 b00). set (s3 := sub_extend st (var (S n))). set (s4 := sub_extend st b00).
  destruct (pair_facts true P1 Z0 b00 w1 tZ1 db0) as [[[[[wM3 i3] v3] c3] t3] u3]. cbn [len] in i3, v3, c3. fold M3 in wM3, i3, v3, c3, t3, u3.
  assert (iP3 : ok_sub M3 (ids n) P) by (inversion i3; assumption). assert (l3 : ok_tm M3 (var n) Z0) by (inversion i3 as [|? ? ? ? ? _ k0]; subst; fit k0).
  assert (ds' : ok_sub M3 st M). { pose proof (sub_subst K T _ _ _ iP3 (ctx_scope K T _ wP) _ _ ds (ctx_scope K T _ wM)) as k0. now rewrite (proj2 (proj2 (subst_ids _))) in k0. }
  assert (d3 : ok_sub M3 s3 Q) by (apply snoc; [exact ds'|exact v3]).
  assert (dv : ok_sub M3 (at_ w0 (var (S n)) (var (S (S n)))) M2).
  { apply (pair_sub T true); auto; [apply snoc; [exact ds'|exact l3]|..].
    - fit v3.
    - unfold b00 in c3. fit c3. }
  assert (dw : ok_sub M3 (sub_extend (ids n) (var (S n))) P1) by (apply snoc; [exact iP3|now ids_off]).
  assert (ds3 : ok_sub P1 (start P1 Z0 b00) M3) by exact (point_sub cell T true P1 Z0 b00 w1 tZ1 db0 ltac:(now apply refl_fine)).
  (* the two values at the point, joined *)
  assert (g1 : compose (sub_extend (ids (S (S n))) bf) w0 = s4) by (unfold s4, b00; nf; reflexivity).
  assert (g2 : compose (start Q Z bf) w0 = compose (at_ w0 (var (S n)) (var (S (S n)))) (start P1 Z0 b00)) by (unfold b00; nf; reflexivity).
  assert (dy : ok_sub P1 (sub_extend (ids n) f0) P1) by (apply snoc; [now apply ext_facts|now ids_off]).
  assert (g3 : compose (sub_extend st b0) (sub_extend (ids n) f0) = s4) by (unfold s4, b00; nf; reflexivity).
  assert (g4 : compose (start P1 B a) (sub_extend (ids n) f0) = compose t1 w0) by (nf; reflexivity).
  assert (g5 : compose (sub_extend (ids n) b0) (sub_extend (ids n) f0) = compose (sub_extend (ids n) (var (S n))) (start P1 Z0 b00)) by (unfold b00; nf; reflexivity).
  assert (db4 : ok_sub P1 (sub_extend st b0) Q) by (apply snoc; [inversion dz; assumption|exact d0]).
  assert (h1 := over_tm T P1 w0 Q _ _ _ wQ w1 dz (over_ctx T Q _ Q zs wQ wQ dbq w) db2). rewrite tsub_len, lz in h1. cbn [subst_ty] in h1.
  assert (h2 := over_tm T P1 _ P1 _ _ _ w1 w1 dy (over_ctx T P1 _ Q zs wQ w1 db4 w) db1). rewrite tsub_len, lz in h2. cbn [subst_ty] in h2.
  assert (w1z := over_ctx T M1 _ Q zs wQ wM1 ds1 w). assert (l1 : length (tsub (len M1) s1 zs) = k) by now rewrite tsub_len. assert (l2 : length (tsub (len M2) s2 zs) = k) by now rewrite tsub_len.
  assert (l0 : length (tsub (len P1) w0 zs) = k) by now rewrite tsub_len.
  assert (st1 : ok_sub P1 (start P1 B a) M1) by exact (point_sub cell T true P1 B a w1 tB1 ta1 ltac:(now apply refl_fine)).
  rewrite (two_z T Q Q P1 _ _ zs w dbq dz), (two_T T Q Q P1 _ _ zs A k dA lz dbq dz), (two_t T M2 Q P1 _ _ _ p2 _ k dp2 l2 st2 dz), (two_t T M1 Q P1 _ _ _ p1 _ k dp1 l1 dt1 dz), g1, g2 in h1.
  rewrite (two_z T Q P1 P1 _ _ zs w db4 dy), (two_T T Q P1 P1 _ _ zs A k dA lz db4 dy), (two_t T M1 P1 P1 _ _ _ p1 _ k dp1 l1 st1 dy), (two_t T P1 P1 P1 _ _ _ d _ k dd l0 dbz dy), g3, g4, g5 in h2.
  assert (d4 : ok_sub P1 s4 Q) by (apply snoc; [inversion dz; assumption|exact db0]).
  assert (w4 := over_ctx T P1 _ Q zs wQ w1 d4 w). assert (t4 := over_ty T P1 _ Q zs A wQ w1 d4 w dA). rewrite lz in t4.
  assert (f4 : fine (subst_ty A (up (len P1) s4 k)) = true) by now rewrite fine_subst.
  destruct (eqv_ends T _ _ _ _ _ w4 h1) as [x1 x2]. destruct (eqv_ends T _ _ _ _ _ w4 h2) as [_ x4].
  destruct (eqv_trans _ _ _ _ _ w4 t4 f4 x1 x2 x4 (existT _ _ h1) (existT _ _ h2)) as [q0 dq0]. clear h1 h2 x1 x2 x4.
  (* contract z' *)
  assert (g6 : compose s3 (start P1 Z0 b00) = s4) by (unfold s3, s4; nf; reflexivity). assert (g7 : compose s2 (at_ w0 (var (S n)) (var (S (S n)))) = s3) by (unfold s3; nf; reflexivity).
  assert (g8 : compose w0 (sub_extend (ids n) (var (S n))) = s3) by (unfold s3; nf; reflexivity).
  assert (w3z := over_ctx T M3 _ Q zs wQ wM3 d3 w). assert (t3z := over_ty T M3 _ Q zs A wQ wM3 d3 w dA). rewrite lz in t3z.
  assert (dp3 := over_tm T M3 _ M2 _ _ _ wM2 wM3 dv w2z dp2). rewrite tsub_len, lz in dp3. rewrite (two_z T Q M2 M3 _ _ zs w ds2 dv), (two_T T Q M2 M3 _ _ zs A k dA lz ds2 dv), g7 in dp3.
  assert (dd3 := over_tm T M3 _ P1 _ _ _ w1 wM3 dw (over_ctx T P1 _ Q zs wQ w1 dz w) dd). rewrite tsub_len, lz in dd3. change (tsub (S n) w0 zs) with (tsub (len P1) w0 zs) in dd3; change (up (S n) w0 k) with (up (len P1) w0 k) in dd3. rewrite (two_z T Q P1 M3 _ _ zs w dz dw), (two_T T Q P1 M3 _ _ zs A k dA lz dz dw), g8 in dd3.
  destruct (IH P1 Z0 b00 (tsub (len M3) s3 zs) (eqv (subst_ty A (up (len M3) s3 k)) (subst_tm p2 (up (len M3) (at_ w0 (var (S n)) (var (S (S n)))) k)) (subst_tm d (up (len M3) (sub_extend (ids n) (var (S n))) k))) q0) as [q [dq _]]; auto.
  { now rewrite tsub_len. }
  { now rewrite (tsub_fine fine fine_subst). }
  { now apply eqv_ok. }
  { now rewrite fine_eqv, fine_subst. }
  { fold M3. cbn [subst_ty]. rewrite (two_z T Q M3 P1 _ _ zs w d3 ds3), (two_T T Q M3 P1 _ _ zs A k dA lz d3 ds3), (two_t T M2 M3 P1 _ _ _ p2 _ k dp2 l2 dv ds3), (two_t T P1 M3 P1 _ _ _ d _ k dd l0 dw ds3), g6. exact dq0. }
  fold M3 in dq.
  (* and put z back *)
  set (h0 := subst_tm h w0). destruct (ext_facts _ _ wP tZ) as [[[_ _] lz1] _].
  assert (dh0 : ok_tm P1 h0 (eqv Z0 b00 (var n))) by (unfold h0, b00; fit (tm_at _ _ _ _ _ wQ dh dz)).
  assert (dx : ok_sub P1 (at_ (ids (S n)) (var n) h0) M3) by (apply (pair_sub T true); auto; [exact (ids_sub _ w1)|now ids_off|now ids_off]).
  assert (g9 : compose s3 (at_ (ids (S n)) (var n) h0) = w0) by (unfold s3; nf; reflexivity).
  assert (g10 : compose (at_ w0 (var (S n)) (var (S (S n)))) (at_ (ids (S n)) (var n) h0) = compose (at_ (ids (len Q)) (var (S (S n))) h) w0) by (unfold h0; nf; reflexivity).
  assert (g11 : compose (sub_extend (ids n) (var (S n))) (at_ (ids (S n)) (var n) h0) = ids (len P1)) by (cbn [len]; nf; reflexivity).
  assert (r := over_tm T P1 _ M3 _ _ _ wM3 w1 dx w3z dq). rewrite tsub_len, lz in r. cbn [subst_ty] in r.
  rewrite (two_z T Q M3 P1 _ _ zs w d3 dx), (two_T T Q M3 P1 _ _ zs A k dA lz d3 dx), (two_t T M2 M3 P1 _ _ _ p2 _ k dp2 l2 dv dx), (two_t T P1 M3 P1 _ _ _ d _ k dd l0 dw dx), g9, g10, g11 in r.
  assert (i2 : subst_tm (subst_tm p2 (up (len Q) (at_ (ids (len Q)) (var (S (S n))) h) k)) (up (len P1) w0 k) = subst_tm p2 (up (len P1) (compose (at_ (ids (len Q)) (var (S (S n))) h) w0) k)) by exact (two_t T M2 Q P1 _ _ _ p2 _ k dp2 l2 du dz).
  rewrite i2.
  assert (id : subst_tm d (up (len P1) (ids (len P1)) k) = d). { rewrite <- l0. apply tm_ids. }
  rewrite id in r. eexists. exact r.
Qed.
End Step.

Lemma entries : forall k, holds k.
Proof.
  induction k as [|k IH]; intros P B a zs A d lz wP dB fB da w fz sA dA fA dd.
  - destruct zs; [|discriminate]. cbn [ext tsub up] in *. now apply elim.
  - destruct zs as [|Z' zs']; [discriminate|]. destruct (exists_last (l := Z' :: zs') ltac:(discriminate)) as [zs [Z e]]. rewrite e in *. clear e Z' zs'.
    rewrite length_app, Nat.add_1_r in lz. injection lz as lz. rewrite forallb_app in fz. apply andb_true_iff in fz as [fz fZ]. cbn [forallb] in fZ. rewrite andb_true_r in fZ.
    rewrite tsub_app, ext_app, up_app in dd. rewrite tsub_app, !ext_app, up_app. rewrite ext_app in w, dA.
    assert (dZ : ok_ty (pair_ctx true P B a) Z). { clear - w. induction zs as [|C zs IHz]; cbn [ext] in w; inversion w; auto. }
    destruct (retr_first P B a Z wP dB fB da dZ fZ) as [f [b [h [[df db] dh]]]].
    destruct (step_ k IH P B a Z zs A d) with (f := f) (b := b) (h := h) as [p [dp e]]; auto. exists p. split; [exact dp|exact e].
Qed.
End Entries.
