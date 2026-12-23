(* Induction on c : a ≡_B y with later variables, for a term and a second term that
   depends on it. [later_ok] of Core/ContractLater.v gives a term of A from one at a,
   refl_a. Here S is a type over the same variables and p : A, and from d : A and
   e : S at a, refl_a, d there are p : A and q : S at p. The kernel has no pair types, so
   this needs the value of the induction at refl: (coh-β) and the unit cell of the
   pattern join it to d ([later_comp]), and e is moved along that cell. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractRun Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery Core.ContractLater Core.SameArrow.
Import ListNotations.
Section Pair.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).

(* e : S at p is moved along c : p ≡ r *)
Lemma move G W S p r c e : ok_ctx G -> ok_ty G W -> last_gaps W = true -> is_star S = false -> ok_ty (extend G W) S -> last_gaps S = true ->
  ok_tm G p W -> ok_tm G r W -> ok_tm G c (eqv W p r) -> ok_tm G e (subst_ty S (sub_extend (ids (len G)) p)) ->
  { t & ok_tm G t (subst_ty S (sub_extend (ids (len G)) r)) }.
Proof.
  intros wG dW lW sS dS lS dp dr dc de. pose proof (ty_scope K T _ _ dS) as inS. cbn [len] in inS.
  assert (drop : forall x y, subst_ty S (sub_extend (sub_extend (ids (len G)) x) y) = subst_ty S (sub_extend (ids (len G)) x)).
  { intros x y. apply (proj1 unused). cbn [sub_len]. now rewrite ids_len. }
  eexists. rewrite <- (drop r c).
  apply (J_ok cell T rows name_refl G W p S wG dW dp sS); rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto.
  - unfold motive_ctx. apply wk_ty; [|exact dS]. now constructor.
  - now apply ids_into.
  - unfold at_refl. rewrite drop. exact de.
Qed.

Context (P : Ctx K) (B : Ty K) (a : Tm K).
Hypothesis wP : ok_ctx P. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Hypothesis lB : last_gaps B = true.
Local Notation D zs := (later_ctx P B a zs).
Local Notation base zs := (later_base cell P B a zs).
Local Notation kap zs := (later_kap cell P B a zs).
Section One.
Context (zs : list (Ty K)) (A : Ty K) (d : Tm K).
Hypothesis (w : ok_ctx (D zs)) (sA : is_star A = false) (dA : ok_ty (D zs) A) (lA : last_gaps A = true) (dd : ok_tm (base zs) d (subst_ty A (kap zs))).
Definition at_d : Sub K := sub_extend (boundary (subst_ty A (kap zs))) d.
Definition later_ix : Data K := via_ix (D zs) (ind_labels P) A (base zs) (disk A) (generic A) (pattern cell A) at_d.
Definition later (s : Sub K) : Tm K := former (cell (via_name false)) later_ix s.
Local Notation A0 := (subst_ty A (kap zs)).
Lemma at_d_ok : ok_sub (base zs) at_d (disk A) * (subst_ty (generic A) at_d = A0) * (subst_tm (top A) at_d = d) * ok_ctx (disk A).
Proof.
  destruct (later_kap_ok cell T rows name_refl P B a wP dB da lB zs w) as [wb k]. pose proof (ty_subst K T _ _ _ k (ctx_scope K T _ w) _ dA) as dA0.

  destruct (sphere_ok T _ A0 dA0 (last_low _ (eq_trans (last_subst A (kap zs)) lA))) as [[[wp tp] b] back]. destruct (sphere_subst A (kap zs) ltac:(lists_tac)) as [e1 e2]. rewrite e1 in wp, tp, b. rewrite e2 in tp, back. pose proof (sub_length T _ _ _ b) as L.
  repeat split.
  - unfold at_d, disk. constructor; [exact b|now rewrite back].
  - unfold at_d. rewrite (proj1 unused); [exact back|rewrite L; exact (ty_scope K T _ _ tp)].
  - unfold at_d, top. cbn [subst_tm]. now apply sub_last.
  - unfold disk. now constructor.
Qed.
Lemma later_row (co : bool) : term_rows K T (cell (via_name co)) later_ix =
  Some (let given := [is_ty (D zs) A; is_sub (base zs) (kap zs) (D zs); is_sub (base zs) at_d (disk A); is_tm (disk A) (pattern cell A) (generic A)] in
    if co then {| premises := given; arity := base zs; result := eqv A0 (later (kap zs)) (subst_tm (pattern cell A) at_d) |} else {| premises := given; arity := D zs; result := A |}).
Proof.
  destruct at_d_ok as [[[into er] _] _]. destruct (contraction_later cell P B a (ctx_scope K T _ wP) (ty_scope K T _ _ dB) (tm_scope K T _ _ _ da) (tm_scope K T _ _ _ (refl_ok cell T rows name_refl P B a wP dB lB da)) zs (ctx_scope K T _ w)) as [l found].
  pose proof (pattern_any cell T rows name_refl _ A sA dA lA) as [good _]. assert (not_star : eqb_ty K (same_name K T) A star = false) by (now destruct A).
  pose proof (listed_one _ _ _ _ _ (later_c P B a zs)) as lC. change [S (len P)] with (ind_labels P) in lC. apply rows; [|reflexivity]. unfold later_ix, via_ix, coh_rows. cbn [coh_rows_with]. rewrite found, (proj1 (proj2 (proj2 (eqb_refl K (same_name K T) name_refl)))), er, (proj1 (eqb_refl K (same_name K T) name_refl)), not_star, lC, good. cbn [andb negb]. destruct co; reflexivity.
Qed.
Lemma later_given : ok_all K T [is_ty (D zs) A; is_sub (base zs) (kap zs) (D zs); is_sub (base zs) at_d (disk A); is_tm (disk A) (pattern cell A) (generic A)].
Proof.
  destruct at_d_ok as [[[into _] _] wdisk]. destruct (later_kap_ok cell T rows name_refl P B a wP dB da lB zs w) as [wb k]. pose proof (pattern_any cell T rows name_refl _ A sA dA lA) as [_ dp].
  apply ok_and; [now constructor|]. apply ok_and; [now constructor|]. apply ok_and; [now constructor|]. apply ok_and; [now constructor|constructor].
Qed.
Theorem later_typed G s : ok_sub G s (D zs) -> ok_tm G (later s) (subst_ty A s).
Proof. intros args. eapply (by_row T); [exact (later_row false)|..]; cbn [arity result premises]; [exact dA|exact w|exact later_given|exact args|reflexivity]. Qed.
(* At a and refl_a the term is joined to d *)
Theorem later_comp : { c & ok_tm (base zs) c (eqv A0 (later (kap zs)) d) }.
Proof.
  destruct at_d_ok as [[[into er] et] wdisk]. destruct (later_kap_ok cell T rows name_refl P B a wP dB da lB zs w) as [wb k]. pose proof (ty_subst K T _ _ _ k (ctx_scope K T _ w) _ dA) as dA0.
  pose proof (pattern_any cell T rows name_refl _ A sA dA lA) as [_ dp]. pose proof (ctx_scope K T _ wdisk) as indisk.
  pose proof (tm_subst K T _ _ _ into indisk _ _ dp) as dp'. rewrite er in dp'.
  pose proof (tm_subst K T _ _ _ into indisk _ _ (unit_any cell T rows name_refl _ A sA dA lA)) as du. cbn [subst_ty] in du. rewrite er, et in du.
  pose proof (later_typed _ _ k) as dl.
  assert (one : ok_tm (base zs) (former (cell (via_name true)) later_ix (ids (len (base zs)))) (eqv A0 (later (kap zs)) (subst_tm (pattern cell A) at_d))).
  { eapply (by_row T); [exact (later_row true)|..]; cbn [arity result premises]; [|exact wb|exact later_given|now apply ids_into|now rewrite (proj1 (subst_ids _))]. constructor; auto. }
  eexists. apply (then_eqv_ok cell T rows name_refl _ _ _ (subst_tm (pattern cell A) at_d)); [exact wb|exact dA0|exact (eq_trans (last_subst A (kap zs)) lA)|exact dl|exact dp'|exact dd|exact one|exact du].
Qed.
End One.

Theorem later_pair zs A S d e : ok_ctx (D zs) -> is_star A = false -> ok_ty (D zs) A -> last_gaps A = true -> is_star S = false -> ok_ty (extend (D zs) A) S -> last_gaps S = true ->
  ok_tm (base zs) d (subst_ty A (kap zs)) -> ok_tm (base zs) e (subst_ty S (sub_extend (kap zs) d)) ->
  forall G s, ok_sub G s (D zs) -> { p & { q & ok_tm G p (subst_ty A s) * ok_tm G q (subst_ty S (sub_extend s p)) }%type }.
Proof.
  intros w sA dA lA sS dS lS dd de G s args. destruct (later_kap_ok cell T rows name_refl P B a wP dB da lB zs w) as [wb k]. pose proof (ctx_scope K T _ w) as inD.
  pose proof (later_typed zs A d w sA dA lA dd) as typed. destruct (later_comp zs A d w sA dA lA dd) as [c dc].
  pose proof (ty_subst K T _ _ _ k inD _ dA) as dA0.
  set (n := len (D zs)). set (S1 := subst_ty S (sub_extend (ids n) (later zs A d (ids n)))).
  pose proof (typed _ _ (ids_into K T (D zs) (D zs) (fun _ _ h => h) w)) as top_. rewrite (proj1 (subst_ids _)) in top_.
  assert (wA : ok_ctx (extend (D zs) A)) by now constructor. pose proof (ty_scope K T _ _ dS) as inS. cbn [len] in inS.
  assert (into1 : ok_sub (D zs) (sub_extend (ids n) (later zs A d (ids n))) (extend (D zs) A)) by (constructor; [now apply ids_into|now rewrite (proj1 (subst_ids _))]).
  assert (dS1 : ok_ty (D zs) S1) by exact (ty_subst K T _ _ _ into1 (ctx_scope K T _ wA) _ dS).
  assert (at_ : forall r, sub_len r = n -> subst_ty S1 r = subst_ty S (sub_extend r (later zs A d r))).
  { intros r lr. unfold S1. rewrite (proj1 (assoc (K := K))) by (cbn [sub_len]; rewrite ids_len; exact inS). cbn [compose]. f_equal. unfold later. cbn [subst_tm]. rewrite !(ids_through _ _ lr) by lia. reflexivity. }
  (* e at the value of the induction *)
  set (A0 := subst_ty A (kap zs)) in *. set (N := len (base zs)). set (S0 := subst_ty S (sub_extend (kap zs) (var N))). pose proof (sub_length T _ _ _ k) as lk.
  assert (dS0 : ok_ty (extend (base zs) A0) S0).
  { assert (into0 : ok_sub (extend (base zs) A0) (sub_extend (kap zs) (var N)) (extend (D zs) A)) by (constructor; [now apply wk_sub_any|apply last_ok]). exact (ty_subst K T _ _ _ into0 (ctx_scope K T _ wA) _ dS). }
  pose proof (sub_scope K T _ _ _ k) as inK.
  assert (at0 : forall p, subst_ty S0 (sub_extend (ids N) p) = subst_ty S (sub_extend (kap zs) p)).
  { intros p. unfold S0. rewrite (proj1 (assoc (K := K))) by (cbn [sub_len]; rewrite lk; exact inS). cbn [compose subst_tm]. f_equal. f_equal; [|now apply sub_last, ids_len].
    rewrite (proj2 (proj2 unused)) by (rewrite ids_len; apply inK). apply (subst_ids N). }
  assert (dl : ok_tm (base zs) (later zs A d (kap zs)) A0) by exact (typed _ _ k).
  assert (lA0 : last_gaps A0 = true) by (unfold A0; now rewrite last_subst). assert (lS0 : last_gaps S0 = true) by (unfold S0; now rewrite last_subst).
  destruct (sym cell T rows name_refl (base zs) A0 wb dA0 lA0 _ _ dl dd (existT _ c dc)) as [c' dc'].
  destruct (move (base zs) A0 S0 d (later zs A d (kap zs)) c' e wb dA0 lA0) as [e' de']; auto; try (unfold S0; now destruct S).
  { fold N. now rewrite at0. }
  fold N in de'. rewrite at0, <- at_ in de' by exact lk.
  assert (sS1 : is_star S1 = false) by (unfold S1; now destruct S).
  assert (lS1 : last_gaps S1 = true) by (unfold S1; now rewrite last_subst).
  destruct (later_ok cell T rows name_refl P B a wP dB da lB zs S1 e' w sS1 dS1 lS1 de' G s args) as [q dq].
  exists (later zs A d s), q. split; [now apply typed|]. rewrite at_ in dq by exact (sub_length T _ _ _ args). exact dq.
Qed.
End Pair.
