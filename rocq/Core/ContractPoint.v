(* Contraction (con) of Core/Contract.v: how a context Γ, y : B, c is read, and the rows.

   [pair_ctx d Γ B u] is Γ, y : B, c with c : u ≡ y (d = true) or c : y ≡ u. The row reads
   Γ, B and u off it ([contractible_pair]) and reads nothing else ([contractible_sound]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables.
Import ListNotations.

Section Read.
Context {K : Type} (same : K -> K -> bool).
Definition towards (d : bool) (n : nat) (B : Ty K) (u : Tm K) : Ty K := if d then eqv B u (var n) else eqv B (var n) u.
Definition pair_ctx (d : bool) (P : Ctx K) (B : Ty K) (u : Tm K) : Ctx K := extend (extend P B) (towards d (len P) B u).
Lemma pair_motive P B u : pair_ctx true P B u = motive_ctx P B u. Proof. reflexivity. Qed.
Lemma top_out n : tm_in n (@var K n) = false. Proof. cbn. apply Nat.ltb_irrefl. Qed.
Lemma is_top n (u : Tm K) : eqb_tm K same (var n) (var n) = true /\ (tm_in n u = true -> eqb_tm K same u (var n) = false).
Proof. split; [cbn; apply Nat.eqb_refl|]. destruct u as [i| |]; [|reflexivity..]. cbn. intros h. apply Nat.ltb_lt in h. apply Nat.eqb_neq. lia. Qed.
Lemma contractible_pair (name_refl : forall k, same k k = true) d P B u : tm_in (len P) u = true -> contractible same (pair_ctx d P B u) = Some (P, B, u).
Proof.
  intros h. pose proof (is_top (len P) u) as [e1 e2]. specialize (e2 h). unfold contractible, pair_ctx, towards.
  destruct d; cbn zeta; rewrite (proj1 (eqb_refl K same name_refl)), e1, ?e2, h; cbn [andb]; [reflexivity|]. now rewrite ?andb_false_r.
Qed.
Lemma contractible_sound (name_sound : forall k l, same k l = true -> k = l) D P B u : contractible same D = Some (P, B, u) -> ((tm_in (len P) u = true) * { d | D = pair_ctx d P B u })%type.
Proof.
  unfold contractible. destruct D as [|[|G B1] [| |B2 l r]]; try discriminate. cbn zeta. destruct (eqb_ty K same B2 B1) eqn:e; [|discriminate]. apply (eqb_sound K same name_sound) in e as ->.
  destruct (eqb_tm K same r (var (len G)) && tm_in (len G) l) eqn:e1; [|destruct (eqb_tm K same l (var (len G)) && tm_in (len G) r) eqn:e2; [|discriminate]].
  - intros [= <- <- <-]. apply andb_true_iff in e1 as [e1 h]. apply (eqb_sound K same name_sound) in e1 as ->. split; [exact h|]. now exists true.
  - intros [= <- <- <-]. apply andb_true_iff in e2 as [e2 h]. apply (eqb_sound K same name_sound) in e2 as ->. split; [exact h|]. now exists false.
Qed.
End Read.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Local Notation same := (same_name K T).
(* The table has the two rows of (con) *)
Hypothesis rows : forall co ix r, coh_rows cell same (con_name co) ix = Some r -> term_rows K T (cell (con_name co)) ix = Some r.
Hypothesis name_refl : forall k, same k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Local Notation start := (start cell).

Lemma start_len P B u : sub_len (start P B u) = S (S (len P)).
Proof. unfold Contract.start. cbn [sub_len]. now rewrite ids_len. Qed.
Lemma towards_subst d n (B : Ty K) (u : Tm K) (s : Sub K) (t : Tm K) : tm_in n u = true -> ty_in n B = true -> sub_len s = n -> subst_ty (towards d n B u) (sub_extend s t) = if d then eqv (subst_ty B s) (subst_tm u s) t else eqv (subst_ty B s) t (subst_tm u s).
Proof. intros iu iB L. destruct d; cbn [towards subst_ty subst_tm]; now rewrite (sub_last _ _ _ L), (proj1 unused), (proj1 (proj2 unused)) by now rewrite L. Qed.
(* Arguments for Γ, y and c *)
Lemma pair_sub (d : bool) G P B u s b c : ok_ty P B -> ok_tm P u B -> ok_sub G s P -> ok_tm G b (subst_ty B s) ->
  ok_tm G c (if d then eqv (subst_ty B s) (subst_tm u s) b else eqv (subst_ty B s) b (subst_tm u s)) -> ok_sub G (sub_extend (sub_extend s b) c) (pair_ctx d P B u).
Proof.
  intros ty du args db dc. constructor; [now constructor|]. rewrite towards_subst; [exact dc|exact (tm_scope K T _ _ _ du)|exact (ty_scope K T _ _ ty)|exact (sub_length T _ _ _ args)].
Qed.
Lemma pair_ok d P B u : ok_ctx P -> ok_ty P B -> ok_tm P u B -> ok_ctx (pair_ctx d P B u).
Proof.
  intros wf ty du. assert (wf1 : ok_ctx (extend P B)) by now constructor.
  constructor; [exact wf1|]. destruct d; (apply eqv_ok; [exact wf1|..]); first [now apply wk_tm|apply last_ok].
Qed.

Context (d : bool) (P : Ctx K) (B : Ty K) (u : Tm K).
Hypothesis wP : ok_ctx P. Hypothesis dB : ok_ty P B. Hypothesis du : ok_tm P u B. Hypothesis reflB : ok_tm P (refl_ B u) (eqv B u u).
Local Notation D := (pair_ctx d P B u).
Local Notation n := (len P).
Lemma point_sub : ok_sub P (start P B u) D.
Proof. apply pair_sub; rewrite ?(proj1 (subst_ids n)), ?(proj1 (proj2 (subst_ids n))); auto; [now apply ids_into|now destruct d]. Qed.
Context (C : Ty K). Hypothesis sC : is_star C = false. Hypothesis dC : ok_ty D C.
Definition point_ty : Ty K := subst_ty C (start P B u).
Lemma point_ty_ok : ok_ty P point_ty. Proof. exact (ty_subst K T _ _ _ point_sub (ctx_scope K T _ (pair_ok d P B u wP dB du)) _ dC). Qed.
Lemma point_ctx_ok : ok_ctx (extend P point_ty). Proof. constructor; [exact wP|exact point_ty_ok]. Qed.
Lemma con_ctx_ok : ok_ctx (extend D point_ty).
Proof.
  constructor; [now apply pair_ok|]. assert (w1 : ok_ctx (extend P B)) by now constructor. apply wk_ty; [exact w1|]. apply wk_ty; [exact wP|exact point_ty_ok].
Qed.
Lemma con_row co : term_rows K T (cell (con_name co)) (con_ix D C) =
  Some (let given := [is_ty D C; is_sub P (start P B u) D] in
    if co then {| premises := given; arity := extend P point_ty; result := eqv point_ty (con cell false D C (sub_extend (start P B u) (var n))) (var n) |}
    else {| premises := given; arity := extend D point_ty; result := C |}).
Proof.
  assert (not_star : eqb_ty K same C star = false) by (now destruct C). apply rows. unfold con_ix, coh_rows. cbn [coh_rows_with].
  now rewrite (contractible_pair same name_refl d P B u (tm_scope K T _ _ _ du)), not_star.
Qed.
Lemma con_given : ok_all K T [is_ty D C; is_sub P (start P B u) D].
Proof. pose proof (pair_ok d P B u wP dB du). constructor; [now constructor|]. constructor; [constructor; [exact wP|exact point_sub]|constructor]. Qed.
(* From p : C[u, refl_u] a term of C, at any arguments for Γ, y, c *)
Theorem con_ok G s : ok_sub G s (extend D point_ty) -> ok_tm G (con cell false D C s) (subst_ty C s).
Proof.
  intros args. eapply (by_row T); [exact (con_row false)|..]; cbn [arity result premises]; [|exact con_ctx_ok|exact con_given|exact args|reflexivity].
  apply wk_ty; [now apply pair_ok|exact dC].
Qed.
Lemma at_point : ok_sub (extend P point_ty) (sub_extend (start P B u) (var n)) (extend D point_ty).
Proof.
  pose proof (pair_ok d P B u wP dB du) as wD. constructor; [exact (wk_sub_any T P point_ty _ _ wP wD point_sub)|].
  replace (subst_ty point_ty (start P B u)) with point_ty; [apply last_ok|].
  pose proof (ty_scope K T _ _ point_ty_ok) as inside. unfold Contract.start. rewrite !(proj1 unused); [symmetry; apply (subst_ids n)|..]; cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more n _ _) _ inside); lia.
Qed.
Lemma at_point_ty s : subst_ty C (sub_extend (start P B u) s) = point_ty.
Proof. rewrite (proj1 unused); [reflexivity|]. rewrite start_len. exact (ty_scope K T _ _ dC). Qed.
(* At u, refl_u it is joined to p *)
Theorem con_beta_ok G s : ok_sub G s (extend P point_ty) ->
  ok_tm G (con cell true D C s) (subst_ty (eqv point_ty (con cell false D C (sub_extend (start P B u) (var n))) (var n)) s).
Proof.
  intros args. eapply (by_row T); [exact (con_row true)|..]; cbn [arity result premises]; [|exact point_ctx_ok|exact con_given|exact args|reflexivity].
  constructor; [apply wk_ty; [exact wP|exact point_ty_ok]| |apply last_ok].
  rewrite <- (at_point_ty (var n)) at 2. apply con_ok. exact at_point.
Qed.
End Typed.
