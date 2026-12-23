(* BREP at a general Φ does not see definitions: a row computed from mapped
   data is the mapped row (Core/Definitions.v, [natural]), for every map that
   keeps directions and coherences and sends each of these formers, and each
   rule for ≡, to itself where its row exists. The model is Core/CellsNatural.v;
   the proof follows Kernel/BrepPhiNatural.v.

   Proved here: the rows of ∀, the legs, Λ and Λ on cells are natural
   (all_natural, leg_natural, lam_natural, lamcell_natural). β and the
   whole-table theorem are not yet here. *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Cells Core.CellsNatural Core.Maps
  Core.Side Core.Cones Core.Fillers Core.Cylinders Core.BrepPhi.
Import ListNotations.

Section Natural.
Context {K : Type} (phi : phi_name -> K) (cell : cell_name -> K) (eqbK : K -> K -> bool) (case : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Hypothesis name_refl : forall k, eqbK k k = true.
Hypothesis name_sound : forall k l, eqbK k l = true -> k = l.
Context (m : @table_map K K).
Hypothesis kept : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Hypothesis cell_image : forall c ix r, cell_rows cell eqbK case c ix = Some r ->
  tm_image m (cell c) ix = Some (len (arity r), former (cell c) ix (ids (len (arity r)))).
Hypothesis type_image : forall k ix n A, ty_image m k ix = Some (n, A) -> exists l iy s, A = tformer l iy s.
Hypothesis same_case : forall D A t u, deep_ctx D = true -> deep_ty (arr A t u) = true ->
  case (map_ctx m D) (map_ty m A) (map_tm m t) (map_tm m u) = case D A t u.
Local Notation rows := (cell_rows_phi phi cell eqbK).
Hypothesis phi_image : forall b ix r, rows b ix = Some r ->
  tm_image m (phi b) ix = Some (len (arity r), former (phi b) ix (ids (len (arity r)))).

Local Notation mty := (map_ty m). Local Notation mtm := (map_tm m).
Local Notation mctx := (map_ctx m). Local Notation msub := (map_sub m). Local Notation mdata := (map_data m).

(* ---- What is deep is fixed *)
Lemma fixed_ty A : deep_ty A = true -> mty A = A. Proof. apply (straight_deep m kept to_coherence). Qed.
Lemma fixed_tm t : deep_tm t = true -> mtm t = t. Proof. apply (straight_deep m kept to_coherence). Qed.
Lemma fixed_ctx G : deep_ctx G = true -> mctx G = G. Proof. apply (straight_deep m kept to_coherence). Qed.
Lemma fixed_sub s : deep_sub s = true -> msub s = s. Proof. apply (straight_deep m kept to_coherence). Qed.
Lemma m_arr A t u : mty (arr A t u) = arr (mty A) (mtm t) (mtm u). Proof. cbn [map_ty]. now rewrite kept. Qed.
Lemma m_coh D A s : mtm (coh D A s) = coh (mctx D) (mty A) (msub s). Proof. apply to_coherence. Qed.

(* ---- Scope: a mapped term uses no more variables *)
Fixpoint m_in_tm n (t : Tm K) {struct t} : tm_in n t = true -> tm_in n (mtm t) = true
with m_in_sub n (s : Sub K) {struct s} : sub_in n s = true -> sub_in n (msub s) = true.
Proof.
  - destruct t as [i|D A s|k ix s].
    + cbn. auto.
    + change (mtm (coh D A s)) with (coh_image m D A (mctx D) (mty A) (msub s)). rewrite to_coherence. cbn [tm_in]. apply m_in_sub.
    + cbn [tm_in]. intros h. change (mtm (former k ix s)) with (put_tm (tm_image m k (mdata ix)) (msub s)). unfold put_tm. destruct (tm_image m k (mdata ix)) as [[n' b]|]; [|reflexivity].
      destruct (Nat.eqb (sub_len (msub s)) n' && tm_in n' b) eqn:e; [|reflexivity].
      apply andb_true_iff in e as [l bi]. apply Nat.eqb_eq in l. apply (proj1 (proj2 (subst_in n))); [now rewrite l|now apply m_in_sub].
  - destruct s as [|s t]; [cbn; auto|]. change (msub (sub_extend s t)) with (sub_extend (msub s) (mtm t)). cbn [sub_in]. intros h. apply andb_true_iff in h as [a b]. now rewrite (m_in_sub n s a), (m_in_tm n t b).
Qed.

(* ---- Declarations *)
Lemma m_extend_sub s n k : msub (extend_sub s n k) = extend_sub (msub s) n k.
Proof. induction k; cbn; congruence. Qed.
Lemma m_instantiate P q v E : mctx (instantiate P q v E) = instantiate (mctx P) q (msub v) (mctx E).
Proof.
  induction E as [|E IH A]; [reflexivity|]. change (mctx (extend E A)) with (extend (mctx E) (mty A)). cbn [instantiate len].
  rewrite map_len. destruct (Nat.leb (S (len E)) q); [reflexivity|].
  change (mctx (extend ?X ?Y)) with (extend (mctx X) (mty Y)). now rewrite IH, map_subst, m_extend_sub, map_len.
Qed.
Lemma m_model P q v E : msub (model P q v E) = model (mctx P) q (msub v) (mctx E).
Proof. unfold model. now rewrite m_extend_sub, !map_len. Qed.
Lemma m_take n G : mctx (take n G) = take n (mctx G).
Proof.
  induction G as [|G IH A]; [reflexivity|]. change (mctx (extend G A)) with (extend (mctx G) (mty A)). cbn [take len].
  rewrite map_len. now destruct (Nat.leb (S (len G)) n).
Qed.
Lemma m_is_star A : is_star A = true -> is_star (mty A) = true. Proof. now destruct A. Qed.
Lemma m_lookup_star G i : match lookup G i with Some A => is_star A | None => false end = true ->
  match lookup (mctx G) i with Some A => is_star A | None => false end = true.
Proof. destruct (lookup G i) eqn:e; [|discriminate]. rewrite (map_lookup m G i _ e). apply m_is_star. Qed.
Lemma m_decl_ok q E : decl_ok q E = true -> decl_ok q (mctx E) = true.
Proof.
  unfold decl_ok. rewrite map_len, !andb_true_iff, !forallb_forall. intros [l all]. split; [exact l|]. intros i h. now apply m_lookup_star, all.
Qed.
Lemma m_sort_var q E t : sort_var q E t = true -> sort_var q (mctx E) (mtm t) = true.
Proof. destruct t; cbn; try discriminate. unfold sort_at. rewrite !andb_true_iff. intros [a b]. split; [exact a|]. now apply m_lookup_star. Qed.
Lemma m_target_ok q E Θ θ : target_ok q E Θ θ = true -> target_ok q (mctx E) Θ (msub θ) = true.
Proof.
  revert θ. induction Θ as [|Θ IH A]; intros [|θ t]; cbn [target_ok map_sub]; try easy.
  rewrite !andb_true_iff. intros [rest here]. split; [now apply IH|]. destruct (is_star A); [|reflexivity].
  apply orb_true_iff in here as [h|h]; apply orb_true_iff; [left; now apply m_sort_var|right; now apply m_in_tm].
Qed.

(* ---- Fillers *)
Definition m3 (f : Ctx K * Ty K * Tm K) := let '(Q, B, P) := f in (mctx Q, mty B, mtm P).
Fixpoint m_read_fillers (d : Data K) : read_fillers (mdata d) = option_map (map m3) (read_fillers d).
Proof.
  destruct d as [|G ms d|A d|t d|s d]; cbn [map_data read_fillers]; try reflexivity.
  destruct ms; [|reflexivity].
  destruct d as [|G' ms' d'|A d'|t d'|s d']; cbn [map_data read_fillers]; try reflexivity.
  destruct d' as [|G'' ms'' d''|A' d''|t' d''|s' d'']; cbn [map_data read_fillers]; try reflexivity.
  rewrite (m_read_fillers d''). now destruct (read_fillers d'').
Qed.
Lemma table_fixed Θ fs : table_ok eqbK Θ fs = true -> map m3 fs = fs.
Proof.
  unfold table_ok. intros h. apply andb_true_iff in h as [_ h]. apply andb_true_iff in h as [p _].
  exact (fillers_kept m kept to_coherence fs p).
Qed.
Lemma table_parts Θ fs : table_ok eqbK Θ fs = true -> deep_ctx Θ = true /\ deep_ctx (cone_ctx eqbK fs Θ) = true.
Proof. unfold table_ok. intros h. parts. auto. Qed.
Lemma m_phi_ok q E ms Θ tm θ fs : phi_ok eqbK q E ms Θ tm θ fs = true -> phi_ok eqbK q (mctx E) ms Θ tm (msub θ) fs = true.
Proof.
  unfold phi_ok. intros h. parts. rewrite m_decl_ok, map_sub_len, m_target_ok by assumption. now rewrite ?andb_true_iff in *; repeat split; auto.
Qed.

(* ---- The cone context with Inv entries *)
Lemma m_bar A a b c : mtm (bar cell A a b c) = bar cell (mty A) (mtm a) (mtm b) (mtm c).
Proof. exact (map_bar cell eqbK case m kept to_coherence cell_image type_image A a b c). Qed.
Lemma m_extend_all C As : mctx (extend_all C As) = extend_all (mctx C) (map mty As).
Proof. revert C. induction As as [|A As IH]; intros C; [reflexivity|]. cbn [extend_all fold_left map]. apply IH. Qed.
Lemma m_inv_entries C l : mctx C = C -> map mty (inv_entries cell C l) = inv_entries cell C l.
Proof.
  intros fix_. unfold inv_entries. destruct (lookup C l) as [T|] eqn:e; [|reflexivity].
  pose proof (map_lookup m C l T e) as e'. rewrite fix_, e in e'. injection e' as same.
  destruct T as [|A a b| |]; try reflexivity. rewrite m_arr in same. injection same as eA ea eb.
  cbn [map]. change (mty (eqv ?X ?Y ?Z)) with (eqv (mty X) (mtm Y) (mtm Z)). rewrite m_arr, m_bar, <- eA, <- ea, <- eb. reflexivity.
Qed.
Lemma m_lcone fs Θ tm : mctx (cone_ctx eqbK fs Θ) = cone_ctx eqbK fs Θ -> mctx (lcone_ctx cell eqbK fs Θ tm) = lcone_ctx cell eqbK fs Θ tm.
Proof.
  unfold lcone_ctx. generalize (cone_ctx eqbK fs Θ). induction tm as [|e tm IH]; intros C fix_; [exact fix_|].
  cbn [fold_left]. apply IH. now rewrite m_extend_all, m_inv_entries, fix_.
Qed.
Lemma m_cone_entry fs Θ tm j : deep_ctx (cone_ctx eqbK fs Θ) = true -> mty (cone_entry cell eqbK fs Θ tm j) = cone_entry cell eqbK fs Θ tm j.
Proof.
  intros d. pose proof (m_lcone fs Θ tm (fixed_ctx _ d)) as f. unfold cone_entry.
  destruct (lookup (lcone_ctx cell eqbK fs Θ tm) (S (len Θ + j))) as [T|] eqn:e; [|reflexivity].
  pose proof (map_lookup m _ _ T e) as e'. rewrite f, e in e'. now injection e'.
Qed.
Lemma m_sub_of_list ts acc : msub (sub_of_list ts acc) = sub_of_list (map mtm ts) (msub acc).
Proof. revert acc. induction ts as [|t ts IH]; intros acc; [reflexivity|]. cbn [sub_of_list map]. now rewrite IH. Qed.
Lemma m_sub_terms c : sub_terms (msub c) = map mtm (sub_terms c).
Proof. induction c as [|c IH t]; [reflexivity|]. change (msub (sub_extend c t)) with (sub_extend (msub c) (mtm t)). cbn [sub_terms]. now rewrite IH, map_app. Qed.
Lemma m_phi_sub θ' W ps : msub (phi_sub θ' W ps) = phi_sub (msub θ') (mtm W) (map mtm ps).
Proof. unfold phi_sub. now rewrite m_sub_of_list. Qed.
Lemma m_vars (f : nat -> nat) l : map mtm (map (fun j => var (f j)) l) = map (fun j => var (f j)) l.
Proof. induction l; cbn; congruence. Qed.
Lemma m_phi_ext_from fs Θ tm θ' W D j fuel : deep_ctx (cone_ctx eqbK fs Θ) = true ->
  mctx (phi_ext_from cell eqbK fs Θ tm θ' W D j fuel) = phi_ext_from cell eqbK fs Θ tm (msub θ') (mtm W) (mctx D) j fuel.
Proof.
  intros d. revert D j. induction fuel as [|fuel IH]; intros D j; [reflexivity|].
  cbn [phi_ext_from]. rewrite IH. change (mctx (extend ?X ?Y)) with (extend (mctx X) (mty Y)).
  now rewrite map_len, map_subst, m_phi_sub, m_cone_entry, m_vars.
Qed.
Lemma m_phi_ext fs Θ tm θ' W D : deep_ctx (cone_ctx eqbK fs Θ) = true ->
  mctx (phi_ext cell eqbK fs Θ tm θ' W D) = phi_ext cell eqbK fs Θ tm (msub θ') (mtm W) (mctx D).
Proof. apply m_phi_ext_from. Qed.
Lemma m_upto j (f g : nat -> Tm K) n : (forall t, t < j -> mtm (f t) = g t) -> map mtm (upto j f n) = upto j g n.
Proof.
  intros same. unfold upto. rewrite map_map. apply map_ext. intros t.
  destruct (Nat.ltb t j) eqn:lt; [apply same, Nat.ltb_lt, lt|reflexivity].
Qed.

(* ---- A former of this file whose row exists at the mapped index goes to itself *)
Lemma m_former b ix s r : rows b (mdata ix) = Some r -> sub_len s = len (arity r) ->
  mtm (former (phi b) ix s) = former (phi b) (mdata ix) (msub s).
Proof.
  intros found length. change (mtm (former (phi b) ix s)) with (put_tm (tm_image m (phi b) (mdata ix)) (msub s)).
  rewrite (phi_image _ _ _ found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m). now rewrite compose_ids.
Qed.

(* ---- Steps of the map on data *)
Lemma md_nil : mdata d_nil = d_nil. Proof. reflexivity. Qed.
Lemma md_ctx G ms d : mdata (d_ctx G ms d) = d_ctx (mctx G) ms (mdata d). Proof. reflexivity. Qed.
Lemma md_ty A d : mdata (d_ty A d) = d_ty (mty A) (mdata d). Proof. reflexivity. Qed.
Lemma md_tm t d : mdata (d_tm t d) = d_tm (mtm t) (mdata d). Proof. reflexivity. Qed.
Lemma md_sub s d : mdata (d_sub s d) = d_sub (msub s) (mdata d). Proof. reflexivity. Qed.
Lemma mc_ext G A : mctx (extend G A) = extend (mctx G) (mty A). Proof. reflexivity. Qed.
Lemma mp_ctx D : map_premise m (is_ctx D) = is_ctx (mctx D). Proof. reflexivity. Qed.
Lemma mp_ty D A : map_premise m (is_ty D A) = is_ty (mctx D) (mty A). Proof. reflexivity. Qed.
Lemma mp_tm D t A : map_premise m (is_tm D t A) = is_tm (mctx D) (mtm t) (mty A). Proof. reflexivity. Qed.
Lemma mp_sub D s E : map_premise m (is_sub D s E) = is_sub (mctx D) (msub s) (mctx E). Proof. reflexivity. Qed.
Lemma m_star : mty star = star. Proof. reflexivity. Qed.
Lemma m_var i : mtm (var i) = var i. Proof. reflexivity. Qed.
Ltac step := repeat progress rewrite ?md_nil, ?md_ctx, ?md_ty, ?md_tm, ?md_sub, ?mc_ext, ?mp_ctx, ?mp_ty, ?mp_tm, ?mp_sub, ?m_star, ?m_var, ?m_arr.

Fixpoint fillers_data_fixed (d : Data K) : forall fs, read_fillers d = Some fs -> map m3 fs = fs -> mdata d = d.
Proof.
  intros fs. destruct d as [|G ms d|A d|t d|s d]; cbn [read_fillers]; try discriminate; [reflexivity|].
  destruct ms; [|discriminate]. destruct d as [|G' ms' d'|A d'|t d'|s d']; try discriminate.
  destruct d' as [|G'' ms'' d''|A' d''|t' d''|s' d'']; try discriminate.
  destruct (read_fillers d'') as [gs|] eqn:e; [|discriminate]. cbn [option_map]. intros [= <-]. cbn [map m3]. intros same.
  injection same as eG eB eP rest. step. now rewrite eG, eB, eP, (fillers_data_fixed d'' gs e rest).
Qed.
Lemma m_ids n : msub (ids n) = ids n. Proof. apply map_ids. Qed.

(* ---- The rows: ∀ *)
Lemma all_natural p q j ix r : rows (mk_phi g_all p q j) ix = Some r -> rows (mk_phi g_all p q j) (mdata ix) = Some (map_row m r).
Proof.
  unfold cell_rows_phi, phi_rows. cbn [g_kind g_p g_q g_j].
  destruct ix as [|E ms [|Θ tm [|G1 m1 d1|A1 e1|t1 e1|θ fsd]|A2 e2|t2 e2|s2 e2]|A3 e3|t3 e3|s3 e3]; try discriminate.
  step. rewrite m_read_fillers. destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate]. cbn [option_map].
  destruct (phi_ok eqbK q E ms Θ tm θ fs && Nat.eqb p 0 && Nat.eqb j 0) eqn:ok; [|discriminate]. intros [= <-].
  apply andb_true_iff in ok as [ok pj]. apply andb_true_iff in ok as [ok pp].
  pose proof ok as ok'. unfold phi_ok in ok'. parts. destruct (table_parts _ _ H1) as [dΘ dC].
  rewrite (table_fixed _ _ H1), (fixed_ctx _ dΘ), (m_phi_ok _ _ _ _ _ _ _ ok), pp, pj. cbn [andb].
  unfold map_row. cbn [premises arity result]. cbn [map app]. rewrite (premises_kept eqbK m kept to_coherence Θ fs H1).
  step. rewrite m_phi_ext, m_take, map_len, (fixed_ctx _ dΘ) by exact dC. step. reflexivity.
Qed.

Lemma m_former' b ix s r : rows b ix = Some r -> rows b (mdata ix) = Some (map_row m r) -> sub_len s = len (arity r) ->
  mtm (former (phi b) ix s) = former (phi b) (mdata ix) (msub s).
Proof. intros _ found l. apply (m_former b ix s (map_row m r) found). unfold map_row. cbn [arity]. now rewrite map_len. Qed.
Lemma take_len n G : n <= len G -> len (@take K n G) = n.
Proof.
  induction G as [|G IH A]; cbn [take len]; [lia|]. intros le. destruct (Nat.leb_spec (S (len G)) n); [cbn; lia|]. apply IH. lia.
Qed.
Lemma decl_len q (E : Ctx K) : decl_ok q E = true -> q <= len E.
Proof. unfold decl_ok. intros h. parts. now apply Nat.leb_le. Qed.
Lemma all_found E ms Θ tm θ fsd q fs : read_fillers fsd = Some fs -> phi_ok eqbK q E ms Θ tm θ fs = true ->
  { r | rows (mk_phi g_all 0 q 0) (all_ix E ms Θ tm θ fsd) = Some r /\ len (arity r) = q }.
Proof.
  intros read ok. eexists. unfold cell_rows_phi, phi_rows, all_ix. cbn [g_kind g_p g_q g_j]. rewrite read, ok. cbn [andb Nat.eqb].
  split; [reflexivity|]. cbn [arity]. apply take_len, decl_len. unfold phi_ok in ok. now parts.
Qed.
Lemma leg_found E ms Θ tm θ fsd q fs j : read_fillers fsd = Some fs -> phi_ok eqbK q E ms Θ tm θ fs = true -> j < ncomp cell eqbK fs Θ tm ->
  { r | rows (mk_phi g_leg 0 q j) (all_ix E ms Θ tm θ fsd) = Some r /\ len (arity r) = @len K E }.
Proof.
  intros read ok lt. eexists. unfold cell_rows_phi, phi_rows, all_ix. cbn [g_kind g_p g_q g_j]. rewrite read, ok.
  apply Nat.ltb_lt in lt. rewrite lt. cbn [andb Nat.eqb]. split; reflexivity.
Qed.
Lemma m_all E ms Θ tm θ fsd q fs s : read_fillers fsd = Some fs -> phi_ok eqbK q E ms Θ tm θ fs = true -> sub_len s = q ->
  mtm (all_phi phi E ms Θ tm θ fsd q s) = all_phi phi (mctx E) ms (mctx Θ) tm (msub θ) (mdata fsd) q (msub s).
Proof.
  intros read ok l. destruct (all_found _ _ _ _ _ _ _ _ read ok) as [r [found lr]]. unfold all_phi.
  rewrite (m_former' _ _ _ _ found (all_natural _ _ _ _ _ found)) by lia. reflexivity.
Qed.

(* ---- The legs *)
Lemma leg_natural j : forall p q ix r, rows (mk_phi g_leg p q j) ix = Some r -> rows (mk_phi g_leg p q j) (mdata ix) = Some (map_row m r).
Proof.
  induction j as [j IH] using (well_founded_induction Wf_nat.lt_wf). intros p q ix r.
  unfold cell_rows_phi at 1. cbn [g_kind g_p g_q g_j]. unfold phi_rows at 1. cbn [g_kind g_p g_q g_j].
  destruct ix as [|E ms [|Θ tm [|G1 m1 d1|A1 e1|t1 e1|θ fsd]|A2 e2|t2 e2|s2 e2]|A3 e3|t3 e3|s3 e3]; try discriminate.
  destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate].
  destruct (phi_ok eqbK q E ms Θ tm θ fs && Nat.eqb p 0 && Nat.ltb j (ncomp cell eqbK fs Θ tm)) eqn:ok; [|discriminate]. intros [= <-].
  apply andb_true_iff in ok as [ok lt]. apply andb_true_iff in ok as [ok pp]. apply Nat.eqb_eq in pp. subst p.
  pose proof ok as ok'. unfold phi_ok in ok'. parts. destruct (table_parts _ _ H1) as [dΘ dC].
  unfold cell_rows_phi, phi_rows. cbn [g_kind g_p g_q g_j]. step.
  rewrite m_read_fillers, read. cbn [option_map]. rewrite (table_fixed _ _ H1), (fixed_ctx _ dΘ), (m_phi_ok _ _ _ _ _ _ _ ok), lt. cbn [andb Nat.eqb].
  apply Nat.ltb_lt in lt.
  unfold map_row. cbn [premises arity result map]. step.
  rewrite map_subst, m_cone_entry, m_phi_sub, m_phi_ext by exact dC.
  rewrite m_all with (fs := fs) by (auto; apply ids_len). rewrite m_ids, (fillers_data_fixed fsd fs read (table_fixed _ _ H1)), (fixed_ctx _ dΘ).
  erewrite m_upto; [reflexivity|]. intros t' lt'.
  destruct (leg_found E ms Θ tm θ fsd q fs t' read ok ltac:(lia)) as [r' [found l']]. unfold leg_phi.
  rewrite (m_former' _ _ _ _ found (IH t' lt' _ _ _ _ found)) by (rewrite l'; apply ids_len).
  unfold all_ix. step. now rewrite m_ids, map_len, (fillers_data_fixed fsd fs read (table_fixed _ _ H1)), (fixed_ctx _ dΘ).
Qed.

(* ---- Λ *)
Lemma len_inst P q v E : len (instantiate (mctx P) q (msub v) (mctx E)) = len (instantiate P q v E).
Proof. now rewrite <- m_instantiate, map_len. Qed.
Lemma lam_natural p q j ix r : rows (mk_phi g_lam p q j) ix = Some r -> rows (mk_phi g_lam p q j) (mdata ix) = Some (map_row m r).
Proof.
  unfold cell_rows_phi at 1. cbn [g_kind g_p g_q g_j]. unfold phi_rows at 1. cbn [g_kind g_p g_q g_j].
  destruct ix as [|P ns [|E ms [|Θ tm [|G7 m7 d7|A7 e7|t7 e7|θ [|G6 m6 d6|A6 e6|t6 e6|v [|G5 m5 d5|A5 e5|W [|G4 m4 d4|A4 e4|t4 e4|c fsd]|s5 e5]]]|A8 e8|t8 e8|s8 e8]|A9 e9|t9 e9|s9 e9]|A10 e10|t10 e10|s10 e10]; try discriminate.
  all: try (intros h; destruct ns; discriminate h). destruct ns; [|intros h; discriminate h].
  destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate].
  destruct (phi_ok eqbK q E ms Θ tm θ fs && Nat.eqb p (len P) && Nat.eqb (sub_len v) q
            && Nat.eqb (sub_len c) (ncomp cell eqbK fs Θ tm) && Nat.eqb j 0) eqn:ok; [|discriminate]. intros [= <-].
  parts.
  match goal with h : phi_ok _ _ _ _ _ _ _ _ = true |- _ => rename h into okp end.
  match goal with h : Nat.eqb p _ = true |- _ => rename h into hp end.
  match goal with h : Nat.eqb (sub_len v) _ = true |- _ => rename h into hv end.
  match goal with h : Nat.eqb (sub_len c) _ = true |- _ => rename h into hc end.
  match goal with h : Nat.eqb j _ = true |- _ => rename h into hj end.
  pose proof okp as ok'. unfold phi_ok in ok'. parts.
  match goal with h : table_ok _ _ _ = true |- _ => rename h into tok end. destruct (table_parts _ _ tok) as [dΘ dC].
  unfold cell_rows_phi, phi_rows. cbn [g_kind g_p g_q g_j]. step.
  rewrite m_read_fillers, read. cbn [option_map]. rewrite (table_fixed _ _ tok), (fixed_ctx _ dΘ), (m_phi_ok _ _ _ _ _ _ _ okp).
  rewrite map_len, !map_sub_len, hp, hv, hc, hj. cbn [andb].
  unfold map_row. cbn [premises arity result map]. step.
  apply Nat.eqb_eq in hv.
  rewrite m_phi_ext, map_compose, m_model, m_instantiate, m_sub_of_list, m_sub_terms by exact dC.
  rewrite m_ids, <- (map_len m (instantiate P q v E)), m_instantiate.
  rewrite m_all with (fs := fs) by auto. rewrite (fixed_ctx _ dΘ). reflexivity.
Qed.

(* ---- β and Λ on cells: their templates are deep, so the map acts on the arguments *)
Lemma subs_of_map ts : msub (subs_of ts) = subs_of (map mtm ts).
Proof. unfold subs_of. now rewrite m_sub_of_list. Qed.
Lemma m_beta_args θs W U L legs cs ups :
  msub (beta_args θs W U L legs cs ups) = beta_args (map mtm θs) (mtm W) (mtm U) (mtm L) (map mtm legs) (map mtm cs) (map mtm ups).
Proof. unfold beta_args. now rewrite subs_of_map, !map_app. Qed.
Lemma m_repeat W k : map mtm (repeat W k) = repeat (mtm W) k. Proof. induction k; cbn; congruence. Qed.
Lemma m_lam_cell_args θs W U f g legs ups :
  msub (lam_cell_args θs W U f g legs ups) = lam_cell_args (map mtm θs) (mtm W) (mtm U) (mtm f) (mtm g) (map mtm legs) (map mtm ups).
Proof. unfold lam_cell_args. now rewrite subs_of_map, !map_app, m_repeat, length_map. Qed.
Lemma m_ext_from cellty n args args' D t fuel :
  (forall t', t <= t' -> t' < t + fuel -> deep_ty (cellty t') = true) ->
  (forall ups, msub (args ups) = args' (map mtm ups)) ->
  mctx (beta_ext_from cellty n args D t fuel) = beta_ext_from cellty n args' (mctx D) t fuel.
Proof.
  intros deep same. revert D t deep. induction fuel as [|fuel IH]; intros D t deep; [reflexivity|].
  cbn [beta_ext_from]. rewrite IH by (intros; apply deep; lia). rewrite mc_ext, map_len, map_subst, (fixed_ty _ (deep t ltac:(lia) ltac:(lia))).
  now rewrite same, m_vars.
Qed.
Lemma t_cell_deep fs Θ qs t : t_pure cell eqbK fs Θ qs = true -> t < len Θ -> deep_ty (t_cell cell eqbK fs Θ qs t) = true.
Proof. unfold t_pure. rewrite forallb_forall. intros all below. apply all, in_seq. lia. Qed.
Lemma t_cell2_deep fs Θ qs t : t_pure2 cell eqbK fs Θ qs = true -> t < len Θ -> deep_ty (t_cell2 cell eqbK fs Θ qs t) = true.
Proof. unfold t_pure2. rewrite forallb_forall. intros all below. apply all, in_seq. lia. Qed.
Lemma m_pc_premise fs Θ qs : hi_ok eqbK fs Θ qs = true -> deep_ctx (cone_ctx eqbK fs Θ) = true ->
  map (map_premise m) (pc_premise eqbK fs Θ qs) = pc_premise eqbK fs Θ qs.
Proof.
  unfold hi_ok, pc_premise. destruct (low_dim Θ); [reflexivity|]. intros h dc. parts. cbn [map]. rewrite mp_sub.
  now rewrite (fixed_ctx _ H2), (fixed_sub _ H1), (fixed_ctx _ dc).
Qed.

(* ---- Sizes *)
Lemma ctx_list_len (G : Ctx K) : length (ctx_list G) = len G.
Proof. induction G as [|G IH A]; cbn; [reflexivity|]. rewrite length_app, IH. cbn. lia. Qed.
Lemma cone_fold_len (h : Ctx K -> nat -> Ty K -> Ty K) l (C : Ctx K) i :
  len (fst (fold_left (fun '(C, i) T => (extend C (h C i T), S i)) l (C, i))) = len C + length l.
Proof. revert C i. induction l as [|T l IH]; intros C i; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma cone_len fs Θ : len (cone_ctx eqbK fs Θ) = S (len Θ + len Θ).
Proof. unfold cone_ctx. erewrite cone_fold_len. rewrite ctx_list_len. cbn. lia. Qed.
Lemma extend_all_len (C : Ctx K) As : len C <= len (extend_all C As).
Proof. unfold extend_all. revert C. induction As as [|A As IH]; intros C; cbn; [lia|]. specialize (IH (extend C A)). cbn in IH. lia. Qed.
Lemma lcone_len fs Θ tm : len (cone_ctx eqbK fs Θ) <= len (lcone_ctx cell eqbK fs Θ tm).
Proof.
  unfold lcone_ctx. generalize (cone_ctx eqbK fs Θ). induction tm as [|e tm IH]; intros C; cbn; [lia|].
  specialize (IH (extend_all C (inv_entries cell C (S (len Θ + fst e))))). pose proof (extend_all_len C (inv_entries cell C (S (len Θ + fst e)))). lia.
Qed.
Lemma ncomp_ge fs Θ tm : len Θ <= ncomp cell eqbK fs Θ tm.
Proof. unfold ncomp. pose proof (lcone_len fs Θ tm). rewrite cone_len in H. lia. Qed.
Lemma extend_sub_len (s : Sub K) n k : sub_len (extend_sub s n k) = sub_len s + k.
Proof. induction k; cbn; lia. Qed.
Lemma model_len P q v (E : Ctx K) : decl_ok q E = true -> sub_len v = q -> sub_len (model P q v E) = len E.
Proof. intros d l. pose proof (decl_len q E d). unfold model. rewrite extend_sub_len. lia. Qed.

(* ---- The legs, all at once *)
Lemma m_legs E ms Θ tm θ fsd q fs k n s : read_fillers fsd = Some fs -> phi_ok eqbK q E ms Θ tm θ fs = true ->
  k <= ncomp cell eqbK fs Θ tm -> sub_len s = len E ->
  map mtm (upto k (fun t => leg_phi phi E ms Θ tm θ fsd q t s) n) = upto k (fun t => leg_phi phi (mctx E) ms Θ tm (msub θ) fsd q t (msub s)) n.
Proof.
  intros read ok le l. pose proof ok as ok'. unfold phi_ok in ok'. parts.
  match goal with h : table_ok _ _ _ = true |- _ => rename h into tok end. destruct (table_parts _ _ tok) as [dΘ dC].
  apply m_upto. intros t lt.
  destruct (leg_found E ms Θ tm θ fsd q fs t read ok ltac:(lia)) as [r' [found l']]. unfold leg_phi.
  rewrite (m_former' _ _ _ _ found (leg_natural _ _ _ _ _ found)) by lia.
  unfold all_ix. step. now rewrite (fillers_data_fixed fsd fs read (table_fixed _ _ tok)), (fixed_ctx _ dΘ).
Qed.

(* ---- Λ on cells *)
Lemma lamcell_natural p q j ix r : rows (mk_phi g_lam_cell p q j) ix = Some r -> rows (mk_phi g_lam_cell p q j) (mdata ix) = Some (map_row m r).
Proof.
  unfold cell_rows_phi at 1. cbn [g_kind g_p g_q g_j].
  destruct ix as [|? ? ?|? ?|? ?|qsd [|P ns [|E ms [|Θ ts [|? ? ?|? ?|? ?|θ [|? ? ?|? ?|? ?|v [|? ? ?|? ?|W [|? ? ?|? ?|f [|? ? ?|? ?|g [|? ? ?|? ?|? ?|a fsd]|? ?]|? ?]|? ?]]]|? ?|? ?|? ?]|? ?|? ?|? ?]|? ?|? ?|? ?]].
  all: try (intros h; unfold phi_rows in h; discriminate h).
  all: try (destruct ns; [|intros h; unfold phi_rows in h; discriminate h]).
  all: try (destruct ts; [|intros h; unfold phi_rows in h; discriminate h]).
  all: try (intros h; unfold phi_rows in h; discriminate h).
  destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate].
  destruct (phi_ok eqbK q E ms Θ [] θ fs && hi_ok eqbK fs Θ (sub_terms qsd) && deep_sub qsd && t_pure2 cell eqbK fs Θ (sub_terms qsd)
            && Nat.eqb p (len P) && Nat.eqb (sub_len v) q && Nat.eqb (sub_len a) (len Θ) && Nat.eqb j (len Θ)) eqn:ok; [|discriminate].
  intros [= <-]. parts.
  match goal with h : phi_ok _ _ _ _ _ _ _ _ = true |- _ => rename h into okp end.
  match goal with h : hi_ok _ _ _ _ = true |- _ => rename h into hok end.
  match goal with h : deep_sub _ = true |- _ => rename h into dq end.
  match goal with h : t_pure2 _ _ _ _ _ = true |- _ => rename h into tp end.
  match goal with h : Nat.eqb p _ = true |- _ => rename h into hp end.
  match goal with h : Nat.eqb (sub_len v) _ = true |- _ => rename h into hv end.
  match goal with h : Nat.eqb (sub_len a) _ = true |- _ => rename h into ha end.
  match goal with h : Nat.eqb j _ = true |- _ => rename h into hj end.
  pose proof okp as ok'. unfold phi_ok in ok'. parts.
  match goal with h : table_ok _ _ _ = true |- _ => rename h into tok end. destruct (table_parts _ _ tok) as [dΘ dC].
  match goal with h : decl_ok _ _ = true |- _ => rename h into dok end.
  unfold cell_rows_phi. cbn [g_kind g_p g_q g_j]. step.
  rewrite (fixed_sub _ dq), m_read_fillers, read. cbn [option_map]. rewrite (table_fixed _ _ tok), (fixed_ctx _ dΘ), (m_phi_ok _ _ _ _ _ _ _ okp).
  rewrite map_len, !map_sub_len, hok, dq, tp, hp, hv, ha, hj. cbn [andb].
  apply Nat.eqb_eq in hv.
  unfold map_row. cbn [premises arity result]. rewrite (fillers_data_fixed fsd fs read (table_fixed _ _ tok)). cbn [map app]. rewrite map_app, (m_pc_premise _ _ _ hok dC). cbn [map]. step.
  rewrite m_all with (fs := fs) by auto. rewrite (fixed_ctx _ dΘ).
  unfold cell_ext.
  rewrite (m_ext_from _ _ _ (lam_cell_args (sub_terms (compose (msub θ) (model (mctx P) q (msub v) (mctx E)))) (mtm W)
     (all_phi phi (mctx E) ms Θ [] (msub θ) (mdata fsd) q (msub v)) (mtm f) (mtm g)
     (upto (len Θ) (fun t => leg_phi phi (mctx E) ms Θ [] (msub θ) fsd q t (model (mctx P) q (msub v) (mctx E))) (len Θ)))).
  2: { intros t' _ lt'. apply t_cell2_deep; [exact tp|lia]. }
  2: { intros ups. rewrite m_lam_cell_args, <- m_sub_terms, map_compose, m_model, m_all with (fs := fs) by auto.
       rewrite (fixed_ctx _ dΘ), (m_legs _ _ _ _ _ _ _ fs) by (auto using ncomp_ge; apply model_len; auto). rewrite m_model. reflexivity. }
  rewrite m_sub_of_list, m_sub_terms, m_ids, m_instantiate, (fillers_data_fixed fsd fs read (table_fixed _ _ tok)).
  rewrite <- (map_len m (instantiate P q v E)), m_instantiate. reflexivity.
Qed.

End Natural.
