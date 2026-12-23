From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Weakening Subst DesArity DesHeads GrayMarks
  Kernel.Rules Kernel.Definitions Kernel.Brep Kernel.BrepNatural Kernel.Cones Kernel.BrepPhi.
Import ListNotations.

(* BREP at a general cone target commutes with unfolding opaque definitions
   (the obligation `natural` of Kernel/Definitions.v), for any table that
   defines no BrepPhi name that has a rule (the kernel's `plain`) and whose
   bodies mention only their arity. *)
Section Natural.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (phi : phi_name -> K) (defs : definitions sig).
Hypothesis separate : forall b ix r, phi_rule phi (eqb_const sig) b ix = Some r -> defs (phi b) = None.
Hypothesis bodies : scoped_bodies sig defs.
Hypothesis eqb_refl_k : forall k, eqb_const sig k k = true.
Local Notation eqbK := (eqb_const sig).

Local Notation uty := (unfold_ty sig defs).
Local Notation utm := (unfold_tm sig defs).
Local Notation uctx := (unfold_ctx sig defs).
Local Notation usub := (unfold_sub sig defs).
Local Notation udata := (unfold_data sig defs).

(* Former-free syntax is fixed by unfolding *)
Lemma pure_fixed :
  (forall A, pure_ty A = true -> uty A = A) /\
  (forall t, pure_tm t = true -> utm t = t) /\
  (forall G, pure_ctx G = true -> uctx G = G) /\
  (forall s, pure_sub s = true -> usub s = s).
Proof.
  apply syntax_ind; intros; cbn [pure_ty pure_tm pure_ctx pure_sub] in *;
    rewrite ?andb_true_iff in *; try discriminate; try reflexivity;
    cbn [unfold_ty unfold_tm unfold_ctx unfold_sub]; f_equal; intuition auto.
Qed.
Lemma pure_ty_fixed A : pure_ty A = true -> uty A = A. Proof. apply pure_fixed. Qed.
Lemma pure_tm_fixed t : pure_tm t = true -> utm t = t. Proof. apply pure_fixed. Qed.
Lemma pure_ctx_fixed G : pure_ctx G = true -> uctx G = G. Proof. apply pure_fixed. Qed.

Lemma pure_lookup (G : Ctx K) i A : pure_ctx G = true -> lookup G i = Some A -> pure_ty A = true.
Proof.
  induction G as [|G IH B]; [discriminate|]. cbn [pure_ctx lookup]. rewrite andb_true_iff.
  intros [pg pb]. destruct (Nat.eqb i (len G)); [now intros [= <-]|now apply IH].
Qed.

Lemma cone_entry_pure fs Θ j : pure_ctx (cone_ctx eqbK fs Θ) = true ->
  pure_ty (cone_entry eqbK fs Θ j) = true.
Proof.
  intros p. unfold cone_entry. destruct (lookup _ _) as [T|] eqn:found; [|reflexivity].
  exact (pure_lookup _ _ _ p found).
Qed.

(* The index's fillers, read after unfolding *)
Definition u3 (f : Ctx K * Ty K * Tm K) := let '(Q, B, P) := f in (uctx Q, uty B, utm P).

Fixpoint read_fillers_u (d : Data K) : read_fillers (udata d) = option_map (map u3) (read_fillers d).
Proof.
  destruct d as [|G ms d|A d|t d|s d]; cbn [unfold_data read_fillers]; try reflexivity.
  destruct d as [|G' ms' d'|A d'|t d'|s d']; cbn [unfold_data read_fillers]; try reflexivity.
  destruct d' as [|G'' ms'' d''|A' d''|t' d''|s' d'']; cbn [unfold_data read_fillers]; try reflexivity.
  rewrite (read_fillers_u d''). now destruct (read_fillers d'').
Qed.

Lemma pure_fillers_fixed fs : pure_fillers fs = true -> map u3 fs = fs.
Proof.
  induction fs as [|[[Q B] P] fs IH]; [reflexivity|]. cbn [pure_fillers forallb map u3].
  rewrite !andb_true_iff. intros [[[q b] p] rest]. fold (pure_fillers fs) in rest.
  now rewrite pure_ctx_fixed, pure_ty_fixed, pure_tm_fixed, IH.
Qed.

Lemma table_fixed Θ fs : table_ok eqbK Θ fs = true -> map u3 fs = fs.
Proof. unfold table_ok. rewrite !andb_true_iff. intros [[pure _] _]. now apply pure_fillers_fixed. Qed.

Lemma u_table_premises Θ fs : table_ok eqbK Θ fs = true ->
  map (unfold_premise sig defs) (table_premises eqbK fs) = table_premises eqbK fs.
Proof.
  unfold table_ok, table_premises. rewrite !andb_true_iff. intros [[pure _] cones].
  assert (go : forall l, pure_fillers l = true ->
    forallb (fun '(Q, B, _) => pure_ctx (cone_ctx eqbK fs Q) && pure_ty (filler_ty eqbK fs Q B)) l = true ->
    map (unfold_premise sig defs) (flat_map (entry_premises eqbK fs) l) = flat_map (entry_premises eqbK fs) l).
  { induction l as [|[[Q B] P] l IH]; [reflexivity|]. cbn [pure_fillers forallb flat_map].
    rewrite !andb_true_iff. intros [[[q b] p] rest] [[cone type] rest']. fold (pure_fillers l) in rest.
    rewrite map_app, (IH rest rest'). f_equal. unfold entry_premises. cbn [map unfold_premise].
    rewrite (u_subst_ty sig defs bodies), (u_coh sig defs), (u_id_sub sig defs), (pure_ctx_fixed _ q),
      (pure_ty_fixed _ b), (pure_tm_fixed _ p), (pure_ctx_fixed _ cone), (pure_ty_fixed _ type).
    reflexivity. }
  now apply go.
Qed.

(* The tests of the rules hold after unfolding *)
Lemma u_target_ok q E Θ θ : target_ok q E Θ θ = true -> target_ok q (uctx E) Θ (usub θ) = true.
Proof.
  revert θ. induction Θ as [|Θ IH A]; intros [|θ t]; cbn [target_ok unfold_sub]; try easy.
  rewrite !andb_true_iff. intros [rest here]. split; [now apply IH|].
  destruct A; [|reflexivity]. apply orb_true_iff in here as [sort|free]; apply orb_true_iff.
  - left. now apply u_sort_var.
  - right. apply negb_true_iff in free. apply negb_true_iff. now apply free_unfold.
Qed.

Lemma u_phi_decl q E ms Θ θ fs : phi_decl eqbK q E ms Θ θ fs = true ->
  phi_decl eqbK q (uctx E) ms Θ (usub θ) fs = true.
Proof.
  unfold phi_decl. rewrite !andb_true_iff, u_sub_len.
  intros [[[[[pos len] tgt] pt] pf] pc].
  repeat split; auto using u_target_ok. exact (u_positive sig eqbK defs (eqb_const_sound sig) eqb_refl_k bodies _ _ _ pos).
Qed.

(* Unfolding commutes with the constructions of BrepPhi.v *)
Lemma u_sub_of_list ts acc : usub (sub_of_list ts acc) = sub_of_list (map utm ts) (usub acc).
Proof. revert acc. induction ts as [|t ts IH]; intros acc; [reflexivity|]. cbn. now rewrite IH. Qed.

Lemma u_sub_terms c : sub_terms (usub c) = map utm (sub_terms c).
Proof. induction c as [|c IH t]; [reflexivity|]. cbn [sub_terms unfold_sub]. now rewrite IH, map_app. Qed.

Lemma u_phi_sub Θ θ' W ps : usub (phi_sub Θ θ' W ps) = phi_sub Θ (usub θ') (utm W) (map utm ps).
Proof. unfold phi_sub. now rewrite u_sub_of_list. Qed.

Lemma map_vars (f : nat -> nat) l : map utm (map (fun j => var (f j)) l) = map (fun j => var (f j)) l.
Proof. induction l; cbn; congruence. Qed.

Lemma u_phi_ext_from fs Θ θ' W D j fuel : pure_ctx (cone_ctx eqbK fs Θ) = true ->
  uctx (phi_ext_from eqbK fs Θ θ' W D j fuel) = phi_ext_from eqbK fs Θ (usub θ') (utm W) (uctx D) j fuel.
Proof.
  intros pure. revert D j. induction fuel as [|fuel IH]; intros D j; [reflexivity|].
  cbn [phi_ext_from]. rewrite IH. cbn [unfold_ctx]. rewrite u_len.
  rewrite (u_subst_ty sig defs bodies), u_phi_sub, (pure_ty_fixed _ (cone_entry_pure _ _ _ pure)).
  now rewrite map_vars.
Qed.

Lemma u_phi_ext fs Θ θ' W D : pure_ctx (cone_ctx eqbK fs Θ) = true ->
  uctx (phi_ext eqbK fs Θ θ' W D) = phi_ext eqbK fs Θ (usub θ') (utm W) (uctx D).
Proof. apply u_phi_ext_from. Qed.

Lemma u_phi b ix s : (exists r, phi_rule phi eqbK b ix = Some r) ->
  utm (former (phi b) ix s) = former (phi b) (udata ix) (usub s).
Proof. intros [r found]. cbn [unfold_tm]. now rewrite (separate _ _ _ found). Qed.

Lemma u_upto j (f g : nat -> Tm K) n : (forall t, t < j -> utm (f t) = g t) ->
  map utm (upto j f n) = upto j g n.
Proof.
  intros same. unfold upto. rewrite map_map. apply map_ext. intros t.
  destruct (Nat.ltb t j) eqn:lt; [apply same, Nat.ltb_lt, lt|reflexivity].
Qed.

Lemma u_leg_phi E ms Θ tm θ fsd q j' s :
  (exists r, phi_rule phi eqbK (mk_phi g_leg 0 q j') (d_ctx E ms (d_ctx Θ tm (d_sub θ fsd))) = Some r) ->
  utm (leg_phi phi E ms Θ tm θ fsd q j' s) = leg_phi phi (uctx E) ms (uctx Θ) tm (usub θ) (udata fsd) q j' (usub s).
Proof. intros ex. unfold leg_phi. now rewrite u_phi. Qed.

Lemma u_former_id b ix m : (exists r, phi_rule phi eqbK b ix = Some r) -> utm (former (phi b) ix (id_sub_n K m)) = former (phi b) (udata ix) (id_sub_n K m).
Proof. intros ex. now rewrite u_phi, (u_id_sub sig defs). Qed.

Lemma u_compose r s : usub (compose K r s) = compose K (usub r) (usub s).
Proof. exact (proj2 (proj2 (proj2 (u_subst sig defs bodies))) r s). Qed.

Lemma u_arr A t u : uty (arr A t u) = arr (uty A) (utm t) (utm u). Proof. reflexivity. Qed.
Lemma u_star : uty star = star. Proof. reflexivity. Qed.
Lemma len_instantiate_u P q v E : len (instantiate (uctx P) q (usub v) (uctx E)) = len (instantiate P q v E).
Proof. rewrite <- (u_instantiate sig defs bodies). apply u_len. Qed.

(* β's template is pure, so unfolding acts on its arguments only *)
Lemma t_cell_pure fs Θ qs t : t_pure eqbK fs Θ qs = true -> t < len Θ -> pure_ty (t_cell eqbK fs Θ qs t) = true.
Proof.
  unfold t_pure. rewrite forallb_forall. intros all below. apply all. apply in_seq. lia.
Qed.

Lemma u_t_cell fs Θ qs t σ : t_pure eqbK fs Θ qs = true -> t < len Θ ->
  uty (subst_ty (t_cell eqbK fs Θ qs t) σ) = subst_ty (t_cell eqbK fs Θ qs t) (usub σ).
Proof.
  intros pure below. rewrite (u_subst_ty sig defs bodies). now rewrite (pure_ty_fixed _ (t_cell_pure _ _ _ _ pure below)).
Qed.

Lemma u_beta_args θs W U L legs cs ups :
  usub (beta_args θs W U L legs cs ups) =
  beta_args (map utm θs) (utm W) (utm U) (utm L) (map utm legs) (map utm cs) (map utm ups).
Proof. unfold beta_args, subs_of. rewrite u_sub_of_list. now rewrite !map_app. Qed.

Lemma u_ext_from cell n args args' D t fuel :
  (forall t', t <= t' -> t' < t + fuel -> pure_ty (cell t') = true) ->
  (forall ups, usub (args ups) = args' (map utm ups)) ->
  uctx (beta_ext_from cell n args D t fuel) = beta_ext_from cell n args' (uctx D) t fuel.
Proof.
  intros pure same. revert D t pure. induction fuel as [|fuel IH]; intros D t pure; [reflexivity|].
  cbn [beta_ext_from]. rewrite IH by (intros; apply pure; lia).
  change (uctx (extend ?D ?A)) with (extend (uctx D) (uty A)). rewrite u_len.
  rewrite (u_subst_ty sig defs bodies), (pure_ty_fixed _ (pure t ltac:(lia) ltac:(lia))).
  rewrite same, map_vars. reflexivity.
Qed.

Lemma u_beta_ext fs Θ qs θs W U L legs cs D m : t_pure eqbK fs Θ qs = true -> m <= len Θ ->
  uctx (beta_ext eqbK fs Θ qs (beta_args θs W U L legs cs) D m) =
  beta_ext eqbK fs Θ qs (beta_args (map utm θs) (utm W) (utm U) (utm L) (map utm legs) (map utm cs)) (uctx D) m.
Proof.
  intros pure le. apply u_ext_from; [intros t' _ lt; apply (t_cell_pure _ _ _ _ pure); lia|].
  intros ups. apply u_beta_args.
Qed.

Lemma t_cell2_pure fs Θ qs t : t_pure2 eqbK fs Θ qs = true -> t < len Θ -> pure_ty (t_cell2 eqbK fs Θ qs t) = true.
Proof.
  unfold t_pure2. rewrite forallb_forall. intros all below. apply all. apply in_seq. lia.
Qed.

Lemma map_repeat_u W k : map utm (repeat W k) = repeat (utm W) k.
Proof. induction k; cbn; congruence. Qed.

Lemma u_lam_cell_args θs W U f g legs ups :
  usub (lam_cell_args θs W U f g legs ups) =
  lam_cell_args (map utm θs) (utm W) (utm U) (utm f) (utm g) (map utm legs) (map utm ups).
Proof.
  unfold lam_cell_args, subs_of. rewrite u_sub_of_list, !map_app, map_repeat_u, length_map. reflexivity.
Qed.

Lemma u_cell_ext fs Θ qs θs W U f g legs D : t_pure2 eqbK fs Θ qs = true ->
  uctx (cell_ext eqbK fs Θ qs (lam_cell_args θs W U f g legs) D) =
  cell_ext eqbK fs Θ qs (lam_cell_args (map utm θs) (utm W) (utm U) (utm f) (utm g) (map utm legs)) (uctx D).
Proof.
  intros pure. apply u_ext_from; [intros t' _ lt; apply (t_cell2_pure _ _ _ _ pure); lia|].
  intros ups. apply u_lam_cell_args.
Qed.

Lemma u_data_nil : udata d_nil = d_nil. Proof. reflexivity. Qed.
Lemma u_data_ctx G ms rest : udata (d_ctx G ms rest) = d_ctx (uctx G) ms (udata rest). Proof. reflexivity. Qed.
Lemma u_data_tm t rest : udata (d_tm t rest) = d_tm (utm t) (udata rest). Proof. reflexivity. Qed.
Lemma u_data_sub s rest : udata (d_sub s rest) = d_sub (usub s) (udata rest). Proof. reflexivity. Qed.

Lemma u_pc_premise fs Θ qs : hi_ok eqbK fs Θ qs = true -> pure_ctx (cone_ctx eqbK fs Θ) = true ->
  map (unfold_premise sig defs) (pc_premise eqbK fs Θ qs) = pc_premise eqbK fs Θ qs.
Proof.
  unfold hi_ok, pc_premise. destruct (low_dim Θ); [reflexivity|]. cbv iota. rewrite !andb_true_iff.
  intros [[[[_ _] C] s] _] pc. cbn [map unfold_premise].
  rewrite (pure_ctx_fixed _ C), (proj2 (proj2 (proj2 pure_fixed)) _ s), (pure_ctx_fixed _ pc). reflexivity.
Qed.
Lemma pure_sub_fixed s : pure_sub s = true -> usub s = s. Proof. apply pure_fixed. Qed.

(* A head inside a rule of this file has a rule of its own, at its index *)
Ltac has_rule :=
  eexists; unfold phi_rule; cbn [g_kind g_p g_q g_j];
  repeat match goal with H : read_fillers _ = Some _ |- _ => rewrite H end; cbn [option_map];
  repeat match goal with H : ?t < ?n |- context [Nat.ltb ?t ?n] => rewrite (proj2 (Nat.ltb_lt t n) H) end;
  repeat match goal with H : ?b = true |- context [?b] => rewrite H end;
  cbn [andb]; reflexivity.

Theorem phi_natural b ix r : phi_rule phi eqbK b ix = Some r ->
  phi_rule phi eqbK b (udata ix) = Some (unfold_rule sig defs r).
Proof.
  destruct b as [kind p q j]. unfold phi_rule. cbn [g_kind g_p g_q g_j].
  destruct kind.
  - (* ∀ *)
    destruct ix as [|E ms [|Θ ns [|G1 m1 d1|A1 e1|t1 e1|θ fsd]|A2 e2|t2 e2|s2 e2]|A3 e3|t3 e3|s3 e3]; try discriminate.
    all: try (intros no; discriminate no).
    rewrite !u_data_ctx, u_data_sub, read_fillers_u.
    destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate]. cbn [option_map].
    destruct (phi_decl eqbK q E ms Θ θ fs && theta_ok Θ ns) eqn:ok; [|discriminate]. intros [= <-].
    apply andb_true_iff in ok as [ok th].
    pose proof ok as ok'. unfold phi_decl in ok'. rewrite !andb_true_iff in ok'.
    destruct ok' as [[[[[_ _] _] pΘ] pf] pc].
    rewrite (table_fixed _ _ pf), (pure_ctx_fixed _ pΘ), (u_phi_decl _ _ _ _ _ _ ok), th.
    unfold plain_rule, unfold_rule; cbn [parameters premises arity arity_marks result declared is_lift shape app map unfold_premise].
    rewrite !map_app, (u_table_premises _ _ pf). cbn [map unfold_premise].
    rewrite (u_take sig defs), u_phi_ext, (pure_ctx_fixed _ pΘ) by exact pc. cbn [unfold_ctx unfold_tm unfold_ty]. now rewrite u_len.
  - (* the legs *)
    destruct ix as [|E ms [|Θ ns [|G1 m1 d1|A1 e1|t1 e1|θ fsd]|A2 e2|t2 e2|s2 e2]|A3 e3|t3 e3|s3 e3]; try discriminate.
    all: try (intros no; discriminate no).
    rewrite !u_data_ctx, u_data_sub, read_fillers_u.
    destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate]. cbn [option_map].
    destruct (phi_decl eqbK q E ms Θ θ fs && theta_ok Θ ns && Nat.ltb j (len Θ)) eqn:ok; [|discriminate]. intros [= <-].
    apply andb_true_iff in ok as [ok lt]. apply andb_true_iff in ok as [ok th].
    pose proof ok as ok'. unfold phi_decl in ok'. rewrite !andb_true_iff in ok'.
    destruct ok' as [[[[[_ _] _] pΘ] pf] pc].
    rewrite (table_fixed _ _ pf), (pure_ctx_fixed _ pΘ), (u_phi_decl _ _ _ _ _ _ ok), th, lt.
    cbn [andb].
    unfold plain_rule, unfold_rule; cbn [parameters premises arity arity_marks result declared is_lift shape app map unfold_premise].
    rewrite (u_subst_ty sig defs bodies), (pure_ty_fixed _ (cone_entry_pure _ _ _ pc)), u_phi_sub.
    apply Nat.ltb_lt in lt.
    erewrite u_upto by (intros t' lt'; assert (t' < len Θ) by lia; rewrite u_leg_phi, (u_id_sub sig defs) by has_rule; reflexivity).
    rewrite u_phi_ext by exact pc. unfold all_phi. rewrite u_phi by has_rule. rewrite (u_id_sub sig defs), u_len.
    rewrite !u_data_ctx, u_data_sub, (pure_ctx_fixed _ pΘ). reflexivity.
  - (* Λ *)
    destruct ix as [|P ns [|E ms [|Θ ns' [|G7 m7 d7|A7 e7|t7 e7|θ [|G6 m6 d6|A6 e6|t6 e6|v [|G5 m5 d5|A5 e5|W [|G4 m4 d4|A4 e4|t4 e4|c fsd]|s5 e5]]]|A8 e8|t8 e8|s8 e8]|A9 e9|t9 e9|s9 e9]|A10 e10|t10 e10|s10 e10]; try discriminate.
    all: try (intros no; discriminate no).
    rewrite !u_data_ctx, !u_data_sub, u_data_tm, u_data_sub, read_fillers_u.
    destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate]. cbn [option_map].
    destruct (phi_decl eqbK q E ms Θ θ fs && theta_ok Θ ns' && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q
              && Nat.eqb (sub_len K c) (len Θ)) eqn:ok; [|discriminate]. intros [= <-].
    rewrite !andb_true_iff in ok. destruct ok as [[[[ok th] lp] lv] lc].
    pose proof ok as ok'. unfold phi_decl in ok'. rewrite !andb_true_iff in ok'.
    destruct ok' as [[[[[_ _] _] pΘ] pf] pc].
    rewrite (table_fixed _ _ pf), (pure_ctx_fixed _ pΘ), (u_phi_decl _ _ _ _ _ _ ok), th,
      u_len, !u_sub_len, lp, lv, lc. cbn [andb].
    unfold plain_rule, unfold_rule; cbn [parameters premises arity arity_marks result declared is_lift shape app map unfold_premise].
    rewrite u_phi_ext by exact pc. rewrite u_compose, (u_model sig defs), (u_instantiate sig defs bodies).
    rewrite u_sub_of_list, u_sub_terms, (u_id_sub sig defs). rewrite ?u_len.
    rewrite len_instantiate_u, u_arr, u_star. rewrite u_phi by has_rule.
    rewrite !u_data_ctx, u_data_sub, (pure_ctx_fixed _ pΘ). reflexivity.
  - (* Λ on cells *)
    destruct ix as [|G0 m0 d0|A0 e0|t0 e0|qsd [|P ns [|E ms [|Θ ns' [|G7 m7 d7|A7 e7|t7 e7|θ [|G6 m6 d6|A6 e6|t6 e6|v [|G5 m5 d5|A5 e5|W [|G4 m4 d4|A4 e4|f [|G3 m3 d3|A3 e3|g [|G2 m2 d2|A2 e2|t2 e2|a fsd]|s3 e3]|s4 e4]|s5 e5]]]|A8 e8|t8 e8|s8 e8]|A9 e9|t9 e9|s9 e9]|A10 e10|t10 e10|s10 e10]]; try discriminate.
    all: try (intros no; discriminate no).
    rewrite !u_data_sub, !u_data_ctx, !u_data_sub, !u_data_tm, u_data_sub, read_fillers_u.
    destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate]. cbn [option_map].
    destruct (phi_decl eqbK q E ms Θ θ fs && theta_ok Θ ns' && low_dim Θ && hi_ok eqbK fs Θ (sub_terms qsd) && pure_sub qsd
              && t_pure2 eqbK fs Θ (sub_terms qsd) && Nat.eqb p (len P)
              && Nat.eqb (sub_len K v) q && Nat.eqb (sub_len K a) (len Θ) && Nat.eqb j (len Θ)) eqn:ok;
      [|discriminate]. intros [= <-].
    rewrite !andb_true_iff in ok. destruct ok as [[[[[[[[[ok th] low] hi] pq] tp] lp] lv] la] lj].
    pose proof ok as ok'. unfold phi_decl in ok'. rewrite !andb_true_iff in ok'.
    destruct ok' as [[[[[_ _] _] pΘ] pf] pc].
    rewrite (pure_sub_fixed _ pq), (table_fixed _ _ pf), (pure_ctx_fixed _ pΘ), (u_phi_decl _ _ _ _ _ _ ok), th, low, hi, pq, tp,
      u_len, !u_sub_len, lp, lv, la, lj. cbn [andb].
    unfold plain_rule, unfold_rule; cbn [parameters premises arity arity_marks result declared is_lift shape].
    cbn [app map unfold_premise]. rewrite !map_app, (u_pc_premise _ _ _ hi pc). cbn [app map unfold_premise].
    rewrite (u_cell_ext _ _ _ _ _ _ _ _ _ _ tp).
    apply Nat.eqb_eq in lj. subst j.
    erewrite u_upto by (intros t' lt'; rewrite u_leg_phi by has_rule; reflexivity).
    rewrite <- !u_sub_terms, u_compose, (u_model sig defs), (u_instantiate sig defs bodies),
      ?len_instantiate_u, u_sub_of_list, u_sub_terms, (u_id_sub sig defs).
    repeat (rewrite ?u_arr, ?u_star, ?u_data_ctx, ?u_data_sub, ?u_data_tm, ?(pure_ctx_fixed _ pΘ));
    repeat (rewrite u_phi by has_rule); repeat (rewrite ?u_data_ctx, ?u_data_sub, ?u_data_tm, ?(pure_ctx_fixed _ pΘ)).
    reflexivity.
  - (* β *)
    destruct ix as [|G0 m0 d0|A0 e0|t0 e0|qsd [|P ns [|E ms [|Θ ns' [|G7 m7 d7|A7 e7|t7 e7|θ [|G6 m6 d6|A6 e6|t6 e6|v [|G5 m5 d5|A5 e5|W [|G4 m4 d4|A4 e4|t4 e4|c fsd]|s5 e5]]]|A8 e8|t8 e8|s8 e8]|A9 e9|t9 e9|s9 e9]|A10 e10|t10 e10|s10 e10]]; try discriminate.
    all: try (intros no; discriminate no).
    rewrite !u_data_sub, !u_data_ctx, !u_data_sub, u_data_tm, u_data_sub, read_fillers_u.
    destruct (read_fillers fsd) as [fs|] eqn:read; [|discriminate]. cbn [option_map].
    destruct (phi_decl eqbK q E ms Θ θ fs && theta_ok Θ ns' && hi_ok eqbK fs Θ (sub_terms qsd) && pure_sub qsd
              && t_pure eqbK fs Θ (sub_terms qsd) && Nat.ltb j (len Θ)
              && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q && Nat.eqb (sub_len K c) (len Θ)) eqn:ok;
      [|discriminate]. intros [= <-].
    rewrite !andb_true_iff in ok. destruct ok as [[[[[[[[ok th] hi] pq] tp] lj] lp] lv] lc].
    pose proof ok as ok'. unfold phi_decl in ok'. rewrite !andb_true_iff in ok'.
    destruct ok' as [[[[[_ _] _] pΘ] pf] pc].
    rewrite (pure_sub_fixed _ pq), (table_fixed _ _ pf), (pure_ctx_fixed _ pΘ), (u_phi_decl _ _ _ _ _ _ ok), th, hi, pq, tp, lj,
      u_len, !u_sub_len, lp, lv, lc. cbn [andb].
    unfold plain_rule, unfold_rule; cbn [parameters premises arity arity_marks result declared is_lift shape].
    cbn [app map unfold_premise]. rewrite !map_app, (u_pc_premise _ _ _ hi pc). cbn [app map unfold_premise].
    apply Nat.ltb_lt in lj.
    rewrite (u_t_cell _ _ _ _ _ tp lj), u_beta_args, (u_beta_ext _ _ _ _ _ _ _ _ _ _ _ tp lj).
    erewrite (u_upto j) by (intros t' lt'; assert (t' < len Θ) by lia; rewrite u_former_id by has_rule; reflexivity).
    erewrite (u_upto (S j)) by (intros t' lt'; assert (t' < len Θ) by lia; rewrite u_leg_phi by has_rule; reflexivity).
    rewrite <- !u_sub_terms, u_compose, (u_model sig defs),
      (u_instantiate sig defs bodies), ?len_instantiate_u.
    repeat (rewrite u_phi by has_rule). rewrite (u_id_sub sig defs).
    repeat (rewrite ?u_arr, ?u_star, ?u_data_ctx, ?u_data_sub, ?u_data_tm, ?(pure_ctx_fixed _ pΘ), ?(pure_sub_fixed _ pq));
    repeat (rewrite u_phi by has_rule); repeat (rewrite ?u_data_ctx, ?u_data_sub, ?u_data_tm, ?(pure_ctx_fixed _ pΘ), ?(pure_sub_fixed _ pq)).
    reflexivity.
Qed.

End Natural.
