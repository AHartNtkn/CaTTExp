(* The duality D on the rows of Core/Structures.v (notes/structures-duality-d.md,
   S129), first part. For any map that keeps the direction of maps between
   objects ([rev0]) and whose coherence images bring in no variables
   ([coh_vars]), and so for D of Core/DualCoh.v:
   - the signature checks are kept ([r_signature], [r_any_signature]): an entry
     keeps its shape, with the ends of its cells swapped where the map reverses;
   - at an index with no base, d_ctx E [] d_nil, the rows (form), (gen) and
     (lift) at the mapped index are the mapped rows ([r_rows], [dual_rows]),
     when (form) and (gen) at such indexes go to the formers at the mapped
     index and the list formers ⟪…⟫ of Core/Multimap.v go to themselves (nothing is
     assumed about the images elsewhere).
   - so the premise [others] of Core/ContractDuality.v holds at those rows, with the
     formers at the dual index as images ([kernel_others_plain]).
   For any sound and reflexive test of equal heads ([same]), so for the kernel's
   [same_head] ([kernel_dual_rows]), with extended carriers N ↓ X, X ↓ N
   (notes/extension-by-comma.md) among the sources: the map sends N ↓ X to X ↓ N where it
   reverses cells between maps ([ext_image]), which D does when it sends the former of
   N ↓ X to the former at the dual index ([D_ext_image], [ext_sig_dual]).
   Operations with a list source ⟪…⟫ keep it, when the map sends the list formers of
   Core/Multimap.v to themselves ([list_image], for D [mm_list_image]).
   Not here: the index with a base, d_ctx E [] (d_sub t d_nil), whose signature
   [based] is built with [comp_ty], whose D-image is not [comp_ty] at the
   dual entries (the obstacle of the note, §2), and the lift cell, (unit), (unit-β), (nat) and
   (nat-β) (notes/open-issues.md, S129). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Typing Core.Subst Core.Pure Core.Maps Core.Cells Core.Contract Core.ContractNatural Core.Brep Core.BrepNatural Core.Structures Core.DualCoh Core.Kernel.
From CaTTExp Require Core.PullbackShape.
Import ListNotations.

Section Reversing.
Context {K : Type} (m : @table_map K K) (st : st_name -> K).
(* The table's test of equal heads, and what the map does to an extended carrier:
   N ↓ X goes to X ↓ N where the map reverses cells between maps *)
Context (same : K -> K -> bool) (mm : Multimap.mm_name -> K).
Hypothesis same_sound : forall a b, same a b = true -> a = b.
Hypothesis same_refl : forall a, same a a = true.
Hypothesis rev0 : reverse m 0 = false.
Hypothesis ext_image : forall dir N P n X x, map_tm m (ext_head st dir N P n X x) =
  ext_head st (if reverse m 1 then negb dir else dir) (map_tm m N) (map_tm m P) (map_tm m n) (map_tm m X) (map_tm m x).
Hypothesis coh_vars : forall D0 A0 D A s, incl (tm_vars (coh_image m D0 A0 D A s)) (sub_vars s).
(* A former applied to carriers: the former of a nested signature E′ goes to the former at
   the mapped index *)
Hypothesis open_image : forall f i E' s, nested_sig st same mm f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  map_tm m (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) =
  former (st (mk_st s_form f (sub_len s) i)) (d_ctx (map_ctx m E') [] d_nil) (map_sub m s).
(* The list former ⟪…⟫ of an operation's list source goes to itself *)
Hypothesis list_image : forall n s, sub_len s = S (S n) ->
  map_tm m (former (mm (Multimap.mm_list n)) d_nil s) = former (mm (Multimap.mm_list n)) d_nil (map_sub m s).
Implicit Types (E D : Ctx K) (t a c : Tm K) (A B C : Ty K) (s : Sub K).
Local Notation mt := (map_tm m). Local Notation mT := (map_ty m). Local Notation mC := (map_ctx m). Local Notation mS := (map_sub m).

Lemma r_vars : (forall t, incl (tm_vars (mt t)) (tm_vars t)) /\ (forall s, incl (sub_vars (mS s)) (sub_vars s)).
Proof.
  destruct (syntax_ind K (fun _ => True) (fun t => incl (tm_vars (mt t)) (tm_vars t)) (fun s => incl (sub_vars (mS s)) (sub_vars s))) as [_ all];
    try exact all; auto; intros; cbn [map_tm map_sub tm_vars sub_vars].
  - apply incl_refl.
  - exact (incl_tran (coh_vars _ _ _ _ _) H).
  - change (incl (tm_vars (put_tm (tm_image m k ix (map_data m ix)) (mS s))) (sub_vars s)). unfold put_tm. destruct (tm_image m k ix (map_data m ix)) as [[n t]|]; [|apply incl_nil_l].
    destruct (Nat.eqb (sub_len (mS s)) n && tm_in n t) eqn:e; [|apply incl_nil_l].
    apply andb_true_iff in e as [e f]. apply Nat.eqb_eq in e as <-. eapply incl_tran; [exact (proj1 subst_vars t _ f)|exact H].
  - apply incl_refl.
  - apply incl_app; [now apply incl_appl|now apply incl_appr].
Qed.
Lemma r_uses q t : uses_from q t = false -> uses_from q (mt t) = false.
Proof.
  rewrite !(proj1 (proj2 (uses_vars q))). intros no. apply not_true_iff_false. intros yes. apply not_true_iff_false in no. apply no.
  apply existsb_exists in yes as [x [here e]]. apply existsb_exists. exists x. split; [exact (proj1 r_vars t x here)|exact e].
Qed.
Lemma r_lookup_star E i : lookup E i = Some star -> lookup (mC E) i = Some star.
Proof. intros e. now rewrite (map_lookup m E i star e). Qed.
Lemma r_sort_at q E i : sort_at q E i = true -> sort_at q (mC E) i = true.
Proof.
  unfold sort_at. intros h. parts. rewrite H. cbn. destruct (lookup E i) as [[]|] eqn:e; try discriminate. now rewrite (r_lookup_star E i e).
Qed.
Lemma classify_c q E (t : Tm K) : uses_from q t = false -> classify st same mm q E t = Some p_const.
Proof.
  destruct t as [j| |]; cbn [classify]; intros u; [|now rewrite u..].
  cbn [uses_from] in u. unfold sort_at. rewrite u. cbn [andb]. apply Nat.leb_gt in u. destruct (Nat.ltb_spec j q); [reflexivity|lia].
Qed.
Lemma r_arr0 t u : mT (arr star t u) = arr star (mt t) (mt u).
Proof. change (mT (arr star t u)) with (directed (reverse m 0) star (mt t) (mt u)). unfold directed. now rewrite rev0. Qed.
Lemma r_lookup E j : lookup (mC E) j = option_map mT (lookup E j).
Proof. induction E as [|E IH A]; cbn; [reflexivity|]. rewrite map_len. now destruct (Nat.eqb j (len E)). Qed.
Lemma r_fixed_base_leg q E (A P f : Tm K) :
  PullbackShape.fixed_base_leg same q E A P f = true ->
  PullbackShape.fixed_base_leg same q (mC E) (mt A) (mt P) (mt f) = true /\
  (uses_from q A || uses_from q f = true ->
    uses_from q (mt A) || uses_from q (mt f) = true).
Proof.
  unfold PullbackShape.fixed_base_leg. intros h.
  apply orb_true_iff in h as [fixed|moving].
  - apply negb_true_iff in fixed. split; [|now rewrite fixed].
    apply orb_true_iff. left. apply negb_true_iff, orb_false_iff.
    apply orb_false_iff in fixed as [ua uf]. split; now apply r_uses.
  - destruct (PullbackShape.carrier_map_entry_sound same same_sound _ _ _ _ _ moving)
      as (k & j & -> & -> & carrier & earlier & found).
    change (mt (var k)) with (@var K k). change (mt (var j)) with (@var K j).
    split; [|exact (fun h => h)].
    apply orb_true_iff. right. cbn [PullbackShape.carrier_map_entry].
    rewrite (r_sort_at _ _ _ carrier), (proj2 (Nat.ltb_lt _ _) earlier), r_lookup, found.
    cbn [option_map]. rewrite r_arr0, (proj1 (eqb_refl K same same_refl)).
    reflexivity.
Qed.

Lemma r_fixed_base_pullback (flip : bool -> bool)
    (image : forall dir (A P f B g : Tm K),
      mt (PullbackShape.pullback_term st (PullbackShape.span_at dir A P f B g)) =
      PullbackShape.pullback_term st
        (PullbackShape.span_at (flip dir) (mt A) (mt P) (mt f) (mt B) (mt g)))
    q E t :
  PullbackShape.fixed_base_pullback st same q E t = true ->
  PullbackShape.fixed_base_pullback st same q (mC E) (mt t) = true /\
  (uses_from q t = true -> uses_from q (mt t) = true).
Proof.
  intros h.
  destruct (PullbackShape.fixed_base_pullback_sound st same same_sound _ _ _ h)
    as ([dir A P f B g] & -> & scoped & base & l & r).
  change ({| PullbackShape.reverse_comparison := dir; PullbackShape.left_object := A;
    PullbackShape.base_object := P; PullbackShape.left_map := f;
    PullbackShape.right_object := B; PullbackShape.right_map := g |})
    with (PullbackShape.span_at dir A P f B g) in *.
  cbn [PullbackShape.span_at PullbackShape.left_object PullbackShape.base_object
    PullbackShape.left_map PullbackShape.right_object PullbackShape.right_map] in *.
  destruct (r_fixed_base_leg _ _ _ _ _ l) as [l' ul].
  destruct (r_fixed_base_leg _ _ _ _ _ r) as [r' ur].
  pose proof (r_uses _ _ base) as ub.
  assert (mapped : tm_in (len E) (mt (PullbackShape.pullback_term st
    (PullbackShape.span_at dir A P f B g))) = true).
  { apply vars_below, Forall_forall. apply (proj1 (proj2 vars_below)) in scoped.
    rewrite Forall_forall in scoped. intros k ik.
    apply scoped. exact (proj1 r_vars _ _ ik). }
  rewrite image in mapped |- *. split.
  - unfold PullbackShape.fixed_base_pullback.
    rewrite PullbackShape.read_pullback_term by exact same_refl.
    cbn [PullbackShape.span_at PullbackShape.left_object PullbackShape.base_object
      PullbackShape.left_map PullbackShape.right_object PullbackShape.right_map].
    now rewrite map_len, mapped, ub, l', r'.
  - unfold PullbackShape.pullback_term, at_head.
    cbn [PullbackShape.span_at uses_from sub_uses subs fold_left
      PullbackShape.left_object PullbackShape.base_object PullbackShape.left_map
      PullbackShape.right_object PullbackShape.right_map].
    rewrite base, ub. cbn [orb]. rewrite !orb_false_r.
    rewrite <- (orb_assoc (uses_from q A || uses_from q f)),
      <- (orb_assoc (uses_from q (mt A) || uses_from q (mt f))).
    intros used. apply orb_true_iff in used as [ul0|ur0]; apply orb_true_iff.
    + left. now apply ul.
    + right. now apply ur.
Qed.

Lemma classify_ext_intro q E dir N P n k d : uses_from q N = false -> uses_from q P = false -> uses_from q n = false ->
  sort_at q E k = true -> k < d -> q <= d -> lookup E d = Some (arr star (var k) P) ->
  classify st same mm q E (ext_head st dir N P n (var k) (var d)) = Some (p_ext k d).
Proof.
  intros uN uP un so kd qd lk. assert (qk : q <= k) by (unfold sort_at in so; apply andb_true_iff in so as [so _]; now apply Nat.leb_le).
  pose proof (ext_args_head st same same_refl dir N P n (var k) (var d)) as ea.
  assert (no : open_head st same mm (open_leaf st same mm q E) (fun a => negb (uses_from q a)) (ext_head st dir N P n (var k) (var d)) = false)
    by (apply (ext_not_open st same mm same_sound _ _ _ _ _ _ _ _ ea); cbn [uses_from negb]; now rewrite (proj2 (Nat.leb_le q k) qk)).
  unfold ext_head in ea, no |- *. unfold classify.
  cbn [uses_from sub_uses]. rewrite (proj2 (Nat.leb_le q k) qk), !orb_true_r. cbn [negb].
  fold (ext_head st dir N P n (var k) (var d)).
  unfold open_source. rewrite ext_not_pullback, orb_false_r.
  unfold ext_head.
  rewrite no, ea, uN, uP, un, so, lk.
  rewrite (proj2 (Nat.ltb_lt k d) kd), (proj2 (Nat.leb_le q d) qd), Nat.eqb_refl, (proj1 (proj2 (eqb_refl K same same_refl))). reflexivity.
Qed.
(* Shapes of entries: D keeps the shape and swaps the ends of cells of
   dimension ≥ 2 exactly where [reverse] says *)
Definition swap_if (b : bool) (u v : Tm K) : Tm K * Tm K := if b then (v, u) else (u, v).
(* Level i of a tower is a cell of dimension i + 1, whose ends D swaps when it reverses
   that dimension *)
Fixpoint r_levels (i : nat) (ds : list (bool * Tm K * Tm K)) : list (bool * Tm K * Tm K) := match ds with
  | [] => [] | (d, u, v) :: ds => (let '(u', v') := swap_if (reverse m (S i)) (mt u) (mt v) in (d, u', v')) :: r_levels (S i) ds end.
Definition r_cshape (sh : cshape) : cshape := match sh with
  | c_sort => c_sort | c_op Sr Tg => c_op (mt Sr) (mt Tg)
  | c_cells ds Sr Tg => c_cells (r_levels 0 ds) (mt Sr) (mt Tg) end.
Lemma r_levels_app i ds x : r_levels i (ds ++ [x]) = r_levels i ds ++ r_levels (i + length ds) [x].
Proof. revert i. induction ds as [|[[d u] v] ds IH]; intros i; cbn [app r_levels length]; [now rewrite Nat.add_0_r|]. rewrite IH. now replace (S i + length ds) with (i + S (length ds)) by lia. Qed.
Lemma r_levels_dirs i ds : map (fun '(d, _, _) => d) (r_levels i ds) = map (fun '(d, _, _) => d) ds.
Proof. revert i. induction ds as [|[[d u] v] ds IH]; intros i; cbn; [reflexivity|]. destruct (reverse m (S i)); cbn; now rewrite IH. Qed.
Lemma Ty_eq_star (B : Ty K) : {B = star} + {B <> star}.
Proof. destruct B; [now left|right; discriminate|right; discriminate]. Qed.
Lemma tower_arr (B : Ty K) u v : B <> star -> tower (arr B u v) = option_map (fun '(ds, Sr, Tg) => (ds ++ [(true, u, v)], Sr, Tg)) (tower B).
Proof. destruct B; [intros h; now contradiction h|reflexivity|reflexivity]. Qed.
Lemma tower_eqv (B : Ty K) u v : tower (eqv B u v) = option_map (fun '(ds, Sr, Tg) => (ds ++ [(false, u, v)], Sr, Tg)) (tower B).
Proof. reflexivity. Qed.
Lemma tower_dim A ds Sr Tg : tower A = Some (ds, Sr, Tg) -> dim A = S (length ds).
Proof.
  revert ds Sr Tg. induction A as [|B IH u v [|g]|B IH u v]; intros ds Sr Tg h; [discriminate| | |].
  - destruct (Ty_eq_star B) as [->|nb]; [now injection h as <- _ _|]. rewrite (tower_arr _ _ _ nb) in h.
    destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as <- _ _. cbn [dim]. rewrite (IH ds' S' T' eq_refl), length_app. cbn. lia.
  - destruct B; discriminate h.
  - rewrite tower_eqv in h. destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as <- _ _. cbn [dim]. rewrite (IH ds' S' T' eq_refl), length_app. cbn. lia.
Qed.
Lemma m_not_star (B : Ty K) : B <> star -> mT B <> star.
Proof. destruct B as [|B t u [|g]|B t u]; [intros h; now contradiction h| | |]; intros _ e; cbn [map_ty] in e; unfold directed, directed_gap, directed_eqv in e; destruct (reverse m (dim B)); discriminate e. Qed.
Lemma r_tower A ds Sr Tg : tower A = Some (ds, Sr, Tg) -> tower (mT A) = Some (r_levels 0 ds, mt Sr, mt Tg).
Proof.
  revert ds Sr Tg. induction A as [|B IH u v [|g]|B IH u v]; intros ds Sr Tg h; [discriminate| | |].
  2: destruct B; discriminate h.
  - destruct (Ty_eq_star B) as [->|nb].
    + injection h as <- <- <-. cbn [map_ty dim]. unfold directed. rewrite rev0. reflexivity.
    + rewrite (tower_arr _ _ _ nb) in h. destruct (tower B) as [[[ds' S'] T']|] eqn:t; [|discriminate]. injection h as <- <- <-.
      change (mT (arr B u v)) with (directed (reverse m (dim B)) (mT B) (mt u) (mt v)). rewrite (tower_dim _ _ _ _ t), r_levels_app, Nat.add_0_l. cbn [r_levels].
      unfold directed. destruct (reverse m (S (length ds'))); cbn [swap_if]; rewrite (tower_arr _ _ _ (m_not_star _ nb)), (IH ds' S' T' eq_refl); reflexivity.
  - rewrite tower_eqv in h. destruct (tower B) as [[[ds' S'] T']|] eqn:t; [|discriminate]. injection h as <- <- <-.
    change (mT (eqv B u v)) with (directed_eqv (reverse m (dim B)) (mT B) (mt u) (mt v)). rewrite (tower_dim _ _ _ _ t), r_levels_app, Nat.add_0_l. cbn [r_levels].
    unfold directed_eqv. destruct (reverse m (S (length ds'))); cbn [swap_if]; rewrite tower_eqv, (IH ds' S' T' eq_refl); reflexivity.
Qed.
Lemma r_cshape_of A sh : cshape_of A = Some sh -> cshape_of (mT A) = Some (r_cshape sh).
Proof.
  intros h. destruct (Ty_eq_star A) as [->|na]; [now injection h as <-|].
  assert (gen : forall X, X <> star -> cshape_of X = match tower X with
      | Some ([], Sr, Tg) => Some (c_op (K := K) Sr Tg)
      | Some (ds, Sr, Tg) => if upright (map (fun '(d, _, _) => d) ds) then Some (c_cells (K := K) ds Sr Tg) else None
      | None => None end) by (intros X nx; destruct X; [now destruct nx|reflexivity|reflexivity]).
  rewrite (gen A na) in h. rewrite (gen _ (m_not_star _ na)).
  destruct (tower A) as [[[ds Sr] Tg]|] eqn:t; [|discriminate]. rewrite (r_tower _ _ _ _ t).
  destruct ds as [|x ds]; [now injection h as <-|]. destruct x as [[d a] b]. cbn [r_levels].
  assert (rl : r_levels 0 ((d, a, b) :: ds) = (let '(u', v') := swap_if (reverse m 1) (mt a) (mt b) in (d, u', v')) :: r_levels 1 ds) by reflexivity.
  destruct (swap_if (reverse m 1) (mt a) (mt b)) as [a' b'].
  pose proof (r_levels_dirs 0 ((d, a, b) :: ds)) as dirs. rewrite rl in dirs. rewrite dirs.
  destruct (upright _); [|discriminate]. injection h as <-. cbn [r_cshape]. now rewrite rl.
Qed.
Lemma r_sub_list s : sub_list (mS s) = map mt (sub_list s).
Proof. induction s as [|s IH t]; [reflexivity|]. change (mS (sub_extend s t)) with (sub_extend (mS s) (mt t)). cbn [sub_list]. now rewrite IH, map_app. Qed.
Lemma r_list_args t ts : list_args same mm t = Some ts -> list_args same mm (mt t) = Some (map mt ts).
Proof.
  destruct t as [|D A s|h ix s]; try discriminate. destruct ix; try discriminate. unfold list_args.
  destruct (Nat.leb 2 (sub_len s)) eqn:l; [|discriminate]. destruct (same h _) eqn:e; [|discriminate]. cbn [andb].
  apply same_sound in e as ->. intros [= <-]. apply Nat.leb_le in l.
  rewrite (list_image (sub_len s - 2) s ltac:(lia)), map_sub_len, (proj2 (Nat.leb_le _ _) l), same_refl. cbn [andb]. now rewrite r_sub_list.
Qed.
Lemma sub_uses_list q s : sub_uses q s = existsb (uses_from q) (sub_list s).
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_uses sub_list]. rewrite existsb_app, IH. cbn [existsb]. now rewrite orb_false_r. Qed.
(* The nested signature of a former applied to carriers *)
Lemma r_ty_vars A : incl (ty_vars (mT A)) (ty_vars A).
Proof.
  induction A as [|B IH t u g|B IH t u]; [apply incl_refl| |];
    [destruct g as [|g]|]; cbn [map_ty]; unfold directed, directed_gap, directed_eqv;
    destruct (reverse m (dim B)); cbn [ty_vars]; intros x h; rewrite !in_app_iff in h |- *;
    pose proof (proj1 r_vars t x) as Ht; pose proof (proj1 r_vars u x) as Hu;
    (destruct h as [h|[h|h]]; [left; exact (IH x h)|right; tauto|right; tauto]).
Qed.
Lemma r_mentions j t : mentions j t = false -> mentions j (mt t) = false.
Proof.
  unfold mentions. intros h. apply not_true_iff_false. intros e. apply existsb_exists in e as [x [i e]]. apply not_true_iff_false in h. apply h.
  apply existsb_exists. exists x. split; [exact (proj1 r_vars t x i)|exact e].
Qed.
Lemma r_ty_mentions j A : ty_mentions j A = false -> ty_mentions j (mT A) = false.
Proof.
  unfold ty_mentions. intros h. apply not_true_iff_false. intros e. apply existsb_exists in e as [x [i e]]. apply not_true_iff_false in h. apply h.
  apply existsb_exists. exists x. split; [exact (r_ty_vars A x i)|exact e].
Qed.
(* The nested signatures and their open parameters are kept, at every level *)
Lemma r_himg f i E' s : nested_sig st same mm f (sub_len s) E' = true -> nested_sig st same mm f (sub_len s) (mC E') = true -> sort_entry (sub_len s) E' i = true ->
  exists s', mt (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (mC E') [] d_nil) s' /\
    sub_list s' = map mt (sub_list s).
Proof. intros n _ se. exists (mS s). split; [exact (open_image f i E' s n se)|apply r_sub_list]. Qed.
Lemma r_nested_sig f q' E' : nested_sig st same mm f q' E' = true -> nested_sig st same mm f q' (mC E') = true.
Proof.
  exact (g_nested_sig st same mm same_sound same_refl mt mT mC (r_levels 0) (fun k => eq_refl) (proj1 r_vars) r_ty_vars r_lookup (map_len m) r_cshape_of
    r_list_args (fun q E i h => r_sort_at q E i h) r_himg f q' E').
Qed.
Lemma r_param_open f q' E' j : param_open st same mm f q' E' j = true -> param_open st same mm f q' (mC E') j = true.
Proof.
  exact (g_param_open_top st same mm same_sound same_refl mt mT mC (r_levels 0) (fun k => eq_refl) (proj1 r_vars) r_ty_vars r_lookup (map_len m) r_cshape_of
    r_list_args (fun q E i h => r_sort_at q E i h) r_himg f q' E' j).
Qed.
Lemma r_gf f i E' s : nested_sig st same mm f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  exists s', mt (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (mC E') [] d_nil) s' /\
    sub_list s' = map mt (sub_list s).
Proof. intros ns se. exists (mS s). split; [exact (open_image f i E' s ns se)|apply r_sub_list]. Qed.
Lemma r_open_head leaf fixed leaf' fixed' t : open_head st same mm leaf fixed t = true ->
  (forall a, fixed a = true -> fixed' (mt a) = true) ->
  (forall a, In a (match t with former _ _ r => sub_list r | _ => [] end) -> leaf a = true -> leaf' (mt a) = true) ->
  open_head st same mm leaf' fixed' (mt t) = true.
Proof. exact (g_open_head st same mm same_sound same_refl mt mC r_gf r_nested_sig r_param_open (fun q E i h => r_sort_at q E i h) (map_len m) leaf fixed leaf' fixed' t). Qed.
Lemma r_oleaf leaf fixed leaf' fixed' : (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' (mt a) = true) ->
  forall t, oleaf st same mm leaf fixed t = true -> oleaf st same mm leaf' fixed' (mt t) = true.
Proof. exact (g_oleaf st same mm same_sound same_refl mt mC (fun k => eq_refl) r_gf r_nested_sig r_param_open (fun q E i h => r_sort_at q E i h) (map_len m) leaf fixed leaf' fixed'). Qed.
Lemma r_oleaf_vars leaf fixed (apart : forall a k, fixed a = true -> In k (tm_vars a) -> leaf (var k) = false) t :
  oleaf st same mm leaf fixed t = true -> forall k, In k (tm_vars t) -> leaf (var k) = true -> In k (tm_vars (mt t)).
Proof. exact (g_oleaf_vars st same mm same_sound mt mC (fun k => eq_refl) r_gf leaf fixed apart t). Qed.
Lemma uses_not_in q a k : negb (uses_from q a) = true -> In k (tm_vars a) -> k < q.
Proof.
  intros fa ka. apply negb_true_iff in fa. rewrite (proj1 (proj2 (uses_vars q))) in fa. apply Nat.leb_gt. destruct (Nat.leb q k) eqn:e; [|reflexivity].
  assert (existsb (Nat.leb q) (tm_vars a) = true) as e' by (apply existsb_exists; now exists k). rewrite e' in fa. discriminate.
Qed.
Lemma carrier_apart q E a k : negb (uses_from q a) = true -> In k (tm_vars a) -> carrier_leaf q E (var k) = false.
Proof.
  intros fa ka. pose proof (uses_not_in q a k fa ka). cbn [carrier_leaf]. unfold sort_at. now rewrite (proj2 (Nat.leb_gt q k) ltac:(lia)).
Qed.
Lemma r_open_leaf q E a : open_leaf st same mm q E a = true -> open_leaf st same mm q (mC E) (mt a) = true.
Proof.
  apply r_oleaf; [intros k; cbn [carrier_leaf]; apply r_sort_at|].
  intros a0 fa. cbv beta in fa |- *. apply negb_true_iff in fa. apply negb_true_iff. now apply r_uses.
Qed.
Lemma r_open_uses q E t : open_head st same mm (open_leaf st same mm q E) (fun a => negb (uses_from q a)) t = true -> uses_from q t = true ->
  uses_from q (mt t) = true.
Proof.
  intros oh u. assert (ol : oleaf st same mm (carrier_leaf q E) (fun a => negb (uses_from q a)) t = true).
  { destruct t as [|D0 A r|h ix r]; try discriminate. rewrite oleaf_former. exact oh. }
  rewrite (proj1 (proj2 (uses_vars q))) in u |- *. apply existsb_exists in u as [k [ik qk]].
  assert (hv : forall j, carrier_leaf q E (var j) = true -> j < q \/ carrier_leaf q E (var j) = true) by (intros j l; now right).
  assert (hf : forall a j, negb (uses_from q a) = true -> In j (tm_vars a) -> j < q \/ carrier_leaf q E (var j) = true)
    by (intros a j fa ja; left; exact (uses_not_in q a j fa ja)).
  destruct (oleaf_vars st same mm _ _ (fun k => k < q \/ carrier_leaf q E (var k) = true) hv hf t ol k ik) as [l|ck]; [apply Nat.leb_le in qk; lia|].
  apply existsb_exists. exists k. split; [|exact qk]. exact (r_oleaf_vars _ _ (carrier_apart q E) t ol k ik ck).
Qed.
Hypothesis fixed_base_pullback_image : forall q E t,
  PullbackShape.fixed_base_pullback st same q E t = true ->
  PullbackShape.fixed_base_pullback st same q (mC E) (mt t) = true /\
  (uses_from q t = true -> uses_from q (mt t) = true).

Lemma r_classify q E t p : classify st same mm q E t = Some p -> classify st same mm q (mC E) (mt t) = Some p.
Proof.
  destruct p as [k|k d| |].
  - intros c. destruct (classify_sort st same mm _ _ _ _ c) as [-> so]. change (mt (var k)) with (@var K k). cbn [classify].
    now rewrite (r_sort_at q E k so).
  - intros c. destruct (classify_ext st same mm same_sound q E t k d c) as (dir & N & P & n & -> & uN & uP & un & so & kd & qd & lk).
    rewrite ext_image. change (mt (var k)) with (@var K k). change (mt (var d)) with (@var K d).
    apply classify_ext_intro; try apply r_uses; try assumption; [now apply r_sort_at|].
    rewrite r_lookup, lk. cbn [option_map]. now rewrite r_arr0.
  - intros c. destruct t as [j|D A r|f ix r].
    + cbn [classify] in c |- *. change (mt (var j)) with (@var K j). cbn [classify]. destruct (sort_at q E j) eqn:so; [discriminate|].
      destruct (Nat.ltb j q) eqn:lt; [|discriminate]. apply Nat.ltb_lt in lt.
      assert (sort_at q (mC E) j = false) as -> by (unfold sort_at; now rewrite (proj2 (Nat.leb_gt q j) lt)).
      destruct (Nat.ltb_spec j q); [reflexivity|lia].
    + apply classify_c, r_uses. cbn [classify] in c. destruct (uses_from q (coh D A r)) eqn:u; [|reflexivity]. cbn in c. discriminate.
    + apply classify_c, r_uses. unfold classify in c. destruct (uses_from q (former f ix r)) eqn:u; [|reflexivity].
      cbn [negb] in c. destruct (open_source _ _ _ _ _ _); [discriminate|].
      destruct (ext_args st same (former f ix r)) as [[[[[? ?] ?] [| |]] [| |]]|]; try discriminate. destruct (_ && _); discriminate.
  - intros c. destruct (classify_open st same mm _ _ _ c) as [u source].
    apply orb_true_iff in source as [oh|pullback].
    + pose proof (r_open_uses _ _ _ oh u) as u'.
      assert (oh' := r_open_head _ _ (open_leaf st same mm q (mC E)) (fun a => negb (uses_from q a)) _ oh
        ltac:(intros a fa; cbv beta in fa |- *; apply negb_true_iff in fa; apply negb_true_iff; now apply r_uses) ltac:(intros a _; apply r_open_leaf)).
      apply classify_open_intro; [exact u'|]. unfold open_source. now rewrite oh'.
    + destruct (fixed_base_pullback_image _ _ _ pullback) as [mapped used].
      apply classify_open_intro; [now apply used|]. unfold open_source. now rewrite mapped, orb_true_r.
Qed.

(* List sources ⟪T₁ … Tₙ⟫ *)
Lemma r_all_parts q E ts ps : all_parts st same mm q E ts = Some ps -> all_parts st same mm q (mC E) (map mt ts) = Some ps.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h; [exact h|]. cbn [all_parts map] in h |- *.
  destruct (classify st same mm q E t) as [p|] eqn:c; [|discriminate]. rewrite (r_classify _ _ _ _ c).
  destruct p; try discriminate; (destruct (all_parts st same mm q E ts) as [ps'|] eqn:a; [|discriminate]); injection h as <-; now rewrite (IH _ eq_refl).
Qed.
Lemma r_list_parts q E t ps : list_parts st same mm q E t = Some ps -> list_parts st same mm q (mC E) (mt t) = Some ps.
Proof.
  unfold list_parts. destruct (list_args same mm t) as [ts|] eqn:la; [|discriminate]. intros h. rewrite (r_list_args _ _ la). now apply r_all_parts.
Qed.
(* A list that uses the carriers is not classified (no comma object is a list), and its image
   still uses them, since the entries that use them are carriers, which the map keeps *)
Lemma const_uses q E t : classify st same mm q E t = Some p_const -> uses_from q t = false.
Proof. exact (classify_const_uses st same mm q E t). Qed.
Lemma parts_uses q E ts ps t : all_parts st same mm q E ts = Some ps -> In t ts -> uses_from q t = true -> uses_from q (mt t) = true.
Proof.
  revert ps. induction ts as [|t' ts IH]; intros ps h i u; [destruct i|]. cbn [all_parts] in h.
  destruct (classify st same mm q E t') as [p|] eqn:c; [|discriminate]. destruct (all_parts st same mm q E ts) eqn:a; [|destruct p; discriminate].
  destruct i as [<-|i]; [|destruct p; try discriminate; exact (IH _ eq_refl i u)].
  destruct p as [k|k d| |]; try discriminate.
  - destruct (classify_sort st same mm _ _ _ _ c) as [-> _]. exact u.
  - rewrite (const_uses _ _ _ c) in u; discriminate.
  - exact (proj1 (classify_open st same mm _ _ _ (r_classify _ _ _ _ c))).
Qed.
Lemma r_classify_none q E t ps : list_parts st same mm q E t = Some ps -> classify st same mm q E t = None -> classify st same mm q (mC E) (mt t) = None.
Proof.
  unfold list_parts. destruct (list_args same mm t) as [ts|] eqn:la; [|discriminate]. intros ap c.
  destruct t as [|D A s|hd ix s]; try discriminate. destruct ix; try discriminate. unfold list_args in la.
  destruct (Nat.leb 2 (sub_len s)) eqn:l; [|discriminate]. destruct (same hd _) eqn:e; [|discriminate]. apply same_sound in e as ->. apply Nat.leb_le in l.
  injection la as <-. rewrite (list_image (sub_len s - 2) s ltac:(lia)). unfold classify in c |- *.
  destruct (uses_from q (former _ d_nil s)) eqn:u; [|discriminate]. cbn [uses_from] in u |- *. rewrite sub_uses_list in u |- *.
  apply existsb_exists in u as [x [ix ux]]. pose proof (parts_uses _ _ _ _ _ ap ix ux) as ux'.
  assert (existsb (uses_from q) (sub_list (mS s)) = true) as ->; [|reflexivity].
  apply existsb_exists. exists (mt x). split; [|exact ux']. rewrite r_sub_list. now apply in_map.
Qed.

Lemma r_prod_sig : mC (prod_sig (K := K)) = prod_sig.
Proof. unfold prod_sig. cbn. unfold directed. rewrite rev0. reflexivity. Qed.
Lemma r_prod_source q E t : classify st same mm q E t = Some p_open -> prod_source st same q E t = true -> prod_source st same q (mC E) (mt t) = true.
Proof.
  intros c ps. pose proof (classify_prod_open st same mm same_sound _ _ _ c ps) as oh.
  destruct (open_head_elim st same mm same_sound _ _ _ oh) as (f & i & E' & s & -> & ns & se & oa).
  rewrite (open_image f i E' s ns se). cbn [prod_source] in ps |- *. rewrite !andb_true_iff in ps |- *. destruct ps as [[[hs es] n1] fl].
  apply (proj1 (proj2 (proj2 (eqb_sound K same same_sound)))) in es as ->. rewrite r_prod_sig.
  assert (each : forall a, In a (sub_list s) -> carrier_leaf q (mC E) (mt a) = carrier_leaf q E a /\
    (carrier_leaf q (mC E) (mt a) || negb (uses_from q (mt a))) = true).
  { intros a ia. rewrite forallb_forall in fl. specialize (fl a ia). apply orb_true_iff in fl as [la|fa].
    - destruct a as [k| |]; try discriminate. cbn [carrier_leaf] in la |- *. change (mt (var k)) with (@var K k). cbn [carrier_leaf]. now rewrite la, (r_sort_at _ _ _ la).
    - apply negb_true_iff in fa. rewrite !carrier_leaf_fixed by (exact fa || now apply r_uses). cbn [orb].
      split; [reflexivity|]. apply negb_true_iff. now apply r_uses. }
  split; [split; [split; [exact hs|apply (proj1 (proj2 (proj2 (eqb_refl K same same_refl))))]|]|].
  - rewrite r_sub_list, (filter_leaf_map q E (mC E)); [exact n1|]. intros a ia. exact (proj1 (each a ia)).
  - rewrite r_sub_list, forallb_forall. intros b ib. apply in_map_iff in ib as (a & <- & ia). exact (proj2 (each a ia)).
Qed.
(* The checks read only the ends Sr, Tg of the shape, which D maps as terms *)
Lemma r_ends_ok first q E Sr Tg : ends_ok st same mm first q E Sr Tg = true -> ends_ok st same mm first q (mC E) (mt Sr) (mt Tg) = true.
Proof.
  unfold ends_ok. destruct (classify st same mm q E Sr) as [p1|] eqn:c1; [|discriminate].
  destruct (classify st same mm q E Tg) as [p2|] eqn:c2; [|destruct p1; discriminate]. rewrite (r_classify _ _ _ _ c1), (r_classify _ _ _ _ c2).
  destruct p2; try discriminate; destruct first, p1; auto; cbn [negb andb]; intros h; now apply r_prod_source.
Qed.
Lemma r_op_ends_ok first q E Sr Tg : op_ends_ok st same mm first q E Sr Tg = true -> op_ends_ok st same mm first q (mC E) (mt Sr) (mt Tg) = true.
Proof.
  unfold op_ends_ok. destruct (classify st same mm q E Sr) as [p1|] eqn:c1.
  - rewrite (r_classify _ _ _ _ c1). apply r_ends_ok.
  - destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|discriminate]. rewrite (r_classify_none _ _ _ _ lp c1), (r_list_parts _ _ _ _ lp).
    destruct (classify st same mm q E Tg) as [p2|] eqn:c2; [|discriminate]. now rewrite (r_classify _ _ _ _ c2).
Qed.
Lemma r_covariant_ends ext q E Sr Tg : covariant_ends st same mm ext q E Sr Tg = true -> covariant_ends st same mm ext q (mC E) (mt Sr) (mt Tg) = true.
Proof.
  unfold covariant_ends. destruct (classify st same mm q E Sr) eqn:c1; [|destruct (classify st same mm q E Tg) as [[]|]; discriminate].
  destruct (classify st same mm q E Tg) eqn:c2; [now rewrite (r_classify _ _ _ _ c1), (r_classify _ _ _ _ c2)|destruct p; discriminate].
Qed.
Lemma r_op_covariant_ends ext q E Sr Tg : op_covariant_ends st same mm ext q E Sr Tg = true -> op_covariant_ends st same mm ext q (mC E) (mt Sr) (mt Tg) = true.
Proof.
  unfold op_covariant_ends. destruct (classify st same mm q E Sr) as [p1|] eqn:c1.
  - rewrite (r_classify _ _ _ _ c1). apply r_covariant_ends.
  - destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|discriminate]. rewrite (r_classify_none _ _ _ _ lp c1), (r_list_parts _ _ _ _ lp).
    destruct (classify st same mm q E Tg) as [p2|] eqn:c2; [|discriminate]. now rewrite (r_classify _ _ _ _ c2).
Qed.
Lemma r_all_eqv i ds : all_eqv (r_levels i ds) = all_eqv ds.
Proof.
  assert (g : forall l : list (bool * Tm K * Tm K), all_eqv l = forallb negb (map (fun '(d, _, _) => d) l))
    by (intros l; unfold all_eqv; induction l as [|[[d u] v] l IH]; [reflexivity|]; cbn [map forallb]; now rewrite IH).
  now rewrite !g, r_levels_dirs.
Qed.
Lemma r_cell_source_ok q E ds Sr : cell_source_ok st same mm q E ds Sr = true -> cell_source_ok st same mm q (mC E) (r_levels 0 ds) (mt Sr) = true.
Proof.
  unfold cell_source_ok. destruct (classify st same mm q E Sr) as [p1|] eqn:c1; [now rewrite (r_classify _ _ _ _ c1)|].
  intros a. destruct (classify st same mm q (mC E) (mt Sr)); [reflexivity|]. now rewrite r_all_eqv.
Qed.
Lemma r_entry_ok first q E A : Structures.entry_ok st same mm first q E A = true -> Structures.entry_ok st same mm first q (mC E) (mT A) = true.
Proof.
  unfold Structures.entry_ok. destruct (cshape_of A) as [sh|] eqn:e; [|discriminate]. rewrite (r_cshape_of _ _ e).
  destruct sh as [|Sr Tg|ds Sr Tg]; cbn [r_cshape]; [reflexivity|apply r_op_ends_ok|].
  rewrite !andb_true_iff. intros [h1 h2]. split; [now apply r_cell_source_ok|now apply r_op_ends_ok].
Qed.
Theorem r_signature first q E : signature st same mm first q E = true -> signature st same mm first q (mC E) = true.
Proof.
  unfold signature. rewrite map_len, !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). rewrite r_lookup. destruct (lookup E j); [|discriminate]. now apply r_entry_ok.
Qed.
Lemma r_covariant_entry q E A : covariant_entry st same mm true q E A = true -> covariant_entry st same mm true q (mC E) (mT A) = true.
Proof.
  unfold covariant_entry. destruct (cshape_of A) as [sh|] eqn:e; [|discriminate]. rewrite (r_cshape_of _ _ e).
  destruct sh as [|Sr Tg|ds Sr Tg]; cbn [r_cshape]; [reflexivity|apply r_op_covariant_ends|].
  rewrite !andb_true_iff. intros [h1 h2]. split; [now apply r_cell_source_ok|now apply r_op_covariant_ends].
Qed.
Theorem r_any_signature q E : any_signature st same mm true q E = true -> any_signature st same mm true q (mC E) = true.
Proof.
  unfold any_signature. rewrite map_len, !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). rewrite r_lookup. destruct (lookup E j); [|discriminate]. now apply r_covariant_entry.
Qed.

(* The rows (form), (gen) and (lift) at an index with no base *)
Context (cell : coh_name -> K).
(* Only (form) and (gen), and only at indexes with no base, are read *)
Hypothesis st_image : forall (b : st_name) ix0 E r, s_kind b = s_form \/ s_kind b = s_gen ->
  st_rows st cell same mm b (d_ctx E [] d_nil) = Some r ->
  tm_image m (st b) ix0 (d_ctx E [] d_nil) = Some (len (arity r), former (st b) (d_ctx E [] d_nil) (ids (len (arity r)))).
Local Notation rows := (st_rows st cell same mm).
Lemma r_st (b : st_name) E s r : s_kind b = s_form \/ s_kind b = s_gen -> rows b (map_data m (d_ctx E [] d_nil)) = Some r -> sub_len s = len (arity r) ->
  mt (former (st b) (d_ctx E [] d_nil) s) = former (st b) (map_data m (d_ctx E [] d_nil)) (mS s).
Proof.
  intros kd found length. set (ix := d_ctx E [] d_nil) in *. change (mt (former (st b) ix s)) with (put_tm (tm_image m (st b) ix (map_data m ix)) (mS s)).
  rewrite (st_image _ _ (mC E) _ kd found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m). now rewrite compose_ids.
Qed.
Lemma r_take n G : mC (Brep.take n G) = Brep.take n (mC G).
Proof. induction G as [|G IH A]; [reflexivity|]. change (mC (extend G A)) with (extend (mC G) (mT A)). cbn [Brep.take len]. rewrite map_len. destruct (Nat.leb (S (len G)) n); [reflexivity|exact IH]. Qed.
Lemma r_fold_sub (f g : nat -> Tm K) l s0 : (forall j, In j l -> mt (f j) = g j) ->
  mS (fold_left (fun s j => sub_extend s (f j)) l s0) = fold_left (fun s j => sub_extend s (g j)) l (mS s0).
Proof.
  revert s0. induction l as [|j l IH]; intros s0 fg; [reflexivity|]. cbn [fold_left]. rewrite IH by (intros; apply fg; now right).
  change (mS (sub_extend s0 (f j))) with (sub_extend (mS s0) (mt (f j))). now rewrite (fg j (or_introl eq_refl)).
Qed.
Lemma sig_len first q E : signature st same mm first q E = true -> q <= len E.
Proof. unfold signature. rewrite andb_true_iff. intros [l _]. now apply Nat.leb_le. Qed.
Lemma sig_entry first q E j B : signature st same mm first q E = true -> q <= j -> lookup E j = Some B -> exists sh, cshape_of B = Some sh.
Proof.
  unfold signature. rewrite andb_true_iff, forallb_forall. intros [l h] qj lk. assert (j < len E) as jl.
  { clear -lk. revert j lk. induction E as [|G IH A]; cbn; intros j lk; [discriminate|]. destruct (Nat.eqb_spec j (len G)); [lia|]. specialize (IH j lk). lia. }
  apply Nat.leb_le in l. assert (In j (seq q (len E - q))) as inj by (apply in_seq; lia). specialize (h j inj). rewrite lk in h. unfold Structures.entry_ok in h.
  destruct (cshape_of B); [now eexists|discriminate].
Qed.
Lemma r_not_star B sh : cshape_of B = Some sh -> (mT B = star <-> B = star).
Proof.
  intros e. split; [|now intros ->]. destruct B as [|B t u [|g]|B t u]; cbn [map_ty]; unfold directed, directed_gap, directed_eqv; intros h.
  - reflexivity.
  - destruct (reverse m (dim B)); discriminate.
  - destruct (reverse m (dim B)); discriminate.
  - destruct (reverse m (dim B)); discriminate.
Qed.
Section Plain.
Context (first : bool) (q : nat) (E : Ctx K).
Hypothesis sg : signature st same mm first q E = true.
Let ix := d_ctx E [] d_nil.
Lemma r_plain : structure_sig st cell same mm first q (map_data m ix) = Some (mC E).
Proof. change (map_data m ix) with (d_ctx (mC E) [] (@d_nil K)). cbn [structure_sig]. now rewrite (r_signature _ _ _ sg). Qed.
Lemma plain_sig : structure_sig st cell same mm first q ix = Some E.
Proof. unfold ix. cbn [structure_sig]. now rewrite sg. Qed.
Lemma r_op_entry k : op_entry q E k = true -> op_entry q (mC E) k = true.
Proof.
  unfold op_entry. rewrite !andb_true_iff. intros [qk h]. split; [exact qk|]. apply Nat.leb_le in qk.
  destruct (lookup E k) as [B|] eqn:l; [|discriminate]. rewrite (map_lookup m E k B l).
  destruct (sig_entry _ _ _ _ _ sg qk l) as [sh e]. destruct (mT B) eqn:mB; try reflexivity.
  apply (r_not_star _ _ e) in mB. now subst B.
Qed.
Lemma r_sort_entry k : sort_entry q E k = true -> sort_entry q (mC E) k = true.
Proof. exact (r_sort_at q E k). Qed.
Lemma r_form k s : sort_entry q E k = true -> sub_len s = q ->
  mt (at_head st s_form first q k ix s) = at_head st s_form first q k (map_data m ix) (mS s).
Proof.
  intros se l. unfold at_head. apply (r_st _ E _ (Structures.mk_row [is_ctx (mC E)] (Brep.take q (mC E)) star)); [now left|..].
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. fold ix. rewrite r_plain. now rewrite (r_sort_entry k se).
  - cbn [arity Structures.mk_row]. rewrite BrepNatural.take_len; [exact l|]. rewrite map_len. exact (sig_len _ _ _ sg).
Qed.
Lemma r_gen k s : op_entry q E k = true -> sub_len s = q ->
  mt (at_head st s_gen first q k ix s) = at_head st s_gen first q k (map_data m ix) (mS s).
Proof.
  intros oe l. destruct (lookup E k) as [B|] eqn:lk; [|unfold op_entry in oe; rewrite lk in oe; now rewrite andb_false_r in oe].
  unfold at_head. apply (r_st _ E _ (Structures.mk_row [is_ctx (mC E)] (Brep.take q (mC E)) (subst_ty (mT B) (gen_sub st first q (map_data m ix) (mC E))))); [now right|..].
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. fold ix. now rewrite r_plain, (map_lookup m E k B lk), (r_op_entry _ oe).
  - cbn [arity Structures.mk_row]. rewrite BrepNatural.take_len; [exact l|]. rewrite map_len. exact (sig_len _ _ _ sg).
Qed.
Lemma r_gen_sub : mS (gen_sub st first q ix E) = gen_sub st first q (map_data m ix) (mC E).
Proof.
  unfold gen_sub. rewrite map_len, (r_fold_sub _ (gen_term st first q (map_data m ix) (mC E))), map_ids; [reflexivity|].
  intros j inj. apply in_seq in inj. pose proof (sig_len _ _ _ sg).
  assert (exists B, lookup E j = Some B) as [B lk].
  { destruct (lookup E j) eqn:e; [now eexists|]. exfalso. assert (j < len E) as jl by lia. clear -e jl. revert j e jl. generalize E as G.
    induction G as [|G IH A]; cbn; intros j e jl; [lia|]. destruct (Nat.eqb_spec j (len G)); [discriminate|]. apply (IH j e). lia. }
  destruct (sig_entry first q E j B sg ltac:(lia) lk) as [sh e]. pose proof (r_not_star _ _ e) as iff.
  unfold gen_term. rewrite (map_lookup m E j B lk), lk.
  assert (sub_len (@ids K q) = q) as lq by apply ids_len.
  destruct B eqn:eB.
  1: rewrite (proj2 iff eq_refl), (r_form j (ids q)), map_ids; [reflexivity| |exact lq]; unfold sort_entry; rewrite lk; now rewrite (proj2 (Nat.leb_le q j) ltac:(lia)).
  all: destruct (mT _) eqn:mB; [discriminate (proj1 iff eq_refl)|..];
    (rewrite (r_gen j (ids q)), map_ids; [reflexivity| |exact lq]; unfold op_entry; rewrite lk; now rewrite (proj2 (Nat.leb_le q j) ltac:(lia))).
Qed.
(* D carries the rows (form), (gen) and (lift) at E to the same rows at D E *)
Theorem r_rows (b : st_name) r : s_kind b = s_form \/ s_kind b = s_gen \/ s_kind b = s_lift ->
  s_first b = first -> s_q b = q -> rows b ix = Some r -> rows b (map_data m ix) = Some (map_row m r).
Proof.
  intros kd ef eq_ found. unfold st_rows in *. rewrite ef, eq_ in *. rewrite plain_sig in found. rewrite r_plain.
  destruct kd as [k|[k|k]]; rewrite k in *.
  - destruct (sort_entry q E (s_i b)) eqn:se; [|discriminate]. injection found as <-.
    rewrite (r_sort_entry _ se). unfold map_row, Structures.mk_row. cbn. now rewrite r_take.
  - destruct (lookup E (s_i b)) as [B|] eqn:lk; [|discriminate]. destruct (op_entry q E (s_i b)) eqn:oe; [|discriminate].
    injection found as <-. rewrite (map_lookup m E _ B lk), (r_op_entry _ oe). unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise].
    rewrite r_take, map_subst. fold ix. now rewrite r_gen_sub.
  - destruct (sort_entry q E (s_i b)) eqn:se; [|discriminate]. injection found as <-.
    rewrite (r_sort_entry _ se). unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise]. f_equal. f_equal.
    pose proof (r_form (s_i b) (ids q) se (ids_len q)) as fm. rewrite map_ids in fm.
    destruct first; rewrite r_arr0, fm; reflexivity.
Qed.
End Plain.
End Reversing.

(* D of Core/DualCoh.v is such a map, whatever the images of the formers *)
Section D.
Context {K : Type} (tms : K -> Data K -> Data K -> option (nat * Tm K)).
Context (same : K -> K -> bool) (same_sound : forall a b, same a b = true -> a = b) (same_refl : forall a, same a a = true).
Local Notation D := (dual_map tms).
Lemma lookup_vars (r : Sub K) i : i < sub_len r -> incl (tm_vars (sub_lookup r i)) (sub_vars r).
Proof.
  induction r as [|r IH t]; cbn [sub_len sub_lookup sub_vars]; [lia|]. intros below.
  destruct (Nat.eqb_spec i (sub_len r)); [apply incl_appr, incl_refl|apply incl_appl, IH; lia].
Qed.
Lemma reorder_vars q (r : Sub K) : incl (sub_vars (reorder q r)) (sub_vars r).
Proof.
  unfold reorder. enough (forall n, n <= sub_len r -> incl (sub_vars (reorder_upto q r n)) (sub_vars r)) by now apply H.
  induction n as [|n IH]; intros le; cbn [reorder_upto sub_vars]; [apply incl_nil_l|]. apply incl_app; [apply IH; lia|].
  destruct (Nat.ltb_spec (q n) (sub_len r)); apply lookup_vars; lia.
Qed.
Lemma D_rev0 : reverse D 0 = false. Proof. reflexivity. Qed.
Lemma D_coh_vars D0 A0 D1 A s : incl (tm_vars (coh_image D D0 A0 D1 A s)) (sub_vars s).
Proof. cbn [coh_image dual_map coh_dual tm_vars]. apply reorder_vars. Qed.
(* D sends N ↓ X to X ↓ N: the signature of the one to that of the other *)
Lemma ext_sig_dual dir : map_ctx D (ext_sig (K := K) dir) = ext_sig (negb dir).
Proof. destruct dir; vm_compute; reflexivity. Qed.
Section Images.
Context (st : st_name -> K) (cell : coh_name -> K) (mm : Multimap.mm_name -> K).
Hypothesis st_image : forall (b : st_name) ix0 E r, s_kind b = s_form \/ s_kind b = s_gen ->
  st_rows st cell same mm b (d_ctx E [] d_nil) = Some r ->
  tms (st b) ix0 (d_ctx E [] d_nil) = Some (len (arity r), former (st b) (d_ctx E [] d_nil) (ids (len (arity r)))).
(* the former of N ↓ X has a row, with five arguments *)
Lemma ext_row dir : exists r, st_rows st cell same mm (mk_st s_form false 5 5) (d_ctx (ext_sig dir) [] d_nil) = Some r /\ len (arity r) = 5.
Proof. destruct dir; eexists; split; [vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|reflexivity]. Qed.
Lemma D_ext_image dir N P n X x : map_tm D (ext_head st dir N P n X x) =
  ext_head st (if reverse D 1 then negb dir else dir) (map_tm D N) (map_tm D P) (map_tm D n) (map_tm D X) (map_tm D x).
Proof.
  cbn [reverse dual_map negb Nat.eqb]. unfold ext_head.
  change (map_tm D (former (st (mk_st s_form false 5 5)) (d_ctx (ext_sig dir) [] d_nil) ?s))
    with (put_tm (tms (st (mk_st s_form false 5 5)) (d_ctx (ext_sig dir) [] d_nil) (map_data D (d_ctx (ext_sig dir) [] d_nil))) (map_sub D s)).
  change (map_data D (d_ctx (ext_sig dir) [] d_nil)) with (d_ctx (map_ctx D (ext_sig dir)) [] (@d_nil K)). rewrite ext_sig_dual.
  destruct (ext_row (negb dir)) as [r [found l5]]. rewrite (st_image (mk_st s_form false 5 5) _ _ r (or_introl eq_refl) found), l5.
  unfold put_tm. cbn [map_sub sub_len Nat.eqb tm_in sub_in ids Nat.ltb Nat.leb andb]. cbn [subst_tm].
  change (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty (map_tm D N)) (map_tm D P)) (map_tm D n)) (map_tm D X)) (map_tm D x))
    with (map_sub D (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty N) P) n) X) x)).
  cbn [compose subst_tm sub_lookup sub_len Nat.eqb]. reflexivity.
Qed.
Lemma pullback_signature_dual dir :
  map_ctx D (PullbackShape.pullback_signature_at (K := K) dir) =
  PullbackShape.pullback_signature_at (negb dir).
Proof. destruct dir; reflexivity. Qed.

Lemma D_pullback_image dir (A P f B g : Tm K) :
  map_tm D (PullbackShape.pullback_term st (PullbackShape.span_at dir A P f B g)) =
  PullbackShape.pullback_term st
    (PullbackShape.span_at (negb dir) (map_tm D A) (map_tm D P) (map_tm D f)
      (map_tm D B) (map_tm D g)).
Proof.
  set (b := mk_st s_form false 5 5).
  set (Sg := PullbackShape.pullback_signature_at (K := K) dir).
  set (Sg' := PullbackShape.pullback_signature_at (K := K) (negb dir)).
  assert (found : st_rows st cell same mm b (sig_ix Sg') =
    Some (mk_row [is_ctx Sg'] (Brep.take 5 Sg') star)) by (destruct dir; reflexivity).
  change (put_tm (tms (st b) (sig_ix Sg) (sig_ix (map_ctx D Sg)))
      (map_sub D (subs [A; P; f; B; g])) =
    former (st b) (sig_ix Sg') (subs [map_tm D A; map_tm D P; map_tm D f;
      map_tm D B; map_tm D g])).
  unfold Sg at 2. rewrite pullback_signature_dual. fold Sg'.
  rewrite (st_image b _ _ _ (or_introl eq_refl) found).
  destruct dir; reflexivity.
Qed.

Lemma D_fixed_base_pullback q E t :
  PullbackShape.fixed_base_pullback st same q E t = true ->
  PullbackShape.fixed_base_pullback st same q (map_ctx D E) (map_tm D t) = true /\
  (uses_from q t = true -> uses_from q (map_tm D t) = true).
Proof.
  exact (r_fixed_base_pullback D st same same_sound same_refl D_rev0 D_coh_vars
    negb D_pullback_image q E t).
Qed.
(* the list formers ⟪…⟫ go to themselves, when their images are the formers *)
Hypothesis mm_list_image : forall n ix0, tms (mm (Multimap.mm_list n)) ix0 d_nil =
  Some (S (S n), former (mm (Multimap.mm_list n)) d_nil (ids (S (S n)))).
Lemma D_list_image n s : sub_len s = S (S n) ->
  map_tm D (former (mm (Multimap.mm_list n)) d_nil s) = former (mm (Multimap.mm_list n)) d_nil (map_sub D s).
Proof.
  intros length. change (map_tm D (former (mm (Multimap.mm_list n)) d_nil s)) with (put_tm (tms (mm (Multimap.mm_list n)) d_nil d_nil) (map_sub D s)).
  rewrite mm_list_image. cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len D). now rewrite compose_ids.
Qed.
(* the former of a nested signature goes to the former at the dual index: first when its
   dual is a signature, then (by the levels) always *)
Lemma D_open_image_sig f i E' s : signature st same mm f (sub_len s) (map_ctx D E') = true -> sub_len s <= len E' -> sort_entry (sub_len s) E' i = true ->
  map_tm D (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) =
  former (st (mk_st s_form f (sub_len s) i)) (d_ctx (map_ctx D E') [] d_nil) (map_sub D s).
Proof.
  intros sg ql se. set (b := mk_st s_form f (sub_len s) i).
  assert (found : st_rows st cell same mm b (d_ctx (map_ctx D E') [] d_nil) = Some (mk_row [is_ctx (map_ctx D E')] (Brep.take (sub_len s) (map_ctx D E')) star)).
  { cbn [st_rows b s_kind s_first s_q s_i structure_sig]. rewrite sg.
    assert (se' : sort_entry (sub_len s) (map_ctx D E') i = true) by exact (r_sort_at D _ _ _ se). now rewrite se'. }
  change (map_tm D (former (st b) (d_ctx E' [] d_nil) s)) with (put_tm (tms (st b) (d_ctx E' [] d_nil) (d_ctx (map_ctx D E') [] d_nil)) (map_sub D s)).
  rewrite (st_image b _ _ _ (or_introl eq_refl) found). cbn [put_tm arity mk_row].
  assert (l : len (Brep.take (sub_len s) (map_ctx D E')) = sub_len s) by (apply BrepNatural.take_len; rewrite map_len; exact ql).
  rewrite l, map_sub_len, Nat.eqb_refl. cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm].
  rewrite <- (map_sub_len D s). now rewrite compose_ids.
Qed.
Lemma D_himg f i E' s : nested_sig st same mm f (sub_len s) E' = true -> nested_sig st same mm f (sub_len s) (map_ctx D E') = true -> sort_entry (sub_len s) E' i = true ->
  exists s', map_tm D (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (map_ctx D E') [] d_nil) s' /\
    sub_list s' = map (map_tm D) (sub_list s).
Proof.
  intros n n' se. exists (map_sub D s). split; [|apply r_sub_list].
  exact (D_open_image_sig f i E' s (nested_signature st same mm _ _ _ n') (nested_sig_len st same mm _ _ _ n) se).
Qed.
Lemma D_nested_sig f q E : nested_sig st same mm f q E = true -> nested_sig st same mm f q (map_ctx D E) = true.
Proof.
  exact (g_nested_sig st same mm same_sound same_refl (map_tm D) (map_ty D) (map_ctx D) (r_levels D 0) (fun k => eq_refl) (proj1 (r_vars D D_coh_vars))
    (r_ty_vars D D_coh_vars) (r_lookup D) (map_len D) (r_cshape_of D D_rev0) (r_list_args D same mm same_sound same_refl D_list_image)
    (fun q E i h => r_sort_at D q E i h) D_himg f q E).
Qed.
Lemma D_open_image f i E' s : nested_sig st same mm f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  map_tm D (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) =
  former (st (mk_st s_form f (sub_len s) i)) (d_ctx (map_ctx D E') [] d_nil) (map_sub D s).
Proof. intros n se. exact (D_open_image_sig f i E' s (nested_signature st same mm _ _ _ (D_nested_sig _ _ _ n)) (nested_sig_len st same mm _ _ _ n) se). Qed.
(* D carries (form), (gen) and (lift) at a signature E to the same rows at D E,
   when it sends the structure formers to the formers at the dual index, for any sound and
   reflexive test of heads: the kernel's [same_head] included, and so extended carriers *)
Theorem dual_rows first q E (b : st_name) r : signature st same mm first q E = true ->
  s_kind b = s_form \/ s_kind b = s_gen \/ s_kind b = s_lift -> s_first b = first -> s_q b = q ->
  st_rows st cell same mm b (d_ctx E [] d_nil) = Some r ->
  st_rows st cell same mm b (map_data D (d_ctx E [] d_nil)) = Some (map_row D r).
Proof. intros sg. exact (r_rows D st same mm same_sound same_refl D_rev0 D_ext_image D_coh_vars D_open_image D_list_image D_fixed_base_pullback cell st_image first q E sg b r). Qed.
End Images.
End D.

(* For the kernel's rows *)
Section KernelRows.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Context (tms : head N -> Data (head N) -> Data (head N) -> option (nat * Tm (head N))).
Hypothesis st_image : forall (b : st_name) ix0 E r, s_kind b = s_form \/ s_kind b = s_gen ->
  st_rows structure rule (same_head eq_name) Kernel.multimap b (d_ctx E [] d_nil) = Some r ->
  tms (structure b) ix0 (d_ctx E [] d_nil) = Some (len (arity r), former (structure b) (d_ctx E [] d_nil) (ids (len (arity r)))).
Hypothesis mm_list_image : forall n ix0, tms (Kernel.multimap (Multimap.mm_list n)) ix0 d_nil =
  Some (S (S n), former (Kernel.multimap (Multimap.mm_list n)) d_nil (ids (S (S n)))).
(* at an index with no base the kernel's rows are these *)
Lemma kernel_rows_plain b E : kernel_rows eq_name (structure b) (d_ctx E [] d_nil) = st_rows structure rule (same_head eq_name) Kernel.multimap b (d_ctx E [] d_nil).
Proof. reflexivity. Qed.
Theorem kernel_dual_rows first q E (b : st_name) r : signature structure (same_head eq_name) Kernel.multimap first q E = true ->
  s_kind b = s_form \/ s_kind b = s_gen \/ s_kind b = s_lift -> s_first b = first -> s_q b = q ->
  st_rows structure rule (same_head eq_name) Kernel.multimap b (d_ctx E [] d_nil) = Some r ->
  st_rows structure rule (same_head eq_name) Kernel.multimap b (map_data (dual_map tms) (d_ctx E [] d_nil)) = Some (map_row (dual_map tms) r).
Proof. exact (dual_rows tms (same_head eq_name) (same_head_sound eq_name eq_sound) (same_head_refl eq_name eq_refl_) structure rule Kernel.multimap st_image mm_list_image first q E b r). Qed.
(* So the premise [others] of Core/ContractDuality.v holds at these rows, when the images of
   (form), (gen) and (lift) at an index with no base are the formers there, and those of the
   list formers are the list formers ([mm_list_image], above) *)
Hypothesis lift_image : forall (b : st_name) ix0 E r, s_kind b = s_lift ->
  st_rows structure rule (same_head eq_name) Kernel.multimap b (d_ctx E [] d_nil) = Some r ->
  tms (structure b) ix0 (d_ctx E [] d_nil) = Some (len (arity r), former (structure b) (d_ctx E [] d_nil) (ids (len (arity r)))).
Local Notation KT := (kernel eq_name eq_sound).
Local Notation D := (dual_map tms).
Lemma plain_signature b E r : s_kind b = s_form \/ s_kind b = s_gen \/ s_kind b = s_lift ->
  st_rows structure rule (same_head eq_name) Kernel.multimap b (d_ctx E [] d_nil) = Some r -> signature structure (same_head eq_name) Kernel.multimap (s_first b) (s_q b) E = true.
Proof.
  intros kd found. destruct b as [k f q i]; cbn [s_kind s_first s_q] in *. unfold st_rows in found. cbn [s_kind s_first s_q s_i] in found.
  destruct kd as [->|[->| ->]]; unfold structure_sig in found; destruct (signature structure (same_head eq_name) Kernel.multimap f q E); now try discriminate found.
Qed.
Theorem kernel_others_plain b E r : s_kind b = s_form \/ s_kind b = s_gen \/ s_kind b = s_lift ->
  term_rows (head N) KT (structure b) (d_ctx E [] d_nil) = Some r -> ok_all (head N) KT (map (map_premise D) (given r)) ->
  { t & (tms (structure b) (d_ctx E [] d_nil) (map_data D (d_ctx E [] d_nil)) = Some (len (arity r), t)) *
        ok_tm (head N) KT (map_ctx D (arity r)) t (map_ty D (result r)) }%type.
Proof.
  intros kd found all'. change (term_rows (head N) KT (structure b) (d_ctx E [] d_nil)) with (st_rows structure rule (same_head eq_name) Kernel.multimap b (d_ctx E [] d_nil)) in found.
  pose proof (plain_signature b E r kd found) as sg.
  pose proof (kernel_dual_rows (s_first b) (s_q b) E b r sg kd eq_refl eq_refl found) as dr.
  change (map_data D (d_ctx E [] d_nil)) with (d_ctx (map_ctx D E) [] (@d_nil (head N))) in dr |- *.
  exists (former (structure b) (d_ctx (map_ctx D E) [] d_nil) (ids (len (arity r)))). split.
  - assert (img : tms (structure b) (d_ctx E [] d_nil) (d_ctx (map_ctx D E) [] d_nil) =
      Some (len (arity (map_row D r)), former (structure b) (d_ctx (map_ctx D E) [] d_nil) (ids (len (arity (map_row D r)))))).
    { destruct kd as [k|[k|k]]; [apply st_image; auto|apply st_image; auto|apply lift_image; auto]. }
    rewrite img. cbn [arity map_row]. now rewrite map_len.
  - assert (given_is : given (map_row D r) = map (map_premise D) (given r)) by reflexivity.
    destruct (row_scope (head N) KT (map_row D r)) as [wc _]; [now rewrite given_is|].
    rewrite <- (proj1 (subst_ids (len (arity r))) (map_ty D (result r))).
    change (map_ty D (result r)) with (result (map_row D r)). change (map_ctx D (arity r)) with (arity (map_row D r)).
    apply (ok_former (head N) KT); [change (term_rows (head N) KT (structure b) (d_ctx (map_ctx D E) [] d_nil)) with (st_rows structure rule (same_head eq_name) Kernel.multimap b (d_ctx (map_ctx D E) [] d_nil)); exact dr|now rewrite given_is|].
    rewrite <- (map_len D (arity r)). change (map_ctx D (arity r)) with (arity (map_row D r)). now apply ids_into.
Qed.
End KernelRows.
