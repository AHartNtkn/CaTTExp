(* Unfolding definitions carries the kernel's structure rows (Core/StructuresGrpd.v)
   to the rows of the unfolded index: the premise [structures] of [kernel_natural]
   (Core/Kernel.v), S128. With [shape_natural] (Core/ShapeNatural.v) this makes
   the whole kernel natural ([kernel_is_natural]), so definitions are conservative
   over it ([kernel_definitions_conservative], by Core/Registry.v).
   - At an index that displays no data (a frame of (nat) or (unit),
     d_ctx E [] (d_ctx G [] (d_sub g ..)), is none), the rows are those of Core/Structures.v and
     [st_natural] applies: [structure_natural_plain].
   - At an index with data, d_ctx E₀ [] (d_ctx D [] rest): the computed data are
     fixed by unfolding ([kfixed_all], [datum_fixed], at every grade), so the pairs that pass stay
     data and [data_ok] holds at the unfolded index ([map_data_ok]). No entry of D
     is a carrier or an operation from a variable ([data_entry]), so the entry x : X → P
     of an extended source N ↓ X is never in D, and the constructions of Core/Structures.v at an
     entry of E₀ are those over E₀ (section Prefix). Then (form), (gen), (lift)
     ([data_rows_fgl]), the lift cell ([data_rows_lcell]), (unit) and (unit-β) over any frame that [framed] accepts
     ([data_rows_unit]) at the unfolded index are the unfolded rows:
     [structure_natural_data].
   - [structures_natural]: both together, for every structure head. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.ContractDualSide Core.ContractDuality.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Maps Core.Definitions Core.Contract Core.ContractNatural Core.Brep Core.BrepNatural Core.LastEntries Core.Structures Core.CarrierData Core.StructuresGrpd Core.StructuresNatural Core.Registry Core.Kernel Core.ShapeNatural Core.ProductsNatural Core.Cells Core.CellsTyped Core.ContractInduction Core.ContractInverse Core.CarrierDataRows Core.MultimapNatural.
From CaTTExp Require Core.ConeListsNatural Core.PullbackShape.
Import ListNotations.

(* Over E = E₀ ++ D, where no entry of D is a carrier or an operation from a variable, the
   constructions of Core/Structures.v at an entry of E₀ are those over E₀. The second
   condition is for the extended sources N ↓ X: [classify] reads the entry x : X → P *)
Definition plain_entry {K : Type} (A : Ty K) : bool := match A with star => false | arr star (var _) _ => false | _ => true end.
Section Prefix.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (same : K -> K -> bool) (same_sound : forall a b, same a b = true -> a = b) (mm : Multimap.mm_name -> K) (E0 D : Ctx K).
Hypothesis no_carrier : forall j A, len E0 <= j -> lookup (app_ctx E0 D) j = Some A -> plain_entry A = true.
Local Notation E := (app_ctx E0 D).
Lemma lookup_none_above (G : Ctx K) j : len G <= j -> lookup G j = None.
Proof. induction G as [|G IH A]; cbn; [reflexivity|]. intros l. destruct (Nat.eqb_spec j (len G)); [lia|]. apply IH. lia. Qed.
Lemma sort_at_app q j : sort_at q E j = sort_at q E0 j.
Proof.
  unfold sort_at. destruct (Nat.ltb_spec j (len E0)) as [lt|ge]; [now rewrite lookup_app|].
  rewrite (lookup_none_above E0 j ge). destruct (lookup E j) as [A|] eqn:lk; [|reflexivity].
  destruct A; [discriminate (no_carrier j star ge lk)|reflexivity..].
Qed.
Lemma ext_lookup_app (k : nat) (P : Tm K) j : match lookup E j with Some (arr star (var k') P') => Nat.eqb k k' && eqb_tm K same P' P | _ => false end =
  match lookup E0 j with Some (arr star (var k') P') => Nat.eqb k k' && eqb_tm K same P' P | _ => false end.
Proof.
  destruct (Nat.ltb_spec j (len E0)) as [lt|ge]; [now rewrite lookup_app|].
  rewrite (lookup_none_above E0 j ge). destruct (lookup E j) as [A|] eqn:lk; [|reflexivity].
  pose proof (no_carrier j A ge lk) as pl. destruct A as [|B a b [|g]|B a b]; try reflexivity; destruct B; try reflexivity; destruct a; try reflexivity; discriminate pl.
Qed.
Lemma fixed_base_leg_app q A P f :
  PullbackShape.fixed_base_leg same q E A P f =
    PullbackShape.fixed_base_leg same q E0 A P f.
Proof.
  unfold PullbackShape.fixed_base_leg, PullbackShape.carrier_map_entry.
  destruct A as [k| |], f as [j| |]; try reflexivity.
  rewrite sort_at_app. f_equal. f_equal.
  destruct (Nat.ltb_spec j (len E0)) as [lt|ge]; [now rewrite lookup_app|].
  rewrite (lookup_none_above E0 j ge). destruct (lookup E j) as [T|] eqn:lk; [|reflexivity].
  destruct (eqb_ty K same T (arr star (var k) P)) eqn:matches; [|reflexivity].
  apply (proj1 (eqb_sound K same same_sound)) in matches as ->.
  discriminate (no_carrier j _ ge lk).
Qed.

Lemma fixed_base_pullback_app q t :
  uses_from q t = true ->
  PullbackShape.fixed_base_pullback st same q E t =
    PullbackShape.fixed_base_pullback st same q E0 t.
Proof.
  intros moving. unfold PullbackShape.fixed_base_pullback.
  destruct (PullbackShape.read_pullback st same t) as [[dir A P f B g]|] eqn:read;
    [|reflexivity].
  cbn [PullbackShape.left_object PullbackShape.base_object PullbackShape.left_map
    PullbackShape.right_object PullbackShape.right_map].
  rewrite !fixed_base_leg_app.
  destruct (negb (uses_from q P)) eqn:base,
    (PullbackShape.fixed_base_leg same q E0 A P f) eqn:l,
    (PullbackShape.fixed_base_leg same q E0 B P g) eqn:r;
    rewrite ?andb_false_r, ?andb_true_r; try reflexivity.
  apply negb_true_iff in base.
  apply (PullbackShape.read_pullback_sound st same same_sound) in read as ->.
  unfold PullbackShape.pullback_term, at_head in moving.
  cbn [uses_from sub_uses tm_in sub_in subs fold_left PullbackShape.left_object
    PullbackShape.base_object PullbackShape.left_map PullbackShape.right_object
    PullbackShape.right_map] in moving.
  assert (leg : forall X h, PullbackShape.fixed_base_leg same q E0 X P h = true ->
    (uses_from q X = false /\ uses_from q h = false) \/
    (q <= len E0 /\ tm_in (len E0) X = true /\ tm_in (len E0) h = true)).
  { intros X h good. unfold PullbackShape.fixed_base_leg in good.
    apply orb_true_iff in good as [fixed|varying].
    - left. now apply negb_true_iff, orb_false_iff in fixed.
    - right. destruct (PullbackShape.carrier_map_entry_sound same same_sound _ _ _ _ _ varying)
        as (k & d & -> & -> & carrier & earlier & found).
      pose proof (lookup_below _ _ _ found) as bound.
      unfold sort_at in carrier. apply andb_true_iff in carrier as [qk _].
      apply Nat.leb_le in qk. cbn [tm_in]. repeat split; try apply Nat.ltb_lt; lia. }
  pose proof (leg _ _ l) as left_scope.
  pose proof (leg _ _ r) as right_scope.
  assert (bound : q <= len E0).
  { destruct left_scope as [[uA uf]|[bound _]], right_scope as [[uB ug]|[bound' _]]; auto.
    now rewrite base, uA, uf, uB, ug in moving. }
  assert (fixed : forall x : Tm K, uses_from q x = false -> tm_in (len E0) x = true)
    by (intros x ux; apply (proj1 (proj2 (in_more _ _ bound))), not_uses_in, ux).
  assert (scopes : forall X h : Tm K,
    (uses_from q X = false /\ uses_from q h = false) \/
    (q <= len E0 /\ tm_in (len E0) X = true /\ tm_in (len E0) h = true) ->
    tm_in (len E0) X = true /\ tm_in (len E0) h = true).
  { intros X h [[ux uh]|[_ typed]]; [split; now apply fixed|exact typed]. }
  destruct (scopes _ _ left_scope) as [iA if0].
  destruct (scopes _ _ right_scope) as [iB ig].
  assert (scoped : tm_in (len E0) (PullbackShape.pullback_term st
    {| PullbackShape.reverse_comparison := dir; PullbackShape.left_object := A; PullbackShape.base_object := P;
       PullbackShape.left_map := f; PullbackShape.right_object := B;
       PullbackShape.right_map := g |}) = true).
  { cbn [PullbackShape.pullback_term at_head tm_in sub_in subs fold_left
      PullbackShape.left_object PullbackShape.base_object PullbackShape.left_map
      PullbackShape.right_object PullbackShape.right_map].
    now rewrite iA, if0, (fixed _ base), iB, ig. }
  rewrite scoped.
  apply (proj1 (proj2 (in_more (len E0) (len E) ltac:(rewrite len_app; lia))) _ scoped).
Qed.
Lemma classify_app q t : classify st same mm q E t = classify st same mm q E0 t.
Proof.
  destruct t; cbn [classify]; [now rewrite sort_at_app|..];
    (destruct (negb _); [reflexivity|]);
    (rewrite (open_head_ext st same mm (open_leaf st same mm q E) (open_leaf st same mm q E0)) by (intros a _; apply oleaf_ext; intros j _; cbn [carrier_leaf]; apply sort_at_app));
    (destruct (open_head _ _ _ _ _ _); [reflexivity|]);
    destruct (ext_args st same _) as [[[[[N P] n] [kk| |]] [dd| |]]|]; try reflexivity;
    now rewrite sort_at_app, ext_lookup_app.
Qed.
Lemma ext_below q t k d : classify st same mm q E0 t = Some (p_ext k d) -> d < len E0.
Proof. intros c. destruct (classify_ext st same mm same_sound _ _ _ _ _ c) as (? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & lk). exact (lookup_lt _ _ _ lk). Qed.
Lemma take_app e : e <= len E0 -> Brep.take e E = Brep.take e E0.
Proof.
  intros le. induction D as [|D' IH A]; [reflexivity|]. cbn [app_ctx Brep.take len]. rewrite len_app.
  destruct (Nat.leb_spec (S (len E0 + len D')) e); [lia|]. apply IH.
  intros j B lj lk. apply (no_carrier j B lj). cbn [app_ctx lookup]. rewrite len_app.
  destruct (Nat.eqb_spec j (len E0 + len D')); [|exact lk]. exfalso. subst j. rewrite (lookup_none_above (app_ctx E0 D') (len E0 + len D') ltac:(rewrite len_app; lia)) in lk. discriminate.
Qed.
Lemma fold_eq (f g : nat -> Tm K) l s0 : (forall j, In j l -> f j = g j) ->
  fold_left (fun s j => sub_extend s (f j)) l s0 = fold_left (fun s j => sub_extend s (g j)) l s0.
Proof. revert s0. induction l as [|j l IH]; intros s0 h; [reflexivity|]. cbn [fold_left]. rewrite (h j (or_introl eq_refl)). apply IH. intros; apply h; now right. Qed.
(* prefix_args over E₀ reads hm and hc below e only *)
Lemma prefix_args_app q e src tgt hm hc hm' hc' p : e <= len E0 -> (forall k, k < e -> hm k = hm' k /\ hc k = hc' k) ->
  prefix_args q E e src tgt hm hc p = prefix_args q E0 e src tgt hm' hc' p.
Proof.
  intros le hh. unfold prefix_args. f_equal. apply fold_eq. intros k ink. apply in_seq in ink. rewrite lookup_app by lia.
  destruct (hh k ltac:(lia)) as [-> ->]. reflexivity.
Qed.
Definition agree (f g : nat -> Tm K) := forall k, k < len E0 -> f k = g k.
Lemma shat_app q src tgt hm hc hm' hc' t : agree hm hm' -> agree hc hc' ->
  shat st same mm q E src tgt hm hc t = shat st same mm q E0 src tgt hm' hc' t.
Proof.
  intros am ac. unfold shat. rewrite classify_app. destruct (classify st same mm q E0 t) as [[k|k d| |]|] eqn:c; try reflexivity.
  - apply classify_sort in c as [_ so]. unfold sort_at in so. destruct (lookup E0 k) eqn:lk; [|now rewrite andb_false_r in so].
    now rewrite (am k (lookup_lt _ _ _ lk)).
  - pose proof (ext_below _ _ _ _ c) as dl. unfold ext_index. rewrite take_app by lia.
    rewrite (prefix_args_app q (S d) src tgt hm hc hm' hc') by (lia || (intros; split; [apply am|apply ac]; lia)). reflexivity.
  - destruct (classify_open st same mm _ _ _ c) as [u _].
    assert (tops : open_top q E t = open_top q E0 t) by reflexivity.
    assert (qe : q <= len E0).
    { rewrite (proj1 (proj2 (uses_vars q))) in u.
      apply existsb_exists in u as [k [ik qk]]. apply Nat.leb_le in qk.
      destruct (open_source_variables st same mm _ _ _ c k ik) as [l|so]; [lia|].
      pose proof (sort_at_len _ _ _ so). lia. }
    pose proof (open_source_top_le st same mm _ _ _ c qe) as je.
    pose proof (open_top_ge q E0 t) as qj.
    unfold open_action, open_index. rewrite tops, take_app by lia.
    rewrite (prefix_args_app q (open_top q E0 t) src tgt hm hc hm' hc'); [reflexivity|exact je|].
    intros k kj. split; [apply am|apply ac]; lia.
Qed.
Lemma all_parts_app q ts : all_parts st same mm q E ts = all_parts st same mm q E0 ts.
Proof. induction ts as [|t ts IH]; [reflexivity|]. cbn [all_parts]. now rewrite classify_app, IH. Qed.
Lemma list_parts_app q t : list_parts st same mm q E t = list_parts st same mm q E0 t.
Proof. unfold list_parts. destruct (list_args same mm t); [apply all_parts_app|reflexivity]. Qed.
(* planar substitution and the slots of the tower of ≡ at a list source read the maps of the places only *)
Lemma lpre_ext ps sa sb_ hs hs' Z g : (forall i, hs i = hs' i) -> lpre mm ps sa sb_ hs Z g = lpre mm ps sa sb_ hs' Z g.
Proof.
  intros h. unfold lpre. f_equal. generalize (sb_, g). induction (seq 0 (length ps)) as [|i l IH]; intros [cur f]; [reflexivity|].
  cbn [fold_left]. rewrite (h i). apply IH.
Qed.
Lemma linst_ext ps (sa sb_ : list (Tm K)) hs hs' Z : (forall i, hs i = hs' i) -> linst ps sa sb_ hs Z = linst ps sa sb_ hs' Z.
Proof. intros h. unfold linst. f_equal. f_equal. f_equal. apply map_ext. intros i. now rewrite h. Qed.
Lemma lmaps_app q src tgt hm hc hm' hc' ts : agree hm hm' -> agree hc hc' ->
  forall i, lmaps st same mm q E src tgt hm hc ts i = lmaps st same mm q E0 src tgt hm' hc' ts i.
Proof. intros am ac i. unfold lmaps. now rewrite (shat_app _ _ _ _ _ hm' hc'). Qed.
Lemma whisk_app q src tgt hm hc hm' hc' A c : agree hm hm' -> agree hc hc' ->
  whisk st cell same mm q E src tgt hm hc A c = whisk st cell same mm q E0 src tgt hm' hc' A c.
Proof.
  intros am ac. unfold whisk. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; rewrite ?(shat_app _ _ _ _ _ hm' hc') by assumption; try reflexivity;
  rewrite classify_app, list_parts_app; destruct (classify st same mm q E0 Sr); try reflexivity;
  destruct (list_parts st same mm q E0 Sr) as [ps|] eqn:lp; try reflexivity; destruct (list_args same mm Sr) as [ts|] eqn:la; try reflexivity.
  - apply lpre_ext. exact (lmaps_app _ _ _ _ _ _ _ _ am ac).
  - unfold lwhisk. now rewrite (linst_ext _ _ _ _ _ _ (lmaps_app _ _ _ _ _ hm' hc' ts am ac)).
Qed.
Lemma ctype_app q src tgt hm hc hm' hc' A : agree hm hm' -> agree hc hc' ->
  ctype st cell same mm q E src tgt hm hc A = ctype st cell same mm q E0 src tgt hm' hc' A.
Proof.
  intros am ac. unfold ctype. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; rewrite ?(shat_app _ _ _ _ _ hm' hc') by assumption; try reflexivity.
  rewrite classify_app, list_parts_app; destruct (classify st same mm q E0 Sr); try reflexivity;
  destruct (list_parts st same mm q E0 Sr) as [ps|] eqn:lp; try reflexivity; destruct (list_args same mm Sr) as [ts|] eqn:la; try reflexivity.
  cbv zeta. unfold ltype. now rewrite (linst_ext _ _ _ _ _ _ (lmaps_app _ _ _ _ _ hm' hc' ts am ac)).
Qed.
Lemma nat_head_app q e A : e <= len E0 -> nat_head st cell same mm q E e A = nat_head st cell same mm q E0 e A.
Proof. intros le. unfold nat_head. now rewrite take_app. Qed.
Lemma one_f_app f q k : k < len E0 -> one_f st cell same mm f q E k = one_f st cell same mm f q E0 k.
Proof.
  revert k. induction f as [|f IH]; intros k kl; [reflexivity|]. cbn [one_f]. rewrite lookup_app by exact kl.
  destruct (lookup E0 k) as [[| |]|]; try reflexivity; rewrite nat_head_app by lia; f_equal; f_equal;
    apply whisk_app; intros j jl; [reflexivity|apply IH, jl| reflexivity | apply IH, jl].
Qed.
Lemma comp_ty_app q e A src tgt hm hc : e <= len E0 ->
  comp_ty st cell same mm q E e A src tgt hm hc = comp_ty st cell same mm q E0 e A src tgt hm hc.
Proof.
  intros le. unfold comp_ty. rewrite nat_head_app by exact le.
  assert (agree (fun k => subst_tm (one_at st cell same mm q E k) src) (fun k => subst_tm (one_at st cell same mm q E0 k) src)) as a1
    by (intros k kl; unfold one_at; now rewrite one_f_app).
  assert (agree hm hm /\ agree hc hc) as [r1 r2] by (split; intros ? ?; reflexivity).
  rewrite (ctype_app q src tgt hm hc hm hc A r1 r2), (whisk_app q src tgt hm hc hm hc A _ r1 r2).
  rewrite (whisk_app q src src _ _ _ _ A _ (fun _ _ => eq_refl) a1).
  rewrite (prefix_args_app q e src tgt hm hc hm hc) by (lia || (intros; split; reflexivity)). reflexivity.
Qed.
End Prefix.

Section Natural.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation H := (head N).
Local Abbreviation KT := (kernel eq_name eq_sound).

Definition shows_data (ix : Data H) : bool := match ix with d_ctx _ [] (d_ctx _ [] (d_sub _ _)) => false | d_ctx _ [] (d_ctx _ [] _) => true | _ => false end.
Lemma map_with_data (m : @table_map H H) ix : shows_data (map_data m ix) = shows_data ix.
Proof. destruct ix as [|E ls d| | |]; try reflexivity. destruct ls; [|reflexivity]. destruct d as [|G l d'| | |]; try reflexivity. destruct l; [|reflexivity]. now destruct d'. Qed.
Lemma grpd_plain b ix : shows_data ix = false -> grpd_rows structure rule (same_head eq_name) (Kernel.multimap (N := N)) b ix = st_rows structure rule (same_head eq_name) (Kernel.multimap (N := N)) b ix.
Proof. intros h. unfold grpd_rows. destruct ix as [|E ls d| | |]; try reflexivity. destruct ls; [|reflexivity]. destruct d as [|G l d'| | |]; try reflexivity. destruct l; [|reflexivity]. destruct d'; try discriminate h. reflexivity. Qed.
Lemma st_with_data b ix : shows_data ix = true -> st_rows (K := H) structure rule (same_head eq_name) (Kernel.multimap (N := N)) b ix = None.
Proof.
  intros h. destruct ix as [|E ls d| | |]; try discriminate. destruct ls; [|discriminate]. destruct d as [| G ls' d'| | |]; try discriminate.
  destruct ls'; [|discriminate]. unfold st_rows. destruct d'; try discriminate h; destruct (s_kind b); try reflexivity.
  all: cbn; repeat match goal with |- context [match ?x with _ => _ end] => destruct x; try reflexivity end.
Qed.
(* The kernel with definitions has the rows of the coherence rule (Core/Kernel.v) *)
Lemma k_rowsT defs (apart : separate KT defs) ix : term_rows H (with_definitions KT defs) (rule plain_name) ix = coh_rows_with rule (same_head eq_name) in_patterns (accept eq_name) plain_name ix.
Proof. destruct (Kernel.some_row eq_name eq_sound) as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart _ _ _ here). Qed.
Lemma k_extra_fixed defs (apart : separate KT defs) k ix r s : in_patterns k = true -> term_rows H (with_definitions KT defs) k ix = Some r -> sub_len s = len (arity r) ->
  map_tm (unfold KT defs) (former k ix s) = former k ix (map_sub (unfold KT defs) s).
Proof. intros e here length. destruct k as [c'|n| | | | | |]; try discriminate e. exact (mm_image KT multimap (fun _ _ => eq_refl) defs apart n ix r s here length). Qed.

Theorem structure_natural_plain b : forall defs, separate KT defs -> forall ix r, shows_data ix = false ->
  kernel_rows eq_name (structure b) ix = Some r -> ok_all H (with_definitions KT defs) (given r) ->
  kernel_rows eq_name (structure b) (map_data (unfold KT defs) ix) = Some (map_row (unfold KT defs) r).
Proof.
  intros defs apart ix r plain found all. cbn [kernel_rows] in *. rewrite grpd_plain in * by (try rewrite map_with_data; exact plain).
  assert (cell_image : forall c ix0 ix' r', coh_rows_with rule (same_head eq_name) in_patterns (accept eq_name) c ix' = Some r' ->
    tm_image (unfold KT defs) (rule c) ix0 ix' = Some (len (arity r'), former (rule c) ix' (ids (len (arity r'))))).
  { intros c' ix0 ix' r' here. exact (separate_itself KT defs (rule c') ix0 ix' r' apart here). }
  apply (st_natural structure rule (same_head eq_name) (Kernel.multimap (N := N)) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) in_patterns (accept eq_name) (unfold KT defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) cell_image (with_definitions KT defs)).
  - exact (k_rowsT defs apart).
  - exact (k_extra_fixed defs apart).
  - reflexivity.
  - reflexivity.
  - exact (defined_globular eq_name eq_sound defs apart).
  - intros b' ix0 ix' r' here. destruct (shows_data ix') eqn:wd; [now rewrite st_with_data in here|].
    apply (separate_itself KT defs (structure b') ix0 ix' r' apart). cbn [term_rows kernel kernel_rows]. now rewrite grpd_plain.
  - intros p ix0 r' here. exact (separate_itself KT defs ((Kernel.multimap (N := N)) p) ix0 d_nil r' apart here).
  - exact found.
  - intros D inD. exact (premise_in _ _ D all (or_intror inD)).
Qed.

(* Terms fixed by unfolding: their formers are coherences or structures with a
   kernel row at an index that is itself fixed, and no definitions *)
Definition fixable (k : H) : bool := match k with rule plain_name | structure _ => true | _ => false end.
Definition kfits (k : H) (ix : Data H) (s : Sub H) : bool :=
  match kernel_rows eq_name k ix with Some r => Nat.eqb (sub_len s) (len (arity r)) | None => false end.
Fixpoint kfixed_ty (A : Ty H) : bool := match A with
  | star => true | arrg B t u _ | eqv B t u => kfixed_ty B && (kfixed_tm t && kfixed_tm u) end
with kfixed_tm (t : Tm H) : bool := match t with
  | var _ => true | coh D A s => kfixed_ctx D && (kfixed_ty A && kfixed_sub s)
  | former k ix s => fixable k && (kfixed_data ix && (kfixed_sub s && kfits k ix s)) end
with kfixed_ctx (G : Ctx H) : bool := match G with empty => true | extend G A => kfixed_ctx G && kfixed_ty A end
with kfixed_sub (s : Sub H) : bool := match s with sub_empty => true | sub_extend s t => kfixed_sub s && kfixed_tm t end
with kfixed_data (d : Data H) : bool := match d with
  | d_nil => true | d_ctx G _ d => kfixed_ctx G && kfixed_data d | d_ty A d => kfixed_ty A && kfixed_data d
  | d_tm t d => kfixed_tm t && kfixed_data d | d_sub s d => kfixed_sub s && kfixed_data d end.
Section Fixed.
Variable defs : @definitions H.
Hypothesis apart : separate KT defs.
Local Abbreviation m := (unfold KT defs).
Lemma kfixed_all : (forall A, kfixed_ty A = true -> map_ty m A = A) /\ (forall t, kfixed_tm t = true -> map_tm m t = t) /\
  (forall G, kfixed_ctx G = true -> map_ctx m G = G) /\ (forall s, kfixed_sub s = true -> map_sub m s = s) /\
  (forall d, kfixed_data d = true -> map_data m d = d).
Proof.
  apply syntax_data_ind; intros; cbn [kfixed_ty kfixed_tm kfixed_ctx kfixed_sub kfixed_data] in *;
    repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end; try discriminate; try reflexivity.
  - destruct n; [change (directed false (map_ty m t) (map_tm m t0) (map_tm m t1) = arr t t0 t1); cbn [directed]; now rewrite H, H0, H1|].
    change (directed_gap false (map_ty m t) (map_tm m t0) (map_tm m t1) (S n) = arrg t t0 t1 (S n)). cbn [directed_gap]. now rewrite H, H0, H1.
  - change (directed_eqv false (map_ty m t) (map_tm m t0) (map_tm m t1) = eqv t t0 t1). cbn [directed_eqv]. now rewrite H, H0, H1.
  - change (coh (map_ctx m c) (map_ty m t) (map_sub m s) = coh c t s). now rewrite H, H0, H1.
  - match goal with hk : kfits _ _ _ = true, hd : kfixed_data _ = true, hs : kfixed_sub _ = true,
      ihd : kfixed_data _ = true -> _, ihs : kfixed_sub _ = true -> _ |- _ =>
      pose proof (ihd hd) as ed; pose proof (ihs hs) as es; unfold kfits in hk; revert hk end.
    destruct (kernel_rows eq_name k d) as [r|] eqn:e; [|discriminate]. intros hk. apply Nat.eqb_eq in hk.
    change (map_tm m (former k d s)) with (put_tm (tm_image m k d (map_data m d)) (map_sub m s)). rewrite ed.
    rewrite (separate_itself KT defs k d d r apart e). cbn [put_tm]. rewrite map_sub_len, hk, Nat.eqb_refl.
    cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- hk, es. now rewrite compose_ids.
  - change (extend (map_ctx m c) (map_ty m t) = extend c t). now rewrite H, H0.
  - change (sub_extend (map_sub m s) (map_tm m t) = sub_extend s t). now rewrite H, H0.
  - change (d_ctx (map_ctx m c) l (map_data m d) = d_ctx c l d). now rewrite H, H0.
  - change (d_ty (map_ty m t) (map_data m d) = d_ty t d). now rewrite H, H0.
  - change (d_tm (map_tm m t) (map_data m d) = d_tm t d). now rewrite H, H0.
  - change (d_sub (map_sub m s) (map_data m d) = d_sub s d). now rewrite H, H0.
Qed.
(* The data of every grade are fixed by unfolding. Their formers are the rows of
   Core/CarrierDataRows.v at the k-globe and its parallel pairs, coherences of CaTT,
   and |c| (arrow_of), whose index is that of a typed term ([arrow_settled]). *)
Lemma kf_ghom p : kfixed_ty (ghom (K := H) p) = true. Proof. induction p as [|p IH]; [reflexivity|]. cbn [ghom kfixed_ty kfixed_tm]. now rewrite IH. Qed.
Lemma kf_fold (As : list (Ty H)) (G : Ctx H) : kfixed_ctx G = true -> forallb kfixed_ty As = true -> kfixed_ctx (fold_left extend As G) = true.
Proof. revert G. induction As as [|A As IH]; intros G g h; [exact g|]. cbn [forallb] in h. apply andb_true_iff in h as [a h]. cbn [fold_left]. apply IH; [cbn [kfixed_ctx]; now rewrite g, a|exact h]. Qed.
Lemma kf_cxs (As : list (Ty H)) : forallb kfixed_ty As = true -> kfixed_ctx (cxs As) = true. Proof. apply kf_fold. reflexivity. Qed.
Lemma kf_gpre j : forallb kfixed_ty (gpre (K := H) j) = true.
Proof. apply forallb_forall. intros A h. destruct (in_gpre j A h) as [->|[p ->]]; [reflexivity|apply kf_ghom]. Qed.
Lemma kf_globe k : kfixed_ctx (Eglobe (K := H) k) = true.
Proof. apply kf_cxs. rewrite forallb_app, kf_gpre. cbn [forallb]. now rewrite kf_ghom. Qed.
Lemma kf_par j : kfixed_ctx (Epar (K := H) j) = true. Proof. apply kf_cxs, kf_gpre. Qed.
Lemma kf_sbs_fold (ts : list (Tm H)) s : kfixed_sub s = true -> forallb kfixed_tm ts = true -> kfixed_sub (fold_left (@sub_extend H) ts s) = true.
Proof. revert s. induction ts as [|t ts IH]; intros s g h; [exact g|]. cbn [forallb] in h. apply andb_true_iff in h as [a h]. cbn [fold_left]. apply IH; [cbn [kfixed_sub]; now rewrite g, a|exact h]. Qed.
Lemma kf_sbs (ts : list (Tm H)) : forallb kfixed_tm ts = true -> kfixed_sub (sbs ts) = true. Proof. apply kf_sbs_fold. reflexivity. Qed.
Lemma sbs_len_fold (ts : list (Tm H)) s : sub_len (fold_left (@sub_extend H) ts s) = sub_len s + length ts.
Proof. revert s. induction ts as [|t ts IH]; intros s; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma sbs_len (ts : list (Tm H)) : sub_len (sbs ts) = length ts. Proof. unfold sbs. now rewrite sbs_len_fold. Qed.
Lemma kf_lookup (s : Sub H) i : kfixed_sub s = true -> kfixed_tm (sub_lookup s i) = true.
Proof. induction s as [|s IH t]; cbn [kfixed_sub sub_lookup]; [reflexivity|]. intros h. apply andb_true_iff in h as [a b]. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Lemma kf_subst_ghom p (s : Sub H) : kfixed_sub s = true -> kfixed_ty (subst_ty (ghom p) s) = true.
Proof. intros h. induction p as [|p IH]; cbn [ghom subst_ty subst_tm ar2 kfixed_ty]; rewrite ?IH, !kf_lookup by exact h; reflexivity. Qed.
Lemma kf_ids m : kfixed_sub (@ids H m) = true. Proof. induction m as [|m IH]; [reflexivity|cbn [ids kfixed_sub kfixed_tm]; now rewrite IH]. Qed.
Lemma kf_stars m : kfixed_ctx (fold_left extend (repeat (@star H) m) empty) = true.
Proof. apply kf_fold; [reflexivity|]. induction m as [|m IH]; cbn [repeat forallb]; [reflexivity|exact IH]. Qed.
(* In a middle gap the generic type keeps the former of the source at the identity
   arguments (Cells.v, sphere_at), and kfits reads only their number *)
Lemma kf_sphere_at mid (A : Ty H) : kfixed_ty A = true ->
  kfixed_ctx (fst (fst (sphere_at mid A))) = true /\ kfixed_ty (snd (fst (sphere_at mid A))) = true /\ kfixed_sub (snd (sphere_at mid A)) = true.
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid h; [now repeat split|..]; cbn [kfixed_ty] in h; apply andb_true_iff in h as [hB h]; apply andb_true_iff in h as [ht hu].
  - destruct (sphere_arrg_cases mid B t u g) as [(k0 & ix & l & _ & -> & -> & ->) | ->].
    + cbn [fst snd]. cbn [kfixed_tm] in ht. apply andb_true_iff in ht as [f ht]. apply andb_true_iff in ht as [d ht]. apply andb_true_iff in ht as [sl kf].
      assert (e : kfits k0 ix (ids (sub_len l)) = kfits k0 ix l) by (unfold kfits; now rewrite sub_len_ids).
      repeat split; [apply kf_stars|cbn [kfixed_ty kfixed_tm]; now rewrite f, d, kf_ids, e, kf|cbn [kfixed_sub]; now rewrite sl, hu].
    + specialize (IH (match g with S (S _) => true | _ => mid end) hB). destruct (sphere_at _ B) as [[P G] s]. cbn [fst snd] in *. destruct IH as (p & gg & sb).
      cbn [kfixed_ctx kfixed_ty kfixed_tm kfixed_sub]. now rewrite p, gg, sb, ht, hu.
  - specialize (IH mid hB). cbn [sphere_at]. destruct (sphere_at mid B) as [[P G] s]. cbn [fst snd] in *. destruct IH as (p & gg & sb).
    cbn [kfixed_ctx kfixed_ty kfixed_tm kfixed_sub]. now rewrite p, gg, sb, ht, hu.
Qed.
Lemma kf_sphere (A : Ty H) : kfixed_ty A = true -> kfixed_ctx (poles A) = true /\ kfixed_ty (generic A) = true.
Proof. intros h. destruct (kf_sphere_at false A h) as (p & g & _). now split. Qed.
Lemma kf_boundary (A : Ty H) : kfixed_ty A = true -> kfixed_sub (boundary A) = true.
Proof. intros h. exact (proj2 (proj2 (kf_sphere_at false A h))). Qed.
Lemma kf_unit (A : Ty H) x : kfixed_ty A = true -> kfixed_tm x = true -> kfixed_tm (unit_ A x) = true.
Proof.
  intros a b. destruct (kf_sphere A a) as [p g]. unfold unit_. cbn [kfixed_tm kfixed_ctx kfixed_ty kfixed_sub]. now rewrite p, g, (kf_boundary A a), b.
Qed.
Lemma kf_comp a b f c g : kfixed_tm a = true -> kfixed_tm b = true -> kfixed_tm f = true -> kfixed_tm c = true -> kfixed_tm g = true -> kfixed_tm (Brep.comp (K := H) a b f c g) = true.
Proof. intros ha hb hf hc hg. unfold Brep.comp, composition. cbn [kfixed_tm kfixed_sub]. rewrite ha, hb, hf, hc, hg. reflexivity. Qed.
Lemma kf_one a : kfixed_tm a = true -> kfixed_tm (Structures.one (K := H) a) = true. Proof. intros h. apply kf_unit; [reflexivity|exact h]. Qed.
(* A former of Core/Structures.v at a signature with no data, with its row *)
Lemma kf_lh b E s : kfixed_ctx E = true -> kfixed_sub s = true ->
  (exists r, st_rows structure rule (same_head eq_name) (Kernel.multimap (N := N)) b (d_ctx E [] d_nil) = Some r /\ len (arity r) = sub_len s) ->
  kfixed_tm (former (structure b) (d_ctx E [] d_nil) s) = true.
Proof.
  intros e s' (r & found & l). cbn [kfixed_tm fixable kfixed_data andb]. rewrite e, s'. unfold kfits. cbn [kernel_rows]. rewrite grpd_plain by reflexivity.
  rewrite found, l. apply Nat.eqb_refl.
Qed.
Local Abbreviation stH := (@structure N).
Lemma kf_Ck k x : kfixed_tm (Ck stH k (var x)) = true.
Proof. destruct (globe_form stH rule (same_head eq_name) (Kernel.multimap (N := N)) k) as (r & f & l). apply kf_lh; [apply kf_globe|reflexivity|exists r; split; [exact f|now rewrite l]]. Qed.
Lemma kf_gk k i x : 2 <= i <= 2 + 2 * k -> kfixed_tm (gk stH k i (var x)) = true.
Proof. intros h. destruct (globe_gen stH rule (same_head eq_name) (Kernel.multimap (N := N)) k i h) as (r & f & l). apply kf_lh; [apply kf_globe|reflexivity|exists r; split; [exact f|now rewrite l]]. Qed.
Lemma kf_Pj j x : kfixed_tm (Pj stH j (var x)) = true.
Proof. destruct (par_form stH rule (same_head eq_name) (Kernel.multimap (N := N)) j) as (r & f & l). apply kf_lh; [apply kf_par|reflexivity|exists r; split; [exact f|now rewrite l]]. Qed.
Lemma kf_gens k b l x : 2 <= b -> b + l <= 3 + 2 * k -> forallb kfixed_tm (map (fun i => gk stH k i (var x)) (seq b l)) = true.
Proof. intros h1 h2. apply forallb_forall. intros t ht. apply in_map_iff in ht as (i & <- & hi). apply in_seq in hi. apply kf_gk. lia. Qed.
Lemma kf_gsub k x : kfixed_sub (gsub stH k (var x)) = true.
Proof. apply kf_sbs. rewrite forallb_app. cbn [forallb kfixed_tm]. rewrite kf_Ck, kf_gens by lia. reflexivity. Qed.
Lemma kf_hom k j x : kfixed_ty (hom_at stH k j (var x)) = true. Proof. apply kf_subst_ghom, kf_gsub. Qed.
Lemma kf_dparts n x : let '(W, bnd, ev, Hy) := dparts stH n (var x) in
  kfixed_tm W = true /\ forallb kfixed_tm bnd = true /\ length bnd = 2 * n /\ kfixed_tm ev = true /\ kfixed_ty Hy = true.
Proof.
  destruct n as [|p]; cbn [dparts]; [repeat split|]. repeat split; [apply kf_Ck|apply kf_gens; lia|now rewrite length_map, length_seq|apply kf_gk; lia|apply kf_hom].
Qed.
Lemma kf_delta n x : kfixed_tm (delta_n stH n (var x)) = true.
Proof.
  unfold delta_n. pose proof (kf_dparts n x) as d. destruct (dparts stH n (var x)) as [[[W bnd] ev] Hy]. destruct d as (w & b & lb & e & h).
  destruct (par_lift stH rule (same_head eq_name) (Kernel.multimap (N := N)) (n + 2)) as (r & f & l).
  apply kf_lh; [apply kf_par| |exists r; split; [exact f|rewrite l, sbs_len, !length_app, lb; cbn; lia]].
  apply kf_sbs. rewrite !forallb_app, b. cbn [forallb kfixed_tm]. rewrite w, e, (kf_unit Hy ev h e). reflexivity.
Qed.
Lemma kf_trunc n x l : forallb kfixed_ty (trunc_n stH n (var x) l) = true.
Proof.
  unfold trunc_n. pose proof (kf_dparts n x) as d. destruct (dparts stH n (var x)) as [[[W bnd] ev] Hy]. destruct d as (w & _ & _ & _ & _).
  cbn [forallb kfixed_ty]. rewrite kf_Pj, w, kf_comp, kf_one; try reflexivity; first [apply kf_Pj|exact w|apply kf_delta].
Qed.
(* |c| has the index of a typed term: |c| at the generic cell *)
Local Notation TD := (with_definitions KT defs).
Lemma cimg c ix0 ix' r' : coh_rows_with rule (same_head eq_name) in_patterns (accept eq_name) c ix' = Some r' ->
  tm_image m (rule c) ix0 ix' = Some (len (arity r'), former (rule c) ix' (ids (len (arity r')))).
Proof. intros here. exact (separate_itself KT defs (rule c) ix0 ix' r' apart here). Qed.
Lemma settled_coherence r D A s s' : settled rule (same_head eq_name) (accept eq_name) in_patterns m (coherence rule r D A s) ->
  settled rule (same_head eq_name) (accept eq_name) in_patterns m (coherence rule r D A s').
Proof. unfold coherence. now destruct (option_map _ _) as [[[? ?] ?]|]. Qed.
Lemma arrow_settled (Hy : Ty H) u v c : all_arrows Hy = true -> has_arrows Hy = true ->
  settled rule (same_head eq_name) (accept eq_name) in_patterns m (arrow_of rule Hy u v c).
Proof.
  intros aH hH. pose proof (defined_globular eq_name eq_sound defs apart) as rowsG.
  assert (nr : forall k, same_name H TD k k = true) by (intros k; apply same_head_refl, eq_refl_).
  destruct (arrows_shape Hy aH) as (d & eg & _ & _).
  assert (pG : ContractDualSide.proper (generic Hy) = true) by (rewrite eg; apply ContractDualSide.proper_arrows; clear; induction d; cbn; auto).
  pose proof (ContractDualSide.shape_refl rule TD (ContractDuality.shapes rule TD rowsG nr) _ pG) as good.
  destruct (ContractDualSide.shape_poles rule TD (ContractDuality.shapes rule TD rowsG nr) _ pG) as [wP tG].
  destruct (generic_shape Hy) as (gg & pg & _). rewrite pg in wP, tG. rewrite gg in tG.
  set (G := generic Hy) in *. set (n := len (poles Hy)).
  assert (w1 : ok_ctx H TD (extend (poles Hy) G)) by (constructor; assumption).
  assert (t1 : ok_ty H TD (extend (poles Hy) G) G) by (apply (wk_ty TD); assumption).
  assert (w2 : ok_ctx H TD (extend (extend (poles Hy) G) G)) by (constructor; assumption).
  assert (t2 : ok_ty H TD (extend (extend (poles Hy) G) G) G) by (apply (wk_ty TD); assumption).
  assert (v0 : ok_tm H TD (extend (extend (poles Hy) G) G) (var n) G) by (apply (wk_tm TD); [exact w1|apply (last_ok TD)]).
  assert (v1 : ok_tm H TD (extend (extend (poles Hy) G) G) (var (S n)) G) by (apply (last_ok TD)).
  set (D := extend (extend (extend (poles Hy) G) G) (eqv G (var n) (var (S n)))).
  assert (wD : ok_ctx H TD D) by (constructor; [exact w2|apply (eqv_ok TD); assumption]).
  assert (hG : has_arrows G = true) by (unfold G; now rewrite has_arrows_generic).
  pose proof (arrow_ok rule TD rowsG nr D G (var n) (var (S n)) (var (S (S n))) good wD hG
    ltac:(apply (wk_ty TD); assumption) ltac:(apply (wk_tm TD); assumption) ltac:(apply (wk_tm TD); assumption) ltac:(apply (last_ok TD))) as typed.
  pose proof (typed_settled rule (same_head eq_name) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) (accept eq_name) in_patterns m
    (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) cimg TD (k_rowsT defs apart) eq_refl (k_extra_fixed defs apart) _ _ _ typed) as st.
  unfold arrow_of, coh_ in st |- *. rewrite gg, pg in st. unfold G in st. eapply settled_coherence. exact st.
Qed.
Lemma aa_ghom p (s : Sub H) : all_arrows (subst_ty (ghom p) s) = true.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [ghom subst_ty all_arrows]. exact IH. Qed.
Lemma grpd_fixed j x l A : In A (grpd_k stH rule j (var x) l) -> map_ty m A = A.
Proof.
  assert (hH := kf_hom (S j) j x). assert (hu := kf_gk (S j) (2 + 2 * j) x ltac:(lia)).
  assert (hv := kf_gk (S j) (3 + 2 * j) x ltac:(lia)). assert (hw := kf_gk (S j) (4 + 2 * j) x ltac:(lia)).
  destruct kfixed_all as (fT & ft & _).
  assert (aH : all_arrows (hom_at stH (S j) j (var x)) = true) by (unfold hom_at; apply aa_ghom).
  assert (hA : has_arrows (hom_at stH (S j) j (var x)) = true) by (unfold hom_at; destruct j; reflexivity).
  intros [<-|[<-|[]]].
  - apply fT. cbn [kfixed_ty]. now rewrite hH, hu, hv.
  - change (map_ty m (eqv (arr (hom_at stH (S j) j (var x)) (gk stH (S j) (2 + 2 * j) (var x)) (gk stH (S j) (3 + 2 * j) (var x)))
       (arrow_of rule (hom_at stH (S j) j (var x)) (gk stH (S j) (2 + 2 * j) (var x)) (gk stH (S j) (3 + 2 * j) (var x)) (var l)) (gk stH (S j) (4 + 2 * j) (var x))))
      with (eqv (map_ty m (arr (hom_at stH (S j) j (var x)) (gk stH (S j) (2 + 2 * j) (var x)) (gk stH (S j) (3 + 2 * j) (var x))))
       (map_tm m (arrow_of rule (hom_at stH (S j) j (var x)) (gk stH (S j) (2 + 2 * j) (var x)) (gk stH (S j) (3 + 2 * j) (var x)) (var l))) (map_tm m (gk stH (S j) (4 + 2 * j) (var x)))).
    rewrite (map_arrow_of rule (same_head eq_name) (accept eq_name) in_patterns m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) cimg) by (now apply arrow_settled).
    rewrite (fT _ hH), (ft _ hu), (ft _ hv), (ft _ hw). rewrite (fT (arr _ _ _)) by (cbn [kfixed_ty]; now rewrite hH, hu, hv). reflexivity.
Qed.
Lemma datum_fixed g x l A : In A (datum stH rule g (var x) l) -> map_ty m A = A.
Proof.
  destruct g as [j|[|[|n]]]; cbn [datum].
  - apply grpd_fixed.
  - intros i. apply (proj1 kfixed_all). assert (h : forallb kfixed_ty (trunc_m2 stH (var x) l) = true) by (vm_compute; reflexivity). rewrite forallb_forall in h. now apply h.
  - intros i. apply (proj1 kfixed_all). assert (h : forallb kfixed_ty (trunc_m1 stH (var x) l) = true) by (vm_compute; reflexivity). rewrite forallb_forall in h. now apply h.
  - intros i. apply (proj1 kfixed_all). pose proof (kf_trunc n x l) as h. rewrite forallb_forall in h. now apply h.
Qed.
Lemma datum_plain g x l : forallb plain_entry (datum stH rule g (var x) l) = true.
Proof.
  destruct g as [j|[|[|n]]]; cbn [datum]; [reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|].
  unfold trunc_n. destruct (dparts stH n (var x)) as [[[W bnd] ev] Hy]. reflexivity.
Qed.
Lemma eqb_tys_sound As Bs : eqb_tys (same_head eq_name) As Bs = true -> As = Bs.
Proof.
  revert Bs. induction As as [|A As IH]; intros [|B Bs]; cbn; try discriminate; [reflexivity|]. rewrite andb_true_iff. intros [e es].
  rewrite (proj1 (eqb_sound H (same_head eq_name) (same_head_sound eq_name eq_sound)) A B e), (IH Bs es). reflexivity.
Qed.
Lemma map_app_ctx G D : map_ctx m (app_ctx G D) = app_ctx (map_ctx m G) (map_ctx m D).
Proof. induction D as [|D IH A]; [reflexivity|]. change (extend (map_ctx m (app_ctx G D)) (map_ty m A) = extend (app_ctx (map_ctx m G) (map_ctx m D)) (map_ty m A)). now rewrite IH. Qed.
Lemma map_datum_at first q E0 E l : datum_at structure rule (same_head eq_name) first q E0 E l = true ->
  datum_at structure rule (same_head eq_name) first q (map_ctx m E0) (map_ctx m E) l = true.
Proof.
  unfold datum_at. destruct (lookup E l) as [A|] eqn:la; [|discriminate]. destruct (lookup E (S l)) as [B|] eqn:lb; [|discriminate].
  rewrite (map_lookup m E l A la), (map_lookup m E (S l) B lb), map_len.
  destruct (grade_of A) as [g|] eqn:ga; [|discriminate]. intros h. apply andb_true_iff in h as [al h].
  apply existsb_exists in h as [x [inx h]]. apply andb_true_iff in h as [se eG].
  pose proof (eqb_tys_sound _ _ eG) as e. rewrite (datum_fixed g x l A) by (rewrite <- e; now left).
  rewrite (datum_fixed g x l B) by (rewrite <- e; right; now left). rewrite ga, al. cbn [andb].
  apply existsb_exists. exists x. split; [exact inx|]. apply andb_true_iff. split; [exact (map_sort_at m q E0 x se)|exact eG].
Qed.
Lemma k_st_image (b' : st_name) ix0 ix' r' : st_rows structure rule (same_head eq_name) (Kernel.multimap (N := N)) b' ix' = Some r' ->
  tm_image m (structure b') ix0 ix' = Some (len (arity r'), former (structure b') ix' (ids (len (arity r')))).
Proof.
  intros here. destruct (shows_data ix') eqn:wd; [now rewrite st_with_data in here|].
  apply (separate_itself KT defs (structure b') ix0 ix' r' apart). cbn [term_rows kernel kernel_rows]. now rewrite grpd_plain.
Qed.
Lemma k_mm_image p ix0 r' : Multimap.mm_rows (Kernel.multimap (N := N)) p d_nil = Some r' ->
  tm_image m ((Kernel.multimap (N := N)) p) ix0 d_nil = Some (len (arity r'), former ((Kernel.multimap (N := N)) p) d_nil (ids (len (arity r')))).
Proof. intros here. exact (separate_itself KT defs ((Kernel.multimap (N := N)) p) ix0 d_nil r' apart here). Qed.
Lemma map_data_ok first q E0 D : data_ok structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q E0 D = true ->
  data_ok structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q (map_ctx m E0) (map_ctx m D) = true.
Proof.
  unfold data_ok. rewrite !map_len, !andb_true_iff, !forallb_forall. intros [p [ev [sg h]]]. split; [exact p|split; [exact ev|split]].
  - exact (map_signature structure rule (same_head eq_name) (Kernel.multimap (N := N)) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) k_st_image k_mm_image first q E0 sg).
  - intros k ink. rewrite <- map_app_ctx. apply map_datum_at, h, ink.
Qed.

(* Every entry of the data is an entry of a computed datum, so it is no carrier and no
   operation from a variable *)
Lemma data_entry first q E0 D j A : data_ok structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q E0 D = true -> len E0 <= j ->
  lookup (app_ctx E0 D) j = Some A -> plain_entry A = true.
Proof.
  intros okd lj lk. assert (j < len E0 + len D) as jl by (rewrite <- len_app; exact (lookup_lt _ _ _ lk)).
  unfold data_ok in okd. rewrite !andb_true_iff, forallb_forall in okd. destruct okd as (_ & ev & _ & h).
  apply Nat.even_spec in ev as [w ew]. set (m0 := j - len E0). assert (hm : len E0 + m0 = j /\ m0 < 2 * w) by (unfold m0; lia). clearbody m0.
  assert (dm := Nat.div2_odd m0). rewrite ew, Nat.div2_double in h.
  assert (Nat.div2 m0 < w) as dlt by (destruct (Nat.odd m0); cbn in dm; lia).
  assert (In (Nat.div2 m0) (seq 0 w)) as inn by (apply in_seq; split; [apply Nat.le_0_l|exact dlt]). specialize (h _ inn). unfold datum_at in h.
  destruct (lookup _ (len E0 + 2 * Nat.div2 m0)) as [A0|] eqn:lA; [|discriminate]. destruct (lookup _ (S _)) as [B0|] eqn:lB; [|discriminate].
  destruct (grade_of A0) as [g|]; [|discriminate]. apply andb_true_iff in h as [_ h].
  apply existsb_exists in h as [x [_ h]]. apply andb_true_iff in h as [_ eG].
  pose proof (eqb_tys_sound _ _ eG) as e. pose proof (datum_plain g x (len E0 + 2 * Nat.div2 m0)) as ns. rewrite <- e in ns.
  cbn [forallb] in ns. rewrite !andb_true_iff in ns. destruct ns as [nA [nB _]].
  destruct (Nat.odd m0); cbn in dm.
  - assert (j = S (len E0 + 2 * Nat.div2 m0)) as -> by lia. rewrite lB in lk. injection lk as <-. exact nB.
  - assert (j = len E0 + 2 * Nat.div2 m0) as -> by lia. rewrite lA in lk. injection lk as <-. exact nA.
Qed.

(* The hypotheses of Core/StructuresNatural.v for the kernel *)
Lemma k_cell_image c ix0 ix' r' : coh_rows_with rule (same_head eq_name) in_patterns (accept eq_name) c ix' = Some r' ->
  tm_image m (rule c) ix0 ix' = Some (len (arity r'), former (rule c) ix' (ids (len (arity r')))).
Proof. intros here. exact (separate_itself KT defs (rule c) ix0 ix' r' apart here). Qed.
Local Abbreviation k_comp_ty := (map_comp_ty structure rule (same_head eq_name) (Kernel.multimap (N := N)) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) in_patterns (accept eq_name) m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) k_cell_image (with_definitions KT defs) (k_rowsT defs apart) (k_extra_fixed defs apart) eq_refl eq_refl (defined_globular eq_name eq_sound defs apart) k_st_image k_mm_image).
Lemma ctx_in_app (G D : Ctx H) : ctx_in (app_ctx G D) = true -> ctx_in G = true.
Proof. induction D as [|D IH A]; [exact (fun x => x)|]. cbn [app_ctx ctx_in]. rewrite andb_true_iff. intros [h _]. exact (IH h). Qed.

(* (unit) and (unit-β) at an index with data: a displayed type with its frame *)
Section UnitRows.
Variables (first : bool) (q : nat) (E0 D : Ctx H) (rest : Data H) (G : Ctx H) (g : Sub H) (prem : list (premise H)) (C : Ty H) (i : nat).
Hypothesis ok : data_ok structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q E0 D = true.
Hypothesis fr : framed q (app_ctx E0 D) rest = Some (G, g, prem, C).
Let E := app_ctx E0 D.
Let sx := d_ctx E0 [] (d_ctx D [] (@d_nil H)).
Let L := place E G g (lift_sub_d structure first q sx E (len E0)).
Lemma unit_rows_at : kernel_rows eq_name (structure (mk_st s_unit first q i)) (d_ctx E0 [] (d_ctx D [] rest)) =
  if Nat.eqb i 0 then Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g (ucx_d structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q sx E (len E0))) (subst_ty C L)) C) else None.
Proof.
  revert fr. destruct rest as [|G' ls d'|C' d'|? ?|? ?]; intros fr'; try discriminate fr';
  cbn [kernel_rows]; unfold grpd_rows; cbn [s_first s_q s_i s_kind]; rewrite ok; rewrite fr'; reflexivity.
Qed.
Lemma unit_beta_rows_at : kernel_rows eq_name (structure (mk_st s_unit_beta first q i)) (d_ctx E0 [] (d_ctx D [] rest)) =
  if Nat.eqb i 0 then Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g E) (subst_ty C L))
    (eqv (subst_ty C L) (former (structure (mk_st s_unit first q 0)) (d_ctx E0 [] (d_ctx D [] rest)) (sub_extend L (var (len G + (len E - sub_len g))))) (var (len G + (len E - sub_len g))))) else None.
Proof.
  revert fr. destruct rest as [|G' ls d'|C' d'|? ?|? ?]; intros fr'; try discriminate fr';
  cbn [kernel_rows]; unfold grpd_rows; cbn [s_first s_q s_i s_kind]; rewrite ok; rewrite fr'; reflexivity.
Qed.
End UnitRows.

(* The rows at an index with data, before (unit) *)
Section AtData.
Context (first : bool) (q : nat) (E0 D : Ctx H).
Hypothesis ok : data_ok structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q E0 D = true.
Let E := app_ctx E0 D.
Let ix := d_ctx E0 [] (d_ctx D [] (@d_nil H)).
Let mE := app_ctx (map_ctx m E0) (map_ctx m D).
Let mix := d_ctx (map_ctx m E0) [] (d_ctx (map_ctx m D) [] (@d_nil H)).
Lemma mix_is : map_data m ix = mix. Proof. reflexivity. Qed.
Lemma mE_is : map_ctx m E = mE. Proof. apply map_app_ctx. Qed.
Lemma m_sort_entry k : sort_entry q E0 k = true -> sort_entry q (map_ctx m E0) k = true.
Proof. exact (map_sort_at m q E0 k). Qed.
Lemma row_form k : sort_entry q E0 k = true ->
  kernel_rows eq_name (structure (mk_st s_form first q k)) mix = Some (mk_row [is_ctx mE] (Brep.take q mE) star).
Proof.
  intros se. unfold mix, mE. cbn [kernel_rows]. unfold grpd_rows. cbn [s_first s_q s_i s_kind]. rewrite (map_data_ok _ _ _ _ ok).
  assert (sort_entry q (map_ctx m E0) k = true) as se' by exact (map_sort_at m q E0 k se). now rewrite se'.
Qed.
Lemma m_star_iff A : map_ty m A = star <-> A = star.
Proof. split; [|now intros ->]. destruct A as [|? ? ? []|]; cbn [map_ty]; unfold directed, directed_gap, directed_eqv; cbn; intros h; congruence. Qed.
Lemma m_lookup G j : lookup (map_ctx m G) j = option_map (map_ty m) (lookup G j).
Proof. induction G as [|G IH A]; cbn; [reflexivity|]. rewrite map_len. now destruct (Nat.eqb j (len G)). Qed.
Lemma m_op_entry k : op_entry q E k = true -> op_entry q mE k = true.
Proof.
  unfold op_entry. rewrite <- mE_is, m_lookup. destruct (lookup E k) as [B|]; cbn [option_map]; [|now rewrite andb_false_r].
  destruct B as [|? ? ? []|]; cbn [map_ty]; unfold directed, directed_gap, directed_eqv; cbn; easy.
Qed.
Lemma row_gen k B : lookup E k = Some B -> op_entry q E k = true ->
  kernel_rows eq_name (structure (mk_st s_gen first q k)) mix =
  Some (mk_row [is_ctx mE] (Brep.take q mE) (subst_ty (map_ty m B) (gen_sub structure first q mix mE))).
Proof.
  intros lk oe. pose proof (m_op_entry k oe) as oe'. pose proof (map_lookup m E k B lk) as lk'. rewrite mE_is in lk'.
  unfold mix, mE in *. cbn [kernel_rows]. unfold grpd_rows. cbn [s_first s_q s_i s_kind]. rewrite (map_data_ok _ _ _ _ ok).
  now rewrite lk', oe'.
Qed.
Lemma row_lift k : sort_entry q E0 k = true ->
  kernel_rows eq_name (structure (mk_st s_lift first q k)) mix =
  Some (mk_row [is_ctx mE] mE (if first then arr star (at_head structure s_form first q k mix (ids q)) (var k) else arr star (var k) (at_head structure s_form first q k mix (ids q)))).
Proof.
  intros se. pose proof (m_sort_entry k se) as se'. unfold mix, mE in *. cbn [kernel_rows]. unfold grpd_rows. cbn [s_first s_q s_i s_kind].
  rewrite (map_data_ok _ _ _ _ ok). now rewrite se'.
Qed.
Lemma m_st b s r : kernel_rows eq_name (structure b) mix = Some r -> sub_len s = len (arity r) ->
  map_tm m (former (structure b) ix s) = former (structure b) mix (map_sub m s).
Proof.
  intros found length. change (map_tm m (former (structure b) ix s)) with (put_tm (tm_image m (structure b) ix (map_data m ix)) (map_sub m s)).
  rewrite mix_is, (separate_itself KT defs (structure b) ix mix r apart found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m s). now rewrite compose_ids.
Qed.
Lemma sig0 : signature structure (same_head eq_name) (Kernel.multimap (N := N)) first q E0 = true.
Proof. unfold data_ok in ok. now rewrite !andb_true_iff in ok. Qed.
Lemma q_le : q <= len E0.
Proof. pose proof sig0 as h. unfold signature in h. apply andb_true_iff in h as [h _]. now apply Nat.leb_le. Qed.
Lemma m_form k s : sort_entry q E0 k = true -> sub_len s = q ->
  map_tm m (at_head structure s_form first q k ix s) = at_head structure s_form first q k mix (map_sub m s).
Proof.
  intros se l. apply (m_st _ _ _ (row_form k se)). cbn [arity mk_row]. rewrite BrepNatural.take_len; [exact l|].
  unfold mE. rewrite len_app, !map_len. pose proof q_le as qle. lia.
Qed.
Lemma m_gen k B s : lookup E k = Some B -> op_entry q E k = true -> sub_len s = q ->
  map_tm m (at_head structure s_gen first q k ix s) = at_head structure s_gen first q k mix (map_sub m s).
Proof.
  intros lk oe l. apply (m_st _ _ _ (row_gen k B lk oe)). cbn [arity mk_row]. rewrite BrepNatural.take_len; [exact l|].
  unfold mE. rewrite len_app, !map_len. pose proof q_le as qle. lia.
Qed.
Lemma m_fold_sub (f g : nat -> Tm H) l s0 : (forall j, In j l -> map_tm m (f j) = g j) ->
  map_sub m (fold_left (fun s j => sub_extend s (f j)) l s0) = fold_left (fun s j => sub_extend s (g j)) l (map_sub m s0).
Proof.
  revert s0. induction l as [|j l IH]; intros s0 fg; [reflexivity|]. cbn [fold_left]. rewrite IH by (intros; apply fg; now right).
  change (map_sub m (sub_extend s0 (f j))) with (sub_extend (map_sub m s0) (map_tm m (f j))). now rewrite (fg j (or_introl eq_refl)).
Qed.
Lemma m_gen_sub : map_sub m (gen_sub structure first q ix E) = gen_sub structure first q mix mE.
Proof.
  unfold gen_sub. rewrite <- mE_is, map_len, (m_fold_sub _ (gen_term structure first q mix (map_ctx m E))), map_ids; [reflexivity|].
  intros j inj. apply in_seq in inj. pose proof q_le as qle.
  assert (exists B, lookup E j = Some B) as [B lk].
  { destruct (lookup E j) eqn:e; [now eexists|]. exfalso. assert (j < len E) as jl by lia. clear -e jl. revert j e jl. generalize E as G.
    induction G as [|G IH A]; cbn; intros j e jl; [lia|]. destruct (Nat.eqb_spec j (len G)); [discriminate|]. apply (IH j e). lia. }
  unfold gen_term. rewrite (map_lookup m E j B lk), lk. assert (sub_len (@ids H q) = q) as lq by apply ids_len.
  assert (op_entry q E j = true <-> B <> star) as oe_iff.
  { unfold op_entry. rewrite lk, (proj2 (Nat.leb_le q j) ltac:(lia)). cbn [andb]. destruct B; split; easy. }
  destruct B as [|B0 a b|B0 a b] eqn:eB.
  - change (map_ty m star) with (@star H). rewrite (m_form j (ids q)), map_ids; [reflexivity| |exact lq].
    destruct (Nat.ltb_spec j (len E0)) as [lt|ge].
    + unfold sort_entry. rewrite (proj2 (Nat.leb_le q j) ltac:(lia)). unfold E in lk. rewrite (lookup_app _ _ _ lt) in lk. now rewrite lk.
    + discriminate (data_entry first q E0 D j star ok ge lk).
  - rewrite <- eB in *. assert (op_entry q E j = true) as oe by (apply oe_iff; rewrite eB; discriminate).
    destruct (map_ty m B) eqn:mB; [apply (proj1 (m_star_iff B)) in mB; congruence|..];
    (rewrite (m_gen j B (ids q) lk oe lq), map_ids; reflexivity).
  - rewrite <- eB in *. assert (op_entry q E j = true) as oe by (apply oe_iff; rewrite eB; discriminate).
    destruct (map_ty m B) eqn:mB; [apply (proj1 (m_star_iff B)) in mB; congruence|..];
    (rewrite (m_gen j B (ids q) lk oe lq), map_ids; reflexivity).
Qed.
Lemma m_take n G : map_ctx m (Brep.take n G) = Brep.take n (map_ctx m G).
Proof. induction G as [|G IH A]; [reflexivity|]. change (map_ctx m (extend G A)) with (extend (map_ctx m G) (map_ty m A)). cbn [Brep.take len]. rewrite map_len. destruct (Nat.leb (S (len G)) n); [reflexivity|exact IH]. Qed.
Lemma row_lcell k A : lookup E0 k = Some A -> op_entry q E0 k = true ->
  exists r, kernel_rows eq_name (structure (mk_st s_lift_cell first q k)) mix = Some r /\ arity r = mE.
Proof.
  intros lk oe. assert (op_entry q (map_ctx m E0) k = true) as oe'.
  { revert oe. unfold op_entry. rewrite m_lookup, lk. cbn [option_map]. destruct A as [|? ? ? []|]; cbn [map_ty]; unfold directed, directed_gap, directed_eqv; cbn; easy. }
  unfold mix, mE. cbn [kernel_rows]. unfold grpd_rows. cbn [s_first s_q s_i s_kind]. rewrite (map_data_ok _ _ _ _ ok).
  rewrite (map_lookup m E0 k A lk), oe'. eexists. split; reflexivity.
Qed.
Lemma m_lift k : sort_at q E0 k = true ->
  map_tm m (at_head structure s_lift first q k ix (ids (len E))) = at_head structure s_lift first q k mix (ids (len mE)).
Proof.
  intros so. assert (len (arity (mk_row [is_ctx mE] mE (if first then arr star (at_head structure s_form first q k mix (ids q)) (var k) else arr star (var k) (at_head structure s_form first q k mix (ids q))))) = sub_len (@ids H (len E))) as l
    by (cbn [arity mk_row]; unfold mE, E; now rewrite ids_len, !len_app, !map_len).
  pose proof (m_st _ (ids (len E)) _ (row_lift k so) (eq_sym l)) as e. rewrite map_ids in e. unfold at_head. rewrite e. unfold mE, E. now rewrite !len_app, !map_len.
Qed.
Lemma m_lcell k : q <= k -> k < len E0 -> lookup E0 k <> Some star ->
  map_tm m (at_head structure s_lift_cell first q k ix (ids (len E))) = at_head structure s_lift_cell first q k mix (ids (len mE)).
Proof.
  intros qk kl ns. destruct (lookup E0 k) as [A|] eqn:lk.
  2:{ exfalso. clear -lk kl. revert k lk kl. induction E0 as [|G IH B]; cbn; intros k e kl; [lia|]. destruct (Nat.eqb_spec k (len G)); [discriminate|]. apply (IH k e). lia. }
  assert (op_entry q E0 k = true) as oe.
  { unfold op_entry. rewrite lk, (proj2 (Nat.leb_le q k) qk). destruct A; [now destruct ns|reflexivity|reflexivity]. }
  destruct (row_lcell k A lk oe) as [r [found ar]]. assert (sub_len (@ids H (len E)) = len (arity r)) as l by (rewrite ar; unfold mE, E; now rewrite ids_len, !len_app, !map_len).
  pose proof (m_st _ (ids (len E)) _ found l) as e. rewrite map_ids in e. unfold at_head. rewrite e. unfold mE, E. now rewrite !len_app, !map_len.
Qed.
Theorem data_rows_lcell i r : ctx_in E = true ->
  kernel_rows eq_name (structure (mk_st s_lift_cell first q i)) ix = Some r ->
  kernel_rows eq_name (structure (mk_st s_lift_cell first q i)) (map_data m ix) = Some (map_row m r).
Proof.
  intros sc found. rewrite mix_is. pose proof found as found0.
  unfold ix in found. cbn [kernel_rows] in found. unfold grpd_rows in found. cbn [s_first s_q s_i s_kind] in found. rewrite ok in found. fold E in found. fold ix in found.
  destruct (lookup E0 i) as [A|] eqn:lk; [|discriminate]. destruct (op_entry q E0 i) eqn:oe; [|discriminate]. injection found as <-.
  pose proof (signature_any structure (same_head eq_name) (Kernel.multimap (N := N)) _ _ _ sig0) as sg. pose proof (ctx_in_app E0 D sc) as sc0.
  assert (entry_guard structure (same_head eq_name) (Kernel.multimap (N := N)) q E0 i A) as g.
  { unfold op_entry in oe. rewrite lk in oe. apply andb_true_iff in oe as [qi ns]. apply Nat.leb_le in qi.
    repeat split; auto. intros ->. discriminate ns. }
  assert (il : i < len E0) by (clear -lk; revert i lk; induction E0 as [|G IH B]; cbn; intros i e; [discriminate|]; destruct (Nat.eqb_spec i (len G)); [lia|]; specialize (IH i e); lia).
  unfold mix, mE. cbn [kernel_rows]. unfold grpd_rows. cbn [s_first s_q s_i s_kind]. rewrite (map_data_ok _ _ _ _ ok).
  assert (op_entry q (map_ctx m E0) i = true) as oe'.
  { revert oe. unfold op_entry. rewrite m_lookup, lk. cbn [option_map]. destruct A as [|? ? ? []|]; cbn [map_ty]; unfold directed, directed_gap, directed_eqv; cbn; easy. }
  rewrite (map_lookup m E0 i A lk), oe'. fold mE mix. unfold map_row, mk_row. cbn [premises arity result map map_premise]. rewrite mE_is. f_equal. f_equal.
  assert (hm_map : forall k, sort_at q E0 k = true -> map_tm m (at_head structure s_lift first q k ix (ids (len E))) = at_head structure s_lift first q k mix (ids (len mE)))
    by exact m_lift.
  assert (hc_map : forall k, q <= k < len E0 -> lookup E0 k <> Some star ->
    map_tm m (at_head structure s_lift_cell first q k ix (ids (len E))) = at_head structure s_lift_cell first q k mix (ids (len mE)))
    by (intros k kr ns; apply m_lcell; [lia|lia|exact ns]).
  pose proof m_gen_sub as gs. assert (len mE = len E) as le by (unfold mE, E; now rewrite !len_app, !map_len). rewrite le in hm_map, hc_map.
  destruct first; (rewrite (k_comp_ty q E0 _ _ _ _ _ _ sg sc0 hm_map i A g hc_map), gs, map_ids, le, map_len; reflexivity).
Qed.
(* (unit) and (unit-β) *)
Lemma m_fold_ctx (f g : nat -> Ty H) l G0 : (forall j, In j l -> map_ty m (f j) = g j) ->
  map_ctx m (fold_left (fun G j => extend G (f j)) l G0) = fold_left (fun G j => extend G (g j)) l (map_ctx m G0).
Proof.
  revert G0. induction l as [|j l IH]; intros G0 fg; [reflexivity|]. cbn [fold_left]. rewrite IH by (intros; apply fg; now right).
  change (map_ctx m (extend G0 (f j))) with (extend (map_ctx m G0) (map_ty m (f j))). now rewrite (fg j (or_introl eq_refl)).
Qed.
Lemma lenE : len mE = len E. Proof. unfold mE, E. now rewrite !len_app, !map_len. Qed.
Lemma len0 : len (map_ctx m E0) = len E0. Proof. apply map_len. Qed.
Lemma lookup_E k : k < len E0 -> lookup E k = lookup E0 k. Proof. intros l. unfold E. now rewrite lookup_app. Qed.
Lemma lookup_mE k : k < len E0 -> lookup mE k = option_map (map_ty m) (lookup E0 k).
Proof. intros l. unfold mE. rewrite lookup_app by (now rewrite map_len). apply m_lookup. Qed.
Lemma below0 k : q <= k < q + (len E0 - q) -> exists A, lookup E0 k = Some A.
Proof.
  intros kr. destruct (lookup E0 k) eqn:e; [now eexists|]. exfalso. pose proof q_le as qle. assert (k < len E0) as kl by lia. clear -e kl. revert k e kl.
  induction E0 as [|G IH B]; cbn; intros k e kl; [lia|]. destruct (Nat.eqb_spec k (len G)); [discriminate|]. apply (IH k e). lia.
Qed.
Lemma m_lift_sub : map_sub m (lift_sub_d structure first q ix E (len E0)) = lift_sub_d structure first q mix mE (len E0).
Proof.
  unfold lift_sub_d. rewrite lenE, (m_fold_sub _ (fun k => match lookup mE k with Some star => at_head structure s_lift first q k mix (ids (len E))
      | _ => at_head structure s_lift_cell first q k mix (ids (len E)) end)), map_ids; [reflexivity|].
  intros k ink. apply in_seq in ink. destruct (below0 k ink) as [A lk]. pose proof q_le as qle.
  rewrite (lookup_E k ltac:(lia)), (lookup_mE k ltac:(lia)), lk. cbn [option_map].
  destruct A as [|B a b [|g]|B a b].
  - rewrite (m_lift k), lenE; [reflexivity|]. unfold sort_at. rewrite lk, (proj2 (Nat.leb_le q k) ltac:(lia)). reflexivity.
  - rewrite (m_lcell k), lenE; [reflexivity|lia|lia|now rewrite lk].
  - rewrite (m_lcell k), lenE; [reflexivity|lia|lia|now rewrite lk].
  - rewrite (m_lcell k), lenE; [reflexivity|lia|lia|now rewrite lk].
Qed.
Lemma no_carrier0 : forall j A, len E0 <= j -> lookup (app_ctx E0 D) j = Some A -> plain_entry A = true.
Proof. intros j A l lk. exact (data_entry first q E0 D j A ok l lk). Qed.
Lemma no_carrier_m : forall j A, len (map_ctx m E0) <= j -> lookup (app_ctx (map_ctx m E0) (map_ctx m D)) j = Some A -> plain_entry A = true.
Proof. intros j A l lk. exact (data_entry first q _ _ j A (map_data_ok _ _ _ _ ok) l lk). Qed.
Lemma m_ucx : ctx_in E = true -> map_ctx m (ucx_d structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q ix E (len E0)) = ucx_d structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q mix mE (len E0).
Proof.
  intros sc. pose proof (signature_any structure (same_head eq_name) (Kernel.multimap (N := N)) _ _ _ sig0) as sg. pose proof (ctx_in_app E0 D sc) as sc0. pose proof m_gen_sub as gs.
  pose proof no_carrier0 as nc0. pose proof no_carrier_m as ncm. pose proof lenE as le.
  unfold ucx_d. rewrite (m_fold_ctx _ (fun k => match lookup mE k with
    | Some star => if first then arr star (at_head structure s_form first q k mix (ids q)) (var k) else arr star (var k) (at_head structure s_form first q k mix (ids q))
    | Some A => if first then comp_ty structure rule (same_head eq_name) (Kernel.multimap (N := N)) q mE k A (gen_sub structure first q mix mE) (ids (len mE)) (uh mE q) (uh mE q)
                else comp_ty structure rule (same_head eq_name) (Kernel.multimap (N := N)) q mE k A (ids (len mE)) (gen_sub structure first q mix mE) (uh mE q) (uh mE q)
    | None => star end)), mE_is; [reflexivity|].
  intros k ink. apply in_seq in ink. destruct (below0 k ink) as [A lk]. pose proof q_le as qle.
  rewrite (lookup_E k ltac:(lia)), (lookup_mE k ltac:(lia)), lk. cbn [option_map].
  assert (hm : forall k', sort_at q E0 k' = true -> map_tm m (uh E q k') = uh mE q k') by (intros; unfold uh; now rewrite lenE).
  assert (hc : forall k', q <= k' < len E0 -> lookup E0 k' <> Some star -> map_tm m (uh E q k') = uh mE q k') by (intros; unfold uh; now rewrite lenE).
  destruct A as [|B a b gA|B a b].
  - assert (se : sort_entry q E0 k = true) by (unfold sort_entry; rewrite lk, (proj2 (Nat.leb_le q k) ltac:(lia)); reflexivity).
    pose proof (m_form k (ids q) se (ids_len q)) as fm. rewrite map_ids in fm.
    destruct first; change (map_ty m (arr star ?x ?y)) with (arr star (map_tm m x) (map_tm m y)); now rewrite fm.
  - assert (g : entry_guard structure (same_head eq_name) (Kernel.multimap (N := N)) q E0 k (arrg B a b gA)) by (repeat split; auto; [lia|discriminate]).
    destruct gA; destruct first; rewrite (comp_ty_app _ _ _ (same_head_sound eq_name eq_sound) _ E0 D nc0) by lia; rewrite (k_comp_ty q E0 _ _ _ _ _ _ sg sc0 hm k _ g hc), gs, map_ids;
      unfold mE in *; rewrite (comp_ty_app _ _ _ (same_head_sound eq_name eq_sound) _ (map_ctx m E0) (map_ctx m D) ncm) by (rewrite map_len; lia); now rewrite le.
  - assert (g : entry_guard structure (same_head eq_name) (Kernel.multimap (N := N)) q E0 k (eqv B a b)) by (repeat split; auto; [lia|discriminate]).
    destruct first; rewrite (comp_ty_app _ _ _ (same_head_sound eq_name eq_sound) _ E0 D nc0) by lia; rewrite (k_comp_ty q E0 _ _ _ _ _ _ sg sc0 hm k _ g hc), gs, map_ids;
      unfold mE in *; rewrite (comp_ty_app _ _ _ (same_head_sound eq_name eq_sound) _ (map_ctx m E0) (map_ctx m D) ncm) by (rewrite map_len; lia); now rewrite le.
Qed.
Lemma m_st_at b iy s r : kernel_rows eq_name (structure b) (map_data m iy) = Some r -> sub_len s = len (arity r) ->
  map_tm m (former (structure b) iy s) = former (structure b) (map_data m iy) (map_sub m s).
Proof.
  intros found length. change (map_tm m (former (structure b) iy s)) with (put_tm (tm_image m (structure b) iy (map_data m iy)) (map_sub m s)).
  rewrite (separate_itself KT defs (structure b) iy (map_data m iy) r apart found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m s). now rewrite compose_ids.
Qed.
Section Unit.
Variables (rest : Data H) (G : Ctx H) (g : Sub H) (prem : list (premise H)) (C : Ty H).
Hypothesis fr : framed q E rest = Some (G, g, prem, C).
Let ixf := d_ctx E0 [] (d_ctx D [] rest).
Let L := place E G g (lift_sub_d structure first q ix E (len E0)).
Let mL := place mE (map_ctx m G) (map_sub m g) (lift_sub_d structure first q mix mE (len E0)).
Let U0 := instantiate G (sub_len g) g (ucx_d structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q ix E (len E0)).
Let nv := len G + (len E - sub_len g).
Lemma m_fr : framed q mE (map_data m rest) = Some (map_ctx m G, map_sub m g, map (map_premise m) prem, map_ty m C).
Proof. rewrite <- mE_is. exact (map_framed m _ _ _ _ _ _ _ fr). Qed.
Lemma mL_is : map_sub m L = mL. Proof. unfold L, mL. now rewrite map_place, m_lift_sub, mE_is. Qed.
Lemma mixf : map_data m ixf = d_ctx (map_ctx m E0) [] (d_ctx (map_ctx m D) [] (map_data m rest)). Proof. reflexivity. Qed.
Lemma m_nv : len (map_ctx m G) + (len mE - sub_len (map_sub m g)) = nv. Proof. unfold nv. now rewrite map_len, map_sub_len, lenE. Qed.
Lemma unit_row : kernel_rows eq_name (structure (mk_st s_unit first q 0)) ixf = Some (mk_row (is_ctx E :: prem) (extend U0 (subst_ty C L)) C).
Proof. exact (unit_rows_at first q E0 D rest G g prem C 0 ok fr). Qed.
Lemma unit_row_m : ctx_in E = true -> kernel_rows eq_name (structure (mk_st s_unit first q 0)) (map_data m ixf) =
  Some (map_row m (mk_row (is_ctx E :: prem) (extend U0 (subst_ty C L)) C)).
Proof.
  intros sc. pose proof (m_ucx sc) as mu. pose proof mL_is as ml.
  rewrite mixf, (unit_rows_at first q _ _ _ _ _ _ _ 0 (map_data_ok _ _ _ _ ok) m_fr). cbn [Nat.eqb].
  unfold map_row, mk_row. cbn [premises arity result map map_premise]. fold mE mix. rewrite len0, mE_is.
  change (map_ctx m (extend U0 (subst_ty C L))) with (extend (map_ctx m U0) (map_ty m (subst_ty C L))). unfold U0.
  rewrite map_instantiate, mu, map_subst, ml, map_sub_len. reflexivity.
Qed.
Lemma lift_len : sub_len (lift_sub_d structure first q ix E (len E0)) = len (ucx_d structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q ix E (len E0)).
Proof. unfold lift_sub_d, ucx_d. now rewrite fold_sub_len, fold_ctx_len, ids_len. Qed.
Lemma E_le_ucx : len E <= len (ucx_d structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q ix E (len E0)).
Proof. unfold ucx_d. rewrite fold_ctx_len. lia. Qed.
Theorem data_rows_unit kd i r : kd = s_unit \/ kd = s_unit_beta -> ctx_in E = true ->
  kernel_rows eq_name (structure (mk_st kd first q i)) ixf = Some r ->
  kernel_rows eq_name (structure (mk_st kd first q i)) (map_data m ixf) = Some (map_row m r).
Proof.
  intros kd' sc found. pose proof (unit_row_m sc) as um. pose proof (m_ucx sc) as mu. pose proof mL_is as ml. pose proof m_nv as mn.
  pose proof q_le as ql. pose proof lift_len as ll. pose proof E_le_ucx as eu. assert (qE : q <= len E) by (unfold E; rewrite len_app; lia). pose proof (framed_len _ _ _ _ _ _ _ fr qE) as fl.
  destruct kd' as [->| ->].
  - revert found. unfold ixf. rewrite (unit_rows_at first q E0 D rest G g prem C i ok fr).
    destruct (Nat.eqb_spec i 0) as [->|]; [|discriminate]. intros [= <-]. exact um.
  - revert found. unfold ixf. rewrite (unit_beta_rows_at first q E0 D rest G g prem C i ok fr).
    destruct (Nat.eqb_spec i 0) as [->|]; [|discriminate]. intros [= <-]. fold E ix L nv ixf.
    rewrite mixf, (unit_beta_rows_at first q _ _ _ _ _ _ _ 0 (map_data_ok _ _ _ _ ok) m_fr). cbn [Nat.eqb]. fold mE mix mL.
    unfold map_row, mk_row. cbn [premises arity result map map_premise]. rewrite len0, mE_is, mn.
    change (map_ctx m (extend ?G' ?A)) with (extend (map_ctx m G') (map_ty m A)).
    change (map_ty m (eqv ?A ?t ?u)) with (eqv (map_ty m A) (map_tm m t) (map_tm m u)).
    rewrite map_instantiate, mE_is, map_subst, ml, map_sub_len. rewrite (m_st_at _ _ _ _ um).
    + change (map_sub m (sub_extend ?s ?t)) with (sub_extend (map_sub m s) (map_tm m t)). rewrite ml. reflexivity.
    + cbn [sub_len arity map_row mk_row map_ctx len]. rewrite map_len. unfold U0. rewrite instantiate_len by lia. f_equal. unfold L. rewrite place_len, ll. lia.
Qed.
End Unit.
(* (form), (gen) and (lift) at an index with data *)
Theorem data_rows_fgl (b : st_name) r : s_kind b = s_form \/ s_kind b = s_gen \/ s_kind b = s_lift -> s_first b = first -> s_q b = q ->
  kernel_rows eq_name (structure b) ix = Some r -> kernel_rows eq_name (structure b) (map_data m ix) = Some (map_row m r).
Proof.
  intros kd ef eq_ found. rewrite mix_is. destruct b as [kb fb qb ib]. cbn [s_kind s_first s_q] in kd, ef, eq_. subst fb qb.
  destruct kd as [k|[k|k]]; subst kb.
  - unfold ix in found. cbn [kernel_rows] in found. unfold grpd_rows in found. cbn [s_first s_q s_i s_kind] in found. rewrite ok in found. fold E in found. revert found.
    destruct (sort_entry q E0 ib) eqn:se; [|discriminate]. intros [= <-]. rewrite (row_form ib se). unfold map_row, mk_row. cbn. now rewrite m_take, mE_is.
  - unfold ix in found. cbn [kernel_rows] in found. unfold grpd_rows in found. cbn [s_first s_q s_i s_kind] in found. rewrite ok in found. fold E in found. fold ix in found. revert found.
    destruct (lookup E ib) as [B|] eqn:lk; [|discriminate]. destruct (op_entry q E ib) eqn:oe; [|discriminate]. intros [= <-].
    rewrite (row_gen ib B lk oe). unfold map_row, mk_row. cbn [premises arity result map map_premise]. now rewrite m_take, mE_is, map_subst, m_gen_sub.
  - unfold ix in found. cbn [kernel_rows] in found. unfold grpd_rows in found. cbn [s_first s_q s_i s_kind] in found. rewrite ok in found. fold E in found. fold ix in found. revert found.
    destruct (sort_entry q E0 ib) eqn:se; [|discriminate]. intros [= <-]. rewrite (row_lift ib se). unfold map_row, mk_row. cbn [premises arity result map map_premise].
    rewrite mE_is. pose proof (m_form ib (ids q) se (ids_len q)) as fm. rewrite map_ids in fm.
    destruct first; change (map_ty m (arr star ?a ?b)) with (arr star (map_tm m a) (map_tm m b)); now rewrite fm.
Qed.
End AtData.

(* All indexes *)
Theorem structure_natural_data b ix r : shows_data ix = true ->
  kernel_rows eq_name (structure b) ix = Some r -> ok_all H (with_definitions KT defs) (given r) ->
  kernel_rows eq_name (structure b) (map_data m ix) = Some (map_row m r).
Proof.
  intros sd found all. destruct ix as [|E0 ls d| | |]; try discriminate sd. destruct ls; [|discriminate sd].
  destruct d as [|D ls' rest| | |]; try discriminate sd. destruct ls'; [|discriminate sd].
  destruct b as [kd first q i].
  destruct (data_ok structure rule (same_head eq_name) (Kernel.multimap (N := N)) first q E0 D) eqn:ok.
  2:{ revert found. destruct rest; try discriminate sd; cbn [kernel_rows]; unfold grpd_rows; cbn [s_first s_q s_i s_kind]; now rewrite ok. }
  assert (sc : forall r', kernel_rows eq_name (structure (mk_st kd first q i)) (d_ctx E0 [] (d_ctx D [] rest)) = Some r' ->
    exists ps, premises r' = is_ctx (app_ctx E0 D) :: ps).
  { intros r' h. destruct kd; try (destruct (framed q (app_ctx E0 D) rest) as [[[[G g] prem] C]|] eqn:fr;
      [rewrite ?(unit_rows_at first q E0 D rest G g prem C i ok fr), ?(unit_beta_rows_at first q E0 D rest G g prem C i ok fr) in h;
       destruct (Nat.eqb i 0); [injection h as <-; eexists; reflexivity|discriminate h]|]);
    revert h; destruct rest as [|? ? ?|C [|? ? ?|? ?|? ?|? ?]|? ?|? ?]; try discriminate sd; cbn [kernel_rows]; unfold grpd_rows; cbn [s_first s_q s_i s_kind]; rewrite ok; try discriminate;
      try (fold (app_ctx E0 D); rewrite fr; discriminate);
      repeat match goal with |- context [match ?x with _ => _ end] => destruct x; try discriminate end; intros [= <-]; eexists; reflexivity. }
  destruct (sc r found) as [ps pr]. assert (ci : ctx_in (app_ctx E0 D) = true).
  { apply (premise_in (with_definitions KT defs) (given r)); [exact all|]. right. rewrite pr. now left. }
  destruct kd.
  4:{ revert found ci. destruct rest as [|? ? ?|C rest'|? ?|? ?]; try discriminate sd; intros found ci;
      [exact (data_rows_lcell first q E0 D ok i r ci found)|revert found; cbn [kernel_rows]; unfold grpd_rows; cbn [s_first s_q s_i s_kind]; now rewrite ok..]. }
  4,7: destruct (framed q (app_ctx E0 D) rest) as [[[[G g] prem] C]|] eqn:fr;
    [apply (data_rows_unit first q E0 D ok rest G g prem C fr); auto|
     revert found; destruct rest as [|? ? ?|C [|? ? ?|? ?|? ?|? ?]|? ?|? ?]; try discriminate sd; cbn [kernel_rows]; unfold grpd_rows; cbn [s_first s_q s_i s_kind]; rewrite ok; try discriminate;
     rewrite fr; discriminate].
  all: destruct rest as [|? ? ?|? ?|? ?|? ?]; try discriminate sd;
    first [apply (data_rows_fgl first q E0 D ok (mk_st _ first q i) r); auto; fail
          |revert found; cbn [kernel_rows]; unfold grpd_rows; cbn [s_first s_q s_i s_kind]; now rewrite ok].
Qed.
End Fixed.

(* The premise [structures] of [kernel_natural] *)
Theorem structures_natural b : family_natural eq_name eq_sound (structure b).
Proof.
  intros defs apart ix r found all. destruct (shows_data ix) eqn:sd.
  - exact (structure_natural_data defs apart b ix r sd found all).
  - exact (structure_natural_plain b defs apart ix r sd found all).
Qed.
End Natural.

(* So the whole kernel is natural, and definitions are conservative over it *)
Section Whole.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Theorem kernel_is_natural : natural (kernel eq_name eq_sound).
Proof. apply kernel_natural; [exact eq_refl_|intros b; exact (structures_natural eq_name eq_sound eq_refl_ b)|intros b; exact (shape_natural eq_name eq_sound eq_refl_ b)|intros p; exact (product_natural eq_name eq_sound eq_refl_ p)|intros b; exact (ConeListsNatural.cone_natural eq_name eq_sound eq_refl_ b)]. Qed.
Definition is_kernel_head (k : head N) : bool := match k with defined _ => false | _ => true end.
Lemma only_kernel_heads k ix : is_kernel_head k = false -> term_rows (head N) (kernel eq_name eq_sound) k ix = None.
Proof. now destruct k. Qed.
Definition kernel_definitions_conservative := registry_conservative (kernel eq_name eq_sound) kernel_is_natural is_kernel_head only_kernel_heads.
End Whole.
