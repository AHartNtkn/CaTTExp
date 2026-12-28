(* Unfolding definitions carries the rows of (shape) with inputs beside the
   shape (Core/ShapeInputs.v) to the rows of the unfolded index: the premise
   [shapes] of [kernel_natural] (Core/Kernel.v).

   The rows of (lift) and of its cells have index d_nil, and their arity and
   result are closed constructions: the map fixes them. These contain the free
   object ⟦Dᵏ⟧, the list former, the heads of (lift), and coherences over planar
   trees. A former is fixed when its index is: [map_at]. The index of ⟦Dᵏ⟧ is
   fixed by computation. The index of a coherence is not, as it holds the
   output of a contraction, but the row of a typed coherence certifies it
   ([index_fixed] of Core/ContractNatural.v). So the closed parts are fixed
   because they are typed, by the premise of the row: [outer_tm_fixed].
   (unit) and (unit-β) carry the type C in their index; their rows at the
   unfolded C are the unfolded rows. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Side Core.Maps Core.Definitions Core.Contract Core.ContractNatural Core.Multimap Core.MultimapNatural Core.StructureNames Core.Structures Core.ShapeInputs Core.Kernel.
Import ListNotations.

Section Natural.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation H := (head N).
Local Abbreviation KT := (kernel eq_name eq_sound).
Variable defs : @definitions H.
Hypothesis apart : separate KT defs.
Local Abbreviation m := (unfold KT defs).
Local Abbreviation T' := (with_definitions KT defs).
Local Abbreviation st := (@structure N). Local Abbreviation mm := (@multimap N). Local Abbreviation cell := (@rule N). Local Abbreviation sh := (@shape N).

(* A former whose row is found at the mapped index is mapped to itself there *)
Lemma map_at k ix r s : term_rows H KT k (map_data m ix) = Some r -> sub_len s = len (arity r) ->
  map_tm m (former k ix s) = former k (map_data m ix) (map_sub m s).
Proof.
  intros found length. change (map_tm m (former k ix s)) with (put_tm (tm_image m k ix (map_data m ix)) (map_sub m s)).
  rewrite (separate_itself KT defs k ix (map_data m ix) r apart found). cbn [put_tm].
  rewrite map_sub_len, length, Nat.eqb_refl. cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm].
  rewrite <- length, <- (map_sub_len m s). now rewrite compose_ids.
Qed.

(* Terms whose formers are coherences, or have a fixed index and are no definition *)
Fixpoint outer_tm (t : Tm H) : Prop := match t with
  | var _ => True | coh _ _ s => outer_sub s
  | former k ix s => (k = cell plain_name \/ (map_data m ix = ix /\ (ix = d_nil -> defs k = None))) /\ outer_sub s end
with outer_sub (s : Sub H) : Prop := match s with sub_empty => True | sub_extend s t => outer_sub s /\ outer_tm t end.
Fixpoint outer_ty (A : Ty H) : Prop := match A with
  | star => True | arrg B t u _ | eqv B t u => outer_ty B /\ outer_tm t /\ outer_tm u end.
Fixpoint outer_ctx (G : Ctx H) : Prop := match G with empty => True | extend G A => outer_ctx G /\ outer_ty A end.

Lemma rule_free : defs (cell plain_name) = None.
Proof. destruct (some_row eq_name eq_sound) as [iy [r' here]]. exact (proj1 apart _ _ _ here). Qed.
Lemma rowsT ix : term_rows H T' (cell plain_name) ix = coh_rows_with cell (same_head eq_name) in_patterns (accept eq_name) plain_name ix.
Proof. cbn [term_rows with_definitions]. now rewrite rule_free. Qed.
Lemma cell_image c ix0 ix r : coh_rows_with cell (same_head eq_name) in_patterns (accept eq_name) c ix = Some r ->
  tm_image m (cell c) ix0 ix = Some (len (arity r), former (cell c) ix (ids (len (arity r)))).
Proof. intros here. exact (separate_itself KT defs (cell c) ix0 ix r apart here). Qed.
Lemma extra_fixed k ix r s : in_patterns k = true -> term_rows H T' k ix = Some r -> sub_len s = len (arity r) ->
  map_tm m (former k ix s) = former k ix (map_sub m s).
Proof. intros e here length. destruct k as [c'|n| | | | | | | |]; try discriminate e. exact (mm_image KT multimap (fun _ _ => eq_refl) defs apart n ix r s here length). Qed.

Fixpoint outer_ctx_fixed G (d : ok_ctx H T' G) {struct d} : outer_ctx G -> map_ctx m G = G
with outer_ty_fixed G A (d : ok_ty H T' G A) {struct d} : outer_ty A -> map_ty m A = A
with outer_tm_fixed G t A (d : ok_tm H T' G t A) {struct d} : outer_tm t -> map_tm m t = t
with outer_sub_fixed G s D (d : ok_sub H T' G s D) {struct d} : outer_sub s -> map_sub m s = s.
Proof.
  - destruct d as [|G A wG wA]; [reflexivity|]. intros [h1 h2]. change (extend (map_ctx m G) (map_ty m A) = extend G A).
    now rewrite (outer_ctx_fixed _ wG h1), (outer_ty_fixed _ _ wA h2).
  - destruct d as [G|G A t u ? a b c|G A t u a b c|G A t u g ? a b c]; cbn [outer_ty]; [reflexivity|..]; intros (h1 & h2 & h3).
    + change (arr (map_ty m A) (map_tm m t) (map_tm m u) = arr A t u). now rewrite (outer_ty_fixed _ _ a h1), (outer_tm_fixed _ _ _ b h2), (outer_tm_fixed _ _ _ c h3).
    + change (eqv (map_ty m A) (map_tm m t) (map_tm m u) = eqv A t u). now rewrite (outer_ty_fixed _ _ a h1), (outer_tm_fixed _ _ _ b h2), (outer_tm_fixed _ _ _ c h3).
    + change (arrg (map_ty m A) (map_tm m t) (map_tm m u) (S g) = arrg A t u (S g)). now rewrite (outer_ty_fixed _ _ a h1), (outer_tm_fixed _ _ _ b h2), (outer_tm_fixed _ _ _ c h3).
  - destruct d as [|G D A t u s pas pc pt side wd ty args|G k ix r s found all args]; [reflexivity|..].
    + cbn [outer_tm]. intros h. destruct (straight_deep m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [fty [_ [cx _]]].
      pose proof (deep_ok_ctx T' D wd pc) as dc. pose proof (deep_ok_ty T' D _ ty pt) as dt.
      change (coh (map_ctx m D) (map_ty m (arr A t u)) (map_sub m s) = coh D (arr A t u) s). rewrite (cx D dc), (fty _ dt), (outer_sub_fixed _ _ _ args h). reflexivity.
    + cbn [outer_tm]. intros [which h]. pose proof (proj2 (sub_scope H T' _ _ _ args)) as length.
      assert (fix_ix : map_data m ix = ix /\ term_rows H KT k ix = Some r).
      { destruct which as [->|[fx nd]].
        - rewrite rowsT in found. split; [|cbn [term_rows kernel kernel_rows]; exact found].
          exact (proj1 (@index_fixed H cell (same_head eq_name) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) (accept eq_name) in_patterns m ix r found
            (@typed_all H cell (same_head eq_name) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) (accept eq_name) in_patterns m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) cell_image T' rowsT extra_fixed _ all))).
        - split; [exact fx|]. cbn [term_rows with_definitions] in found. destruct (defs k) eqn:dk; [|exact found].
          destruct ix; try discriminate found. discriminate (nd eq_refl). }
      destruct fix_ix as [fx row]. rewrite <- fx in row. rewrite (map_at k ix r s row length), fx. now rewrite (outer_sub_fixed _ _ _ args h).
  - destruct d as [|G s D t A a b]; [reflexivity|]. intros [h1 h2].
    change (sub_extend (map_sub m s) (map_tm m t) = sub_extend s t). now rewrite (outer_sub_fixed _ _ _ a h1), (outer_tm_fixed _ _ _ b h2).
Qed.

(* Lists *)
Lemma outer_fold ts : forall s, outer_sub s -> Forall outer_tm ts -> outer_sub (fold_left sub_extend ts s).
Proof. induction ts as [|t ts IH]; intros s h all; cbn; [exact h|]. inversion all; subst. apply IH; [split|]; assumption. Qed.
Lemma outer_sl ts : Forall outer_tm ts -> outer_sub (sl ts). Proof. now apply outer_fold. Qed.
Lemma outer_cx_from As : forall G, outer_ctx G -> Forall outer_ty As -> outer_ctx (fold_left extend As G).
Proof. induction As as [|A As IH]; intros G h all; cbn; [exact h|]. inversion all; subst. apply IH; [split|]; assumption. Qed.
Lemma outer_cx As : Forall outer_ty As -> outer_ctx (cx As). Proof. now apply outer_cx_from. Qed.
Lemma fix_fold ts : forall s, map_sub m (fold_left sub_extend ts s) = fold_left sub_extend (map (map_tm m) ts) (map_sub m s).
Proof. induction ts as [|t ts IH]; intros s; cbn; [reflexivity|]. apply IH. Qed.
Lemma fix_cx_from As : forall G, map_ctx m (fold_left extend As G) = fold_left extend (map (map_ty m) As) (map_ctx m G).
Proof. induction As as [|A As IH]; intros G; cbn; [reflexivity|]. apply IH. Qed.
Lemma fix_cx As : Forall (fun A => map_ty m A = A) As -> map_ctx m (cx As) = cx As.
Proof. intros all. unfold cx. rewrite fix_cx_from. f_equal. rewrite <- (map_id As) at 2. apply map_ext_Forall. exact all. Qed.
Lemma fix_sl ts : Forall (fun t => map_tm m t = t) ts -> map_sub m (sl ts) = sl ts.
Proof. intros all. unfold sl. rewrite fix_fold. f_equal. rewrite <- (map_id ts) at 2. apply map_ext_Forall. exact all. Qed.
Lemma sl_len ts : sub_len (@sl H ts) = length ts.
Proof. unfold sl. enough (e : forall s, sub_len (fold_left sub_extend ts s) = sub_len s + length ts) by (rewrite e; reflexivity).
  induction ts as [|t ts IH]; intros s; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma cx_len As : len (@cx H As) = length As.
Proof. unfold cx. enough (e : forall G, len (fold_left extend As G) = len G + length As) by (rewrite e; reflexivity).
  induction As as [|A As IH]; intros G; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma outer_vars l : Forall outer_tm (map (@var H) l). Proof. apply Forall_map, Forall_forall. now intros. Qed.
Lemma fix_vars l : Forall (fun t => map_tm m t = t) (map (@var H) l). Proof. apply Forall_map, Forall_forall. now intros. Qed.
Lemma outer_ids n : outer_sub (@ids H n). Proof. induction n; cbn; auto. Qed.

(* Multimaps *)
Lemma outer_mm n s : outer_sub s -> outer_tm (former (mm n) d_nil s).
Proof. intros h. split; [right; split; [reflexivity|intros _; exact (mm_free KT mm (fun _ _ => eq_refl) defs apart n)]|exact h]. Qed.
Lemma outer_sub_rev vs : outer_sub (@sub_rev H vs). Proof. induction vs; cbn; auto. Qed.
Lemma outer_objlist vs : outer_tm (objlist mm vs).
Proof. destruct vs as [|v [|w vs]]; [apply outer_mm; exact I|exact I|apply outer_mm, outer_sub_rev]. Qed.
Lemma outer_lst ts : Forall outer_tm ts -> outer_tm (lst mm ts).
Proof. intros all. destruct ts as [|t [|u ts]]; [apply outer_mm; exact I|now inversion all|apply outer_mm, outer_sl, all]. Qed.
Lemma fix_objlist vs : map_tm m (objlist mm vs) = objlist mm vs. Proof. exact (objlist_fixed KT mm (fun _ _ => eq_refl) defs apart vs). Qed.
Lemma outer_hom vs z : outer_ty (hom mm vs z). Proof. split; [exact I|split; [apply outer_objlist|exact I]]. Qed.
Lemma fix_hom vs z : map_ty m (hom mm vs z) = hom mm vs z.
Proof. change (arr star (map_tm m (objlist mm vs)) (var z) = hom mm vs z). now rewrite fix_objlist. Qed.

(* Globes *)
Lemma outer_gty P g b i : outer_ty P -> outer_ty (gty P g b i). Proof. intros h. induction i; cbn; auto. Qed.
Lemma fix_gty P g b i : map_ty m P = P -> map_ty m (gty P g b i) = gty P g b i.
Proof.
  intros h. induction i as [|i IH]; [exact h|]. destruct g as [|g].
  - change (arr (map_ty m (gty P 0 b i)) (var (b + 2 * i)) (var (b + 2 * i + 1)) = gty P 0 b (S i)). now rewrite IH.
  - change (arrg (map_ty m (gty P (S g) b i)) (var (b + 2 * i)) (var (b + 2 * i + 1)) (S g) = gty P (S g) b (S i)). now rewrite IH.
Qed.
Lemma globe_all (Q : Ty H -> Prop) P g b l : (forall i, Q (gty P g b i)) -> Forall Q (globe P g b l).
Proof.
  intros h. unfold globe. apply Forall_app. split; [|constructor; auto].
  apply Forall_forall. intros x hx. apply in_flat_map in hx as (i & _ & hx). destruct hx as [<-|[<-|[]]]; apply h.
Qed.
Lemma repeat_all (Q : Ty H -> Prop) n : Q star -> Forall Q (repeat star n).
Proof. intros h. apply Forall_forall. intros x hx. apply repeat_spec in hx as ->. exact h. Qed.

(* The free objects *)
Lemma fix_disk_sig k : map_ctx m (disk_sig mm k) = disk_sig mm k.
Proof. apply fix_cx. constructor; [reflexivity|]. apply globe_all. intros i. apply fix_gty, fix_hom. Qed.
Lemma outer_st b k : outer_tm (former (st b) (d_ctx (disk_sig mm k) [] d_nil) sub_empty).
Proof. split; [right; split; [change (d_ctx (map_ctx m (disk_sig mm k)) [] d_nil = d_ctx (disk_sig mm k) [] d_nil); now rewrite fix_disk_sig|discriminate]|exact I]. Qed.
Lemma outer_disk k : outer_tm (disk st mm k). Proof. apply outer_st. Qed.
Lemma outer_dgen k j : outer_tm (dgen st mm k j). Proof. apply outer_st. Qed.

(* Coherences *)
Lemma outer_coh D A s : outer_sub s -> outer_tm (coh_ cell D A s).
Proof. intros h. unfold coh_, coherence. destruct (option_map _ (contract _ _ D)) as [[[G k] l]|]; cbn; [split; [left; reflexivity|]|]; exact h. Qed.
Lemma outer_restr a c k f e : outer_tm f -> outer_tm (restr st mm cell a c k f e).
Proof.
  intros hf. apply outer_coh, outer_sl. unfold outer_objs, gens_at.
  apply Forall_app; split; [apply Forall_app; split; [apply outer_vars|]; constructor; [apply outer_disk|apply outer_vars]|].
  apply Forall_app; split; [constructor; [exact I|constructor; [exact hf|constructor]]|].
  apply Forall_map, Forall_forall. intros. apply outer_dgen.
Qed.
Lemma outer_nth n ks : Forall outer_tm ks -> outer_tm (nth n ks (@var H 0)).
Proof. intros all. destruct (nth_in_or_default n ks (var 0)) as [h| ->]; [exact (proj1 (Forall_forall _ _) all _ h)|exact I]. Qed.
Lemma outer_mty a c : outer_ty (mty mm a c). Proof. split; [exact I|split; [apply outer_objlist|exact I]]. Qed.
Lemma outer_kappa k a c f e ks : outer_tm f -> Forall outer_tm ks -> outer_ty (kappa_ty st mm cell k a c f e ks).
Proof.
  intros hf hk. unfold kappa_ty. destruct (lvl k e) as [|j].
  - split; [apply outer_gty, outer_mty|split; [apply outer_restr, hf|exact I]].
  - split; [apply outer_gty, outer_mty|split; [|exact I]].
    assert (rest : Forall outer_tm (flat_map (fun i =>
          [restr st mm cell a c k f (2 * i); var (S (a + c) + 2 * i); nth (2 * i) ks (var 0);
           restr st mm cell a c k f (2 * i + 1); var (S (a + c) + 2 * i + 1); nth (2 * i + 1) ks (var 0)]) (seq 0 (S j)))).
    { apply Forall_forall. intros x hx. apply in_flat_map in hx as (i & _ & hx).
      destruct hx as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; first [apply outer_restr, hf|exact I|apply outer_nth, hk]. }
    destruct (Nat.eqb c 0); unfold move_at; apply outer_coh, outer_sl; apply Forall_app; (split; [|constructor; [apply outer_restr, hf|constructor]]);
      apply Forall_app; (split; [|exact rest]); [constructor; [apply outer_objlist|constructor; [exact I|constructor]]|apply outer_vars].
Qed.
Lemma outer_fmap k a c : outer_ty (fmap st mm k a c).
Proof. split; [exact I|split; [|exact I]]. apply outer_lst. unfold outer_objs. apply Forall_app; split; [apply outer_vars|]. constructor; [apply outer_disk|apply outer_vars]. Qed.
Lemma fix_alpha k a c : map_ctx m (alpha_ctx mm k a c) = alpha_ctx mm k a c.
Proof.
  apply fix_cx, Forall_app. split; [apply repeat_all; reflexivity|]. apply globe_all. intros i. apply fix_gty.
  change (arr star (map_tm m (XY mm a c)) (var (a + c)) = mty mm a c). unfold XY. now rewrite fix_objlist.
Qed.

(* The heads of (lift) *)
Lemma lift_row k a c : term_rows H KT (sh (sh_lift k a c)) d_nil = Some {| premises := []; arity := alpha_ctx mm k a c; result := fmap st mm k a c |}.
Proof. reflexivity. Qed.
Lemma cell_row k a c e : e < n_cells k -> { r | term_rows H KT (sh (sh_cell k a c e)) d_nil = Some r /\ arity r = alpha_ctx mm k a c }.
Proof. intros lt. cbn [term_rows kernel kernel_rows sh_rows]. rewrite (proj2 (Nat.ltb_lt _ _) lt). eexists. split; reflexivity. Qed.
Lemma ids_alpha k a c : sub_len (@ids H (len (alpha_ctx mm k a c))) = len (alpha_ctx mm k a c). Proof. apply ids_len. Qed.
Lemma fix_lift k a c : map_tm m (lift_tm mm sh k a c) = lift_tm mm sh k a c.
Proof.
  unfold lift_tm. rewrite (map_at _ d_nil _ _ (lift_row k a c)); [|apply ids_alpha]. cbn [map_data].
  f_equal. apply (map_ids m).
Qed.
Lemma fix_lcell k a c e : e < n_cells k -> map_tm m (lcell mm sh k a c e) = lcell mm sh k a c e.
Proof.
  intros lt. destruct (cell_row k a c e lt) as [r [row ar]]. unfold lcell. rewrite (map_at _ d_nil _ _ row); [|rewrite ar; apply ids_alpha]. cbn [map_data].
  f_equal. apply (map_ids m).
Qed.
Lemma outer_lift k a c : outer_tm (lift_tm mm sh k a c).
Proof. split; [right; split; [reflexivity|intros _; exact (proj1 apart _ _ _ (lift_row k a c))]|apply outer_ids]. Qed.
Lemma outer_lcell k a c e : e < n_cells k -> outer_tm (lcell mm sh k a c e).
Proof. intros lt. destruct (cell_row k a c e lt) as [r [row _]]. split; [right; split; [reflexivity|intros _; exact (proj1 apart _ _ _ row)]|apply outer_ids]. Qed.
Lemma fix_lift_sub k a c : map_sub m (lift_sub mm sh k a c) = lift_sub mm sh k a c.
Proof.
  apply fix_sl. apply Forall_app. split; [apply fix_vars|]. constructor; [apply fix_lift|]. apply Forall_map, Forall_forall.
  intros e he. apply in_seq in he. apply fix_lcell. lia.
Qed.
Lemma outer_unit_ctx k a c : outer_ctx (unit_ctx st mm cell k a c).
Proof.
  apply outer_cx. apply Forall_app; split; [apply repeat_all; exact I|].
  apply Forall_app; split; [apply globe_all; intros i; apply outer_gty, outer_mty|].
  apply Forall_app; split; [constructor; [apply outer_fmap|constructor]|].
  apply Forall_map, Forall_forall. intros e _. apply outer_kappa; [exact I|apply Forall_map, Forall_forall; now intros].
Qed.
Lemma lift_sub_len k a c : sub_len (lift_sub mm sh k a c) = len (unit_ctx st mm cell k a c).
Proof.
  unfold lift_sub, unit_ctx, alpha_ctx. rewrite sl_len, !cx_len, !length_app, !length_map, !length_seq, ?cx_len, ?length_app. cbn [length]. lia.
Qed.
End Natural.

Theorem shape_natural {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true) b :
  family_natural eq_name eq_sound (shape b).
Proof.
  intros defs apart ix r found all. cbn [kernel_rows] in found |- *.
  destruct b as [k a c|k a c e|k a c|k a c]; destruct ix as [|G ms d|C [| | | |]|t d|s d]; cbn [sh_rows] in found; try discriminate found.
  - injection found as <-. inversion all as [|? ? one _]; subst. inversion one as [|? ? wc wt| |]; subst.
    unfold map_row. cbn [premises arity result map map_data].
    rewrite (fix_alpha eq_name eq_sound defs apart), (outer_ty_fixed eq_name eq_sound eq_refl_ defs apart _ _ wt (outer_fmap eq_name eq_sound defs apart k a c)). reflexivity.
  - destruct (Nat.ltb e (n_cells k)) eqn:lt; [|discriminate found]. injection found as <-. inversion all as [|? ? one _]; subst. inversion one as [|? ? wc wt| |]; subst.
    unfold map_row. cbn [premises arity result map map_data sh_rows]. rewrite lt.
    rewrite (fix_alpha eq_name eq_sound defs apart), (outer_ty_fixed eq_name eq_sound eq_refl_ defs apart _ _ wt); [reflexivity|].
    apply (outer_kappa eq_name eq_sound defs apart); [apply (outer_lift eq_name eq_sound defs apart)|]. apply Forall_map, Forall_forall. intros e' he. apply in_seq in he. apply (outer_lcell eq_name eq_sound defs apart). apply Nat.ltb_lt in lt. lia.
  - injection found as <-. inversion all as [|? ? _ rest]; subst. inversion rest as [|? ? one _]; subst. inversion one as [|? ? wc wt| |]; subst.
    change (map_data (unfold _ defs) (d_ty C d_nil)) with (d_ty (map_ty (unfold (kernel eq_name eq_sound) defs) C) d_nil). cbn [sh_rows]. unfold map_row. cbn [premises arity result map map_premise]. change (map_ctx ?mm (extend ?G ?A)) with (extend (map_ctx mm G) (map_ty mm A)). rewrite map_subst.
    rewrite (outer_ctx_fixed eq_name eq_sound eq_refl_ defs apart _ wc (outer_unit_ctx eq_name eq_sound defs apart k a c)), (fix_lift_sub eq_name eq_sound defs apart). reflexivity.
  - injection found as <-. inversion all as [|? ? _ rest]; subst. inversion rest as [|? ? one _]; subst. inversion one as [|? ? wc wt| |]; subst.
    change (map_data (unfold _ defs) (d_ty C d_nil)) with (d_ty (map_ty (unfold (kernel eq_name eq_sound) defs) C) d_nil). cbn [sh_rows]. unfold map_row. cbn [premises arity result map map_premise]. change (map_ctx ?mm (extend ?G ?A)) with (extend (map_ctx mm G) (map_ty mm A)). cbn zeta.
    change (map_ty (unfold _ defs) (eqv ?A ?t ?u)) with (eqv (map_ty (unfold (kernel eq_name eq_sound) defs) A) (map_tm (unfold (kernel eq_name eq_sound) defs) t) (map_tm (unfold (kernel eq_name eq_sound) defs) u)).
    rewrite (map_at eq_name eq_sound defs apart _ _ {| premises := [is_ty (unit_ctx structure multimap rule k a c) (map_ty (unfold (kernel eq_name eq_sound) defs) C)];
       arity := extend (unit_ctx structure multimap rule k a c) (subst_ty (map_ty (unfold (kernel eq_name eq_sound) defs) C) (lift_sub multimap shape k a c));
       result := map_ty (unfold (kernel eq_name eq_sound) defs) C |}); [|reflexivity|].
    2: { cbn [arity len sub_len]. now rewrite lift_sub_len. }
    change (map_data ?mm (d_ty ?C d_nil)) with (d_ty (map_ty mm C) d_nil). change (map_sub ?mm (sub_extend ?s ?t)) with (sub_extend (map_sub mm s) (map_tm mm t)).
    change (map_tm ?mm (var ?i)) with (@var (head N) i).
    rewrite !map_subst, (fix_lift_sub eq_name eq_sound defs apart), (fix_alpha eq_name eq_sound defs apart).
    rewrite (outer_ctx_fixed eq_name eq_sound eq_refl_ defs apart _ wc (outer_unit_ctx eq_name eq_sound defs apart k a c)). reflexivity.
Qed.
