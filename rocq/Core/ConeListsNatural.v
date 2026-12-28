(* Unfolding definitions carries the rows of cones on lists (Core/ConeLists.v)
   to the rows of the unfolded index: the premise [cones] of [kernel_natural]
   (Core/Kernel.v).

   The index is d_ctx E [] d_nil, or d_ctx E [] (d_ty C d_nil) for (unit) and
   (unit-β), and every row is computed from the operations of E. The map keeps
   them: an operation ⟪L⃗, W, R⃗⟫ → T goes to ⟪m L⃗, W, m R⃗⟫ → m T ([ops_map]). A
   source that is a list is a list former, which the map fixes, since its row is
   found at d_nil; that needs the entry to be typed, which the premise
   [is_ctx E] gives. The heads of the rows go to themselves at the mapped index
   ([map_at]), and so does the coherence υ_d ∘ ⟪L⃗, f, R⃗⟫ over its planar tree,
   because it is typed: in the result of the cell, by the first premise of the
   row, and in the context of (unit), by its premise [is_ty]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Maps Core.Definitions Core.Contract Core.Multimap Core.Kernel.
From CaTTExp Require Core.BrepNatural Core.ShapeNatural Core.ContractNatural Core.MultimapNatural Core.Brep.
From CaTTExp Require Import Core.ConeLists.
Import ListNotations.

Section Natural.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation H := (head N).
Local Abbreviation KT := (kernel eq_name eq_sound).
Variable defs : @definitions H.
Hypothesis apart : separate KT defs.
Local Abbreviation m := (unfold KT defs).
Local Abbreviation T' := (with_definitions KT defs).
Local Abbreviation mm := (@multimap N). Local Abbreviation cell := (@rule N). Local Abbreviation cl := (@cone_list N).
Local Abbreviation vw := (@as_multimap N).
Local Notation mt := (map_tm m). Local Notation mT := (map_ty m). Local Notation mC := (map_ctx m). Local Notation mS := (map_sub m).
Local Notation rows := (cl_rows mm vw cell cl).
Local Notation uses := (@Brep.uses_from H).
Local Notation isv := (@ConeLists.is_var H).
Local Abbreviation op := (list (Tm H) * list (Tm H) * Tm H)%type.
Definition mop (o : op) : op := match o with (l, r, T) => (map mt l, map mt r, mt T) end.

Lemma has_mm p ix : term_rows H KT (mm p) ix = mm_rows mm p ix. Proof. reflexivity. Qed.
Lemma to_coh : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s. Proof. reflexivity. Qed.

(* Lists of terms *)
Lemma map_fold ts : forall s, mS (fold_left sub_extend ts s) = fold_left sub_extend (map mt ts) (mS s).
Proof. induction ts as [|t ts IH]; intros s; cbn; [reflexivity|]. apply IH. Qed.
Lemma map_sl ts : mS (sl ts) = sl (map mt ts). Proof. unfold sl. now rewrite map_fold. Qed.
Lemma fold_len ts : forall s, sub_len (@fold_left (Sub H) (Tm H) sub_extend ts s) = sub_len s + length ts.
Proof. induction ts as [|t ts IH]; intros s; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma sl_len ts : sub_len (@sl H ts) = length ts. Proof. unfold sl. now rewrite fold_len. Qed.
Lemma map_cx_from As : forall G, mC (fold_left extend As G) = fold_left extend (map mT As) (mC G).
Proof. induction As as [|A As IH]; intros G; cbn; [reflexivity|]. apply IH. Qed.
Lemma cx_len As : forall G, len (@fold_left (Ctx H) (Ty H) extend As G) = len G + length As.
Proof. induction As as [|A As IH]; intros G; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma map_vars l : map mt (map (@var H) l) = map var l.
Proof. rewrite map_map. now apply map_ext. Qed.
Lemma map_terms_of s : terms_of (mS s) = map mt (terms_of s).
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. now rewrite IH, map_app. Qed.
Lemma stars_map n : forall G, mC (fold_left extend (repeat star n) G) = fold_left extend (repeat star n) (mC G).
Proof. intros G. rewrite map_cx_from. f_equal. induction n; cbn; congruence. Qed.

(* The list former goes to itself *)
Lemma map_lst ts : mt (lst mm ts) = lst mm (map mt ts).
Proof.
  destruct ts as [|t [|u ts]]; [|reflexivity|].
  - cbn [lst map]. exact (MultimapNatural.map_head KT defs apart (mm mm_nil) _ sub_empty eq_refl eq_refl).
  - unfold lst. cbn [map length]. rewrite length_map.
    rewrite (MultimapNatural.map_head KT defs apart (mm (mm_list (S (S (length ts)) - 2))) _ (sl (t :: u :: ts)) eq_refl).
    + now rewrite map_sl.
    + rewrite sl_len. cbn [arity len]. rewrite stars_len. cbn [length]. lia.
Qed.

(* What the cones read of a source: inputs and variables *)
Lemma var_uses q t : isv q t = true -> uses q t = true.
Proof. destruct t; cbn; try discriminate. intros e. apply Nat.eqb_eq in e as ->. apply Nat.leb_refl. Qed.
Lemma map_uses q t : uses q t = false -> uses q (mt t) = false.
Proof. exact (BrepNatural.map_uses m to_coh q t). Qed.
Lemma map_split q ts : forall l r, split_at q ts = Some (l, r) -> split_at q (map mt ts) = Some (map mt l, map mt r).
Proof.
  induction ts as [|t ts IH]; intros l r e; cbn in e |- *; [discriminate|].
  destruct (isv q t) eqn:v.
  - destruct t; try discriminate v. cbn [map_tm]. rewrite v.
    destruct (existsb (uses q) ts) eqn:u; [discriminate|]. injection e as <- <-.
    assert (u' : existsb (uses q) (map mt ts) = false).
    { apply not_true_iff_false. intros h. apply existsb_exists in h as [x [hx ux]]. apply in_map_iff in hx as [y [<- hy]].
      assert (uy : uses q y = false) by (apply not_true_iff_false; intros w; apply not_true_iff_false in u; apply u, existsb_exists; eauto).
      rewrite (map_uses _ _ uy) in ux. discriminate. }
    now rewrite u'.
  - destruct (uses q t) eqn:u; [discriminate|].
    pose proof (map_uses _ _ u) as u'. destruct (isv q (mt t)) eqn:v'; [rewrite (var_uses _ _ v') in u'; discriminate|].
    rewrite u'. destruct (split_at q ts) as [[l' r']|] eqn:s; [|discriminate]. injection e as <- <-. cbn. now rewrite (IH _ _ eq_refl).
Qed.
Lemma split_one q t p : split_at q [t] = Some p -> isv q t = true.
Proof. cbn. destruct (isv q t); [auto|]. destruct (uses q t); discriminate. Qed.
(* A typed source whose inputs contain the carrier *)
Lemma map_items q G Sr l r : ok_tm H T' G Sr star -> split_at q (items vw Sr) = Some (l, r) ->
  split_at q (items vw (mt Sr)) = Some (map mt l, map mt r).
Proof.
  intros d e. enough (it : items vw (mt Sr) = map mt (items vw Sr)) by (rewrite it; now apply map_split).
  destruct Sr as [i|D A s|k ix s]; [reflexivity|apply split_one in e; discriminate e|].
  assert (one : forall p, items vw (former k ix s) = [former k ix s] -> split_at q [former k ix s] = Some p -> False)
    by (intros p _ h; apply split_one in h; discriminate h).
  destruct ix; try (exfalso; exact (one _ eq_refl e)).
  destruct k as [c|p| | | | | | | |]; try (exfalso; exact (one _ eq_refl e)).
  destruct p as [n| |a b c]; try (exfalso; exact (one _ eq_refl e)); cbn [items as_multimap] in e |- *;
    inversion d as [| |? ? ? r0 ? found all args]; subst;
    rewrite (MultimapNatural.mm_image KT mm has_mm defs apart _ d_nil r0 s found (proj2 (sub_scope H T' _ _ _ args)));
    cbn [items as_multimap]; apply map_terms_of.
Qed.
Lemma map_op q G A o : ok_ty H T' G A -> op_parts vw q A = Some o -> op_parts vw q (mT A) = Some (mop o).
Proof.
  intros d e. destruct A as [|B Sr Tg g|B Sr Tg]; [discriminate| |discriminate]. destruct B, g; cbn [op_parts] in e; try discriminate.
  change (mT (arr star Sr Tg)) with (arr (@star H) (mt Sr) (mt Tg)). unfold op_parts.
  destruct (uses q Tg) eqn:u; [discriminate|]. rewrite (map_uses _ _ u).
  destruct (split_at q (items vw Sr)) as [[l r]|] eqn:s; [|discriminate]. injection e as <-.
  inversion d as [|? ? ? ? _ _ dS _| |]; subst. now rewrite (map_items q _ _ _ _ dS s).
Qed.
Lemma map_all_some (f g : nat -> option op) js : (forall j o, f j = Some o -> g j = Some (mop o)) ->
  forall os, all_some_l (map f js) = Some os -> all_some_l (map g js) = Some (map mop os).
Proof.
  intros fg. induction js as [|j js IH]; intros os e; cbn in e |- *; [now injection e as <-|].
  destruct (f j) as [o|] eqn:fj; [|discriminate]. rewrite (fg _ _ fj).
  destruct (all_some_l (map f js)) as [os'|]; [|discriminate]. injection e as <-. cbn. now rewrite (IH _ eq_refl).
Qed.
Lemma ops_map q E os : ok_ctx H T' E -> cl_ops vw q E = Some os -> cl_ops vw q (mC E) = Some (map mop os).
Proof.
  intros wE. unfold cl_ops. rewrite map_len. destruct (Nat.ltb q (len E)) eqn:lt; [|discriminate]. cbn [andb].
  destruct (lookup E q) as [[]|] eqn:lq; try discriminate. rewrite (map_lookup m E q star lq). cbn [map_ty].
  apply map_all_some. intros j o. destruct (lookup E j) as [A|] eqn:lj; [|discriminate]. rewrite (map_lookup m E j A lj).
  destruct (lookup_ok H T' E j A wE lj) as [D [[[_ dA] _] _]]. now apply (map_op q D).
Qed.

Lemma m_eqv A t u : mT (eqv A t u) = eqv (mT A) (mt t) (mt u). Proof. reflexivity. Qed.
Lemma m_arr A t u : mT (arr A t u) = arr (mT A) (mt t) (mt u). Proof. reflexivity. Qed.
Lemma m_ext G A : mC (extend G A) = extend (mC G) (mT A). Proof. reflexivity. Qed.
Lemma ops_lt q E os : cl_ops vw q E = Some os -> q < len E.
Proof. unfold cl_ops. destruct (Nat.ltb q (len E)) eqn:lt; [|discriminate]. intros _. now apply Nat.ltb_lt. Qed.
Lemma lift_len q E n os : q <= len E -> len (lift_ctx mm q E n os) = q + n + length os.
Proof. intros h. unfold lift_ctx. rewrite !cx_len, repeat_length, BrepNatural.take_len, length_map by exact h. lia. Qed.
Lemma map_lift q E n os : mC (lift_ctx mm q E n os) = lift_ctx mm q (mC E) n (map mop os).
Proof.
  unfold lift_ctx. rewrite map_cx_from, stars_map, BrepNatural.map_take. f_equal. rewrite !map_map. apply map_ext.
  intros [[l r] T]. cbn [mop]. now rewrite m_arr, map_lst, !map_app, map_vars.
Qed.

(* The heads of the rows at the mapped index *)
Local Notation at_ := (at_ cl).
Lemma map_cl b E s r : kernel_rows eq_name (cl b) (d_ctx (mC E) [] d_nil) = Some r -> sub_len s = len (arity r) ->
  mt (at_ b E s) = at_ b (mC E) (mS s).
Proof. exact (ShapeNatural.map_at eq_name eq_sound defs apart (cl b) (d_ctx E [] d_nil) r s). Qed.
Section Ops.
Variables (q : nat) (E : Ctx H) (os : list op).
Hypothesis wE : ok_ctx H T' E.
Hypothesis o : cl_ops vw q E = Some os.
Lemma lt_E : q <= len (mC E). Proof. rewrite map_len. pose proof (ops_lt _ _ _ o). lia. Qed.
Lemma map_U : mt (at_ (cl_form q) E (ids q)) = at_ (cl_form q) (mC E) (ids q).
Proof.
  rewrite <- (Maps.map_ids m q) at 2. apply (map_cl _ _ _ {| premises := [is_ctx (mC E)]; arity := Brep.take q (mC E); result := star |}).
  - cbn [kernel_rows]. unfold cl_rows. now rewrite (ops_map _ _ _ wE o).
  - cbn [arity]. now rewrite ids_len, BrepNatural.take_len by exact lt_E.
Qed.
Lemma map_G j : j < length os -> mt (at_ (cl_gen q j) E (ids q)) = at_ (cl_gen q j) (mC E) (ids q).
Proof.
  intros hj. destruct (nth_error os j) as [[[l r] T]|] eqn:nj; [|apply nth_error_None in nj; lia].
  rewrite <- (Maps.map_ids m q) at 2. apply (map_cl _ _ _ {| premises := [is_ctx (mC E)]; arity := Brep.take q (mC E);
    result := arr star (lst mm (map mt l ++ [at_ (cl_form q) (mC E) (ids q)] ++ map mt r)) (mt T) |}).
  - cbn [kernel_rows]. unfold cl_rows. now rewrite (ops_map _ _ _ wE o), nth_error_map, nj.
  - cbn [arity]. now rewrite ids_len, BrepNatural.take_len by exact lt_E.
Qed.
Lemma map_F n : mt (at_ (cl_lift q n) E (ids (q + n + length os))) = at_ (cl_lift q n) (mC E) (ids (q + n + length os)).
Proof.
  rewrite <- (Maps.map_ids m (q + n + length os)) at 2. apply (map_cl _ _ _ {| premises := [is_ctx (mC E)]; arity := lift_ctx mm q (mC E) n (map mop os);
    result := arr star (lst mm (map var (seq q n))) (at_ (cl_form q) (mC E) (ids q)) |}).
  - cbn [kernel_rows]. unfold cl_rows. now rewrite (ops_map _ _ _ wE o).
  - cbn [arity]. now rewrite ids_len, lift_len, length_map by exact lt_E.
Qed.
End Ops.

(* The coherence over the planar tree, when it is typed *)
Lemma tree_map n l r : tree mm n (map mt l) (map mt r) = tree mm n l r. Proof. unfold tree. now rewrite !length_map. Qed.
Lemma tree_ty_map n l r : tree_ty mm n (map mt l) (map mt r) = tree_ty mm n l r. Proof. unfold tree_ty. now rewrite !length_map. Qed.
Lemma map_after G B n ws l r U T f g : ok_tm H T' G (after mm cell n ws l r U T f g) B ->
  mt (after mm cell n ws l r U T f g) = after mm cell n (map mt ws) (map mt l) (map mt r) (mt U) (mt T) (mt f) (mt g).
Proof.
  unfold after. rewrite tree_map, tree_ty_map.
  assert (args : mS (sl (l ++ ws ++ [U] ++ r ++ [T; f; g])) = sl (map mt l ++ map mt ws ++ [mt U] ++ map mt r ++ [mt T; mt f; mt g]))
    by (now rewrite map_sl, !map_app).
  rewrite <- args. unfold coh_, coherence.
  destruct (option_map arranged (contract (refl_ cell) all (tree mm n l r))) as [[[G0 k] keep]|]; intros d.
  2: inversion d.
  inversion d as [| |? ? ? r0 s0 found all0 args0]; subst.
  pose proof (proj2 (sub_scope H T' _ _ _ args0)) as length.
  rewrite (ShapeNatural.rowsT eq_name eq_sound defs apart) in found.
  pose proof (proj1 (@ContractNatural.index_fixed H cell (same_head eq_name) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) (accept eq_name) in_patterns m _ r0 found
    (@ContractNatural.typed_all H cell (same_head eq_name) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) (accept eq_name) in_patterns m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)
      (ShapeNatural.cell_image eq_name eq_sound defs apart) T' (ShapeNatural.rowsT eq_name eq_sound defs apart) (ShapeNatural.extra_fixed eq_name eq_sound defs apart) _ all0))) as fx.
  rewrite <- fx in found. match goal with |- map_tm _ (former _ ?ix ?s) = _ =>
    rewrite (ShapeNatural.map_at eq_name eq_sound defs apart (cell plain_name) ix r0 s found length) end. f_equal. exact fx.
Qed.

(* The context and the substitution of (unit), as in [cl_rows] *)
Definition ucx q E n (os : list op) : Ctx H :=
  let m := length os in let ws := map var (seq q n) in let p := q + n + m in
  let U := at_ (cl_form q) E (ids q) in
  fold_left extend
    (map (fun j => match nth_error os j with
           | Some (l, r, T) => eqv (arr star (lst mm (l ++ ws ++ r)) T)
                                   (after mm cell n ws l r U T (var p) (at_ (cl_gen q j) E (ids q))) (var (q + n + j))
           | None => star end) (seq 0 m))
    (extend (lift_ctx mm q E n os) (arr star (lst mm ws) U)).
Definition lsub q E n (os : list op) : Sub H :=
  let m := length os in let p := q + n + m in let six := d_ctx E [] d_nil in
  sl (map var (seq 0 p) ++ [former (cl (cl_lift q n)) six (ids p)] ++ map (fun j => former (cl (cl_cell q n j)) six (ids p)) (seq 0 m)).
Lemma unit_row q n E C : rows (cl_unit q n) (d_ctx E [] (d_ty C d_nil)) = match cl_ops vw q E with
  | Some os => Some {| premises := [is_ctx E; is_ty (ucx q E n os) C]; arity := extend (ucx q E n os) (subst_ty C (lsub q E n os)); result := C |}
  | None => None end.
Proof. reflexivity. Qed.
Lemma unit_beta_row q n E C : rows (cl_unit_beta q n) (d_ctx E [] (d_ty C d_nil)) = match cl_ops vw q E with
  | Some os => Some {| premises := [is_ctx E; is_ty (ucx q E n os) C]; arity := extend (lift_ctx mm q E n os) (subst_ty C (lsub q E n os));
      result := eqv (subst_ty C (lsub q E n os)) (former (cl (cl_unit q n)) (d_ctx E [] (d_ty C d_nil)) (sub_extend (lsub q E n os) (var (q + n + length os))))
                    (var (q + n + length os)) |}
  | None => None end.
Proof. reflexivity. Qed.

Lemma fold_prefix As : forall G, ok_ctx H T' (fold_left extend As G) -> inhabited (ok_ctx H T' G).
Proof. induction As as [|A As IH]; intros G w; cbn in w; [now constructor|]. destruct (IH _ w) as [w']. inversion w'; subst. now constructor. Qed.
Lemma fold_typed As : forall G A, ok_ctx H T' (fold_left extend As G) -> In A As -> exists D, inhabited (ok_ty H T' D A).
Proof.
  induction As as [|B As IH]; intros G A w i; [destruct i|]. cbn in w. destruct i as [<-|i]; [|exact (IH _ _ w i)].
  destruct (fold_prefix _ _ w) as [w']. inversion w'; subst. eauto.
Qed.

Section Unit.
Variables (q n : nat) (E : Ctx H) (os : list op).
Hypothesis wE : ok_ctx H T' E.
Hypothesis o : cl_ops vw q E = Some os.
Lemma map_Cell j : j < length os -> mt (at_ (cl_cell q n j) E (ids (q + n + length os))) = at_ (cl_cell q n j) (mC E) (ids (q + n + length os)).
Proof.
  intros hj. destruct (nth_error os j) as [[[l r] T]|] eqn:nj; [|apply nth_error_None in nj; lia].
  rewrite <- (Maps.map_ids m (q + n + length os)) at 2.
  destruct (rows (cl_cell q n j) (d_ctx (mC E) [] d_nil)) as [r0|] eqn:e.
  - apply (map_cl _ _ _ r0); [exact e|]. revert e. unfold cl_rows. rewrite (ops_map _ _ _ wE o), nth_error_map, nj. cbn [option_map mop].
    intros [= <-]. cbn [arity]. now rewrite ids_len, lift_len, length_map by exact (lt_E _ _ _ o).
  - revert e. unfold cl_rows. now rewrite (ops_map _ _ _ wE o), nth_error_map, nj.
Qed.
Lemma map_ucx : ok_ctx H T' (ucx q E n os) -> mC (ucx q E n os) = ucx q (mC E) n (map mop os).
Proof.
  intros w. unfold ucx. rewrite map_cx_from, length_map, m_ext, map_lift, m_arr, map_lst, map_vars, (map_U _ _ _ wE o). f_equal.
  rewrite map_map. apply map_ext_in. intros j hj. rewrite nth_error_map.
  destruct (nth_error os j) as [[[l r] T]|] eqn:nj; [|reflexivity]. cbn [option_map mop].
  assert (i : In (eqv (arr star (lst mm (l ++ map var (seq q n) ++ r)) T)
       (after mm cell n (map var (seq q n)) l r (at_ (cl_form q) E (ids q)) T (var (q + n + length os)) (at_ (cl_gen q j) E (ids q))) (var (q + n + j)))
     (map (fun j => match nth_error os j with
           | Some (l, r, T) => eqv (arr star (lst mm (l ++ map var (seq q n) ++ r)) T)
                                   (after mm cell n (map var (seq q n)) l r (at_ (cl_form q) E (ids q)) T (var (q + n + length os)) (at_ (cl_gen q j) E (ids q))) (var (q + n + j))
           | None => star end) (seq 0 (length os)))) by (apply in_map_iff; exists j; now rewrite nj).
  destruct (fold_typed _ _ _ w i) as [D [d]]. inversion d as [| |? ? ? ? _ da _|]; subst.
  apply in_seq in hj.
  rewrite m_eqv, m_arr, map_lst, !map_app, map_vars, (map_after _ _ _ _ _ _ _ _ _ _ da), map_vars, (map_U _ _ _ wE o), (map_G _ _ _ wE o j) by lia.
  reflexivity.
Qed.
Lemma map_lsub : mS (lsub q E n os) = lsub q (mC E) n (map mop os).
Proof.
  unfold lsub. rewrite map_sl, !map_app, map_vars, length_map. cbn [map].
  pose proof (map_F _ _ _ wE o n) as hF. unfold ConeLists.at_ in hF. rewrite hF, map_map.
  erewrite (map_ext_in _ _ (seq 0 (length os))); [reflexivity|]. intros j hj. apply in_seq in hj.
  pose proof (map_Cell j ltac:(lia)) as hc. unfold ConeLists.at_ in hc. exact hc.
Qed.
Lemma ucx_len : len (ucx q E n os) = q + n + length os + 1 + length os.
Proof. unfold ucx. rewrite cx_len, length_map, length_seq. cbn [len]. rewrite lift_len by (pose proof (ops_lt _ _ _ o); lia). lia. Qed.
Lemma lsub_len : sub_len (lsub q E n os) = q + n + length os + 1 + length os.
Proof. unfold lsub. rewrite sl_len, !length_app, !length_map, !length_seq. cbn [length]. lia. Qed.
End Unit.

Lemma m_sext s t : mS (sub_extend s t) = sub_extend (mS s) (mt t). Proof. reflexivity. Qed.
Lemma m_six E : map_data m (d_ctx E [] d_nil) = d_ctx (mC E) [] d_nil. Proof. reflexivity. Qed.
Lemma m_uix E C : map_data m (d_ctx E [] (d_ty C d_nil)) = d_ctx (mC E) [] (d_ty (mT C) d_nil). Proof. reflexivity. Qed.
Lemma second_ctx a E hs : ok_all H T' (a :: is_ctx E :: hs) -> inhabited (ok_ctx H T' E).
Proof. intros w. inversion w as [|? ? _ w1]; subst. inversion w1 as [|? ? w2 _]; subst. inversion w2; subst. now constructor. Qed.
Lemma third_ctx a b D A hs : ok_all H T' (a :: b :: is_ty D A :: hs) -> inhabited (ok_ctx H T' D).
Proof. intros w. inversion w as [|? ? _ w1]; subst. inversion w1 as [|? ? _ w2]; subst. inversion w2 as [|? ? w3 _]; subst. inversion w3; subst. now constructor. Qed.
Lemma first_ty D A hs : ok_all H T' (is_ty D A :: hs) -> inhabited (ok_ty H T' D A).
Proof. intros w. inversion w as [|? ? w1 _]; subst. inversion w1; subst. now constructor. Qed.

Theorem cone_rows_natural b ix r : rows b ix = Some r -> ok_all H T' (given r) -> rows b (map_data m ix) = Some (map_row m r).
Proof.
  intros found all. destruct ix as [|E ms d|? ?|? ?|? ?]; try discriminate found. destruct ms; [|discriminate found].
  destruct d as [|? ? ?|C d|? ?|? ?]; try discriminate found; [|destruct d; try (destruct b; discriminate found)].
  - rewrite m_six. destruct b as [q|q j|q n|q n j|q n|q n]; try discriminate found; unfold cl_rows in found |- *;
      destruct (cl_ops vw q E) as [os|] eqn:o; try discriminate found.
    + injection found as <-. destruct (second_ctx _ _ _ all) as [wE]. rewrite (ops_map _ _ _ wE o).
      unfold map_row. cbn [premises arity result map map_premise]. now rewrite BrepNatural.map_take.
    + destruct (nth_error os j) as [[[l r'] T]|] eqn:nj; [|discriminate found]. injection found as <-.
      destruct (second_ctx _ _ _ all) as [wE]. rewrite (ops_map _ _ _ wE o), nth_error_map, nj. cbn [option_map mop].
      unfold map_row. cbn [premises arity result map map_premise]. rewrite BrepNatural.map_take, m_arr, map_lst, !map_app. cbn [map].
      now rewrite (map_U _ _ _ wE o).
    + injection found as <-. destruct (second_ctx _ _ _ all) as [wE]. rewrite (ops_map _ _ _ wE o).
      unfold map_row. cbn [premises arity result map map_premise]. now rewrite map_lift, m_arr, map_lst, map_vars, (map_U _ _ _ wE o).
    + destruct (nth_error os j) as [[[l r'] T]|] eqn:nj; [|discriminate found]. injection found as <-.
      destruct (second_ctx _ _ _ all) as [wE]. destruct (first_ty _ _ _ all) as [wt].
      pose proof (proj1 (nth_error_Some os j) ltac:(congruence)) as hj.
      inversion wt as [| |? ? ? ? _ da _|]; subst.
      rewrite (ops_map _ _ _ wE o), nth_error_map, nj. cbn [option_map mop]. rewrite !length_map.
      unfold map_row. cbn [premises arity result map map_premise].
      rewrite map_lift, m_eqv, m_arr, map_lst, !map_app, map_vars, (map_after _ _ _ _ _ _ _ _ _ _ da), map_vars.
      cbn [map]. now rewrite (map_U _ _ _ wE o), (map_F _ _ _ wE o), (map_G _ _ _ wE o j hj).
  - rewrite m_uix. destruct b as [q|q j|q n|q n j|q n|q n]; try discriminate found.
    + rewrite unit_row in found |- *. destruct (cl_ops vw q E) as [os|] eqn:o; [|discriminate found]. injection found as <-.
      destruct (second_ctx _ _ _ all) as [wE]. destruct (third_ctx _ _ _ _ _ all) as [wU]. rewrite (ops_map _ _ _ wE o).
      unfold map_row. cbn [premises arity result map map_premise].
      now rewrite m_ext, map_subst, (map_ucx _ _ _ _ wE o wU), (map_lsub _ _ _ _ wE o).
    + rewrite unit_beta_row in found |- *. destruct (cl_ops vw q E) as [os|] eqn:o; [|discriminate found]. injection found as <-.
      destruct (second_ctx _ _ _ all) as [wE]. destruct (third_ctx _ _ _ _ _ all) as [wU]. pose proof (ops_map _ _ _ wE o) as o'. rewrite o'.
      unfold map_row. cbn [premises arity result map map_premise].
      rewrite m_ext, m_eqv, map_subst, map_lift, (map_lsub _ _ _ _ wE o), (map_ucx _ _ _ _ wE o wU), length_map.
      set (R := {| premises := [is_ctx (mC E); is_ty (ucx q (mC E) n (map mop os)) (mT C)];
                   arity := extend (ucx q (mC E) n (map mop os)) (subst_ty (mT C) (lsub q (mC E) n (map mop os))); result := mT C |}).
      assert (fr : term_rows H KT (cl (cl_unit q n)) (map_data m (d_ctx E [] (d_ty C d_nil))) = Some R).
      { change (rows (cl_unit q n) (map_data m (d_ctx E [] (d_ty C d_nil))) = Some R). now rewrite m_uix, unit_row, o'. }
      assert (lenR : sub_len (sub_extend (lsub q E n os) (var (q + n + length os))) = len (arity R)).
      { change (S (sub_len (lsub q E n os)) = S (len (ucx q (mC E) n (map mop os)))). rewrite (lsub_len q n E os), (ucx_len q n (mC E) (map mop os) o'), length_map. reflexivity. }
      rewrite (ShapeNatural.map_at eq_name eq_sound defs apart (cl (cl_unit q n)) _ R _ fr lenR).
      now rewrite m_uix, m_sext, (map_lsub _ _ _ _ wE o).
Qed.
End Natural.

Theorem cone_natural {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true) b :
  family_natural eq_name eq_sound (cone_list b).
Proof. intros defs apart ix r found all. cbn [kernel_rows] in found |- *. exact (cone_rows_natural eq_name eq_sound eq_refl_ defs apart b ix r found all). Qed.
