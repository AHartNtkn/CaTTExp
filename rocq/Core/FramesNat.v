(* (nat) with a frame is (nat) without one, for signatures made of carriers.

   Core/Structures.v lets the displayed type C of (nat) be over a frame g : G → Γ, so that C
   may use parameters that the signature E over Γ does not have (`framed`). Here E is Γ
   followed by m carriers, for any Γ, m, G, g and C. The row at (E, g, C) is literally the row
   without a frame at the signature with the same carriers over G (`nat_row`; `natb_row` for
   (nat-β), where only the head of the (nat) term in the result differs). So every typed term of
   the rule with a frame is one of the rule without, with the same arguments and the same type
   (`nat_frame_typed`). This is about one term at a time: that the two heads can be exchanged in a
   whole derivation is not shown.

   Not here: signatures with operations or cells. Their morphisms' types name (nat) at the
   signature itself, so the two rows are equal only up to ≡ (notes/frames-are-derived.md §1). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.Brep Core.Telescope Core.StructureNames Core.Structures Core.CarrierData Core.StructuresGrpd Core.StructuresNatural Core.Kernel.
From CaTTExp Require Core.PullbackShape.
Import ListNotations.
Section Frames.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b).
Local Abbreviation H := (head N).
Local Abbreviation T := (kernel eq_name eq_sound).
Local Abbreviation rows := (kernel_rows eq_name).
Local Abbreviation nat_ := (fun q => @structure N (mk_st s_nat true q 0)).
Local Abbreviation natb := (fun q => @structure N (mk_st s_nat_beta true q 0)).

(* Γ and m carriers after it *)
Fixpoint stars (G : Ctx H) m : Ctx H := match m with 0 => G | S m => extend (stars G m) star end.
Lemma stars_len G m : len (stars G m) = len G + m.
Proof. induction m; cbn; lia. Qed.
Lemma stars_at G m j : len G <= j < len G + m -> lookup (stars G m) j = Some star.
Proof. induction m as [|m IH]; [lia|]. intros b. cbn [stars lookup]. rewrite stars_len. destruct (Nat.eqb_spec j (len G + m)); [reflexivity|]. apply IH. lia. Qed.
Lemma stars_take G m : Brep.take (len G) (stars G m) = G.
Proof. induction m as [|m IH]; cbn [stars]; [now apply StructuresNatural.take_all|]. rewrite take_snoc; [exact IH|]. rewrite stars_len. lia. Qed.
Lemma stars_ok G m : ok_ctx H T G -> ok_ctx H T (stars G m).
Proof. intros w. induction m; cbn [stars]; [exact w|]. constructor; [assumption|constructor]. Qed.
Lemma stars_instantiate Γ G g m : instantiate G (len Γ) g (stars Γ m) = stars G m.
Proof. induction m as [|m IH]; cbn [stars]; [now apply instantiate_nothing|]. rewrite instantiate_snoc by (rewrite stars_len; lia). now rewrite IH. Qed.
Lemma stars_any G m : any_signature structure (same_head eq_name) (Kernel.multimap (N := N)) true (len G) (stars G m) = true.
Proof. unfold any_signature. rewrite stars_len. apply andb_true_iff. split; [apply Nat.leb_le; lia|]. apply forallb_forall. intros j inj. apply in_seq in inj. now rewrite stars_at by lia. Qed.

(* Two copies of the carriers and the maps between them *)
Fixpoint maps (E : Ctx H) q j m : Ctx H := match m with 0 => E | S m => extend (maps E q j m) (arr star (var (q + m)) (var (j + m))) end.
Lemma maps_len E q j m : len (maps E q j m) = len E + m.
Proof. induction m; cbn; lia. Qed.
Lemma fold_stars G m (f : nat -> Ty H) : (forall k, k < m -> f (len G + k) = star) -> forall X, X = G -> fold_left (fun G k => extend G (f k)) (seq (len G) m) X = stars G m.
Proof. intros h X ->. induction m as [|m IH]; [reflexivity|]. rewrite seq_S, fold_left_app. cbn [fold_left stars]. rewrite IH by (intros; apply h; lia). now rewrite h by lia. Qed.
Lemma ncx_stars G m : ncx structure rule (same_head eq_name) (Kernel.multimap (N := N)) (len G) (stars G m) (len G + m) = maps (stars (stars G m) m) (len G) (len G + m) m.
Proof.
  unfold ncx. rewrite StructuresNatural.take_all by (rewrite stars_len; lia). replace (len G + m - len G) with m by lia.
  replace (instantiate (stars G m) (len G) (ids (len G)) (stars G m)) with (stars (stars G m) m) by (symmetry; apply stars_instantiate).
  assert (h : forall k, k <= m -> fold_left (fun X i => extend X (mor_ty structure rule (same_head eq_name) (Kernel.multimap (N := N)) (len G) (stars G m) (len G + m) i)) (seq (len G) k) (stars (stars G m) m) = maps (stars (stars G m) m) (len G) (len G + m) k); [|now apply h].
  induction k as [|k IH]; [reflexivity|]. intros le. rewrite seq_S, fold_left_app. cbn [fold_left maps]. rewrite IH by lia. f_equal.
  unfold mor_ty. rewrite stars_at by lia. repeat f_equal; lia.
Qed.
Lemma maps_instantiate Γ G g m k : sub_len g = len Γ -> k <= m ->
  instantiate G (len Γ) g (maps (stars (stars Γ m) m) (len Γ) (len Γ + m) k) = maps (stars (stars G m) m) (len G) (len G + m) k.
Proof.
  intros lg le. induction k as [|k IH]; cbn [maps].
  - assert (twice : forall X, stars (stars X m) m = stars X (m + m)). { intros X. generalize m at 2 4. intros n. induction n as [|n IHn]; cbn [stars]; [f_equal; lia|]. rewrite IHn. replace (m + S n) with (S (m + n)) by lia. reflexivity. }
    rewrite !twice. apply stars_instantiate.
  - rewrite instantiate_snoc by (rewrite maps_len, !stars_len; lia). rewrite IH by lia. f_equal.
    unfold model. rewrite maps_len, !stars_len. cbn [subst_ty subst_tm].
    assert (at_ : forall i n, i < n -> sub_lookup (extend_sub g (len G) n) (len Γ + i) = var (len G + i)) by (intros; rewrite <- lg; now apply lookup_added).
    replace (len Γ + m + k) with (len Γ + (m + k)) by lia. rewrite !at_ by lia. do 2 f_equal. lia.
Qed.
(* 1_σ *)
Lemma one_stars G m : one_sub structure rule (same_head eq_name) (Kernel.multimap (N := N)) (len G) (stars G m) (len G + m) =
  fold_left (fun s k => sub_extend s (one (var k))) (seq (len G) m) (extend_sub (ids (len G + m)) (len G) m).
Proof.
  unfold one_sub. replace (len G + m - len G) with m by lia.
  assert (e : forall k X, k <= m -> fold_left (fun (s : Sub H) i => sub_extend s (var i)) (seq (len G) k) X = extend_sub X (len G) k).
  { intros k X. induction k as [|k IH]; [reflexivity|]. intros le. rewrite seq_S, fold_left_app, IH by lia. reflexivity. }
  rewrite e by lia. set (X := extend_sub (ids (len G + m)) (len G) m). clearbody X.
  assert (h : forall k, k <= m -> fold_left (fun s i => sub_extend s (one_at structure rule (same_head eq_name) (Kernel.multimap (N := N)) (len G) (stars G m) i)) (seq (len G) k) X = fold_left (fun (s : Sub H) i => sub_extend s (one (var i))) (seq (len G) k) X); [|now apply h].
  induction k as [|k IH]; [reflexivity|]. intros le. rewrite !seq_S, !fold_left_app, IH by lia. cbn [fold_left]. unfold one_at. cbn [one_f]. now rewrite stars_at by lia.
Qed.
Lemma place_one Γ G g m : sub_len g = len Γ ->
  place (stars Γ m) G g (one_sub structure rule (same_head eq_name) (Kernel.multimap (N := N)) (len Γ) (stars Γ m) (len Γ + m)) = one_sub structure rule (same_head eq_name) (Kernel.multimap (N := N)) (len G) (stars G m) (len G + m).
Proof.
  intros lg. rewrite !one_stars. unfold place. rewrite stars_len, lg. replace (len Γ + m - len Γ) with m by lia.
  set (v := extend_sub g (len G) m).
  assert (at_ : forall i, i < m -> sub_lookup v (len Γ + i) = var (len G + i)) by (intros; unfold v; rewrite <- lg; now apply lookup_added).
  set (one_ := fun (q k : nat) (X : Sub H) => fold_left (fun s i => sub_extend s (one (var i))) (seq q k) X).
  assert (ol : forall q k X, sub_len (one_ q k X) = sub_len X + k) by (intros; unfold one_; now rewrite fold_sub_len, length_seq).
  assert (el : forall q n m, sub_len (extend_sub (@ids H q) n m) = q + m) by (intros; rewrite extend_sub_len, ids_len; reflexivity).
  change (fold_left (fun r j => sub_extend r (subst_tm (sub_lookup (one_ (len Γ) m (extend_sub (ids (len Γ + m)) (len Γ) m)) j) v)) (seq (len Γ + m) (sub_len (one_ (len Γ) m (extend_sub (ids (len Γ + m)) (len Γ) m)) - (len Γ + m))) (ids (len G + m)) = one_ (len G) m (extend_sub (ids (len G + m)) (len G) m)).
  rewrite ol, el. replace (len Γ + m + m + m - (len Γ + m)) with (m + m) by lia.
  rewrite seq_app, fold_left_app.
  assert (low : forall k q X j, j < sub_len X -> sub_lookup (one_ q k X) j = sub_lookup X j).
  { intros k q X j lt. unfold one_. induction k as [|k IH]; [reflexivity|]. rewrite seq_S, fold_left_app. cbn [fold_left sub_lookup]. fold (one_ q k X). rewrite ol. destruct (Nat.eqb_spec j (sub_len X + k)); [lia|exact IH]. }
  assert (high : forall k q X i, i < k -> sub_lookup (one_ q k X) (sub_len X + i) = one (var (q + i))).
  { intros k q X i. unfold one_. induction k as [|k IH]; [lia|]. intros lt. rewrite seq_S, fold_left_app. cbn [fold_left sub_lookup]. fold (one_ q k X). rewrite ol.
    destruct (Nat.eqb_spec (sub_len X + i) (sub_len X + k)); [do 3 f_equal; lia|apply IH; lia]. }
  assert (first : forall k, k <= m -> fold_left (fun r j => sub_extend r (subst_tm (sub_lookup (one_ (len Γ) m (extend_sub (ids (len Γ + m)) (len Γ) m)) j) v)) (seq (len Γ + m) k) (ids (len G + m)) = extend_sub (ids (len G + m)) (len G) k).
  { induction k as [|k IH]; [reflexivity|]. intros le. rewrite seq_S, fold_left_app, IH by lia. cbn [fold_left extend_sub]. f_equal.
    rewrite low by (rewrite el; lia). rewrite <- (ids_len (K := H) (len Γ + m)) at 2. rewrite lookup_added by lia. cbn [subst_tm]. now apply at_. }
  rewrite first by lia.
  assert (second : forall k, k <= m -> fold_left (fun r j => sub_extend r (subst_tm (sub_lookup (one_ (len Γ) m (extend_sub (ids (len Γ + m)) (len Γ) m)) j) v)) (seq (len Γ + m + m) k) (extend_sub (ids (len G + m)) (len G) m) = one_ (len G) k (extend_sub (ids (len G + m)) (len G) m)); [|now apply second].
  induction k as [|k IH]; [reflexivity|]. intros le. unfold one_ at 2. rewrite !seq_S, !fold_left_app, IH by lia. cbn [fold_left]. fold (one_ (len G) k (extend_sub (ids (len G + m)) (len G) m)). f_equal.
  rewrite <- (el (len Γ + m) (len Γ) m). rewrite high by lia. change (subst_tm (one (var (len Γ + k))) v) with (one (sub_lookup v (len Γ + k))). now rewrite at_ by lia.
Qed.
Lemma tau_stars Γ G m t : tau_carrier (len G) (len Γ) (len Γ) (stars Γ m) t = true -> tau_carrier (len G) (len G) (len G) (stars G m) t = true.
Proof.
  unfold tau_carrier. rewrite !stars_len. replace (len Γ + m - len Γ) with m by lia. replace (len G + m - len G) with m by lia.
  destruct t as [x| |]; try discriminate. rewrite !andb_true_iff. intros [[c d] _]. split; [split; assumption|].
  apply Nat.leb_le in c. apply Nat.ltb_lt in d. unfold sort_at. rewrite stars_at by lia. rewrite andb_true_r. apply Nat.leb_le. lia.
Qed.
Lemma cov_stars Γ G m C : c_covariant structure (same_head eq_name) (Kernel.multimap (N := N)) (len G) (len Γ) (len Γ) (stars Γ m) C = true -> c_covariant structure (same_head eq_name) (Kernel.multimap (N := N)) (len G) (len G) (len G) (stars G m) C = true.
Proof.
  unfold c_covariant. rewrite !stars_len. replace (len Γ + m - len Γ) with m by lia. replace (len G + m - len G) with m by lia.
  destruct (bottom_of C) as [[s t]|]; [|discriminate]. rewrite !andb_true_iff, !orb_true_iff. intros [a [[[b|b]|b]|b]]; split; auto.
  - left. left. right. now apply (tau_stars Γ).
  - left. right. destruct (ext_args _ _ t) as [[[[[N0 P0] n0] X0] x0]|]; [|discriminate]. apply andb_true_iff in b as [b1 b2]. apply andb_true_iff. split; [exact b1|now apply (tau_stars Γ)].
  - right. destruct b as [b|b].
    + left. revert b. apply open_head_mono; [exact (fun a h => h)|].
      apply oleaf_mono; [|exact (fun a h => h)]. intros k h. now apply (tau_stars Γ).
    + right. apply andb_true_iff in b as [shape b]. rewrite shape. cbn [andb].
      unfold tau_pullback in *. destruct (PullbackShape.read_pullback _ _ t); [|discriminate].
      unfold tau_pullback_leg in *. rewrite !andb_true_iff in b |- *.
      destruct b as [[base left] right]. split; [split; [exact base|]|];
        apply orb_true_iff; [destruct (proj1 (orb_true_iff _ _) left)|destruct (proj1 (orb_true_iff _ _) right)];
        [now left|right; now apply (tau_stars Γ)|now left|right; now apply (tau_stars Γ)].
Qed.
Definition frame_ix Γ m G g C : Data H := d_ctx (stars Γ m) [] (d_ctx G [] (d_sub g (d_ty C d_nil))).
Definition plain_ix G m C : Data H := d_ctx (stars G m) [] (d_ty C d_nil).
(* The rows of (nat) and (nat-β) over a frame are those without one, over G *)
Theorem nat_row Γ m G g C r : sub_len g = len Γ -> rows (nat_ (len Γ)) (frame_ix Γ m G g C) = Some r ->
  { r' | rows (nat_ (len G)) (plain_ix G m C) = Some r' /\ arity r' = arity r /\ result r' = result r }.
Proof.
  intros lg. unfold frame_ix, plain_ix. cbn [kernel_rows grpd_rows]. unfold st_rows. cbn [s_kind s_first s_q s_i framed]. rewrite lg, ?ids_len, !stars_take, !stars_any, !stars_len, Nat.leb_refl, (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ m)). cbn [andb]. rewrite ?lg, ?ids_len.
  destruct (c_covariant structure (same_head eq_name) (Kernel.multimap (N := N)) (len G) (len Γ) (len Γ) (stars Γ m) C) eqn:cv; [|discriminate]. rewrite (cov_stars _ _ _ _ cv). cbn [andb Nat.eqb]. intros [= <-].
  eexists. split; [reflexivity|]. cbn [arity result]. split; [|reflexivity].
  assert (li : sub_len (@ids H (len G)) = len G) by apply ids_len.
  rewrite ?stars_len, !ncx_stars, (place_one Γ) by exact lg. rewrite (place_one G) by exact li.
  now rewrite (maps_instantiate Γ), (maps_instantiate G) by auto.
Qed.
Theorem natb_row Γ m G g C r : sub_len g = len Γ -> rows (natb (len Γ)) (frame_ix Γ m G g C) = Some r ->
  { r' | rows (natb (len G)) (plain_ix G m C) = Some r' /\ arity r' = arity r /\
  exists C1 s x, result r = eqv C1 (former (nat_ (len Γ)) (frame_ix Γ m G g C) s) x /\ result r' = eqv C1 (former (nat_ (len G)) (plain_ix G m C) s) x }.
Proof.
  intros lg. unfold frame_ix, plain_ix. cbn [kernel_rows grpd_rows]. unfold st_rows. cbn [s_kind s_first s_q s_i framed]. rewrite lg, ?ids_len, !stars_take, !stars_any, !stars_len, Nat.leb_refl, (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ m)). cbn [andb]. rewrite ?lg, ?ids_len.
  destruct (c_covariant structure (same_head eq_name) (Kernel.multimap (N := N)) (len G) (len Γ) (len Γ) (stars Γ m) C) eqn:cv; [|discriminate]. rewrite (cov_stars _ _ _ _ cv). cbn [andb Nat.eqb]. intros [= <-].
  eexists. split; [reflexivity|]. cbn [arity result].
  assert (li : sub_len (@ids H (len G)) = len G) by apply ids_len.
  rewrite ?stars_len, (place_one Γ) by exact lg. rewrite (place_one G) by exact li. rewrite !stars_instantiate.
  split; [reflexivity|]. do 3 eexists. split; [reflexivity|]. now replace (len G + (len G + m - len G)) with (len G + (len Γ + m - len Γ)) by lia.
Qed.
Local Abbreviation ok_tm := (ok_tm H T). Local Abbreviation ok_sub := (ok_sub H T).
(* So each term of the rule with a frame is one of the rule without, with the same arguments and type *)
Theorem nat_frame_typed Γ m G g C D s A : sub_len g = len Γ -> ok_tm D (former (nat_ (len Γ)) (frame_ix Γ m G g C) s) A ->
  ok_tm D (former (nat_ (len G)) (plain_ix G m C) s) A.
Proof.
  intros lg d. inversion d as [| |? ? ? r ? found all args]; subst. cbn [term_rows] in found.
  assert (wG : ok_ctx H T G).
  { pose proof found as f. unfold frame_ix in f. cbn [term_rows kernel kernel_rows grpd_rows] in f. unfold st_rows in f. cbn [s_kind s_first s_q s_i framed] in f.
    destruct (_ && _) in f; [|discriminate f].
    match type of f with (if ?c then _ else _) = _ => destruct c; [|discriminate f] end. injection f as <-. cbn [given premises] in all.
    inversion all as [|? ? _ all1]; subst. inversion all1 as [|? ? _ all2]; subst. inversion all2 as [|? ? fr _]; subst. inversion fr; subst. assumption. }
  destruct (nat_row _ _ _ _ _ _ lg found) as [r' [found' [ea er]]].
  destruct (row_scope _ _ r all) as [wa dr]. rewrite <- er.
  apply (by_row T D _ _ r' s _ found'); rewrite ?ea, ?er; auto.
  unfold plain_ix in found'. cbn [kernel_rows grpd_rows] in found'. unfold st_rows in found'. cbn [s_kind s_first s_q s_i framed] in found'.
  match type of found' with (if ?c then _ else _) = _ => destruct c; [|discriminate found'] end. injection found' as <-. cbn [premises].
  repeat constructor. now apply stars_ok.
Qed.
End Frames.
Print Assumptions nat_frame_typed.
Print Assumptions natb_row.
