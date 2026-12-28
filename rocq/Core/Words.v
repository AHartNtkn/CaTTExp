(* Composites and identities of cells of → types, over the kernel without marks.

   Surface/ has these for the raw syntax of Syntax.v, and its proofs are generic in
   the judgment. Here the raw syntax of the core is read inside that syntax ([in_ty],
   [in_tm], …). The reading is injective and commutes with substitution, so what is
   proved there about raw terms holds here. The composite is defined in the core
   itself ([comp], [one]), and [in_comp], [in_one] say that it is read as the composite. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax Surface.Words Surface.Composites Surface.CompositeSide Surface.CompositesTyped Surface.NormalForm Surface.NormalFormSound Surface.WordTerms.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Side Core.Dag.
Import ListNotations.
Module W := CaTTExp.Surface.Words.
Module WT := CaTTExp.Surface.WordTerms.

(* ** The core's raw syntax inside that of Syntax.v *)
(* gap_name g marks the source of a cell in the gap S g, as eqv_name marks one of type ≡ *)
Inductive name (K : Type) := eqv_name | term_name (k : K) (ix : Data K) | gap_name (g : nat).
Arguments eqv_name {K}. Arguments term_name {K}. Arguments gap_name {K}.
Section Reading.
Context {K : Type}.
Local Abbreviation N := (name K).
Local Abbreviation marked k s := (Old.former (k : N) Old.d_nil s).
(* ≡ is an arrow with a marked source, and keeps its dimension. *)
Fixpoint in_ty (A : Ty K) : Old.Ty N := match A with
  | star => Old.star
  | arr B t u => Old.arr (in_ty B) (in_tm t) (in_tm u)
  | arrg B t u (S g) => Old.arr (in_ty B) (marked (gap_name g) (Old.sub_extend Old.sub_empty (in_tm t))) (in_tm u)
  | eqv B t u => Old.arr (in_ty B) (marked eqv_name (Old.sub_extend Old.sub_empty (in_tm t))) (in_tm u) end
with in_tm (t : Tm K) : Old.Tm N := match t with
  | var i => Old.var i
  | coh D A s => Old.coh (in_ctx D) (in_ty A) (in_sub s)
  | former k ix s => marked (term_name k ix) (in_sub s) end
with in_ctx (G : Ctx K) : Old.Ctx N := match G with empty => Old.empty | extend G A => Old.extend (in_ctx G) (in_ty A) end
with in_sub (s : Sub K) : Old.Sub N := match s with sub_empty => Old.sub_empty | sub_extend s t => Old.sub_extend (in_sub s) (in_tm t) end.

Lemma in_injective :
  (forall A B, in_ty A = in_ty B -> A = B) /\ (forall t u, in_tm t = in_tm u -> t = u) /\
  (forall G D, in_ctx G = in_ctx D -> G = D) /\ (forall s r, in_sub s = in_sub r -> s = r) /\ (forall d : Data K, True).
Proof.
  apply syntax_data_ind; try (intros; exact I).
  - intros [|B t u []|B t u]; cbn; easy.
  - intros A IA t It u Iu g [|B t' u' g'|B t' u'] e.
    + destruct g; discriminate e.
    + destruct g as [|g], g' as [|g']; cbn in e; injection e as a b c.
      * now rewrite (IA _ a), (It _ b), (Iu _ c).
      * destruct t; discriminate b.
      * destruct t'; discriminate b.
      * subst. f_equal; auto.
    + destruct g as [|g]; cbn in e; injection e as a b c; [destruct t; discriminate b|discriminate b].
  - intros A IA t It u Iu [|B t' u' g'|B t' u'] e.
    + discriminate e.
    + destruct g' as [|g']; cbn in e; injection e as a b c; [destruct t'; discriminate b|discriminate b].
    + cbn in e. injection e as a b c. now rewrite (IA _ a), (It _ b), (Iu _ c).
  - intros i [j|D A s|k ix s]; cbn; try discriminate. now intros [= ->].
  - intros D ID A IA s Is [j|E B r|k ix r]; cbn; try discriminate. intros e. injection e as a b c. now rewrite (ID _ a), (IA _ b), (Is _ c).
  - intros k ix _ s Is [j|E B r|l iy r]; cbn; try discriminate. intros e. injection e as a b c. subst. now rewrite (Is _ c).
  - intros [|G A]; cbn; easy.
  - intros G IG A IA [|D B]; cbn; try discriminate. intros e. injection e as a b. now rewrite (IG _ a), (IA _ b).
  - intros [|s t]; cbn; easy.
  - intros s Is t It [|r u]; cbn; try discriminate. intros e. injection e as a b. now rewrite (Is _ a), (It _ b).
Qed.
Lemma in_ctx_len G : Old.len (in_ctx G) = len G.
Proof. induction G; cbn; auto. Qed.
Lemma in_sub_len s : Old.sub_len _ (in_sub s) = sub_len s.
Proof. induction s; cbn; auto. Qed.
Lemma in_lookup G i : Old.lookup (in_ctx G) i = option_map in_ty (lookup G i).
Proof. induction G as [|G IH A]; cbn; auto. rewrite in_ctx_len. destruct (Nat.eqb i (len G)); auto. Qed.
Lemma in_sub_lookup s i : Old.sub_lookup _ (in_sub s) i = in_tm (sub_lookup s i).
Proof. induction s as [|s IH t]; cbn; auto. rewrite in_sub_len. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Lemma in_subst :
  (forall A s, in_ty (subst_ty A s) = Old.subst_ty (in_ty A) (in_sub s)) /\ (forall t s, in_tm (subst_tm t s) = Old.subst_tm _ (in_tm t) (in_sub s)) /\
  (forall r s, in_sub (compose r s) = Old.compose _ (in_sub r) (in_sub s)).
Proof.
  apply syntax_ind; intros; gap_cases;
    cbn [subst_ty subst_tm compose in_ty in_tm in_sub Old.subst_ty Old.subst_tm Old.compose]; try congruence.
  symmetry. apply in_sub_lookup.
Qed.

(* ** Cells, their composites and identities, in the core *)
Definition cell : Type := Ty K * Tm K.
Definition cdim (c : cell) := dim (fst c).
Fixpoint boundary (A : Ty K) : list (Tm K) := match A with star => [] | arrg B t u _ | eqv B t u => boundary B ++ [t; u] end.
Definition tower (c : cell) : list (Tm K) := boundary (fst c) ++ [snd c].
Fixpoint of_list (ts : list (Tm K)) (s : Sub K) : Sub K := match ts with [] => s | t :: ts => of_list ts (sub_extend s t) end.
Definition glue_sub k (xs ys : list (Tm K)) : Sub K := of_list (xs ++ skipn (2 * k + 1) ys) sub_empty.
(* The generic composite of a p-cell and a q-cell along a k-cell. It has no former. *)
Definition glued k p q : Ctx K := lift_ctx (W.glued k p q).
Definition glued_type k p q : Ty K := lift_ty (W.glued_type k p q).
Definition comp k (c d : cell) : cell :=
  let s := glue_sub k (tower c) (tower d) in let A := glued_type k (cdim c) (cdim d) in
  (subst_ty A s, coh (glued k (cdim c) (cdim d)) A s).
Definition one (c : cell) : cell :=
  let s := of_list (tower c) sub_empty in let A := lift_ty (W.unit_type (cdim c)) in
  (subst_ty A s, coh (lift_ctx (W.disk (cdim c))) A s).
Definition in_cell (c : cell) : @W.cell N := (in_ty (fst c), in_tm (snd c)).

(* The generic shapes are read as the generic shapes *)
Definition over_ty (A : Old.Ty Empty_set) : Old.Ty N := in_ty (lift_ty (K := K) A).
Definition over_tm (t : Old.Tm Empty_set) : Old.Tm N := in_tm (lift_tm (K := K) t).
Definition over_ctx (G : Old.Ctx Empty_set) : Old.Ctx N := in_ctx (lift_ctx (K := K) G).
Definition over_sub (s : Old.Sub Empty_set) : Old.Sub N := in_sub (lift_sub (K := K) s).
Lemma over_subst A s : over_ty (Old.subst_ty A s) = Old.subst_ty (over_ty A) (over_sub s).
Proof. unfold over_ty, over_sub. now rewrite (proj1 lift_subst), (proj1 in_subst). Qed.
Lemma over_globe f n : over_ty (W.globe f n) = W.globe f n.
Proof. induction n as [|n IH]; [reflexivity|]. unfold over_ty in *. cbn. now rewrite IH. Qed.
Lemma over_disk n : over_ctx (W.disk n) = W.disk n.
Proof.
  induction n as [|n IH]; [reflexivity|]. unfold over_ctx in *. cbn [W.disk lift_ctx in_ctx].
  rewrite IH. now rewrite !(over_globe _ _ : in_ty (lift_ty _) = _).
Qed.
Lemma over_glued k p q : over_ctx (W.glued k p q) = W.glued k p q.
Proof.
  unfold W.glued. induction (q - k) as [|n IH]; [apply over_disk|]. unfold over_ctx in *. cbn [W.glued_from lift_ctx in_ctx].
  rewrite IH. now rewrite !(over_globe _ _ : in_ty (lift_ty _) = _).
Qed.
Lemma over_unit n : over_ty (W.unit_type n) = W.unit_type n.
Proof. unfold over_ty, W.unit_type. cbn [lift_ty in_ty lift_tm in_tm]. now rewrite (over_globe _ _ : in_ty (lift_ty _) = _). Qed.
Lemma over_list ts s : over_sub (W.of_list ts s) = W.of_list (map over_tm ts) (over_sub s).
Proof. revert s. induction ts as [|t ts IH]; intros s; [reflexivity|]. exact (IH (Old.sub_extend s t)). Qed.
Lemma over_vars (f : nat -> nat) xs : map over_tm (map (fun i => Old.var (f i)) xs) = map (fun i => Old.var (f i)) xs.
Proof. now rewrite map_map. Qed.
Lemma over_face k p q side : over_sub (W.face_sub k p q side) = W.face_sub k p q side.
Proof.
  unfold W.face_sub, W.glue_sub, W.disk_names. cbv zeta. rewrite over_list, map_app, <- skipn_map, !map_map. reflexivity.
Qed.
Lemma over_composite fuel k p q : over_ty (W.composite_type fuel k p q) = W.composite_type fuel k p q.
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q; [reflexivity|]. cbn [W.composite_type]. destruct (_ && _).
  - unfold over_ty. cbn [lift_ty in_ty lift_tm in_tm]. now rewrite (over_globe _ _ : in_ty (lift_ty _) = _).
  - cbv zeta. set (A := W.composite_type fuel k _ _). set (B := W.composite_type fuel k _ _).
    assert (same : over_ty A = B) by apply IH. unfold over_ty at 1. cbn [lift_ty in_ty lift_tm in_tm].
    change (in_ty (lift_ty (K := K) (Old.subst_ty ?A ?s))) with (over_ty (Old.subst_ty A s)). rewrite over_subst.
    change (in_ty (lift_ty (K := K) A)) with (over_ty A).
    rewrite !(over_glued _ _ _ : in_ctx (lift_ctx _) = _), !(over_face _ _ _ _ : in_sub (lift_sub _) = _), over_face, same. reflexivity.
Qed.
Lemma in_all_dim A : all_arrows A = true -> Old.dim _ (in_ty A) = dim A.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; try discriminate; auto. Qed.
Lemma in_list ts s : in_sub (of_list ts s) = W.of_list (map in_tm ts) (in_sub s).
Proof. revert s. induction ts as [|t ts IH]; intros s; [reflexivity|]. exact (IH (sub_extend s t)). Qed.
Lemma in_boundary A : all_arrows A = true -> W.boundary (in_ty A) = map in_tm (boundary A).
Proof. induction A as [|B IH t u [|g]|]; cbn; try discriminate; [reflexivity|]. intros all. now rewrite (IH all), map_app. Qed.
Lemma in_tower c : all_arrows (fst c) = true -> W.tower (in_cell c) = map in_tm (tower c).
Proof. intros all. unfold W.tower, tower. cbn. now rewrite map_app, in_boundary. Qed.
Theorem in_comp k c d : all_arrows (fst c) = true -> all_arrows (fst d) = true -> in_cell (comp k c d) = W.comp k (in_cell c) (in_cell d).
Proof.
  intros ac ad. unfold W.comp, W.glue_sub, W.cdim. cbv zeta. rewrite !in_tower by assumption. unfold in_cell at 1. try unfold in_cell at 1. cbn [fst]. rewrite !in_all_dim by assumption.
  rewrite skipn_map, <- map_app. rewrite <- (in_list _ sub_empty). unfold in_cell, comp. cbv zeta. cbn [fst snd in_tm].
  rewrite (proj1 in_subst). unfold W.glued_type at 1 2.
  now rewrite <- !(over_composite _ _ _ _), <- (over_glued _ _ _), !in_all_dim by assumption.
Qed.
Theorem in_one c : all_arrows (fst c) = true -> in_cell (one c) = W.one (in_cell c).
Proof.
  intros ac. unfold W.one, W.cdim. cbv zeta. rewrite !in_tower by assumption. unfold in_cell at 1. try unfold in_cell at 1. cbn [fst]. rewrite !in_all_dim by assumption.
  rewrite <- (in_list _ sub_empty). unfold in_cell, one. cbv zeta. cbn [fst snd in_tm]. rewrite (proj1 in_subst), <- (over_disk _).
  now rewrite !in_all_dim, <- (over_unit (dim (fst c))) by assumption.
Qed.
End Reading.

Lemma nf_same {Atom} (f g : Atom -> nat) e : (forall x, f x = g x) -> NormalForm.nf f e = NormalForm.nf g e.
Proof. intros same. induction e; cbn; [unfold NormalForm.leaf; now rewrite same|congruence|congruence]. Qed.

(* ** Typing *)
Section Typing.
Context {K : Type} (T : table K).
Local Abbreviation N := (name K).
Local Abbreviation cell := (@cell K).
(* The side conditions of Core/Side.v *)
Hypothesis T_pasting : forall D, pasting K T D = is_pasting D.
Hypothesis T_coherence : forall D A t u, coherence_case K T D A t u = gray_coherence D A t u.
Hypothesis T_operation : forall D A t u, operation_case K T D A t u = gray_operation D A t u.
Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T).
Local Abbreviation ok_tm := (ok_tm K T). Local Abbreviation ok_sub := (ok_sub K T).

(* c and d meet along dimension k: the k-target of c is literally the k-source of d *)
Definition meet k (c d : cell) := forall i z, i <= 2 * k -> nth i (tower d) z = nth (W.right_variable k (cdim c) i) (tower c) z.
Definition composable k (c d : cell) := k < cdim c /\ k < cdim d /\ (cdim c = S k \/ cdim d = S k).
Lemma boundary_len A : length (@boundary K A) = 2 * dim A.
Proof. induction A; cbn; auto; rewrite length_app; cbn; lia. Qed.
Lemma tower_len (c : cell) : length (tower c) = 2 * cdim c + 1.
Proof. unfold tower. rewrite length_app, boundary_len. reflexivity. Qed.
Lemma in_nth (ts : list (Tm K)) i z y : i < length ts -> nth i (map in_tm ts) z = in_tm (nth i ts y).
Proof. intros lt. rewrite (nth_indep _ z (in_tm y)) by now rewrite length_map. apply map_nth. Qed.
Lemma in_meet k (c d : cell) : all_arrows (fst c) = true -> all_arrows (fst d) = true -> k < cdim c -> k <= cdim d ->
  meet k c d <-> Composites.meet k (in_cell c) (in_cell d).
Proof.
  intros ac ad lt le. unfold Composites.meet, meet, W.cdim. rewrite !in_tower by assumption. cbn [fst in_cell]. rewrite in_all_dim by assumption.
  assert (left : forall i, i <= 2 * k -> i < length (tower d)) by (intros i small; rewrite tower_len; lia).
  assert (right : forall i, i <= 2 * k -> W.right_variable k (cdim c) i < length (tower c)).
  { intros i small. rewrite tower_len. unfold W.right_variable. destruct (Nat.ltb_spec i (2 * k)), (Nat.eqb_spec i (2 * k)); lia. }
  split; intros fits i z small.
  - rewrite !(in_nth _ _ z (var 0)) by auto. f_equal. now apply fits.
  - apply (proj1 (proj2 in_injective)). specialize (fits i (in_tm z) small). now rewrite !map_nth in fits.
Qed.

(* The judgment of the core, read on raw terms of Syntax.v. The context is fixed. *)
Section Judgment.
Context (G : Ctx K).
Definition is_tm (t : Old.Tm N) (A : Old.Ty N) : Type := { t' & { A' & ((t = in_tm t') * (A = in_ty A') * ok_tm G t' A')%type } }.
Definition is_sub (s : Old.Sub N) (D : Old.Ctx N) : Type := forall D', D = in_ctx D' -> { s' & ((s = in_sub s') * ok_sub G s' D')%type }.
Lemma is_core t A : is_tm (in_tm t) (in_ty A) -> ok_tm G t A.
Proof. intros [t' [A' [[a b] d]]]. apply in_injective in a, b. now subst. Qed.
Lemma sub_core s D : is_sub (in_sub s) (in_ctx D) -> ok_sub G s D.
Proof. intros d. destruct (d D eq_refl) as [s' [e d']]. apply in_injective in e. now subst. Qed.
Lemma is_nil : is_sub Old.sub_empty Old.empty.
Proof. intros [|D A] e; [|discriminate]. exists sub_empty. split; [reflexivity|constructor]. Qed.
Lemma is_snoc s D t A : is_sub s D -> is_tm t (Old.subst_ty A s) -> is_sub (Old.sub_extend s t) (Old.extend D A).
Proof.
  intros ds [t' [A' [[et eA] dt]]] [|D' B] e; [discriminate|]. injection e as eD eB. destruct (ds D' eD) as [s' [es ds']]. subst.
  exists (sub_extend s' t'). split; [reflexivity|]. constructor; [exact ds'|]. rewrite <- (proj1 in_subst) in eA. apply in_injective in eA. now rewrite eA.
Qed.
Lemma ty_arrows A : ok_ty G A -> has_arrows A = true -> all_arrows A = true.
Proof. induction A as [|B IH t u [|g]|]; cbn; try discriminate; try (intros; discriminate); auto. intros d _. inversion d; subst. auto. Qed.
Lemma is_boundary A : ok_ty G A -> all_arrows A = true -> Composites.typed_boundary (fun _ => is_tm) Old.empty (in_ty A).
Proof.
  induction A as [|B IH t u [|g]|]; cbn; try discriminate; try (intros; discriminate); [intros; exact tt|]. intros d all. inversion d; subst.
  repeat split; [now apply IH|exists t, B|exists u, B]; auto.
Qed.
Lemma is_cell (c : cell) : ok_ty G (fst c) -> all_arrows (fst c) = true -> ok_tm G (snd c) (fst c) -> Composites.typed_cell (fun _ => is_tm) Old.empty (in_cell c).
Proof. intros dA all d. split; [now apply is_boundary|]. now exists (snd c), (fst c). Qed.
End Judgment.

(* A closed coherence whose context and type are read from pure CaTT *)
Local Abbreviation gray := (GraySupport.gray_side (K := Empty_set)).
Local Abbreviation wf_ty := (TypingWith.wf_ty CaTTExp.Pure.pure gray).
Lemma pure_pasting D : Pasting.pasting D -> TypingWith.wf_ctx CaTTExp.Pure.pure gray D.
Proof. apply DerivedWithBase.pasting_wf; intros []. Qed.
Lemma generic_ok (D : Old.Ctx Empty_set) (A : Old.Ty Empty_set) (t u : Old.Tm Empty_set) G s : Pasting.pasting D -> wf_ty D (Old.arr A t u) -> gray D A t u = true ->
  ok_sub G s (lift_ctx D) -> ok_tm G (coh (lift_ctx D) (lift_ty (Old.arr A t u)) s) (subst_ty (lift_ty (Old.arr A t u)) s).
Proof.
  intros pD dA sided ds. change (lift_ty (K := K) (Old.arr A t u)) with (arr (lift_ty (K := K) A) (lift_tm t) (lift_tm u)). assert (wD : TypingWith.wf_ctx CaTTExp.Pure.pure gray D) by now apply pure_pasting.
  pose proof (carry_ctx T T_pasting T_coherence T_operation D wD) as cD.
  apply (ok_coh K T); [| | | |exact cD|exact (carry_ty T T_pasting T_coherence T_operation D _ dA cD)|exact ds].
  - rewrite T_pasting. unfold is_pasting. rewrite (proj1 (proj2 (proj2 plain_lift))). exact (PastingCheck.check_pasting_complete Side.no_name D pD).
  - apply lift_pure_ctx.
  - exact (proj1 (proj1 lift_pure (Old.arr A t u))).
  - rewrite T_coherence, T_operation. unfold gray_coherence, gray_operation.
    rewrite (proj1 (proj2 (proj2 plain_lift))), (proj1 plain_lift), !(proj1 (proj2 plain_lift)). exact sided.
Qed.

Theorem comp_ok G k (c d : cell) : composable k c d -> has_arrows (fst c) = true -> has_arrows (fst d) = true ->
  ok_ty G (fst c) -> ok_tm G (snd c) (fst c) -> ok_ty G (fst d) -> ok_tm G (snd d) (fst d) -> meet k c d ->
  ok_tm G (snd (comp k c d)) (fst (comp k c d)).
Proof.
  intros (lt & lt' & thin) hc hd tc dc td dd fits.
  pose proof (ty_arrows G _ tc hc) as ac. pose proof (ty_arrows G _ td hd) as ad.
  apply (in_meet k c d ac ad lt ltac:(lia)) in fits.
  assert (size : forall c : cell, all_arrows (fst c) = true -> W.cdim (in_cell c) = cdim c) by (intros; now apply in_all_dim).
  assert (sub : ok_sub G (glue_sub k (tower c) (tower d)) (glued k (cdim c) (cdim d))).
  { apply sub_core. unfold glue_sub. rewrite in_list, map_app, <- skipn_map, <- !in_tower by assumption.
    change (in_ctx (glued k (cdim c) (cdim d))) with (over_ctx (K := K) (W.glued k (cdim c) (cdim d))). rewrite over_glued.
    rewrite <- !size by assumption.
    apply (Composites.glue_typed (fun _ => unit) (fun _ => is_tm G) (fun _ => is_sub G) (fun _ _ => is_nil G) (fun _ => is_snoc G) Old.empty k); rewrite ?size by assumption;
      auto using is_cell; try exact tt; lia. }
  assert (typed : wf_ty (W.glued k (cdim c) (cdim d)) (W.glued_type k (cdim c) (cdim d))).
  { apply (Composites.generic_typed gray (TypingWith.wf_ctx CaTTExp.Pure.pure gray) wf_ty (TypingWith.wf_tm CaTTExp.Pure.pure gray) (TypingWith.wf_sub CaTTExp.Pure.pure gray)); auto.
    - now apply pure_pasting.
    - apply (TypingWith.wf_arr CaTTExp.Pure.pure gray).
    - apply (TypingWith.wf_var CaTTExp.Pure.pure gray).
    - intros G' D A t u s ps ty side ds. apply (TypingWith.wf_coh CaTTExp.Pure.pure gray); auto. now apply pure_pasting.
    - apply (TypingWith.wf_sub_empty CaTTExp.Pure.pure gray).
    - apply (TypingWith.wf_sub_extend CaTTExp.Pure.pure gray).
    - exact CompositeSide.composite_side. }
  unfold comp, glued, glued_type in *. cbv zeta. cbn [fst snd].
  pose proof (W.dim_composite (K := Empty_set) _ k _ _ lt lt' (le_n _)) as dA. unfold W.glued_type in *.
  destruct (W.composite_type _ k (cdim c) (cdim d)) as [|A t u] eqn:type; [cbn in dA; lia|].
  apply generic_ok; [now apply Composites.glued_pasting|exact typed| |exact sub].
  eapply CompositeSide.composite_side; eauto.
Qed.

Theorem one_ok G (c : cell) : has_arrows (fst c) = true -> ok_ty G (fst c) -> ok_tm G (snd c) (fst c) -> ok_tm G (snd (one c)) (fst (one c)).
Proof.
  intros hc tc dc. pose proof (ty_arrows G _ tc hc) as ac.
  assert (sub : ok_sub G (of_list (tower c) sub_empty) (lift_ctx (W.disk (cdim c)))).
  { apply sub_core. rewrite in_list, <- in_tower by assumption. change (in_ctx (lift_ctx (W.disk (cdim c)))) with (over_ctx (K := K) (W.disk (cdim c))).
    rewrite over_disk. replace (cdim c) with (W.cdim (in_cell c)) by now apply in_all_dim.
    apply (Composites.disk_sub (fun _ => unit) (fun _ => is_tm G) (fun _ => is_sub G) (fun _ _ => is_nil G) (fun _ => is_snoc G) Old.empty); [exact tt|now apply is_cell]. }
  unfold one. cbv zeta. cbn [fst snd]. apply generic_ok; [apply Composites.disk_pasting| |apply WT.unit_side|exact sub].
  assert (top : TypingWith.wf_tm CaTTExp.Pure.pure gray (W.disk (cdim c)) (Old.var (2 * cdim c)) (W.globe (fun i => i) (cdim c)))
    by (apply (TypingWith.wf_var CaTTExp.Pure.pure gray); [apply pure_pasting, Composites.disk_pasting|apply Composites.disk_lookup_top]).
  now apply (TypingWith.wf_arr CaTTExp.Pure.pure gray).
Qed.

(* ** Words: the words of Surface/NormalForm.v as raw terms of the core *)
Definition edge (last : bool) (c : cell) : cell := match fst c with arr B t u => (B, if last then u else t) | _ => c end.
Fixpoint edges last n (c : cell) : cell := match n with 0 => c | S n => edges last n (edge last c) end.
Implicit Types (c d : cell).
Lemma edge_arrows l c : all_arrows (fst c) = true -> all_arrows (fst (edge l c)) = true.
Proof. destruct c as [[|B t u [|g]|] x]; cbn; try discriminate; auto. Qed.
Lemma edges_arrows l n c : all_arrows (fst c) = true -> all_arrows (fst (edges l n c)) = true.
Proof. revert c. induction n as [|n IH]; intros c a; [exact a|]. apply IH. now apply edge_arrows. Qed.
Lemma in_edge l c : all_arrows (fst c) = true -> in_cell (edge l c) = WT.edge l (in_cell c).
Proof. destruct c as [[|B t u [|g]|] x]; cbn; try discriminate; auto. intros _. now destruct l. Qed.
Lemma in_edges l n c : all_arrows (fst c) = true -> in_cell (edges l n c) = WT.edges l n (in_cell c).
Proof. revert c. induction n as [|n IH]; intros c a; [reflexivity|]. cbn. rewrite IH by now apply edge_arrows. now rewrite in_edge. Qed.
Lemma in_cell_injective (c d : cell) : in_cell c = in_cell d -> c = d.
Proof. destruct c, d. intros [= a b]. apply in_injective in a, b. now subst. Qed.
Lemma lift_arrows A : all_arrows (lift_ty (K := K) A) = true.
Proof. induction A; cbn; auto. Qed.
Lemma subst_arrows A s : all_arrows (subst_ty A s) = @all_arrows K A.
Proof. induction A as [|B IH t u [|g]|]; cbn; auto. Qed.
Lemma comp_arrows k c d : all_arrows (fst (comp k c d)) = true.
Proof. unfold comp. cbn. rewrite subst_arrows. apply lift_arrows. Qed.
Lemma one_arrows c : all_arrows (fst (one c)) = true.
Proof. unfold one. cbn [fst]. rewrite subst_arrows. apply lift_arrows. Qed.

Section Words.
Context {Atom : Type} (at_ : Atom -> cell) (aface : bool -> Atom -> @NormalForm.expr Atom).
Definition adim (x : Atom) := cdim (at_ x).
Local Abbreviation edim := (NormalForm.edim adim).
Fixpoint raw (e : NormalForm.expr) : cell := match e with
  | NormalForm.Leaf x => at_ x | NormalForm.One e => one (raw e)
  | NormalForm.Comp a b => comp (pred (Nat.min (edim a) (edim b))) (raw a) (raw b) end.
(* The composites meet literally: the target of the one, in the dimension they share, is the source of the other *)
Fixpoint exact (e : NormalForm.expr) : Prop := match e with
  | NormalForm.Leaf _ => True | NormalForm.One e => exact e
  | NormalForm.Comp a b => exact a /\ exact b /\ 1 <= edim a /\ 1 <= edim b /\
      edges true (S (edim a - edim b)) (raw a) = edges false (S (edim b - edim a)) (raw b) end.

(* The atoms are cells of → types *)
Hypothesis arrows : forall x, all_arrows (fst (at_ x)) = true.
Local Abbreviation in_at := (fun x => in_cell (at_ x)).
Lemma in_adim x : WT.adim in_at x = adim x.
Proof. apply in_all_dim, arrows. Qed.
Lemma in_edim e : NormalForm.edim (WT.adim in_at) e = edim e.
Proof. induction e as [x|e IH|a IHa b IHb]; cbn; [apply in_adim|now rewrite IH|now rewrite IHa, IHb]. Qed.
Lemma raw_arrows e : all_arrows (fst (raw e)) = true.
Proof. destruct e; [apply arrows|apply one_arrows|apply comp_arrows]. Qed.
Lemma in_raw e : in_cell (raw e) = WT.raw in_at e.
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn [raw WT.raw]; [reflexivity| |].
  - now rewrite in_one, IH by apply raw_arrows.
  - now rewrite in_comp, IHa, IHb, !in_edim by apply raw_arrows.
Qed.
Lemma in_exact e : WT.exact in_at e <-> exact e.
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn [exact WT.exact]; [reflexivity|exact IH|].
  rewrite !in_edim, <- !in_raw, <- !in_edges, IHa, IHb by apply raw_arrows.
  split; intros (x & y & l & r & same); repeat split; auto; [now apply in_cell_injective|now f_equal].
Qed.

(* A word of typed atoms is typed exactly when its composites meet literally *)
Section Typed.
Context (G : Ctx K).
Local Abbreviation typed := (Composites.typed_cell (fun _ => is_tm G) Old.empty).
Lemma no_mark k s A : is_tm G (Old.former k Old.d_nil s) A -> exists k0 ix, k = term_name k0 ix.
Proof. intros [t [B [[e _] _]]]. destruct t as [| |k0 ix r]; try discriminate. injection e as -> _. eauto. Qed.
Lemma boundary_ok A : Composites.typed_boundary (fun _ => is_tm G) Old.empty (in_ty A) -> ok_ty G A * (all_arrows A = true).
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; cbn.
  - intros _. split; [constructor|reflexivity].
  - intros [[low dt] du]. destruct (IH low) as [b all]. apply is_core in dt, du. split; [|exact all]. constructor; auto. destruct B as [|? ? ? []|]; easy.
  - intros [[_ dt] _]. exfalso. apply no_mark in dt as (k0 & ix & e). discriminate.
  - intros [[_ dt] _]. exfalso. apply no_mark in dt as (k0 & ix & e). discriminate.
Qed.
Lemma cell_ok (c : @W.cell N) : typed c -> { c' & ((c = in_cell c') * ok_ty G (fst c') * (all_arrows (fst c') = true) * ok_tm G (snd c') (fst c'))%type }.
Proof.
  destruct c as [A t]. intros [low [t' [A' [[et eA] d]]]]. cbn [fst snd] in *. subst. destruct (boundary_ok A' low) as [a all].
  now exists (A', t').
Qed.
Lemma arrows_has A : @all_arrows K A = true -> has_arrows A = true. Proof. destruct A as [|? ? ? []|]; easy. Qed.
Lemma comp_is k (c d : @W.cell N) : W.composable k c d -> typed c -> typed d -> Composites.meet k c d -> is_tm G (snd (W.comp k c d)) (fst (W.comp k c d)).
Proof.
  intros (lt & lt' & thin) tc td fits. destruct (cell_ok c tc) as [c' [[[-> ac] lc] dc]], (cell_ok d td) as [d' [[[-> ad] ld] dd]].
  assert (size : forall c : cell, all_arrows (fst c) = true -> W.cdim (in_cell c) = cdim c) by (intros; now apply in_all_dim).
  rewrite !size in * by assumption. rewrite <- in_comp by assumption. exists (snd (comp k c' d')), (fst (comp k c' d')). split; [split; reflexivity|].
  apply comp_ok; auto using arrows_has; [now split|]. apply in_meet; auto; lia.
Qed.
Lemma one_is (c : @W.cell N) : typed c -> is_tm G (snd (W.one c)) (fst (W.one c)).
Proof.
  intros tc. destruct (cell_ok c tc) as [c' [[[-> ac] lc] dc]]. rewrite <- in_one by assumption.
  exists (snd (one c')), (fst (one c')). split; [split; reflexivity|]. apply one_ok; auto using arrows_has.
Qed.
Hypothesis faces : forall l x, exact (aface l x) /\ raw (aface l x) = edge l (at_ x).
Lemma in_faces l x : WT.exact in_at (aface l x) /\ WT.raw in_at (aface l x) = WT.edge l (in_at x).
Proof. destruct (faces l x) as [e r]. split; [now apply in_exact|]. now rewrite <- in_raw, r, in_edge. Qed.
Hypothesis atoms : forall x, ok_tm G (snd (at_ x)) (fst (at_ x)).
Lemma in_atoms x : is_tm G (snd (in_at x)) (fst (in_at x)).
Proof. now exists (snd (at_ x)), (fst (at_ x)). Qed.
Lemma in_composites e : NormalFormSound.composites (WT.adim in_at) e <-> NormalFormSound.composites adim e.
Proof. induction e as [|e IH|a IHa b IHb]; cbn; [reflexivity|exact IH|]. now rewrite !in_edim, IHa, IHb. Qed.
Theorem words_ok e : NormalFormSound.composites adim e -> inhabited (ok_tm G (snd (raw e)) (fst (raw e))) <-> exact e.
Proof.
  intros cp. apply in_composites in cp. rewrite <- in_exact. split.
  - intros [d]. refine (proj1 (WT.typed_exact in_at (fun _ => is_tm G) Old.empty in_atoms _ _ _ e (in_ty (fst (raw e))) cp _)).
    + intros t A B [t1 [A1 [[a b] d1]]] [t2 [A2 [[a' b'] d2]]]. subst. apply in_injective in a'. subst. f_equal. exact (ok_unique K T G t2 A1 A2 d1 d2).
    + intros D A s U [t' [U' [[a b] d1]]]. destruct t' as [|D' A' s'|]; try discriminate. injection a as -> -> ->.
      inversion d1; subst. apply (proj1 in_subst).
    + intros D A s U i C [t' [U' [[a b] d1]]] found. destruct t' as [|D' A' s'|]; try discriminate. injection a as -> -> ->.
      rewrite in_lookup in found. destruct (lookup D' i) as [C'|] eqn:at_i; [|discriminate]. injection found as <-.
      inversion d1; subst. rewrite in_sub_lookup, <- (proj1 in_subst). eexists _, _. split; [split; reflexivity|].
      eapply (var_subst K T); eauto using ctx_scope.
    + rewrite <- in_raw. now exists (snd (raw e)), (fst (raw e)).
  - intros ex. constructor. apply is_core.
    change (is_tm G (snd (in_cell (raw e))) (fst (in_cell (raw e)))). rewrite in_raw.
    refine (snd (WT.raw_typed in_at aface in_faces (fun _ => is_tm G) Old.empty _ _ in_atoms e ex)).
    + intros k c d. apply comp_is.
    + intros c. apply one_is.
Qed.

(* Equality of words by (A), (U) and (D₀), through typed words over these atoms, read
   in Syntax.v ([Surface/Words.v]). *)
Definition word_eq (c d : cell) : Prop :=
  W.word_eq (fun c : @W.cell N => exists x, in_at x = c) (fun c : @W.cell N => inhabited (is_tm G (snd c) (fst c))) (in_cell c) (in_cell d).
(* The atoms are any typed cells of → types that are no composites and no identities:
   variables, formers, or other coherences *)
Hypothesis once : forall x y, snd (at_ x) = snd (at_ y) -> x = y.
Hypothesis no_identity : forall x n s, snd (at_ x) <> coh (lift_ctx (W.disk n)) (lift_ty (W.unit_type n)) s.
Hypothesis no_composite : forall x k p q s, k < p -> k < q -> snd (at_ x) <> coh (glued k p q) (glued_type k p q) s.
Theorem equal_words a b : NormalFormSound.composites adim a -> NormalFormSound.composites adim b ->
  word_eq (raw a) (raw b) -> NormalForm.nf adim a = NormalForm.nf adim b.
Proof.
  intros ca cb e. unfold word_eq in e. rewrite !in_raw in e.
  assert (same : forall e, NormalForm.nf (WT.adim in_at) e = NormalForm.nf adim e) by (intros e'; apply nf_same; exact in_adim).
  rewrite <- !same. apply in_composites in ca, cb.
  refine (WT.word_eq_nf in_at aface in_faces _ _ _ _ _ (fun _ h => h) _ _ _ e a b ca cb eq_refl eq_refl).
  - intros x y eq. apply once. now apply (proj1 (proj2 in_injective)).
  - intros x c eq. unfold W.one in eq. cbv zeta in eq. cbn [snd in_cell] in eq. specialize (no_identity x (W.cdim c)).
    destruct (snd (at_ x)) as [|D A s|]; try discriminate. injection eq as eD eA _. apply (no_identity s).
    rewrite <- (over_disk (K := K)) in eD. rewrite <- (over_unit (K := K)) in eA. apply in_injective in eD, eA. now subst.
  - intros x k c d lt lt' eq. unfold W.comp in eq. cbv zeta in eq. cbn [snd in_cell] in eq. specialize (no_composite x k (W.cdim c) (W.cdim d)).
    destruct (snd (at_ x)) as [|D A s|]; try discriminate. injection eq as eD eA _. apply (no_composite s lt lt').
    rewrite <- (over_glued (K := K)) in eD. unfold W.glued_type in eA. rewrite <- (over_composite (K := K)) in eA. apply in_injective in eD, eA. now subst.
  - intros e' cp [d]. rewrite <- in_raw in d. apply in_exact, words_ok; [now apply in_composites|]. constructor. now apply is_core.
Qed.
End Typed.
End Words.
End Typing.
