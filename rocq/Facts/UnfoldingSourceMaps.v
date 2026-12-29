(* Unfolding the recorded source action, including structured values. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingBuilders UnfoldingCell UnfoldingHom
  UnfoldingPlaceLookups UnfoldingRules UnfoldingSubstitution UnfoldingValues UnfoldingWhisk.
Import ListNotations.

Section Sources.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Es := (unfold_entries h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation C' := (unfold_cel h b).
Local Abbreviation H' := (unfold_hom h b).

Definition unfold_source s :=
  match s with of_ty t r => of_ty (U t) r | of_value w r => of_value (V w) r end.
Definition unfold_atom a := Atom (T (atom_ty a)) (map unfold_source (sources a)).
Definition unfold_plug p := option_map (fun '(Xs, t) => (Args Xs, U t)) p.

Lemma unfold_wk_atom k n a : unfold_atom (wk_atom k n a) = wk_atom k n (unfold_atom a).
Proof.
  destruct a as [A ss]. unfold unfold_atom, wk_atom. cbn [atom_ty sources].
  rewrite unfold_ren_ty, !map_map. f_equal. apply map_ext. intros [t r|w r].
  - cbn [unfold_source]. now rewrite unfold_ren_tm.
  - cbn [unfold_source]. now rewrite unfold_ren_value.
Qed.

Lemma unfold_wk_sg n P : Sg' (wk_sg n P) = wk_sg n (Sg' P).
Proof.
  exact (f_equal (fun w => match w with structure _ Q => Q | _ => Sg First [] end)
    (unfold_ren_value h b (Nat.add n) (structure (var 0) P))).
Qed.

Lemma unfold_wks n σ : Args (wks n σ) = wks n (Args σ).
Proof. unfold unfold_args, wks. rewrite !map_map. apply map_ext, unfold_wk. Qed.

Local Lemma nonvariable_source_index es t : not_var t -> source_comp_index es t = None.
Proof. now destruct t. Qed.

Local Lemma unfold_source_index es t : not_var b -> source_comp_index (Es es) (U t) = source_comp_index es t.
Proof.
  intro nonvariable.
  assert (fixed : forall t, not_var t -> source_comp_index (Es es) (U t) = source_comp_index es t).
  { intros u subject. rewrite !nonvariable_source_index; [reflexivity|exact subject|].
    now apply unfold_nonvariable. }
  destruct t; try (apply fixed; exact I). apply unfold_comp_index.
Qed.

Local Definition source_reindex n m i := if i <? n then var (m + i) else var (i + m).

Local Lemma unfold_source_reindex n m t : U (sub (source_reindex n m) t) = sub (source_reindex n m) (U t).
Proof.
  apply (Logic.proj1 (Logic.proj2 (unfold_substitution h b))).
  intro i. unfold source_reindex. now destruct (i <? n).
Qed.

Local Lemma unfold_mor_source_con Q σ A p args :
  U (con (ordinary_motive (eMor Q σ)) A p args) =
    con (ordinary_motive (eMor (Sg' Q) (Args σ))) (T A) (U p) (Args args).
Proof. reflexivity. Qed.

Local Lemma unfold_mor_source_conb Q σ A p :
  U (conb (ordinary_motive (eMor Q σ)) A p) =
    conb (ordinary_motive (eMor (Sg' Q) (Args σ))) (T A) (U p).
Proof. reflexivity. Qed.

Local Lemma unfold_object_source_map d es σ τ hs t : not_var b ->
  unfold_plug (Some (object_source_map d es σ τ hs t)) =
  Some (object_source_map d (Es es) (Args σ) (Args τ) (Args hs) (U t)).
Proof.
  intro nonvariable. unfold object_source_map. rewrite unfold_source_index by exact nonvariable.
  destruct (source_comp_index es t) as [j|]; cbn [unfold_plug option_map fst snd unfold_args map].
  all: rewrite unfold_instantiate_tm.
  - pose proof (map_nth U hs (var 0) j) as same.
    change (nth j (Args hs) (var 0) = U (nth j hs (var 0))) in same. now rewrite same.
  - rewrite unfold_entry_width, unfold_morphism_width.
    set (n := total entry_size es). set (m := total mor_size es).
    set (tσ := t[! σ]). set (uσ := sub (at_ (Args σ)) (U t)).
    assert (image : U tσ = uσ) by (unfold tσ, uσ; apply unfold_instantiate_tm).
    fold (source_reindex n m).
    rewrite unfold_mor_source_con.
    change (T (maps [wk (n + m) tσ] (sub (source_reindex n m) t)))
      with (maps [U (wk (n + m) tσ)] (U (sub (source_reindex n m) t))).
    rewrite unfold_source_reindex, unfold_wk, unfold_id_ob, image. unfold unfold_args. now rewrite map_app.
Qed.

Local Lemma unfold_skipped_args n s : Args (skipn n s) = skipn n (Args s).
Proof. symmetry. apply skipn_map. Qed.

Local Lemma unfold_source_prefix r es :
  firstn (length (Es es) - r) (Es es) = Es (firstn (length es - r) es).
Proof. unfold unfold_entries. now rewrite length_map, firstn_map. Qed.

Local Lemma unfold_source_suffix r es :
  skipn (length (Es es) - r) (Es es) = Es (skipn (length es - r) es).
Proof. unfold unfold_entries. now rewrite length_map, skipn_map. Qed.

Local Lemma unfold_unwk n t : U (unwk n t) = unwk n (U t).
Proof. apply unfold_ren_tm. Qed.

Local Lemma unfold_instantiated_value w σ :
  V (sub_value (at_ σ) w) = sub_value (at_ (Args σ)) (V w).
Proof.
  destruct (unfold_substitution h b) as (_ & _ & _ & _ & _ & action & _).
  apply action, unfold_at.
Qed.

Local Lemma unfold_reindexed_value n m w :
  V (sub_value (fun i => if i <? n then var (m + i) else var (i + m)) w) =
  sub_value (fun i => if i <? n then var (m + i) else var (i + m)) (V w).
Proof.
  destruct (unfold_substitution h b) as (_ & _ & _ & _ & _ & action & _).
  apply action. intro i. now destruct (i <? n).
Qed.

Local Lemma unfold_generator P i : U (gen P i) = gen (Sg' P) i.
Proof. reflexivity. Qed.

Local Lemma unfold_map_type Xs Z : T (maps Xs Z) = maps (Args Xs) (U Z).
Proof. reflexivity. Qed.

Local Lemma unfold_family_source_con P σ sources d F G A p args :
  U (con (family_motive P σ sources d F G) A p args) =
    con (family_motive (Sg' P) (Args σ) (Args sources) d (unfold_motive_value h b F) (unfold_motive_value h b G))
      (T A) (U p) (Args args).
Proof. reflexivity. Qed.

Local Lemma unfold_pt_source_con lf g A u C p args :
  U (con (ordinary_motive (ePt lf g A u)) C p args) =
    con (ordinary_motive (ePt lf g (T A) (U u))) (T C) (U p) (Args args).
Proof. reflexivity. Qed.

Local Lemma unfold_app_args l r : Args (l ++ r) = Args l ++ Args r.
Proof. apply map_app. Qed.

Local Lemma unfold_cons_args t s : Args (t :: s) = U t :: Args s.
Proof. reflexivity. Qed.

Local Lemma unfold_direct_source w : unfold_motive_value h b (motive_direct w) = motive_direct (V w).
Proof. reflexivity. Qed.

Local Lemma unfold_after_source w t : unfold_motive_value h b (motive_after w t) = motive_after (V w) (U t).
Proof. reflexivity. Qed.

Local Lemma unfold_signature_entries d es : Sg' (Sg d es) = Sg d (Es es).
Proof. reflexivity. Qed.

Local Lemma unfold_source_morphism d es σ K k A Y args :
  U (con (ordinary_motive (eMor (wk_sg k (Sg d es)) (map (wk k) σ)))
    (ren_ty (wk_in K k) A) (id_ob (wk k Y)) args) =
  con (ordinary_motive (eMor (wk_sg k (Sg d (Es es))) (map (wk k) (Args σ))))
    (ren_ty (wk_in K k) (T A)) (id_ob (wk k (U Y))) (Args args).
Proof.
  rewrite unfold_mor_source_con, unfold_wk_sg, unfold_signature_entries, unfold_ren_ty.
  rewrite unfold_id_ob, unfold_wk.
  pose proof (unfold_wks k σ) as weakened. unfold wks in weakened. now rewrite weakened.
Qed.

Local Opaque thenm cong_T pull_sg pull id_ob gencoh val_total val_source val_map.

Lemma unfold_source_map self d es σ τ hs ones s :
  not_var b ->
  (forall W X p, U (fst (self W X p)) = fst (self (U W) (U X) (U p))) ->
  unfold_plug (source_map self d es σ τ hs ones s) =
  source_map self d (Es es) (Args σ) (Args τ) (Args hs) (Args ones) (unfold_source s).
Proof.
  intros nonvariable identity.
  unfold source_map, unfold_source.
  destruct s as [t [r|]|w [r|]]; try reflexivity.
  all: rewrite unfold_source_prefix, unfold_source_suffix, unfold_entry_width, unfold_morphism_width;
    rewrite <- !unfold_skipped_args.
  - rewrite <- unfold_unwk. now apply unfold_object_source_map.
  - destruct w as [X t N F|N F|Z P].
    + change (V (pulled X t N F)) with (pulled (U X) (U t) (U N) (unfold_fam h b F)).
      pose proof (unfold_val_total h b (pulled X t N F)) as total_image.
      change (U (val_total (pulled X t N F)) = val_total (pulled (U X) (U t) (U N) (unfold_fam h b F))) in total_image.
      cbn [unfold_value]. rewrite <- total_image, <- unfold_unwk.
      now apply unfold_object_source_map.
    + change (V (itself N F)) with (itself (U N) (unfold_fam h b F)).
      pose proof (unfold_val_total h b (itself N F)) as total_image.
      change (U (val_total (itself N F)) = val_total (itself (U N) (unfold_fam h b F))) in total_image.
      cbn [unfold_value]. rewrite <- total_image, <- unfold_unwk.
      now apply unfold_object_source_map.
    + set (k := length es - r).
      set (prefix := total entry_size (firstn k es)).
      set (prefix_mor := total mor_size (firstn k es)).
      set (lower := fun i => i - prefix).
      change (V (structure Z P)) with (structure (U Z) (Sg' P)).
      set (lowered := tr_value (nat -> nat) (fun f i => var (f i)) up_ren lower (structure Z P)).
      replace (tr_value (nat -> nat) (fun f i => var (f i)) up_ren lower (structure (U Z) (Sg' P)))
        with (V lowered) by (unfold lowered; apply unfold_ren_value).
      clearbody lowered.
      (* The structured computation only uses the lowered value and the suffix. *)
      generalize (skipn k es) (skipn prefix σ) (skipn prefix τ)
        (skipn prefix_mor hs) (skipn prefix_mor ones).
      intros previous source target morphism identities.
      cbv zeta. cbn [unfold_plug option_map fst snd].
      rewrite unfold_thenm, unfold_cong_T, !unfold_generator.
      (* The two projections and the congruence use the same pullback signature. *)
      lazymatch goal with
        | |- Some (_, thenm _ (gen (Sg' ?L) 0) _ _ _) = Some (_, thenm _ (gen ?R 0) _ _ _) =>
          assert (projection_image : Sg' L = R)
      end.
      * rewrite unfold_pull_sg, unfold_source_morphism.
        rewrite unfold_map_type, unfold_cons_args, !unfold_val_total, !unfold_val_source, !unfold_val_map.
        rewrite !unfold_wk_value, !unfold_instantiated_value, !unfold_reindexed_value, !unfold_app_args.
        now rewrite unfold_entry_width, unfold_morphism_width.
      * rewrite !projection_image.
        lazymatch goal with
          | |- Some (_, thenm _ (gen ?P 0) _ _ _) = _ => generalize P; intro projection
        end.
        rewrite unfold_family_source_con, unfold_pt_source_con.
        rewrite unfold_direct_source, unfold_after_source, !unfold_cons_args.
        rewrite unfold_mor_source_conb, !unfold_eqT, !unfold_pull.
        rewrite !unfold_source_morphism, !unfold_map_type, !unfold_cons_args, identity.
        rewrite !unfold_id_ob, !unfold_wk, !unfold_val_total, !unfold_val_source, !unfold_val_map.
        rewrite !unfold_wk_value, !unfold_instantiated_value, !unfold_reindexed_value.
        rewrite !unfold_app_args, !unfold_vs, !unfold_signature_entries.
        rewrite unfold_entry_width, unfold_morphism_width.
        reflexivity.
Qed.

Local Transparent thenm cong_T pull_sg pull id_ob gencoh val_total val_source val_map.
Section Atoms.
Context (self : tm -> tm -> tm -> tm * tm).
Hypothesis body_nonvariable : not_var b.
Hypothesis identity_unfolds : forall W X p, U (fst (self W X p)) = fst (self (U W) (U X) (U p)).

Lemma unfold_along d es a σ τ hs ones x :
  C' (along self d es a σ τ hs ones x) =
  along self d (Es es) (unfold_atom a) (Args σ) (Args τ) (Args hs) (Args ones) (U x).
Proof.
  unfold along. rewrite unfold_whisk.
  change (C' (Cel (view ((atom_ty a)[^ τ])) x)) with (Cel (H' (view ((atom_ty a)[^ τ]))) (U x)).
  rewrite unfold_view, unfold_instantiate_ty. cbn [unfold_atom atom_ty sources].
  apply (f_equal (fun ps => whisk ps None (Cel (view ((T (atom_ty a))[^ Args τ])) (U x)))).
  unfold unfold_plugs, unfold_plug. rewrite !map_map. apply map_ext. intro source.
  exact (unfold_source_map self d es σ τ hs ones source body_nonvariable identity_unfolds).
Qed.

Local Lemma unfold_weakened_entries n d es :
  Es (entries (wk_sg n (Sg d es))) = entries (wk_sg n (Sg d (Es es))).
Proof. exact (f_equal entries (unfold_wk_sg n (Sg d es))). Qed.

Lemma unfold_gen_C d es a σ ones :
  T (gen_C self d es a σ ones) = gen_C self d (Es es) (unfold_atom a) (Args σ) (Args ones).
Proof.
  unfold gen_C. cbn zeta. rewrite unfold_ty_of.
  lazymatch goal with |- ty_of (H' (hom_of ?c)) = _ => change (H' (hom_of c)) with (hom_of (C' c)) end.
  rewrite unfold_along, unfold_weakened_entries, unfold_wk_atom, !unfold_vs.
  rewrite !unfold_entry_width, !unfold_morphism_width. pose proof unfold_wks as weaken_args. unfold wks in weaken_args.
  now rewrite !weaken_args.
Qed.

Lemma unfold_point_of d es a σ ones x :
  U (point_of self d es a σ ones x) = point_of self d (Es es) (unfold_atom a) (Args σ) (Args ones) (U x).
Proof. exact (f_equal term (unfold_along d es a σ σ ones ones x)). Qed.

Lemma unfold_carried d es a σ τ hs ones x :
  U (carried self d es a σ τ hs ones x) =
  carried self d (Es es) (unfold_atom a) (Args σ) (Args τ) (Args hs) (Args ones) (U x).
Proof. unfold carried. now rewrite unfold_mor_source_con, unfold_gen_C, unfold_point_of, unfold_app_args. Qed.

Lemma unfold_comp_at d es a σ τ hs ones x y :
  T (comp_at self d es a σ τ hs ones x y) =
  comp_at self d (Es es) (unfold_atom a) (Args σ) (Args τ) (Args hs) (Args ones) (U x) (U y).
Proof.
  unfold comp_at. cbn zeta. rewrite unfold_eqT, unfold_carried, unfold_ty_of.
  pose proof (unfold_along d es a σ τ hs ones y) as same.
  now rewrite <- (f_equal hom_of same), <- (f_equal term same).
Qed.

Lemma unfold_one_at d es a σ ones x :
  U (one_at self d es a σ ones x) = one_at self d (Es es) (unfold_atom a) (Args σ) (Args ones) (U x).
Proof. unfold one_at. now rewrite unfold_mor_source_conb, unfold_gen_C, unfold_point_of. Qed.
End Atoms.
End Sources.
