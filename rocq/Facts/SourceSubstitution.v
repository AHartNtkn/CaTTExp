(* Substitution in the source maps of morphism components. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Morphisms Places.
From CaTTExp.Facts Require Import SourceMap Substitution FiniteSubstitution.
From CaTTExp.Kernel Require Import Scope.
Import ListNotations.

Local Lemma wk_as_sub a t : wk a t = sub (fun i => var (a + i)) t.
Proof.
  pose proof (ren_ty_as_sub (Nat.add a) (maps [] t)) as same.
  now injection same.
Qed.

Local Lemma sub_agree t f g : (forall i, f i = g i) -> sub f t = sub g t.
Proof.
  intros same. rewrite <- (sub_tm_identity t var (fun _ => eq_refl)) at 1.
  now apply sub_tm_comp.
Qed.

Local Lemma wk_zero t : wk 0 t = t.
Proof. rewrite wk_as_sub. now apply sub_tm_identity. Qed.

Local Lemma wk_add a b t : wk a (wk b t) = wk (a + b) t.
Proof. unfold wk. apply ren_ren. intros i. lia. Qed.

Local Lemma up_sub_shift n f i : up_sub n f (n + i) = wk n (f i).
Proof.
  unfold up_sub.
  assert (above : (n + i <? n) = false) by (apply Nat.ltb_ge; lia).
  rewrite above. now replace (n + i - n) with i by lia.
Qed.

Local Lemma sub_wk_across a n f t :
  sub (up_sub (a + n) f) (wk a t) = wk a (sub (up_sub n f) t).
Proof.
  rewrite (wk_as_sub a t), (wk_as_sub a (sub (up_sub n f) t)).
  rewrite (sub_tm_comp t _ _ (fun i => wk a (up_sub n f i))); [|].
  - symmetry. apply sub_tm_comp. intro i. symmetry. apply wk_as_sub.
  - intro i. change (up_sub (a + n) f (a + i) = wk a (up_sub n f i)).
    unfold up_sub at 1 2.
    destruct (i <? n) eqn:inside.
    + apply Nat.ltb_lt in inside.
      rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt (a + i) (a + n)) ltac:(lia)). reflexivity.
    + apply Nat.ltb_ge in inside.
      rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_ge (a + i) (a + n)) ltac:(lia)).
      replace (a + i - (a + n)) with (i - n) by lia.
      symmetry. apply wk_add.
Qed.

Local Lemma sub_wk_closed n f t :
  sub (up_sub n f) (wk n t) = wk n (sub f t).
Proof.
  pose proof (sub_wk_across n 0 f t) as across.
  rewrite Nat.add_0_r in across. rewrite across.
  f_equal. apply sub_agree. intro i.
  change (up_sub 0 f (0 + i) = f i). rewrite up_sub_shift. apply wk_zero.
Qed.

Local Lemma unwk_wk a t : unwk a (wk a t) = t.
Proof.
  unfold unwk, wk. transitivity (wk 0 t); [|apply wk_zero].
  apply ren_ren. intros i. lia.
Qed.

Local Lemma at_sub_args f σ i :
  i < length σ -> at_ (sub_args f σ) i = sub f (at_ σ i).
Proof.
  unfold at_, sub_args. rewrite length_map. intros inside.
  rewrite (@nth_indep tm _ i _ (sub f (var (i - length σ)))) by now rewrite length_map.
  apply map_nth.
Qed.

Local Lemma subst_args_cancel_wk σ t : sub (at_ σ) (wk (length σ) t) = t.
Proof.
  rewrite wk_as_sub.
  transitivity (sub var t); [|now apply sub_tm_identity].
  apply sub_tm_comp. intro i. cbn [sub tr_tm]. unfold at_.
  rewrite nth_overflow by lia. f_equal. lia.
Qed.

Local Lemma subst_instantiated_source f σ t :
  sub f (t[! σ]) = (sub (up_sub (length σ) f) t)[! sub_args f σ].
Proof.
  rewrite (sub_tm_comp t (at_ σ) f (fun i => sub f (at_ σ i))) by reflexivity.
  symmetry. apply sub_tm_comp. intro i.
  destruct (Nat.lt_ge_cases i (length σ)) as [inside|outside].
  - unfold up_sub. rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt _ _) inside). apply at_sub_args, inside.
  - unfold up_sub. rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_ge _ _) outside).
    replace (length σ) with (length (sub_args f σ)) at 1 by (unfold sub_args; apply length_map).
    rewrite subst_args_cancel_wk. unfold at_. now rewrite nth_overflow.
Qed.

Local Lemma substituted_signature_entry_size f P : sg_size (sub_sg f P) = sg_size P.
Proof. destruct P. apply total_tr, entry_size_tr. Qed.

Local Lemma substituted_signature_mor_size f P : sg_mor (sub_sg f P) = sg_mor P.
Proof. destruct P. apply total_tr, mor_size_tr. Qed.

Local Lemma subst_source_body f n m t :
  sub (up_sub (n + m) f) (sub (fun x => if x <? n then var (m + x) else var (x + m)) t) =
  sub (fun x => if x <? n then var (m + x) else var (x + m)) (sub (up_sub n f) t).
Proof.
  assert (body : forall u,
    sub (fun x => if x <? n then var (m + x) else var (x + m)) u = wk m u).
  { intro u. rewrite wk_as_sub. apply sub_agree. intro i.
    destruct (i <? n); [reflexivity|]. f_equal. lia. }
  rewrite !body, (Nat.add_comm n m). apply sub_wk_across.
Qed.

Definition sub_source_result f (r : list tm * tm) : list tm * tm :=
  let '(args, map_) := r in (sub_args f args, sub f map_).

Theorem object_source_map_substitution f P σ τ h t :
  length σ = sg_size P ->
  (forall j, source_comp_index (entries P) t = Some j -> j < length h) ->
  object_source_map (dir_of P) (entries (sub_sg f P))
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub (up_sub (sg_size P) f) t) =
  sub_source_result f (object_source_map (dir_of P) (entries P) σ τ h t).
Proof.
  intros size enough.
  pose proof (subst_instantiated_source f σ t) as instantiation.
  rewrite size in instantiation.
  unfold object_source_map.
  rewrite source_comp_index_substituted_signature, <- instantiation.
  destruct (source_comp_index (entries P) t) as [j|] eqn:component.
  - cbn [sub_source_result sub_args map]. f_equal.
    unfold sub_args.
    rewrite (@nth_indep tm _ j (var 0) (sub f (var 0))) by (rewrite length_map; now apply enough).
    apply map_nth.
  - cbn [sub_source_result sub_args map]. f_equal.
    pose proof (substituted_signature_entry_size f P) as entries_size.
    pose proof (substituted_signature_mor_size f P) as morphism_size.
    unfold sg_size in entries_size. unfold sg_mor in morphism_size.
    rewrite entries_size, morphism_size.
    destruct P as [d es].
    cbn [sub tr_tm tr_tel tel_size sub_ty tr_ty dir_of entries sg_size sg_mor].
    cbn [map sg_size sg_mor entries]. fold sub sub_sg sub_args.
    rewrite sub_wk_closed, subst_source_body.
    unfold sub_args. now rewrite map_app.
Qed.

Local Lemma substituted_signature_length f d es :
  length (entries (sub_sg f (Sg d es))) = length es.
Proof.
  induction es as [|e es IH]; [reflexivity|].
  change (S (length (entries (sub_sg f (Sg d es)))) = S (length es)).
  now rewrite IH.
Qed.

Local Lemma skipn_substituted_signature f d k es :
  skipn k (entries (sub_sg f (Sg d es))) = entries (sub_sg f (Sg d (skipn k es))).
Proof.
  revert es. induction k as [|k IH]; intros [|e es]; try reflexivity.
  exact (IH es).
Qed.

Local Lemma firstn_substituted_signature_measure f d k es measure :
  (forall g e, measure (sub_entry g e) = measure e) ->
  total measure (firstn k (entries (sub_sg f (Sg d es)))) = total measure (firstn k es).
Proof.
  intros stable. revert es. induction k as [|k IH]; intros [|e es]; try reflexivity.
  change (measure (sub_entry (up_sub (total entry_size es) f) e) +
    total measure (firstn k (entries (sub_sg f (Sg d es)))) =
    measure e + total measure (firstn k es)).
  now rewrite stable, IH.
Qed.

Local Lemma total_split measure k es :
  total measure (firstn k es) + total measure (skipn k es) = total measure es.
Proof.
  revert es. induction k as [|k IH]; intros [|e es]; try reflexivity.
  cbn [firstn skipn total]. rewrite <- Nat.add_assoc, IH. reflexivity.
Qed.

Local Lemma located_morphism_width later es i :
  match locate_ later es i with
  | Some (earlier, e, _, _) => total mor_size earlier + mor_size e <= total mor_size later + total mor_size es
  | None => True
  end.
Proof.
  revert later i. induction es as [|e es IH]; intros later i; [exact I|].
  cbn [locate_]. destruct (i <? entry_size e).
  - cbn [total]. lia.
  - pose proof (IH (e :: later) (i - entry_size e)) as located.
    destruct (locate_ (e :: later) es (i - entry_size e)) as [(((earlier, x), rest), j)|]; [|exact I].
    cbn [total] in *. lia.
Qed.

Local Lemma source_component_in_bounds es t j :
  source_comp_index es t = Some j -> j < total mor_size es.
Proof.
  destruct t as [i| | | | | | | | |]; try discriminate.
  cbn [source_comp_index]. unfold comp_index, locate.
  pose proof (located_morphism_width [] es i) as width.
  destruct (locate_ [] es i) as [(((later, e), rest), k)|]; try discriminate.
  destruct e; try discriminate.
  - intros same. injection same as <-. cbn [total mor_size] in width. lia.
  - destruct (S k =? fib_size); try discriminate.
    intros same. injection same as <-. cbn [total mor_size] in width. lia.
Qed.

Local Lemma skipn_sub_args f n s : skipn n (sub_args f s) = sub_args f (skipn n s).
Proof. unfold sub_args. apply skipn_map. Qed.

Theorem recorded_object_source_map_substitution self f d es σ τ h ones t m :
  recorded es t (Some m) ->
  length σ = total entry_size es ->
  length h = total mor_size es ->
  source_map self d (entries (sub_sg f (Sg d es)))
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones)
    (of_ty (sub (up_sub (total entry_size es) f) t) (Some m)) =
  option_map (sub_source_result f) (source_map self d es σ τ h ones (of_ty t (Some m))).
Proof.
  intros [_ [lowered <-]] types morphisms.
  cbn [source_map option_map].
  rewrite substituted_signature_length, skipn_substituted_signature.
  rewrite (firstn_substituted_signature_measure _ _ _ _ entry_size) by
    (intros; apply entry_size_tr).
  rewrite (firstn_substituted_signature_measure _ _ _ _ mor_size) by
    (intros; apply mor_size_tr).
  set (k := length es - m).
  set (a := total entry_size (firstn k es)).
  set (b := total mor_size (firstn k es)).
  set (prefix := skipn k es).
  pose proof (total_split entry_size k es) as type_count.
  pose proof (total_split mor_size k es) as mor_count.
  change (a + total entry_size prefix = total entry_size es) in type_count.
  change (b + total mor_size prefix = total mor_size es) in mor_count.
  rewrite <- type_count, sub_wk_across, !unwk_wk, !skipn_sub_args.
  f_equal.
  apply (object_source_map_substitution f (Sg d prefix)).
  - rewrite length_skipn, types, <- type_count. unfold sg_size. cbn [entries]. lia.
  - intros j component.
    apply source_component_in_bounds in component. cbn [entries] in component.
    rewrite length_skipn, morphisms, <- mor_count. lia.
Qed.

Local Lemma subst_scoped_macro f t args :
  scoped_tm (length args) t -> sub f (t[! args]) = t[! sub_args f args].
Proof.
  intros scoped.
  rewrite (sub_tm_comp t (at_ args) f (fun i => sub f (at_ args i))) by reflexivity.
  apply (sub_tm_agree _ (length args)); [exact scoped|].
  intros i inside. symmetry. now apply at_sub_args.
Qed.

Local Lemma subst_pull_part f E S_ X p u j :
  sub f (gen (pull_sg E S_ X p u) j) =
  gen (pull_sg (sub f E) (sub f S_) (sub f X) (sub f p) (sub f u)) j.
Proof.
  change (sub f ((gen (pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) j)[! [u; p; X; S_; E]]) =
    (gen (pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) j)[! sub_args f [u; p; X; S_; E]]).
  apply subst_scoped_macro. vm_compute. repeat split; lia.
Qed.

Local Lemma subst_part_of f G i :
  7 - i < length G -> part_of (sub_args f G) i = sub f (part_of G i).
Proof.
  intros inside. unfold part_of, sub_args.
  rewrite (@nth_indep tm _ (7 - i) (var 0) (sub f (var 0))) by now rewrite length_map.
  apply map_nth.
Qed.

Lemma value_projections_substitution f w :
  Forall (fun F => length (data F) = fib_size) (value_families w) ->
  val_total (sub_value f w) = sub f (val_total w) /\
  val_map (sub_value f w) = sub f (val_map w).
Proof.
  revert w. fix IH 1. intros [S_ u X F|X F|Z P] families; [| |now split].
  all: assert (family :
    fam_total (sub_fam f F) = sub f (fam_total F) /\
    fam_map (sub_fam f F) = sub f (fam_map F)) by (
    destruct F as [v s G|w];
    [pose proof (Forall_inv families) as size;
     change (length G = fib_size) in size;
     change (part_of (sub_args f G) 0 = sub f (part_of G 0) /\
       part_of (sub_args f G) 1 = sub f (part_of G 1));
     split; apply subst_part_of; rewrite size; unfold fib_size; lia
    |exact (IH w families)]).
  - destruct family as [t p].
    change (pull (fam_total (sub_fam f F)) (sub f S_) (sub f X) (fam_map (sub_fam f F)) (sub f u) =
      sub f (pull (fam_total F) S_ X (fam_map F) u) /\
      gen (pull_sg (fam_total (sub_fam f F)) (sub f S_) (sub f X) (fam_map (sub_fam f F)) (sub f u)) 2 =
      sub f (gen (pull_sg (fam_total F) S_ X (fam_map F) u) 2)).
    rewrite t, p. split; unfold pull; symmetry; apply subst_pull_part.
  - exact family.
Qed.

Theorem recorded_value_source_map_substitution self f d es σ τ h ones w m :
  (forall Z P, w <> structure Z P) ->
  Forall (fun F => length (data F) = fib_size) (value_families w) ->
  recorded es (val_total w) (Some m) ->
  length σ = total entry_size es ->
  length h = total mor_size es ->
  source_map self d (entries (sub_sg f (Sg d es)))
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones)
    (of_value (sub_value (up_sub (total entry_size es) f) w) (Some m)) =
  option_map (sub_source_result f) (source_map self d es σ τ h ones (of_value w (Some m))).
Proof.
  intros nonstructure families recorded_total types morphisms.
  pose proof (value_projections_substitution (up_sub (total entry_size es) f) w families)
    as [total_sub _].
  destruct w as [S_ u X F|X F|Z P]; [| |now destruct (nonstructure Z P eq_refl)].
  all: match type of total_sub with
  | val_total (sub_value ?f' ?w') = _ =>
      change (source_map self d (entries (sub_sg f (Sg d es)))
        (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones)
        (of_ty (val_total (sub_value f' w')) (Some m)) =
        option_map (sub_source_result f) (source_map self d es σ τ h ones (of_ty (val_total w') (Some m))))
  end.
  all: rewrite total_sub; now apply recorded_object_source_map_substitution.
Qed.
