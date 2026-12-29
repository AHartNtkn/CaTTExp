(* Ambient substitution in the entries surrounding a place. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient StructureSourceSubstitution
  ConeSubstitution RenamingSyntax SignatureScope SourceMap SourceSubstitution StructureSourceWeakening Substitution.

Definition substitute_entries f es := entries (sub_sg f (Sg First es)).

Lemma substitute_entries_size f es :
  total entry_size (substitute_entries f es) = total entry_size es.
Proof. exact (substituted_signature_entry_size f (Sg First es)). Qed.

Lemma substitute_entries_length f es :
  length (substitute_entries f es) = length es.
Proof. apply substituted_signature_length. Qed.

Lemma substitute_entries_cons f e es :
  substitute_entries f (e :: es) =
  sub_entry (up_sub (total entry_size es) f) e :: substitute_entries f es.
Proof. reflexivity. Qed.

Lemma substitute_entries_direction f P :
  entries (sub_sg f P) = substitute_entries f (entries P).
Proof. now destruct P. Qed.

Lemma total_entry_size_app es fs :
  total entry_size (es ++ fs) = total entry_size es + total entry_size fs.
Proof. induction es; cbn; lia. Qed.

Lemma sub_entry_ext e f g : (forall i, f i = g i) -> sub_entry f e = sub_entry g e.
Proof.
  intros agree.
  pose proof (traverse_comp (fun f i => f i) (fun f i => f i) (fun f i => f i)
    up_sub up_sub up_sub (fun f g v => forall i, sub g (f i) = v i)
    (fun _ _ _ same => same) up_sub_comp) as (_ & _ & _ & _ & entries_comp & _).
  pose proof traverse_identity as (_ & _ & _ & _ & entries_identity & _).
  rewrite <- (entries_identity e var (fun _ => eq_refl)) at 1.
  now apply entries_comp.
Qed.

Lemma substitute_entries_app f es fs :
  substitute_entries f (es ++ fs) =
  substitute_entries (up_sub (total entry_size fs) f) es ++ substitute_entries f fs.
Proof.
  induction es as [|e es IH]; [reflexivity|].
  cbn [app]. rewrite !substitute_entries_cons, IH, total_entry_size_app. cbn [app].
  f_equal. apply sub_entry_ext. intro i. symmetry. apply up_sub_nested.
Qed.

Lemma up_sub_keeps n f i :
  i < n -> up_sub n f i = var i.
Proof.
  intros local. unfold up_sub.
  now rewrite (Logic.proj2 (Nat.ltb_lt _ _) local).
Qed.

Lemma locate_outside_entries es later i :
  total entry_size es <= i -> locate_ later es i = None.
Proof.
  revert later i. induction es as [|e es IH]; intros later i outside; [reflexivity|].
  cbn [total locate_] in *. destruct (i <? entry_size e) eqn:inside.
  - apply Nat.ltb_lt in inside. lia.
  - apply IH. lia.
Qed.

Lemma locate_inside_entries es later i e ls rs j :
  locate_ later es i = Some (ls, e, rs, j) -> i < total entry_size es.
Proof.
  destruct (Nat.lt_ge_cases i (total entry_size es)) as [inside|outside]; [easy|].
  now rewrite (locate_outside_entries es later i outside).
Qed.

Local Lemma locate_substituted_entries f es later later' i :
  Forall2 (fun e' e => exists f', e' = sub_entry f' e) later' later ->
  match locate_ later' (substitute_entries f es) i, locate_ later es i with
  | Some (ls', e', _, j'), Some (ls, e, rs, j) =>
      Forall2 (fun e' e => exists f', e' = sub_entry f' e) ls' ls /\
      e' = sub_entry (up_sub (total entry_size rs) f) e /\ j' = j
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert later later' i. induction es as [|e es IH]; intros later later' i same.
  - exact I.
  - rewrite substitute_entries_cons. cbn [locate_].
    assert (width : entry_size (sub_entry (up_sub (total entry_size es) f) e) = entry_size e)
      by apply entry_size_tr.
    rewrite width. destruct (i <? entry_size e).
    + now repeat split.
    + apply IH. constructor; [eexists; reflexivity|exact same].
Qed.

Lemma carrier_at_inside es i : carrier_at es i -> i < total entry_size es.
Proof.
  intros [later earlier].
  rewrite total_entry_size_app. cbn [total entry_size]. lia.
Qed.

Lemma is_carrier_inside es i : is_carrier es i = true -> i < total entry_size es.
Proof. intros found. now apply carrier_at_inside, is_carrier_iff. Qed.

Lemma carrier_at_substituted_entries f es i :
  carrier_at es i -> carrier_at (substitute_entries f es) i.
Proof.
  intros [later earlier].
  rewrite substitute_entries_app, substitute_entries_cons.
  set (local := up_sub (total entry_size (carrier :: earlier)) f).
  change (carrier_at (substitute_entries local later ++ carrier :: substitute_entries f earlier)
    (total entry_size later)).
  rewrite <- (substitute_entries_size local later).
  apply carrier_at_prefix.
Qed.

Lemma el_of_substituted_entries f es i :
  el_of (substitute_entries f es) i = el_of es i.
Proof.
  unfold el_of, locate.
  pose proof (locate_substituted_entries f es [] [] i (Forall2_nil _)) as located.
  destruct (locate_ [] (substitute_entries f es) i) as [(((ls', e'), rs'), j')|],
    (locate_ [] es i) as [(((ls, e), rs), j)|]; try contradiction; try reflexivity.
  destruct located as (later & -> & _).
  destruct later as [|p' p rest' rest [s ->] later]; [reflexivity|].
  destruct p; cbn [sub_entry tr_entry]; try (destruct e; reflexivity).
  destruct later as [|p' p rest' rest [s' ->] later]; [now destruct e|].
  now destruct p, e.
Qed.

Lemma projection_substituted_entries_iff f es i :
  proj_of (substitute_entries f es) i = None <-> proj_of es i = None.
Proof.
  unfold proj_of, locate.
  pose proof (locate_substituted_entries f es [] [] i (Forall2_nil _)) as located.
  destruct (locate_ [] (substitute_entries f es) i) as [(((ls', e'), rs'), j')|],
    (locate_ [] es i) as [(((ls, e), rs), j)|]; try contradiction; try reflexivity.
  destruct located as (later & -> & _).
  destruct later as [|p' p rest' rest [s ->] later]; [reflexivity|].
  destruct p, e; cbn [sub_entry tr_entry]; split; congruence.
Qed.

Lemma el_of_zero es : el_of es 0 = None.
Proof. destruct es as [|e es]; [reflexivity|]. destruct e; try reflexivity. now destruct k, bs. Qed.

Lemma projection_of_zero es : proj_of es 0 = None.
Proof. destruct es as [|e es]; [reflexivity|]. destruct e; try reflexivity. now destruct k, bs. Qed.

Lemma el_of_outside es i : total entry_size es <= i -> el_of es i = None.
Proof. intros outside. unfold el_of, locate. now rewrite locate_outside_entries. Qed.

Lemma projection_of_outside es i : total entry_size es <= i -> proj_of es i = None.
Proof. intros outside. unfold proj_of, locate. now rewrite locate_outside_entries. Qed.

Lemma base_type_substitution f A :
  of_maps A -> base_type (sub_ty f A) = (sub_args f (fst (base_type A)), sub f (snd (base_type A))).
Proof. induction A; [contradiction|reflexivity|exact IHA]. Qed.

Lemma of_maps_substitution f A : of_maps (sub_ty f A) <-> of_maps A.
Proof. induction A; [reflexivity|reflexivity|exact IHA]. Qed.

Lemma star_type_substitution f A : star_type (sub_ty f A) <-> star_type A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; try reflexivity.
  destruct k; [now destruct A|exact IH].
Qed.

Lemma target_el_of_substituted_entries f es A :
  el_of (substitute_entries f es) (target_of (sub_ty (up_sub (total entry_size es) f) A)) =
  el_of es (target_of A).
Proof.
  rewrite el_of_substituted_entries.
  induction A as [|Xs Z|k g A IH t u]; [reflexivity| |exact IH].
  destruct Z as [i| | | | | | | | |]; try reflexivity.
  change (el_of es (match up_sub (total entry_size es) f i with var j => j | _ => 0 end) = el_of es i).
  unfold up_sub. destruct (i <? total entry_size es) eqn:inside; [reflexivity|].
  apply Nat.ltb_ge in inside. rewrite (el_of_outside es i inside).
  destruct (f (i - total entry_size es)); try apply el_of_zero.
  apply el_of_outside. change (total entry_size es <= total entry_size es + n). lia.
Qed.

Lemma target_projection_of_substituted_entries f es A :
  proj_of (substitute_entries f es) (target_of (sub_ty (up_sub (total entry_size es) f) A)) = None <->
  proj_of es (target_of A) = None.
Proof.
  rewrite projection_substituted_entries_iff.
  induction A as [|Xs Z|k g A IH t u]; [reflexivity| |exact IH].
  destruct Z as [i| | | | | | | | |]; try reflexivity.
  change (proj_of es (match up_sub (total entry_size es) f i with var j => j | _ => 0 end) = None <->
    proj_of es i = None).
  unfold up_sub. destruct (i <? total entry_size es) eqn:inside; [reflexivity|].
  apply Nat.ltb_ge in inside. rewrite (projection_of_outside es i inside).
  destruct (f (i - total entry_size es)); try (rewrite projection_of_zero; reflexivity).
  rewrite projection_of_outside; [reflexivity|]. change (total entry_size es <= total entry_size es + n). lia.
Qed.

Lemma closed_substituted_entries f es :
  closed (substitute_entries f es) <-> closed es.
Proof.
  destruct es as [|e es]; [reflexivity|].
  rewrite substitute_entries_cons. destruct e; try reflexivity.
  - change (proj_of (substitute_entries f es) (target_of (sub_ty (up_sub (total entry_size es) f) A)) = None /\
      el_of (substitute_entries f es) (target_of (sub_ty (up_sub (total entry_size es) f) A)) = None <->
      proj_of es (target_of A) = None /\ el_of es (target_of A) = None).
    rewrite target_el_of_substituted_entries, target_projection_of_substituted_entries. reflexivity.
  - destruct es as [|e es]; [reflexivity|].
    rewrite substitute_entries_cons. destruct e; try reflexivity.
    change (el_of (substitute_entries f es) (target_of (sub_ty (up_sub (total entry_size es) f) A)) = None <->
      el_of es (target_of A) = None).
    rewrite target_el_of_substituted_entries. reflexivity.
Qed.

Lemma full_entry_substitution f e : full_entry (sub_entry f e) <-> full_entry e.
Proof. now destruct e. Qed.

Lemma full_entries_substitution f es :
  Forall full_entry (substitute_entries f es) <-> Forall full_entry es.
Proof.
  induction es as [|e es IH]; [reflexivity|].
  rewrite substitute_entries_cons, !Forall_cons_iff, full_entry_substitution, IH. reflexivity.
Qed.

Lemma not_total_ambient_substitution f es Z :
  not_total es Z -> not_total (substitute_entries f es) (sub (up_sub (total entry_size es) f) Z).
Proof.
  destruct Z as [i| | | | | | | | |]; try exact (fun _ => I).
  change (not_total es (var i) -> not_total (substitute_entries f es) (up_sub (total entry_size es) f i)).
  unfold up_sub. destruct (i <? total entry_size es) eqn:local.
  - unfold not_total, is_place.
    change ((comp_index es i <> None -> carrier_at es i) ->
      comp_index (entries (sub_sg f (Sg First es))) i <> None ->
      carrier_at (substitute_entries f es) i).
    rewrite (comp_index_substituted_signature f (Sg First es) i).
    intros keep inside. now apply carrier_at_substituted_entries, keep.
  - intros _.
    destruct (f (i - total entry_size es)) as [j| | | | | | | | |]; try exact I.
    change (is_place (substitute_entries f es) (total entry_size es + j) ->
      carrier_at (substitute_entries f es) (total entry_size es + j)).
    intros inside. exfalso. apply inside, comp_index_outside. rewrite substitute_entries_size. lia.
Qed.

Lemma recorded_substituted_entries f es t r :
  recorded es t r ->
  recorded (substitute_entries f es) (sub (up_sub (total entry_size es) f) t) r.
Proof. exact (recorded_ambient_substitution f (Sg First es) t r). Qed.

Lemma core_ambient_substitution f Z : sub f (core Z) = core (sub f Z).
Proof. exact (StructureSourceWeakening.core_substitution f Z). Qed.

Lemma over_core_substituted_entries f Z es :
  over_core Z es -> over_core (sub f Z) (substitute_entries f es).
Proof.
  unfold over_core.
  destruct (rev es) as [|a [|p rest]] eqn:ends; try contradiction; try (destruct a; contradiction).
  destruct a; try contradiction.
  assert (suffix : es = rev rest ++ [p; carrier]).
  {
    apply (f_equal (@rev entry)) in ends. rewrite rev_involutive in ends.
    cbn [rev] in ends. rewrite <- app_assoc in ends. exact ends.
  }
  intro over. rewrite suffix, substitute_entries_app, rev_app_distr.
  rewrite !substitute_entries_cons.
  change (match sub_entry (up_sub 1 f) p with
    | proj B => B = wk 1 (core (sub f Z))
    | field A _ => A = maps [var 0] (wk 1 (core (sub f Z)))
    | _ => False
    end).
  destruct p; try contradiction; cbn [sub_entry tr_entry] in *.
  - subst B. now rewrite sub_wk_ambient, core_ambient_substitution.
  - subst A.
    change (maps [var 0] (sub (up_sub 1 f) (wk 1 (core Z))) = maps [var 0] (wk 1 (core (sub f Z)))).
    now rewrite sub_wk_ambient, core_ambient_substitution.
Qed.

Lemma core_at_substituted_entries f vis Z :
  sub (up_sub (total entry_size vis) f) (core_at vis Z) =
  core_at (substitute_entries f vis) (sub f Z).
Proof.
  unfold core_at.
  now rewrite substitute_entries_size, sub_wk_ambient, core_ambient_substitution.
Qed.

Lemma fixed_in_substituted_entries f vis hid t :
  fixed_in vis hid t ->
  fixed_in (substitute_entries (up_sub (total entry_size hid) f) vis)
    (substitute_entries f hid) (sub (up_sub (total entry_size (vis ++ hid)) f) t).
Proof.
  unfold fixed_in. rewrite <- substitute_entries_app, substitute_entries_size.
  apply over_ctx_ambient_substitution.
Qed.

Lemma sub_ty_weaken_across a n f A :
  sub_ty (up_sub (a + n) f) (wk_ty a A) = wk_ty a (sub_ty (up_sub n f) A).
Proof.
  rewrite <- subst_wk_ty.
  apply sub_ty_ext. intro i. symmetry. apply up_sub_nested.
Qed.

Lemma declared_substituted_entries f es :
  declared (substitute_entries f es) =
  let '(A, r, o) := declared es in (sub_ty (up_sub (total entry_size es) f) A, r, o).
Proof.
  destruct es as [|e es]; [reflexivity|].
  rewrite substitute_entries_cons. destruct e; try reflexivity.
  - change ((wk_ty 1 (sub_ty (up_sub (total entry_size es) f) A), r, 0) =
      (sub_ty (up_sub (1 + total entry_size es) f) (wk_ty 1 A), r, 0)).
    now rewrite (sub_ty_weaken_across 1 (total entry_size es) f A).
  - destruct es as [|e es]; [reflexivity|].
    rewrite substitute_entries_cons. destruct e; try reflexivity.
    change ((wk_ty 2 (sub_ty (up_sub (total entry_size es) f) A), r, 1) =
      (sub_ty (up_sub (2 + total entry_size es) f) (wk_ty 2 A), r, 1)).
    now rewrite (sub_ty_weaken_across 2 (total entry_size es) f A).
Qed.

Definition substitute_fibration f F :=
  Fibration (sub f (base F)) (variance F) (its_side F) (sub_args f (data F)).

Lemma value_families_substitution f w :
  value_families (sub_value f w) = map (substitute_fibration f) (value_families w).
Proof.
  revert w. fix IH 1. intros [S u N F|N F|Z P]; [| |reflexivity].
  all: destruct F as [v s G|w]; [reflexivity|exact (IH w)].
Qed.

Lemma value_sign_substitution f w : value_sign (sub_value f w) = value_sign w.
Proof.
  revert w. fix IH 1. intros [S u N F|N F|Z P]; [| |reflexivity].
  all: destruct F as [v s G|w]; [reflexivity|exact (IH w)].
Qed.

Lemma el_of_fibration_width es i F :
  el_of es i = Some F -> forall N, Forall (fun D => length (data D) = fib_size) (family_data N F).
Proof.
  intros found N. destruct (SignatureScope.el_family_shape _ _ _ found) as (v & s & G & -> & width).
  now constructor.
Qed.

Lemma star_term_fibration_widths vis hid bz w :
  star_term vis hid bz w -> Forall (fun F => length (data F) = fib_size) (value_families w).
Proof.
  revert vis hid bz w.
  fix Values 5 with (Families (vis hid : list entry) (bz : option tm) (N : tm) (F : family)
    (valid : family_ok vis hid bz N F) {struct valid} :
    Forall (fun D => length (data D) = fib_size) (family_data N F)).
  - intros vis hid bz w valid. destruct valid as
      [vis hid bz So t N F family | vis hid bz N F family | vis hid bz Z P m].
    + exact (Families _ _ _ _ _ family).
    + exact (Families _ _ _ _ _ family).
    + constructor.
  - intros vis hid bz N F valid. destruct valid as
      [vis hid bz N v s G base components width | vis hid bz i F family | vis hid bz w some term].
    + constructor; [assumption|constructor].
    + exact (el_of_fibration_width _ _ _ family (var i)).
    + change (Forall (fun D => length (data D) = fib_size) (value_families (wkv (total entry_size vis) w))).
      unfold wkv, wk_value. rewrite ren_value_as_sub, value_families_substitution, Forall_map.
      eapply Forall_impl; [|exact (Values _ _ _ _ term)].
      intros D width. unfold substitute_fibration, sub_args. cbn [data]. now rewrite length_map.
Qed.

Lemma star_term_source_substitution vis hid bz w :
  star_term vis hid bz w -> forall f,
  val_source (sub_value f w) = sub f (val_source w).
Proof.
  intros valid f. destruct valid; [reflexivity|reflexivity|].
  now apply structure_source_substitution.
Qed.

Lemma star_term_projections_substitution vis hid bz w :
  star_term vis hid bz w -> forall f,
  val_total (sub_value f w) = sub f (val_total w) /\
  val_map (sub_value f w) = sub f (val_map w).
Proof.
  intros valid f. apply value_projections_substitution.
  exact (star_term_fibration_widths _ _ _ _ valid).
Qed.

Lemma sub_weakened_value a n f w :
  sub_value (up_sub (a + n) f) (wkv a w) =
  wkv a (sub_value (up_sub n f) w).
Proof.
  unfold wkv, wk_value. rewrite !ren_value_as_sub.
  transitivity (sub_value (fun i => wk a (up_sub n f i)) w).
  - apply StructureSourceSubstitution.sub_value_comp. intro i.
    pose proof (sub_wk_across a n f (var i)) as across.
    exact across.
  - symmetry. apply StructureSourceSubstitution.sub_value_comp. intro i.
    symmetry. apply wk_as_sub.
Qed.

Lemma sub_wk_family f a F :
  sub_fam (up_sub a f) (wk_fam a F) = wk_fam a (sub_fam f F).
Proof.
  destruct F as [v s G|w].
  - change (Fam v s (map (sub (up_sub a f)) (map (wk a) G)) =
      Fam v s (map (wk a) (map (sub f) G))).
    f_equal. rewrite !map_map. apply map_ext. intro t. apply sub_wk_ambient.
  - change (Val (sub_value (up_sub a f) (wkv a w)) = Val (wkv a (sub_value f w))).
    f_equal.
    pose proof (sub_weakened_value a 0 f w) as across.
    rewrite Nat.add_0_r in across. rewrite across.
    assert (zero : forall i, up_sub 0 f i = f i).
    { intro i. change (up_sub 0 f (0 + i) = f i). now rewrite up_sub_shift, wk_zero. }
    pose proof (sub_entry_ext (over_value w None) _ _ zero) as value.
    injection value as same. change (sub_value (up_sub 0 f) w = sub_value f w) in same. now rewrite same.
Qed.
