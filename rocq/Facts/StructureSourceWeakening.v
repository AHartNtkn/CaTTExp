(* Recover the weakening of a structure source from the record on its total object. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import ScopeReflection ScopeTraversal SourceSubstitution Substitution.

Local Definition projection_target e := match e with
  | proj B => Some B
  | field (maps Xs B) _ => match Xs with
    | [x] => match x with var 0 => Some B | _ => None end
    | _ => None end
  | _ => None end.

Local Definition signature_projection P := match rev (entries P) with
  | carrier :: e :: _ => projection_target e
  | _ => None end.

Local Lemma over_core_projection P Z :
  over_core Z (entries P) <-> signature_projection P = Some (wk 1 (core Z)).
Proof.
  unfold over_core, signature_projection.
  destruct (rev (entries P)) as [|e [|f rest]]; try (split; [contradiction|discriminate]).
  all: destruct e; try (split; [contradiction|discriminate]).
  destruct f; try (split; [contradiction|discriminate]).
  - cbn [projection_target]. split; congruence.
  - destruct A as [|Xs B|k g A t u]; try (split; discriminate).
    destruct Xs as [|x [|y Xs]]; try (split; discriminate).
    destruct x; try (split; discriminate).
    destruct n; cbn [projection_target]; split; congruence.
Qed.

Local Lemma rename_projection f e :
  projection_target (tr_entry (nat -> nat) (fun f i => var (f i)) up_ren (up_ren 1 f) e) =
  option_map (ren (up_ren 1 f)) (projection_target e).
Proof.
  destruct e; try reflexivity.
  destruct A as [|Xs B|k g A t u]; try reflexivity.
  destruct Xs as [|x [|y Xs]]; try reflexivity.
  destruct x; try reflexivity.
  now destruct n.
Qed.

Local Lemma rename_signature_end f d prefix tail :
  exists remainder,
    rev (entries (tr_sg (nat -> nat) (fun f i => var (f i)) up_ren f (Sg d (prefix ++ tail)))) =
    rev (entries (tr_sg (nat -> nat) (fun f i => var (f i)) up_ren f (Sg d tail))) ++ remainder.
Proof.
  induction prefix as [|e prefix [rest IH]].
  - exists []. now rewrite app_nil_r.
  - set (e' := tr_entry (nat -> nat) (fun f i => var (f i)) up_ren
      (up_ren (total entry_size (prefix ++ tail)) f) e).
    exists (rest ++ [e']).
    change (rev (entries (tr_sg (nat -> nat) (fun f i => var (f i)) up_ren f (Sg d (prefix ++ tail)))) ++ [e'] =
      rev (entries (tr_sg (nat -> nat) (fun f i => var (f i)) up_ren f (Sg d tail))) ++ (rest ++ [e'])).
    now rewrite IH, <- app_assoc.
Qed.

Local Lemma rename_signature_projection f P :
  signature_projection (tr_sg (nat -> nat) (fun f i => var (f i)) up_ren f P) =
  option_map (ren (up_ren 1 f)) (signature_projection P).
Proof.
  destruct P as [d es].
  unfold signature_projection. cbn [entries].
  destruct (rev es) as [|e [|p rest]] eqn:ends.
  - apply (f_equal (@rev entry)) in ends. rewrite rev_involutive in ends. now subst es.
  - apply (f_equal (@rev entry)) in ends. rewrite rev_involutive in ends. subst es.
    now destruct e.
  - assert (parts : es = rev rest ++ [p; e]).
    { rewrite <- (rev_involutive es), ends. cbn [rev]. now rewrite <- app_assoc. }
    destruct (rename_signature_end f d (rev rest) [p; e]) as [remainder back].
    rewrite parts, back.
    destruct e; try reflexivity.
    change (projection_target
      (tr_entry (nat -> nat) (fun f i => var (f i)) up_ren (up_ren 1 f) p) =
      option_map (ren (up_ren 1 f)) (projection_target p)).
    apply rename_projection.
Qed.

Local Lemma ambient_weakening_target a B C :
  ren (wk_in 1 a) B = wk 1 C -> wk a (unwk a C) = C.
Proof.
  intro eq. set (crop := fun i => a + (i - a)).
  assert (normalize : wk a (unwk a C) = ren crop C).
  { unfold wk, unwk. now apply ren_ren. }
  assert (fixed : ren (up_ren 1 crop) (ren (wk_in 1 a) B) = ren (wk_in 1 a) B).
  {
    apply ren_ren. intros [|i]; [reflexivity|].
    change (up_ren 1 crop (up_ren 1 (Nat.add a) (1+i)) = up_ren 1 (Nat.add a) (1+i)).
    rewrite !shift_lookup. unfold crop. lia.
  }
  assert (commute : ren (up_ren 1 crop) (wk 1 C) = wk 1 (ren crop C)).
  {
    unfold wk. transitivity (ren (fun i => 1 + crop i) C).
    - apply ren_ren, shift_lookup.
    - symmetry. now apply ren_ren.
  }
  rewrite eq, commute, <- normalize in fixed.
  apply (f_equal (unwk 1)) in fixed. now rewrite !unwk_wk in fixed.
Qed.

Local Lemma projection_of_core Z :
  signature_projection (core_sg Z) = Some (wk 1 Z).
Proof. reflexivity. Qed.

Local Lemma core_weakening_reflection a Z :
  over_ctx a (core Z) -> wk a (unwk a Z) = Z.
Proof.
  intros [t eq]. destruct t; try discriminate.
  injection eq as core_signature _.
  pose proof (projection_of_core Z) as projected.
  rewrite <- core_signature in projected. unfold wk_sg in projected.
  rewrite rename_signature_projection in projected.
  destruct (signature_projection S) as [B|]; try discriminate.
  injection projected as lifted. exact (ambient_weakening_target _ _ _ lifted).
Qed.

Local Lemma core_substitution f Z : sub f (core Z) = core (sub f Z).
Proof.
  unfold core, core_sg, sig, sig_with.
  match goal with
  | |- sub _ (gen (sub_sg _ ?P) 0) = _ => set (template := P)
  end.
  change (sub f ((gen template 0)[! [Z]]) =
    (gen template 0)[! sub_args f [Z]]).
  apply subst_scoped_macro, check_tm_scope_sound. vm_compute. reflexivity.
Qed.

Local Lemma core_renaming f Z : ren f (core Z) = core (ren f Z).
Proof.
  assert (as_sub : forall t, ren f t = sub (fun i => var (f i)) t).
  { intro t. pose proof (ren_ty_as_sub f (maps [] t)) as same. now injection same. }
  rewrite !as_sub. apply core_substitution.
Qed.

Local Lemma core_weakening a Z : wk a (core Z) = core (wk a Z).
Proof. apply core_renaming. Qed.

Lemma over_core_renaming f Z P :
  over_core Z (entries P) ->
  over_core (ren f Z) (entries (tr_sg (nat -> nat) (fun f i => var (f i)) up_ren f P)).
Proof.
  rewrite !over_core_projection, rename_signature_projection.
  intros projected. rewrite projected. cbn [option_map].
  f_equal. rewrite <- core_renaming.
  unfold wk. transitivity (ren (fun i => 1 + f i) (core Z)).
  - apply ren_ren, shift_lookup.
  - symmetry. now apply ren_ren.
Qed.

Local Lemma lifted_target_injective a B C :
  ren (wk_in 1 a) B = ren (wk_in 1 a) C -> B = C.
Proof.
  intro eq. apply (f_equal (ren (up_ren 1 (fun i => i - a)))) in eq.
  assert (retract : forall i, up_ren 1 (fun j => j - a) (wk_in 1 a i) = Nat.add 0 i).
  {
    intros [|i]; [reflexivity|].
    change (up_ren 1 (fun j => j - a) (up_ren 1 (Nat.add a) (1+i)) = 1+i).
    rewrite !shift_lookup. lia.
  }
  rewrite !(ren_ren _ _ _ retract) in eq.
  change (wk 0 B = wk 0 C) in eq. now rewrite !wk_zero in eq.
Qed.

Local Lemma project_weakened_core a Z P :
  over_core Z (entries (wk_sg a P)) ->
  wk a (unwk a Z) = Z /\ over_core (unwk a Z) (entries P).
Proof.
  intros over.
  apply over_core_projection in over.
  unfold wk_sg in over. rewrite rename_signature_projection in over.
  destruct (signature_projection P) as [B|] eqn:projected; [|discriminate].
  injection over as lifted.
  change (ren (wk_in 1 a) B = wk 1 (core Z)) in lifted.
  assert (core_wk : wk a (unwk a (core Z)) = core Z) by now apply ambient_weakening_target in lifted.
  assert (Z_wk : wk a (unwk a Z) = Z).
  { apply core_weakening_reflection. now exists (unwk a (core Z)). }
  split; [exact Z_wk|].
  apply over_core_projection. rewrite projected.
  f_equal. apply (lifted_target_injective a). rewrite lifted.
  assert (commute : ren (wk_in 1 a) (wk 1 (core (unwk a Z))) =
    wk 1 (wk a (core (unwk a Z)))).
  {
    unfold wk. transitivity (ren (fun i => 1 + (a+i)) (core (unwk a Z))).
    - apply ren_ren, shift_lookup.
    - symmetry. now apply ren_ren.
  }
  now rewrite commute, (core_weakening a (unwk a Z)), Z_wk.
Qed.

Lemma recorded_structure_weakening es Z P r :
  recorded es (val_total (structure Z P)) (Some r) ->
  over_core Z (entries P) ->
  let a := total entry_size (firstn (length es - r) es) in
  exists Z0 P0, structure Z P = wkv a (structure Z0 P0) /\ over_core Z0 (entries P0).
Proof.
  cbn [val_total]. intros [_ [t eq]] over.
  set (a := total entry_size (firstn (length es - r) es)) in *.
  destruct t; try discriminate.
  injection eq as P_eq _.
  subst P.
  destruct (project_weakened_core a Z S over) as [Z_eq core0].
  exists (unwk a Z), S. split; [|exact core0].
  change (structure Z (wk_sg a S) = structure (wk a (unwk a Z)) (wk_sg a S)).
  now rewrite Z_eq.
Qed.

Lemma structure_projection_scope n Z P :
  over_core Z (entries P) -> scoped_sg n P -> scoped_tm n (val_source (structure Z P)).
Proof.
  destruct P as [d es]. cbn [entries].
  unfold over_core.
  destruct (rev es) as [|e [|f rest]] eqn:ends; intros over scope; try contradiction.
  all: destruct e; try contradiction.
  assert (shape : es = rev rest ++ [f; carrier]).
  { rewrite <- (rev_involutive es), ends. cbn [rev]. now rewrite <- app_assoc. }
  pose proof (scoped_sg_skipn n d (length (rev rest)) es scope) as projection.
  rewrite shape, skipn_app, skipn_all, Nat.sub_diag in projection.
  destruct projection as [head _].
  cbn [val_source entries]. rewrite ends.
  destruct f; try contradiction; subst.
  - change (scoped_tm n (unwk 1 (wk 1 (core Z)))).
    rewrite unwk_wk. now apply wk_tm_scope_iff in head.
  - change (scoped_tm n (unwk 1 (wk 1 (core Z)))).
    rewrite unwk_wk.
    change ((scoped_tm (1+n) (var 0) /\ True) /\ scoped_tm (1+n) (wk 1 (core Z))) in head.
    apply (Logic.proj1 (wk_tm_scope_iff (core Z) n 1)). exact (Logic.proj2 head).
Qed.
