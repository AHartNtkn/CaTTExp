(* Fibration types and their displayed data commute with opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingBuilders UnfoldingCell UnfoldingComposite
  UnfoldingHom UnfoldingSubstitution UnfoldingValues UnfoldingWhisk.

Section Fibration.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation E := (unfold_entry h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation H' := (unfold_hom h b).
Local Abbreviation C' := (unfold_cel h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).

Local Definition elementary_fixed_entry e : Prop :=
  match e with carrier => True | field A _ => T A = A | _ => False end.

Local Lemma unfold_elementary_signature d width es args :
  Forall elementary_fixed_entry es -> Sg' (sig d width es args) = sig d width es (Args args).
Proof.
  intro fixed. apply unfold_sig_from_template. cbn [unfold_sg].
  assert (record_fields : forall prefix width e, elementary_fixed_entry e ->
    E (record prefix (lower_entry width e)) = record prefix (lower_entry width e)).
  { intros prefix width' e stable. destruct e; try contradiction; try reflexivity.
    cbn [elementary_fixed_entry] in stable.
    match type of stable with T ?A = _ => set (A' := ren_ty (fun i => width' - 1 - i) A) end.
    change (field (T A') (map (shortest prefix) (inputs (view A'))) =
      field A' (map (shortest prefix) (inputs (view A')))).
    unfold A'. now rewrite unfold_ren_ty, stable. }
  assert (accumulate : forall prefix,
    map E prefix = prefix ->
    map E (fold_left (fun es e => record es (lower_entry (width + total entry_size es) e) :: es) es prefix) =
    fold_left (fun es e => record es (lower_entry (width + total entry_size es) e) :: es) es prefix).
  { induction fixed as [|e es stable rest IH]; intros prefix same; [exact same|].
    cbn [fold_left]. apply IH. cbn [map]. now rewrite record_fields, same. }
  now rewrite accumulate.
Qed.

Lemma unfold_arrv v s W Z t u : T (arrv v s W Z t u) = arrv v s (U W) (U Z) (U t) (U u).
Proof. now destruct v. Qed.

Local Lemma unfold_celv v s W Z t u a : C' (celv v s W Z t u a) = celv v s (U W) (U Z) (U t) (U u) (U a).
Proof.
  unfold celv, unfold_cel. cbn [hom_of term]. now rewrite unfold_view, unfold_arrv.
Qed.

Local Lemma unfold_thenv v m n : C' (thenv v m n) = thenv v (C' m) (C' n).
Proof. destruct v; apply unfold_seqc. Qed.

Local Lemma unfold_eqc m n : T (eqc m n) = eqc (C' m) (C' n).
Proof. unfold eqc. apply unfold_eq. Qed.

Lemma unfold_comma_sg v s E X p : Sg' (comma_sg v s E X p) = comma_sg v s (U E) (U X) (U p).
Proof.
  apply unfold_elementary_signature. repeat constructor.
  cbn [elementary_fixed_entry op_]. rewrite unfold_arrv, unfold_thenm. reflexivity.
Qed.

Local Lemma unfold_lsg v s T E u : Sg' (Lsg v s T E u) = Lsg v s (U T) (U E) (U u).
Proof. apply unfold_comma_sg. Qed.

Local Lemma unfold_rsg v s E X p T_ u u' a :
  Sg' (Rsg v s E X p T_ u u' a) = Rsg v s (U E) (U X) (U p) (U T_) (U u) (U u') (U a).
Proof.
  unfold Rsg. cbn zeta. apply unfold_elementary_signature.
  do 3 (constructor; [reflexivity|]).
  constructor; [cbn [elementary_fixed_entry op_]; now rewrite unfold_arrv, unfold_thenm|].
  constructor; [cbn [elementary_fixed_entry op_]; now rewrite unfold_arrv, !unfold_thenm|].
  constructor; [|constructor]. cbn [elementary_fixed_entry op_].
  rewrite unfold_eqc, !unfold_postc, unfold_thenv, !unfold_postc, unfold_pre, !unfold_celv, !unfold_thenm.
  reflexivity.
Qed.

Local Lemma unfold_distr v s A B g0 g1 x g2 y X p :
  U (distr v s A B g0 g1 x g2 y X p) = distr v s (U A) (U B) (U g0) (U g1) (U x) (U g2) (U y) (U X) (U p).
Proof.
  unfold distr. cbn zeta. rewrite unfold_gencoh.
  cbn [unfold_ctx map]. rewrite !unfold_arrv, unfold_eqc, unfold_postc, !unfold_thenv, !unfold_postc, !unfold_celv.
  reflexivity.
Qed.

Local Lemma unfold_comma v s E X p i : U (comma v s E X p i) = comma v s (U E) (U X) (U p) i.
Proof. unfold comma. cbn [unfold_tm]. now rewrite unfold_comma_sg. Qed.

Local Lemma unfold_lsg_gen v s E X p i : U (gen (Lsg v s E X p) i) = gen (Lsg v s (U E) (U X) (U p)) i.
Proof. cbn [unfold_tm]. now rewrite unfold_lsg. Qed.

Local Lemma unfold_rsg_gen v s E X p T_ u u' a i :
  U (gen (Rsg v s E X p T_ u u' a) i) = gen (Rsg v s (U E) (U X) (U p) (U T_) (U u) (U u') (U a)) i.
Proof. cbn [unfold_tm]. now rewrite unfold_rsg. Qed.

Local Lemma unfold_chi v s E X p T_ u u' a :
  U (chi v s E X p T_ u u' a) = chi v s (U E) (U X) (U p) (U T_) (U u) (U u') (U a).
Proof.
  unfold chi. cbn zeta.
  lazymatch goal with |- U (lft ?P ?args ?i) = ?goal =>
    change (lft (Sg' P) (Args args) i = goal) end.
  rewrite unfold_rsg. cbn [unfold_args map]. rewrite unfold_distr.
  repeat match goal with |- context [U (term ?c)] => change (U (term c)) with (term (C' c)) end.
  rewrite !unfold_postc, unfold_thenv, !unfold_pre, !unfold_celv, !unfold_thenm, !unfold_lsg_gen.
  reflexivity.
Qed.

Lemma unfold_Inv1 X Y : T (Inv1 X Y) = Inv1 (U X) (U Y).
Proof. apply unfold_eqT. Qed.

Lemma unfold_Inv2 X Y f c : T (Inv2 X Y f c) = Inv2 (U X) (U Y) (U f) (U c).
Proof. unfold Inv2. now rewrite unfold_eqT, unfold_cong_T. Qed.

Local Lemma unfold_cart1 v s E X p T_ u u' a :
  T (cart1 v s E X p T_ u u' a) = cart1 v s (U E) (U X) (U p) (U T_) (U u) (U u') (U a).
Proof. unfold cart1. now rewrite unfold_Inv1, unfold_lsg_gen, unfold_rsg_gen. Qed.

Local Lemma unfold_cart2 v s E X p T_ u u' a j :
  T (cart2 v s E X p T_ u u' a j) = cart2 v s (U E) (U X) (U p) (U T_) (U u) (U u') (U a) (U j).
Proof. unfold cart2. now rewrite unfold_Inv2, unfold_lsg_gen, unfold_rsg_gen, unfold_chi. Qed.

Local Lemma unfold_lift_ty v s E X p T_ g f phi i al o l c j :
  T (lift_ty v s E X p T_ g f phi i al o l c j) =
  lift_ty v s (U E) (U X) (U p) (U T_) (U g) (U f) (U phi) i (U al) (U o) (U l) (U c) (U j).
Proof.
  destruct i as [|[|[|[|[|i]]]]]; cbn [lift_ty].
  - reflexivity.
  - now rewrite unfold_eqT, unfold_thenm.
  - apply unfold_arrv.
  - destruct v; rewrite unfold_eqc, unfold_seqc, unfold_postc, !unfold_celv, !unfold_thenm;
      unfold unfold_cel, cellT; cbn [hom_of term];
      rewrite unfold_view, unfold_arrow_in, unfold_last_gap, unfold_view;
      reflexivity.
  - apply unfold_cart1.
  - apply unfold_cart2.
Qed.

Lemma unfold_fib_ty v s X E p i al o l c j :
  T (fib_ty v s X E p i al o l c j) = fib_ty v s (U X) (U E) (U p) i (U al) (U o) (U l) (U c) (U j).
Proof. destruct i as [|[|i]]; [reflexivity|reflexivity|]. cbn [fib_ty]. now rewrite unfold_lift_ty, !unfold_comma. Qed.

Theorem unfold_fib_ty_at v s X G i : T (fib_ty_at v s X G i) = fib_ty_at v s (U X) (Args G) i.
Proof. unfold fib_ty_at. now rewrite unfold_fib_ty, !unfold_part_of. Qed.
End Fibration.
