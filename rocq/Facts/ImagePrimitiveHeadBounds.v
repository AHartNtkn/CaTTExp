(* Head bounds for image builders, with the displayed arrows treated symbolically. *)
From CaTTExp.Kernel Require Import Operations.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds PrimitiveMapHeadBounds PrimitiveCoreHeadBounds.

Lemma arrow_term_head_bound n c : bounded_arrow n c -> term_head_bound (term c) <= n.
Proof. intro arrow. exact (Logic.proj2 (bounded_arrow_cell n c arrow)). Qed.

Lemma arrow_hom_head_bound n c : bounded_arrow n c -> bounded_hom n (hom_of c).
Proof. intro arrow. exact (Logic.proj1 (bounded_arrow_cell n c arrow)). Qed.

Lemma bounded_eqc n a b :
  bounded_arrow n a -> bounded_arrow n b -> type_head_bound (eqc a b) <= n.
Proof.
  intros left right. apply bounded_eq; [now apply arrow_hom_head_bound|now apply arrow_term_head_bound|now apply arrow_term_head_bound].
Qed.

Local Lemma bounded_arrow_back n W Z x y c :
  bounded_terms n [W; Z; x; y; c] -> term_head_bound (arrow_back W Z x y c) <= n.
Proof.
  intro args. unfold arrow_back. apply bounded_gencoh.
  - repeat constructor; apply Nat.le_0_l.
  - apply Nat.le_0_l.
  - exact args.
Qed.

Local Lemma bounded_arrow_H1 n W Z x y c :
  bounded_terms n [W; Z; x; y; c] -> term_head_bound (arrow_of (H1 W Z) x y c) <= n.
Proof.
  intro heads. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (W_bound & Z_bound & x_bound & y_bound & c_bound & _).
  change (term_head_bound (cong_T (maps [W] Z) x y c) <= n).
  apply bounded_cong_T; try assumption.
  apply bounded_maps. now split; [constructor|].
Qed.

Local Definition bounding_move n move : Prop :=
  forall W Z x x' c y y' d z,
    bounded_terms n [W; Z; x; x'; c; y; y'; d] -> bounded_arrow n z ->
    bounded_arrow n (move W Z x x' c y y' d z).

Local Lemma bounded_move_in n : bounding_move n move_in.
Proof.
  intros W Z x x' c y y' d z heads z_bound.
  apply Forall_cons_iff in heads as [W_bound heads].
  apply Forall_cons_iff in heads as [Z_bound heads].
  apply Forall_cons_iff in heads as [x_bound heads].
  apply Forall_cons_iff in heads as [x'_bound heads].
  apply Forall_cons_iff in heads as [c_bound heads].
  apply Forall_cons_iff in heads as [y_bound heads].
  apply Forall_cons_iff in heads as [y'_bound heads].
  apply Forall_cons_iff in heads as [d_bound _].
  unfold move_in. apply bounded_seqc_arrow.
  - apply bounded_arrow_eta. repeat constructor; try assumption.
    apply bounded_arrow_H1. now repeat constructor.
  - apply bounded_seqc_arrow; [exact z_bound|].
    apply bounded_arrow_eta. repeat constructor; try assumption.
    apply bounded_arrow_back. now repeat constructor.
Qed.

Local Lemma bounded_move_out n : bounding_move n move_out.
Proof.
  intros W Z x x' c y y' d z heads z_bound.
  apply Forall_cons_iff in heads as [W_bound heads].
  apply Forall_cons_iff in heads as [Z_bound heads].
  apply Forall_cons_iff in heads as [x_bound heads].
  apply Forall_cons_iff in heads as [x'_bound heads].
  apply Forall_cons_iff in heads as [c_bound heads].
  apply Forall_cons_iff in heads as [y_bound heads].
  apply Forall_cons_iff in heads as [y'_bound heads].
  apply Forall_cons_iff in heads as [d_bound _].
  unfold move_out. apply bounded_seqc_arrow.
  - apply bounded_arrow_eta. repeat constructor; try assumption.
    apply bounded_arrow_back. now repeat constructor.
  - apply bounded_seqc_arrow; [exact z_bound|].
    apply bounded_arrow_eta. repeat constructor; try assumption.
    apply bounded_arrow_H1. now repeat constructor.
Qed.

Local Lemma bounded_reassoc n move W H X L h a b p z :
  bounding_move n move -> bounded_terms n [W; H; X; L; h; a; b; p] ->
  bounded_arrow n z -> bounded_arrow n (reassoc move W H X L h a b p z).
Proof.
  intros transport heads witness. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (W_bound & H_bound & X_bound & L_bound & h_bound & a_bound & b_bound & p_bound & _).
  unfold reassoc. apply transport; [|exact witness].
  repeat constructor; try assumption.
  - apply bounded_thenm. repeat constructor; try assumption.
    apply bounded_thenm. now repeat constructor.
  - apply bounded_comp3. now repeat constructor.
  - apply bounded_assoc. now repeat constructor.
  - apply bounded_thenm. repeat constructor; try assumption.
    apply bounded_thenm. now repeat constructor.
  - apply bounded_comp3. now repeat constructor.
  - apply bounded_assoc. now repeat constructor.
Qed.

Local Lemma bounded_arrows_over n X L p :
  bounded_terms n [X; L; p] -> signature_head_bound (arrows_over X L p) <= n.
Proof.
  intro heads. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (X_bound & L_bound & p_bound & _).
  unfold arrows_over. apply bounded_comma_ob_sg. now repeat constructor.
Qed.

Local Ltac primitive_image_bounds :=
  repeat first [
    match goal with
    | bounded : ?P |- ?goal_type => constr_eq P goal_type; exact bounded
    end |
    match goal with
    | |- Forall _ [] => constructor
    | |- Forall _ (_ :: _) => constructor
    | |- 0 <= _ => apply Nat.le_0_l
    | |- bounded_terms _ [] => constructor
    | |- bounded_terms _ (_ :: _) => constructor
    | |- bounded_types _ [] => constructor
    | |- bounded_types _ (_ :: _) => constructor
    | |- bounded_entries _ [] => constructor
    | |- bounded_entries _ (_ :: _) => constructor
    | |- term_head_bound (var _) <= _ => apply bounded_var
    | |- term_head_bound (gen _ _) <= _ => apply bounded_gen
    | |- term_head_bound (wk _ _) <= _ => apply rename_term_head_bound
    | |- type_head_bound (wk_ty _ _) <= _ => apply rename_type_head_bound
    | |- term_head_bound (thenm _ _ _ _ _) <= _ => apply bounded_thenm
    | |- term_head_bound (comp3 _ _ _ _ _ _ _) <= _ => apply bounded_comp3
    | |- term_head_bound (assoc _ _ _ _ _ _ _) <= _ => apply bounded_assoc
    | |- term_head_bound (refl _ _) <= _ => apply bounded_refl
    | |- term_head_bound (term _) <= _ => apply arrow_term_head_bound
    | |- signature_head_bound (arrows_over _ _ _) <= _ => apply bounded_arrows_over
    | |- bounded_hom _ (hom_of _) => apply arrow_hom_head_bound
    | |- bounded_hom _ (view _) => apply bounded_view
    | |- bounded_arrow _ (Hc _ _ _ _ _) => apply bounded_arrow_eta
    | |- bounded_arrow _ (pre _ _ _) => apply bounded_pre_arrow
    | |- bounded_arrow _ (postc _ _ _) => apply bounded_postc_arrow
    | |- bounded_arrow _ (reassoc move_in _ _ _ _ _ _ _ _ _) =>
        apply bounded_reassoc; [apply bounded_move_in| |]
    | |- bounded_arrow _ (reassoc move_out _ _ _ _ _ _ _ _ _) =>
        apply bounded_reassoc; [apply bounded_move_out| |]
    | |- bounded_arrow _ (move_in _ _ _ _ _ _ _ _ _) => apply bounded_move_in
    | |- bounded_arrow _ (move_out _ _ _ _ _ _ _ _ _) => apply bounded_move_out
    | |- term_head_bound (gencoh _ _ _) <= _ => apply bounded_gencoh
    | |- type_head_bound star <= _ => apply Nat.le_0_l
    | |- type_head_bound (ty_of _) <= _ => apply bounded_ty_of
    | |- type_head_bound (cell _ _ _ _ _) <= _ => apply bounded_cell; split; [|split]
    | |- type_head_bound (maps _ _) <= _ => apply bounded_maps; split
    | |- type_head_bound (eq_ _ _ _) <= _ => apply bounded_eq
    | |- type_head_bound (eqT _ _ _) <= _ => apply bounded_eqT
    | |- type_head_bound (eqc _ _) <= _ => apply bounded_eqc
    | |- entry_head_bound (field ?A _) <= ?n => change (type_head_bound A <= n)
    | |- entry_head_bound (op_ ?A) <= ?n => change (type_head_bound A <= n)
    | |- entry_head_bound (over ?t) <= ?n => change (term_head_bound t <= n)
    end].

Local Lemma bounded_filler_entries n H a b g :
  bounded_terms n [H; a; b; g] ->
  let X := var 0 in let L := var 1 in let p := var 2 in
  let W := var 3 in let h := var 4 in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let hg := pre W h (Hc H L (thenm H X L a p) (thenm H X L b p) g) in
  bounded_entries n [carrier; op_ (maps [W] H); op_ (cell To 1 (maps [W] X) ha hb);
    op_ (eqc hg (reassoc move_in W H X L h a b p (postc (Hc W X ha hb (var 5)) L p)))].
Proof.
  intro heads. cbv zeta.
  apply Forall_cons_iff in heads as [H_bound heads].
  apply Forall_cons_iff in heads as [a_bound heads].
  apply Forall_cons_iff in heads as [b_bound heads].
  apply Forall_cons_iff in heads as [g_bound _].
  constructor; [apply Nat.le_0_l|]. primitive_image_bounds.
Qed.

Local Lemma bounded_fillers_over n X L p :
  bounded_terms n [X; L; p] -> signature_head_bound (fillers_over X L p) <= n.
Proof.
  intro heads.
  pose (P := arrows_over (var 0) (var 1) (var 2)).
  assert (P_bound : signature_head_bound P <= n).
  { apply bounded_arrows_over. do 3 (constructor; [apply bounded_var|]). constructor. }
  assert (generators : bounded_terms n [gen P 0; gen P 1; gen P 2; gen P 3]).
  { do 4 (constructor; [exact P_bound|]). constructor. }
  pose proof (bounded_filler_entries n (gen P 0) (gen P 1) (gen P 2) (gen P 3) generators) as entries_bound.
  unfold fillers_over. apply bounded_sig; [exact entries_bound|exact heads].
Qed.

Local Lemma bounded_point_con n left g A u C p s :
  type_head_bound A <= n -> term_head_bound u <= n ->
  type_head_bound C <= n -> term_head_bound p <= n -> bounded_terms n s ->
  term_head_bound (con (ordinary_motive (ePt left g A u)) C p s) <= n.
Proof.
  intros A_bound u_bound C_bound p_bound args.
  change (Nat.max (Nat.max (type_head_bound A) (term_head_bound u))
    (Nat.max (type_head_bound C) (Nat.max (term_head_bound p) (args_head_bound s))) <= n).
  rewrite !Nat.max_lub_iff. repeat split; try assumption.
  now apply list_head_bound_iff.
Qed.

Local Ltac image_signature_bound :=
  repeat first [progress primitive_image_bounds |
    match goal with
    | |- signature_head_bound (fillers_over _ _ _) <= _ => apply bounded_fillers_over
    | |- term_head_bound (con (ordinary_motive (ePt _ _ _ _)) _ _ _) <= _ => apply bounded_point_con
    end].

Local Lemma bounded_full_omega n X L p d od :
  bounded_terms n [X; L; p; d; od] -> term_head_bound (full_omega X L p d od) <= n.
Proof.
  intro heads. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (X_bound & L_bound & p_bound & d_bound & od_bound & _).
  assert (P_bound : signature_head_bound (arrows_over X L p) <= n)
    by (apply bounded_arrows_over; image_signature_bound).
  assert (Q_bound : signature_head_bound (fillers_over X L p) <= n)
    by (apply bounded_fillers_over; image_signature_bound).
  set (P := arrows_over X L p) in *.
  set (Q := fillers_over X L p) in *.
  unfold full_omega. fold P Q. cbv zeta.
  set (H := gen P 0). set (a := gen P 1). set (b := gen P 2). set (g := gen P 3).
  set (W := gen Q 0). set (h := gen Q 1). set (r := gen Q 2). set (e := gen Q 3).
  assert (H_bound : term_head_bound H <= n) by exact (bounded_gen n P 0 P_bound).
  assert (a_bound : term_head_bound a <= n) by exact (bounded_gen n P 1 P_bound).
  assert (b_bound : term_head_bound b <= n) by exact (bounded_gen n P 2 P_bound).
  assert (g_bound : term_head_bound g <= n) by exact (bounded_gen n P 3 P_bound).
  assert (W_bound : term_head_bound W <= n) by exact (bounded_gen n Q 0 Q_bound).
  assert (h_bound : term_head_bound h <= n) by exact (bounded_gen n Q 1 Q_bound).
  assert (r_bound : term_head_bound r <= n) by exact (bounded_gen n Q 2 Q_bound).
  assert (e_bound : term_head_bound e <= n) by exact (bounded_gen n Q 3 Q_bound).
  clearbody H a b g W h r e.
  apply bounded_glue.
  - image_signature_bound.
  - image_signature_bound.
  - cbn [map snd].
    constructor; [image_signature_bound|].
    constructor; [image_signature_bound|].
    constructor; [image_signature_bound|].
    constructor; [image_signature_bound|constructor].
Qed.

Local Lemma bounded_over n w : term_head_bound w <= n -> entry_head_bound (over w) <= n.
Proof. exact (fun bound => bound). Qed.

Local Lemma bounded_full_entries n L x index :
  term_head_bound L <= n -> bounded_entries n (full_entries L x index).
Proof.
  intro L_bound. unfold full_entries. cbv zeta.
  set (P := arrows_over (var x) L (var (S x))).
  set (Q := fillers_over (var x) L (var (S x))).
  assert (P_bound : signature_head_bound P <= n)
    by (apply bounded_arrows_over; repeat constructor; auto using bounded_var).
  assert (Q_bound : signature_head_bound Q <= n)
    by (apply bounded_fillers_over; repeat constructor; auto using bounded_var).
  set (H := gen P 0). set (a := gen P 1). set (b := gen P 2). set (g := gen P 3).
  set (W := gen Q 0). set (h := gen Q 1). set (r := gen Q 2).
  assert (H_bound : term_head_bound H <= n) by exact (bounded_gen n P 0 P_bound).
  assert (a_bound : term_head_bound a <= n) by exact (bounded_gen n P 1 P_bound).
  assert (b_bound : term_head_bound b <= n) by exact (bounded_gen n P 2 P_bound).
  assert (g_bound : term_head_bound g <= n) by exact (bounded_gen n P 3 P_bound).
  assert (W_bound : term_head_bound W <= n) by exact (bounded_gen n Q 0 Q_bound).
  assert (h_bound : term_head_bound h <= n) by exact (bounded_gen n Q 1 Q_bound).
  assert (r_bound : term_head_bound r <= n) by exact (bounded_gen n Q 2 Q_bound).
  clearbody H a b g W h r.
  constructor; [image_signature_bound|].
  constructor; [image_signature_bound|].
  constructor; [image_signature_bound|].
  constructor; [|constructor].
  apply bounded_over. apply bounded_full_omega. repeat constructor; auto using bounded_var.
Qed.

Lemma bounded_Img_sg n G L g :
  bounded_terms n [G; L; g] -> signature_head_bound (Img_sg G L g) <= n.
Proof.
  intros args. unfold Img_sg. apply bounded_sig; [|exact args].
  apply Forall_app. split.
  - repeat constructor; apply Nat.le_0_l.
  - apply Forall_app. split.
    + apply bounded_full_entries, bounded_var.
    + repeat constructor; apply Nat.le_0_l.
Qed.

Lemma bounded_Img n G L g :
  bounded_terms n [G; L; g] -> term_head_bound (Img G L g) <= n.
Proof.
  intro args. unfold Img.
  exact (bounded_gen n (Img_sg G L g) 0 (bounded_Img_sg n G L g args)).
Qed.

Lemma bounded_diagonal n G Y g :
  bounded_terms n [G; Y; g] -> term_head_bound (diagonal G Y g) <= n.
Proof.
  intro args. unfold bounded_terms in args. rewrite !Forall_cons_iff in args.
  destruct args as (G_bound & Y_bound & g_bound & _).
  unfold diagonal, into_pull. apply bounded_lift.
  - apply bounded_pull_sg. now repeat constructor.
  - repeat constructor; auto using bounded_id_ob.
    apply bounded_reflT; [apply bounded_maps; now split; [constructor|]|].
    apply bounded_thenm. repeat constructor; auto using bounded_id_ob.
Qed.

Lemma bounded_image_types n L G g0 c :
  1 <= n -> bounded_terms n [L; G; g0; c] ->
  type_head_bound (fst (img_type L G g0 c)) <= n /\
  type_head_bound (snd (img_type L G g0 c)) <= n.
Proof.
  intros primitive heads. unfold bounded_terms in heads.
  rewrite !Forall_cons_iff in heads. destruct heads as (L_bound & G_bound & g0_bound & c_bound & _).
  assert (CL_bound : term_head_bound (core L) <= n) by now apply bounded_core.
  assert (incl_bound : term_head_bound (incl L) <= n) by now apply bounded_incl.
  set (g := thenm G (core L) L g0 (incl L)).
  assert (g_bound : term_head_bound g <= n).
  { unfold g. apply bounded_thenm.
    constructor; [exact G_bound|]. constructor; [exact CL_bound|].
    constructor; [exact L_bound|]. constructor; [exact g0_bound|].
    constructor; [exact incl_bound|constructor]. }
  assert (image_bound : signature_head_bound (Img_sg G L g) <= n).
  { apply bounded_Img_sg.
    constructor; [exact G_bound|]. constructor; [exact L_bound|]. constructor; [exact g_bound|constructor]. }
  set (I := Img G L g).
  assert (I_bound : term_head_bound I <= n) by exact (bounded_gen n (Img_sg G L g) 0 image_bound).
  assert (CG_bound : term_head_bound (core G) <= n) by now apply bounded_core.
  assert (CI_bound : term_head_bound (core I) <= n) by now apply bounded_core.
  unfold img_type, image_inverse, image_inverse_comparison, image_signature. fold g. cbn [fst snd]. split.
  - exact (bounded_Inv1 n _ _ CG_bound CI_bound).
  - apply bounded_Inv2; [exact CG_bound|exact CI_bound| |exact c_bound].
    apply bounded_core_map; [exact primitive|].
    constructor; [exact G_bound|]. constructor; [exact I_bound|].
    constructor; [exact (bounded_gen n (Img_sg G L g) 6 image_bound)|constructor].
Qed.
