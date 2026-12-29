(* Bounds on the symbolic coherence templates in the identity pullback. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  WhiskHeadBounds PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds ConeHeadBounds.

Local Lemma bounded_self_mH n W Z :
  term_head_bound W <= n -> term_head_bound Z <= n -> bounded_hom n (mH W Z).
Proof.
  intros domain codomain.
  change (bounded_hom n (set_gap 1 (view (maps [W] Z)))).
  apply bounded_set_gap, bounded_view, bounded_maps. split; [now constructor|exact codomain].
Qed.

Local Ltac self_bounds :=
  repeat first [
    match goal with |- ?goal_type => match goal with known : ?H |- _ => constr_eq H goal_type; exact known end end |
    match goal with
    | |- bounded_terms _ [] => constructor
    | |- bounded_terms _ (_ :: _) => constructor
    | |- bounded_types _ [] => constructor
    | |- bounded_types _ (_ :: _) => constructor
    | |- Forall _ [] => constructor
    | |- Forall _ (_ :: _) => constructor
    | |- term_head_bound (var _) <= _ => apply bounded_var
    | |- term_head_bound (id_ob _) <= _ => apply bounded_id_ob
    | |- term_head_bound (thenm _ _ _ _ _) <= _ => apply bounded_thenm
    | |- type_head_bound (mapT _ _) <= _ => unfold mapT
    | |- type_head_bound (eqm _ _ _ _) <= _ => unfold eqm
    | |- type_head_bound (eqq _ _ _ _ _ _) <= _ => unfold eqq
    | |- type_head_bound (maps _ _) <= _ => apply bounded_maps; split
    | |- type_head_bound (eqT _ _ _) <= _ => apply bounded_eqT
    | |- type_head_bound star <= _ => apply Nat.le_0_l
    | |- bounded_hom _ (Hm _ _ _ _) => unfold Hm; apply bounded_view
    | |- bounded_hom _ (mH _ _) => apply bounded_self_mH
    | |- term_head_bound (glue _ _ _ _ _) <= _ => apply bounded_glue; cbn [map snd]
    end].

Local Ltac unpack_terms args :=
  unfold bounded_terms in args;
  repeat match type of args with
  | Forall _ (_ :: _) => let known := fresh "bounded" in apply Forall_cons_iff in args as [known args]
  end.

Lemma bounded_self_wh n W E Z u f g z :
  bounded_terms n [W; E; Z; u; f; g; z] -> term_head_bound (wh W E Z u f g z) <= n.
Proof.
  intro args. unfold bounded_terms in args. rewrite !Forall_cons_iff in args.
  destruct args as (W_bound & E_bound & Z_bound & u_bound & f_bound & g_bound & z_bound & _).
  assert (shape : bounded_hom n (Hm E Z f g)).
  { unfold Hm, eqm, mapT. apply bounded_view, bounded_eqT; [|exact f_bound|exact g_bound].
    apply bounded_maps. split; [now constructor|exact Z_bound]. }
  assert (plug : bounded_plugs n [Some ([W], u)]).
  { constructor; [|constructor]. split; [now constructor|exact u_bound]. }
  exact (Logic.proj2 (bounded_whisk n _ None (Cel (Hm E Z f g) z) plug I (conj shape z_bound))).
Qed.

Lemma bounded_self_unit_r n W X f :
  bounded_terms n [W; X; f] -> term_head_bound (unit_r W X f) <= n.
Proof.
  intro args. unfold unit_r. apply bounded_gencoh; [self_bounds|self_bounds|exact args].
Qed.

Lemma bounded_self_assoc3 n W E U Z u m f :
  bounded_terms n [W; E; U; Z; u; m; f] -> term_head_bound (assoc3 W E U Z u m f) <= n.
Proof.
  intro args. unfold assoc3. apply bounded_gencoh; [self_bounds|self_bounds|exact args].
Qed.

Lemma bounded_self_Lc n W U Y Z k t o c a h d :
  bounded_terms n [W; U; Y; Z; k; t; o; c; a; h; d] -> term_head_bound (Lc W U Y Z k t o c a h d) <= n.
Proof.
  intro args. unfold Lc. apply bounded_gencoh; [self_bounds|self_bounds|exact args].
Qed.

Lemma bounded_self_Wc n W E Y Z u g o a y :
  bounded_terms n [W; E; Y; Z; u; g; o; a; y] -> term_head_bound (Wc W E Y Z u g o a y) <= n.
Proof.
  intro args. unfold Wc. apply bounded_gencoh; [self_bounds|self_bounds|exact args].
Qed.

Lemma bounded_self_Psi n W E Z u x g l z s a w :
  bounded_terms n [W; E; Z; u; x; g; l; z; s; a; w] -> term_head_bound (Psi W E Z u x g l z s a w) <= n.
Proof.
  intro args. unfold Psi. apply bounded_gencoh; [self_bounds|self_bounds|exact args].
Qed.

Lemma bounded_self_Fw n W E Z u x x' l z s z' s' :
  bounded_terms n [W; E; Z; u; x; x'; l; z; s; z'; s'] -> term_head_bound (Fw W E Z u x x' l z s z' s') <= n.
Proof.
  intro args. unfold Fw. apply bounded_gencoh; [self_bounds|self_bounds|exact args].
Qed.

Lemma bounded_self_Hc n W E U Y u m t g b a y c d :
  bounded_terms n [W; E; U; Y; u; m; t; g; b; a; y; c; d] -> term_head_bound (Hc W E U Y u m t g b a y c d) <= n.
Proof.
  intro args. unfold Hc. apply bounded_gencoh; [self_bounds|self_bounds|exact args].
Qed.

Local Lemma bounded_self_span n H c x y h d :
  bounded_hom n H -> bounded_terms n [c; x; y; h; d] ->
  term_head_bound (span H c x y h d) <= n.
Proof. intros shape args. unpack_terms args. unfold span. self_bounds. Qed.

Local Lemma bounded_self_three n H x0 x1 x2 x3 l1 i l2 :
  bounded_hom n H -> bounded_terms n [x0; x1; x2; x3; l1; i; l2] ->
  term_head_bound (three H x0 x1 x2 x3 l1 i l2) <= n.
Proof. intros shape args. unpack_terms args. unfold three. self_bounds. Qed.

Local Ltac self_composites :=
  repeat first [
    progress self_bounds |
    match goal with
    | |- term_head_bound (wh _ _ _ _ _ _ _) <= _ => apply bounded_self_wh
    | |- term_head_bound (unit_l _ _ _) <= _ => apply bounded_unit_l
    | |- term_head_bound (unit_r _ _ _) <= _ => apply bounded_self_unit_r
    | |- term_head_bound (assoc3 _ _ _ _ _ _ _) <= _ => apply bounded_self_assoc3
    | |- term_head_bound (span _ _ _ _ _ _) <= _ => apply bounded_self_span
    | |- term_head_bound (three _ _ _ _ _ _ _ _) <= _ => apply bounded_self_three
    | |- term_head_bound (Lc _ _ _ _ _ _ _ _ _ _ _) <= _ => apply bounded_self_Lc
    | |- term_head_bound (Wc _ _ _ _ _ _ _ _ _) <= _ => apply bounded_self_Wc
    | |- term_head_bound (Psi _ _ _ _ _ _ _ _ _ _ _) <= _ => apply bounded_self_Psi
    | |- term_head_bound (Fw _ _ _ _ _ _ _ _ _ _ _) <= _ => apply bounded_self_Fw
    | |- term_head_bound (Hc _ _ _ _ _ _ _ _ _ _ _ _ _) <= _ => apply bounded_self_Hc
    end].

Lemma bounded_self_L_comp n W E U Y Z u m t o g c' h' d' a y c d :
  bounded_terms n [W; E; U; Y; Z; u; m; t; o; g; c'; h'; d'; a; y; c; d] -> term_head_bound (L_comp W E U Y Z u m t o g c' h' d' a y c d) <= n.
Proof.
  intro args. unfold L_comp. cbv zeta.
  apply bounded_gencoh; [self_composites|self_composites|exact args].
Qed.

Lemma bounded_self_L_one n W Y Z a o c h :
  bounded_terms n [W; Y; Z; a; o; c; h] -> term_head_bound (L_one W Y Z a o c h) <= n.
Proof.
  intro args. unfold L_one. cbv zeta.
  apply bounded_gencoh; [self_composites|self_composites|exact args].
Qed.

Lemma bounded_self_one_whisk n W Z f g i :
  bounded_terms n [W; Z; f; g; i] -> term_head_bound (one_whisk W Z f g i) <= n.
Proof.
  intro args. unfold one_whisk. cbv zeta.
  apply bounded_gencoh; [self_composites|self_composites|exact args].
Qed.

Lemma bounded_self_swap_one n E X p :
  bounded_terms n [E; X; p] -> term_head_bound (swap_one E X p) <= n.
Proof.
  intro args. unfold swap_one. cbv zeta.
  apply bounded_gencoh; [self_composites|self_composites|exact args].
Qed.

Lemma bounded_self_strip n W X f q i :
  bounded_terms n [W; X; f; q; i] -> term_head_bound (strip W X f q i) <= n.
Proof. intro args. unpack_terms args. unfold strip. self_composites. Qed.

Lemma bounded_self_unstrip n W X f q y :
  bounded_terms n [W; X; f; q; y] -> term_head_bound (unstrip W X f q y) <= n.
Proof. intro args. unpack_terms args. unfold unstrip. self_composites. Qed.

Lemma bounded_self_w1 n W E X u p :
  bounded_terms n [W; E; X; u; p] -> term_head_bound (w1 W E X u p) <= n.
Proof. intro args. unpack_terms args. unfold w1. self_composites. Qed.

Lemma bounded_self_w2 n W E X u p q y :
  bounded_terms n [W; E; X; u; p; q; y] -> term_head_bound (w2 W E X u p q y) <= n.
Proof. intro args. unpack_terms args. unfold w2. self_composites. Qed.


Local Ltac self_units :=
  repeat first [
    progress self_composites |
    match goal with
    | |- term_head_bound (strip _ _ _ _ _) <= _ => apply bounded_self_strip
    | |- term_head_bound (unstrip _ _ _ _ _) <= _ => apply bounded_self_unstrip
    | |- term_head_bound (w1 _ _ _ _ _) <= _ => apply bounded_self_w1
    | |- term_head_bound (w2 _ _ _ _ _ _ _) <= _ => apply bounded_self_w2
    | |- term_head_bound (swap_one _ _ _) <= _ => apply bounded_self_swap_one
    end].

Lemma bounded_self_around n W E X u p q y :
  bounded_terms n [W; E; X; u; p; q; y] -> term_head_bound (around W E X u p q y) <= n.
Proof.
  intro args. unpack_terms args. unfold around. cbv beta zeta.
  repeat first [progress self_units |
    match goal with |- term_head_bound (gencoh _ _ _) <= _ => apply bounded_gencoh end].
Qed.

Local Ltac self_units ::=
  repeat first [
    progress self_composites |
    match goal with
    | |- term_head_bound (strip _ _ _ _ _) <= _ => apply bounded_self_strip
    | |- term_head_bound (unstrip _ _ _ _ _) <= _ => apply bounded_self_unstrip
    | |- term_head_bound (w1 _ _ _ _ _) <= _ => apply bounded_self_w1
    | |- term_head_bound (w2 _ _ _ _ _ _ _) <= _ => apply bounded_self_w2
    | |- term_head_bound (swap_one _ _ _) <= _ => apply bounded_self_swap_one
    | |- term_head_bound (around _ _ _ _ _ _ _) <= _ => apply bounded_self_around
    end].

Lemma bounded_self_around_eq n W E X u p q i :
  bounded_terms n [W; E; X; u; p; q; i] -> term_head_bound (around_eq W E X u p q i) <= n.
Proof.
  intro args. unpack_terms args. unfold around_eq. cbv beta zeta.
  repeat first [progress self_units |
    match goal with |- term_head_bound (gencoh _ _ _) <= _ => apply bounded_gencoh end].
Qed.

Lemma bounded_self_push n W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2 :
  bounded_terms n [W; E; Z; u; x0; g1; l1; g2; i0; x3; l2; z0; s0; z3; s3; a1; w1; a2; w2] -> term_head_bound (push W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2) <= n.
Proof.
  intro args. unpack_terms args. unfold push. cbv beta zeta.
  repeat first [progress self_units |
    match goal with |- term_head_bound (gencoh _ _ _) <= _ => apply bounded_gencoh end].
Qed.

Lemma bounded_self_whisk2 n W E U Z u m f f' z :
  bounded_terms n [W; E; U; Z; u; m; f; f'; z] -> term_head_bound (whisk2 W E U Z u m f f' z) <= n.
Proof.
  intro args. unpack_terms args. unfold whisk2. cbv beta zeta.
  repeat first [progress self_units |
    match goal with |- term_head_bound (gencoh _ _ _) <= _ => apply bounded_gencoh end].
Qed.

Ltac solve_self_coherence_heads :=
  repeat first [
    progress self_units |
    match goal with
    | |- term_head_bound (L_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) <= _ => apply bounded_self_L_comp
    | |- term_head_bound (L_one _ _ _ _ _ _ _) <= _ => apply bounded_self_L_one
    | |- term_head_bound (one_whisk _ _ _ _ _) <= _ => apply bounded_self_one_whisk
    | |- term_head_bound (around_eq _ _ _ _ _ _ _) <= _ => apply bounded_self_around_eq
    | |- term_head_bound (push _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) <= _ => apply bounded_self_push
    | |- term_head_bound (whisk2 _ _ _ _ _ _ _ _ _) <= _ => apply bounded_self_whisk2
    end].
