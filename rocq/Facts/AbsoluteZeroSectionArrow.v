(* Assemble the positive fields of the native section morphism. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AbsoluteZeroMoveReflection ContractionReflexivity DirectedIdentityTyping EqualityTelescopeFormation Presupposition ResultTypeFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition directed_native_identity g W X a :=
  idt (Hom (Some ([W],X)) g []) a.

Definition moved_native_identity g W X a b p :=
  move_unary_arrow g W X a a a b (reflT (maps [W] X) a)
    (reverse_map_equality W X a b p) (directed_native_identity g W X a).

Definition zero_section_second_boundary W X h a b p alpha :=
  let l := thenm W W X h a in let r := thenm W W X h b in
  glue (H1 W X) [r;l;a;b] [(1,0,whisk_eq W W X h a b p);(1,2,alpha);(2,3,p)] 0 3.

Local Definition second_boundary W X a b L R p q alpha :=
  glue (H1 W X) [R;L;a;b] [(1,0,q);(1,2,alpha);(2,3,p)] 0 3.

Local Definition identity_middle_type g W X a b L R p q alpha :=
  unary_arrow_eq g W X L R
    (move_unary_arrow g W X a b L R alpha (second_boundary W X a b L R p q alpha)
      (moved_native_identity g W X a b p))
    (moved_native_identity g W X L R q).

Local Definition identity_middle_args :=
  let T := maps [v 0] (v 1) in
  [star;star;T;T;T;T;eqT T (v 2) (v 3);eqT T (v 4) (v 5);eqT T (v 4) (v 2)].

Local Definition identity_middle g W X a b L R p q alpha :=
  gencoh identity_middle_args (identity_middle_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;X;a;b;L;R;p;q;alpha].

Local Definition directed_pre g W U X h a b z :=
  term (pre W h (Cel (view (unary_arrow g U X a b)) z)).

Local Definition prefixed_comparison g W U X h a b z t c :=
  term (pre W h (Cel (view (unary_arrow_eq g U X a b z t)) c)).

Local Definition moved_identity_pre_type g W U X h a b p :=
  let l := thenm W U X h a in let r := thenm W U X h b in
  let q := whisk_eq W U X h a b p in
  unary_arrow_eq g W X l r
    (moved_native_identity g W X l r q)
    (directed_pre g W U X h a b (moved_native_identity g U X a b p)).

Local Definition moved_identity_pre_args :=
  let T := maps [v 1] (v 2) in
  [star;star;star;maps [v 0] (v 1);T;T;eqT T (v 4) (v 5)].

Local Definition moved_identity_pre g W U X h a b p :=
  gencoh moved_identity_pre_args
    (moved_identity_pre_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W;U;X;h;a;b;p].

Definition zero_section_arrow g W X h a b p alpha z comp :=
  let l := thenm W W X h a in let r := thenm W W X h b in
  let q := whisk_eq W W X h a b p in
  let beta := zero_section_second_boundary W X h a b p alpha in
  let move := move_unary_arrow g W X a b l r alpha beta in
  let I := moved_native_identity g W X a b p in
  let J := moved_native_identity g W X l r q in
  glue (Hom (Some ([W],X)) g [(To,l,r)])
    [move z;move I;J;directed_pre g W W X h a b I;directed_pre g W W X h a b z]
    [(0,1,move_unary_comparison g W X a b l r alpha beta z I comp);
     (1,2,identity_middle g W X a b l r p q alpha);
     (2,3,moved_identity_pre g W W X h a b p);
     (4,3,prefixed_comparison g W W X h a b z I comp)] 0 4.

Theorem moved_native_identity_typed Sigma Gamma g W X a b p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [W] X)) -> derivable Sigma (j_tm Gamma b (maps [W] X)) ->
  derivable Sigma (j_tm Gamma p (eqT (maps [W] X) a b)) ->
  derivable Sigma (j_tm Gamma (moved_native_identity g W X a b p) (unary_arrow g W X a b)).
Proof.
  intros checked gap Wt Xt atype bt pt.
  unfold moved_native_identity, directed_native_identity.
  apply move_unary_arrow_typed; try assumption.
  - pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked atype)) as Tt.
    exact (refl_at_typed Sigma Gamma 1 (maps [W] X) a a
      (equality_type_formation_at_last_gap Sigma Gamma (maps [W] X) a a Tt atype atype)).
  - now apply reverse_map_equality_typed.
  - pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked atype)) as Tt.
    exact (unary_directed_identity_typed Sigma Gamma W X g [] a I gap Tt atype).
Qed.
