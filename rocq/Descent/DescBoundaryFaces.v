(** * DESC₀ at a 3-cell index with two face identifications (check F2)

    Port of [src/CaTTExp/Descent/DescBoundaryFaces.agda] (spec §9.2,
    [notes/reviews/desc-by-construction-check-2026-12-22.md] §2; ledger
    S59 (E)).

    Index: the walking 3-cell [v : α ⇛ β], [α, β : f ⇒ g : x → y],
    nothing marked, γ = ⊤, so [S = D³]. Fibres [E_x = ⊤], [E_y = BG] with
    [G = ℤ/2]. [E_α], [E_β] are elements of [G]; [E_v] is constant at 1.
    A face identification on [w ∈ {α, β}] is a commuting square with ends
    [a_w, b_w ∈ G]: [b_w · 1 = E_w · a_w].

    - Old wording: two independent identifications, one per face.
    - Corrected wording (F2): ONE identification over [∂D²], so the ends
      agree: [a_α = a_β], [b_α = b_β].
    - A restriction of a fibration over [D³] has a 2-cell between the
      transports along [α] and [β]; in [BG] that makes them equal (the
      necessary condition [no_glue] uses).
    - An isomorphism of data with framed poles acts by [(a, b)]:
      [E_w ↦ b · E_w · a] ([G] abelian of exponent 2; [Aut(ℤ/2) = 1]).
      The action ignores how the face records are transported, which only
      weakens [no_glue]'s hypothesis.

    Proved: [bad_old], [new_forces_equal], [bad_not_new],
    [iso_preserves_equal], [iso_reflects_equal], [no_glue].

    Scope (not hidden): a shadow at one index, γ = ⊤, 1-truncated
    groupoid fibres; restriction and isomorphism action modelled by hand. *)

From Stdlib Require Import Bool.

(** [G = ℤ/2]: [false = 1], [true = φ], product [xorb]. *)
Definition G := bool.
Definition mul (x y : G) : G := xorb x y.
Definition one : G := false.
Definition phi : G := true.

Lemma mul_cancel_r x y a : mul x a = mul y a -> x = y.
Proof. destruct x, y, a; simpl; congruence. Qed.

Lemma mul_cancel_l b x y : mul b x = mul b y -> x = y.
Proof. destruct b, x, y; simpl; congruence. Qed.

(** A face identification: ends [a], [b] with [b · 1 = E_w · a]. *)
Record Face (Ew : G) := face { fa : G; fb : G; fsq : mul fb one = mul Ew fa }.
Arguments fa {Ew}. Arguments fb {Ew}.

Record Datum := datum { Ea : G; Eb : G; Fa : Face Ea; Fb : Face Eb }.

(** Old wording: the two [Face] records independently (already in [Datum]). *)
Definition OldOK (d : Datum) : Prop := True.

(** Corrected wording: one identification over [∂D²]. *)
Definition NewOK (d : Datum) : Prop :=
  fa (Fa d) = fa (Fb d) /\ fb (Fa d) = fb (Fb d).

Definition bad : Datum :=
  datum one phi (face one one one eq_refl) (face phi one phi eq_refl).

Lemma bad_old : OldOK bad.
Proof. exact I. Qed.

Lemma new_forces_equal d : NewOK d -> Ea d = Eb d.
Proof.
  destruct d as [ea eb [aa ba sa] [ab bb sb]]; unfold NewOK; simpl.
  intros [-> ->]. apply (mul_cancel_r ea eb ab). congruence.
Qed.

Lemma bad_not_new : ~ NewOK bad.
Proof. intro n. pose proof (new_forces_equal bad n). discriminate. Qed.

(** Restrictions: [E_α = E_β]. *)
Definition Restr (d : Datum) : Prop := Ea d = Eb d.

(** The isomorphism action of [(a, b)] at [f], [g]. *)
Definition act (a b x : G) : G := mul b (mul x a).

Lemma iso_preserves_equal a b x y : x = y -> act a b x = act a b y.
Proof. now intros ->. Qed.

Lemma iso_reflects_equal a b x y : act a b x = act a b y -> x = y.
Proof. unfold act. intro e. apply (mul_cancel_r x y a), (mul_cancel_l b), e. Qed.

(** No restriction is isomorphic to [bad]. *)
Lemma no_glue d : Restr d -> forall a b,
  act a b (Ea d) = Ea bad -> act a b (Eb d) = Eb bad -> False.
Proof.
  unfold Restr. intros rr a b e1 e2. rewrite rr in e1.
  rewrite e1 in e2. discriminate.
Qed.
