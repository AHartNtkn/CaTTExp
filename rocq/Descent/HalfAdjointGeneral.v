(** * One triangle does not make an adjunction in general

    Port of [src/CaTTExp/Descent/HalfAdjointGeneral.agda] (spec §9.2,
    CF-1; [notes/reviews/desc-by-construction-check-2026-12-22.md] §5;
    [notes/reviews/comparison-triangles-check-2026-12-22.md] §4).

    CF-1 states half-adjoint data: [ℓ], an invertible unit [η], a counit
    [ε] and one triangle [τ_ℓ]; [τ_r] is derived by an argument special
    to CF-1 ([HalfAdjointCF1.v]). Here, for a general functor [r], data
    [(ℓ, η, ε, τ_ℓ)] with [η] invertible need not have [τ_r], and [ℓ]
    need not be left adjoint to [r].

    [B]: one object with [End = {1, e}], [e ∘ e = e].
    [C]: objects [b], [c]; [End(b) = {1, e}]; [Hom(b, c) = {m}];
    [End(c) = {1}]; [m ∘ e = m]. [r] sends [e, m ↦ e]; [ℓ] sends
    [∗ ↦ b], [e ↦ e]; [rℓ = 1], [η = 1]; [ε_b = 1], [ε_c = m].

    Proved: [r_functor], [l_functor], [rl_id], [eps_natural], [tau_l],
    [not_tau_r], [homC_bc_unique], [homB_two], [not_surjective],
    [not_adjoint]. Associativity and unit
    laws of the two categories are immediate by case split and not stated.
    Scope: the positive half, τ_r for CF-1's r^♮, is argued in the two
    reviews above; its 1-categorical shadow is [HalfAdjointCF1.v]. *)

Inductive BA := b1 | be.

Definition compB (x y : BA) : BA := match x with b1 => y | be => be end.

Inductive CO := ob | oc.

Inductive CA : CO -> CO -> Type :=
| c1b : CA ob ob
| ce  : CA ob ob
| cm  : CA ob oc
| c1c : CA oc oc.

(** Composition [f ∘ g], by cases (the four arrows). *)
Definition compC {x y z} (f : CA y z) (g : CA x y) : CA x z.
Proof.
  destruct f.
  - exact g.
  - (* ce ∘ g, g : CA x ob *) inversion g; subst; exact ce.
  - inversion g; subst; exact cm.
  - exact g.
Defined.

Definition idC (x : CO) : CA x x := match x with ob => c1b | oc => c1c end.

Definition r {x y} (f : CA x y) : BA :=
  match f with c1b => b1 | ce => be | cm => be | c1c => b1 end.

(** The hom-sets of [C], by inversion on the four arrows. *)
Lemma CA_ob_ob (g : CA ob ob) : g = c1b \/ g = ce.
Proof.
  refine (match g in CA a b return
            (match a, b return CA a b -> Prop with
             | ob, ob => fun g => g = c1b \/ g = ce
             | _, _ => fun _ => True end) g with
          | c1b => or_introl eq_refl | ce => or_intror eq_refl
          | cm => I | c1c => I end).
Qed.

Lemma CA_ob_oc (g : CA ob oc) : g = cm.
Proof.
  refine (match g in CA a b return
            (match a, b return CA a b -> Prop with
             | ob, oc => fun g => g = cm
             | _, _ => fun _ => True end) g with
          | cm => eq_refl | _ => I end).
Qed.

Lemma CA_oc_oc (g : CA oc oc) : g = c1c.
Proof.
  refine (match g in CA a b return
            (match a, b return CA a b -> Prop with
             | oc, oc => fun g => g = c1c
             | _, _ => fun _ => True end) g with
          | c1c => eq_refl | _ => I end).
Qed.

Lemma CA_oc_ob_gen a b (g : CA a b) : a = oc -> b = ob -> False.
Proof. destruct g; discriminate. Qed.

Lemma CA_oc_ob (g : CA oc ob) : False.
Proof. exact (CA_oc_ob_gen _ _ g eq_refl eq_refl). Qed.

Lemma r_functor : forall x y z (f : CA y z) (g : CA x y),
  r (compC f g) = compB (r f) (r g).
Proof.
  intros x y z f g. destruct x, y, z.
  all: try (exfalso; now apply CA_oc_ob).
  - destruct (CA_ob_ob f) as [-> | ->], (CA_ob_ob g) as [-> | ->]; reflexivity.
  - rewrite (CA_ob_oc f). destruct (CA_ob_ob g) as [-> | ->]; reflexivity.
  - rewrite (CA_oc_oc f), (CA_ob_oc g). reflexivity.
  - rewrite (CA_oc_oc f), (CA_oc_oc g). reflexivity.
Qed.

Definition l (f : BA) : CA ob ob := match f with b1 => c1b | be => ce end.

Lemma l_functor f g : l (compB f g) = compC (l f) (l g).
Proof. destruct f, g; reflexivity. Qed.

Lemma rl_id f : r (l f) = f.
Proof. destruct f; reflexivity. Qed.

Definition eps (x : CO) : CA ob x := match x with ob => c1b | oc => cm end.

Lemma eps_natural : forall x y (f : CA x y), compC (eps y) (l (r f)) = compC f (eps x).
Proof.
  intros x y f. destruct x, y.
  - destruct (CA_ob_ob f) as [-> | ->]; reflexivity.
  - rewrite (CA_ob_oc f). reflexivity.
  - exfalso; now apply CA_oc_ob.
  - rewrite (CA_oc_oc f). reflexivity.
Qed.

(** [τ_ℓ : ε_{ℓ∗} ∘ ℓ(η_∗) = 1], with [η_∗ = 1]. *)
Lemma tau_l : compC (eps ob) (l b1) = idC ob.
Proof. reflexivity. Qed.

(** [τ_r] fails: [r(ε_c) ∘ η_{rc} = e]. *)
Lemma not_tau_r : compB (r (eps oc)) b1 <> b1.
Proof. discriminate. Qed.

Lemma homC_bc_unique (f g : CA ob oc) : f = g.
Proof. now rewrite (CA_ob_oc f), (CA_ob_oc g). Qed.

Lemma homB_two : b1 <> be.
Proof. discriminate. Qed.

(** [f ↦ r f ∘ η] misses the identity. *)
Lemma not_surjective (f : CA ob oc) : compB (r f) b1 <> b1.
Proof. rewrite (CA_ob_oc f). discriminate. Qed.

(** No map [Hom_C(ℓ∗, c) → Hom_B(∗, r c)] is surjective (1 vs 2
    elements), so [ℓ ⊣ r] fails for every choice of unit. *)
Lemma not_adjoint (theta : CA ob oc -> BA) :
  exists y, forall f, theta f <> y.
Proof.
  destruct (theta cm) eqn:E.
  - exists be. intros f. rewrite (CA_ob_oc f), E. discriminate.
  - exists b1. intros f. rewrite (CA_ob_oc f), E. discriminate.
Qed.
