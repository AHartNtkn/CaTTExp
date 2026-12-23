(* Ledgers E25, E26 and E27: a pointwise invertibility premise is unsound for
   lax cells, and a ps (distinguished) premise repairs it. Port of
   src/CaTTExp/Descent/FibTrPointwiseCC.agda.

   The countermodel is the walking 2-cell D²: objects o0 o1, 1-cells φ ψ : o0 → o1
   (and identities), and one 2-cell α : φ ⇒ ψ. It is locally posetal and
   antisymmetric. A 2-cell s ⇒ T between maps D¹ → D² is a lax transformation:
   components c₀, c₁ at the two points of D¹ (endo-1-cells, hence identities)
   and a naturality cell c₁ ∘ s ⇒ T ∘ c₀. Composition and the unit laws are
   applied by hand in the type of the naturality cell; the posetal laws are
   not restated here (Agda: DJCocartFamilies.D²).

   - (tr-cc) with a pointwise premise (E25, spec §9.2) would conclude that
     every such cell is invertible. [pointwise_unsound]: θ̂, with identity
     components and naturality cell α, meets the pointwise premise and is not
     invertible. Read with the points reading of the bound point w, at
     W = D¹ and Z = D², the premise of (INV-pt) without ps is the same
     pointwise premise (notes/reviews/inv-pt-check-2026-12-22.md §2); that
     identification is argued there, not encoded here.
   - The repaired premise excludes θ̂ ([theta_not_distinguished]): over ⊤,
     "distinguished" (the ps premise) asks the naturality cell to be
     invertible, i.e. to have a reverse.
   - [distinguished_sound]: every distinguished cell is invertible here, so
     the repaired rule holds in this model.
   - (GLB) (E27, notes/globe-tests.md §3): read at n = 0 (X := 𝔻₀, a = b = id),
     the restricted (MIX-intro) premise asks the naturality cell to be
     invertible, which is [Distinguished] here; this identification is not
     encoded.
   Not encoded: (FIB-tr), (INV-pt) and (GLB) as rules, and the rules over
   general X, B, c, W (paper: the checks cited in the ledger rows). No axioms. *)

(* The 1-cells o0 → o1; the only endo-1-cells of o0 and o1 are identities, so
   the components of a cell are recorded as [unit]. *)
Inductive H01 := phi | psi.

(* The 2-cells: identities and α : φ ⇒ ψ. *)
Inductive L : H01 -> H01 -> Prop :=
| lrefl : forall k, L k k
| alpha : L phi psi.

(* A 2-cell s ⇒ T between maps D¹ → D²: components at the two points of D¹
   (identities) and the naturality cell c₁ ∘ s ⇒ T ∘ c₀, which is L s T. *)
Record Cell (s T : H01) : Type := { c0 : unit; c1 : unit; nat : L s T }.

(* Components at points are identities, hence cocartesian over ⊤. *)
Definition PointwiseCocart {s T} (C : Cell s T) : Prop := c0 s T C = tt /\ c1 s T C = tt.

Lemma pointwise_always s T (C : Cell s T) : PointwiseCocart C.
Proof. split; now destruct (c0 s T C), (c1 s T C). Qed.

(* Invertible: a cell back whose components compose to identities (automatic here). *)
Definition Inv {s T} (C : Cell s T) : Prop := inhabited (Cell T s).

(* Distinguished over ⊤ (the ps premise): the naturality cell has a reverse. *)
Definition Distinguished {s T} (C : Cell s T) : Prop := L T s.

Definition theta : Cell phi psi := {| c0 := tt; c1 := tt; nat := alpha |}.

Lemma no_psi_phi : ~ L psi phi.
Proof. intros h. inversion h. Qed.

Theorem pointwise_unsound : PointwiseCocart theta /\ ~ Inv theta.
Proof. split; [apply pointwise_always|]. intros [[_ _ back]]. exact (no_psi_phi back). Qed.

Theorem theta_not_distinguished : ~ Distinguished theta.
Proof. exact no_psi_phi. Qed.

Theorem distinguished_sound s T (C : Cell s T) : Distinguished C -> Inv C.
Proof. intros back. exact (inhabits {| c0 := tt; c1 := tt; nat := back |}). Qed.

(* The pointwise rule, as a hypothesis on this model, is refuted. Under the
   points reading of w this is (INV-pt) without ps at W = D¹, Z = D². *)
Theorem inv_pt_without_ps_collapses :
  (forall s T (C : Cell s T), PointwiseCocart C -> Inv C) -> False.
Proof. intros rule. apply (proj2 pointwise_unsound). apply rule, pointwise_always. Qed.
