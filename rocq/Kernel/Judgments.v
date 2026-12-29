(* Def 4 (spec/kernel-summary.md §§1, 4–6). Standalone presentations of
   the contraction and signature premises of the kernel, and the multimap
   specialization of term typing. *)
From CaTTExp.Kernel Require Export Rules.

(* The annotated telescope E determines the displayed telescope T and point δ.
   The motive condition belongs to the rules using a contraction. *)
Inductive telescope_contracts (Σ : list opaque) (Γ : list ty) (E : tel)
    : list ty -> list tm -> Prop :=
| telescope_contraction K :
    contracts_to Γ E = Some K ->
    Forall (derivable Σ) (premises K) ->
    telescope_contracts Σ Γ E (telescope K) (point_ K).

Inductive signature_over (Σ : list opaque) (Γ : list ty) (d : dir) : list entry -> Prop :=
| signature_formation es :
    first_or_last (Sg d es) ->
    Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
    signature_over Σ Γ d es.

Definition first_signature_over Σ Γ := signature_over Σ Γ First.
Definition last_signature_over Σ Γ := signature_over Σ Γ Last.

Definition multimap_over Σ Γ t Xs Z := derivable Σ (j_tm Γ t (maps Xs Z)).
