(* Statements in notes/conjectures/outbox/complete-rocq-formalization.md. *)
From CaTTExp.Kernel Require Import CompactContext ContractionPresentation Displays Judgments LiteralOccurrences Notions OperationHeads Orientation PastingRules ProductProjectionEquations Renaming Scope Unfolding.

From CaTTExp.Facts Require Import FreenessStatements.
From CaTTExp.Facts Require Import NamedCoherenceStatements.
From CaTTExp.Facts Require Import NestedGeometricSCDefinitions.

(* Thm 1 for the current judgments. Ambient renamings leave the target of a
   complete substitution fixed. Pasting and context contraction are intrinsic
   to the declaration domain and use a typed permutation of the entire domain.
   In a contraction, the bijection of survivors may change when the order of
   two variable endpoints changes. *)
Definition Thm1 : Prop :=
  (forall Σ, definitions_ok Σ -> forall Γ Δ F ρ,
    typed_renaming Σ Γ Δ ρ ->
    let source := F ++ Γ in
    let target := ren_prefix ρ F ++ Δ in
    let lifted := up_ren (length F) ρ in
    (derivable Σ (j_ctx source) -> derivable Σ (j_ctx target)) /\
    (forall A, derivable Σ (j_ty source A) -> derivable Σ (j_ty target (ren_ty lifted A))) /\
    (forall t A, derivable Σ (j_tm source t A) -> derivable Σ (j_tm target (ren lifted t) (ren_ty lifted A))) /\
    (forall τ T, derivable Σ (j_sub source τ T) -> derivable Σ (j_sub target (ren_args lifted τ) T)) /\
    (forall E T δ, telescope_contracts Σ source E T δ ->
      telescope_contracts Σ target (sub_tel (fun i => var (lifted i)) E) (ren_prefix lifted T) (ren_args lifted δ)) /\
    (forall es, first_signature_over Σ source es ->
      first_signature_over Σ target (entries (sub_sg (fun i => var (lifted i)) (Sg First es)))) /\
    (forall es, last_signature_over Σ source es ->
      last_signature_over Σ target (entries (sub_sg (fun i => var (lifted i)) (Sg Last es)))) /\
    (forall t Xs Z, multimap_over Σ source t Xs Z ->
      multimap_over Σ target (ren lifted t) (ren_args lifted Xs) (ren lifted Z))) /\
  (forall Σ D E ρ,
    typed_renaming Σ D E ρ ->
    Permutation (map ρ (seq 0 (length D))) (seq 0 (length E)) ->
    pasting (tyat D) (seq 0 (length D)) ->
    pasting (tyat E) (seq 0 (length E))) /\
  (forall Σ D E ρ s,
    definitions_ok Σ -> typed_renaming Σ D E ρ ->
    Permutation (map ρ (seq 0 (length D))) (seq 0 (length E)) ->
    ct D s ->
    exists t ψ, ct E t /\
      (Permutation (map ψ (rest s)) (rest t) /\
       (forall x y, In x (rest s) -> In y (rest s) -> ψ x = ψ y -> x = y)) /\
      (forall x, In x (rest s) -> now E t (ψ x) = ren_ty ψ (now D s x)) /\
      (forall i, i < length D -> ren ψ (kappa s i) = kappa t (ρ i))).

(* Thm 2. Substitution by complete argument lists. The length of σ counts the
   variables it replaces and n counts the variables available after applying τ. *)
Definition Thm2 : Prop :=
  (forall n A, scoped_ty n A -> A[^ ids n] = A) /\
  (forall n u, scoped_tm n u -> u[! ids n] = u) /\
  (forall n ρ, scoped_args n ρ -> compose_args ρ (ids n) = ρ) /\
  (forall n A σ τ, scoped_ty (length σ) A -> scoped_args (length τ) σ -> scoped_args n τ ->
    A[^ σ][^ τ] = A[^ compose_args σ τ]) /\
  (forall n u σ τ, scoped_tm (length σ) u -> scoped_args (length τ) σ -> scoped_args n τ ->
    u[! σ][! τ] = u[! compose_args σ τ]) /\
  (forall n ρ σ τ, scoped_args (length σ) ρ -> scoped_args (length τ) σ -> scoped_args n τ ->
    compose_args (compose_args ρ σ) τ = compose_args ρ (compose_args σ τ)).

(* Thm 3. A typed substitution acts on judgments over its target context.
   A contraction carries both an annotation E and the displayed telescope T. *)
Definition Thm3 : Prop :=
  forall Σ, definitions_ok Σ -> forall Γ Δ σ,
    derivable Σ (j_sub Δ σ Γ) ->
    (forall A, derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Δ (A[^ σ]))) /\
    (forall t A, derivable Σ (j_tm Γ t A) -> derivable Σ (j_tm Δ (t[! σ]) (A[^ σ]))) /\
    (forall t Xs Z, multimap_over Σ Γ t Xs Z ->
      multimap_over Σ Δ (t[! σ]) (sub_args (at_ σ) Xs) (Z[! σ])) /\
    (forall τ Θ, derivable Σ (j_sub Γ τ Θ) -> derivable Σ (j_sub Δ (compose_args τ σ) Θ)) /\
    (forall E T δ, telescope_contracts Σ Γ E T δ ->
      telescope_contracts Σ Δ (sub_tel (at_ σ) E) (sub_ctx (at_ σ) T) (sub_args (at_ σ) δ)) /\
    (forall es, first_signature_over Σ Γ es ->
      first_signature_over Σ Δ (entries (sub_sg (at_ σ) (Sg First es)))) /\
    (forall es, last_signature_over Σ Γ es ->
      last_signature_over Σ Δ (entries (sub_sg (at_ σ) (Sg Last es)))).

(* Thm 4. Presupposition for types, terms and their displayed parts.
   Shape tests contribute the typing judgments that are their premises.
   A contraction separately forms the motive used by its naturality test. *)
Definition Thm4 : Prop :=
  (forall Σ Γ t A, definitions_ok Σ -> derivable Σ (j_tm Γ t A) ->
    derivable Σ (j_ctx Γ) /\ derivable Σ (j_ty Γ A)) /\
  ((forall Σ x y, definitions_ok Σ -> display_derivable Σ x ->
    displayed_part Σ x y -> display_derivable Σ y) /\
   (forall Σ J x y, definitions_ok Σ -> derivable Σ J ->
    In x (judgment_displays J) -> displayed_part Σ x y -> display_derivable Σ y)) /\
  (forall Σ Γ t A x, definitions_ok Σ -> derivable Σ (j_tm Γ t A) ->
    literal_part (show_tm Γ t) x -> display_derivable Σ x).

(* Thm 5. Uniqueness of types, for any table of opaque definitions. *)
Definition Thm5 : Prop :=
  forall Σ Γ t A B,
    derivable Σ (j_tm Γ t A) ->
    derivable Σ (j_tm Γ t B) ->
    A = B.

(* Formation of the result of every term rule (Thm 6). *)
Definition Thm6_result_types : Prop :=
  forall Σ Γ t A ps,
    definitions_ok Σ ->
    rule_tm Σ Γ t = Some (ps, A) ->
    Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).

(* Thm 6 item 1, for the actual formation and lift rule premises. *)
Definition Thm6_1 : Prop :=
  (forall Σ Γ P i A ps,
    definitions_ok Σ ->
    rule_tm Σ Γ (gen P i) = Some (ps, A) ->
    Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A)) /\
  (forall Σ Γ P s i A ps,
    definitions_ok Σ ->
    rule_tm Σ Γ (lft P s i) = Some (ps, A) ->
    Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A)).

(* Thm 6 item 2. The arguments preceding a dependent component have
   the types of the corresponding prefix of the morphism telescope. *)
Definition Thm6_2 : Prop :=
  forall Σ Γ d es σ τ h i,
    definitions_ok Σ -> signature_over Σ Γ d es ->
    derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
    i < total mor_size es ->
    let P := Sg d es in let ones := one_mor d es σ in
    let H := mor_ctx P σ τ ones in
    derivable Σ (j_args Γ h (skipn (sg_mor P - i) H)) ->
    derivable Σ (j_ty Γ (mor_ty d es i σ τ h ones)).

(* Thm 6 item 3. The identities, generators and lift terms give the
   indicated arguments for a formed signature. *)
Definition Thm6_3 : Prop :=
  (forall Σ Γ d es σ,
    definitions_ok Σ -> signature_over Σ Γ d es -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
    let P := Sg d es in let ones := one_mor d es σ in
    derivable Σ (j_args Γ ones (mor_ctx P σ σ ones))) /\
  (forall Σ Γ d es s,
    definitions_ok Σ -> signature_over Σ Γ d es -> derivable Σ (j_args Γ s (sg_ctx es)) ->
    let P := Sg d es in
    let '(σ, τ) := match d with First => (gens P, s) | Last => (s, gens P) end in
    derivable Σ (j_args Γ (gens P) (sg_ctx es)) /\
    derivable Σ (j_args Γ (lifts P s (sg_mor P)) (mor_ctx P σ τ (one_mor d es σ)))).

(* Thm 6 item 4 for each contraction annotation of the kernel. *)
Definition Thm6_4 : Prop :=
  forall Σ Γ E T δ, definitions_ok Σ -> telescope_contracts Σ Γ E T δ ->
    derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).

(* Thm 6 item 5, with the arrow cases of telescope and contraction-β
   formation. The move clauses cover arbitrary fillers and the particular
   cylinder used in (arrow). *)
Definition Thm6_arrow : Prop :=
  (forall Σ Γ Xs Ys Z bs p q,
    let n := length Xs in
    let H := arr_hom Xs Ys Z bs in
    definitions_ok Σ ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ p (ty_of (arr_end n H false))) ->
    derivable Σ (j_tm Γ q (ty_of (arr_end n H true))) ->
    derivable Σ (j_ty Γ (ty_of (tens (the_I n) H p q)))) /\
  (forall Σ Γ Xs Ys Z bs c b,
    let n := length Xs in
    let H := arr_hom Xs Ys Z bs in
    let A := ty_of (arr_end n H b) in
    definitions_ok Σ ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ c (ty_of H)) ->
    derivable Σ (j_ty Γ A) /\
    derivable Σ (j_tm Γ (term (at_end (the_I n) b (Cel H c))) A)) /\
  (forall Σ Γ Xs Ys Z bs c,
    let H := arr_hom Xs Ys Z bs in
    let v := at_arrow (the_I (length Xs)) (Cel H c) in
    definitions_ok Σ ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ c (ty_of H)) ->
    derivable Σ (j_tm Γ (term v) (ty_of (hom_of v)))) /\
  (forall Σ Γ Xs Ys Z a b p q m k l,
    let n := length Xs in
    let H := arr_hom Xs Ys Z [] in
    let B := maps (Xs ++ Ys) Z in
    let A := cell To n B a b in
    let gap := length (Xs ++ Ys) in
    derivable Σ (j_ty Γ A) ->
    derivable Σ (j_tm Γ p B) ->
    derivable Σ (j_tm Γ q B) ->
    derivable Σ (j_tm Γ m A) ->
    derivable Σ (j_tm Γ k (cell Eq gap B a p)) ->
    derivable Σ (j_tm Γ l (cell Eq gap B b q)) ->
    derivable Σ (j_tm Γ (mv n H a b p q m k l) (ty_of (tens (the_I n) H p q)))) /\
  (forall Σ Γ Xs Ys Z bs a b a' b' m k l,
    let n := length Xs in
    let H := arr_hom Xs Ys Z bs in
    let A := ty_of (arr_end n H false) in
    let B := ty_of (arr_end n H true) in
    let I := the_I n in
    definitions_ok Σ -> bs <> [] ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_ty Γ A) ->
    derivable Σ (j_ty Γ B) ->
    derivable Σ (j_tm Γ a A) ->
    derivable Σ (j_tm Γ b B) ->
    derivable Σ (j_tm Γ a' A) ->
    derivable Σ (j_tm Γ b' B) ->
    derivable Σ (j_tm Γ k (eqT A a a')) ->
    derivable Σ (j_tm Γ l (eqT B b b')) ->
    derivable Σ (j_tm Γ m (ty_of (tens I H a b))) ->
    derivable Σ (j_tm Γ (mv n H a b a' b' m k l) (ty_of (tens I H a' b')))) /\
  (forall Σ Γ Xs Ys Z bs c p k0 q k1,
    let n := length Xs in
    let H := arr_hom Xs Ys Z bs in
    let I := the_I n in
    let C := Cel H c in
    let A := ty_of (arr_end n H false) in
    let B := ty_of (arr_end n H true) in
    definitions_ok Σ ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ c (ty_of H)) ->
    derivable Σ (j_tm Γ p A) ->
    derivable Σ (j_tm Γ q B) ->
    derivable Σ (j_tm Γ k0 (eqT A (term (at_end I false C)) p)) ->
    derivable Σ (j_tm Γ k1 (eqT B (term (at_end I true C)) q)) ->
    derivable Σ (j_tm Γ (arrow_move I C p k0 q k1) (ty_of (tens I H p q)))) /\
  (forall Σ Γ Xs Ys Z bs p q r i A ps,
    definitions_ok Σ ->
    rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps, A) ->
    Forall (derivable Σ) ps ->
    derivable Σ (j_ty Γ A)) /\
  (forall Σ Γ Xs Ys Z bs p q r T δ,
    definitions_ok Σ ->
    telescope_contracts Σ Γ (eArr Xs Ys Z bs p q r) T δ ->
    derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T)) /\
  (forall Σ Γ Xs Ys Z bs p q r T δ,
    telescope_contracts Σ Γ (eArr Xs Ys Z bs p q r) T δ ->
    derivable Σ (j_args Γ δ T)) /\
  (forall Σ Γ Xs Ys Z bs p q r D t A ps,
    definitions_ok Σ ->
    rule_tm Σ Γ (conb (eArr Xs Ys Z bs p q r) D t) = Some (ps, A) ->
    Forall (derivable Σ) ps ->
    derivable Σ (j_ty Γ A)).

(* Thm 6 item 6 for the nullary and binary product symbols and their rules. *)
Definition Thm6_prod : Prop :=
  (forall Σ, definitions_ok Σ -> forall h, h < 4 ->
    let D := fst (kernel_symbol h) in
    let A := snd (kernel_symbol h) in
    derivable Σ (j_ctx D) /\ derivable Σ (j_ty D A)) /\
  (forall Σ, definitions_ok Σ -> forall Γ h s A ps, h < 4 ->
    rule_tm Σ Γ (op h s) = Some (ps, A) ->
    Forall (derivable Σ) ps ->
    derivable Σ (j_ty Γ A)).

(* Def 20, G.2.10. Fix the object equality c. Its comparison equation
   is inhabited exactly when both projection equations are inhabited. *)
Definition Def20_binary_product_equations : Prop :=
  forall Σ Γ A B c,
    definitions_ok Σ ->
    derivable Σ (j_tm Γ A star) ->
    derivable Σ (j_tm Γ B star) ->
    derivable Σ (j_tm Γ c (fst (prod1 A B c))) ->
    (exists e, derivable Σ (j_tm Γ e (snd (prod1 A B c)))) <->
    (exists e1 e2,
      derivable Σ (j_tm Γ e1 (binary_product_projection_equation true A B c)) /\
      derivable Σ (j_tm Γ e2 (binary_product_projection_equation false A B c))).

(* Thm 6 item 6 for both image symbols and their rules. *)
Definition Thm6_img : Prop :=
  (forall Σ, definitions_ok Σ -> forall h, 4 <= h < 6 ->
    let D := fst (kernel_symbol h) in
    let A := snd (kernel_symbol h) in
    derivable Σ (j_ctx D) /\ derivable Σ (j_ty D A)) /\
  (forall Σ, definitions_ok Σ -> forall Γ h s A ps, 4 <= h < 6 ->
    rule_tm Σ Γ (op h s) = Some (ps, A) ->
    Forall (derivable Σ) ps ->
    derivable Σ (j_ty Γ A)).

(* Thm 6 item 6 for both filling symbols and their rules. *)
Definition Thm6_fill : Prop :=
  (forall Σ, definitions_ok Σ -> forall h, 6 <= h < 8 ->
    let D := fst (kernel_symbol h) in
    let A := snd (kernel_symbol h) in
    derivable Σ (j_ctx D) /\ derivable Σ (j_ty D A)) /\
  (forall Σ, definitions_ok Σ -> forall Γ h s A ps, 6 <= h < 8 ->
    rule_tm Σ Γ (op h s) = Some (ps, A) ->
    Forall (derivable Σ) ps ->
    derivable Σ (j_ty Γ A)).

(* Thm 6 item 6 for the kernel operation symbols. *)
Definition Thm6_6 : Prop :=
  forall Σ, definitions_ok Σ -> forall h, h < symbol_count ->
    let D := fst (kernel_symbol h) in
    let A := snd (kernel_symbol h) in
    (derivable Σ (j_ctx D) /\ derivable Σ (j_ty D A)) /\
    (forall Γ s B ps,
      rule_tm Σ Γ (op h s) = Some (ps, B) ->
      Forall (derivable Σ) ps ->
      derivable Σ (j_ty Γ B)).

(* Thm 6 for the kernel: all term results and the six named clauses. *)
Definition Thm6 : Prop :=
  Thm6_result_types /\ Thm6_1 /\ Thm6_2 /\ Thm6_3 /\ Thm6_4 /\ Thm6_arrow /\ Thm6_6.

(* Thm 7. Let Θ be a context. Contraction does not depend on choices.
   Surviving names identify declarations across presentations. Concrete
   contexts list the newest declaration first. The (ps) rules introduce
   declarations in the order from oldest to newest. *)
Definition Thm7 : Prop :=
  forall Σ D, definitions_ok Σ -> derivable Σ (j_ctx D) ->
    (forall s t, ct D s -> ct D t ->
      rest s = rest t /\
      (forall i, In i (rest s) -> now D s i = now D t i) /\
      (forall i, i < length D -> kappa s i = kappa t i)) /\
    (forall s t first second, ct D s -> ct D t ->
      Permutation first (rest s) -> named_ps (now D s) first ->
      Permutation second (rest t) -> named_ps (now D t) second ->
      first = second /\
      (forall i, In i first -> now D s i = now D t i) /\
      (forall i, i < length D -> kappa s i = kappa t i)) /\
    (forall st names, ct D st -> Permutation (rest st) names ->
      contraction_presentation_order D st names ->
      let target := compact_context D st names in
      pasting (tyat target) (seq 0 (length target)) /\
      derivable Σ (j_sub target (compact_arguments D st names) D)) /\
    (forall st, ct D st ->
      exists names, Permutation (rest st) names /\
        contraction_presentation_order D st names /\
        let target := compact_context D st names in
        pasting (tyat target) (seq 0 (length target)) /\
        derivable Σ (j_sub target (compact_arguments D st names) D)) /\
    (forall st names, Forall (fun A => ~ is_eq A) D ->
      (ct D st /\ Permutation (rest st) names /\ contraction_presentation_order D st names <->
        st = State var (seq 0 (length D)) /\ Permutation (seq 0 (length D)) names /\
        contraction_presentation_order D st names /\ pasting (tyat D) names)).

(* Thm 8. Intrinsic diagram extension and substitution on every row of
   the recursive interpretation. *)
Definition Thm8 : Prop :=
  planar_diagram_extension_property /\ recursive_substitution_property.

(* Thm 9. The recursive value of the contracted term has the boundary
   named by its contracted type in compact survivor coordinates. *)
Definition Thm9 : Prop := contracted_nested_value_property.

(* Thm 10.1. The named identities and total cells witness the geometric
   side condition on the rows of recursively evaluated endpoints. *)
Definition Thm10_1_geometric : Prop :=
  object_identity_case /\ piece_identity_case /\ nested_piece_identity_case /\
  shapeless_total_map_case /\ positive_total_cell_case /\ total_cell_gap_classification.

(* Thm 10.2. Two composable unary arrows in the same gap have no
   operation-free inhabitant in the reverse interchanger direction.
   The declarations may appear in any valid order. *)
Definition Thm10_2 : Prop :=
  forall Σ, definitions_ok Σ ->
  forall Γ (first : bool) X Y Z f alpha f' q beta q' t,
    let gap := if first then 0 else 1 in
    let D := tyat Γ in
    let left := maps [var X] (var Y) in
    let right := maps [var Y] (var Z) in
    let alpha_cell := Cel (Hom (Some ([var X], var Y)) gap [(To, var f, var f')]) (var alpha) in
    let beta_cell := Cel (Hom (Some ([var Y], var Z)) gap [(To, var q, var q')]) (var beta) in
    let first_path := term (seqc (postc alpha_cell (var Z) (var q)) (pre (var X) (var f') beta_cell)) in
    let second_path := term (seqc (pre (var X) (var f) beta_cell) (postc alpha_cell (var Z) (var q'))) in
    let source := if first then first_path else second_path in
    let target := if first then second_path else first_path in
    let initial_map := thenm (var X) (var Y) (var Z) (var f) (var q) in
    let final_map := thenm (var X) (var Y) (var Z) (var f') (var q') in
    let reverse := cell To gap (cell To gap (maps [var X] (var Z)) initial_map final_map) target source in
    Permutation [Z; q; beta; q'; Y; f; alpha; f'; X] (seq 0 (length Γ)) ->
    D X = star -> D Y = star -> D Z = star ->
    D f = left -> D f' = left -> D q = right -> D q' = right ->
    D alpha = cell To gap left (var f) (var f') ->
    D beta = cell To gap right (var q) (var q') ->
    operation_free t ->
    ~ derivable Σ (j_tm Γ t reverse).

(* Thm 11. Decide kernel SC for every raw type over a pasting context.
   The ambient list enumerates the distinct declaration names of the
   context. A full context has domain seq 0 (length D), and contraction
   only removes declarations from that domain. *)
Definition Thm11_kernel : Type :=
  { decide : look -> list nat -> ty -> bool |
    forall D xs A, NoDup xs -> pasting D xs ->
      decide D xs A = true <-> SC D xs A }.

(* The same decision program reflects geometric SC on formed operation-free
   types over a planar presentation. Its endpoints use full recursive values. *)
Definition Thm11_geometric : Type :=
  { kernel : Thm11_kernel |
    forall Γ T (ambient : planar (tyat Γ) T) Σ,
      Permutation (tree_vars T) (seq 0 (length Γ)) -> definitions_ok Σ ->
      forall A, derivable Σ (j_ty Γ A) -> operation_free_ty A ->
        proj1_sig kernel (tyat Γ) (seq 0 (length Γ)) A = true <->
        nested_geometric_SC Γ T ambient A }.

(* Thm 12. Check each raw judgment and infer the unique type of a raw term
   in the current kernel over a checked registry. *)
Definition Thm12 : Type :=
  { check_judgment : list opaque -> judgment -> bool &
  { infer_term : list opaque -> list ty -> tm -> option ty |
    (forall Σ J, definitions_ok Σ -> (check_judgment Σ J = true <-> derivable Σ J)) /\
    (forall Σ Γ t A, definitions_ok Σ ->
      (infer_term Σ Γ t = Some A <-> derivable Σ (j_tm Γ t A))) }}.

(* Thm 12, standalone judgments of the sheet. The contraction checker
   checks both the compact target and the substitution on the source. *)
Definition Thm12_standalone : Type :=
  { check_pasting : list ty -> bool &
  { check_context_contraction : list opaque -> list ty -> list ty -> list tm -> bool &
  { check_telescope_contraction : list opaque -> list ty -> tel -> list ty -> list tm -> bool &
  { check_multimap : list opaque -> list ty -> tm -> list tm -> tm -> bool &
  { check_signature : list opaque -> list ty -> dir -> list entry -> bool |
    (forall Γ, check_pasting Γ = true <-> pasting (tyat Γ) (seq 0 (length Γ))) /\
    (forall Σ Θ Δ δ, definitions_ok Σ ->
      (check_context_contraction Σ Θ Δ δ = true <->
        derivable Σ (j_ctx Θ) /\
        exists st names, ct Θ st /\ Permutation (rest st) names /\
          contraction_presentation_order Θ st names /\
          Δ = compact_context Θ st names /\ δ = compact_arguments Θ st names)) /\
    (forall Σ Γ E T δ, definitions_ok Σ ->
      (check_telescope_contraction Σ Γ E T δ = true <-> telescope_contracts Σ Γ E T δ)) /\
    (forall Σ Γ t Xs Z, definitions_ok Σ ->
      (check_multimap Σ Γ t Xs Z = true <-> multimap_over Σ Γ t Xs Z)) /\
    (forall Σ Γ d es, definitions_ok Σ ->
      (check_signature Σ Γ d es = true <-> signature_over Σ Γ d es)) }}}}}.

(* Thm 13. In a checked registry, unfolding preserves every judgment.
   A bound of symbol_count means that only primitive operation identifiers
   occur anywhere in the raw judgment. *)
Definition Thm13 : Prop :=
  forall Σ, definitions_ok Σ ->
    (forall J, derivable Σ J -> derivable [] (unfold_registry Σ J)) /\
    (forall J, judgment_operation_head_bound J <= symbol_count ->
      (derivable Σ J <-> derivable [] J)).

(* Simultaneous metatheory for the current Rocq kernel. The numbered
   statements all refer to its single syntax and rule table. *)
Definition Thm14_current : Type :=
  ((Thm1 /\ Thm2 /\ Thm3 /\ Thm4 /\ Thm5 /\ Thm6 /\ Thm7 /\ Thm8 /\ Thm9 /\
     Thm10_1_geometric /\ Thm10_2) *
    (Thm11_geometric * (Thm12 * (Thm12_standalone * Thm13))))%type.

(* Thms 15 and 16 on operation-free contexts, types, terms, argument lists
   and substitutions. The action preserves derivability and commutes
   literally with substitution into operation-free terms and types. *)
Definition Thm15_operation_free : Prop := operation_free_orientation_preservation TotalDual.
Definition Thm16_operation_free : Prop := operation_free_orientation_preservation Mirror.

(* Thms 15 and 16 for the structural fragment with opaque calls. *)
Definition Thm15_opaque : Prop := opaque_orientation_preservation TotalDual.
Definition Thm16_opaque : Prop := opaque_orientation_preservation Mirror.

(* An intermediate result for Thm 25. Pull back the original chosen χ
   along any map into its right object. The first projection has both
   components of Inv, in either variance and on either side. *)
Definition Thm25_ordinary_chi_pullback : Type :=
  { object_equality : sign -> side -> tm -> list tm -> tm -> tm -> tm &
  { map_comparison : sign -> side -> tm -> list tm -> tm -> tm -> tm |
    forall Σ Γ v s X G S h,
      definitions_ok Σ ->
      derivable Σ (j_tm Γ X star) ->
      Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
      derivable Σ (j_tm Γ S star) ->
      let E := part_of G 0 in
      let p := part_of G 1 in
      let a := part_of G 2 in
      let l := part_of G 4 in
      let T := comma v s E X p in
      let L := gen (Lsg v s (T 0) E a) 0 in
      let R := gen (Rsg v s E X p (T 0) (T 1) a l) 0 in
      derivable Σ (j_tm Γ h (mapT S R)) ->
      let P := pull_sg S L R h (chi v s E X p (T 0) (T 1) a l) in
      let equality := object_equality v s X G S h in
      derivable Σ (j_tm Γ equality (Inv1 (gen P 0) S)) /\
      derivable Σ (j_tm Γ (map_comparison v s X G S h) (Inv2 (gen P 0) S (gen P 1) equality))
  }}.

(* Thm 25, the groupoid clause at After for both variances. The witness
   functions supply the projection comparison, the comparison over the base,
   and the two parts of invertibility of χ at the identity lift. *)
Definition Thm25_groupoid_after : Type :=
  { projection : sign -> tm -> tm -> tm -> tm -> tm &
  { over : sign -> tm -> tm -> tm -> tm -> tm -> tm &
  { chi_inverse : sign -> tm -> tm -> tm -> tm &
  { chi_comparison : sign -> tm -> tm -> tm -> tm |
    forall Σ Γ v E X p c c',
      definitions_ok Σ ->
      derivable Σ (j_tm Γ E star) ->
      derivable Σ (j_tm Γ X star) ->
      derivable Σ (j_tm Γ p (mapT E X)) ->
      derivable Σ (j_tm Γ c (fst (grpd 1 1 X))) ->
      derivable Σ (j_tm Γ c' (snd (grpd 1 1 X) c)) ->
      let T := comma v After E X p in
      let a := T 1 in
      let l := idt (Hom (Some ([T 0], E)) (gap_at After) []) a in
      let fields := [chi_comparison v E X p; chi_inverse v E X p; over v E X p c c';
        l; projection v E X p c; a; p; E] in
      Forall (derivable Σ) (families_ok Γ [Fibration X v After fields])
  }}}}.
