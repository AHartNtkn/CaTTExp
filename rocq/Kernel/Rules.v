(* Def 4. The kernel (spec/kernel-summary.md §§1–10), as one table.

   [rule Σ J] gives the premises of the judgment J. [derivable Σ] is the least relation closed under the rules.
   The term table has a declarative reading [term_row_holds] and an evaluator [rule_tm].
   No rule has a premise about its own conclusion. *)
From CaTTExp.Kernel Require Export Coherence Places Operations.

(* An opaque definition: its arity, its type and its body (§10) *)
Record opaque := Opaque { arity : list ty; result : ty; body : tm }.
Inductive side_condition :=
| s_gap (k : kind) (g : nat) (A : ty)            (* t →_A u and t ≡_A u may be formed in the gap g *)
| s_coherent (Θ : list ty) (A : ty)              (* Θ ⊢ct Θ₀, Θ and A operation-free, SC(Θ₀, A[κ]) *)
| s_cells (A : ty)                               (* a type of cells: any type but ⋆ *)
| s_maps (A : ty)                                (* a type of multimaps, or of cells between multimaps *)
| s_signature (P : sg)                           (* Δ is first or last *)
| s_any (P : sg).                                (* Δ is a signature *)
Inductive judgment := j_ctx (Γ : list ty) | j_ty (Γ : list ty) (A : ty) | j_tm (Γ : list ty) (t : tm) (A : ty)
| j_args (Γ : list ty) (s : list tm) (Δ : list ty) (* arguments for Δ, with ambient variables in Γ *)
| j_sub (Γ : list ty) (s : list tm) (Δ : list ty)  (* Γ ⊢ s : Δ, for a target context Δ *)
| j_side (s : side_condition)
| j_natural (Γ : list ty) (P : sg) (C : ty) (D : natural_data).

Fixpoint directed (A : ty) : Prop := match A with cell k _ A _ _ => k = To /\ directed A | _ => True end.
Definition side_holds (s : side_condition) : Prop := match s with
  | s_gap k g A => (k = To -> directed A) /\ match A with
      | star => k = Eq /\ g = 0 | maps Xs _ => g <= length Xs | cell _ g' _ _ _ => g = g' end
  | s_coherent Θ A => coherent Θ A
  | s_cells A => A <> star | s_maps A => of_maps A
  | s_signature P => first_or_last P | s_any P => any_signature P end.

(* Flatten the two structural substitution rules for checking an argument list. *)
Fixpoint subst_ok (Γ : list ty) (s : list tm) (Δ : list ty) : option (list judgment) := match s, Δ with
  | [], [] => Some [j_ctx Γ] | t :: s, A :: Δ => option_map (cons (j_tm Γ t (A[^ s]))) (subst_ok Γ s Δ) | _, _ => None end.

(* Γ ⊢ Δ: the entries are well typed, and the families in them are fibrations *)
Definition families_ok (Γ : list ty) (fs : list fibration) : list judgment := flat_map (fun f =>
  map (fun i => j_tm Γ (part_of (data f) i) (fib_ty_at (variance f) (its_side f) (base f) (data f) i)) (seq 0 fib_size)) fs.
(* The projection comparison can display a value whose total does not appear in C. *)
Definition natural_data_ok (Γ : list ty) (D : natural_data) : list judgment :=
  families_ok Γ (natural_families D) ++
  match D with
  | displayed_families sources _ F G =>
      let S_ := motive_source sources in
      map (fun S => j_tm Γ S star) sources ++
      [j_tm Γ (motive_total S_ F) star; j_tm Γ (motive_total S_ G) star]
  | no_families => []
  end.
(* the inverse data of the value of a cell u ≡ v over ⋆ *)
Definition inverse_ok (Γ : list ty) (es : list entry) (e : entry) : list judgment := match e with
  | over_cell w c [i2; i1] _ => let '(P, Q, m) := value_map es w c in [j_tm Γ i1 (Inv1 P Q); j_tm Γ i2 (Inv2 P Q m i1)] | _ => [] end.
Fixpoint entry_premises (Γ : list ty) (es : list entry) : list judgment := match es with [] => []
  | e :: es => families_ok (sg_ctx es ++ Γ) (entry_families e) ++ inverse_ok (sg_ctx es ++ Γ) es e ++ entry_premises Γ es end.
Definition sg_ok (Γ : list ty) (P : sg) : list judgment := j_ctx (sg_ctx (entries P) ++ Γ) :: entry_premises Γ (entries P).

(* ** (arrow): the type of the part i of (c, κ₀, κ₁, κᵢ), where c is the cell with one more input I (§6) *)
Definition arr_hom (Xs Ys : list tm) (A : tm) (bs : list (tm * tm)) : hom :=
  Hom (Some (Xs ++ I_ :: Ys, A)) (length Xs) (map (fun b => (To, fst b, snd b)) bs).
Definition arr_end (n : nat) (H : hom) (b : bool) : hom := set_gap n (end_hom (the_I n) b H).
Definition arr_part (Xs Ys : list tm) (A : tm) (bs : list (tm * tm)) (p q r : tm) (i : nat) (c k0 k1 : tm) : ty :=
  let n := length Xs in let H := arr_hom Xs Ys A bs in let I := the_I n in let C := Cel H c in
  let c0 := term (at_end I false C) in let c1 := term (at_end I true C) in
  match i with 0 => ty_of H | 1 => eqT (ty_of (arr_end n H false)) c0 p | 2 => eqT (ty_of (arr_end n H true)) c1 q
  | _ => eq_ (tens I H p q) (mv n H c0 c1 p q (term (at_arrow I C)) k0 k1) r end.
(* the residuals: the type of the part i of (f, κ) *)
Definition res_part (lf : bool) (A C : tm) (Ws : list tm) (t : tm) (i : nat) (f : tm) : ty :=
  match i with 0 => maps Ws (resid lf A C) | _ => eqT (maps (if lf then A :: Ws else Ws ++ [A]) C) (eval_at lf A C Ws f) t end.

(* ** Γ ⊢ E ▷ δ (§§4, 6): the premises, the entries of E and its point δ, the last entry first *)
Definition wkp (n : nat) := map (fun b : tm * tm => (wk n (fst b), wk n (snd b))).
Definition wks (n : nat) := map (wk n).
Record contraction := Contraction { premises : list judgment; telescope : list ty; point_ : list tm; condition : ty -> judgment }.
Definition contracts_to (Γ : list ty) (E : tel) : option contraction := match E with
  | ePt lf g A u =>                            (* (≡) *)
      let c := if lf then cell Eq g (wk_ty 1 A) (wk 1 u) (var 0) else cell Eq g (wk_ty 1 A) (var 0) (wk 1 u) in
      Some (Contraction [j_ty Γ A; j_tm Γ u A; j_side (s_gap Eq g A)] [c; A] [refl (match faces (view A) with [] => set_gap g (view A) | _ => view A end) u; u] (fun C => j_side (s_cells C)))
  | eLift P s =>                                 (* (lift): h : υ → σ for a first signature and h : σ → υ for a last one *)
      let u := gens P in let '(σ, τ) := match dir_of P with First => (u, s) | Last => (s, u) end in
      option_map (fun ps => Contraction (j_side (s_signature P) :: sg_ok Γ P ++ ps)
        (mor_ctx P σ τ (one_mor (dir_of P) (entries P) σ)) (lifts P s (sg_mor P)) (fun C => j_side (s_maps C))) (subst_ok Γ s (sg_ctx (entries P)))
  | eMor P s =>                                  (* (mor): (B, τ, h : σ → τ) *)
      let n := sg_size P in let ones := one_mor (dir_of P) (entries P) s in
      let E := mor_ctx (wk_sg n P) (wks n s) (vs 0 n) (wks n ones) ++ sg_ctx (entries P) in
      option_map (fun ps => Contraction (j_side (s_any P) :: sg_ok Γ P ++ ps) E (ones ++ s) (fun C => j_natural (E ++ Γ) P C no_families)) (subst_ok Γ s (sg_ctx (entries P)))
  | eArr Xs Ys A bs p q r =>
      let part i := arr_part (wks i Xs) (wks i Ys) (wk i A) (wkp i bs) (wk i p) (wk i q) (wk i r) i (var (i - 1)) (var (i - 2)) (var (i - 3)) in
      let H := arr_hom Xs Ys A bs in let n := length Xs in
      Some (Contraction [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false)); j_tm Γ q (ty_of (arr_end n H true)); j_tm Γ r (ty_of (tens (the_I n) H p q))]
        (map part [3; 2; 1; 0]) (map (arr Xs Ys A bs p q r) [3; 2; 1; 0]) (fun C => j_side (s_maps C)))
  | eRes lf A C Ws t =>
      let T := maps (if lf then A :: Ws else Ws ++ [A]) C in
      Some (Contraction [j_ty Γ T; j_tm Γ t T] [res_part lf (wk 1 A) (wk 1 C) (wks 1 Ws) (wk 1 t) 1 (var 0); maps Ws (resid lf A C)]
        [res lf A C Ws t 1; res lf A C Ws t 0] (fun C => j_side (s_maps C))) end.

Definition motive_condition (Γ : list ty) (K : contraction) (M : contraction_motive) (C : ty) : judgment :=
  match M with
  | ordinary_motive _ => condition K C
  | family_motive P _ sources d F G =>
      j_natural (telescope K ++ Γ) P C (displayed_families sources d F G)
  end.

Definition inverse_hom (g : nat) (A : ty) : hom :=
  match faces (view A) with [] => set_gap g (view A) | _ => view A end.

(* ** The rules for terms: the premises and the type *)
Definition kernel_symbol_ids : list nat := seq 0 symbol_count.

Section Table.
Context (Σ : list opaque).
Definition symbol (h : nat) : option (list ty * ty) :=
  match nth_error kernel_symbol_ids h with
  | Some i => Some (kernel_symbol i)
  | None => option_map (fun o => (arity o, result o)) (nth_error Σ (h - symbol_count))
  end.
(* Each indexed row supplies its bound and computes its premises and type only
   after the evaluator accepts the index. The notation lets both readings
   reduce directly on the term constructor. *)
Local Notation "'term_table' Γ subject ordinary bounded" :=
  (match subject with
   | var n => ordinary (option_map (fun A => ([j_ctx Γ], wk_ty (S n) A)) (nth_error Γ n))
   | coh Θ A s =>
       ordinary (Some ([j_ty Θ A; j_side (s_coherent Θ A); j_sub Γ s Θ], A[^ s]))
   | op h s => ordinary (option_map (fun '(Δ, A) => ([j_sub Γ s Δ], A[^ s])) (symbol h))
   | con E C p e =>
       ordinary (match contracts_to Γ (motive_tel E) with
       | None => None
       | Some K =>
           Some (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K E C;
                 j_tm Γ p (C[^ point_ K]); j_args Γ e (telescope K)], C[^ e])
       end)
   | conb E C p =>
       ordinary (match contracts_to Γ (motive_tel E) with
       | None => None
       | Some K =>
           Some (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K E C; j_tm Γ p (C[^ point_ K])],
                 eqT (C[^ point_ K]) (con E C p (point_ K)) p)
       end)
   | inv b g A x y t s s' l r =>                  (* (eqv), between objects, multimaps and cells *)
       ordinary (let H := inverse_hom g A in let e := inv false g A x y t s s' l r in
       match A with
       | star => Some ([j_ty Γ (maps [x] y); j_side (s_gap Eq g star); j_tm Γ t (maps [x] y); j_tm Γ s (maps [y] x); j_tm Γ s' (maps [y] x);
                        j_tm Γ l (eqT (maps [y] y) (thenm y x y s t) (id_ob y)); j_tm Γ r (eqT (maps [x] x) (thenm x y x t s') (id_ob x))],
                       if b then eqT (maps [x] y) (cong_T star x y e) t else cell Eq g star x y)
       | _ => let c a b t := Cel (with_face H To a b) t in
              Some ([j_ty Γ (cell To g A x y); j_tm Γ t (cell To g A x y); j_tm Γ s (cell To g A y x); j_tm Γ s' (cell To g A y x);
                     j_tm Γ l (eq_ (with_face H To y y) (term (seqc (c y x s) (c x y t))) (idt H y));
                     j_tm Γ r (eq_ (with_face H To x x) (term (seqc (c x y t) (c y x s'))) (idt H x))],
                    if b then cell Eq g (cell To g A x y) (arrow_of H x y e) t else cell Eq g A x y) end)
   | gen P i => bounded i (sg_size P) (fun _ : unit =>              (* (form) *)
       (j_side (s_signature P) :: sg_ok Γ P,
        (nth (sg_size P - 1 - i) (sg_ctx (entries P)) star)[^ map (gen P) (rev (seq 0 i))]))
   | lft P s i => bounded i (sg_mor P) (fun _ : unit =>             (* (lift) *)
       let u := gens P in let '(σ, τ) := match dir_of P with First => (u, s) | Last => (s, u) end in
       (j_side (s_signature P) :: sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))],
         mor_ty (dir_of P) (entries P) i σ τ (lifts P s i) (one_mor (dir_of P) (entries P) σ)))
   | arr Xs Ys A bs p q r i => bounded i 4 (fun _ : unit =>
       let H := arr_hom Xs Ys A bs in let n := length Xs in let a := arr Xs Ys A bs p q r in
       ([j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false));
         j_tm Γ q (ty_of (arr_end n H true)); j_tm Γ r (ty_of (tens (the_I n) H p q))],
         arr_part Xs Ys A bs p q r i (a 0) (a 1) (a 2)))
   | res lf A C Ws t i => bounded i 2 (fun _ : unit =>
       let T := maps (if lf then A :: Ws else Ws ++ [A]) C in
       ([j_ty Γ T; j_tm Γ t T], res_part lf A C Ws t i (res lf A C Ws t 0)))
   end)
  (at level 9, Γ at level 8, subject at level 8, ordinary at level 8,
   bounded at level 8, only parsing).

Definition rule_tm (Γ : list ty) (t : tm) : option (list judgment * ty) :=
  term_table Γ t
    (fun row => row)
    (fun i n row => if i <? n then Some (row tt) else None).

Definition term_row_holds (Γ : list ty) (t : tm) (A : ty) (ps : list judgment) : Prop :=
  term_table Γ t
    (fun row => row = Some (ps, A))
    (fun i n row => i < n /\ row tt = (ps, A)).

Local Lemma bounded_term_row_iff {X : Type} i n (row result : X) :
  (if i <? n then Some row else None) = Some result <-> i < n /\ row = result.
Proof.
  split.
  - destruct (i <? n) eqn:bound; [|discriminate].
    intros [= same]. split; [now apply Nat.ltb_lt|exact same].
  - intros [bound same]. now rewrite (Logic.proj2 (Nat.ltb_lt i n) bound), same.
Qed.

Lemma rule_tm_iff Γ t A ps :
  rule_tm Γ t = Some (ps, A) <-> term_row_holds Γ t A ps.
Proof.
  destruct t; cbn [rule_tm term_row_holds]; try reflexivity; apply bounded_term_row_iff.
Qed.

Inductive rule : judgment -> list judgment -> Prop :=
| r_empty : rule (j_ctx []) []                                                                          (* (ε) *)
| r_ext Γ A : rule (j_ctx (A :: Γ)) [j_ty Γ A]                                                          (* (ext) *)
| r_star Γ : rule (j_ty Γ star) [j_ctx Γ]                                                               (* (⋆) *)
| r_maps Γ Xs Z : rule (j_ty Γ (maps Xs Z)) (j_ctx Γ :: map (fun X => j_tm Γ X star) (Z :: Xs))
| r_cell Γ k g A t u : rule (j_ty Γ (cell k g A t u)) [j_ty Γ A; j_tm Γ t A; j_tm Γ u A; j_side (s_gap k g A)]     (* (→) and ≡ *)
| r_args_empty Γ : rule (j_args Γ [] []) [j_ctx Γ]                                                       (* (⟨⟩) *)
| r_args_ext Γ s Δ t A : rule (j_args Γ (t :: s) (A :: Δ)) [j_args Γ s Δ; j_tm Γ t (A[^ s])]              (* (ext-sub) *)
| r_sub Γ s Δ : rule (j_sub Γ s Δ) [j_ctx Δ; j_args Γ s Δ]
| r_term Γ t A ps : term_row_holds Γ t A ps -> rule (j_tm Γ t A) ps
| r_side s : side_holds s -> rule (j_side s) []
| r_natural Γ P C D : displayed_natural P C D -> rule (j_natural Γ P C D) (natural_data_ok Γ D).
(* Use the evaluator equations when computing or comparing rows in proofs. *)
Lemma r_tm Γ t A ps : rule_tm Γ t = Some (ps, A) -> rule (j_tm Γ t A) ps.
Proof.
  intros row. apply r_term. exact (Logic.proj1 (rule_tm_iff Γ t A ps) row).
Qed.

Lemma term_rule_iff Γ t A ps : rule (j_tm Γ t A) ps <-> rule_tm Γ t = Some (ps, A).
Proof.
  split; [|apply r_tm].
  inversion 1 as [| | | | | | | |Γ' t' A' ps' valid| |]; subst.
  exact (Logic.proj2 (rule_tm_iff _ _ _ _) valid).
Qed.

Inductive derivable : judgment -> Prop := derive J ps : rule J ps -> Forall derivable ps -> derivable J.

Lemma term_derivation_iff Γ t A :
  derivable (j_tm Γ t A) <->
  exists ps, rule_tm Γ t = Some (ps, A) /\ Forall derivable ps.
Proof.
  split.
  - intros typed. inversion typed as [J ps row premises]; subst.
    exists ps. split; [exact (Logic.proj1 (term_rule_iff Γ t A ps) row)|exact premises].
  - intros (ps & row & premises). eapply derive; [exact (r_tm Γ t A ps row)|exact premises].
Qed.
End Table.

(* The table of opaque definitions: each is checked over the earlier ones, and its body is not a variable (§10) *)
Definition not_var (t : tm) : Prop := match t with var _ => False | _ => True end.
Inductive definitions_ok : list opaque -> Prop :=
| no_definitions : definitions_ok []
| one_more Σ D A t : definitions_ok Σ -> derivable Σ (j_tm D t A) -> derivable Σ (j_ty D A) -> not_var t -> definitions_ok (Σ ++ [Opaque D A t]).
