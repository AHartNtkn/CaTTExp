(* First and last signatures, covariant expressions, and terms of ⋆ (spec/kernel-summary.md §§6, 8), as relations.

   An expression in a signature stands under the entries of that signature and of those around it. They are given in
   three lists, the innermost first: [es] the entries of the signature that is being read, [vis] those of the signatures around it
   whose carriers may stand in open places, and [hid] those around a term of ⋆, which only its families may use. "Over Γ"
   means that no variable of the three lists occurs. *)
From CaTTExp.Kernel Require Export Structures Core.

Inductive mode := FirstOnly | LastOnly | AnySignature.       (* the third line of the table is asked of a first and of a last entry *)
Definition is_place (es : list entry) (i : nat) : Prop := comp_index es i <> None.        (* a carrier, or the total object of El *)
Definition over_ctx (k : nat) (t : tm) : Prop := exists t', wk k t' = t.
Definition full_entry (e : entry) : Prop := match e with el _ _ n => n = 8 | over_value _ _ n => n = 4 | over_cell _ _ _ n => n = 2
  | star_cell k _ _ _ bs n => n = match k, bs with Eq, [] => 4 | _, _ => 2 end | _ => True end.
Definition cut_entry (e : entry) : Prop := match e with el _ _ n => 1 <= n <= 8 | over_value _ _ n => 1 <= n <= 4 | over_cell _ _ _ n => 1 <= n <= 2
  | star_cell k _ _ _ bs n => 1 <= n <= match k, bs with Eq, [] => 4 | _, _ => 2 end | _ => True end.
(* an operation or cell into a carrier over a base is followed by its cell o *)
Definition closed (es : list entry) : Prop := match es with
  | field A _ :: es => proj_of es (target_of A) = None /\ el_of es (target_of A) = None
  | over _ :: field A _ :: es => el_of es (target_of A) = None | _ => True end.
(* the record of a source S: it is typed over the first m entries, or over Γ *)
Definition recorded (es : list entry) (S_ : tm) (r : option nat) : Prop := match r with
  | None => over_last (total entry_size es) S_ = true
  | Some m => m <= length es /\ over_ctx (total entry_size (firstn (length es - m) es)) S_ end.
Fixpoint base_type (A : ty) : list tm * tm := match A with maps Xs Z => (Xs, Z) | cell _ _ A _ _ => base_type A | star => ([], var 0) end.
Fixpoint of_maps (A : ty) : Prop := match A with maps _ _ => True | cell _ _ A _ _ => of_maps A | star => False end.
(* over ⋆ a cell → goes between maps, and a cell ≡ between maps, arrows or cells ≡ *)
Fixpoint star_type (A : ty) : Prop := match A with star => False | maps _ _ => True
  | cell To _ A _ _ => match A with maps _ _ => True | _ => False end | cell Eq _ A _ _ => star_type A end.

(* the second entry of Ψ, for the term U(Ψ) of ⋆ over Core(Z), is a map to Core(Z) *)
Definition over_core (Z : tm) (es : list entry) : Prop := match rev es with
  | carrier :: field A _ :: _ => A = maps [var 0] (wk 1 (core Z)) | carrier :: proj B :: _ => B = wk 1 (core Z) | _ => False end.
(* N ↓ X and X ↓ N over ⋆, for a family F over N and the term x ; G of ⋆ over X, or G if x is None *)
Definition star_comma_sg (flip : bool) (N X : tm) (F : family) (x : option tm) (M : tm) (G : family) (r : option nat) : sg :=
  let an := pulled (var 2) (var 1) (wk 3 N) (wk_fam 3 F) in
  let bx := pulled (var 2) (match x with Some x => thenm (var 2) (wk 3 X) (wk 3 M) (var 0) (wk 3 x) | None => var 0 end) (wk 3 M) (wk_fam 3 G) in
  Sg Last [if flip then star_cell To bx an r [] 2 else star_cell To an bx r [] 2; field (maps [var 1] (wk 2 X)) [Some 1]; field (maps [var 0] (wk 1 N)) [Some 1]; carrier].
Inductive cov : list entry -> list entry -> option tm -> tm -> Prop :=
| cov_fixed vis hid bz t : fixed vis hid bz t -> cov vis hid bz t                                 (* K *)
| cov_carrier vis hid bz i : is_place vis i -> cov vis hid bz (var i)                          (* X *)
| cov_form vis hid bz P i m : is_carrier (entries P) (sg_size P - 1 - i) = true -> i < sg_size P ->
    m = match dir_of P with First => FirstOnly | Last => LastOnly end -> placed m vis hid bz P -> cov vis hid bz (gen P i)     (* μΔ′, ∀Δ′ *)
(* an object over Γ; inside a term of ⋆ over Core(Z) also Core(Z), and the total object of a term of ⋆ that is built from the
   entries around it. "Constantly X", for a carrier X around it, is refused *)
with fixed : list entry -> list entry -> option tm -> tm -> Prop :=
| fixed_over vis hid bz t : over_ctx (total entry_size (vis ++ hid)) t -> fixed vis hid bz t
| fixed_total vis hid bz w : bz <> None -> star_term [] hid bz w -> fixed vis hid bz (wk (total entry_size vis) (val_total w))
| fixed_core vis hid Z : fixed vis hid (Some Z) (wk (total entry_size vis) (core Z))
with placed : mode -> list entry -> list entry -> option tm -> sg -> Prop :=
| placed_sg m vis hid bz P : all_entries m vis hid bz (entries P) -> Forall full_entry (entries P) -> closed (entries P) -> placed m vis hid bz P
with all_entries : mode -> list entry -> list entry -> option tm -> list entry -> Prop :=
| no_entries m vis hid bz : all_entries m vis hid bz []
| more_entries m vis hid bz e es : all_entries m vis hid bz es -> entry_ok m vis hid bz es e -> all_entries m vis hid bz (e :: es)
with entry_ok : mode -> list entry -> list entry -> option tm -> list entry -> entry -> Prop :=
| ok_carrier m vis hid bz es : closed es -> entry_ok m vis hid bz es carrier
| ok_proj m vis hid bz es B : m <> LastOnly -> fixed (carrier :: es ++ vis) hid bz B -> entry_ok m vis hid bz (carrier :: es) (proj B)
| ok_el m vis hid bz es v s n : m <> LastOnly -> match es with carrier :: _ | proj _ :: _ => True | _ => False end -> entry_ok m vis hid bz es (el v s n)
| ok_field m vis hid bz es A r : closed es -> of_maps A -> Forall2 (recorded es) (fst (base_type A)) r ->
    between m vis hid bz es (fst (base_type A)) (snd (base_type A)) ->
    (el_of es (target_of A) <> None -> star_type A /\ length (fst (base_type A)) = 1) -> entry_ok m vis hid bz es (field A r)
| ok_over m vis hid bz es A r w : m <> LastOnly -> proj_of es (target_of A) <> None -> entry_ok m vis hid bz (field A r :: es) (over w)
| ok_over_value m vis hid bz es w r n X v s G : m <> LastOnly -> match es with field A _ :: es => proj_of es (target_of A) = None | _ => True end -> (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\ el_of es X = Some (Fam v s G)) ->
    star_term (es ++ vis) hid bz w -> value_sign w = None \/ value_sign w = Some (v, s) -> recorded es (val_total w) r -> entry_ok m vis hid bz es (over_value w r n)
| ok_over_cell m vis hid bz es w c r n k g A t u v s G : m <> LastOnly -> match es with field A _ :: es => proj_of es (target_of A) = None | _ => True end -> fst (fst (declared es)) = cell k g A t u -> el_of es (target_of A) = Some (Fam v s G) -> g = gap_at s ->
    Forall (fun S_ => recorded es S_ r) (inputs (view (pT (fst (cell_over es w c))))) -> entry_ok m vis hid bz es (over_cell w c r n)
| ok_star_cell m vis hid bz es k F G r bs n : m <> FirstOnly -> closed es -> star_term (es ++ vis) hid bz F -> star_term (es ++ vis) hid bz G -> val_source F = val_source G ->
    match value_sign F, value_sign G with Some a, Some b => a = b | _, _ => True end ->
    (m = LastOnly -> from_carrier vis hid bz es (val_source F)) -> (m <> LastOnly -> cov (es ++ vis) hid bz (val_source F)) ->
    (bs <> [] -> k = Eq /\ Nat.even (length bs) = true) -> recorded es (val_total (fst (star_ends F G))) r -> entry_ok m vis hid bz es (star_cell k F G r bs n)
(* the three lines of the table: the sources and the target of an entry *)
with between : mode -> list entry -> list entry -> option tm -> list entry -> list tm -> tm -> Prop :=
| between_any m vis hid bz es Xs Z : m = AnySignature -> Forall (cov (es ++ vis) hid bz) Xs -> cov (es ++ vis) hid bz Z -> between m vis hid bz es Xs Z
| between_first m vis hid bz es Xs i : m = FirstOnly -> Forall (cov (es ++ vis) hid bz) Xs -> is_carrier es i = true -> between m vis hid bz es Xs (var i)
| between_last m vis hid bz es Ks X Ks' Z : m = LastOnly -> Forall (fixed (es ++ vis) hid bz) Ks -> from_carrier vis hid bz es X -> Forall (fixed (es ++ vis) hid bz) Ks' ->
    cov (es ++ vis) hid bz Z -> between m vis hid bz es (Ks ++ X :: Ks') Z
(* a carrier X of this signature, or X.N: N ↓ X or X ↓ N, with its arrow in either gap *)
with from_carrier : list entry -> list entry -> option tm -> list entry -> tm -> Prop :=
| from_X vis hid bz es i : is_carrier es i = true -> from_carrier vis hid bz es (var i)
| from_XN vis hid bz es i N P n x (flip : bool) g : is_carrier es i = true -> g <= 1 -> fixed (es ++ vis) hid bz N -> fixed (es ++ vis) hid bz P ->
    fixed_map (es ++ vis) hid bz N P n -> from_carrier vis hid bz es (gen (comma_ob_sg flip g N (var i) P n x) 0)
| from_XN_star vis hid bz es i N F x M G (flip : bool) r : is_carrier es i = true -> (x = None -> M = var i) ->                      (* P = ⋆: n is the family F over N, and x is a term of ⋆ over X *)
    fixed (es ++ vis) hid bz N -> family_ok (es ++ vis) hid bz N F -> family_ok (es ++ vis) hid bz M G ->
    from_carrier vis hid bz es (gen (star_comma_sg flip N (var i) F x M G r) 0)
(* a map n : N → P over Γ; inside a term of ⋆ also the map of a term of ⋆ to Core(Z) *)
with fixed_map : list entry -> list entry -> option tm -> tm -> tm -> tm -> Prop :=
| fixed_map_over vis hid bz N P n : over_ctx (total entry_size (vis ++ hid)) n -> fixed_map vis hid bz N P n
| fixed_map_total vis hid bz w : bz <> None -> star_term [] hid bz w -> let k := total entry_size vis in fixed_map vis hid bz (wk k (val_total w)) (wk k (val_source w)) (wk k (val_map w))
(* the two forms of terms of ⋆ *)
with star_term : list entry -> list entry -> option tm -> value -> Prop :=
| pulled_ok vis hid bz So t N F : family_ok vis hid bz N F -> star_term vis hid bz (pulled So t N F)
| itself_ok vis hid bz N F : family_ok vis hid bz N F -> star_term vis hid bz (itself N F)
| structure_ok vis hid bz Z P m : m = match dir_of P with First => FirstOnly | Last => LastOnly end ->
    cov vis hid bz Z \/ option_map (wk (total entry_size vis)) bz = Some Z ->
    placed m [] (vis ++ hid) (Some Z) P -> over_core Z (entries P) -> star_term vis hid bz (structure Z P)
(* a family over N: over Γ, or the El of the carrier N; inside a term of ⋆ over Core(Z) also a term of ⋆ over N = Core(Z) *)
with family_ok : list entry -> list entry -> option tm -> tm -> family -> Prop :=
| family_over vis hid bz N v s G : over_ctx (total entry_size (vis ++ hid)) N -> Forall (over_ctx (total entry_size (vis ++ hid))) G -> family_ok vis hid bz N (Fam v s G)
| family_el vis hid bz i F : el_of (vis ++ hid) i = Some F -> family_ok vis hid bz (var i) F
| family_value vis hid bz w : bz <> None -> star_term [] hid bz w -> let k := total entry_size vis in family_ok vis hid bz (wk k (val_source w)) (Val (wkv k w)).

(* Δ is a first, or a last, signature over Γ, and Δ is any signature, or an initial part of one *)
Definition first_or_last (P : sg) : Prop := placed match dir_of P with First => FirstOnly | Last => LastOnly end [] [] None P.
Definition any_signature (P : sg) : Prop := all_entries AnySignature [] [] None (entries P) /\ Forall cut_entry (entries P).
(* The condition on C at (mor): C is a type over Γ, τ, h with sources over Γ and a covariant target, or w ≡ w′ for terms of ⋆ with
   sources over Γ, maybe after a map. The n components of h are not places *)
Definition dummies (n : nat) : list entry := repeat (field star []) n.
Inductive natural (P : sg) : ty -> Prop :=
| natural_maps C : let vis := dummies (sg_mor P) ++ entries P in of_maps C ->
    Forall (over_ctx (total entry_size vis)) (fst (base_type C)) -> cov vis [] None (snd (base_type C)) -> natural P C
| natural_values W W' : value_at P W -> value_at P W' -> natural P (eqT star W W')
with value_at (P : sg) : tm -> Prop :=
| value_itself w : let vis := dummies (sg_mor P) ++ entries P in star_term vis [] None w -> over_ctx (total entry_size vis) (val_source w) -> value_at P (val_total w)
| value_after w S_ f : let vis := dummies (sg_mor P) ++ entries P in star_term vis [] None w -> over_ctx (total entry_size vis) S_ ->
    value_at P (pull (val_total w) S_ (val_source w) (val_map w) f).
