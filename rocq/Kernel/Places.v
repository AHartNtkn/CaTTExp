(* First and last signatures, covariant expressions, and terms of ⋆ (spec/kernel-summary.md §§6, 8), as relations.

   An expression in a signature stands under the entries of that signature and of those around it. They are given in
   three lists, the innermost first: [es] the entries of the signature that is being read, [vis] those of the signatures around it
   whose carriers may stand in open places, and [hid] those around a term of ⋆, which only its families may use. "Over Γ"
   means that no variable of the three lists occurs. *)
From CaTTExp.Kernel Require Export Structures Core.

Inductive mode := FirstOnly | LastOnly | AnySignature.       (* the third line of the table is asked of a first and of a last entry *)
Definition mode_of (P : sg) : mode := match dir_of P with First => FirstOnly | Last => LastOnly end.
Definition is_place (es : list entry) (i : nat) : Prop := comp_index es i <> None.        (* a carrier, or the total object of El *)
Definition over_ctx (k : nat) (t : tm) : Prop := exists t', wk k t' = t.
Definition value_over_ctx (k : nat) (w : value) : Prop := exists w', wk_value k w' = w.
(* The value of a declaration d is given over the entries before d. In "d over w" the term w stands after d, so it must not use
   the last entries, from d on. If it could, "z over z ; El" would say nothing about z, and there would be no first structure *)
Definition from_declaration (es : list entry) : nat := S (snd (declared es)).
(* Only (mor) may use the first part of an entry by itself, at the end of a signature. *)
Definition full_entry (e : entry) : Prop := match e with
  | over_value_first _ _ | over_cell_first _ _ | star_cell_first _ _ _ _ => False
  | _ => True end.
(* an operation or cell into a carrier over a base is followed by its cell o *)
Definition closed (es : list entry) : Prop := match es with
  | field A _ :: es => proj_of es (target_of A) = None /\ el_of es (target_of A) = None
  | over _ :: field A _ :: es => el_of es (target_of A) = None | _ => True end.
(* the record of a source S: it is typed over the first m entries, or over Γ *)
Definition recorded (es : list entry) (S_ : tm) (r : option nat) : Prop := match r with
  | None => over_ctx (total entry_size es) S_
  | Some m => m <= length es /\ over_ctx (total entry_size (firstn (length es - m) es)) S_ end.
Fixpoint base_type (A : ty) : list tm * tm := match A with maps Xs Z => (Xs, Z) | cell _ _ A _ _ => base_type A | star => ([], var 0) end.
Fixpoint of_maps (A : ty) : Prop := match A with maps _ _ => True | cell _ _ A _ _ => of_maps A | star => False end.
(* over ⋆ a cell → goes between maps, and a cell ≡ between maps, arrows or cells ≡ *)
Fixpoint star_type (A : ty) : Prop := match A with star => False | maps _ _ => True
  | cell To _ A _ _ => match A with maps _ _ => True | _ => False end | cell Eq _ A _ _ => star_type A end.

(* N ↓ X and X ↓ N over ⋆, for a family F over N and the term x ; G of ⋆ over X, or G if x is None *)
Definition star_comma_sg (flip : bool) (N X : tm) (F : family) (x : option tm) (M : tm) (G : family) (r : option nat) : sg :=
  let an a := pulled (var 2) a (wk 3 N) (wk_fam 3 F) in
  let bx b := pulled (var 2) (match x with Some x => thenm (var 2) (wk 3 X) (wk 3 M) b (wk 3 x) | None => b end) (wk 3 M) (wk_fam 3 G) in
  Sg Last (if flip then [star_cell To (bx (var 1)) (an (var 0)) r []; field (maps [var 1] (wk 2 N)) [Some 1]; field (maps [var 0] (wk 1 X)) [Some 1]; carrier]
           else [star_cell To (an (var 1)) (bx (var 0)) r []; field (maps [var 1] (wk 2 X)) [Some 1]; field (maps [var 0] (wk 1 N)) [Some 1]; carrier]).
(* the second entry of Ψ, for the term U(Ψ) of ⋆ over Core(Z), is a map to Core(Z) *)
Definition over_core (Z : tm) (es : list entry) : Prop := match rev es with
  | carrier :: field A _ :: _ => A = maps [var 0] (wk 1 (core Z)) | carrier :: proj B :: _ => B = wk 1 (core Z) | _ => False end.

(* ** Signatures over Core(Z) (§8). In a term U(Ψ) every carrier has its map to Core(Z), every source is a fibre product over
   Core(Z), with its projection, and every map lies over Core(Z): it is followed by the cell that says so, unless it goes to an
   object over Γ. So a morphism, which changes Z, changes U(Ψ) by pullback along Core(Z).
   In the relations below, [lies_over hid Z vis S q] says that the source S has the projection q. Here Z is given over [hid], and S and q over [vis] too *)
Definition core_at (vis : list entry) (Z : tm) : tm := wk (total entry_size vis) (core Z).
Definition fixed_in (vis hid : list entry) (t : tm) : Prop := over_ctx (total entry_size (vis ++ hid)) t.
(* ⟦Dᵏ⟧, with ⟦D¹⟧ = I *)
Definition disk (k : nat) : tm := let A := fix A j := match j with 0 => maps [] (var 0) | S j => cell To 0 (A j) (var (2 * j + 1)) (var (2 * j + 2)) end in
  gen (sig First 0 (carrier :: flat_map (fun j => [op_ (A j); op_ (A j)]) (seq 0 k) ++ [op_ (A k)]) []) 0.
(* S ⊗ ⟦Dᵏ⟧, or ⟦Dᵏ⟧ ⊗ S if [flip], and its projection *)
Definition with_disk (flip : bool) (S_ : tm) (k : nat) : tm := if flip then tensor (disk k) S_ else tensor S_ (disk k).
Definition on_disk (flip : bool) (S_ : tm) (k : nat) : list tm := if flip then [disk k; S_] else [S_; disk k].                       (* the two as a list *)
Definition list_proj (flip : bool) (S_ : tm) (k : nat) (C q : tm) : tm :=
  term (postc (map_cel (on_disk flip S_ k) S_ (if flip then proj2 (disk k) S_ else proj1 S_ (disk k))) C q).
Definition disk_proj (flip : bool) (S_ : tm) (k : nat) (C q : tm) : tm :=
  lft (if flip then tensor_sg (disk k) S_ else tensor_sg S_ (disk k)) [list_proj flip S_ k C q; C] 0.
(* c ▹ q′ for the map or cell c last declared, of type A into T, and q′ : T → C *)
Definition followed (A : ty) (C q' : tm) : cel := postc (Cel (view (wk_ty 1 A)) (var 0)) (wk 1 C) (wk 1 q').
(* w itself, given together with a cell o : f ≡ q, where f : S → C is the map in which the boundary of w starts *)
Definition based (H : hom) (w q o : tm) : tm := let G := generic 0 H in let n := shape_size H in let B := base_ty (base_of G) in
  gencoh (generic_ctx 0 H ++ [ty_of G; B; eqT B (var (S (length (inputs H)))) (var (S n))]) (ty_of G) (shape_args H ++ [w; q; o]).
(* A map S → T is declared over the projection q of S. A cell r : u → v between such maps is declared over any cell w between
   u ; q′ and v ; q′ that is given over the entries before r, together with such a cell o : u ; q′ ≡ q. So its boundary compares u with the projection and with no other map.
   This is a cell of the objects over Core(Z) between u, with o, and
   v, with the cell that o, r and w give. Without o, a point c : ⊤ → Core(Z) from outside would give (W; p : W → Core(Z); p ≡ ! ; c),
   which pullback does not preserve *)
Definition right_base (A : ty) (C q' q w : tm) : Prop := match A with
  | maps _ _ => w = wk 1 q | _ => exists w' o, w = based (hom_of (followed A C q')) (wk 1 w') (wk 1 q) (wk 1 o) end.
(* ** The places *)
(* No entry ends in an El total object of its own signature. Nested signatures can target it. *)
Definition not_total (es : list entry) (Z : tm) : Prop := match Z with var i => is_place es i -> carrier_at es i | _ => True end.
Inductive cov : list entry -> list entry -> option tm -> tm -> Prop :=
| cov_fixed vis hid bz t : fixed vis hid bz t -> cov vis hid bz t                                 (* K *)
| cov_carrier vis hid bz i : is_place vis i -> cov vis hid bz (var i)                          (* X *)
| cov_form vis hid bz b P i m : carrier_at (entries P) (sg_size P - 1 - i) -> i < sg_size P ->
    m = match dir_of P with First => FirstOnly | Last => LastOnly end -> b = bz \/ bz = None -> placed m vis hid b P -> cov vis hid bz (gen P i)     (* μΔ′, ∀Δ′ *)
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
| ok_el m vis hid bz es v s : m <> LastOnly -> match es with carrier :: _ => True | proj _ :: _ => bz <> None | _ => False end ->      (* one base, and in a signature over Core(Z) also ⋆ *) entry_ok m vis hid bz es (el v s)
| ok_field m vis hid bz es A r : closed es -> of_maps A -> Forall2 (recorded es) (fst (base_type A)) r ->
    between m vis hid bz es (fst (base_type A)) (snd (base_type A)) ->
    (el_of es (target_of A) <> None -> star_type A /\ length (fst (base_type A)) = 1) -> entry_ok m vis hid bz es (field A r)
| ok_over m vis hid bz es A r w : m <> LastOnly -> proj_of es (target_of A) <> None -> over_ctx 1 w -> entry_ok m vis hid bz (field A r :: es) (over w)
| ok_over_value m vis hid bz es w r X v s G : m <> LastOnly -> value_over_ctx (from_declaration es) w -> match es with field A _ :: es => proj_of es (target_of A) = None | _ => True end -> (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\ el_of es X = Some (Fam v s G)) ->
    star_term (es ++ vis) hid bz w -> value_sign w = None \/ value_sign w = Some (v, s) -> recorded es (val_total w) r -> entry_ok m vis hid bz es (over_value w r)
| ok_over_cell m vis hid bz es w c i r k g A t u v s G : m <> LastOnly -> Forall (over_ctx (from_declaration es)) (w :: c :: i) -> match es with field A _ :: es => proj_of es (target_of A) = None | _ => True end -> fst (fst (declared es)) = cell k g A t u -> el_of es (target_of A) = Some (Fam v s G) -> g = gap_at s ->
    length i = match k, A with Eq, maps _ _ => 2 | _, _ => 0 end ->
    Forall (fun S_ => recorded es S_ r) (inputs (view (pT (cell_transport es)))) -> entry_ok m vis hid bz es (over_cell w c i r)
| ok_star_cell m vis hid bz es k F G r bs : m <> FirstOnly -> closed es -> star_term (es ++ vis) hid bz F -> star_term (es ++ vis) hid bz G -> val_source F = val_source G ->
    match value_sign F, value_sign G with Some a, Some b => a = b | _, _ => True end ->
    (m = LastOnly -> from_carrier vis hid bz es (val_source F)) -> (m <> LastOnly -> cov (es ++ vis) hid bz (val_source F)) ->
    cov (es ++ vis) [] bz (val_total (snd (star_ends F G))) ->
    (bs <> [] -> k = Eq /\ Nat.Even (length bs)) -> recorded es (val_total (fst (star_ends F G))) r -> entry_ok m vis hid bz es (star_cell k F G r bs)
| ok_over_value_first vis hid bz es w r X v s G : value_over_ctx (from_declaration es) w ->
    match es with field A _ :: es => proj_of es (target_of A) = None | _ => True end ->
    (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\ el_of es X = Some (Fam v s G)) ->
    star_term (es ++ vis) hid bz w -> value_sign w = None \/ value_sign w = Some (v, s) ->
    recorded es (val_total w) r -> entry_ok AnySignature vis hid bz es (over_value_first w r)
| ok_over_cell_first vis hid bz es w r k g A t u v s G : over_ctx (from_declaration es) w ->
    match es with field A _ :: es => proj_of es (target_of A) = None | _ => True end ->
    fst (fst (declared es)) = cell k g A t u -> el_of es (target_of A) = Some (Fam v s G) -> g = gap_at s ->
    Forall (fun S_ => recorded es S_ r) (inputs (view (pT (cell_transport es)))) ->
    entry_ok AnySignature vis hid bz es (over_cell_first w r)
| ok_star_cell_first vis hid bz es F G r bs :
    closed es -> star_term (es ++ vis) hid bz F -> star_term (es ++ vis) hid bz G ->
    val_source F = val_source G ->
    match value_sign F, value_sign G with Some a, Some b => a = b | _, _ => True end ->
    cov (es ++ vis) hid bz (val_source F) -> cov (es ++ vis) [] bz (val_total (snd (star_ends F G))) ->
    recorded es (val_total (fst (star_ends F G))) r ->
    entry_ok AnySignature vis hid bz es (star_cell_first F G r bs)
(* the three lines of the table: the sources and the target of an entry *)
with between : mode -> list entry -> list entry -> option tm -> list entry -> list tm -> tm -> Prop :=
| between_any m vis hid bz es Xs Z : m = AnySignature -> Forall (cov (es ++ vis) hid bz) Xs -> cov (es ++ vis) hid bz Z -> not_total es Z -> between m vis hid bz es Xs Z
| between_first m vis hid bz es Xs i : m = FirstOnly -> Forall (cov (es ++ vis) hid bz) Xs -> carrier_at es i -> between m vis hid bz es Xs (var i)
| between_last m vis hid bz es Ks X Ks' Z : m = LastOnly -> Forall (fixed (es ++ vis) hid bz) Ks -> from_carrier vis hid bz es X -> Forall (fixed (es ++ vis) hid bz) Ks' ->
    cov (es ++ vis) hid bz Z -> not_total es Z -> between m vis hid bz es (Ks ++ X :: Ks') Z
(* a carrier X of this signature, or X.N: N ↓ X or X ↓ N, with its arrow in either gap *)
with from_carrier : list entry -> list entry -> option tm -> list entry -> tm -> Prop :=
| from_X vis hid bz es i : carrier_at es i -> from_carrier vis hid bz es (var i)
| from_XN vis hid bz es i N P n x (flip : bool) g : carrier_at es i -> g <= 1 -> fixed (es ++ vis) hid bz N -> fixed (es ++ vis) hid bz P ->
    fixed_map (es ++ vis) hid bz N P n -> from_carrier vis hid bz es (gen (comma_ob_sg flip g N (var i) P n x) 0)
| from_XN_star vis hid bz es i N F x M G (flip : bool) r : carrier_at es i -> (x = None -> M = var i) ->                      (* P = ⋆: n is the family F over N, and x is a term of ⋆ over X *)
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
    placed m [] (vis ++ hid) (Some Z) P -> over_core Z (entries P) -> sliced (vis ++ hid) Z [] (entries P) -> star_term vis hid bz (structure Z P)
(* a family over N: over Γ, or the El of the carrier N; inside a term of ⋆ over Core(Z) also a term of ⋆ over N = Core(Z) *)
with family_ok : list entry -> list entry -> option tm -> tm -> family -> Prop :=
| family_over vis hid bz N v s G : over_ctx (total entry_size (vis ++ hid)) N -> Forall (over_ctx (total entry_size (vis ++ hid))) G -> length G = fib_size -> family_ok vis hid bz N (Fam v s G)
| family_el vis hid bz i F : el_of (vis ++ hid) i = Some F -> family_ok vis hid bz (var i) F
| family_value vis hid bz w : bz <> None -> star_term [] hid bz w -> let k := total entry_size vis in family_ok vis hid bz (wk k (val_source w)) (Val (wkv k w))
(* sources and entries over Core(Z), as said above *)
with lies_over : list entry -> tm -> list entry -> tm -> tm -> Prop :=
| lies_core hid Z vis : lies_over hid Z vis (core_at vis Z) (id_ob (core_at vis Z))
| lies_fixed hid Z vis S_ q : over_ctx (total entry_size hid) (core Z) ->
    fixed_in vis hid S_ -> fixed_in vis hid q -> lies_over hid Z vis S_ q
| lies_carrier hid Z vis i A : carrier_at vis (S i) -> nth_error (sg_ctx vis) i = Some A -> wk_ty (S i) A = maps [var (S i)] (core_at vis Z) -> lies_over hid Z vis (var (S i)) (var i)
| lies_el hid Z vis i F q : el_of vis i = Some F -> lies_over hid Z vis (var i) q -> lies_over hid Z vis (fam_total F) (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) q)
| lies_value hid Z vis E p : slice_value_origin hid Z (core Z) E p ->
    let k := total entry_size vis in lies_over hid Z vis (wk k E) (wk k p)
| lies_disk hid Z vis flip S_ k q : lies_over hid Z vis S_ q -> lies_over hid Z vis (with_disk flip S_ k) (disk_proj flip S_ k (core_at vis Z) q)
| lies_structure hid Z vis P : over_core (wk (total entry_size vis) Z) (entries P) ->
    placed (mode_of P) vis hid (Some Z) P -> sliced hid Z vis (entries P) -> lies_over hid Z vis (gen P 0) (gen P 1)
(* K ↓_P X with N, P and N → P over Γ, and the fibre product with a term of ⋆ *)
| lies_comma hid Z vis flip g N X P n x q : lies_over hid Z vis X q ->
    (fixed_in vis hid N /\ fixed_in vis hid P /\ fixed_in vis hid n) \/ (P = core_at vis Z /\ x = q /\ lies_over hid Z vis N n) ->
    let S_ := comma_ob_sg flip g N X P n x in lies_over hid Z vis (gen S_ 0) (thenm (gen S_ 0) X (core_at vis Z) (gen S_ (comma_leg flip)) q)
| lies_star_comma hid Z vis flip N X F x M G r q : lies_over hid Z vis X q -> fixed_in vis hid N ->
    let S_ := star_comma_sg flip N X F x M G r in lies_over hid Z vis (gen S_ 0) (thenm (gen S_ 0) X (core_at vis Z) (gen S_ (comma_leg flip)) q)
(* the list of sources of an entry, with its projection: one source, maybe with a disk after it or before it *)
with list_over : list entry -> tm -> list entry -> list tm -> tm -> Prop :=
| over_one hid Z vis S_ q : lies_over hid Z vis S_ q -> list_over hid Z vis [S_] q
| over_disk hid Z vis flip S_ k q : lies_over hid Z vis S_ q -> list_over hid Z vis (on_disk flip S_ k) (list_proj flip S_ k (core_at vis Z) q)
(* the entries of Ψ, under the entries vis around it *)
with sliced : list entry -> tm -> list entry -> list entry -> Prop :=
| sliced_nil hid Z vis : sliced hid Z vis []
| sliced_carrier hid Z vis es p : sliced hid Z vis es -> let C := core_at (carrier :: es ++ vis) Z in p = proj C \/ (exists r, p = field (maps [var 0] C) r) ->
    sliced hid Z vis (p :: carrier :: es)
| sliced_star hid Z vis es e : match e with el _ _ | over_value _ _ | over_cell _ _ _ _ => True | _ => False end -> sliced hid Z vis es -> sliced hid Z vis (e :: es)
| sliced_first hid Z vis es A r Xs i q q' w : sliced hid Z vis es -> base_type A = (Xs, var i) -> carrier_at es i -> list_over hid Z (es ++ vis) Xs q -> lies_over hid Z (es ++ vis) (var i) q' ->
    right_base A (core_at (es ++ vis) Z) q' q w -> sliced hid Z vis (over w :: field A r :: es)
| sliced_fixed hid Z vis es A r Xs T q : sliced hid Z vis es -> base_type A = (Xs, T) -> fixed_in (es ++ vis) hid T -> list_over hid Z (es ++ vis) Xs q ->
    sliced hid Z vis (field A r :: es)
| sliced_last hid Z vis es A r r' Xs T q q' w : sliced hid Z vis es -> base_type A = (Xs, T) -> list_over hid Z (es ++ vis) Xs q -> lies_over hid Z (es ++ vis) T q' ->
    let C := core_at (es ++ vis) Z in right_base A C q' q w -> let c := followed A C q' in sliced hid Z vis (field (eqT (ty_of (hom_of c)) (term c) w) r' :: field A r :: es)
| sliced_cone hid Z vis es k F G r bs q : sliced hid Z vis es -> star_term (es ++ vis) hid (Some Z) F ->
    lies_over hid Z (es ++ vis) (val_source F) q -> sliced hid Z vis (star_cell k F G r bs :: es)
(* The hidden data a displayed projection uses. An ambient family contributes
   its total object and map to a pullback, with no auxiliary lifts. *)
with slice_value_origin : list entry -> tm -> tm -> tm -> tm -> Prop :=
| slice_origin_el hid Z i F : el_of hid i = Some F ->
    slice_value_origin hid Z (var i) (fam_total F) (fam_map F)
| slice_origin_structure hid Z B P : star_term [] hid (Some Z) (structure B P) ->
    slice_value_origin hid Z (val_source (structure B P)) (gen P 0) (gen P 1)
| slice_origin_pull hid Z S_ t N E p :
    (slice_value_origin hid Z N E p \/
      (over_ctx (total entry_size hid) N /\ over_ctx (total entry_size hid) E /\ over_ctx (total entry_size hid) p)) ->
    slice_value_origin hid Z S_ (pull E S_ N p t) (gen (pull_sg E S_ N p t) 2).


(* Δ is a first, or a last, signature over Γ, and Δ is any signature *)
Inductive first_or_last (P : sg) : Prop :=
| ordinary_signature : placed (mode_of P) [] [] None P -> first_or_last P
| core_slice_signature Z :
    placed (mode_of P) [] [] (Some Z) P ->
    over_core Z (entries P) -> sliced [] Z [] (entries P) -> first_or_last P.

Lemma first_or_last_entries P :
  first_or_last P -> exists bz, all_entries (mode_of P) [] [] bz (entries P).
Proof.
  intros [ordinary|Z placed_slice _ _].
  - exists None. now inversion ordinary.
  - exists (Some Z). now inversion placed_slice.
Qed.
Definition any_signature (P : sg) : Prop :=
  (all_entries AnySignature [] [] None (entries P) \/
   exists Z, all_entries AnySignature [] [] (Some Z) (entries P) /\ over_core Z (entries P)) /\
  match entries P with [] => True | _ :: es => Forall full_entry es end.

Lemma any_signature_entries P :
  any_signature P -> exists bz, all_entries AnySignature [] [] bz (entries P).
Proof.
  intros [[ordinary | [Z [slice _]]] _].
  - now exists None.
  - now exists (Some Z).
Qed.

(* ** The families in a signature. A family is given by all the data of Fib(N), of which the total object and the map stand in
   the types of the entries. The rules ask that all of it is well typed, so that no other map passes for a fibration *)
Record fibration := Fibration { base : tm; variance : sign; its_side : side; data : list tm }.
Fixpoint value_families (w : value) : list fibration := match w with pulled _ _ N F | itself N F => family_data N F | structure _ _ => [] end   (* its rule is (form) at Ψ *)
with family_data (N : tm) (F : family) : list fibration := match F with Fam v s G => [Fibration N v s G] | Val w => value_families w end.
Definition entry_families (e : entry) : list fibration := match e with
  | over_value w _ | over_value_first w _ => value_families w
  | star_cell _ F G _ _ | star_cell_first F G _ _ => value_families F ++ value_families G
  | _ => [] end.

(* The condition on C at (mor). C is a type over Γ, τ, h. The n components of h are not places.
   1. C is a type of multimaps, or of cells between them, with sources over Γ and a covariant target.
   2. C is w ≡ w′ for terms of ⋆, maybe after a map, with the same source S over Γ, or a type of cells ≡ over it.
   3. C is the type of maps W → S from a total object to its source over Γ, or a type of cells ≡ over those maps.
   The comparison cases use the displayed values below. *)
Definition dummies (n : nat) : list entry := repeat (field star []) n.
Fixpoint only_eq (A : ty) : Prop := match A with maps _ _ => True | cell Eq _ A _ _ => only_eq A | _ => False end.
(* W and W′ for the type W ≡ W′ and for every type of cells ≡ over it *)
Fixpoint equality_of (A : ty) : option (tm * tm) := match A with cell Eq _ star W W' => Some (W, W') | cell Eq _ A _ _ => equality_of A | _ => None end.
Definition same_sign (a b : option (sign * side)) : Prop := match a, b with Some a, Some b => a = b | _, _ => True end.
(* The annotation is read from the contraction. The tensor of the displayed
   sources is the common base and the source of each additional pullback. *)
Inductive natural_data :=
| no_families
| displayed_families (sources : list tm) (d : option (sign * side)) (F G : motive_value).

Fixpoint motive_source (sources : list tm) : tm :=
  match sources with
  | [] => top
  | S_ :: rest => match rest with [] => S_ | _ :: _ => tensor S_ (motive_source rest) end
  end.

Definition motive_data (M : contraction_motive) : natural_data :=
  match M with
  | ordinary_motive _ => no_families
  | family_motive _ _ sources d F G => displayed_families sources d F G
  end.

Definition motive_value_term (F : motive_value) : value :=
  match F with motive_direct w | motive_after w _ => w end.

Definition motive_total (S_ : tm) (F : motive_value) : tm :=
  match F with
  | motive_direct w => val_total w
  | motive_after w f => pull (val_total w) S_ (val_source w) (val_map w) f
  end.

Definition motive_value_ok (vis : list entry) (S_ : tm) (F : motive_value) : Prop :=
  star_term vis [] None (motive_value_term F) /\
  match F with motive_direct w => val_source w = S_ | motive_after _ _ => True end.

Definition natural_families (D : natural_data) : list fibration :=
  match D with
  | no_families => []
  | displayed_families _ _ F G =>
      value_families (motive_value_term F) ++ value_families (motive_value_term G)
  end.

Definition family_motive_type (S_ W W' : tm) (C : ty) : Prop :=
  equality_of C = Some (W, W') \/
  (only_eq C /\ (base_type C = ([W], S_) \/ base_type C = ([W'], S_))).

Inductive displayed_natural (P : sg) (C : ty) : natural_data -> Prop :=
| displayed_maps :
    let vis := dummies (sg_mor P) ++ entries P in
    of_maps C -> Forall (over_ctx (total entry_size vis)) (fst (base_type C)) ->
    cov vis [] None (snd (base_type C)) -> displayed_natural P C no_families
| displayed_values sources d F G :
    let vis := dummies (sg_mor P) ++ entries P in
    let g := value_sign (motive_value_term F) in
    let h := value_sign (motive_value_term G) in
    let S_ := motive_source sources in
    Forall (over_ctx (total entry_size vis)) sources -> motive_value_ok vis S_ F -> motive_value_ok vis S_ G ->
    same_sign g h -> same_sign d g -> same_sign d h ->
    family_motive_type S_ (motive_total S_ F) (motive_total S_ G) C ->
    displayed_natural P C (displayed_families sources d F G).
