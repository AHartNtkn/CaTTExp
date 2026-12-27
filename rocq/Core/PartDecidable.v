(* Typing with the coherence rule, maps of several inputs, cones of operations on a list
   and first and last structures is decidable, over any list of definitions.

   The table is the part of the kernel's one table (Core/Kernel.v) that has the rows of the
   coherence rule, of the list former and planar substitution (Core/Multimap.v), of the
   cones of Core/ConeLists.v, and of first and last structures (Core/StructuresGrpd.v). Its
   names, its conditions on patterns and its gaps are the kernel's. Not in the part yet:
   shapes, products and descent. Every list has rank 1, so the bound [cap] of
   Core/RuleDecidable.v is 1 here, and the heads of structures have the weight of
   Core/StructuresDecidable.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractTable Core.Maps Core.Definitions Core.Registry Core.Multimap Core.StructureNames Core.CheckerComplete Core.RuleDecidable Core.DefinitionsDecidable Core.ConeListsDecidable Core.MultimapDecidable Core.StructuresDecidable Core.Shared Core.Kernel.
From CaTTExp Require Core.ConeLists Core.Products.
Import ListNotations.

(* A table with more rows has more derivations. *)
Section More.
Context {K : Type} (T T' : table K) (terms : forall k ix r, term_rows K T k ix = Some r -> term_rows K T' k ix = Some r)
  (past : forall D, pasting K T D = pasting K T' D)
  (side : forall D A t u, coherence_case K T D A t u || operation_case K T D A t u = coherence_case K T' D A t u || operation_case K T' D A t u)
  (widths : width K T = width K T').
Fixpoint more_ctx G (d : ok_ctx K T G) {struct d} : ok_ctx K T' G
with more_ty G A (d : ok_ty K T G A) {struct d} : ok_ty K T' G A
with more_tm G t A (d : ok_tm K T G t A) {struct d} : ok_tm K T' G t A
with more_sub G s D (d : ok_sub K T G s D) {struct d} : ok_sub K T' G s D
with more_premise h (d : ok_premise K T h) {struct d} : ok_premise K T' h
with more_all hs (d : ok_all K T hs) {struct d} : ok_all K T' hs.
Proof.
  - destruct d; constructor; auto.
  - destruct d; [constructor|constructor; auto|constructor; auto|rewrite widths in e; constructor; auto].
  - destruct d; [now constructor|..]. + rewrite past in e. rewrite side in e2. constructor; auto. + apply terms in e. apply (ok_former K T' _ _ _ _ _ e); auto.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
Qed.
End More.

(* The part of the kernel's table *)
Section Part.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation K := (head N).
Local Notation KT := (kernel eq_name eq_sound).
Definition in_part (k : K) : bool := match k with rule _ | multimap _ | cone_list _ | structure _ => true | _ => false end.
(* The names that a definition cannot take: those of every former of the kernel *)
Definition own_name (k : K) : bool := match k with defined _ => false | _ => true end.
Definition decided_part : table K := {|
  term_rows := fun k ix => if in_part k then term_rows K KT k ix else None;
  same_name := same_name K KT; same_name_sound := same_name_sound K KT;
  pasting := pasting K KT; coherence_case := coherence_case K KT; operation_case := operation_case K KT;
  width := width K KT; width_subst := width_subst K KT; width_former := width_former K KT |}.
Definition part_bonus (k : K) : nat := match k with
  | rule (via_name true) => 1 | rule (eqv_name co) => if co then 3 else 2 | multimap (mm_psub _ _ _) => 1 | cone_list b => cl_bonus b | structure b => st_bonus b | _ => 0 end.
Definition part_weight (k : K) : Data K -> nat -> nat -> nat := match k with structure b => st_weight 1 b | _ => fun _ _ _ => 0 end.
Lemma part_unreserved k ix : own_name k = false -> term_rows K decided_part k ix = None.
Proof. now destruct k. Qed.
Lemma part_falls : forall defs b, (forall k, own_name k = true -> b k = part_bonus k) ->
  forall k ix r, term_rows K decided_part k ix = Some r -> ok_all K (with_definitions decided_part defs) (given r) -> falls_at b 1 part_weight k ix r.
Proof.
  intros defs b own k ix r found all. destruct k as [c|m|s|?|?|?|cb|?]; try discriminate found.
  - assert (calm_ : forall G A, ok_ty K (with_definitions decided_part defs) G A -> calm b 1 part_weight A).
    { apply wide_calm. intros t l. destruct t as [i|D A s|k [] s]; try (cbn in l; lia). destruct k as [| m| | | | | |]; try (cbn in l; lia).
      destruct m as [n| |a' b' c']; try (cbn in l; lia). unfold low_list, rank. rewrite own by reflexivity. apply le_n. }
    assert (via : b (rule (via_name true)) = S (b (rule (via_name false)))) by now rewrite !own.
    assert (eqv_ : 2 <= b (rule (eqv_name false)) /\ b (rule (eqv_name true)) = S (b (rule (eqv_name false)))) by (rewrite !own by reflexivity; split; [apply le_n|reflexivity]).
    exact (rule_falls rule b 1 part_weight (own (rule plain_name) eq_refl) (fun _ _ _ _ => eq_refl) via eqv_ _ _ _ (with_definitions decided_part defs) calm_ c ix r found all).
  - apply (lists_fall multimap b 1 part_weight); [intros n; now rewrite own|now rewrite own|reflexivity|intros a' b' c'; now rewrite own|exact found].
  - apply (graded_fall structure rule (same_head eq_name) multimap b 1 part_weight (own (rule plain_name) eq_refl) (own (rule (via_name false)) eq_refl)) with (T := with_definitions decided_part defs); try reflexivity; try exact found; try exact all.
    + intros n. now rewrite own.
    + intros a' b' c'. now rewrite own.
    + exact (same_head_sound eq_name eq_sound).
    + intros s'. now rewrite own.
  - apply (cones_fall multimap as_multimap rule cone_list b 1 part_weight); [intros n; now rewrite own|now rewrite own|now rewrite own|intros b'; now rewrite own|apply le_n|reflexivity..|exact found].
Qed.
Definition part_list_dec := list_dec decided_part own_name part_bonus 1 part_weight.
Definition part_dec := defined_dec decided_part part_bonus 1 part_weight.
Theorem part_lists_decided es : part_list_dec es = true <-> inhabited (ok_list decided_part own_name es).
Proof. exact (list_dec_iff decided_part own_name part_bonus 1 part_weight (same_head_refl eq_name eq_refl_) part_falls es). Qed.
Theorem part_typing_decided es : part_list_dec es = true -> let D := with_definitions decided_part (registered decided_part es) in
  forall G t A, part_dec es G t A = true <-> inhabited (ok_ctx K D G * ok_tm K D G t A).
Proof. intros all. apply part_lists_decided in all as [all]. exact (defined_dec_iff decided_part own_name part_bonus 1 part_weight (same_head_refl eq_name eq_refl_) part_falls es all). Qed.
(* What is typed over a list in the part is typed over it in the kernel's table, and a list
   checked over the part is a list checked over the kernel. *)
Lemma part_rows es k ix r : term_rows K (with_definitions decided_part (registered decided_part es)) k ix = Some r ->
  term_rows K (with_definitions KT (registered KT es)) k ix = Some r.
Proof.
  rewrite <- !stated_rows. cbn [term_rows with_definitions]. change (stated decided_part es) with (stated KT es).
  destruct (stated KT es k); [auto|]. cbn [term_rows decided_part]. destruct (in_part k); [auto|discriminate].
Qed.
Definition part_ctx es := more_ctx (with_definitions decided_part (registered decided_part es)) (with_definitions KT (registered KT es)) (part_rows es) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl.
Definition part_tm es := more_tm (with_definitions decided_part (registered decided_part es)) (with_definitions KT (registered KT es)) (part_rows es) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl.
Theorem part_list es : ok_list decided_part own_name es -> ok_list KT own_name es.
Proof.
  induction 1 as [|n d es all IH free body f1 f2 arity_ typed]; [constructor|].
  constructor; [exact IH|exact free|exact body|exact f1|exact f2|exact (part_ctx es _ arity_)|exact (part_tm es _ _ _ typed)].
Qed.
End Part.

(* Runs with computed fuel. For m, m' : (X, Y ▸ T) and p : m → m' in the middle gap, refl_p is
   typed at p ≡ p, and not when the gap of p is another one. *)
Definition no_names (a b : Empty_set) : bool := true.
Lemma no_names_sound a b : no_names a b = true -> a = b. Proof. destruct a. Qed.
Section Runs.
Local Notation K := (head Empty_set).
Let H : Ty K := mm_hom multimap [0; 1] 2.
Let B g : Ty K := arrg H (var 3) (var 4) g.
Let G g : Ctx K := extend (extend (extend (stars 3) H) H) (B g).
Let run g g' : bool := part_dec no_names no_names_sound [] (G g) (refl_ rule (B g) (var 5)) (eqv (B g') (var 5) (var 5)).
Example middle_gap : (map (fun g => run g g) [0; 1; 2; 3], run 2 0) = ([true; true; true; false], false).
Proof. vm_compute. reflexivity. Qed.
(* The residual A/B := ∀(e : (W, B ▸ A)) over A, B : ⋆, with its evaluation (A/B, B ▸ A) and the
   cell of its lift at one input. The evaluation has no type with the inputs exchanged, and a
   source with the carrier twice is refused. *)
Let two : Ctx K := extend (extend empty star) star.
Let src (ts : list (Tm K)) : Ctx K := extend (extend two star) (arr star (ConeLists.lst multimap ts) (var 0)).
Let E := src [var 2; var 1].
Let at_ b s : Tm K := former (cone_list b) (d_ctx E [] d_nil) s.
Let form := at_ (ConeLists.cl_form 2) (ids 2).
Let ev := at_ (ConeLists.cl_gen 2 0) (ids 2).
Let dec := part_dec no_names no_names_sound [].
Let ev_ty ts : Ty K := arr star (ConeLists.lst multimap ts) (var 0).
Let cell_ty : Ty K := eqv (ev_ty [var 2; var 1]) (ConeLists.after multimap rule 1 [var 2] [] [var 1] form (var 0) (at_ (ConeLists.cl_lift 2 1) (ids 4)) ev) (var 3).
Example residual : (dec two form star, dec two ev (ev_ty [form; var 1]), dec E (at_ (ConeLists.cl_cell 2 1 0) (ids 4)) cell_ty) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example residual_refused : (dec two ev (ev_ty [var 1; form]), dec two (former (cone_list (ConeLists.cl_form 2)) (d_ctx (src [var 2; var 2]) [] d_nil) (ids 2)) star) = (false, false).
Proof. vm_compute. reflexivity. Qed.
End Runs.
(* Definitions over the part: planar substitution of a map with two inputs into one with one
   input, under a name, and a second name that uses it. The second is refused alone, and
   so is the name of a former of the kernel that is not in the part. *)
Section Listed_runs.
Local Notation K := (head nat).
Let sound a b : Nat.eqb a b = true -> a = b := proj1 (Nat.eqb_eq a b).
Let graft (body : Tm K) : definition := {| def_arity := psub_arity multimap 0 1 0; def_result := psub_result multimap 0 1 0; def_body := body |}.
Let first := graft (former (multimap (mm_psub 0 1 0)) d_nil (ids 6)).
Let second := graft (former (defined 0) d_nil (ids 6)).
Example named_graft : map (part_list_dec Nat.eqb sound) [[(defined 1, second); (defined 0, first)]; [(defined 1, second)]; [(product (Products.pr_eqv 1), first)]] = [true; false; false].
Proof. vm_compute. reflexivity. Qed.
End Listed_runs.
(* Structures: ℕ as the first structure over a parameter P (Core/StructuresExamples.v). Its
   carrier, zero : P → ℕ, the lift, and the cell of the lift at the successor at the type of
   its row. Refused: zero with its ends exchanged, and the cell at the type of the lift. *)
From CaTTExp Require Import Core.StructuresExamples.
Section Structure_runs.
Let dec := part_dec no_names no_names_sound [].
Example natural_numbers : (dec P1 U star, dec P1 zero (arr star (var 0) U), dec Enat lift (arr star U (var 1))) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example zero_refused : dec P1 zero (arr star U (var 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Let at_succ := hd s_lift_cell true 1 3 Enat (ids 4).
Example lift_at_succ : option_map (fun A => (dec Enat at_succ A, dec Enat at_succ (arr star U (var 1)))) (candidate _ T Enat at_succ) = Some (true, false).
Proof. vm_compute. reflexivity. Qed.
End Structure_runs.
