(* Typing with the coherence rule in planar contexts and with maps of several inputs is
   decidable, over any list of definitions, and so are cones of operations on a list.

   The table is the part of the kernel's one table (Core/Kernel.v) that has the rows of the
   coherence rule, of the list former and planar substitution (Core/Multimap.v), and of the
   cones of Core/ConeLists.v. Its names, its conditions on patterns and its gaps are the
   kernel's. A cell in a middle gap of a map has a list as its source, and refl of such a
   cell keeps that list in its index. Every list has rank 1, so the bound [cap] of
   Core/RuleDecidable.v is 1 here. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractTable Core.Maps Core.Definitions Core.Registry Core.Multimap Core.CheckerComplete Core.RuleDecidable Core.DefinitionsDecidable Core.ConeListsDecidable Core.Shared Core.Kernel.
From CaTTExp Require Core.ConeLists Core.Products.
Import ListNotations.

(* Typed types are calm when a source with two inputs or more has rank at most cap. *)
Section Wide.
Context {K : Type} (T : table K) (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Hypothesis wide : forall t, 2 <= width K T t -> low_list bonus cap weight t.
Lemma wide_calm_at G A : ok_ty K T G A -> calm bonus cap weight A /\ (forall g, gap_ok (width K T) A (S (S g)) = true -> Forall (low_list bonus cap weight) (mid_srcs_at true A)).
Proof.
  revert G. induction A as [|B IH t u g'|B IH t u]; intros G d.
  - split; [constructor|intros; constructor].
  - assert (dB : ok_ty K T G B) by (inversion d; assumption).
    assert (gB : forall g0, g' = S (S g0) -> gap_ok (width K T) B g' = true) by (intros g0 ->; inversion d; assumption).
    destruct (IH G dB) as [l0 l1]. split.
    + unfold calm. cbn [mid_srcs_at]. destruct g' as [|[|g0]]; [exact l0|exact l0|]. exact (l1 g0 (gB g0 eq_refl)).
    + intros g e. destruct B as [|B0 t0 u0 g0|B0 t0 u0].
      * cbn [gap_ok] in e. apply Nat.leb_le in e. cbn [mid_srcs_at]. constructor; [apply wide; lia|constructor].
      * cbn [gap_ok] in e. apply Nat.eqb_eq in e. subst g'. cbn [mid_srcs_at]. exact (l1 g (gB g eq_refl)).
      * cbn [gap_ok] in e. apply Nat.eqb_eq in e. subst g'. cbn [mid_srcs_at]. exact (l1 g (gB g eq_refl)).
  - assert (dB : ok_ty K T G B) by (inversion d; assumption). destruct (IH G dB) as [l0 l1]. split; [exact l0|]. intros g e. discriminate.
Qed.
Definition wide_calm G A (d : ok_ty K T G A) : calm bonus cap weight A := proj1 (wide_calm_at G A d).
End Wide.

(* The rows of the list former fall. The arity and the result of planar substitution hold
   lists, so its bonus is one more. *)
Section Rows.
Context {K : Type} (mm : mm_name -> K) (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Hypothesis flat : forall n, bonus (mm (mm_list n)) = 0.
Hypothesis flat_nil : bonus (mm mm_nil) = 0.
Hypothesis none : forall m ix a b, weight (mm m) ix a b = 0.
Hypothesis over_lists : forall a b c, 1 <= bonus (mm (mm_psub a b c)).
Lemma h_sub_rev vs : h_sub bonus cap weight (sub_rev (K := K) vs) = 0.
Proof. induction vs as [|v vs IH]; simpl; [reflexivity|]. now rewrite IH. Qed.
Lemma h_stars_ n : h_ctx bonus cap weight (stars (K := K) n) = 0.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. now rewrite IH. Qed.
Lemma h_objlist vs : h_tm bonus cap weight (objlist mm vs) <= 1.
Proof.
  unfold objlist. destruct vs as [|v [|w vs]]; simpl; rewrite ?flat, ?flat_nil, ?none; [lia|lia|].
  unfold sub_of. rewrite h_sub_rev. lia.
Qed.
Lemma h_hom vs z : h_ty bonus cap weight (mm_hom mm vs z) <= 1.
Proof. pose proof (h_objlist vs) as l. unfold mm_hom. change (Nat.max 0 (Nat.max (h_tm bonus cap weight (objlist mm vs)) 0) <= 1). lia. Qed.
Theorem lists_fall m ix r : mm_rows mm m ix = Some r -> falls_at bonus cap weight (mm m) ix r.
Proof.
  destruct (high_is bonus cap weight) as (h1 & _ & h3 & _). unfold falls_at. rewrite h1, h3. unfold rank.
  destruct m as [n| |a b c], ix; try discriminate; intros [= <-]; cbn [arity result premises h_data size].
  - pose proof (h_stars_ (S (S n))) as z. simpl in z |- *. repeat split; [lia|lia|constructor].
  - cbn. repeat split; [lia|lia|constructor].
  - pose proof (over_lists a b c) as l0. pose proof (h_stars_ (psub_objects a b c)) as l1.
    pose proof (h_hom (psub_L1 a ++ [a] ++ psub_L2 a c) (psub_Z a b c)) as l2. pose proof (h_hom (psub_Phi a b c) a) as l3.
    split; [|split; [|constructor]].
    + change (Nat.max (Nat.max (h_ctx bonus cap weight (stars (psub_objects a b c))) (h_ty bonus cap weight (psub_f_ty mm a b c))) (h_ty bonus cap weight (psub_g_ty mm a b c)) < bonus (mm (mm_psub a b c)) + S (weight (mm (mm_psub a b c)) d_nil 0 0)).
      unfold psub_f_ty, psub_g_ty. lia.
    + eapply Nat.le_lt_trans; [apply h_hom|]. cbn. lia.
Qed.
End Rows.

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
Definition in_part (k : K) : bool := match k with rule _ | multimap _ | cone_list _ => true | _ => false end.
(* The names that a definition cannot take: those of every former of the kernel *)
Definition own_name (k : K) : bool := match k with defined _ => false | _ => true end.
Definition planar_part : table K := {|
  term_rows := fun k ix => if in_part k then term_rows K KT k ix else None;
  same_name := same_name K KT; same_name_sound := same_name_sound K KT;
  pasting := pasting K KT; coherence_case := coherence_case K KT; operation_case := operation_case K KT;
  width := width K KT; width_subst := width_subst K KT; width_former := width_former K KT |}.
Definition part_bonus (k : K) : nat := match k with
  | rule (via_name true) => 1 | rule (eqv_name co) => if co then 3 else 2 | multimap (mm_psub _ _ _) => 1 | cone_list b => cl_bonus b | _ => 0 end.
Lemma part_unreserved k ix : own_name k = false -> term_rows K planar_part k ix = None.
Proof. now destruct k. Qed.
Lemma part_falls : forall defs b, (forall k, own_name k = true -> b k = part_bonus k) ->
  forall k ix r, term_rows K planar_part k ix = Some r -> ok_all K (with_definitions planar_part defs) (given r) -> falls_at b 1 no_weight k ix r.
Proof.
  intros defs b own k ix r found all. destruct k as [c|m|?|?|?|?|?|?]; try discriminate found.
  - assert (calm_ : forall G A, ok_ty K (with_definitions planar_part defs) G A -> calm b 1 no_weight A).
    { apply wide_calm. intros t l. destruct t as [i|D A s|k [] s]; try (cbn in l; lia). destruct k as [| m| | | | | |]; try (cbn in l; lia).
      destruct m as [n| |a' b' c']; try (cbn in l; lia). unfold low_list, rank. rewrite own by reflexivity. apply le_n. }
    assert (via : b (rule (via_name true)) = S (b (rule (via_name false)))) by now rewrite !own.
    assert (eqv_ : 2 <= b (rule (eqv_name false)) /\ b (rule (eqv_name true)) = S (b (rule (eqv_name false)))) by (rewrite !own by reflexivity; split; [apply le_n|reflexivity]).
    exact (rule_falls rule b 1 no_weight (own (rule plain_name) eq_refl) (fun _ _ _ _ => eq_refl) via eqv_ _ _ _ (with_definitions planar_part defs) calm_ c ix r found all).
  - apply (lists_fall multimap b 1 no_weight); [intros n; now rewrite own|now rewrite own|reflexivity|intros a' b' c'; now rewrite own|exact found].
  - apply (cones_fall multimap as_multimap rule cone_list b 1 no_weight); [intros n; now rewrite own|now rewrite own|now rewrite own|intros b'; now rewrite own|apply le_n|reflexivity..|exact found].
Qed.
Definition planar_list_dec := list_dec planar_part own_name part_bonus 1 no_weight.
Definition planar_dec := defined_dec planar_part part_bonus 1 no_weight.
Theorem planar_lists_decided es : planar_list_dec es = true <-> inhabited (ok_list planar_part own_name es).
Proof. exact (list_dec_iff planar_part own_name part_bonus 1 no_weight (same_head_refl eq_name eq_refl_) part_falls es). Qed.
Theorem planar_typing_decided es : planar_list_dec es = true -> let D := with_definitions planar_part (registered planar_part es) in
  forall G t A, planar_dec es G t A = true <-> inhabited (ok_ctx K D G * ok_tm K D G t A).
Proof. intros all. apply planar_lists_decided in all as [all]. exact (defined_dec_iff planar_part own_name part_bonus 1 no_weight (same_head_refl eq_name eq_refl_) part_falls es all). Qed.
(* What is typed over a list in the part is typed over it in the kernel's table, and a list
   checked over the part is a list checked over the kernel. *)
Lemma part_rows es k ix r : term_rows K (with_definitions planar_part (registered planar_part es)) k ix = Some r ->
  term_rows K (with_definitions KT (registered KT es)) k ix = Some r.
Proof.
  rewrite <- !stated_rows. cbn [term_rows with_definitions]. change (stated planar_part es) with (stated KT es).
  destruct (stated KT es k); [auto|]. cbn [term_rows planar_part]. destruct (in_part k); [auto|discriminate].
Qed.
Definition part_ctx es := more_ctx (with_definitions planar_part (registered planar_part es)) (with_definitions KT (registered KT es)) (part_rows es) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl.
Definition part_tm es := more_tm (with_definitions planar_part (registered planar_part es)) (with_definitions KT (registered KT es)) (part_rows es) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl.
Theorem part_list es : ok_list planar_part own_name es -> ok_list KT own_name es.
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
Let run g g' : bool := planar_dec no_names no_names_sound [] (G g) (refl_ rule (B g) (var 5)) (eqv (B g') (var 5) (var 5)).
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
Let dec := planar_dec no_names no_names_sound [].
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
Example named_graft : map (planar_list_dec Nat.eqb sound) [[(defined 1, second); (defined 0, first)]; [(defined 1, second)]; [(product (Products.pr_eqv 1), first)]] = [true; false; false].
Proof. vm_compute. reflexivity. Qed.
End Listed_runs.
