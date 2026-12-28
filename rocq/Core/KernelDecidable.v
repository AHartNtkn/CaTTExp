(* Typing in the kernel is decidable, over any list of definitions.

   Every row of the kernel's one table (Core/Kernel.v) falls in the rank of
   Core/RuleDecidable.v: the premises, the arity and the result of a row have only heads
   of lower rank ([kernel_falls]). So one run of the checker, with fuel computed from the
   term, decides typing over a checked list of definitions ([kernel_typing_decided]), and
   one run decides whether a list is checked ([kernel_lists_decided]).

   Every list of inputs has rank 1, so the bound [cap] of Core/RuleDecidable.v is 1. The
   heads of structures and of shapes have the weights of Core/StructuresDecidable.v and
   Core/ShapeInputsDecidable.v. The rows of products, of descent, of (fill) and of (img) have no parameters
   beyond a number and a case, so each has a closed arity and a closed result, whose
   heights are computed ([closed_run]); a head counts more than these and more than the
   heads of its family before it. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractTable Core.Maps Core.Definitions Core.Registry Core.Multimap Core.StructureNames Core.CheckerComplete Core.RuleDecidable Core.DefinitionsDecidable Core.ConeListsDecidable Core.MultimapDecidable Core.StructuresDecidable Core.ShapeInputs Core.ShapeInputsDecidable Core.Desc Core.Shared Core.Kernel.
From CaTTExp Require Core.ConeLists Core.Products.
Import ListNotations.

(* Heights depend only on the values of the bonuses. *)
Lemma same_heights {K} (b b' : K -> nat) cap w (e : forall k, b k = b' k) : (forall A, h_ty b cap w A = h_ty b' cap w A) /\ (forall t, h_tm b cap w t = h_tm b' cap w t) /\
  (forall G, h_ctx b cap w G = h_ctx b' cap w G) /\ (forall s, h_sub b cap w s = h_sub b' cap w s) /\ (forall d, h_data b cap w d = h_data b' cap w d /\ h_first b cap w d = h_first b' cap w d).
Proof.
  apply syntax_data_ind; intros; repeat match goal with h : _ /\ _ |- _ => destruct h end; try reflexivity.
  4: { change (Nat.max (rank b cap w k d) (h_sub b cap w s) = Nat.max (rank b' cap w k d) (h_sub b' cap w s)). unfold rank. congruence. }
  all: try split; try reflexivity; repeat (first [assumption | apply (f_equal2 Nat.max)]).
Qed.

Section Kernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation K := (head N).
Local Notation KT := (kernel eq_name eq_sound).
(* The names that a definition cannot take: those of every former of the kernel *)
Definition own_name (k : K) : bool := match k with defined _ => false | _ => true end.
Definition kernel_bonus (k : K) : nat := match k with
  | rule (via_name true) | rule (con_name true) => 1 | rule (eqv_name co) => if co then 3 else 2 | multimap (mm_psub _ _ _) => 1
  | cone_list b => cl_bonus b | structure b => st_bonus b | shape b => sh_bonus b | _ => 0 end.
Definition kernel_weight (k : K) (ix : Data K) (first whole : nat) : nat := match k with
  | structure b => st_weight 1 b ix first whole | shape b => sh_weight 1 b
  | product (Products.pr_eqv _) => 50 | product (Products.pr_cell _) => 51
  | descent d => 193 + d_part d | filling FillRows.fill_c => 5000 | filling FillRows.fill_d => 5001 | image ImgRows.image_c => 5000 | image ImgRows.image_d => 5001 | _ => 0 end.

(* A row with no data, checked by computing its heights *)
Section Closed.
Context (b : K -> nat).
Definition with_own (k : K) : nat := match k with defined _ => b k | _ => kernel_bonus k end.
Definition closed_run (k : K) : bool := match kernel_rows eq_name k d_nil with
  | Some r => let n := rank with_own 1 kernel_weight k d_nil in
      Nat.ltb (h_ctx with_own 1 kernel_weight (arity r)) n && (Nat.ltb (h_ty with_own 1 kernel_weight (result r)) n &&
      forallb (fun h => match h with is_ctx G => Nat.ltb (h_ctx with_own 1 kernel_weight G) n | _ => false end) (premises r))
  | None => true end.
Hypothesis own : forall k, own_name k = true -> b k = kernel_bonus k.
Lemma closed_falls k r : closed_run k = true -> kernel_rows eq_name k d_nil = Some r -> falls_at b 1 kernel_weight k d_nil r.
Proof.
  intros run found. unfold closed_run in run. rewrite found in run.
  assert (e : forall k, b k = with_own k) by (intros k'; destruct k'; try (now apply own); reflexivity).
  destruct (same_heights b with_own 1 kernel_weight e) as (h1 & _ & h3 & _). destruct (high_is b 1 kernel_weight) as (g1 & _ & g3 & _).
  assert (rk : rank b 1 kernel_weight k d_nil = rank with_own 1 kernel_weight k d_nil) by (unfold rank; rewrite e; reflexivity).
  cbn zeta in run. apply andb_true_iff in run as [r1 run]. apply andb_true_iff in run as [r2 r3]. apply Nat.ltb_lt in r1, r2. rewrite forallb_forall in r3.
  unfold falls_at. rewrite g1, g3, rk, h1, h3. split; [exact r1|]. split; [exact r2|]. apply Forall_forall. intros h i. specialize (r3 h i).
  destruct h; try discriminate. apply Nat.ltb_lt in r3. cbn [high_premise]. now rewrite g3, h3.
Qed.
End Closed.
Lemma products_run b p : closed_run b (product p) = true.
Proof. destruct p as [[|n]|[|n]]; vm_compute; reflexivity. Qed.
Lemma descent_run b d : closed_run b (descent d) = true.
Proof. destruct d as [[|] i]; do 10 (destruct i as [|i]; [vm_compute; reflexivity|]); vm_compute; reflexivity. Qed.
Lemma filling_run b f : closed_run b (filling f) = true.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma image_run b i : closed_run b (image i) = true.
Proof. destruct i; vm_compute; reflexivity. Qed.

Lemma kernel_falls : forall defs b, (forall k, own_name k = true -> b k = kernel_bonus k) ->
  forall k ix r, kernel_rows eq_name k ix = Some r -> ok_all K (with_definitions KT defs) (given r) -> falls_at b 1 kernel_weight k ix r.
Proof.
  intros defs b own k ix r found all. destruct k as [c|m|s|d|sh|p|cb|f|i|n].
  - assert (calm_ : forall G A, ok_ty K (with_definitions KT defs) G A -> calm b 1 kernel_weight A).
    { apply wide_calm. intros t l. destruct t as [i|D A s|k [] s]; try (cbn in l; lia). destruct k as [| m| | | | | | | |]; try (cbn in l; lia).
      destruct m as [n| |a' b' c']; try (cbn in l; lia). unfold low_list, rank. rewrite own by reflexivity. apply le_n. }
    assert (via : b (rule (via_name true)) = S (b (rule (via_name false)))) by now rewrite !own.
    assert (con_ : b (rule (con_name true)) = S (b (rule (con_name false)))) by now rewrite !own.
    assert (eqv_ : 2 <= b (rule (eqv_name false)) /\ b (rule (eqv_name true)) = S (b (rule (eqv_name false)))) by (rewrite !own by reflexivity; split; [apply le_n|reflexivity]).
    exact (rule_falls rule b 1 kernel_weight (own (rule plain_name) eq_refl) (fun _ _ _ _ => eq_refl) via con_ eqv_ _ _ _ (same_name_sound _ KT) (with_definitions KT defs) calm_ c ix r found all).
  - apply (lists_fall multimap b 1 kernel_weight); [intros n; now rewrite own|now rewrite own|reflexivity|intros a' b' c'; now rewrite own|exact found].
  - apply (graded_fall structure rule (same_head eq_name) multimap b 1 kernel_weight (own (rule plain_name) eq_refl) (own (rule (con_name false)) eq_refl)) with (T := with_definitions KT defs); try reflexivity; try exact found; try exact all.
    + intros n. now rewrite own.
    + intros a' b' c'. now rewrite own.
    + intros s'. now rewrite own.
  - assert (ix = d_nil) as -> by (destruct ix; [reflexivity|discriminate found..]). exact (closed_falls b own _ r (descent_run b d) found).
  - apply (shapes_fall structure multimap rule shape b 1 kernel_weight) in found; [exact found|try apply le_n; try reflexivity; intros; now rewrite own..].
  - assert (ix = d_nil) as -> by (destruct p as [[|n]|[|n]], ix; try discriminate found; reflexivity). exact (closed_falls b own _ r (products_run b p) found).
  - apply (cones_fall multimap as_multimap rule cone_list b 1 kernel_weight); [intros n; now rewrite own|now rewrite own|now rewrite own|intros b'; now rewrite own|apply le_n|reflexivity..|exact found].
  - assert (ix = d_nil) as -> by (destruct f, ix; try discriminate found; reflexivity). exact (closed_falls b own _ r (filling_run b f) found).
  - assert (ix = d_nil) as -> by (destruct i, ix; try discriminate found; reflexivity). exact (closed_falls b own _ r (image_run b i) found).
  - discriminate found.
Qed.
Definition kernel_list_dec := list_dec KT own_name kernel_bonus 1 kernel_weight.
Definition kernel_dec := defined_dec KT kernel_bonus 1 kernel_weight.
Theorem kernel_lists_decided es : kernel_list_dec es = true <-> inhabited (ok_list KT own_name es).
Proof. exact (list_dec_iff KT own_name kernel_bonus 1 kernel_weight (same_head_refl eq_name eq_refl_) kernel_falls es). Qed.
Theorem kernel_typing_decided es : kernel_list_dec es = true -> let D := with_definitions KT (registered KT es) in
  forall G t A, kernel_dec es G t A = true <-> inhabited (ok_ctx K D G * ok_tm K D G t A).
Proof. intros all. apply kernel_lists_decided in all as [all]. exact (defined_dec_iff KT own_name kernel_bonus 1 kernel_weight (same_head_refl eq_name eq_refl_) kernel_falls es all). Qed.
End Kernel.

(* Runs with computed fuel. For m, m' : (X, Y ▸ T) and p : m → m' in the middle gap, refl_p is
   typed at p ≡ p, and not when the gap of p is another one. *)
Definition no_names (a b : Empty_set) : bool := true.
Lemma no_names_sound a b : no_names a b = true -> a = b. Proof. destruct a. Qed.
Section Runs.
Local Notation K := (head Empty_set).
Let H : Ty K := mm_hom multimap [0; 1] 2.
Let B g : Ty K := arrg H (var 3) (var 4) g.
Let G g : Ctx K := extend (extend (extend (stars 3) H) H) (B g).
Let run g g' : bool := kernel_dec no_names no_names_sound [] (G g) (refl_ rule (B g) (var 5)) (eqv (B g') (var 5) (var 5)).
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
Let dec := kernel_dec no_names no_names_sound [].
Let ev_ty ts : Ty K := arr star (ConeLists.lst multimap ts) (var 0).
Let cell_ty : Ty K := eqv (ev_ty [var 2; var 1]) (ConeLists.after multimap rule 1 [var 2] [] [var 1] form (var 0) (at_ (ConeLists.cl_lift 2 1) (ids 4)) ev) (var 3).
Example residual : (dec two form star, dec two ev (ev_ty [form; var 1]), dec E (at_ (ConeLists.cl_cell 2 1 0) (ids 4)) cell_ty) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example residual_refused : (dec two ev (ev_ty [var 1; form]), dec two (former (cone_list (ConeLists.cl_form 2)) (d_ctx (src [var 2; var 2]) [] d_nil) (ids 2)) star) = (false, false).
Proof. vm_compute. reflexivity. Qed.
End Runs.
(* Definitions over the kernel: planar substitution of a map with two inputs into one with one
   input, under a name, and a second name that uses it. The second is refused alone, and
   so is a definition under the name of a former of the kernel. *)
Section Listed_runs.
Local Notation K := (head nat).
Let sound a b : Nat.eqb a b = true -> a = b := proj1 (Nat.eqb_eq a b).
Let graft (body : Tm K) : definition := {| def_arity := psub_arity multimap 0 1 0; def_result := psub_result multimap 0 1 0; def_body := body |}.
Let first := graft (former (multimap (mm_psub 0 1 0)) d_nil (ids 6)).
Let second := graft (former (defined 0) d_nil (ids 6)).
Example named_graft : map (kernel_list_dec Nat.eqb sound) [[(defined 1, second); (defined 0, first)]; [(defined 1, second)]; [(product (Products.pr_eqv 1), first)]] = [true; false; false].
Proof. vm_compute. reflexivity. Qed.
End Listed_runs.
(* Structures: ℕ as the first structure over a parameter P (Core/StructuresExamples.v). Its
   carrier, zero : P → ℕ, the lift, and the cell of the lift at the successor at the type of
   its row. Refused: zero with its ends exchanged, and the cell at the type of the lift. *)
From CaTTExp Require Import Core.StructuresExamples.
Section Structure_runs.
Let dec := kernel_dec no_names no_names_sound [].
Example natural_numbers : (dec P1 U star, dec P1 zero (arr star (var 0) U), dec Enat lift (arr star U (var 1))) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example zero_refused : dec P1 zero (arr star U (var 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Let at_succ := hd s_lift_cell true 1 3 Enat (ids 4).
Example lift_at_succ : option_map (fun A => (dec Enat at_succ A, dec Enat at_succ (arr star U (var 1)))) (candidate _ T Enat at_succ) = Some (true, false).
Proof. vm_compute. reflexivity. Qed.
End Structure_runs.
(* Products, shapes and descent: the first cell of (A1), and its type with the ends exchanged;
   the lift of a map (B ▸ C) to (⟦D⁰⟧, B ▸ C), and at the type of the map; the fibration that descent
   gives along ≡, its first datum, at the type of its row and at ⋆. *)
Section Other_runs.
Local Notation K := (head Empty_set).
Let T := kernel no_names no_names_sound.
Let dec := kernel_dec no_names no_names_sound [].
Let unit_ : Tm K := Products.unit_obj structure multimap. Let top_ : Tm K := Products.top_obj structure.
Let e : Tm K := Products.a1_eqv product.
Example product_runs : (dec empty e (eqv star unit_ top_), dec empty e (eqv star top_ unit_)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
Let A01 : Ctx K := alpha_ctx multimap 0 0 1.
Let l : Tm K := lift_tm multimap shape 0 0 1.
Example shape_runs : (dec A01 l (fmap structure multimap 0 0 1), dec A01 l (mty multimap 0 1)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
Let G : Ctx K := g_ctx (gluing_of structure rule t_eqv).
Let first_datum : Tm K := symbol structure rule descent t_eqv 0.
Example descent_runs : option_map (fun A => (dec G first_datum A, dec G first_datum star)) (candidate _ T G first_datum) = Some (true, false).
Proof. vm_compute. reflexivity. Qed.
End Other_runs.
