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
