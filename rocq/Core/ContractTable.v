(* Definitions over the table with the coherence rule for ≡ (Core/Contract.v).
   The rule does not see definitions, so a checked list of definitions is
   conservative over it. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Side Core.Maps Core.Definitions Core.Registry Core.Contract Core.ContractNatural.
Import ListNotations.

(* The side conditions read only variables and coherences. *)
Lemma plain_map {K L} (m : @table_map K L) (kept : forall n, reverse m n = false) (to_coh : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s) :
  (forall A, deep_ty A = true -> plain_ty (map_ty m A) = plain_ty A) /\ (forall t, deep_tm t = true -> plain_tm (map_tm m t) = plain_tm t) /\
  (forall G, deep_ctx G = true -> plain_ctx (map_ctx m G) = plain_ctx G) /\ (forall s, deep_sub s = true -> plain_sub (map_sub m s) = plain_sub s) /\
  (forall d : Data K, True).
Proof.
  apply syntax_data_ind; intros; gap_cases; cbn [deep_ty deep_tm deep_ctx deep_sub] in *; try discriminate; try exact I; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; simpl; rewrite ?kept, ?to_coh; simpl;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => rewrite (H h); clear H end; reflexivity.
Qed.

Inductive named {N : Type} := rule (c : coh_name) | defined (n : N).
Arguments named : clear implicits.
Section Table.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Definition same_named (a b : named N) : bool := match a, b with
  | rule c, rule d => coh_name_eqb c d | defined n, defined l => eq_name n l | _, _ => false end.
Lemma same_named_sound a b : same_named a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound. Qed.
Lemma same_named_refl a : same_named a a = true.
Proof. destruct a as [c|n]; cbn; auto. now destruct c as [|[]|[]]. Qed.
Definition kernel_table : table (named N) := {|
  term_rows := fun k ix => match k with rule c => coh_rows rule same_named c ix | defined _ => None end;
  same_name := same_named; same_name_sound := same_named_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := fun _ h => False_ind _ (Nat.nle_succ_diag_l 1 h) |}.
Definition is_rule (k : named N) : bool := match k with rule _ => true | defined _ => false end.

(* The rule has a row, refl of an object, so no definition has its name. *)
Lemma some_row : { ix & { r | term_rows (named N) kernel_table (rule plain_name) ix = Some r } }.
Proof. exists (index (extend empty star) (eqv star (var 0) (var 0)) (extend empty star) (eqv star (var 0) (var 0)) (sub_extend sub_empty (var 0))). eexists. reflexivity. Qed.
Theorem kernel_table_natural : natural kernel_table.
Proof.
  constructor.
  - intros defs apart [c|n] ix r found all; [|discriminate]. cbn [term_rows kernel_table] in *.
    apply (coh_natural rule same_named same_named_refl same_named_sound globular_accept (unfold kernel_table defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) with (T := with_definitions kernel_table defs).
    + intros c' ix0 ix' r' here. exact (separate_itself kernel_table defs (rule c') ix0 ix' r' apart here).
    + intros k ix0 iy n t. now apply unfold_solid_image.
    + intros ix'. destruct some_row as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart _ _ _ here).
    + reflexivity.
    + exact found.
    + exact all.
  - intros defs D m dc. cbn. unfold is_pasting. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [_ [_ [cx _]]]. now rewrite (cx D dc).
  - intros defs D A t u m dc dt. cbn. unfold gray_coherence, gray_operation. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty A a), (tm t b), (tm u d).
  - intros. apply le_n.
Qed.
Lemma only_rules k ix : is_rule k = false -> term_rows (named N) kernel_table k ix = None.
Proof. now destruct k. Qed.
Definition definitions_conservative := registry_conservative kernel_table kernel_table_natural is_rule only_rules.
End Table.
