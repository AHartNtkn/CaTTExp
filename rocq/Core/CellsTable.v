(* Definitions over the table with only the rules for ≡, whatever names they
   have. A table with more families satisfies the condition of
   Core/Definitions.v family by family, in the same way. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Cells Core.CellsNatural Core.Side Core.Maps Core.Definitions Core.Registry.
Import ListNotations.

(* The side conditions read only variables and coherences. *)
Lemma plain_map {K L} (m : @table_map K L) (kept : forall n, reverse m n = false) (to_coh : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s) :
  (forall A, deep_ty A = true -> plain_ty (map_ty m A) = plain_ty A) /\ (forall t, deep_tm t = true -> plain_tm (map_tm m t) = plain_tm t) /\
  (forall G, deep_ctx G = true -> plain_ctx (map_ctx m G) = plain_ctx G) /\ (forall s, deep_sub s = true -> plain_sub (map_sub m s) = plain_sub s) /\
  (forall d : Data K, True).
Proof.
  apply syntax_data_ind; intros; cbn [deep_ty deep_tm deep_ctx deep_sub] in *; try discriminate; try exact I; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; simpl; rewrite ?kept, ?to_coh; simpl;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => rewrite (H h); clear H end; reflexivity.
Qed.

Inductive named {N : Type} := rule (c : cell_name) | defined (n : N).
Arguments named : clear implicits.
Section Table.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Definition same_named (a b : named N) : bool := match a, b with
  | rule c, rule d => cell_name_eqb c d | defined n, defined l => eq_name n l | _, _ => false end.
Lemma same_named_sound a b : same_named a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using cell_name_eqb_sound. Qed.
Lemma same_named_refl a : same_named a a = true.
Proof. destruct a as [c|n]; cbn; auto. now destruct c as [|[]|[]|[]]. Qed.
Definition kernel_table : table (named N) := {|
  term_rows := fun k ix => match k with rule c => cell_rows rule same_named gray_coherence c ix | defined _ => None end;
  type_rows := fun _ _ => None; same_name := same_named; same_name_sound := same_named_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition is_rule (k : named N) : bool := match k with rule _ => true | defined _ => false end.

Lemma premise_in (T : table (named N)) ps p : ok_all (named N) T ps -> In p ps -> inhabited (ok_premise (named N) T p).
Proof. induction 1 as [|h hs a all IH]; [intros []|]. intros [<-|here]; [now constructor|now apply IH]. Qed.
Theorem kernel_table_natural : natural kernel_table.
Proof.
  constructor.
  - intros defs apart [c|n] ix r found all; [|discriminate]. cbn [term_rows kernel_table] in *.
    apply (cells_natural rule same_named gray_coherence same_named_refl same_named_sound (unfold kernel_table defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)).
    + intros c' ix' r' here. exact (separate_itself kernel_table defs (rule c') ix' r' apart here).
    + intros k iy n A e. discriminate.
    + intros D A t u dc dt. unfold gray_coherence. destruct (plain_map (unfold kernel_table defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
      cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty A a), (tm t b), (tm u d).
    + exact found.
    + intros P A here proper. inversion all as [|? ? _ rest]; subst. destruct (premise_in _ _ _ rest here) as [d]. inversion d as [|? ? wd ty| |]; subst.
      destruct A as [| | |k iy s]; try discriminate; [reflexivity..|]. inversion ty; discriminate.
    + intros D E B t u s here. inversion all as [|? ? _ rest]; subst. destruct (premise_in _ _ _ rest here) as [d]. inversion d as [| |? ? ? wd ty|]; subst.
      inversion ty; subst. split; [eapply deep_ok_ctx|eapply deep_ok_ty]; eauto.
  - intros defs apart k ix r found. discriminate.
  - intros defs D m dc. cbn. unfold is_pasting. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [_ [_ [cx _]]]. now rewrite (cx D dc).
  - intros defs D A t u m dc dt. cbn. unfold gray_coherence, gray_operation. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty A a), (tm t b), (tm u d).
Qed.
Lemma only_rules k ix : is_rule k = false -> term_rows (named N) kernel_table k ix = None.
Proof. now destruct k. Qed.
(* A checked list of definitions over the rules for ≡ is conservative. *)
Definition definitions_conservative := registry_conservative kernel_table kernel_table_natural is_rule only_rules.
End Table.
