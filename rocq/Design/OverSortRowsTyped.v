(* The rows of Design/OverSort.v that have no morphism in them are well typed at every accepted signature: (form), (gen), and
   (lift) at a carrier, first and last. This follows from Design/OverSortGenerators.v, where the generic structure υ is typed.

   The only hypothesis is that the signature E is a well-formed context, which is the row's own premise.

   Not here: (lift) at another entry, (unit) and (nat). They need the types of the components of a morphism, by an induction
   over the entries as in Core/MorphismTyped.v (S151, notes/open-issues.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.Desc Core.StructuresExamples Core.WhiskerTyped Core.MorphismTyped Core.RowsTyped Design.OverSort Design.OverSortGenerators.
Import ListNotations.
Local Notation v := (@var name). Local Notation T' := star_table.
Section Rows.
Context (first : bool) (q : nat) (E : Ctx name).
Hypothesis wE : ok_ctx name T' E.
Lemma gens_in_E : any_direction first q E = true -> ok_sub name T' E (gens first q E) E.
Proof. intros a. eapply (sub_grown T'); [exact (wEj T' E wE q)|apply grows_take|exact (generators_ok first q E wE a)|exact wE]. Qed.
Lemma carrier_ok i : any_direction first q E = true -> sort_at q E i = true -> ok_tm name T' E (at_head n_st s_form first q i (sig_ix E) (ids q)) star.
Proof.
  intros a s. unfold sort_at in s. apply andb_true_iff in s as [l s]. apply Nat.leb_le in l. destruct (lookup E i) as [[| |]|] eqn:e; try discriminate.
  pose proof (lookup_below _ _ _ e) as b.
  replace (at_head n_st s_form first q i (sig_ix E) (ids q)) with (sub_lookup (gens first q E) i).
  - exact (var_subst name T' E E _ (gens_in_E a) (ctx_scope _ _ _ wE) i star e).
  - unfold gens, gen_sub. replace i with (sub_len (@ids name q) + (i - q)) at 1 by (rewrite ids_len; lia). rewrite look_new by lia. replace (q + (i - q)) with i by lia. unfold gen_term. now rewrite e.
Qed.
Theorem star_form_typed k i r : k = s_form \/ k = s_gen \/ k = s_lift -> star_rows (mk_st k first q i) (sig_ix E) = Some r -> typed_row T' r.
Proof.
  intros kk found. unfold sig_ix in found. destruct k; try (exfalso; destruct kk as [e|[e|e]]; discriminate); unfold star_rows in found; cbn [s_kind s_first s_q s_i] in found; cbv zeta in found.
  - destruct (any_direction first q E && sort_at q E i); [|discriminate]. injection found as <-. split; [exact (wEj T' E wE q)|constructor].
  - destruct (lookup E i) as [A|] eqn:e; [|discriminate]. destruct (any_direction first q E) eqn:a; [|discriminate]. destruct (op_entry q E i); [|discriminate]. injection found as <-.
    split; [exact (wEj T' E wE q)|]. cbn [arity result].
    pose proof (grown_ty T' _ _ _ (wEj T' E wE i) (grows_take E i) (entry_ty T' E wE i A e)) as dA. exact (ty_subst name T' _ _ _ (generators_ok first q E wE a) (ctx_scope _ _ _ wE) _ dA).
  - destruct (any_direction first q E) eqn:a; [|discriminate]. destruct (sort_at q E i) eqn:s; [|discriminate]. injection found as <-. split; [exact wE|]. cbn [arity result].
    pose proof (carrier_ok i a s) as c. unfold sort_at in s. apply andb_true_iff in s as [_ s]. destruct (lookup E i) as [[| |]|] eqn:e; try discriminate.
    destruct first; constructor; first [reflexivity|exact c|apply ok_var; exact e|constructor; fail|constructor].
Qed.
End Rows.
Print Assumptions star_form_typed.
