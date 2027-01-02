From CaTTExp.Facts Require Import CylinderEquationAssocReadoutTail.
(* Check the normalized directed whisking comparison in each orientation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEquationAssocReadoutModel DirectedArrowEquality ResultTypeFormation Presupposition TypedRenaming RunSound.
Local Abbreviation v := var.
Module M := CylinderEquationAssocReadoutModel.
Local Definition model_comparison_judgment s :=
  j_tm (tel_ctx (M.parameters s))
    (M.comparison s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (M.witness_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
Local Definition W := v 10.
Local Definition X := v 6.
Local Definition a s := M.right_a s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2).
Local Definition b s := M.right_b s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 1).
Local Definition origin s := M.native_start s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition middle s := M.normalized_start s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition target s := M.arrow_S s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition D s := tel_ctx (M.parameters s).
Local Lemma context_typed s : derivable [] (j_ctx (D s)).
Proof. destruct s; apply (run_sound [] 24 [] _ M.empty_context); vm_compute; reflexivity. Qed.
Local Definition tail_judgment s := j_tm (D s) (M.normalized s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
  (eqT (cellT s W X (a s) (b s)) (middle s) (target s)).
Local Definition head_judgment s := j_tm (D s) (M.adjust s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
  (eqT (cellT s W X (a s) (b s)) (origin s) (middle s)).
Local Lemma head_after : derivable [] (head_judgment After).
Proof. apply (run_at_sound [] 64 64 _ _ (context_typed After)). vm_compute. reflexivity. Qed.
Local Lemma head_before : derivable [] (head_judgment Before).
Proof. apply (run_at_sound [] 64 64 _ _ (context_typed Before)). vm_compute. reflexivity. Qed.
Lemma model_comparison s : derivable [] (model_comparison_judgment s).
Proof.
  assert (ht : derivable [] (head_judgment s)) by (destruct s; [exact head_after | exact head_before]).
  assert (tt : derivable [] (tail_judgment s)) by (destruct s; [exact CylinderEquationAssocReadoutTail.tail_after | exact CylinderEquationAssocReadoutTail.tail_before]).
  cbv [head_judgment tail_judgment] in ht, tt.
  assert (reg : definitions_ok []) by constructor.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ reg ht)) as htype.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ reg tt)) as ttype.
  assert (ends : forall u v, derivable [] (j_ty (D s) (eqT (cellT s W X (a s) (b s)) u v)) ->
    derivable [] (j_tm (D s) u (cellT s W X (a s) (b s))) /\
    derivable [] (j_tm (D s) v (cellT s W X (a s) (b s)))).
  { destruct s; intros; now apply typed_cell_endpoints in H. }
  destruct (ends _ _ htype) as [ot mt].
  destruct (ends _ _ ttype) as [_ nt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ reg nt)) as nt_type.
  assert (ab : derivable [] (j_tm (D s) (a s) (mapT W X)) /\ derivable [] (j_tm (D s) (b s) (mapT W X))).
  { destruct s; now apply typed_cell_endpoints in nt_type. }
  destruct ab as [atype bt].
  pose proof (term_context _ _ _ _ ht) as ctx.
  pose proof (variable_derivable [] (D s) 10 _ ctx eq_refl) as Wt.
  pose proof (variable_derivable [] (D s) 6 _ ctx eq_refl) as Xt.
  exact (directed_arrow_equality_chain_typed [] (D s) Cocart s W X (a s) (b s)
    (origin s) (middle s) (target s) _ _ reg Wt Xt atype bt ot mt nt ht tt).
Qed.
