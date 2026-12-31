(* What the tests have in common. A test is a judgment, or a term over a context whose type the table finds *)
From CaTTExp.Kernel Require Export Notions.
From CaTTExp.Checker Require Export Check.
From CaTTExp.Facts Require Import MorphismContractionComputation SharedArgumentSubstitution.
Abbreviation v := var.
Inductive test_case :=
| Check_judgment (subject : judgment)
| Infer_term (context : list ty) (subject : tm)
| Check_refusal (subject : judgment) (expected_failure : result_).
Definition test := unit -> test_case.
Definition J (subject : judgment) : test := fun _ => Check_judgment subject.
Definition T (Γ : list ty) (t : tm) : test := fun _ => Infer_term Γ t.
Definition refuses_at (subject premise : judgment) : test :=
  fun _ => Check_refusal subject (side_fails premise).
Definition refuses_type (subject : judgment) (t : tm) (found wanted : ty) : test :=
  fun _ => Check_refusal subject (other_type t found wanted).
Definition G (D : list ty) := tel_ctx D.                                                     (* a context written with levels *)
Definition both {A} (f : sign -> side -> list A) := f Cocart After ++ f Cart Before.
Definition all_four {A} (f : sign -> side -> list A) := both f ++ f Cocart Before ++ f Cart After.
Definition signature_ok (P : sg) := J (j_side (s_signature P)).
Definition context_ok (Γ : list ty) := J (j_ctx Γ).
Definition gens_ok Γ P := map (fun i => T Γ (gen P i)) (seq 0 (sg_size P)).
Definition lifts_ok Γ P s := map (fun i => T Γ (lft P s i)) (seq 0 (sg_mor P)).
(* The contraction point uses the same types as the rule. Delay each
   instantiation until its test is selected. *)
Local Definition contraction_point_test Γ types terms i : test :=
  fun _ =>
    let points := force_contraction_point terms in
    Check_judgment (j_tm Γ (nth i points (v 0))
      (shared_sub_ty (skipn (S i) points) (nth i (force_telescope types) star))).

Definition contraction_ok Γ E :=
  match prepare_contraction Γ E with
  | None => [J (j_tm [] (v 0) star)]
  | Some (ps, width, types, terms) =>
      map J ps ++ (fun _ => Check_judgment (j_ctx (force_telescope types ++ Γ))) ::
      map (contraction_point_test Γ types terms) (rev (seq 0 width))
  end.

Lemma contraction_ok_eq Γ E :
  contraction_ok Γ E =
  match contracts_to Γ E with
  | None => [J (j_tm [] (v 0) star)]
  | Some K =>
      map J (premises K) ++ context_ok (telescope K ++ Γ) ::
      map (fun i => J (j_tm Γ (nth i (point_ K) (v 0))
        ((nth i (telescope K) star)[^ skipn (S i) (point_ K)])))
        (rev (seq 0 (length (telescope K))))
  end.
Proof.
  unfold contraction_ok.
  rewrite prepare_contraction_eq, compute_contraction_eq.
  destruct contracts_to as [K|]; [|reflexivity]. cbn [option_map].
  f_equal. f_equal. apply map_ext. intro i.
  change (J (j_tm Γ (nth i (point_ K) (v 0))
            (shared_sub_ty (skipn (S i) (point_ K)) (nth i (telescope K) star))) =
          J (j_tm Γ (nth i (point_ K) (v 0))
            ((nth i (telescope K) star)[^ skipn (S i) (point_ K)]))).
  now rewrite shared_sub_ty_eq.
Qed.

(* (mor) and (lift) at the generic structure of P. The points are 1_υ and the lift [υ], so all their components are checked *)
Definition mor_ok Γ P := contraction_ok Γ (eMor P (gens P)).
Definition lift_ok Γ P := contraction_ok Γ (eLift P (gens P)).
