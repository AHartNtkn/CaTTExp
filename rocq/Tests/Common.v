(* What the tests have in common. A test is a judgment, or a term over a context whose type the table finds *)
From CaTTExp.Kernel Require Export Notions.
From CaTTExp.Checker Require Export Check.
From CaTTExp.Facts Require Import KernelDecidable CertifiedContractionPoint CheckedContractionReuse MorphismContractionComputation SharedArgumentSubstitution.
Abbreviation v := var.
Inductive test_case :=
| Check_judgment (subject : judgment)
| Infer_term (context : list ty) (subject : tm)
| Check_refusal (subject : judgment) (expected_failure : result_)
| Check_prepared_target (context : list ty) (shape : tel)
    (premises : list judgment) (width : nat) (types : suspended_telescope)
    (row : nat -> ty) (suffix : nat -> list tm) (target : option nat)
    (prepared : prepared_reuse [] context shape premises width types row suffix)
| Check_corresponding_judgment
    (registry : unit -> list opaque) (subject : unit -> judgment) (run : unit -> result_)
    (correspondence : forall u, run u = check_kernel (registry u) (subject u))
(* A successful callback supplies the public inferred type. A miss uses
   ordinary inference. Keep the type suspended for verdict-only observers. *)
| Check_corresponding_inference
    (context : unit -> list ty) (subject : unit -> tm)
    (run : unit -> option (unit -> ty))
    (correspondence : forall u A, run u = Some A ->
      infer_kernel_result [] (context u) (subject u) = inl (A u)).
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
Local Definition contraction_tests_from Γ E selected
    (prepared : prepare_contraction Γ E = selected) : list test :=
  match selected as found return prepare_contraction Γ E = found -> list test with
  | None => fun _ => [J (j_tm [] (v 0) star)]
  | Some (ps, width, types, row, suffix) => fun prepared =>
      let reuse := make_prepared_reuse [] Γ E ps width types row suffix no_definitions prepared in
      let test_target i _ := Check_prepared_target Γ E ps width types row suffix i reuse in
      map J ps ++ test_target None :: map (fun i => test_target (Some i)) (rev (seq 0 width))
  end prepared.

Definition contraction_ok Γ E := contraction_tests_from Γ E (prepare_contraction Γ E) eq_refl.

Local Lemma hd_skipn_nth A (l : list A) i d : hd d (skipn i l) = nth i l d.
Proof.
  replace i with (i + 0) at 2 by apply Nat.add_0_r.
  rewrite <- nth_skipn. now destruct (skipn i l).
Qed.

Local Lemma tl_skipn_succ A (l : list A) i : tl (skipn i l) = skipn (S i) l.
Proof.
  rewrite <- (skipn_skipn 1 i). now destruct (skipn i l).
Qed.

Local Definition materialize_test (t : test) : test :=
  fun u =>
    match t u with
    | Check_prepared_target Γ _ _ _ types row suffix target _ =>
        Check_judgment (prepared_subject Γ types row suffix target)
    | subject => subject
    end.

Local Lemma materialize_contraction_tests Γ E selected prepared :
  map materialize_test (contraction_tests_from Γ E selected prepared) =
  match selected with
  | None => [J (j_tm [] (v 0) star)]
  | Some (ps, width, types, row, suffix) =>
      map J ps ++ context_ok (force_telescope types ++ Γ) ::
      map (fun i => J (contraction_point_judgment Γ row suffix i)) (rev (seq 0 width))
  end.
Proof.
  destruct selected as [[[[[ps width] types] row] suffix]|]; [|reflexivity].
  cbn [contraction_tests_from]. rewrite map_app, !map_map.
  cbn [map]. now rewrite map_map.
Qed.

Lemma contraction_ok_eq Γ E :
  map materialize_test (contraction_ok Γ E) =
  match contracts_to Γ E with
  | None => [J (j_tm [] (v 0) star)]
  | Some K =>
      map J (premises K) ++ context_ok (telescope K ++ Γ) ::
      map (fun i => J (j_tm Γ (nth i (point_ K) (v 0))
        ((nth i (telescope K) star)[^ skipn (S i) (point_ K)])))
        (rev (seq 0 (length (telescope K))))
  end.
Proof.
  pose proof (prepare_contraction_exact Γ E) as exact_views.
  unfold prepared_contraction_spec, prepared_rows_spec in exact_views.
  unfold contraction_ok. rewrite materialize_contraction_tests.
  rewrite <- compute_contraction_eq.
  destruct (prepare_contraction Γ E) as [[[[[ps width] types] row] suffix]|],
    (compute_contraction Γ E) as [K|]; try contradiction; [|reflexivity].
  destruct exact_views as [-> [-> [-> exact_point]]].
  f_equal. f_equal. apply map_ext. intro i.
  unfold contraction_point_judgment, J.
  destruct (exact_point i) as [-> ->].
  now rewrite hd_skipn_nth, tl_skipn_succ, shared_sub_ty_eq.
Qed.

(* (mor) and (lift) at the generic structure of P. The points are 1_υ and the lift [υ], so all their components are checked *)
Definition mor_ok Γ P := contraction_ok Γ (eMor P (gens P)).
Definition lift_ok Γ P := contraction_ok Γ (eLift P (gens P)).
