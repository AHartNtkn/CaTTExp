(* The rules of Core/Fibration.v hold in any context: a fibration type over a
   typed subject is a type, and a projection of a typed element is typed at
   its clause. For any table that contains the family. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Fibration.
Import ListNotations.

Section Typed.
Context {K : Type} (fib : fib_name -> K) (cell : cell_name -> K) (unfib : K -> option fib_name).
Context (spec : fib_kind -> Data K -> option (fib_spec K)) (T : table K).
Hypothesis type_rows_are : forall f ix, type_rows K T (fib f) ix = fib_type_rows spec f ix.
Hypothesis term_rows_are : forall f ix, term_rows K T (fib f) ix = fib_term_rows fib cell unfib spec (same_name K T) f ix.

Theorem fib_type_ok G k ix f s : spec k ix = Some f -> ok_ctx K T (f_arity f) ->
  ok_sub K T G s (f_arity f) -> ok_ty K T G (fib_type fib k ix s).
Proof.
  intros found wf args. unfold fib_type.
  eapply (ok_tformer K T G (fib (fib_ty k)) ix {| type_premises := []; type_arity := f_arity f |} s).
  - rewrite type_rows_are. unfold fib_type_rows, fib_type_row. now rewrite found.
  - repeat constructor. exact wf.
  - exact args.
Qed.

(* The i-th projection, given that its clause is typed at the generic element
   (the invariant of the spec, checked once per spec) *)
Theorem proj_ok G k ix f i C s t : spec k ix = Some f -> nth_error (f_plain f) i = Some C ->
  ok_ctx K T (f_arity f) ->
  ok_ty K T (extend (f_arity f) (fib_type fib k ix (ids (len (f_arity f)))))
    (subst_ty C (projs fib k ix (ids (len (f_arity f))) (var (len (f_arity f))) i)) ->
  ok_sub K T G (sub_extend s t) (extend (f_arity f) (fib_type fib k ix (ids (len (f_arity f))))) ->
  ok_tm K T G (former (fib (proj k i)) ix (sub_extend s t))
    (subst_ty (subst_ty C (projs fib k ix (ids (len (f_arity f))) (var (len (f_arity f))) i)) (sub_extend s t)).
Proof.
  intros found nth wf clause args.
  assert (wfQ : ok_ctx K T (extend (f_arity f) (fib_type fib k ix (ids (len (f_arity f)))))).
  { constructor; [exact wf|]. apply (fib_type_ok _ _ _ f); [exact found|exact wf|].
    apply ids_into; [auto|exact wf]. }
  eapply (by_row T).
  - rewrite term_rows_are. unfold fib_term_rows, proj_row. rewrite found, nth. reflexivity.
  - exact clause.
  - exact wfQ.
  - constructor.
  - exact args.
  - reflexivity.
Qed.
End Typed.
