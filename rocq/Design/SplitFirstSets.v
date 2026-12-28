(* The split construction for mixed first declarations, in sets
   (notes/reviews/universe-formalization-audit-2026-12-27.md §5). Sorts are of two
   kinds: parts of a fixed type R of grades (proofs in SProp, so any two are equal by
   conversion), and witnesses over a type S of grades. An operation has any types of
   positions for its inputs of the two kinds.

   Proved: (M, A(M)) maps to every simultaneous algebra, uniquely on witnesses; M is
   closed under its operations; and M is the least part closed at every probe.

   Not covered: a signature has operations only, so no equations or cells between
   witnesses. (M, A(M)) is not shown to be an [algebra]: [act_ext] for it says that
   [node] respects pointwise equality of its arguments, which needs function
   extensionality. Nothing here is about the kernel's syntax. *)
Record signature (R S : Type) := {
  op : Type;                    (* operations that end in a witness sort *)
  op_part : op -> Type;  op_part_at : forall o, op_part o -> R;
  op_wit : op -> Type;   op_wit_at : forall o, op_wit o -> S;
  op_out : op -> S;
  rel : Type;                   (* operations that end in a part *)
  rel_part : rel -> Type; rel_part_at : forall o, rel_part o -> R;
  rel_wit : rel -> Type;  rel_wit_at : forall o, rel_wit o -> S;
  rel_out : rel -> R }.
Arguments op {R S}. Arguments op_part {R S} s. Arguments op_part_at {R S} s. Arguments op_wit {R S} s.
Arguments op_wit_at {R S} s. Arguments op_out {R S} s. Arguments rel {R S}. Arguments rel_part {R S} s.
Arguments rel_part_at {R S} s. Arguments rel_wit {R S} s. Arguments rel_wit_at {R S} s. Arguments rel_out {R S} s.

Section Split.
Context {R S : Type} (E : signature R S).

(* A simultaneous algebra. Families of witnesses are compared pointwise, so an
   operation has to respect that; no extensionality axiom is used. *)
Record algebra := {
  part : R -> SProp;
  wit : S -> Type;
  act : forall o, (forall p, part (op_part_at E o p)) -> (forall p, wit (op_wit_at E o p)) -> wit (op_out E o);
  act_ext : forall o a u v, (forall p, u p = v p) -> act o a u = act o a v;
  closed : forall o, (forall p, part (rel_part_at E o p)) -> (forall p, wit (rel_wit_at E o p)) -> part (rel_out E o) }.

(* The witness algebra at a part T, given before it is formed *)
Inductive A (T : R -> SProp) : S -> Type :=
| node o : (forall p, T (op_part_at E o p)) -> (forall p, A T (op_wit_at E o p)) -> A T (op_out E o).
Arguments node {T}.

(* The part: at every probe T inside it, operations on T and A(T) land in it *)
Inductive M : R -> SProp :=
| gen (T : R -> SProp) (inside : forall r, T r -> M r) o :
    (forall p, T (rel_part_at E o p)) -> (forall p, A T (rel_wit_at E o p)) -> M (rel_out E o).

Section Into.
Context (Z : algebra).

Fixpoint eval {T : R -> SProp} (i : forall r, T r -> part Z r) {s} (t : A T s) : wit Z s :=
  match t with node o a u => act Z o (fun p => i _ (a p)) (fun p => eval i (u p)) end.

Fixpoint into {r} (m : M r) : part Z r :=
  match m with gen T inside o a u =>
    closed Z o (fun p => into (inside _ (a p))) (fun p => eval (fun r t => into (inside r t)) (u p)) end.
End Into.

(* M is closed under its operations: use the probe T = M *)
Definition M_closed o (a : forall p, M (rel_part_at E o p)) (u : forall p, A M (rel_wit_at E o p)) : M (rel_out E o) :=
  gen M (fun _ m => m) o a u.

Record morphism (Z : algebra) := {
  on_part : forall r, M r -> part Z r;
  on_wit : forall s, A M s -> wit Z s;
  on_act : forall o a u, on_wit _ (node o a u) = act Z o (fun p => on_part _ (a p)) (fun p => on_wit _ (u p)) }.

Definition comparison Z : morphism Z :=
  {| on_part := @into Z; on_wit := @eval Z M (@into Z); on_act := fun o a u => eq_refl |}.

Theorem comparison_unique Z (f g : morphism Z) s (t : A M s) : on_wit Z f s t = on_wit Z g s t.
Proof. induction t as [o a u ih]. rewrite !on_act. now apply act_ext. Qed.

(* M is the least part closed at every probe. *)
Theorem M_least (N : R -> SProp) :
  (forall T, (forall r, T r -> N r) -> forall o, (forall p, T (rel_part_at E o p)) ->
     (forall p, A T (rel_wit_at E o p)) -> N (rel_out E o)) -> forall r, M r -> N r.
Proof. intros c. fix rec 2. intros r m. destruct m as [T inside o a u]. exact (c T (fun r t => rec r (inside r t)) o a u). Qed.
End Split.
Print Assumptions comparison_unique.
Print Assumptions comparison.
Print Assumptions M_least.
