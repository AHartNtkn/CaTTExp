(* Def 9. The target context and its substitution, indexed by the surviving names. *)
From CaTTExp.Kernel Require Export Coherence.

Fixpoint surviving_name_index x (names : list nat) : option nat :=
  match names with
  | [] => None
  | y :: names' => if x =? y then Some 0 else option_map S (surviving_name_index x names')
  end.

Definition compact_name names x :=
  match surviving_name_index x names with
  | Some i => var i
  | None => var (length names)
  end.

Definition surviving_name names i := var (nth i names i).

(* Contexts store the newest declaration first, so dependencies occur in the
   suffix of the declaration that uses them. *)
Fixpoint compact_dependency_order (deps : nat -> list nat) names : Prop :=
  match names with [] => True
  | x :: suffix => List.incl (deps x) suffix /\ compact_dependency_order deps suffix
  end.

Fixpoint compact_context D st names : list ty :=
  match names with [] => []
  | x :: suffix => sub_ty (compact_name suffix) (now D st x) :: compact_context D st suffix
  end.

Definition compact_arguments (D : list ty) st names :=
  map (fun x => sub (compact_name names) (kappa st x)) (seq 0 (length D)).
