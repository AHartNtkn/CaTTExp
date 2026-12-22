From Stdlib Require Import Lists.List PArith.BinPos.
From CaTTExp Require Import Syntax DagTable GrayMarks Kernel.Names DagOperations Kernel.Shared Kernel.Examples Kernel.Brep.
Import ListNotations.

(* The nested certificate of Kernel.Examples, checked by the shared checker:
   each row once, in the order below. World (true, 3) is the root's (x y : ⋆,
   f : x → y, with f's marks); world (false, 3) is the coherence head's,
   whose context is the same row 7, checked alone. *)
Local Open Scope positive_scope.

Definition nested_schedule : list kaction :=
  [kcheck_context true 3 4; kcheck_context true 3 5; kcheck_context true 3 6;
   kcheck_claim true 3 6 1 rstar; kcheck_claim true 3 6 2 rstar; kcheck_context true 3 7;
   kcheck_context false 3 4; kcheck_context false 3 5; kcheck_context false 3 6;
   kcheck_claim false 3 6 1 rstar; kcheck_claim false 3 6 2 rstar; kcheck_context false 3 7;
   kcheck_claim false 3 7 1 rstar; kcheck_claim false 3 7 2 rstar;
   kcheck_claim false 3 7 3 (rarr rstar 1 2); kcheck_head 15;
   kcheck_claim true 3 7 1 rstar; kcheck_claim true 3 7 2 rstar;
   kcheck_claim true 3 7 3 (rarr rstar 1 2);
   kcheck_claim true 3 7 10 (rarr rstar 1 2);
   kcheck_claim true 3 7 11 (rarr rstar 2 1);
   kcheck_claim true 3 7 14 (rarr rstar 2 1);
   kcheck_claim true 3 7 16 (rarr (rarr rstar 2 1) 14 14)].

Example nested_shared_accepted :
  check_shared (map plain_row nested_certificate) nested_schedule nested_query arrow_marks
    (Some {| jinv := true; jps := true |}) = true.
Proof. vm_compute. reflexivity. Qed.

(* Without f's mark, (DES) at the opaque copy of f has no inv argument. *)
Example nested_shared_rejects_unmarked_argument :
  check_shared (map plain_row nested_certificate) nested_schedule nested_query [] None = false.
Proof. vm_compute. reflexivity. Qed.

(* A schedule that uses a claim before it is made is refused. *)
Example nested_shared_rejects_unordered :
  check_shared (map plain_row nested_certificate) (rev nested_schedule) nested_query arrow_marks None = false.
Proof. vm_compute. reflexivity. Qed.

(* Formers with an index: BREP at ℕ = μ(N : ⋆, z : A → N, s : N → N) over
   (A : ⋆), as in Kernel.BrepExamples. Row 7 is the declaration, row 8 is
   ∀(var 0) = N A, row 10 is zero = Λ(var 2) : A → N A. *)
Definition b_all_1 := brep (mk_brep b_all 0 1 1).
Definition b_lam_1 := brep (mk_brep b_lam 1 1 1).
Definition nat_rows : list srow :=
  [plain_row (ordinary_row item_empty);
   plain_row (ordinary_row (item_extend 1 rstar));
   plain_row (ordinary_row (item_var 0));
   plain_row (ordinary_row (item_var 1));
   plain_row (ordinary_row (item_extend 2 rstar));
   plain_row (ordinary_row (item_extend 5 (rarr rstar 3 4)));
   plain_row (ordinary_row (item_extend 6 (rarr rstar 4 4)));
   indexed_row b_all_1 [dp_ctx 7 []] [3];
   plain_row (ordinary_row (item_var 2));
   indexed_row b_lam_1 [dp_ctx 2 []; dp_ctx 7 []; dp_sub [3]; dp_tm 3; dp_tm 9] [3]].
Definition nat_query := {| query_ctx := 2; query_term := 10; query_ty := rarr rstar 3 8 |}.
Definition nat_claims : list kaction :=
  [kcheck_context true 1 1; kcheck_context true 1 2;
   kcheck_claim true 1 2 3 rstar; kcheck_claim true 1 2 8 rstar;
   kcheck_claim true 1 2 10 (rarr rstar 3 8)].

(* Premises checked at each use. *)
Example nat_shared_accepted : check_shared nat_rows nat_claims nat_query [] None = true.
Proof. vm_compute. reflexivity. Qed.

(* Premises checked once, at the formers' generic worlds. *)
Example nat_shared_premises_once :
  check_shared nat_rows
    (kcheck_premises b_all_1 [dp_ctx 7 []] ::
     kcheck_premises b_lam_1 [dp_ctx 2 []; dp_ctx 7 []; dp_sub [3]; dp_tm 3; dp_tm 9] :: nat_claims)
    nat_query [] None = true.
Proof. vm_compute. reflexivity. Qed.

(* zero is not a map N A → N A. *)
Example nat_shared_wrong_type :
  check_shared nat_rows (removelast nat_claims ++ [kcheck_claim true 1 2 10 (rarr rstar 8 8)])
    {| query_ctx := 2; query_term := 10; query_ty := rarr rstar 8 8 |} [] None = false.
Proof. vm_compute. reflexivity. Qed.

(* With body var 0, which is A itself and not a map A → N, Λ is refused. *)
Definition nat_rows_bad : list srow :=
  removelast nat_rows ++
  [indexed_row b_lam_1 [dp_ctx 2 []; dp_ctx 7 []; dp_sub [3]; dp_tm 3; dp_tm 3] [3]].
Example nat_shared_wrong_body : check_shared nat_rows_bad nat_claims nat_query [] None = false.
Proof. vm_compute. reflexivity. Qed.
