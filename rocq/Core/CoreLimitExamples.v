(* Accepted and refused cases of the test of Core/CoreLimit.v, evaluated
   (notes/core-and-points-operations.md §2C). The pasting check is Core's own
   (is_pasting, CaTT's globular one) on pure contexts, and the telescopes are checked by Core's
   checker with the one coherence rule for ≡ (Core/Contract.v, the table of
   Core/ContractExamples.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.ContractExamples Core.Cones Core.CoreLimit.
Import ListNotations.

Definition N := name.
Definition accepts := checks name T 40.
(* |c| : a → b for c : a ≡_A b, the coherence over (poles A, a, b, c) *)
Definition bar (B : Ty N) (a b c : Tm N) : Tm N := let G := generic B in let n := len (poles B) in
  c_ (extend (extend (extend (poles B) G) G) (eqv G (var n) (var (S n)))) (arr G (var n) (var (S n)))
    (sub_extend (sub_extend (sub_extend (boundary B) a) b) c).
(* Parameters: A := var 0 and G := var 1. G is declared a groupoid, A is not. *)
Definition A : Tm N := var 0. Definition G : Tm N := var 1. Definition Y : Tm N := var 2.
Definition grpd (t : Tm N) : bool := eqb_tm N name_eqb t G.
(* Globular: a pure context (no ≡, no former) that Core's pasting check accepts,
   as in globular_accept of Core/Contract.v. is_pasting alone reads ≡ as → and
   a former as var 0. *)
Definition globular (D : Ctx N) : bool := pure_ctx D && is_pasting D.
Definition ok (D : sig) : bool := sig_ok grpd globular D.

(* The core and the k-cores *)
Example core_ok : cone_ok grpd globular (core_cone 1 Y) = true.
Proof. vm_compute. reflexivity. Qed.
Example core2_ok : cone_ok grpd globular (core_cone 2 Y) = true.
Proof. vm_compute. reflexivity. Qed.
Example core3_ok : cone_ok grpd globular (core_cone 3 Y) = true.
Proof. vm_compute. reflexivity. Qed.

(* The other rows of the table in §2C *)
Example tensor_left : ok [e_op (s_tl A s_W)] = true. Proof. vm_compute. reflexivity. Qed.
Example tensor_right : ok [e_op (s_tr s_W A)] = true. Proof. vm_compute. reflexivity. Qed.
Example product : ok [e_op (s_pr A s_W)] = true. Proof. vm_compute. reflexivity. Qed.
Example over_groupoid : ok [e_op (s_pb s_W G A)] = true. Proof. vm_compute. reflexivity. Qed.
(* nested, and operations and cells on X *)
Example nested : ok [e_op (s_tl A (s_pr A s_W)); e_op (s_tr s_X A); e_cell (s_pr A s_X) true] = true.
Proof. vm_compute. reflexivity. Qed.
(* the inversion of every arrow, stated at one arrow of a composable pair *)
Definition pair_ctx : Ctx N := ctx [star; star; arr star (var 0) (var 1); star; arr star (var 1) (var 3)].
Example inv_in_pair : ok [e_op s_W; e_inv pair_ctx 4] = true. Proof. vm_compute. reflexivity. Qed.

(* Refused *)
(* – ×_G A over a G not known to be a groupoid *)
Example over_non_groupoid : ok [e_op (s_pb s_W A G)] = false. Proof. vm_compute. reflexivity. Qed.
(* A ⊔ W: the source A of A → X has neither W nor X *)
Example coproduct : ok [e_op s_W; e_op (s_const A)] = false. Proof. vm_compute. reflexivity. Qed.
(* an operation X × X → X *)
Example binary : ok [e_op s_W; e_op (s_pair s_X s_X)] = false. Proof. vm_compute. reflexivity. Qed.
(* Counterexample 1, the reversed arrow: b_f : y → x for f : x → y, with no
   law. Its source is [I, X], the cotensor by the walking arrow. *)
Example reversed_arrow : ok [e_op s_W; e_op (s_cot (disk 1))] = false. Proof. vm_compute. reflexivity. Qed.
(* Counterexample 2, the inverted loops: t : x → x is to be of type ≡. The
   free loop is not a pasting context. *)
Definition loop_ctx : Ctx N := ctx [star; arr star (var 0) (var 0)].
Example inverted_loops : ok [e_op s_W; e_inv loop_ctx 1] = false. Proof. vm_compute. reflexivity. Qed.
(* two parallel arrows are not a pasting context either *)
Definition par_ctx : Ctx N := ctx [star; star; arr star (var 0) (var 1); arr star (var 0) (var 1)].
Example inverted_parallel : ok [e_op s_W; e_inv par_ctx 3] = false. Proof. vm_compute. reflexivity. Qed.
(* an inversion at an object *)
Example inverted_object : ok [e_op s_W; e_inv (disk 1) 0] = false. Proof. vm_compute. reflexivity. Qed.
(* a cell of type ≡ in Θ: a well-formed context, and not a pasting context *)
Definition eqv_ctx : Ctx N := ctx [star; star; eqv star (var 0) (var 1)].
Example inverted_eqv : ok [e_op s_W; e_inv eqv_ctx 2] = false. Proof. vm_compute. reflexivity. Qed.
Example eqv_ctx_well_formed : accepts eqv_ctx (var 2) (eqv star (var 0) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* and in a cone: one bad entry refuses the cone *)
Example cone_with_loops : cone_ok grpd globular [(free_grpd, Y); ([e_op s_W; e_inv loop_ctx 1], Y)] = false.
Proof. vm_compute. reflexivity. Qed.

(* The telescopes of the inversions. Over the generic arrow D¹ = (x, y, f):
   c : x ≡ y at level 3 and r : |c| ≡ f at level 4, checked by Core. *)
Definition tele_of (Θ : Ctx N) (t : nat) : Ctx N := match inv_tele bar Θ t with Some T => T | None => empty end.
Definition last_ty (T : Ctx N) : Ty N := match T with extend _ B => B | empty => star end.
Example grpd_entries_ok : accepts (tele_of (disk 1) 2) (var 4) (last_ty (tele_of (disk 1) 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma grpd_entries_wf : ok_ctx name T (tele_of (disk 1) 2).
Proof. exact (fst (checks_sound _ _ 40 _ _ _ grpd_entries_ok)). Qed.
(* At the generic 2-cell, D² = (x, y, f, g, α) *)
Example grpd2_entries_ok : accepts (tele_of (disk 2) 4) (var 6) (last_ty (tele_of (disk 2) 4)) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: an arrow x → y where c : x ≡ y is asked *)
Definition arrow_tele : Ctx N :=
  ctx [star; star; arr star (var 0) (var 1); arr star (var 0) (var 1);
       eqv (arr star (var 0) (var 1)) (bar star (var 0) (var 1) (var 3)) (var 2)].
Example arrow_in_place_refused : accepts arrow_tele (var 4) (last_ty (tele_of (disk 1) 2)) = false.
Proof. vm_compute. reflexivity. Qed.
(* The test is not well-formedness: the inversion over the free loop is a
   well-formed telescope, and the test refuses it (inverted_loops). *)
Example loop_entries_well_formed : accepts (tele_of loop_ctx 1) (var 3) (last_ty (tele_of loop_ctx 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* What the two counterexamples rest on, for free categories on finite
   graphs: gluing two pieces gives a composite that is not a cell of either
   piece. An arrow is an edge (source, target), a cell of the free category a
   composable list of edges. *)
Definition edge := (nat * nat)%type.
Fixpoint path (g : list edge) (x : nat) (p : list edge) (y : nat) : Prop := match p with
  | [] => x = y
  | e :: p => In e g /\ fst e = x /\ path g (snd e) p y end.
(* In a graph with one edge between different vertices, every non-empty path is that edge. *)
Lemma one_edge_paths a b x p y : a <> b -> path [(a, b)] x p y -> p = [] \/ p = [(a, b)].
Proof.
  intros ne. destruct p as [|e p]; [auto|]. cbn. intros (i & ex & rest). right.
  destruct i as [<-|[]]. destruct p as [|e' p]; [reflexivity|]. exfalso.
  destruct rest as ([<-|[]] & e2 & _). cbn in e2. congruence.
Qed.
(* Inverted loops: f : 0 → 1 and g : 1 → 0 have no non-empty loops, and their
   gluing has g f. So the gluing has a loop to invert that the pieces do not. *)
Lemma pieces_have_no_loops a b x p : a <> b -> path [(a, b)] x p x -> p = [].
Proof.
  intros ne h. destruct (one_edge_paths a b x p x ne h) as [->| ->]; auto.
  cbn in h. destruct h as (_ & e & ->). cbn in e. congruence.
Qed.
Example glued_loop : path [(0, 1); (1, 0)] 0 [(0, 1); (1, 0)] 0.
Proof. cbn. tauto. Qed.
(* Reversed arrow: in [2], glued from f : 0 → 1 and g : 1 → 2 at 1, the
   composite g f : 0 → 2 is a cell, and neither piece has a cell of length 2.
   So S([2]) has b_{gf}, which no b over a piece gives. *)
Lemma pieces_have_no_composites a b x p y : a <> b -> path [(a, b)] x p y -> length p <= 1.
Proof. intros ne h. destruct (one_edge_paths a b x p y ne h) as [->| ->]; cbn; lia. Qed.
Example glued_composite : path [(0, 1); (1, 2)] 0 [(0, 1); (1, 2)] 2 /\ length [(0, 1); (1, 2)] = 2.
Proof. cbn. tauto. Qed.
