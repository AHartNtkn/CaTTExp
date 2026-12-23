(* Cones and filler tables: what passes and what is refused *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Cones Core.Fillers.
From CaTTExp Require Core.ContractExamples.
Import ListNotations.
Local Notation K := ContractExamples.name. Local Notation eqbK := ContractExamples.name_eqb.
Definition T := ContractExamples.T.

Definition ctx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition subs (ts : list (Tm K)) := fold_left (@sub_extend K) ts sub_empty.
Definition obs x y : Ty K := arr star (var x) (var y).
Definition wh := @whisker K.
Definition fuel_ := check_premises K T 9.
Definition typed_ctx := check_ctx K T fuel_.
Definition type_in G t := match infer K T fuel_ G t with Some A => A | None => star end.
(* The whole test: the table, its premises, and the cone over the diagram *)
Definition typed_table Θ fs := fuel_ (table_premises eqbK Θ fs).
Definition passes Θ fs := table_ok eqbK Θ fs && (typed_table Θ fs && typed_ctx (cone_ctx eqbK fs Θ)).

(* The arrow, and a 2-cell: no composite boundary, so no filler *)
Example arrow_cone : passes (ctx [star; star; obs 0 1]) [] = true. Proof. vm_compute. reflexivity. Qed.
Example cell_cone : passes (ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3)]) [] = true. Proof. vm_compute. reflexivity. Qed.

(* Θ = (x, y, z, f, g, h, τ : f ∗₀ g ⇒ h) needs the filler for the composite
   Q = (a, b, u, c, v), B = a → c: p_c ⇒ p_a ∗₀ (u ∗₀ v), which is
   p_v ∗₁ (p_u ∗₀ v) ∗₁ assoc⁻¹. In the cone over Q: a 0, b 1, u 2, c 3, v 4,
   apex 5, p_a 6, p_b 7, p_u 8, p_c 9, p_v 10. *)
Definition Qc := @wh_ctx_of K 0 0.
Definition Bc := @wh_ty K 0 0.
Definition CQ := cone_ctx eqbK [] Qc.
Definition tyQ := type_in CQ.
Definition RW := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); star; obs 1 5].
Definition rw_ty : Ty K := arr (obs 0 5) (wh 0 0 (obs 0 1) (var 2) (obs 1 5) (var 6)) (wh 0 0 (obs 0 1) (var 3) (obs 1 5) (var 6)).
Definition puv := coh RW rw_ty (subs [var 5; var 1; var 7; wh 0 0 (obs 5 0) (var 6) (obs 0 1) (var 2); var 8; var 3; var 4]).
Definition Q3 := ctx [star; star; obs 0 1; star; obs 1 3; star; obs 3 5].
Definition c01 := wh 0 0 (obs 0 1) (var 2) (obs 1 3) (var 4).
Definition c12 := wh 0 0 (obs 1 3) (var 4) (obs 3 5) (var 6).
Definition assoc_inv_ty : Ty K := arr (obs 0 5) (wh 0 0 (obs 0 3) c01 (obs 3 5) (var 6)) (wh 0 0 (obs 0 1) (var 2) (obs 1 5) c12).
Definition ainv := coh Q3 assoc_inv_ty (subs [var 5; var 0; var 6; var 1; var 2; var 3; var 4]).
Definition Πc := let s1 := wh 1 0 (tyQ (var 10)) (var 10) (tyQ puv) puv in wh 1 0 (tyQ s1) s1 (tyQ ainv) ainv.
Definition τΘ := ctx [star; star; star; obs 0 1; obs 1 2; obs 0 2; arr (obs 0 2) (wh 0 0 (obs 0 1) (var 3) (obs 1 2) (var 4)) (var 5)].
Example composite_boundary : passes τΘ [(Qc, Bc, Πc)] = true. Proof. vm_compute. reflexivity. Qed.
Example needs_filler : table_ok eqbK τΘ [] = false. Proof. vm_compute. reflexivity. Qed.
Example repeated_entry : table_ok eqbK τΘ [(Qc, Bc, Πc); (Qc, Bc, Πc)] = false. Proof. vm_compute. reflexivity. Qed.
(* p_v : p_c ⇒ p_b ∗₀ v is not a filler. Only the typing of the entry sees it. *)
Example wrong_type_table : table_ok eqbK τΘ [(Qc, Bc, var 10)] = true. Proof. vm_compute. reflexivity. Qed.
Example wrong_type_refused : typed_table τΘ [(Qc, Bc, var 10)] = false. Proof. vm_compute. reflexivity. Qed.

(* An entry for a head that does not occur: 1_x, with p_x ⇒ p_x ∗₀ 1_x. The
   same entry passes where 1_x occurs, Θ = (x, h : x → x, τ : 1_x ⇒ h). *)
Definition Q1 := ctx [star].
Definition B1 : Ty K := obs 0 0.
Definition unit_inv := coh (ctx [star; star; obs 0 1]) (arr (obs 0 1) (var 2) (wh 0 0 (obs 0 1) (var 2) (obs 1 1) (coh Q1 B1 (subs [var 1])))) (subs [var 1; var 0; var 2]).
Example unused_entry : table_ok eqbK τΘ [(Q1, B1, unit_inv); (Qc, Bc, Πc)] = false. Proof. vm_compute. reflexivity. Qed.
Example unused_entry_typed : typed_table τΘ [(Q1, B1, unit_inv); (Qc, Bc, Πc)] = true. Proof. vm_compute. reflexivity. Qed.
Example unit_boundary : passes (ctx [star; obs 0 0; arr (obs 0 0) (coh Q1 B1 (subs [var 0])) (var 1)]) [(Q1, B1, unit_inv)] = true.
Proof. vm_compute. reflexivity. Qed.

(* An entry is checked over its own cone, not only where the diagram uses it.
   Over the loop Θ = (x, f, h : x → x, τ : f ∗₀ f ⇒ h) the three objects of Q are
   one, so an entry that takes p_a for p_b gives the same cone as Πc. *)
Definition loopΘ := ctx [star; obs 0 0; obs 0 0; arr (obs 0 0) (wh 0 0 (obs 0 0) (var 1) (obs 0 0) (var 1)) (var 2)].
Definition puv_wrong := coh RW rw_ty (subs [var 5; var 1; var 6; wh 0 0 (obs 5 0) (var 6) (obs 0 1) (var 2); var 8; var 3; var 4]).
Definition Πw := let s1 q := wh 1 0 (tyQ (var 10)) (var 10) (tyQ puv) q in wh 1 0 (tyQ (s1 puv)) (s1 puv_wrong) (tyQ ainv) ainv.
Example loop : passes loopΘ [(Qc, Bc, Πc)] = true. Proof. vm_compute. reflexivity. Qed.
Example loop_same_cone : eqb_ctx K eqbK (cone_ctx eqbK [(Qc, Bc, Πw)] loopΘ) (cone_ctx eqbK [(Qc, Bc, Πc)] loopΘ) = true.
Proof. vm_compute. reflexivity. Qed.
Example loop_wrong_entry : typed_table loopΘ [(Qc, Bc, Πw)] = false. Proof. vm_compute. reflexivity. Qed.

(* Purity: a former in an entry, and a diagram with an entry at ≡ *)
Example impure_entry : table_ok eqbK τΘ [(Qc, Bc, refl_ ContractExamples.rule_ star (var 0))] = false. Proof. vm_compute. reflexivity. Qed.
Example cell_type_refused : table_ok eqbK (ctx [star; star; eqv star (var 0) (var 1)]) [] = false. Proof. vm_compute. reflexivity. Qed.
