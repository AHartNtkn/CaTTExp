(* The comma point used by directed transport over ⋆ (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyCommaTransportTemplate FibrationCommaFormation PasteSubstitution
  Presupposition ProductProjectionTyping PullbackFormation PullbackSquarePastingLaws
  SubstitutionJudgment.
Import ListNotations.

Local Definition point_parameters v s :=
  let i := var in
  [star; star; star; maps [i 0] (i 1); maps [i 0] (i 2);
   maps [i 1] (i 2); maps [i 1] (i 2);
   eqT (maps [i 0] (i 2)) (i 4) (thenm (i 0) (i 1) (i 2) (i 3) (i 5));
   oriented_map_cell To v s (i 1) (i 2) (i 5) (i 6)].

Definition full_star_comma_point_arrow v s P S_ X z ep u w c r :=
  let i := var in
  gencoh (point_parameters v s)
    (arrv v s (i 0) (i 2) (i 4) (thenm (i 0) (i 1) (i 2) (i 3) (i 6)))
    [P; S_; X; z; ep; u; w; c; r].

(* [u] and [w] are the source and target of family transport, in
   variance order. The stored arrow goes from w to u in the Cart case. *)
Definition full_star_comma_point v s E X p S_ u w r : list tm :=
  let B := pull_sg E S_ X p u in
  let P := gen B 0 in let e := gen B 1 in let z := gen B 2 in
  let phi := full_star_comma_point_arrow v s P S_ X z (thenm P E X e p) u w (gen B 3) r in
  [phi; thenm P S_ X z w; e; P].

Lemma full_star_comma_point_transport v s G S_ X u w r :
  let F := Fam v s G in
  let E := fam_total F in let p := fam_map F in
  let P := pull E S_ X p u in let Q := comma_sg v s E X p in
  fst_ (comma_pair F S_ X To u w r) =
  thenm P (gen Q 0) E (lft Q (full_star_comma_point v s E X p S_ u w r) 0) (part_of G 2).
Proof. destruct v; reflexivity. Qed.

Lemma full_star_comma_point_arrow_typed Σ Γ v s P S_ X z ep u w c r :
  derivable Σ (j_tm Γ P star) -> derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ z (maps [P] S_)) ->
  derivable Σ (j_tm Γ ep (maps [P] X)) -> derivable Σ (j_tm Γ u (maps [S_] X)) ->
  derivable Σ (j_tm Γ w (maps [S_] X)) ->
  derivable Σ (j_tm Γ c (eqm P X ep (thenm P S_ X z u))) ->
  derivable Σ (j_tm Γ r (oriented_map_cell To v s S_ X u w)) ->
  derivable Σ (j_tm Γ (full_star_comma_point_arrow v s P S_ X z ep u w c r)
    (arrv v s P X ep (thenm P S_ X z w))).
Proof.
  intros P_type S_type X_type z_type ep_type u_type w_type c_type r_type.
  set (A := arrv v s (var 8) (var 6) (var 4) (thenm (var 8) (var 7) (var 6) (var 5) (var 2))).
  set (args := [r; c; w; u; ep; z; X; S_; P]).
  assert (result : A[^args] = arrv v s P X ep (thenm P S_ X z w)).
  { destruct v; reflexivity. }
  rewrite <- result.
  destruct v;
    first [change (derivable Σ (j_tm Γ (coh (tel_ctx (point_parameters Cocart s)) A args) (A[^args])))
          |change (derivable Σ (j_tm Γ (coh (tel_ctx (point_parameters Cart s)) A args) (A[^args])))];
    apply (checked_pasting_coherence _ _ _ _ _ 28 22).
  1,2,4,5: destruct s; vm_compute; reflexivity.
  all: unfold args, point_parameters; destruct s;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ P_type).
Qed.

Theorem full_star_comma_point_typed Σ Γ v s E X p S_ u w r :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ u (maps [S_] X)) -> derivable Σ (j_tm Γ w (maps [S_] X)) ->
  derivable Σ (j_tm Γ r (oriented_map_cell To v s S_ X u w)) ->
  let P := gen (pull_sg E S_ X p u) in
  let Q := gen (comma_sg v s E X p) in
  let point := full_star_comma_point v s E X p S_ u w r in
  let m := lft (comma_sg v s E X p) point 0 in
  derivable Σ (j_tm Γ m (maps [P 0] (Q 0))) /\
  derivable Σ (j_tm Γ (cone_beta (comma_sg v s E X p) point 1)
    (eqm (P 0) E (thenm (P 0) (Q 0) E m (Q 1)) (P 1))) /\
  derivable Σ (j_tm Γ (cone_beta (comma_sg v s E X p) point 2)
    (eqm (P 0) X (thenm (P 0) (Q 0) X m (Q 2)) (thenm (P 0) S_ X (P 2) w))).
Proof.
  intros checked E_type X_type S_type p_type u_type w_type r_type P Q point m.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type u_type) as P_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type u_type) as e_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type u_type)
    as [z_type c_type].
  pose proof (thenm_typed _ _ _ _ _ _ _ P_type S_type X_type z_type w_type) as f_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ P_type E_type X_type e_type p_type) as ep_type.
  pose proof (full_star_comma_point_arrow_typed _ _ _ _ _ _ _ _ _ _ _ _ _ P_type S_type X_type z_type ep_type
    u_type w_type c_type r_type) as phi_type.
  exact (fibration_comma_lift_typed _ _ _ _ _ _ _ _ _ _ _ checked E_type X_type p_type
    P_type e_type f_type phi_type).
Qed.
