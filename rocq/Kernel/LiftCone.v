From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith GrayMarks DesArity DesHeads Kernel.Rules Kernel.Brep
  Kernel.Full Kernel.Sub Kernel.Cones Kernel.BrepPhi Kernel.Lift.
Import ListNotations.

(* Rows whose body is a tuple (ledger S88(c); notes/one-lifting-rule.md).

   Kernel/Lift.v's [row] has one target X and one restriction r : U → X. BREP
   at a general Φ (Kernel/BrepPhi.v) restricts to a cone: its body is a tuple
   over a cone context, and it has one comparison per component, each typed
   with the earlier ones in scope. A [shape] is either of the two:
     one X r      the body is one map W → X, stated by has_item (Lift.v's form);
     many F C T   the body is a substitution into the cone context F W, stated by
                  has_ctx and has_sub; C and T give the context and the type of
                  the comparison at component j.
   [of_row] embeds Lift.v's rows as [one], and the records built from it are
   Lift.v's records on the nose (one_* below), so the theorems of Lift.v hold
   through this file unchanged. At [many] the records are BrepPhi's g_lam and
   g_beta (phi_lift_map, phi_compare_map). Cells at [many] (g_lam_cell) and a
   telescope source (for G-abs and tr) are not here yet. *)

Section Cone.
Context {K : Type}.

Inductive shape :=
| one (target restrict : Tm K)
| many (cone : Tm K -> Ctx K)
       (cmp_ctx : Tm K -> Tm K -> Sub K -> nat -> Ctx K)
       (cmp_ty : Tm K -> Tm K -> Sub K -> nat -> Ty K).

Record grow := {
  g_over : Ctx K; g_over_marks : marks;
  g_above : Ctx K; g_above_marks : marks;
  g_apex : Tm K;
  g_first : nat;
  g_shape : shape;
  g_admits : Tm K -> Sub K -> list (premise K);
  g_inv_only : bool
}.

Definition single (h : Tm K) : Sub K := sub_extend sub_empty h.
Definition the_body (b : Sub K) : Tm K := sub_lookup K b 0.

Definition of_row (r : row (K:=K)) : grow := {|
  g_over := over r; g_over_marks := over_marks r; g_above := above r; g_above_marks := above_marks r;
  g_apex := apex r; g_first := first r; g_shape := one (target r) (restrict r);
  g_admits := fun W b => admits r W (the_body b); g_inv_only := inv_only r |}.

Definition body_premises (r : grow) (W : Tm K) (b : Sub K) : list (premise K) :=
  match g_shape r with
  | one X _ => [has_item (g_above r) (g_above_marks r) (S (g_first r)) (arr star W X) [] false]
  | many F _ _ => [has_ctx (F W) (g_above_marks r);
                   has_sub (g_above r) (g_above_marks r)
                     (sub_of_list (sub_terms b) (id_sub_n K (len (g_above r)))) (F W) []]
  end.

Definition glift_map (r : grow) (W : Tm K) (b : Sub K) : rule K :=
  plain_rule (len (g_over r)) (g_over r) (g_over_marks r) (arr star W (g_apex r))
    ([has_ctx (g_over r) (g_over_marks r); has_tm (g_over r) (g_over_marks r) (g_apex r) star [];
      has_item (g_over r) (g_over_marks r) (g_first r) star [] false] ++ body_premises r W b ++ g_admits r W b)
    no_verdict false.

(* The comparison at component j; a [one] row has only j = 0. *)
Definition gcompare_map (r : grow) (N W : Tm K) (b : Sub K) (j : nat) : rule K :=
  match g_shape r with
  | one X R =>
      plain_rule (len (g_over r)) (g_above r) (g_above_marks r)
        (arr (arr star W X) (comp W (g_apex r) N X R) (the_body b))
        [has_ctx (g_over r) (g_over_marks r); has_tm (g_over r) (g_over_marks r) N (arr star W (g_apex r)) []]
        inv_verdict false
  | many _ C T =>
      plain_rule (len (g_over r)) (g_above r) (g_above_marks r) (T N W b j)
        [has_ctx (g_over r) (g_over_marks r); has_tm (g_over r) (g_over_marks r) N (arr star W (g_apex r)) [];
         has_ctx (C N W b j) (g_above_marks r)]
        inv_verdict false
  end.

(* Lift.v's rows are the case [one], literally. *)
Theorem one_lift_map (r : row (K:=K)) W h : glift_map (of_row r) W (single h) = lift_map r W h.
Proof. reflexivity. Qed.
Theorem one_compare_map (r : row (K:=K)) N W h : gcompare_map (of_row r) N W (single h) 0 = compare_map r N W h.
Proof. reflexivity. Qed.
End Cone.

(* BREP at a general Φ as a [many] row *)
Section Phi_row.
Context {K : Type} (phi : phi_name -> K) (eqbK : K -> K -> bool).

Definition phi_U E ms Θ θ fsd q (v : Sub K) : Tm K :=
  former (phi (mk_phi g_all 0 q 0)) (d_ctx E ms (d_ctx Θ [] (d_sub θ fsd))) v.
Definition phi_lam_ix P ns E ms Θ tms θ v W c fsd : Data K :=
  d_ctx P ns (d_ctx E ms (d_ctx Θ tms (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))).

Definition phi_grow (fs : fillers (K:=K)) P ns q E ms Θ tms θ fsd (v : Sub K) : grow := {|
  g_over := P; g_over_marks := ns;
  g_above := instantiate P q v E; g_above_marks := ns ++ shift_marks (len P) q ms;
  g_apex := phi_U E ms Θ θ fsd q v;
  g_first := 0;
  g_shape := many
    (fun W => phi_ext eqbK fs Θ (compose K θ (model P q v E)) W (instantiate P q v E))
    (fun L W c j =>
       let md := model P q v E in
       let legs := upto (S j) (fun t => leg_phi phi E ms Θ θ fsd q t md) (len Θ) in
       let args := beta_args (sub_terms (compose K θ md)) W (phi_U E ms Θ θ fsd q v) L legs (sub_terms c) in
       let ix := phi_lam_ix P ns E ms Θ tms θ v W c fsd in
       let βs := upto j (fun t => former (phi (mk_phi g_beta (len P) q t)) ix
                                   (id_sub_n K (len (instantiate P q v E)))) (len Θ) in
       beta_ext eqbK fs Θ args (instantiate P q v E) (S j))
    (fun L W c j =>
       let md := model P q v E in
       let legs := upto (S j) (fun t => leg_phi phi E ms Θ θ fsd q t md) (len Θ) in
       let args := beta_args (sub_terms (compose K θ md)) W (phi_U E ms Θ θ fsd q v) L legs (sub_terms c) in
       let ix := phi_lam_ix P ns E ms Θ tms θ v W c fsd in
       let βs := upto j (fun t => former (phi (mk_phi g_beta (len P) q t)) ix
                                   (id_sub_n K (len (instantiate P q v E)))) (len Θ) in
       subst_ty (t_cell eqbK fs Θ j) (args βs));
  g_admits := fun _ _ => [];
  g_inv_only := false |}.

Definition phi_ok fs q E ms Θ θ (v c : Sub K) :=
  phi_decl eqbK q E ms Θ θ fs && Nat.eqb (sub_len K v) q && Nat.eqb (sub_len K c) (len Θ).

Theorem phi_lift_map P ns q E ms Θ tms θ fsd fs v W c j : read_fillers fsd = Some fs ->
  phi_ok fs q E ms Θ θ v c = true ->
  phi_rule phi eqbK (mk_phi g_lam (len P) q j) (phi_lam_ix P ns E ms Θ tms θ v W c fsd) =
  Some (glift_map (phi_grow fs P ns q E ms Θ tms θ fsd v) W c).
Proof.
  intros rf ok. unfold phi_ok in ok. rewrite !andb_true_iff in ok. destruct ok as [[d l] n].
  cbn [phi_rule phi_lam_ix g_kind g_q g_p g_j]. rewrite rf, d, l, n, Nat.eqb_refl. reflexivity.
Qed.

Theorem phi_compare_map P ns q E ms Θ tms θ fsd fs v W c j : read_fillers fsd = Some fs ->
  phi_ok fs q E ms Θ θ v c = true -> low_dim Θ = true -> t_pure eqbK fs Θ = true -> j < len Θ ->
  let ix := phi_lam_ix P ns E ms Θ tms θ v W c fsd in
  phi_rule phi eqbK (mk_phi g_beta (len P) q j) ix =
  Some (gcompare_map (phi_grow fs P ns q E ms Θ tms θ fsd v)
          (former (phi (mk_phi g_lam (len P) q 0)) ix (id_sub_n K (len P))) W c j).
Proof.
  intros rf ok ld tp lt ix. unfold phi_ok in ok. rewrite !andb_true_iff in ok. destruct ok as [[d l] n].
  cbn [phi_rule phi_lam_ix ix g_kind g_q g_p g_j]. rewrite rf, d, ld, tp, l, n, Nat.eqb_refl.
  apply Nat.ltb_lt in lt. rewrite lt. reflexivity.
Qed.
End Phi_row.
