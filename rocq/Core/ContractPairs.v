(* Several contractions in a row. A context that ends in m pairs (y, c), each c between its y
   and a term over the entries before y, is contracted from the last pair to the first by m
   uses of (con). The term is given by one value over the entries before the pairs, at the
   type with each y at its term and each c at refl ([con_pairs_ok]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractDeep Core.ContractInduction Core.InductionEvery Core.ContractPoint.

Section Pairs.
Context {K : Type} (cell : coh_name -> K) (same : K -> K -> bool).
Local Notation start := (start cell).
(* What is before the last m pairs, and the substitution that contracts them *)
Fixpoint pairs_at (m : nat) (D : Ctx K) : option (Ctx K * Sub K) := match m with
  | 0 => Some (D, ids (len D))
  | S m => match contractible same D with
    | Some (P, B, u) => match pairs_at m P with Some (G, k) => Some (G, compose (start P B u) k) | None => None end
    | None => None end end.
Fixpoint con_pairs (m : nat) (D : Ctx K) (C : Ty K) (p : Tm K) : Tm K := match m with
  | 0 => p
  | S m => match contractible same D with
    | Some (P, B, u) => con cell false D C (sub_extend (ids (len D)) (con_pairs m P (subst_ty C (start P B u)) p))
    | None => p end end.
End Pairs.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Local Notation same := (same_name K T).
Hypothesis rows : forall c ix r, coh_rows cell same c ix = Some r -> deep_index cell same c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same k k = true.
Local Notation start := (start cell).

(* The terms that the y are contracted to are typed over the entries before *)
Fixpoint pairs_ok (m : nat) (D : Ctx K) : Type := match m with
  | 0 => unit
  | S m => match contractible same D with Some (P, B, u) => (ok_tm K T P u B * pairs_ok m P)%type | None => unit end end.
Theorem con_pairs_ok m : forall D C p G k, pairs_at cell same m D = Some (G, k) -> ok_ctx K T D -> last_ctx D = true -> pairs_ok m D -> is_star C = false -> ok_ty K T D C ->
  ok_tm K T G p (subst_ty C k) -> ok_tm K T D (con_pairs cell same m D C p) C.
Proof.
  induction m as [|m IH]; intros D C p G k e wD lD oD sC dC dp; cbn [pairs_at con_pairs pairs_ok] in *.
  - injection e as <- <-. now rewrite (proj1 (subst_ids _)) in dp.
  - destruct (contractible same D) as [[[P B] u]|] eqn:r; [|discriminate]. destruct (pairs_at cell same m P) as [[G0 k0]|] eqn:e0; [|discriminate]. injection e as <- <-.
    destruct oD as [du oP]. destruct (contractible_sound same (same_name_sound K T) _ _ _ _ r) as [iu [d ->]].
    assert (facts : ok_ctx K T P * ok_ty K T P B * (last_ctx P = true) * (last_gaps B = true)).
    { unfold pair_ctx in wD, lD. cbn [last_ctx] in lD. apply andb_true_iff in lD as [lD _]. apply andb_true_iff in lD as [lP lB].
      inversion wD as [|? ? w1 t1]; subst. inversion w1; subst. now repeat split. }
    destruct facts as [[[wP dB] lP] lB].
    assert (r1 : ok_tm K T P (refl_ cell B u) (eqv B u u)) by exact (refl_typed_at cell T P B u (refl_any cell T rows name_refl P B dB lB) (last_low B lB) dB du).
    assert (ds : ok_sub K T P (start P B u) (pair_ctx d P B u)) by now apply point_sub.
    assert (dC0 := ty_subst K T _ _ _ ds (ctx_scope K T _ wD) _ dC).
    set (D := pair_ctx d P B u) in *. set (q := con_pairs cell same m P (subst_ty C (start P B u)) p). pose proof (ty_scope K T _ _ dC) as iC.
    assert (same_C : subst_ty C (sub_extend (ids (len D)) q) = C) by (rewrite (proj1 unused) by (now rewrite ids_len); apply (subst_ids (len D))).
    assert (dq : ok_tm K T P q (subst_ty C (start P B u))).
    { apply (IH _ _ _ G0 k0 e0); auto; [now destruct C|]. now rewrite (proj1 assoc) by (rewrite start_len; exact iC). }
    assert (r2 : ok_tm K T D (con cell false D C (sub_extend (ids (len D)) q)) (subst_ty C (sub_extend (ids (len D)) q))); [|now rewrite same_C in r2].
    apply (con_ok cell T (fun co ix r0 h => rows (con_name co) ix r0 h eq_refl) name_refl); auto.
    assert (over : ok_tm K T D q (subst_ty C (start P B u))) by (unfold D, pair_ctx in *; inversion wD; subst; apply wk_tm; [assumption|]; now apply wk_tm).
    constructor; [now apply ids_into|]. unfold point_ty. rewrite <- (proj1 (subst_ids (len D))) in over. exact over.
Qed.
End Typed.
