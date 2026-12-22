From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst GrayMarks DesArity DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Definitions Kernel.Brep Kernel.BrepNatural Kernel.GAbs.
Import ListNotations.

(* The rules of Kernel/GAbs.v commute with unfolding (obligation 1 of
   Kernel/Definitions.v), given that ⊤, the fibre and its leg do. *)
Section Natural.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (gabs : gabs_kind -> K) (top : Tm K) (fibre leg : Tm K -> Tm K -> Tm K -> Tm K -> Tm K)
  (defs : definitions sig).
Hypothesis separate : forall k ix r, gabs_rule gabs top fibre leg k ix = Some r -> defs (gabs k) = None.
Hypothesis bodies : scoped_bodies sig defs.

Local Abbreviation uty := (unfold_ty sig defs).
Local Abbreviation utm := (unfold_tm sig defs).
Local Abbreviation uctx := (unfold_ctx sig defs).
Local Abbreviation usub := (unfold_sub sig defs).
Local Abbreviation udata := (unfold_data sig defs).

Hypothesis top_unfold : utm top = top.
Hypothesis fibre_unfold : forall G Y q g, utm (fibre G Y q g) = fibre (utm G) (utm Y) (utm q) (utm g).
Hypothesis leg_unfold : forall G Y q g, utm (leg G Y q g) = leg (utm G) (utm Y) (utm q) (utm g).

Lemma u_gabs k ix s : defs (gabs k) = None -> utm (former (gabs k) ix s) = former (gabs k) (udata ix) (usub s).
Proof. intros free. cbn [unfold_tm]. now rewrite free. Qed.
Lemma u_gabs_ix P ns G Y q Z rest :
  udata (gabs_ix P ns G Y q Z rest) = gabs_ix (uctx P) ns (utm G) (utm Y) (utm q) (utm Z) (udata rest).
Proof. reflexivity. Qed.

Lemma u_ldisk_ty n : uty (ldisk_ty n) = ldisk_ty n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [ldisk_ty unfold_ty]. now rewrite IH. Qed.
Lemma u_ldisk n : uctx (ldisk n) = ldisk n.
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [ldisk unfold_ctx]. rewrite IH, u_ldisk_ty.
  change (ldisk_ty (S n)) with (@arr K (ldisk_ty n) (var (lsrc n)) (var (n + n + 3))).
  rewrite (u_arr0 sig defs), u_ldisk_ty. reflexivity.
Qed.
Lemma u_llift m y : usub (llift m y) = llift m (utm y).
Proof. unfold llift. rewrite (u_subs sig defs), map_app, map_map. reflexivity. Qed.
Lemma u_lwty n : uty (lwty n) = lwty n.
Proof.
  induction n as [|[|m] IH]; [reflexivity|reflexivity|].
  change (lwty (S (S m))) with (@arr K (subst_ty (lwty (S m)) (llift (S m) (var (S m + S m + 2))))
               (coh (ldisk (S m)) (lwty (S m)) (llift (S m) (@var K (S m + S m + 2))))
               (coh (ldisk (S m)) (lwty (S m)) (llift (S m) (@var K (S m + S m + 3))))).
  rewrite (u_arr0 sig defs), !(u_coh sig defs), (u_subst_ty sig defs bodies), IH, u_ldisk, !u_llift. reflexivity.
Qed.
Lemma u_lwhisk_sub L X h W U bnds y :
  usub (lwhisk_sub L X h W U bnds y) = lwhisk_sub L (utm X) (utm h) (utm W) (utm U) (usub bnds) (utm y).
Proof. unfold lwhisk_sub. now rewrite !(u_sub_app sig defs), (u_sub_firstn sig defs), !(u_subs sig defs). Qed.
Lemma u_lwhisk L X h W U bnds y :
  utm (lwhisk L X h W U bnds y) = lwhisk L (utm X) (utm h) (utm W) (utm U) (usub bnds) (utm y).
Proof. unfold lwhisk. rewrite (u_coh sig defs). now rewrite u_ldisk, u_lwty, u_lwhisk_sub. Qed.
Lemma u_lwhisk_ty L X h W U bnds y :
  uty (lwhisk_ty L X h W U bnds y) = lwhisk_ty L (utm X) (utm h) (utm W) (utm U) (usub bnds) (utm y).
Proof. unfold lwhisk_ty. now rewrite (u_subst_ty sig defs bodies), u_lwty, u_lwhisk_sub. Qed.

Ltac free_name k ix :=
  eapply (separate k ix); unfold gabs_rule, gabs_ix; cbv beta iota zeta;
  repeat match goal with H : _ = true |- _ => rewrite H end; reflexivity.

Ltac finish :=
  unfold plain_rule, unfold_rule, base_premises, point_ctx;
  cbn [parameters premises arity arity_marks result declared is_lift shape map app unfold_premise];
  rewrite ?(u_premises_app sig defs), ?(u_cell_premises sig defs); cbn [map app unfold_premise];
  unfold at_head;
  repeat (first [rewrite u_gabs by assumption
                | progress rewrite ?(u_arr sig defs), ?(u_star sig defs), ?(u_var sig defs), ?(u_comp sig defs),
                    ?(u_id_sub sig defs), ?(u_cell_ty sig defs), ?u_lwhisk_ty, ?u_lwhisk,
                    ?(u_sub_lookup sig defs), ?(u_extend sig defs), ?top_unfold, ?fibre_unfold, ?leg_unfold,
                    ?(u_sub_ext sig defs), ?(u_len sig defs), ?u_gabs_ix, ?(u_data_ctx sig defs),
                    ?(u_data_tm sig defs), ?(u_data_sub sig defs), ?(u_data_nil sig defs)]);
  reflexivity.

Theorem gabs_natural k ix r : gabs_rule gabs top fibre leg k ix = Some r ->
  gabs_rule gabs top fibre leg k (udata ix) = Some (unfold_rule sig defs r).
Proof.
  unfold gabs_rule.
  destruct ix as [|P ns ix|? ?|? ?|? ?]; try discriminate. rewrite (u_data_ctx sig defs).
  destruct ix as [|? ? ?|? ?|G ix|? ?]; try discriminate. rewrite (u_data_tm sig defs).
  destruct ix as [|? ? ?|? ?|Y ix|? ?]; try discriminate. rewrite (u_data_tm sig defs).
  destruct ix as [|? ? ?|? ?|q ix|? ?]; try discriminate. rewrite (u_data_tm sig defs).
  destruct ix as [|? ? ?|? ?|Z rest|? ?]; try discriminate. rewrite (u_data_tm sig defs), (u_len sig defs).
  destruct k.
  - destruct rest as [| | |u [| | | |]|]; try discriminate. intros [= <-]. finish.
  - destruct rest as [| | |u [| | | |]|]; try discriminate.
    assert (abs_free : defs (gabs a_abs) = None)
      by free_name a_abs (d_ctx P ns (d_tm G (d_tm Y (d_tm q (d_tm Z (d_tm u d_nil)))))).
    intros [= <-]. finish.
  - destruct rest as [| | | |bnds [| | |al [| | | |]|]]; try discriminate.
    destruct (Nat.eqb (sub_len K bnds) (Nat.div2 (sub_len K bnds) + Nat.div2 (sub_len K bnds)) &&
              Nat.ltb 0 (Nat.div2 (sub_len K bnds))) eqn:lv; [|discriminate].
    do 3 (rewrite ?(u_data_tm sig defs), ?(u_data_sub sig defs), ?(u_data_nil sig defs); cbv beta iota zeta).
    rewrite !(u_sub_len sig defs), lv. intros [= <-]. finish.
  - destruct rest as [| | | |bnds [| | |al [| | | |]|]]; try discriminate.
    destruct (Nat.eqb (sub_len K bnds) (Nat.div2 (sub_len K bnds) + Nat.div2 (sub_len K bnds)) &&
              Nat.ltb 0 (Nat.div2 (sub_len K bnds))) eqn:lv; [|discriminate].
    assert (lift_free : defs (gabs a_lift) = None)
      by free_name a_lift (d_ctx P ns (d_tm G (d_tm Y (d_tm q (d_tm Z (d_sub bnds (d_tm al d_nil))))))).
    do 3 (rewrite ?(u_data_tm sig defs), ?(u_data_sub sig defs), ?(u_data_nil sig defs); cbv beta iota zeta).
    rewrite !(u_sub_len sig defs), lv. intros [= <-]. finish.
Qed.
End Natural.
