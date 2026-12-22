From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks GrayMarksSubst DesArity DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Definitions Kernel.Brep Kernel.BrepNatural Kernel.EndsIota Kernel.Full.
Import ListNotations.

(* (FULL-mark), the clause of the mark judgment (spec 06 §6.8): c(p) has the
   marks ms of Full(L; x. c ms) for every point p : ⊤ → L that ends in that
   Full's ι. "Ends in ι" is read off the syntax: p is a composite u ; v whose
   last factor v is ι or itself such a composite, any bracketing, and an
   identity last factor 1 is skipped (u ; 1 ends where u does). The domain of
   p, the first object of its composite, must be the ⊤ of the index; without
   that check the clause is unsound at c(x) = x.

   The hook searches the subterms of a term for such a p. It enters the
   arguments of a former only when the former has a rule at its index
   ([known]); the arguments of an opaque definition are not entered, because
   unfolding may drop them. With that, the marks it gives are stable under
   substitution and unfolding (hook_stable, hook_natural): this file proves
   both for the cell hook and the object case ([full_extra], the grpd grades
   among ms, for Kernel/ObjectGrades.v). *)

Section Mark.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (full : full_name -> K) (as_full : K -> option full_name) (is_top : Tm K -> bool).
Hypothesis as_full_sound : forall k n, as_full k = Some n -> k = full n.
(* A former that has a rule at this index *)
Context (known : K -> Data K -> bool).
Hypothesis eqb_refl : forall k, eqb_const sig k k = true.

Local Abbreviation eqtm := (eqb_tm K (eqb_const sig)).
Local Abbreviation eqty := (eqb_ty K (eqb_const sig)).
Local Abbreviation eqctx := (eqb_ctx K (eqb_const sig)).

Definition is_iota k := match k with f_iota => true | _ => false end.
Definition full_iota (n : full_name) := is_iota (f_kind n).
Local Abbreviation ends := (ends sig as_full full_iota known).
Local Abbreviation domain := (domain sig).
Local Abbreviation candidates := (candidates sig known).

(* The parameters, the ⊤ and the property of a FULL index *)
Definition base_parts (ix : Data K) : option (Ctx K * Tm K * Tm K) :=
  match ix with
  | d_ctx P _ (d_tm T (d_tm _ (d_ty _ (d_tm c _)))) => Some (P, T, c)
  | _ => None
  end.

(* The marks that t gets from the candidate point p *)
Definition marks_at (t p : Tm K) : list mark :=
  match ends p, domain p with
  | Some (n, ix, s0), Some a =>
      match base_parts ix with
      | Some (P, T, c) =>
          if is_top T && Nat.eqb (sub_len K s0) (len P) && tm_scoped (len P) T && tm_scoped (S (len P)) c &&
             eqtm a (subst_tm K T s0) && eqtm t (subst_tm K c (sub_extend s0 p))
          then f_marks n else []
      | None => []
      end
  | _, _ => []
  end.

Definition full_marks (t : Tm K) : list mark := flat_map (marks_at t) (candidates t).
Definition verdict_of (ms : list mark) : verdict :=
  {| jinv := existsb (mark_eqb inv) ms; jps := existsb (mark_eqb ps_mark) ms |}.
Definition full_cells (t : Tm K) (_ : Ty K) : verdict := verdict_of (full_marks t).
Definition grades_of (ms : list mark) : list nat :=
  flat_map (fun m => match m with grpd g => [g] | _ => [] end) ms.
Definition full_extra (_ : marks) (t : Tm K) : list nat := grades_of (full_marks t).

Section Subst.
Context (r : Sub K).
Lemma marks_at_subst t p m : In m (marks_at t p) -> In m (marks_at (subst_tm K t r) (subst_tm K p r)).
Proof.
  unfold marks_at. destruct (ends p) as [[[n ix] s0]|] eqn:e; [|intros []].
  destruct (domain p) as [a|] eqn:d; [|intros []].
  rewrite (ends_subst sig as_full full_iota known r p n ix s0 e), (domain_subst sig r p a d).
  destruct (base_parts ix) as [[[P T] c]|] eqn:b; [|intros []].
  destruct (is_top T && Nat.eqb (sub_len K s0) (len P) && tm_scoped (len P) T && tm_scoped (S (len P)) c &&
            eqtm a (subst_tm K T s0) && eqtm t (subst_tm K c (sub_extend s0 p))) eqn:ok; [|intros []].
  intros here. repeat rewrite andb_true_iff in ok.
  destruct ok as [[[[[top size] Ts] cs] ea] et].
  apply Nat.eqb_eq in size.
  apply (proj1 (proj2 (syntax_eqb_sound K _ (eqb_const_sound sig)))) in ea, et. subst a t.
  rewrite top, compose_length, size, Nat.eqb_refl, Ts, cs. cbn [andb].
  rewrite <- size in Ts, cs.
  rewrite (subst_tm_assoc T s0 r (scoped_bool sig _ _ Ts)).
  rewrite (subst_tm_assoc c (sub_extend s0 p) r (scoped_bool sig _ _ cs)). cbn [compose].
  now rewrite !(proj1 (proj2 (syntax_eqb_refl sig eqb_refl))).
Qed.

Lemma full_marks_subst t m : In m (full_marks t) -> In m (full_marks (subst_tm K t r)).
Proof.
  unfold full_marks. rewrite !in_flat_map. intros (p & here & at_p).
  exists (subst_tm K p r). split; [now apply (candidates_subst sig known r)|now apply marks_at_subst].
Qed.
End Subst.

Lemma verdict_of_incl ms ns : incl ms ns -> verdict_le (verdict_of ms) (verdict_of ns).
Proof.
  intros sub. unfold verdict_of, verdict_le, bool_implies. cbn [jinv jps]. rewrite !existsb_exists.
  split; intros (m & here & e); exists m; split; auto.
Qed.
Lemma grades_of_incl ms ns : incl ms ns -> incl (grades_of ms) (grades_of ns).
Proof.
  intros sub g. unfold grades_of. rewrite !in_flat_map. intros (m & here & e). exists m. split; auto.
Qed.

(* Unfolding *)
Section Unfold.
Context (defs : definitions sig) (bodies : scoped_bodies sig defs).
Hypothesis known_free : forall k ix, known k ix = true -> defs k = None.
Hypothesis known_unfold : forall k ix, known k ix = true -> known k (unfold_data sig defs ix) = true.
Hypothesis top_unfold : forall T, is_top T = true -> is_top (unfold_tm sig defs T) = true.
Local Abbreviation uty := (unfold_ty sig defs).
Local Abbreviation utm := (unfold_tm sig defs).
Local Abbreviation uctx := (unfold_ctx sig defs).
Local Abbreviation usub := (unfold_sub sig defs).
Local Abbreviation udata := (unfold_data sig defs).
Lemma parts_unfold ix P T c : base_parts ix = Some (P, T, c) -> base_parts (udata ix) = Some (uctx P, utm T, utm c).
Proof.
  destruct ix as [|P' ns ix|? ?|? ?|? ?]; try discriminate.
  destruct ix as [|? ? ?|? ?|T' ix|? ?]; try discriminate.
  destruct ix as [|? ? ?|? ?|L ix|? ?]; try discriminate.
  destruct ix as [|? ? ?|A ix|? ?|? ?]; try discriminate.
  destruct ix as [|? ? ?|? ?|c' rest|? ?]; try discriminate.
  now intros [= <- <- <-].
Qed.
Lemma marks_at_unfold t p m : In m (marks_at t p) -> In m (marks_at (utm t) (utm p)).
Proof.
  unfold marks_at. destruct (ends p) as [[[n ix] s0]|] eqn:e; [|intros []].
  destruct (domain p) as [a|] eqn:d; [|intros []].
  rewrite (ends_unfold sig as_full full_iota known defs known_free known_unfold p n ix s0 e), (domain_unfold sig defs p a d).
  destruct (base_parts ix) as [[[P T] c]|] eqn:b; [|intros []].
  rewrite (parts_unfold ix P T c b).
  destruct (is_top T && Nat.eqb (sub_len K s0) (len P) && tm_scoped (len P) T && tm_scoped (S (len P)) c &&
            eqtm a (subst_tm K T s0) && eqtm t (subst_tm K c (sub_extend s0 p))) eqn:ok; [|intros []].
  intros here. repeat rewrite andb_true_iff in ok.
  destruct ok as [[[[[top size] Ts] cs] ea] et].
  apply (proj1 (proj2 (syntax_eqb_sound K _ (eqb_const_sound sig)))) in ea, et. subst a t.
  rewrite (top_unfold T top), u_sub_len, u_len, size, (scoped_unfold sig as_full defs bodies _ _ Ts), (scoped_unfold sig as_full defs bodies _ _ cs). cbn [andb].
  rewrite !(u_subst_tm sig defs bodies). cbn [unfold_sub].
  now rewrite !(proj1 (proj2 (syntax_eqb_refl sig eqb_refl))).
Qed.

Lemma full_marks_unfold t m : In m (full_marks t) -> In m (full_marks (utm t)).
Proof.
  unfold full_marks. rewrite !in_flat_map. intros (p & here & at_p).
  exists (utm p). split; [now apply (candidates_unfold sig known defs known_free known_unfold)|now apply marks_at_unfold].
Qed.
End Unfold.

End Mark.
