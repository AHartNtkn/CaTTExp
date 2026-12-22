From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks GrayMarksSubst DesArity DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Definitions Kernel.Brep Kernel.BrepNatural Kernel.EndsIota Kernel.Full
  Kernel.FullMark Kernel.Sub.
Import ListNotations.

(* (SUB-mark) and (SUB-tail), the clauses of the mark judgment for SUB
   (spec 06 §6.9), as a cell hook:
   - (SUB-mark) a whisker α ▹ v of a level-j cell α of 𝒦(T, –), 1 ≤ j ≤ n,
     where v is the ι of Sub(L; π) or a composite that ends in it (the
     matcher of Kernel/EndsIota.v), gets msⱼ; the domain of α must be the
     ⊤ T of the index. For j > n it gets τ, over any domain (α ▹ v is then
     the image under ι of a cell into Sub above level n, which (SUB-tail)
     marks τ, and whiskering keeps the marks).
   - (SUB-tail) a cell of level j > n of 𝒦(W, Sub(L; π)) gets τ: it is read
     off the cell's type, whose bottom is W → Sub(L; π).
   SUB gives no object marks: Sub(L; π) grpd_{n+1} is withheld, because
   grpd is defined from SUB (ledger S78).
   Not encoded: the left whisker clause, x ▹ (α ▹ v) gets the marks of
   (x ▹ α) ▹ v. The hook then gives fewer marks, never wrong ones.
   Both clauses read only the term and its type, so the marks are stable
   under substitution and unfolding (below). *)

Section Mark.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (sub : sub_name -> K) (as_sub : K -> option sub_name) (is_top : Tm K -> bool).
Context (known : K -> Data K -> bool).
Hypothesis eqb_refl : forall k, eqb_const sig k k = true.

Local Abbreviation eqtm := (eqb_tm K (eqb_const sig)).
Local Abbreviation eqty := (eqb_ty K (eqb_const sig)).
Local Abbreviation eqctx := (eqb_ctx K (eqb_const sig)).

Definition sub_iota (n : sub_name) := match s_kind n with s_iota => true | _ => false end.
Definition sub_form (n : sub_name) := match s_kind n with s_form => true | _ => false end.
Local Abbreviation ends := (ends sig as_sub sub_iota known).
Local Abbreviation iota_head := (iota_head sig as_sub sub_iota known).

Fixpoint sub_first (s : Sub K) : option (Tm K) :=
  match s with
  | sub_empty => None
  | sub_extend sub_empty t => Some t
  | sub_extend r _ => sub_first r
  end.
Definition sub_last (s : Sub K) : option (Tm K) :=
  match s with sub_empty => None | sub_extend _ t => Some t end.
Fixpoint low (A : Ty K) : option (Tm K * Tm K) :=
  match A with
  | star => None
  | arr star s t => Some (s, t)
  | arr B _ _ => low B
  end.

(* The level of a whisker coh D A s, when it is one: D = wctx m, A = wty m *)
Definition whisker_level (D : Ctx K) (A : Ty K) : option nat :=
  let m := Nat.div2 (len D - 3) in
  if eqctx D (wctx m) && eqty A (wty m) && Nat.leb 2 m then Some m else None.

(* (SUB-mark) on α ▹ v at level m = j + 1 of the whisker *)
Definition whisker_marks (t : Tm K) : list mark :=
  match t with
  | coh D A s =>
      match whisker_level D A, sub_first s, sub_last s with
      | Some m, Some W0, Some v =>
          match or_else (iota_head v) (ends v) with
          | Some (n, ix, s0) =>
              let j := m - 1 in
              if Nat.leb j (length (s_levels n)) then
                match ix with
                | d_ctx Q _ (d_tm T (d_tm _ d_nil)) =>
                    if is_top T && Nat.eqb (sub_len K s0) (len Q) && tm_scoped (len Q) T &&
                       eqtm W0 (subst_tm K T s0)
                    then nth (j - 1) (s_levels n) [] else []
                | _ => []
                end
              else s_tail n
          | None => []
          end
      | _, _, _ => []
      end
  | _ => []
  end.

(* (SUB-tail) on a cell of 𝒦(W, Sub) above level n *)
Definition tail_marks (A : Ty K) : list mark :=
  match low A with
  | Some (_, former k ix s0) =>
      match as_sub k with
      | Some n => if sub_form n && known k ix && Nat.ltb (S (length (s_levels n))) (dim K A) then s_tail n else []
      | None => []
      end
  | _ => []
  end.

Definition sub_marks (t : Tm K) (A : Ty K) : list mark := whisker_marks t ++ tail_marks A.
Definition sub_cells (t : Tm K) (A : Ty K) : verdict := verdict_of (sub_marks t A).

Lemma whisker_level_some D A m : whisker_level D A = Some m -> D = wctx m /\ A = wty m.
Proof.
  unfold whisker_level. destruct (eqctx D _ && eqty A _ && _) eqn:ok; [|discriminate].
  intros [= <-]. apply andb_true_iff in ok as [ok _]. apply andb_true_iff in ok as [d a].
  split; [exact (proj1 (proj2 (proj2 (syntax_eqb_sound K _ (eqb_const_sound sig)))) _ _ d)
         |exact (proj1 (syntax_eqb_sound K _ (eqb_const_sound sig)) _ _ a)].
Qed.

(* Substitution *)
Section Subst.
Context (r : Sub K).

Lemma first_subst s t : sub_first s = Some t -> sub_first (compose K s r) = Some (subst_tm K t r).
Proof.
  induction s as [|s IH u]; [discriminate|]. destruct s as [|s' u']; cbn [compose sub_first].
  - now intros [= ->].
  - intros e. apply IH in e. exact e.
Qed.
Lemma last_subst' s t : sub_last s = Some t -> sub_last (compose K s r) = Some (subst_tm K t r).
Proof. destruct s; [discriminate|]. now intros [= ->]. Qed.

Lemma either_subst v x : or_else (iota_head v) (ends v) = Some x ->
  or_else (iota_head (subst_tm K v r)) (ends (subst_tm K v r)) =
  Some (fst (fst x), snd (fst x), compose K (snd x) r).
Proof.
  destruct x as [[n ix] s0]. cbn [fst snd]. unfold or_else.
  destruct (iota_head v) as [[[n' ix'] s']|] eqn:hv.
  - intros [= -> -> ->]. now rewrite (head_subst sig as_sub sub_iota known r v _ _ _ hv).
  - intros e. rewrite (ends_subst sig as_sub sub_iota known r v n ix s0 e).
    now rewrite (ends_no_head sig as_sub sub_iota known _ _ (ends_subst sig as_sub sub_iota known r v n ix s0 e)).
Qed.

Lemma whisker_marks_subst t m : In m (whisker_marks t) -> In m (whisker_marks (subst_tm K t r)).
Proof.
  destruct t as [|D A s| |]; try (intros []). cbn [subst_tm whisker_marks].
  destruct (whisker_level D A) as [lv|]; [|intros []].
  destruct (sub_first s) as [W0|] eqn:f; [|intros []].
  destruct (sub_last s) as [v|] eqn:l; [|intros []].
  rewrite (first_subst s W0 f), (last_subst' s v l).
  destruct (or_else (iota_head v) (ends v)) as [[[n ix] s0]|] eqn:e; [|intros []].
  rewrite (either_subst v _ e). cbn [fst snd].
  destruct (Nat.leb (lv - 1) (length (s_levels n))); [|exact (fun h => h)].
  destruct ix as [|Q qs ix|? ?|? ?|? ?]; try (intros []; fail).
  destruct ix as [|? ? ?|? ?|T ix|? ?]; try (intros []; fail).
  destruct ix as [|? ? ?|? ?|L ix|? ?]; try (intros []; fail).
  destruct ix; try (intros []; fail).
  destruct (is_top T && Nat.eqb (sub_len K s0) (len Q) && tm_scoped (len Q) T && eqtm W0 (subst_tm K T s0)) eqn:ok;
    [|intros []].
  intros here. repeat rewrite andb_true_iff in ok. destruct ok as [[[top size] Ts] ea].
  apply Nat.eqb_eq in size.
  apply (proj1 (proj2 (syntax_eqb_sound K _ (eqb_const_sound sig)))) in ea. subst W0.
  rewrite top, compose_length, size, Nat.eqb_refl, Ts. cbn [andb]. rewrite <- size in Ts.
  rewrite (subst_tm_assoc T s0 r (scoped_bool sig _ _ Ts)).
  now rewrite (proj1 (proj2 (syntax_eqb_refl sig eqb_refl))).
Qed.

Lemma low_subst A x y : low A = Some (x, y) -> low (subst_ty A r) = Some (subst_tm K x r, subst_tm K y r).
Proof.
  induction A as [|B IH a b]; [discriminate|]. destruct B as [|B' a' b']; cbn [low subst_ty].
  - now intros [= -> ->].
  - intros e. apply IH in e. exact e.
Qed.

Lemma tail_marks_subst A m : In m (tail_marks A) -> In m (tail_marks (subst_ty A r)).
Proof.
  unfold tail_marks. destruct (low A) as [[x [| | |k ix s0]]|] eqn:e; try (intros []).
  rewrite (low_subst A _ _ e). cbn [subst_tm]. rewrite (subst_dim sig). exact (fun h => h).
Qed.

Lemma sub_marks_subst t A m : In m (sub_marks t A) -> In m (sub_marks (subst_tm K t r) (subst_ty A r)).
Proof.
  unfold sub_marks. rewrite !in_app_iff.
  intros [h|h]; [left; now apply whisker_marks_subst|right; now apply tail_marks_subst].
Qed.
End Subst.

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

Lemma first_unfold s t : sub_first s = Some t -> sub_first (usub s) = Some (utm t).
Proof.
  induction s as [|s IH u]; [discriminate|]. destruct s as [|s' u']; cbn [unfold_sub sub_first].
  - now intros [= ->].
  - intros e. apply IH in e. exact e.
Qed.
Lemma last_unfold' s t : sub_last s = Some t -> sub_last (usub s) = Some (utm t).
Proof. destruct s; [discriminate|]. now intros [= ->]. Qed.

Lemma either_unfold v x : or_else (iota_head v) (ends v) = Some x ->
  or_else (iota_head (utm v)) (ends (utm v)) = Some (fst (fst x), udata (snd (fst x)), usub (snd x)).
Proof.
  destruct x as [[n ix] s0]. cbn [fst snd]. unfold or_else.
  destruct (iota_head v) as [[[n' ix'] s']|] eqn:hv.
  - intros [= -> -> ->]. now rewrite (head_unfold sig as_sub sub_iota known defs known_free known_unfold v _ _ _ hv).
  - intros e. rewrite (ends_unfold sig as_sub sub_iota known defs known_free known_unfold v n ix s0 e).
    now rewrite (ends_no_head sig as_sub sub_iota known _ _
      (ends_unfold sig as_sub sub_iota known defs known_free known_unfold v n ix s0 e)).
Qed.

Lemma level_unfold D A m : whisker_level D A = Some m -> whisker_level (uctx D) (uty A) = Some m.
Proof.
  intros e. pose proof e as e'. apply whisker_level_some in e' as [-> ->].
  rewrite (u_wctx sig defs), (u_wty sig defs bodies). exact e.
Qed.

Lemma whisker_marks_unfold t m : In m (whisker_marks t) -> In m (whisker_marks (utm t)).
Proof.
  destruct t as [|D A s| |]; try (intros []). rewrite (u_coh sig defs). cbn [whisker_marks].
  destruct (whisker_level D A) as [lv|] eqn:wl; [|intros []]. rewrite (level_unfold D A lv wl).
  destruct (sub_first s) as [W0|] eqn:f; [|intros []].
  destruct (sub_last s) as [v|] eqn:l; [|intros []].
  rewrite (first_unfold s W0 f), (last_unfold' s v l).
  destruct (or_else (iota_head v) (ends v)) as [[[n ix] s0]|] eqn:e; [|intros []].
  rewrite (either_unfold v _ e). cbn [fst snd].
  destruct (Nat.leb (lv - 1) (length (s_levels n))); [|exact (fun h => h)].
  destruct ix as [|Q qs ix|? ?|? ?|? ?]; try (intros []; fail).
  destruct ix as [|? ? ?|? ?|T ix|? ?]; try (intros []; fail).
  destruct ix as [|? ? ?|? ?|L ix|? ?]; try (intros []; fail).
  destruct ix; try (intros []; fail).
  rewrite (u_data_ctx sig defs), !(u_data_tm sig defs), (u_data_nil sig defs).
  destruct (is_top T && Nat.eqb (sub_len K s0) (len Q) && tm_scoped (len Q) T && eqtm W0 (subst_tm K T s0)) eqn:ok;
    [|intros []].
  intros here. repeat rewrite andb_true_iff in ok. destruct ok as [[[top size] Ts] ea].
  apply (proj1 (proj2 (syntax_eqb_sound K _ (eqb_const_sound sig)))) in ea. subst W0.
  rewrite (top_unfold T top), (u_sub_len sig defs), (u_len sig defs), size,
    (scoped_unfold sig as_sub defs bodies _ _ Ts). cbn [andb].
  rewrite (u_subst_tm sig defs bodies).
  now rewrite (proj1 (proj2 (syntax_eqb_refl sig eqb_refl))).
Qed.

Lemma low_unfold A x y : low A = Some (x, y) -> low (uty A) = Some (utm x, utm y).
Proof.
  induction A as [|B IH a b]; [discriminate|]. destruct B as [|B' a' b']; cbn [low unfold_ty].
  - now intros [= -> ->].
  - intros e. apply IH in e. exact e.
Qed.

Lemma dim_unfold A : dim K (uty A) = dim K A.
Proof. induction A; cbn [unfold_ty dim]; congruence. Qed.

Lemma tail_marks_unfold A m : In m (tail_marks A) -> In m (tail_marks (uty A)).
Proof.
  unfold tail_marks. destruct (low A) as [[x [| | |k ix s0]]|] eqn:e; try (intros []).
  rewrite (low_unfold A _ _ e). destruct (as_sub k) as [n|] eqn:named; [|intros []].
  destruct (sub_form n && known k ix && _) eqn:ok; [|intros []].
  apply andb_true_iff in ok as [ok lv]. apply andb_true_iff in ok as [form kn].
  rewrite (u_former sig defs _ _ _ (known_free k ix kn)), named, form, (known_unfold k ix kn), (dim_unfold A), lv.
  exact (fun h => h).
Qed.

Lemma sub_marks_unfold t A m : In m (sub_marks t A) -> In m (sub_marks (utm t) (uty A)).
Proof.
  unfold sub_marks. rewrite !in_app_iff.
  intros [h|h]; [left; now apply whisker_marks_unfold|right; now apply tail_marks_unfold].
Qed.
End Unfold.
End Mark.
