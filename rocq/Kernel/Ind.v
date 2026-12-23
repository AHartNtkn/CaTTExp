From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst GrayMarks DesArity DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Presupposition Kernel.Definitions Kernel.Fuel
  Kernel.Brep Kernel.BrepNatural Kernel.BrepResults Kernel.BrepFuel.
Import ListNotations.

(* (CYL-ind), induction on invertible cylinders (spec 03 §3.9;
   notes/cylinder-induction.md), at one entry of the parameter telescope:

     P ⊢ a : B,   P, b : B, c : a → b inv ⊢ A,   P ⊢ d : A[a, 1_a]
     ⟹  ind(A; d) : A over P, b, c,      comp(A; d) : ind(A; d)[a, 1_a] → d, inv.

   For telescopes without entries marked by a user scheme, the rule for several
   entries follows from this one (notes/cylinder-induction.md §1.1, an argument
   on paper that is not checked here). At entries marked by a user scheme it does
   not: they need a comparison of evidence, and c as a cylinder over 1. B may be ⋆ or a type of cells of any dimension.

   The index, over parameters P with marks ns, is
     d_ctx P ns (d_ctx Pb mb (d_tm a (d_ty A (d_tm d d_nil))))
   with Pb = (_ : B), a context of one entry whose type is over P: a separate
   copy of P there could be anything, since nothing would read it. The entry b may have marks, which mb lists (its other
   marks are ignored); then a has to have them too. Marks in ns outside P are
   ignored ([own_marks]). Levels: b is len P, and c is S (len P). The heads are
   applied to a substitution for P, b, c (ind) or for P (comp).

   Marks. ind(A; d) is inv when d is, by the rules' lift clause: this is the
   mark clause of the rule at inv. The variant with [ps] asks that d is ps, and
   then every instance is ps; without [ps] a ps mark of d is not passed on. A may
   be ⋆, and then a grpd mark of d is not passed on either. A is a type of cells, and never a mark judgment or
   a comparison of evidence: the kernel has no evidence terms, so those two
   ranges of the rule, and with them (S-conj), belong to its certificates
   (Kernel/Certificates.v), not to this file. For the same reason b may not
   carry a mark [scheme n] here: the rule then asks for a comparison between the
   evidence of a and that of b. For inv and ps it asks for none.

   The rule's side condition says that A mentions b and c in no gap mark and in
   no bare object atom. There are no gap marks in this syntax, and b may not be
   marked grpd here either ([cell_marks_only]), so no head in A can ask for it.

   c is inv by any evidence: at an application the kernel judges the argument
   for c with its evidence parameter. *)

Record ind_name := mk_ind { i_comp : bool; i_ps : bool }.
Definition ind_eqb x y := Bool.eqb (i_comp x) (i_comp y) && Bool.eqb (i_ps x) (i_ps y).
Lemma ind_eqb_sound x y : ind_eqb x y = true -> x = y.
Proof. now destruct x as [[] []], y as [[] []]. Qed.
Lemma ind_eqb_refl x : ind_eqb x x = true.
Proof. now destruct x as [[] []]. Qed.

Section Ind.
Context {K : Type} (ind : ind_name -> K).

(* The boundary of a cell of type B, as a substitution for the disc's *)
Fixpoint boundary (B : Ty K) : Sub K :=
  match B with
  | star => sub_empty
  | arr B s t => sub_extend (sub_extend (boundary B) s) t
  end.
Definition refl_at (B : Ty K) (a : Tm K) : Tm K := identity (dim K B) (boundary B) a.

(* The marks that mb gives to the entry b *)
Definition entry_marks p (mb : marks) : marks := filter (fun '(i, _) => Nat.eqb i p) mb.
Definition entry_tags p (mb : marks) : list mark := map snd (entry_marks p mb).
Definition cell_marks_only p (mb : marks) : bool :=
  forallb (fun m => match m with inv | ps_mark => true | grpd _ | scheme _ | mix _ _ _ => false end) (entry_tags p mb).

Definition cyl_ctx1 (Pb : Ctx K) p (B : Ty K) a : Ctx K := extend Pb (arr B a (var p)).
(* ns is cut down to P: a mark that it gives to b or c is ignored, since nothing
   would ask a for it. *)
Definition own_marks p (ns : marks) : marks := filter (fun '(i, _) => Nat.ltb i p) ns.
Definition cyl_marks1 p (ns mb : marks) : marks := own_marks p ns ++ entry_marks p mb ++ [(S p, inv)].
(* The base point (id, a, 1_a) of the telescope *)
Definition base_point p (B : Ty K) a : Sub K := sub_extend (sub_extend (id_sub_n K p) a) (refl_at B a).

Definition ind_ix (P : Ctx K) ns B mb a A d : Data K :=
  d_ctx P ns (d_ctx (extend empty B) mb (d_tm a (d_ty A (d_tm d d_nil)))).

Definition ind_rule (k : ind_name) (ix : Data K) : option (rule K) :=
  match ix with
  | d_ctx P ns (d_ctx (extend empty B) mb (d_tm a (d_ty A (d_tm d d_nil)))) =>
      let p := len P in
      let Pb := extend P B in
      let E := cyl_ctx1 Pb p B a in
      let es := cyl_marks1 p ns mb in
      let base := base_point p B a in
      let tags := if i_ps k then [ps_mark] else [] in
      let verdict := {| jinv := i_comp k; jps := i_ps k && negb (i_comp k) |} in
      if cell_marks_only p mb then
        if i_comp k then
          let whole := former (ind (mk_ind false (i_ps k))) ix base in
          Some (plain_rule p P ns (arr (subst_ty A base) whole d)
                  [has_ctx P ns; has_tm P ns whole (subst_ty A base) []] verdict false)
        else
          Some (plain_rule p E es A
                  [has_ctx P ns; has_item P ns 0 B (entry_tags p mb) false;
                   has_item P ns 1 (subst_ty A base) tags true]
                  verdict true)
      else None
  | _ => None
  end.
(* Each name has a rule at some index. *)
Lemma ind_rule_at k : { r | ind_rule k (ind_ix empty [] star [] (var 0) star (var 0)) = Some r }.
Proof. destruct k as [[] ps]; eexists; reflexivity. Qed.
End Ind.

Section Obligations.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (ind : ind_name -> K).

(* Obligation 1: the rules commute with unfolding *)
Section Natural.
Context (defs : definitions sig).
Hypothesis free : forall k, defs (ind k) = None.
Hypothesis bodies : scoped_bodies sig defs.
Local Abbreviation uty := (unfold_ty sig defs).
Local Abbreviation utm := (unfold_tm sig defs).
Local Abbreviation uctx := (unfold_ctx sig defs).
Local Abbreviation usub := (unfold_sub sig defs).
Local Abbreviation udata := (unfold_data sig defs).

Lemma u_boundary B : usub (boundary B) = boundary (uty B).
Proof.
  induction B as [|B IH s t]; [reflexivity|]. cbn [boundary].
  rewrite !(u_sub_ext sig defs), (u_arr0 sig defs). cbn [boundary]. now rewrite IH.
Qed.
Lemma u_refl_at B a : utm (refl_at B a) = refl_at (uty B) (utm a).
Proof.
  unfold refl_at, identity.
  rewrite (u_coh sig defs), (u_arr0 sig defs), (u_sub_ext sig defs), (u_disk sig defs), (u_disk_ty sig defs),
    u_boundary, (unfold_dim sig defs). reflexivity.
Qed.
Lemma u_base_point p B a : usub (base_point p B a) = base_point p (uty B) (utm a).
Proof. unfold base_point. now rewrite !(u_sub_ext sig defs), (u_id_sub sig defs), u_refl_at. Qed.
Lemma u_ind k ix s : utm (former (ind k) ix s) = former (ind k) (udata ix) (usub s).
Proof. cbn [unfold_tm]. now rewrite free. Qed.

Theorem ind_natural k ix r : ind_rule ind k ix = Some r ->
  ind_rule ind k (udata ix) = Some (unfold_rule sig defs r).
Proof.
  unfold ind_rule.
  destruct ix as [|P ns ix|? ?|? ?|? ?]; try discriminate.
  destruct ix as [|Pb mb ix|? ?|? ?|? ?]; try discriminate.
  destruct Pb as [|[|Q0 B0] B]; try discriminate.
  destruct ix as [|? ? ?|? ?|a ix|? ?]; try discriminate.
  destruct ix as [|? ? ?|A ix|? ?|? ?]; try discriminate.
  destruct ix as [|? ? ?|? ?|d ix|? ?]; try discriminate.
  destruct ix; try discriminate.
  change (udata (d_ctx P ns (d_ctx (extend empty B) mb (d_tm a (d_ty A (d_tm d d_nil))))))
    with (d_ctx (uctx P) ns (d_ctx (extend empty (uty B)) mb (d_tm (utm a) (d_ty (uty A) (d_tm (utm d) d_nil))))).
  cbv beta iota zeta. rewrite (u_len sig defs).
  destruct (cell_marks_only (len P) mb); [|discriminate].
  destruct (i_comp k); intros [= <-]; unfold plain_rule, unfold_rule, cyl_ctx1;
    cbn [parameters premises arity arity_marks result declared is_lift shape map app unfold_premise];
    rewrite ?u_ind, ?(u_subst_ty sig defs bodies), ?u_base_point;
    cbn [unfold_ty unfold_ctx unfold_tm unfold_data]; rewrite ?u_base_point, ?free, ?(u_subst_ty sig defs bodies), ?u_base_point;
    reflexivity.
Qed.
End Natural.

(* Obligation 2: the result of each rule is well formed *)
Theorem ind_results_typed kit k ix r : ind_rule ind k ix = Some r -> result_typed sig kit r ix.
Proof.
  intros found.
  assert (shape : { hs | premises r = hs ++ [has_ty (arity r) (arity_marks r) (result r)] }).
  { revert found. unfold ind_rule.
    repeat match goal with
    | |- (match ?x with _ => _ end = Some _ -> _) => destruct x
    | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
    end; try discriminate; intros [= <-]; eexists; reflexivity. }
  destruct shape as [hs shape].
  intros env _ _ _ premises. rewrite shape in premises. exact (premise_last sig kit _ _ _ _ _ _ _ premises).
Qed.

(* Obligation 3: the ranks that bound the checker's fuel *)
Section Ranks.
Context (rank : K -> nat) (extra : nat).
Definition ind_rank (k : ind_name) := if i_comp k then 1 else 0.
Hypothesis rank_ind : forall k, rank (ind k) = extra + ind_rank k.
Local Abbreviation tb := (tm_bound sig rank).
Local Abbreviation yb := (ty_bound sig rank).
Local Abbreviation cb := (ctx_bound sig rank).
Local Abbreviation sb := (sub_bound sig rank).
Local Abbreviation db := (data_bound sig rank).

Lemma tb_former k ix s : tb (former k ix s) = Nat.max (sb s) (S (rank k + db ix)). Proof. reflexivity. Qed.
Lemma tb_var i : tb (var i) = 0. Proof. reflexivity. Qed.
Lemma db_ty A rest : db (d_ty A rest) = Nat.max (yb A) (db rest). Proof. reflexivity. Qed.
Lemma boundary_bound B : sb (boundary B) <= yb B.
Proof. induction B as [|B IH s t]; [reflexivity|]. simpl. lia. Qed.
Lemma refl_at_bound B a : tb (refl_at B a) <= Nat.max (yb B) (tb a).
Proof.
  unfold refl_at, identity. rewrite tb_coh, (disk_bound sig rank), yb_arr, (disk_ty_bound sig rank).
  pose proof (boundary_bound B). simpl. lia.
Qed.
Lemma base_point_bound p B a : sb (base_point p B a) <= Nat.max (yb B) (tb a).
Proof.
  unfold base_point.
  change (Nat.max (Nat.max (sb (id_sub_n K p)) (tb a)) (tb (refl_at B a)) <= Nat.max (yb B) (tb a)).
  pose proof (refl_at_bound B a). rewrite (id_sub_bound sig rank p). lia.
Qed.

Theorem ind_ranked k ix r : ind_rule ind k ix = Some r ->
  forall h, In h (premises r) -> premise_bound sig rank ix h <= rank (ind k) + db ix.
Proof.
  rewrite rank_ind. unfold ind_rule.
  destruct ix as [|P ns ix|? ?|? ?|? ?]; try discriminate.
  destruct ix as [|Pb mb ix|? ?|? ?|? ?]; try discriminate.
  destruct Pb as [|[|Q0 B0] B]; try discriminate.
  destruct ix as [|? ? ?|? ?|a ix|? ?]; try discriminate.
  destruct ix as [|? ? ?|A ix|? ?|? ?]; try discriminate.
  destruct ix as [|? ? ?|? ?|d ix|? ?]; try discriminate.
  destruct ix; try discriminate.
  cbv beta iota zeta. destruct (cell_marks_only (len P) mb); [|discriminate].
  pose proof (base_point_bound (len P) B a) as base.
  pose proof (ty_subst_bound sig rank A (base_point (len P) B a)) as at_base.
  destruct k as [[] ps]; cbn [i_comp i_ps ind_rank]; intros [= <-] h here;
    unfold plain_rule in here; cbn [premises app In] in here;
    repeat match type of here with _ \/ _ => destruct here as [here|here] end; try contradiction; subst h;
    cbn [premise_bound]; unfold cyl_ctx1;
    repeat (progress rewrite ?tb_former, ?yb_arr, ?cb_extend, ?tb_var, ?rank_ind, ?db_ctx, ?db_tm, ?db_ty, ?db_nil);
    unfold ind_rank; cbn [i_comp]; lia.
Qed.
End Ranks.
End Obligations.
