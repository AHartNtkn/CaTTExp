From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax GraySupport GraySupportFacts GraySymbolic GraySymbolicClosure.
Import ListNotations.

Lemma represents_union {X} (f : X -> expression) (g : X -> support) xs :
  (forall x, In x xs -> represents (f x) (g x)) ->
  represents (union_map f xs) (flat_map g xs).
Proof.
  intros related w. rewrite union_map_spec, in_flat_map.
  split; intros (x & in_xs & found); exists x; split; [exact in_xs| |exact in_xs|];
    now apply (related x in_xs).
Qed.

Lemma product_cell_is_support xs ys :
  product_cell xs ys = product_support (map (fun x => [x]) xs) ys.
Proof. induction xs; simpl; [reflexivity|]. now rewrite IHxs. Qed.

Lemma symbolic_literals xs :
  represents (union_map literal xs) (map (fun x => [x]) xs).
Proof.
  intros w. rewrite union_map_spec, in_map_iff.
  cbn [denotes]. firstorder congruence.
Qed.

Fixpoint expr_chain positive k hs :=
  match hs with
  | [] => if Nat.eqb k 0 then epsilon else zero
  | h :: rest =>
      union_map (fun i => concatenate (union_map literal (piece h i positive))
        (expr_chain (if Nat.odd i then negb positive else positive) (k - i) rest))
        (seq 0 (S k))
  end.

Lemma expr_chain_spec positive k hs : represents (expr_chain positive k hs) (chain positive k hs).
Proof.
  revert positive k. induction hs as [|h hs IH]; intros positive k; cbn [expr_chain chain].
  - destruct (Nat.eqb k 0); intros w; simpl; intuition congruence.
  - apply represents_union. intros i _. rewrite product_cell_is_support.
    apply represents_product; [apply symbolic_literals|apply IH].
Qed.

Fixpoint expr_lower k hs :=
  match k with
  | 0 => zero
  | S m => combine (expr_lower m hs) (combine (expr_chain false m hs) (expr_chain true m hs))
  end.

Lemma expr_lower_spec k hs : represents (expr_lower k hs) (lower_chains k hs).
Proof.
  induction k; cbn [expr_lower lower_chains].
  - intros w. reflexivity.
  - apply represents_combine; [exact IHk|].
    apply represents_combine; apply expr_chain_spec.
Qed.

Definition expr_boundary positive hs :=
  let k := tensor_dim hs - 1 in combine (expr_lower k hs) (expr_chain positive k hs).

Lemma expr_boundary_spec positive hs : represents (expr_boundary positive hs) (boundary positive hs).
Proof. apply represents_combine; [apply expr_lower_spec|apply expr_chain_spec]. Qed.

Lemma in_product w xs ys :
  In w (product_support xs ys) <->
  exists x y, In x xs /\ In y ys /\ w = x ++ y.
Proof.
  unfold product_support. rewrite in_flat_map.
  split.
  - intros (x & first & found). apply in_map_iff in found as (y & equal & second). subst w.
    now exists x, y.
  - intros (x & y & first & second & ->). exists x. split; [exact first|].
    apply in_map_iff. now exists y.
Qed.

Lemma image_tuple_append tops u v w :
  In w (image_tuple tops (u ++ v)) <->
  In w (product_support (image_tuple tops u) (image_tuple tops v)).
Proof.
  revert w. induction u as [|a us IH]; intros w.
  - cbn [app image_tuple product_support flat_map map]. now rewrite app_nil_r, map_id.
  - cbn [app image_tuple]. rewrite !in_product. split.
    + intros (a' & uv & first & uv_in & ->).
      apply IH in uv_in. apply in_product in uv_in as (u' & v' & u_in & v_in & ->).
      exists (a' ++ u'), v'. split; [|split; [exact v_in|apply app_assoc]].
      apply in_product. now exists a', u'.
    + intros (au & v' & au_in & v_in & ->).
      apply in_product in au_in as (a' & u' & a_in & u_in & ->).
      exists a', (u' ++ v'). split; [exact a_in|].
      split; [|symmetry; apply app_assoc].
      apply IH, in_product. now exists u', v'.
Qed.

Fixpoint replace_literals (tops : list expression) e :=
  match e with
  | zero => zero
  | epsilon => epsilon
  | literal v => nth v tops zero
  | union l r => combine (replace_literals tops l) (replace_literals tops r)
  | product l r => concatenate (replace_literals tops l) (replace_literals tops r)
  end.

Lemma nth_represents tops xs i :
  Forall2 represents tops xs -> represents (nth i tops zero) (nth i xs []).
Proof.
  intros same. revert i. induction same; intros [|i]; simpl; auto; intros w; reflexivity.
Qed.

Lemma replace_literals_spec tops xs e w :
  Forall2 represents tops xs ->
  denotes (replace_literals tops e) w <->
  exists input, denotes e input /\ In w (image_tuple xs input).
Proof.
  intros aligned. revert w. induction e; intros w; cbn [replace_literals].
  - simpl. firstorder.
  - simpl. split.
    + intros ->. exists []. simpl. tauto.
    + intros (input & -> & [equal|bad]); [now symmetry|contradiction].
  - rewrite (nth_represents tops xs n aligned w).
    cbn [denotes]. split.
    + intros found. exists [n]. split; [reflexivity|].
      cbn [image_tuple]. apply in_product. exists w, []. split; [exact found|]. split; [now left|now rewrite app_nil_r].
    + intros (input & -> & found). cbn [image_tuple] in found.
      apply in_product in found as (u & v & present & [<-|bad] & ->); [|contradiction].
      now rewrite app_nil_r.
  - rewrite combine_spec. cbn [denotes]. rewrite IHe1, IHe2. firstorder.
  - rewrite concatenate_spec. cbn [denotes]. split.
    + intros (u & v & u_def & v_def & ->).
      apply IHe1 in u_def as (l & l_def & u_found).
      apply IHe2 in v_def as (r & r_def & v_found).
      exists (l ++ r). split; [now exists l, r|].
      apply image_tuple_append, in_product. now exists u, v.
    + intros (input & (l & r & l_def & r_def & ->) & found).
      apply image_tuple_append, in_product in found as (u & v & u_found & v_found & ->).
      exists u, v. split; [apply IHe1; now exists l|].
      split; [apply IHe2; now exists r|reflexivity].
Qed.

Lemma replace_image tops xs e ts :
  Forall2 represents tops xs -> represents e ts ->
  represents (replace_literals tops e) (image_support xs ts).
Proof.
  intros aligned same w. unfold image_support. rewrite in_flat_map, replace_literals_spec by exact aligned.
  split; intros (i & present & found); exists i; split; try assumption; now apply same.
Qed.

Section Rule.
Context {K : Type}.

Fixpoint expr_top (t : Tm K) : expression :=
  match t with
  | var v => literal v
  | cst _ | operation _ _ _ _ _ | coh _ star _ => zero
  | coh D (arr A u v) s =>
      let hs := homs D in
      let top := match A with
        | star => expr_chain true (tensor_dim hs) hs
        | arr _ _ _ =>
            if symbolic_coherence D A (combine (expr_top u) (expr_ty A))
                                      (combine (expr_top v) (expr_ty A))
            then zero else expr_chain true (tensor_dim hs) hs
        end in
      replace_literals (expr_tops s) top
  end
with expr_tops (s : Sub K) : list expression :=
  match s with
  | sub_empty => []
  | sub_extend r t => expr_tops r ++ [expr_top t]
  end
with expr_ty (A : Ty K) : expression :=
  match A with
  | star | arr star _ _ => zero
  | arr (arr _ _ _ as B) t u => combine (expr_ty B) (combine (expr_top t) (expr_top u))
  end.

Fixpoint expr_ty_spec (A : Ty K) {struct A} : represents (expr_ty A) (type_support A)
with expr_top_spec (t : Tm K) {struct t} : represents (expr_top t) (top_support t)
with expr_tops_spec (s : Sub K) {struct s} : Forall2 represents (expr_tops s) (sub_tops s).
Proof.
  - destruct A as [|A t u]; [intros w; reflexivity|].
    pose proof (expr_ty_spec A) as a.
    destruct A as [|A x y]; [intros w; reflexivity|].
    change (represents (combine (expr_ty (arr A x y)) (combine (expr_top t) (expr_top u)))
                        (type_support (arr A x y) ++ top_support t ++ top_support u)).
    apply represents_combine; [exact a|].
    exact (represents_combine _ _ _ _ (expr_top_spec t) (expr_top_spec u)).
  - destruct t as [n|G B s|k|k G ms B s].
    + intros w. cbn [expr_top top_support denotes In]. intuition congruence.
    + destruct B as [|A t u]; [intros w; reflexivity|].
      pose proof (expr_ty_spec A) as a.
      pose proof (expr_top_spec t) as source.
      pose proof (expr_top_spec u) as target.
      pose proof (expr_tops_spec s) as sub.
      destruct A as [|A x y].
      * apply replace_image; [exact sub|rewrite top_chain_correct; apply expr_chain_spec].
      * change (represents
          (replace_literals (expr_tops s)
            (if symbolic_coherence G (arr A x y) (combine (expr_top t) (expr_ty (arr A x y)))
                 (combine (expr_top u) (expr_ty (arr A x y)))
             then zero else expr_chain true (tensor_dim (homs G)) (homs G)))
          (image_support (sub_tops s)
            (if coherence_case G (arr A x y) (top_support t ++ type_support (arr A x y))
                 (top_support u ++ type_support (arr A x y))
             then [] else top_chain (homs G)))).
        rewrite (symbolic_coherence_spec _ _ _ _ _ _
          (represents_combine _ _ _ _ source a) (represents_combine _ _ _ _ target a)).
        destruct (coherence_case G (arr A x y) _ _);
          apply replace_image; [exact sub|intros w; reflexivity|exact sub|].
        rewrite top_chain_correct. apply expr_chain_spec.
    + intros w. reflexivity.
    + intros w. reflexivity.
  - destruct s as [|s t]; [constructor|].
    cbn [expr_tops sub_tops]. apply Forall2_app.
    + exact (expr_tops_spec s).
    + constructor; [exact (expr_top_spec t)|constructor].
Qed.

Definition expr_term t A := combine (expr_top t) (expr_ty A).

Lemma expr_term_spec t A : represents (expr_term t A) (term_support t A).
Proof.
  apply represents_combine; [apply expr_top_spec | apply expr_ty_spec].
Qed.

Definition symbolic_side (G : Ctx K) (A : Ty K) (t u : Tm K) :=
  match A with
  | star => gray_operation G A t u
  | arr _ _ _ =>
      let st := expr_term t A in
      let su := expr_term u A in
      let hs := homs G in
      symbolic_coherence G A st su ||
      (ends_ok G A && (Nat.eqb (dim K A) (tensor_dim hs) &&
        (symbolic_equal (symbolic_down G st) (symbolic_down G (expr_boundary false hs)) &&
         symbolic_equal (symbolic_down G su) (symbolic_down G (expr_boundary true hs)))))
  end.

Theorem symbolic_side_correct (G : Ctx K) (A : Ty K) (t u : Tm K) :
  symbolic_side G A t u = gray_side G A t u.
Proof.
  destruct A as [|A x y]; [reflexivity|].
  cbn [symbolic_side gray_side gray_coherence gray_operation].
  rewrite (symbolic_coherence_spec G (arr A x y) _ _ _ _ (expr_term_spec t _) (expr_term_spec u _)).
  rewrite symbolic_compare_spec with (xs := down G (term_support t (arr A x y)))
      (ys := down G (boundary false (homs G)));
    [|apply symbolic_down_spec, expr_term_spec|apply symbolic_down_spec, expr_boundary_spec].
  rewrite symbolic_compare_spec with (xs := down G (term_support u (arr A x y)))
      (ys := down G (boundary true (homs G)));
    [reflexivity|apply symbolic_down_spec, expr_term_spec|apply symbolic_down_spec, expr_boundary_spec].
Qed.

End Rule.
