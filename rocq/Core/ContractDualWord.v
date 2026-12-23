(* D and the input word (word_case, Core/PlanarTree.v), notes/open-issues.md
   S129, step (3). D keeps the frame that word_case reads off a context: the
   base node, the gap and the kind of every cell. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.Multimap Core.PlanarTree Core.ContractDual Core.ContractDualPlanar Core.ContractDualPlanarCases.
Import ListNotations.

Section Word.
Context {K : Type} (rule_ : coh_name -> K) (T : table K) (view_ : K -> option mm_name).
Context (name_of : K -> option coh_name) (terms : K -> Data K -> Data K -> option (nat * Tm K)).
Context (mm : mm_name -> K) (view_sound : forall k p, view_ k = Some p -> k = mm p).
Hypothesis has_mm : forall p ix, term_rows K T (mm p) ix = mm_rows mm p ix.
Hypothesis mm_unnamed : forall k m, view_ k = Some m -> name_of k = None.
Hypothesis mm_self : forall k m r, view_ k = Some m -> term_rows K T k d_nil = Some r ->
  terms k d_nil d_nil = Some (len (arity r), former k d_nil (ids (len (arity r)))).
Local Abbreviation D := (planar_dual rule_ T view_ name_of terms).
Local Abbreviation D_ty := (map_ty D). Local Abbreviation D_tm := (map_tm D).
Local Abbreviation D_ctx := (map_ctx D).
Local Abbreviation node := (dual_node rule_ T view_ name_of terms mm view_sound has_mm mm_unnamed mm_self).

Lemma D_arr A t u : D_ty (arrg A t u 0) = directed (reverse D (dim A)) (D_ty A) (D_tm t) (D_tm u). Proof. reflexivity. Qed.
Lemma D_gap A t u g : D_ty (arrg A t u (S g)) = directed_gap (reverse D (dim A)) (D_ty A) (D_tm t) (D_tm u) (S g). Proof. reflexivity. Qed.
Lemma D_eqv A t u : D_ty (eqv A t u) = directed_eqv (reverse D (dim A)) (D_ty A) (D_tm t) (D_tm u). Proof. reflexivity. Qed.
Definition on_star (B : Ty K) : bool := match B with arrg star _ _ _ => true | _ => false end.
Lemma wgap_arrg (C : Ty K) t u g : Generic.wgap (arrg C t u g) = if on_star C then Some g else Generic.wgap C.
Proof. destruct C as [|C0 ? ? ?|? ? ?]; [reflexivity| |reflexivity]. now destruct C0. Qed.
Lemma wgap_eqv (C : Ty K) t u : Generic.wgap (eqv C t u) = Generic.wgap C. Proof. reflexivity. Qed.
Lemma wbase_arrg (C : Ty K) t u g : C <> star -> Generic.wbase view_ (arrg C t u g) = Generic.wbase view_ C.
Proof. destruct C; [now intros []|reflexivity..]. Qed.
(* A typed type over a node keeps its node, its gap and its kind *)
Theorem frame_dual G B io : ok_ty K T G B -> Generic.wbase view_ B = Some io ->
  Generic.wbase view_ (D_ty B) = Some io /\ Generic.wgap (D_ty B) = Generic.wgap B /\ Generic.wcell (D_ty B) = Generic.wcell B /\ on_star (D_ty B) = on_star B.
Proof.
  intros d. revert io. induction d as [G|G A t u ha dA IH dt du|G A t u dA IH dt du|G A t u g gk dA IH dt du]; intros io h; [discriminate|..].
  - destruct A as [|C x y g0|C x y].
    + pose proof (node G (arr star t u) io ltac:(constructor; assumption) h) as e. rewrite e. now repeat split.
    + set (A := arrg C x y g0) in *. assert (nA : A <> star) by discriminate.
      rewrite wbase_arrg in h by assumption. destruct (IH io h) as [h1 [h2 [h3 h4]]]. rewrite D_arr. unfold directed.
      assert (nA' : D_ty A <> star) by (intros e; rewrite e in h1; discriminate).
      destruct (reverse _ _); (rewrite wbase_arrg, !wgap_arrg, h4, h2 by assumption; split; [exact h1|split; [reflexivity|]]; destruct (D_ty A); [contradiction|..]; unfold A; split; reflexivity).
    + set (A := eqv C x y) in *. assert (nA : A <> star) by discriminate.
      rewrite wbase_arrg in h by assumption. destruct (IH io h) as [h1 [h2 [h3 h4]]]. rewrite D_arr. unfold directed.
      assert (nA' : D_ty A <> star) by (intros e; rewrite e in h1; discriminate).
      destruct (reverse _ _); (rewrite wbase_arrg, !wgap_arrg, h4, h2 by assumption; split; [exact h1|split; [reflexivity|]]; destruct (D_ty A); [contradiction|..]; unfold A; split; reflexivity).
  - cbn [Generic.wbase] in h. destruct (IH io h) as [h1 [h2 [h3 h4]]]. rewrite D_eqv. unfold directed_eqv.
    destruct (reverse _ _); cbn [Generic.wbase]; rewrite !wgap_eqv; repeat split; assumption.
  - destruct A as [|C x y g0|C x y]; [simpl in h; destruct u; discriminate h|..];
      [set (A := arrg C x y g0) in *|set (A := eqv C x y) in *]; assert (nA : A <> star) by discriminate;
      rewrite wbase_arrg in h by assumption; destruct (IH io h) as [h1 [h2 [h3 h4]]]; rewrite D_gap; unfold directed_gap;
      assert (nA' : D_ty A <> star) by (intros e; rewrite e in h1; discriminate);
      (destruct (reverse _ _); (rewrite wbase_arrg, !wgap_arrg, h4, h2 by assumption; split; [exact h1|split; [reflexivity|]]; destruct (D_ty A); [contradiction|..]; unfold A; split; reflexivity)).
Qed.
End Word.
