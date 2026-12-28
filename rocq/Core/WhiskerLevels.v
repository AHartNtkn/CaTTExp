(* The pattern of the levels of → at a list source in Core/Structures.v ([wpat]) is the
   pattern of Core/WhiskerShape.v ([patk]) at the kernel's heads, so the kernel's coherence
   rule accepts it at every height, list and gap ([accept_wpat]; S141, S86 (a)). *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.Structures Core.MultimapStructures Core.Kernel Core.PlanarTree Core.PlanarWhiskerExamples Core.WhiskerShape.
Import ListNotations.
Local Abbreviation K := mhead.

Lemma carries_ps cs i : carries (nth i (ps_of cs) p_const) = nth i cs false.
Proof. unfold ps_of. revert i. induction cs as [|b cs IH]; intros [|i]; cbn; try destruct b; auto. Qed.
Lemma length_ps cs : length (ps_of cs) = length cs.
Proof. apply length_map. Qed.
Lemma wcar_ps cs : wcar (ps_of cs) = car cs.
Proof. unfold wcar, car. rewrite length_ps. apply filter_ext. intros i. apply carries_ps. Qed.
Lemma wrk_ps cs i : wrk (ps_of cs) i = rk cs i.
Proof.
  unfold wrk, rk, ps_of. rewrite firstn_map. induction (firstn i cs) as [|b l IH]; [reflexivity|]. destruct b; cbn [map filter carries length]; now rewrite IH.
Qed.
Lemma wZ_ps cs : wZ (ps_of cs) = length cs + length (car cs).
Proof. unfold wZ. now rewrite length_ps, wcar_ps. Qed.
Lemma wsrc_ps cs : wsrc (ps_of cs) = src cs.
Proof. unfold wsrc, src. rewrite length_ps. apply map_ext. intros i. now rewrite carries_ps, wrk_ps. Qed.
Lemma wH_ps cs : wH (K := K) m_mm (ps_of cs) = Hty cs.
Proof. unfold wH, Hty. now rewrite length_ps, wZ_ps. Qed.
Lemma wbase_ps cs cl : Structures.wbase (K := K) m_mm (ps_of cs) cl = pbase cs cl.
Proof. unfold Structures.wbase, pbase. rewrite length_ps, wcar_ps, wH_ps. reflexivity. Qed.
Lemma lpre_ext' ps sa sb_ hs hs' (Z g : Tm K) : (forall i, hs i = hs' i) -> lpre m_mm ps sa sb_ hs Z g = lpre m_mm ps sa sb_ hs' Z g.
Proof.
  intros h. unfold lpre. f_equal. generalize (sb_, g). induction (seq 0 (length ps)) as [|i l IH]; intros [cur f]; [reflexivity|].
  cbn [fold_left]. rewrite (h i). apply IH.
Qed.
Lemma wA1_ps cs g cl : wA1 (K := K) m_mm (ps_of cs) g cl = A1 cs g cl.
Proof.
  unfold wA1, A1. rewrite length_ps, wZ_ps, wsrc_ps. f_equal; unfold wL, Lf_, hs; rewrite length_ps, wsrc_ps, wZ_ps; apply lpre_ext'; intros i; now rewrite wrk_ps.
Qed.
Lemma wCk_ps cs g i : wCk (K := K) m_mm (ps_of cs) g i = Ck cs g i.
Proof. induction i as [|i IH]; cbn [wCk Ck]; [unfold Cty; now rewrite wH_ps, wZ_ps|now rewrite IH, wZ_ps]. Qed.
Lemma wcol_ps cs g k : wcol (K := K) m_mm (ps_of cs) g k = col cs g k.
Proof. unfold wcol, col. rewrite wCk_ps. f_equal. apply flat_map_ext. intros i. now rewrite wCk_ps. Qed.
Lemma wAk_ps cs g k cl : wAk rule (K := K) m_mm (ps_of cs) g k cl = Ak cs g k cl.
Proof.
  revert cl. induction k as [|k IH]; intros cl; cbn [wAk Ak]; [apply wA1_ps|]. cbv zeta.
  rewrite !IH, wcol_ps, wbase_ps, wZ_ps, wcar_ps. reflexivity.
Qed.
Theorem wpat_ps cs g k : wpat rule (K := K) m_mm (ps_of cs) g k = patk cs g k.
Proof. unfold wpat, patk. now rewrite wcol_ps, wbase_ps, wAk_ps. Qed.

(* For lists of the form ps_of cs; that any list of parts reduces to one by which places carry is not proved here *)
Theorem accept_wpat cs g k : 1 <= length (car cs) -> g <= length cs ->
  Kernel.accept (fun (e : Empty_set) _ => match e with end) (fst (wpat rule (K := K) m_mm (ps_of cs) g k)) (snd (wpat rule (K := K) m_mm (ps_of cs) g k)) = true.
Proof. intros m1 le. rewrite wpat_ps. exact (accept_every cs g k m1 le). Qed.
