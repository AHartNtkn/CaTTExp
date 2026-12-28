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

(* For lists of the form ps_of cs; any list of parts reduces to one by which places carry ([accept_wpat_any] below) *)
Theorem accept_wpat cs g k : 1 <= length (car cs) -> g <= length cs ->
  Kernel.accept (fun (e : Empty_set) _ => match e with end) (fst (wpat rule (K := K) m_mm (ps_of cs) g k)) (snd (wpat rule (K := K) m_mm (ps_of cs) g k)) = true.
Proof. intros m1 le. rewrite wpat_ps. exact (accept_every cs g k m1 le). Qed.

(* Any list of parts: the pattern reads only which places carry ([wpat_carries]), so the
   kernel accepts it at every list with a place that carries ([accept_wpat_any]) *)
Section Carries.
Context (ps ps' : list part).
Hypothesis same_c : map carries ps = map carries ps'.
Lemma len_c : length ps = length ps'.
Proof. rewrite <- (length_map carries ps), <- (length_map carries ps'). now rewrite same_c. Qed.
Lemma nth_c i : carries (nth i ps p_const) = carries (nth i ps' p_const).
Proof. change false with (carries p_const). rewrite <- !(map_nth carries). now rewrite same_c. Qed.
Lemma filter_len_c (l : list part) : length (filter carries l) = length (filter (fun b => b) (map carries l)).
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [filter map]. destruct (carries x); cbn [length]; now rewrite IH. Qed.
Lemma wcar_c : wcar ps = wcar ps'.
Proof. unfold wcar. rewrite len_c. apply filter_ext. intros i. apply nth_c. Qed.
Lemma wrk_c i : wrk ps i = wrk ps' i.
Proof. unfold wrk. now rewrite !filter_len_c, <- !firstn_map, same_c. Qed.
Lemma wZ_c : wZ ps = wZ ps'.
Proof. unfold wZ. now rewrite len_c, wcar_c. Qed.
Lemma wsrc_c : wsrc (K := K) ps = wsrc ps'.
Proof. unfold wsrc. rewrite len_c. apply map_ext. intros i. now rewrite nth_c, wrk_c. Qed.
Lemma wH_c : wH (K := K) m_mm ps = wH m_mm ps'.
Proof. unfold wH. now rewrite len_c, wZ_c. Qed.
Lemma wbase_c cl : Structures.wbase (K := K) m_mm ps cl = Structures.wbase m_mm ps' cl.
Proof. unfold Structures.wbase. now rewrite len_c, wcar_c, wH_c. Qed.
Lemma lpre_c sa sb_ hs (Z g : Tm K) : lpre m_mm ps sa sb_ hs Z g = lpre m_mm ps' sa sb_ hs Z g.
Proof.
  unfold lpre. rewrite len_c. f_equal. generalize (sb_, g). induction (seq 0 (length ps')) as [|i l IH]; intros [cur f]; [reflexivity|].
  cbn [fold_left]. rewrite nth_c. apply IH.
Qed.
Lemma wL_c cl t : wL (K := K) m_mm ps cl t = wL m_mm ps' cl t.
Proof.
  unfold wL. rewrite lpre_c, wsrc_c, len_c, wZ_c. apply lpre_ext'. intros i. now rewrite wrk_c.
Qed.
Lemma wA1_c g cl : wA1 (K := K) m_mm ps g cl = wA1 m_mm ps' g cl.
Proof. unfold wA1. now rewrite !wL_c, len_c, wsrc_c, wZ_c. Qed.
Lemma wCk_c g i : wCk (K := K) m_mm ps g i = wCk m_mm ps' g i.
Proof. induction i as [|i IH]; cbn [wCk]; [now rewrite wH_c, wZ_c|now rewrite IH, wZ_c]. Qed.
Lemma wcol_c g k : wcol (K := K) m_mm ps g k = wcol m_mm ps' g k.
Proof. unfold wcol. rewrite wCk_c. f_equal. apply flat_map_ext. intros i. now rewrite wCk_c. Qed.
Lemma wAk_c g k cl : wAk rule (K := K) m_mm ps g k cl = wAk rule m_mm ps' g k cl.
Proof.
  revert cl. induction k as [|k IH]; intros cl; cbn [wAk]; [apply wA1_c|]. cbv zeta.
  rewrite !IH, wcol_c, wbase_c, wZ_c, wcar_c. reflexivity.
Qed.
Lemma wpat_c g k : wpat rule (K := K) m_mm ps g k = wpat rule m_mm ps' g k.
Proof. unfold wpat. now rewrite wcol_c, wbase_c, wAk_c. Qed.
End Carries.
Lemma ps_of_carries ps : map carries (ps_of (map carries ps)) = map carries ps.
Proof. unfold ps_of. rewrite map_map. induction ps as [|x l IH]; [reflexivity|]. cbn [map]. rewrite IH. now destruct x. Qed.
Theorem accept_wpat_any ps g k : wcar ps <> [] -> g <= length ps ->
  Kernel.accept (fun (e : Empty_set) _ => match e with end) (fst (wpat rule (K := K) m_mm ps g k)) (snd (wpat rule (K := K) m_mm ps g k)) = true.
Proof.
  intros nz le. rewrite <- (wpat_c _ _ (ps_of_carries ps)). apply accept_wpat.
  - rewrite <- wcar_ps, (wcar_c _ _ (ps_of_carries ps)). destruct (wcar ps); [easy|cbn; lia].
  - now rewrite length_map.
Qed.
