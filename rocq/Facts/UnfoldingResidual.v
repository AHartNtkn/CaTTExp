(* The residual row and its local builders commute with opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingBuilders UnfoldingHom.

Section Residual.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation J' := (unfold_judgment h b).

Lemma unfold_res_sg lf A C : unfold_sg h b (res_sg lf A C) = res_sg lf (U A) (U C).
Proof. destruct lf; apply unfold_sig, Nat.le_0_l. Qed.

Local Lemma unfold_res_gen lf A C i : U (gen (res_sg lf A C) i) = gen (res_sg lf (U A) (U C)) i.
Proof. cbn [unfold_tm]. now rewrite unfold_res_sg. Qed.

Lemma unfold_resid lf A C : U (resid lf A C) = resid lf (U A) (U C).
Proof. apply unfold_res_gen. Qed.

Lemma unfold_eval_at lf A C Ws t :
  U (eval_at lf A C Ws t) = eval_at lf (U A) (U C) (Args Ws) (U t).
Proof.
  unfold eval_at. destruct lf.
  all: cbn [whisk dim hom_of map_cel faces length whisk_ trivial forallb andb
    plug_obs plug_maps plug_ob_args plug_map_args flat_map inputs output face_args
    base_of gap_of term app Nat.add generic combine seq map].
  all: rewrite !app_nil_r, unfold_gencoh.
  all: replace (length (Args Ws)) with (length Ws) by (unfold unfold_args; now rewrite length_map).
  all: assert (stars : forall n, Ctx (repeat star n) = repeat star n)
    by (intro n; unfold unfold_ctx; now rewrite map_repeat).
  all: assert (maps_fixed : forall i n j, T (maps (vs i n) (var j)) = maps (vs i n) (var j))
    by (intros i n j; change (maps (Args (vs i n)) (var j) = maps (vs i n) (var j)); now rewrite unfold_vs).
  all: assert (ctx_app : forall D E, Ctx (D ++ E) = Ctx D ++ Ctx E) by (apply map_app).
  all: apply (f_equal3 gencoh).
  all: try solve [rewrite !ctx_app, !stars; cbn [unfold_ctx map]; now rewrite !maps_fixed].
  all: try solve [unfold unfold_args; cbn [map]; rewrite !map_app; cbn [map];
    now rewrite unfold_resid, unfold_res_gen].
  - change (T (maps (var 0 :: vs 3 (length Ws) ++ []) (var 2)) = maps (var 0 :: vs 3 (length Ws) ++ []) (var 2)).
    rewrite app_nil_r.
    change (maps (var 0 :: Args (vs 3 (length Ws))) (var 2) = maps (var 0 :: vs 3 (length Ws)) (var 2)).
    now rewrite unfold_vs.
  - change (T (maps (vs 3 (length Ws) ++ [var 1]) (var 2)) = maps (vs 3 (length Ws) ++ [var 1]) (var 2)).
    cbn [unfold_ty]. rewrite map_app.
    change (maps (Args (vs 3 (length Ws)) ++ [var 1]) (var 2) = maps (vs 3 (length Ws) ++ [var 1]) (var 2)).
    now rewrite unfold_vs.
Qed.

Lemma unfold_res_part lf A C Ws t i f :
  T (res_part lf A C Ws t i f) = res_part lf (U A) (U C) (Args Ws) (U t) i (U f).
Proof.
  destruct i; unfold res_part.
  - change (maps (Args Ws) (U (resid lf A C)) = maps (Args Ws) (resid lf (U A) (U C))).
    now rewrite unfold_resid.
  - rewrite unfold_eqT, unfold_eval_at. destruct lf; [reflexivity|].
    cbn [unfold_ty]. now rewrite map_app.
Qed.

Theorem unfold_residual_row Σ Σ' Γ lf A C Ws t i B ps :
  rule_tm Σ Γ (res lf A C Ws t i) = Some (ps, B) ->
  rule_tm Σ' (Ctx Γ) (U (res lf A C Ws t i)) = Some (map J' ps, T B).
Proof.
  intro row.
  change (rule_tm Σ' (Ctx Γ) (res lf (U A) (U C) (Args Ws) (U t) i) = Some (map J' ps, T B)).
  cbn [rule_tm] in row |- *. destruct (i <? 2); [|discriminate].
  injection row as <- <-. rewrite unfold_res_part.
  destruct lf; cbn [map unfold_judgment unfold_ty]; now rewrite ?map_app.
Qed.
End Residual.
