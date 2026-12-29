(* The residual row and its local builders commute with opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingBuilders UnfoldingCell UnfoldingHom UnfoldingWhisk.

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
  all: lazymatch goal with
    | |- U (term ?c) = ?t => change (term (unfold_cel h b c) = t)
    end.
  all: rewrite unfold_whisk, unfold_map_cel.
  all: cbn [unfold_plugs unfold_args map option_map]; now rewrite unfold_resid, unfold_res_gen.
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
