(* The context and the type of a typed coherence mention only variables and
   coherences, all the way down. [pure_tm] checks this at the top: it does not
   look into the context and type of a coherence, which that coherence's own
   rule checks. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells.
Import ListNotations.

Section Deep.
Context {K : Type}.
Fixpoint deep_ty (A : Ty K) : bool := match A with
  | star => true | arr B t u => deep_ty B && (deep_tm t && deep_tm u) | arrg _ _ _ (S _) | eqv _ _ _ => false end
with deep_tm (t : Tm K) : bool := match t with
  | var _ => true | coh D A s => deep_ctx D && (deep_ty A && deep_sub s) | former _ _ _ => false end
with deep_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => deep_ctx G && deep_ty A end
with deep_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => deep_sub s && deep_tm t end.

Context (T : table K).
Fixpoint deep_ok_ctx G (d : ok_ctx K T G) {struct d} : pure_ctx G = true -> deep_ctx G = true
with deep_ok_ty G A (d : ok_ty K T G A) {struct d} : pure_ty A = true -> deep_ty A = true
with deep_ok_tm G t A (d : ok_tm K T G t A) {struct d} : pure_tm t = true -> deep_tm t = true
with deep_ok_sub G s D (d : ok_sub K T G s D) {struct d} : pure_sub s = true -> deep_sub s = true.
Proof.
  - destruct d as [|G A a b]; cbn; [reflexivity|]. intros p. apply andb_true_iff in p as [p q]. now rewrite (deep_ok_ctx G a p), (deep_ok_ty G A b q).
  - destruct d as [G|G A t u shape a b c|G A t u a b c|G A t u g gp a b c]; cbn; try discriminate; [reflexivity|]. intros p.
    apply andb_true_iff in p as [p q]. apply andb_true_iff in q as [q r].
    now rewrite (deep_ok_ty G A a p), (deep_ok_tm G t A b q), (deep_ok_tm G u A c r).
  - destruct d as [|G D A t u s ps pc pt side wd ty args|]; try discriminate; [reflexivity|]. intros p.
    change (deep_ctx D && (deep_ty (arr A t u) && deep_sub s) = true).
    now rewrite (deep_ok_ctx D wd pc), (deep_ok_ty D _ ty pt), (deep_ok_sub G s D args p).
  - destruct d as [|G s D t A a b]; cbn; [reflexivity|]. intros p. apply andb_true_iff in p as [p q].
    now rewrite (deep_ok_sub G s D a p), (deep_ok_tm G t _ b q).
Qed.
End Deep.

Lemma deep_last {K} (A : Ty K) : deep_ty A = true -> last_gaps A = true.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; auto; try discriminate; intros h; apply andb_true_iff in h as [h _]; auto. Qed.
