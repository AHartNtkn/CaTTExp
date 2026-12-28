(* Pure CaTT with ≡ at the levels from m on, in every dimension.

   The levels of a cell are the levels of its type: t →_B u has the level dim B + 1. Raising
   a context, a type or a term at m reads every → of level m or more as ≡. A coherence whose
   type has dimension m or more is then one of the coherence rule of Core/Contract.v, and the
   other ones stay as they are.

   A raised pasting context is built from pairs ([raised_pairs]), so its contraction is known,
   and a raised coherence is typed as soon as the side condition holds ([raised_coh]). That
   condition is a computation, [accepts]. So a proof about typing in pure CaTT that is
   generic in the side condition gives one about raised terms. SortedComposites.v uses
   that for composites. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Pasting PastingCheck Surface.Words Surface.Composites.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Dag Core.Contract Core.ContractDeep Core.ContractOrder Core.ContractInduction Core.ContractInverse Core.ContractNatural Core.PairContexts.
Import ListNotations.
Module W := CaTTExp.Surface.Words.
Local Abbreviation E := Empty_set.

Section Raise.
Context {K : Type} (rule : coh_name -> K) (m : nat).
Definition level_ty j : Ty K -> Tm K -> Tm K -> Ty K := if m <=? j then eqv else arr_last.
Definition coh_at n (D : Ctx K) (A : Ty K) (s : Sub K) : Tm K := if m <=? n then coh_ rule D A s else coh D A s.
Fixpoint up_ty (A : Old.Ty E) : Ty K := match A with
  | Old.star => star
  | Old.arr B t u => level_ty (S (Old.dim _ B)) (up_ty B) (up_tm t) (up_tm u) end
with up_tm (t : Old.Tm E) : Tm K := match t with
  | Old.var i => var i
  | Old.coh D A s => coh_at (Old.dim _ A) (up_ctx D) (up_ty A) (up_sub s)
  | Old.cst k | Old.former k _ _ => match k with end end
with up_ctx (G : Old.Ctx E) : Ctx K := match G with
  | Old.empty => empty
  | Old.extend G A => extend (up_ctx G) (up_ty A) end
with up_sub (s : Old.Sub E) : Sub K := match s with
  | Old.sub_empty => sub_empty
  | Old.sub_extend s t => sub_extend (up_sub s) (up_tm t) end.

Lemma up_arr A t u : up_ty (Old.arr A t u) = level_ty (S (Old.dim _ A)) (up_ty A) (up_tm t) (up_tm u). Proof. reflexivity. Qed.
Lemma up_coh D A s : up_tm (Old.coh D A s) = coh_at (Old.dim _ A) (up_ctx D) (up_ty A) (up_sub s). Proof. reflexivity. Qed.
Lemma up_len G : len (up_ctx G) = Old.len G. Proof. induction G; cbn; auto. Qed.
Lemma up_sub_len s : sub_len (up_sub s) = Old.sub_len _ s. Proof. induction s; cbn; auto. Qed.
Lemma up_lookup G i : lookup (up_ctx G) i = option_map up_ty (Old.lookup G i).
Proof. induction G as [|G IH A]; cbn; auto. rewrite up_len. destruct (Nat.eqb i (Old.len G)); auto. Qed.
Lemma up_sub_lookup s i : sub_lookup (up_sub s) i = up_tm (Old.sub_lookup _ s i).
Proof. induction s as [|s IH t]; cbn; auto. rewrite up_sub_len. destruct (Nat.eqb i (Old.sub_len _ s)); auto. Qed.
Lemma level_subst j A t u s : subst_ty (level_ty j A t u) s = level_ty j (subst_ty A s) (subst_tm t s) (subst_tm u s).
Proof. unfold level_ty. now destruct (m <=? j). Qed.
Lemma coh_at_subst n D A s r : subst_tm (coh_at n D A s) r = coh_at n D A (compose s r).
Proof. unfold coh_at. destruct (m <=? n); [apply coherence_subst|reflexivity]. Qed.
Lemma up_subst : (forall A s, up_ty (Old.subst_ty A s) = subst_ty (up_ty A) (up_sub s)) /\
  (forall t s, up_tm (Old.subst_tm _ t s) = subst_tm (up_tm t) (up_sub s)) /\ (forall r s, up_sub (Old.compose _ r s) = compose (up_sub r) (up_sub s)).
Proof.
  enough (both : (forall t s, up_tm (Old.subst_tm _ t s) = subst_tm (up_tm t) (up_sub s)) /\ (forall r s, up_sub (Old.compose _ r s) = compose (up_sub r) (up_sub s))).
  { destruct both as [tm sb]. split; [|split; assumption]. intros A; induction A as [|B IH t u]; intros s; cbn; [reflexivity|]. now rewrite level_subst, IH, !tm, W.dim_subst. }
  pose proof (Old.syntax_data_ind E (fun _ => True) (fun t => forall s, up_tm (Old.subst_tm _ t s) = subst_tm (up_tm t) (up_sub s)) (fun _ => True)
    (fun r => forall s, up_sub (Old.compose _ r s) = compose (up_sub r) (up_sub s)) (fun _ => True)) as all.
  split; apply all; cbn; intros; try exact I; try match goal with k : E |- _ => destruct k end; auto; try (symmetry; apply up_sub_lookup); try (f_equal; auto); rewrite coh_at_subst; f_equal; auto.
Qed.

(* ** Typing *)
Section Typed.
Context (T : table K).
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis T_pasting : forall D, pasting K T D = is_pasting D.
Hypothesis T_coherence : forall D A t u, coherence_case K T D A t u = gray_coherence D A t u.
Hypothesis T_operation : forall D A t u, operation_case K T D A t u = gray_operation D A t u.
Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T). Local Abbreviation ok_tm := (ok_tm K T). Local Abbreviation ok_sub := (ok_sub K T).
Local Abbreviation pdeep_ty := (pdeep_ty rule (same_name K T)). Local Abbreviation pdeep_tm := (pdeep_tm rule (same_name K T)).
Local Abbreviation pdeep_ctx := (pdeep_ctx rule (same_name K T)). Local Abbreviation pdeep_sub := (pdeep_sub rule (same_name K T)).

Lemma level_deep j A t u : pdeep_ty (level_ty j A t u) = pdeep_ty A && (pdeep_tm t && pdeep_tm u).
Proof. unfold level_ty. now destruct (m <=? j). Qed.
Lemma up_deep : (forall A, pdeep_ty (up_ty A) = true) /\ (forall t, pdeep_tm (up_tm t) = true) /\ (forall G, pdeep_ctx (up_ctx G) = true) /\ (forall s, pdeep_sub (up_sub s) = true).
Proof.
  pose proof (Old.syntax_data_ind E (fun A => pdeep_ty (up_ty A) = true) (fun t => pdeep_tm (up_tm t) = true) (fun G => pdeep_ctx (up_ctx G) = true) (fun s => pdeep_sub (up_sub s) = true) (fun _ => True)) as all.
  repeat split; apply all; cbn [up_ty up_tm up_ctx up_sub]; intros; try exact I; try match goal with k : E |- _ => destruct k end; auto.
  all: try (rewrite level_deep, !andb_true_iff; auto; fail); try (cbn; rewrite andb_true_iff; auto; fail).
  all: unfold coh_at; destruct (m <=? _); [now apply (pdeep_coh rule (same_name K T) name_refl)|rewrite pdeep_plain, !andb_true_iff; auto].
Qed.
Lemma up_last A : last_gaps (up_ty A) = true.
Proof. induction A as [|B IH t u]; [reflexivity|]. cbn [up_ty]. unfold level_ty. now destruct (m <=? _). Qed.
Lemma up_arrows A : Old.dim _ A < m -> has_arrows (up_ty A) = true.
Proof. destruct A as [|B t u]; [reflexivity|]. cbn. intros lt. unfold level_ty. now rewrite (proj2 (Nat.leb_gt _ _) lt). Qed.
Lemma up_dim A : dim (up_ty A) = Old.dim _ A.
Proof. induction A as [|B IH t u]; [reflexivity|]. cbn. unfold level_ty. destruct (m <=? _); cbn; now rewrite IH. Qed.
Lemma level_ok G A t u : ok_ty G (up_ty A) -> ok_tm G t (up_ty A) -> ok_tm G u (up_ty A) -> ok_ty G (level_ty (S (Old.dim _ A)) (up_ty A) t u).
Proof.
  intros dA dt du. unfold level_ty. destruct (m <=? S (Old.dim _ A)) eqn:le; [|apply Nat.leb_gt in le]; constructor; auto. apply up_arrows. lia.
Qed.

(* A pasting context is raised to one that is built from pairs *)
Lemma raised_dangling D x A : Pasting.dangling D x A -> { G & { k & pairs rule T (up_ctx D) G k } } * ok_ty (up_ctx D) (up_ty A) * ok_tm (up_ctx D) (var x) (up_ty A).
Proof.
  induction 1 as [|D x A _ [[[G [k p]] dA] dx]|D f A x y _ [[p dA] df]].
  - split; [split; [eexists _, _; exact (pair_point rule T)|constructor]|now constructor].
  - destruct (pairs_typed rule T rows name_refl _ _ _ p) as [[wD wG] dk]. cbn [up_ctx up_ty up_tm]. rewrite <- up_len.
    assert (w : ok_ctx (extend (up_ctx D) (up_ty A))) by now constructor.
    assert (dB : ok_ty (extend (up_ctx D) (up_ty A)) (level_ty (S (Old.dim _ A)) (up_ty A) (var x) (var (len (up_ctx D))))).
    { apply level_ok; [now apply wk_ty|now apply wk_tm|constructor; apply lookup_last]. }
    split; [split|].
    + unfold level_ty. destruct (m <=? S (Old.dim _ A)) eqn:le; [|apply Nat.leb_gt in le]; (eexists; eexists); [apply pair_cell|apply pair_arrow]; try exact p; auto; [apply up_last|apply up_arrows; lia].
    + apply wk_ty; [now constructor|exact dB].
    + change (S (len (up_ctx D))) with (len (extend (up_ctx D) (up_ty A))). exact (last_ok T _ _).
  - split; [split; [exact p|]|].
    + cbn [up_ty] in dA. revert dA. unfold level_ty. destruct (m <=? _); intros dA; now inversion dA; subst.
    + cbn [up_ty up_tm] in dA. revert dA. unfold level_ty. destruct (m <=? _); intros dA; now inversion dA; subst.
Qed.
Lemma raised_pairs D : Pasting.pasting D -> { G & { k & pairs rule T (up_ctx D) G k } }.
Proof. intros [G x d]. apply (raised_dangling _ _ _ d). Qed.
Lemma raised_ctx D : Pasting.pasting D -> ok_ctx (up_ctx D).
Proof. intros p. destruct (raised_pairs D p) as [G [k q]]. apply (pairs_typed rule T rows name_refl _ _ _ q). Qed.

(* The side condition of a raised coherence *)
Definition accepts (D : Old.Ctx E) (A : Old.Ty E) : bool := if m <=? Old.dim _ A
  then match contraction rule all (up_ctx D) with Some (G, k, _) => globular_accept G (subst_ty (up_ty A) k) | None => false end
  else is_pasting (up_ctx D) && (pure_ctx (up_ctx D) && (pure_ty (up_ty A) && match up_ty A with
    | arr B t u => gray_coherence (up_ctx D) B t u || gray_operation (up_ctx D) B t u | _ => false end)).
Theorem raised_coh D A G s : Pasting.pasting D -> ok_ty (up_ctx D) (up_ty A) -> accepts D A = true -> ok_sub G s (up_ctx D) ->
  ok_tm G (coh_at (Old.dim _ A) (up_ctx D) (up_ty A) s) (subst_ty (up_ty A) s).
Proof.
  intros pD dA ac ds. unfold accepts, coh_at in *. destruct (m <=? Old.dim _ A).
  - destruct (raised_pairs D pD) as [G0 [k q]].
    assert (c : exists l, contraction rule all (up_ctx D) = Some (G0, k, l)) by (destruct (contraction_pairs rule T rows plain name_refl _ _ _ q) as [l [c _]]; eauto).
    apply (pairs_coherence rule T rows plain name_refl _ G0 k); auto; [apply up_deep|apply up_deep|]. destruct c as [l c]. now rewrite c in ac.
  - apply andb_true_iff in ac as [a1 ac]. apply andb_true_iff in ac as [a2 ac]. apply andb_true_iff in ac as [a3 ac]. pose proof (up_last A) as lu. destruct (up_ty A) as [|B t u [|g]|]; try discriminate; try (cbn in lu; discriminate).
    apply (ok_coh K T); auto; [now rewrite T_pasting|now rewrite T_coherence, T_operation|now apply raised_ctx].
Qed.

(* The judgment on raised terms, with the rules of pure CaTT *)
Definition is_tm (G : Old.Ctx E) (t : Old.Tm E) (A : Old.Ty E) : Type := ok_ty (up_ctx G) (up_ty A) * ok_tm (up_ctx G) (up_tm t) (up_ty A).
Definition is_sub (G : Old.Ctx E) (s : Old.Sub E) (D : Old.Ctx E) : Type := ok_sub (up_ctx G) (up_sub s) (up_ctx D).
Lemma is_arr G A t u : is_tm G t A -> is_tm G u A -> ok_ty (up_ctx G) (up_ty (Old.arr A t u)).
Proof. intros [dA dt] [_ du]. now apply level_ok. Qed.
Lemma is_coh G D A t u s : Pasting.pasting D -> ok_ty (up_ctx D) (up_ty (Old.arr A t u)) -> accepts D (Old.arr A t u) = true -> is_sub G s D ->
  is_tm G (Old.coh D (Old.arr A t u) s) (Old.subst_ty (Old.arr A t u) s).
Proof.
  intros pD dA ac ds. unfold is_tm. rewrite (proj1 up_subst). split; [|now apply raised_coh].
  exact (ty_subst K T _ _ _ ds (ctx_scope K T _ (raised_ctx D pD)) _ dA).
Qed.
End Typed.
End Raise.
