(* Filler tables, the premise (FIL) of spec §5.4.2, for a head that uses a cone
   over a diagram Θ with composite boundaries (Core/Cones.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Pure Core.Maps Core.Cones.
Import ListNotations.

Section Fillers.
Context {K : Type} (eqbK : K -> K -> bool).
(* Clause 2: only variables and coherences, all the way down *)
Definition pure_fillers (fs : @fillers K) := forallb (fun '(Q, B, Π) => deep_ctx Q && (deep_ty B && deep_tm Π)) fs.
(* What can be decided without typing: the diagram is pure, the entries are, and
   the keys are exactly the heads that occur, each once (clauses 3 and 4). The
   cones of the entries are pure too, which makes the premises below pure. *)
Definition table_ok (Θ : Ctx K) (fs : fillers) : bool :=
  deep_ctx Θ && (pure_fillers fs && (exact_keys eqbK Θ fs && (deep_ctx (cone_ctx eqbK fs Θ) &&
  forallb (fun '(Q, B, _) => deep_ctx (cone_ctx eqbK fs Q) && deep_ty (filler_ty eqbK fs Q B)) fs))).
(* Clause 1: each key is a coherence, and each entry has the type of the cone at it *)
Definition entry_premises (fs : fillers) (f : Ctx K * Ty K * Tm K) : list (premise K) := let '(Q, B, Π) := f in
  [is_tm Q (coh Q B (ids (len Q))) B; is_tm (cone_ctx eqbK fs Q) Π (filler_ty eqbK fs Q B)].
Definition table_premises (Θ : Ctx K) (fs : fillers) : list (premise K) :=
  is_ctx Θ :: flat_map (entry_premises fs) fs.

(* A table that passes is not changed by unfolding definitions, and its premises
   are not either: the part of `natural` (Core/Definitions.v) that concerns it. *)
Section Kept.
Context (m : @table_map K K) (kept : forall n, reverse m n = false) (to_coh : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s).
Lemma deep_ids n : @deep_sub K (ids n) = true. Proof. induction n; cbn; auto. now rewrite IHn. Qed.
Lemma fillers_kept fs : pure_fillers fs = true -> map (fun '(Q, B, Π) => (map_ctx m Q, map_ty m B, map_tm m Π)) fs = fs.
Proof.
  destruct (straight_deep m kept to_coh) as [ty [tm [cx _]]]. induction fs as [|[[Q B] Π] fs IH]; cbn [pure_fillers forallb map]; [reflexivity|].
  intros h. apply andb_true_iff in h as [a h]. apply andb_true_iff in a as [a b]. apply andb_true_iff in b as [b c]. now rewrite (cx Q a), (ty B b), (tm Π c), IH.
Qed.
Theorem premises_kept Θ fs : table_ok Θ fs = true -> map (map_premise m) (table_premises Θ fs) = table_premises Θ fs.
Proof.
  destruct (straight_deep m kept to_coh) as [ty [tm [cx _]]]. unfold table_ok. intros h.
  apply andb_true_iff in h as [a h]. apply andb_true_iff in h as [b h]. apply andb_true_iff in h as [_ h]. apply andb_true_iff in h as [_ c].
  unfold table_premises. cbn [map map_premise]. rewrite (cx Θ a). f_equal.
  enough (all : forall gs, pure_fillers gs = true -> forallb (fun '(Q, B, _) => deep_ctx (cone_ctx eqbK fs Q) && deep_ty (filler_ty eqbK fs Q B)) gs = true ->
    map (map_premise m) (flat_map (entry_premises fs) gs) = flat_map (entry_premises fs) gs) by (now apply all).
  induction gs as [|[[Q B] Π] gs IH]; [reflexivity|]. cbn [pure_fillers forallb]. intros p q.
  apply andb_true_iff in p as [p p']. apply andb_true_iff in p as [p1 p2]. apply andb_true_iff in p2 as [p2 p3].
  apply andb_true_iff in q as [q q']. apply andb_true_iff in q as [q1 q2].
  cbn [flat_map entry_premises app map map_premise]. rewrite (cx Q p1), (ty B p2), (tm Π p3), (cx _ q1), (ty _ q2), (IH p' q').
  rewrite tm; [reflexivity|]. cbn [deep_tm]. now rewrite p1, p2, deep_ids.
Qed.
End Kept.
End Fillers.
