From Stdlib Require Import PArith.BinPos Bool.Bool Lists.List FSets.FMapPositive.
From CaTTExp Require Import Syntax TypingWith CheckWith.
Import ListNotations.

(* An internal reference is one greater than the zero-based file ID.
   Binary positive keys avoid linear lookups in large tables. *)
Definition reference := positive.

Inductive rty :=
| rstar : rty
| rarr : rty -> reference -> reference -> rty.

Fixpoint rty_eqb (A B : rty) : bool :=
  match A, B with
  | rstar, rstar => true
  | rarr A' x y, rarr B' x' y' =>
      rty_eqb A' B' && (Pos.eqb x x' && Pos.eqb y y')
  | _, _ => false
  end.

Lemma rty_eqb_sound A B : rty_eqb A B = true -> A = B.
Proof.
  revert B. induction A as [|A IH x y]; intros [|B x' y']; cbn [rty_eqb];
    try discriminate; [reflexivity|].
  rewrite !andb_true_iff, !Pos.eqb_eq.
  intros [base [src tgt]]. now rewrite (IH B base), src, tgt.
Qed.

Inductive item :=
| item_var : nat -> item
| item_coh : reference -> list reference -> item
| item_empty : item
| item_extend : reference -> rty -> item
| item_head : reference -> rty -> item.

Section Table.
Context {K : Type}.

Inductive entry :=
| term_entry : Tm K -> entry
| ctx_entry : Ctx K -> entry
| head_entry : Ctx K -> Ty K -> entry.

Definition table := PositiveMap.t entry.

Definition term_at (prefix : table) (id : reference) : option (Tm K) :=
  match PositiveMap.find id prefix with Some (term_entry t) => Some t | _ => None end.

Definition ctx_at (prefix : table) (id : reference) : option (Ctx K) :=
  match PositiveMap.find id prefix with Some (ctx_entry G) => Some G | _ => None end.

Fixpoint eval_rty (prefix : table) (A : rty) : option (Ty K) :=
  match A with
  | rstar => Some star
  | rarr B x y =>
      match eval_rty prefix B, term_at prefix x, term_at prefix y with
      | Some B', Some t, Some u => Some (arr B' t u)
      | _, _, _ => None
      end
  end.

(* The file lists coherence arguments last first, matching snoc syntax. *)
Fixpoint eval_args (prefix : table) (args : list reference) : option (Sub K) :=
  match args with
  | [] => Some sub_empty
  | id :: rest =>
      match term_at prefix id, eval_args prefix rest with
      | Some t, Some r => Some (sub_extend r t)
      | _, _ => None
      end
  end.

Definition eval_item (prefix : table) (raw : item) : option entry :=
  match raw with
  | item_var i => Some (term_entry (var i))
  | item_coh h args =>
      match PositiveMap.find h prefix, eval_args prefix args with
      | Some (head_entry G A), Some s => Some (term_entry (coh G A s))
      | _, _ => None
      end
  | item_empty => Some (ctx_entry empty)
  | item_extend c A =>
      match ctx_at prefix c, eval_rty prefix A with
      | Some G, Some B => Some (ctx_entry (extend G B))
      | _, _ => None
      end
  | item_head c A =>
      match ctx_at prefix c, eval_rty prefix A with
      | Some G, Some B => Some (head_entry G B)
      | _, _ => None
      end
  end.

(* Each entry is constructed exactly once. Any forward, absent, or
   wrong-kind reference fails because it is looked up in the prefix. *)
Fixpoint read_items (next : reference) (prefix : table) (items : list item) : option table :=
  match items with
  | [] => Some prefix
  | raw :: rest =>
      match eval_item prefix raw with
      | Some value => read_items (Pos.succ next) (PositiveMap.add next value prefix) rest
      | None => None
      end
  end.

Definition read_table := read_items 1%positive (PositiveMap.empty entry).

End Table.

Record query := {
  query_ctx : reference;
  query_term : reference;
  query_ty : rty
}.

Section Check.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

(* This is a reference verdict for the table format. The term checker
   still walks the denotation, so it does not yet realize DAG checking costs. *)
Definition check_query (items : list item) (q : query) : bool :=
  match @read_table K items with
  | Some prefix =>
      match ctx_at prefix (query_ctx q), term_at prefix (query_term q),
            eval_rty prefix (query_ty q) with
      | Some G, Some t, Some A => type_matches sig (infer sig side G t) A
      | _, _, _ => false
      end
  | None => false
  end.

Theorem check_query_sound items q : check_query items q = true ->
  { prefix : table &
    { G : Ctx K & { t : Tm K & { A : Ty K &
      ((read_table items = Some prefix) *
      (ctx_at prefix (query_ctx q) = Some G) *
      (term_at prefix (query_term q) = Some t) *
      (eval_rty prefix (query_ty q) = Some A) *
      wf_tm sig side G t A)%type } } } }.
Proof.
  unfold check_query.
  destruct (read_table items) as [prefix|] eqn:parsed; [|discriminate].
  destruct (ctx_at prefix (query_ctx q)) as [G|] eqn:ctx; [|discriminate].
  destruct (term_at prefix (query_term q)) as [t|] eqn:term; [|discriminate].
  destruct (eval_rty prefix (query_ty q)) as [A|] eqn:ty; [|discriminate].
  intros checked. apply type_matches_sound in checked.
  exists prefix, G, t, A.
  repeat split; try assumption.
  exact (infer_sound sig side G t A checked).
Qed.

End Check.
