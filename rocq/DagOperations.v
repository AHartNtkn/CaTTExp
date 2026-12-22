From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat PArith.BinPos FSets.FMapPositive Lia.
From CaTTExp Require Import TypingWith CheckWith Subst Weakening GrayMarks GrayMarksSubst
  CoreOperations KernelOperations DagTable.
Import ListNotations.

Fixpoint decide_scope_ty n (A : Ty kernel_name) : {scoped_ty n A} + {~ scoped_ty n A}
with decide_scope_tm n (t : Tm kernel_name) : {scoped_tm n t} + {~ scoped_tm n t}
with decide_scope_sub n (s : Sub kernel_name) : {scoped_sub n s} + {~ scoped_sub n s}.
Proof.
  - destruct A as [|A t u]; [now left|].
    cbn [scoped_ty]. destruct (decide_scope_ty n A), (decide_scope_tm n t), (decide_scope_tm n u);
      try (left; tauto); right; tauto.
  - destruct t as [i|D A s|k|k D ns A s]; cbn [scoped_tm].
    + apply Compare_dec.lt_dec.
    + apply decide_scope_sub.
    + now left.
    + apply decide_scope_sub.
  - destruct s as [|r t]; [now left|].
    cbn [scoped_sub]. destruct (decide_scope_sub n r), (decide_scope_tm n t);
      try (left; tauto); right; tauto.
Defined.

Definition kernel_context_scope (G : Ctx kernel_name) :=
  forall i A, lookup G i = Some A -> scoped_ty i A.

Fixpoint decide_context_scope G : {kernel_context_scope G} + {~ kernel_context_scope G}.
Proof.
  destruct G as [|G A].
  - left. intros i B; discriminate.
  - destruct (decide_context_scope G) as [prefix|bad_prefix],
      (decide_scope_ty (len G) A) as [entry|bad_entry].
    + left. intros i B found. cbn [lookup] in found. destruct (Nat.eqb i (len G)) eqn:at_end.
      * apply Nat.eqb_eq in at_end. subst i. now injection found as <-.
      * exact (prefix i B found).
    + right. intros scoped. apply bad_entry, scoped. cbn [lookup]. now rewrite Nat.eqb_refl.
    + right. intros scoped. apply bad_prefix. intros i B found.
      exact (scoped i B (lookup_extend G i B A found)).
    + right. intros scoped. apply bad_prefix. intros i B found.
      exact (scoped i B (lookup_extend G i B A found)).
Defined.

Definition decoded_interface D ns A verdict : option (operation_interface kernel_name) :=
  match decide_context_scope D, decide_scope_ty (len D) A with
  | left arity_scope, left result_scope =>
      Some {| operation_arity := D; operation_parameters := ns;
              operation_result := A; operation_verdict := verdict;
              operation_result_scoped := result_scope; operation_arity_scoped := arity_scope |}
  | _, _ => None
  end.

Inductive kernel_row :=
| ordinary_row : item -> kernel_row
| application_row : kernel_name -> list reference -> kernel_row
| seal_row : reference -> reference -> reference -> marks -> verdict -> kernel_row.

Record kernel_table := {
  kernel_entries : @table kernel_name;
  kernel_registry : kernel_seals
}.

Definition add_kernel_entry id value table :=
  {| kernel_entries := PositiveMap.add id value (kernel_entries table);
     kernel_registry := kernel_registry table |}.

Definition read_kernel_row id table row : option kernel_table :=
  match row with
  | ordinary_row item =>
      option_map (fun value => add_kernel_entry id value table) (eval_item (kernel_entries table) item)
  | application_row name args =>
      match kernel_heads (kernel_registry table) name, eval_args (kernel_entries table) args with
      | Some interface, Some arguments =>
          Some (add_kernel_entry id (term_entry (apply_kernel name interface arguments)) table)
      | _, _ => None
      end
  | seal_row name interface body params declared =>
      match PositiveMap.find interface (kernel_entries table), term_at (kernel_entries table) body with
      | Some (head_entry D A), Some witness =>
          match decoded_interface D params A declared with
          | Some entry =>
              option_map (fun registry => {| kernel_entries := kernel_entries table; kernel_registry := registry |})
                (register_seal (kernel_registry table) name entry witness)
          | None => None
          end
      | _, _ => None
      end
  end.

Fixpoint read_kernel_table_from id table rows : option kernel_table :=
  match rows with
  | [] => Some table
  | row :: rest =>
      match read_kernel_row id table row with
      | Some next => read_kernel_table_from (Pos.succ id) next rest
      | None => None
      end
  end.

Definition read_kernel_table := read_kernel_table_from 1%positive
  {| kernel_entries := PositiveMap.empty _; kernel_registry := no_seals |}.

Definition check_kernel_table rows root annotations expected_mark :=
  match read_kernel_table rows with
  | Some table =>
      match ctx_at (kernel_entries table) (query_ctx root),
            term_at (kernel_entries table) (query_term root),
            eval_rty (kernel_entries table) (query_ty root) with
      | Some G, Some t, Some A =>
          type_matches kernel_symbols (infer_kernel (kernel_registry table) annotations G t) A &&
          match expected_mark with
          | Some mark => includes_verdict (judge_kernel (kernel_registry table) annotations G t) mark
          | None => true
          end
      | _, _, _ => false
      end
  | None => false
  end.

Theorem check_kernel_table_sound rows root annotations expected_mark :
  check_kernel_table rows root annotations expected_mark = true ->
  { table & { G & { t & { A &
    ((read_kernel_table rows = Some table) *
     (ctx_at (kernel_entries table) (query_ctx root) = Some G) *
     (term_at (kernel_entries table) (query_term root) = Some t) *
     (eval_rty (kernel_entries table) (query_ty root) = Some A) *
     kernel_typed (kernel_registry table) annotations G t A *
     (match expected_mark with
      | Some mark => verdict_le mark (judge_kernel (kernel_registry table) annotations G t)
      | None => True
      end))%type } } } }.
Proof.
  unfold check_kernel_table.
  destruct (read_kernel_table rows) as [table|] eqn:parsed; [|discriminate].
  destruct (ctx_at (kernel_entries table) (query_ctx root)) as [G|] eqn:ctx; [|discriminate].
  destruct (term_at (kernel_entries table) (query_term root)) as [t|] eqn:term; [|discriminate].
  destruct (eval_rty (kernel_entries table) (query_ty root)) as [A|] eqn:ty; [|discriminate].
  intros accepted. apply andb_true_iff in accepted as [typed marks_checked].
  apply type_matches_sound in typed. apply infer_kernel_sound in typed.
  exists table, G, t, A. split; [repeat split; assumption|].
  destruct expected_mark; [now apply includes_verdict_sound|exact I].
Qed.
