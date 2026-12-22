From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import TypingWith CheckWith GrayMarks GrayMarksSubst DagTable
  Kernel.Marks Kernel.Typing Kernel.Definitions Kernel.Registry Kernel.Names.
Import ListNotations.

(* Certificates of the kernel: rows for terms, formers without an index, and
   opaque definitions, which are checked when they are read. *)
Inductive kernel_row :=
| ordinary_row : item -> kernel_row
| former_row : kernel_name -> list reference -> kernel_row
| definition_row : reference -> reference -> reference -> marks -> verdict -> kernel_row.

Record kernel_table := {
  kernel_entries : @table kernel_name;
  kernel_table_definitions : kernel_definitions
}.

Definition add_kernel_entry id value table :=
  {| kernel_entries := PositiveMap.add id value (kernel_entries table);
     kernel_table_definitions := kernel_table_definitions table |}.

Definition read_kernel_row fuel id table row : option kernel_table :=
  match row with
  | ordinary_row item =>
      option_map (fun value => add_kernel_entry id value table) (eval_item (kernel_entries table) item)
  | former_row name args =>
      option_map (fun arguments => add_kernel_entry id (term_entry (former name d_nil arguments)) table)
        (eval_args (kernel_entries table) args)
  | definition_row name interface body params declared =>
      match PositiveMap.find interface (kernel_entries table), term_at (kernel_entries table) body with
      | Some (head_entry D A), Some witness =>
          option_map (fun defs => {| kernel_entries := kernel_entries table; kernel_table_definitions := defs |})
            (define_opaque fuel (kernel_table_definitions table) name
              (Build_request kernel_names D params A declared witness))
      | _, _ => None
      end
  end.

Fixpoint read_kernel_table_from fuel id table rows : option kernel_table :=
  match rows with
  | [] => Some table
  | row :: rest =>
      match read_kernel_row fuel id table row with
      | Some next => read_kernel_table_from fuel (Pos.succ id) next rest
      | None => None
      end
  end.

(* Every premise that a former in the table reads was built by earlier rows. *)
Definition table_fuel (rows : list kernel_row) := S (length rows).

Definition read_kernel_table rows := read_kernel_table_from (table_fuel rows) 1%positive
  {| kernel_entries := PositiveMap.empty _; kernel_table_definitions := no_definitions |} rows.

Definition check_kernel_table rows root annotations expected_mark :=
  match read_kernel_table rows with
  | Some table =>
      let defs := kernel_table_definitions table in
      match ctx_at (kernel_entries table) (query_ctx root),
            term_at (kernel_entries table) (query_term root),
            eval_rty (kernel_entries table) (query_ty root) with
      | Some G, Some t, Some A =>
          type_matches kernel_names (infer_term (table_fuel rows) defs annotations G t) A &&
          match expected_mark with
          | Some mark => includes_verdict (judge_term defs annotations G t) mark
          | None => true
          end
      | _, _, _ => false
      end
  | None => false
  end.

Lemma read_registered fuel rows : forall id table next,
  read_kernel_table_from fuel id table rows = Some next ->
  kernel_registered (kernel_table_definitions table) ->
  kernel_registered (kernel_table_definitions next).
Proof.
  induction rows as [|row rows IH]; intros id table next; cbn [read_kernel_table_from].
  { now intros [= <-]. }
  destruct (read_kernel_row fuel id table row) as [middle|] eqn:here; [|discriminate].
  intros read made. apply (IH _ _ _ read). clear IH read. destruct row as [raw|name args|name head body params mark];
    cbn [read_kernel_row] in here.
  - destruct (eval_item _ raw); [|discriminate]. now injection here as <-.
  - destruct (eval_args _ args); [|discriminate]. now injection here as <-.
  - destruct (PositiveMap.find head _) as [[| |D A]|]; try discriminate.
    destruct (term_at _ body) as [witness|]; [|discriminate].
    destruct (define_opaque _ _ _ _) as [defs|] eqn:added; [|discriminate].
    injection here as <-. exact (define_one _ _ _ _ _ _ _ _ made added).
Qed.

(* An accepted table gives a typed term, with the requested marks, over
   definitions that were all checked, so [kernel_conservative] applies. *)
Theorem check_kernel_table_sound rows root annotations expected_mark :
  check_kernel_table rows root annotations expected_mark = true ->
  { table & { G & { t & { A &
    ((read_kernel_table rows = Some table) *
     (ctx_at (kernel_entries table) (query_ctx root) = Some G) *
     (term_at (kernel_entries table) (query_term root) = Some t) *
     (eval_rty (kernel_entries table) (query_ty root) = Some A) *
     kernel_registered (kernel_table_definitions table) *
     kernel_typed (kernel_table_definitions table) annotations G t A *
     (match expected_mark with
      | Some mark => verdict_le mark (judge_term (kernel_table_definitions table) annotations G t)
      | None => True
      end))%type } } } }.
Proof.
  unfold check_kernel_table.
  destruct (read_kernel_table rows) as [table|] eqn:parsed; [|discriminate].
  destruct (ctx_at (kernel_entries table) (query_ctx root)) as [G|] eqn:ctx; [|discriminate].
  destruct (term_at (kernel_entries table) (query_term root)) as [t|] eqn:term; [|discriminate].
  destruct (eval_rty (kernel_entries table) (query_ty root)) as [A|] eqn:ty; [|discriminate].
  intros accepted. apply andb_true_iff in accepted as [typed marks_checked].
  apply type_matches_sound in typed. apply infer_term_sound in typed.
  pose proof (read_registered _ _ _ _ _ parsed (nothing_defined _ _ _)) as made.
  exists table, G, t, A. repeat split; try assumption.
  destruct expected_mark; [now apply includes_verdict_sound|exact I].
Qed.
