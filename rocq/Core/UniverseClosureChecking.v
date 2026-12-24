(* The literal closure premises. Slot enumeration uses the structure
   signature, its object ends, and its parameter telescope. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel Core.FibData
  Core.CheckerComplete Core.Subst
  Core.Structures Core.StructuresGrpd Core.PullbackShape Core.StructureNames
  Core.UniverseDeclarations Core.UniverseClosure Core.UniverseDeclarationTypes
  Core.UniverseEquivalences Core.UniverseMembership.
From CaTTExp Require Core.Shared.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation st := (@structure declaration_name).
Local Abbreviation cell := (@rule declaration_name).
Local Abbreviation mm := (@multimap declaration_name).
Local Abbreviation same := (same_head declaration_eqb).

Definition read_presentation_signature first q i (ix : Data K) : option (Ctx K) :=
  match ix with
  | d_ctx E [] (d_ctx D [] d_nil) =>
      if data_ok st cell same mm first q E D && sort_entry q E i then Some E else None
  | _ =>
      match structure_sig st cell same mm first q ix with
      | Some E => if sort_entry q E i then Some E else None
      | None => None
      end
  end.

Fixpoint collect_slots {A B : Type} (read : A -> option (list B)) (xs : list A)
    : option (list B) :=
  match xs with
  | [] => Some []
  | x :: rest =>
      match read x, collect_slots read rest with
      | Some here, Some later => Some (here ++ later)
      | _, _ => None
      end
  end.

Definition fixed_slot ambient (t : Tm K) : option (list (Tm K)) :=
  if tm_in ambient t then Some [t] else None.

(* The Boolean marks an open object position. Fixed extensions expose
   the fixed object and its base, never the proof or either map. *)
Definition source_leaf_slots first q (E : Ctx K) (t : Tm K)
    : list (bool * Tm K) :=
  match classify st same mm q E t with
  | Some (p_ext _ _) =>
      match ext_args st same t with
      | Some (N, P, _, _, _) => [(false, N); (false, P)]
      | None => []
      end
  | Some p_open =>
      if fixed_base_pullback st same q E t then
        match read_pullback st same t with
        | Some span =>
            let left := left_object span in
            let right := right_object span in
            [(carrier_leaf q E left, left); (false, base_object span);
             (carrier_leaf q E right, right)]
        | None => []
        end
      else if negb first && prod_source st same q E t then
        match t with
        | former _ _ args => map (fun a => (carrier_leaf q E a, a)) (sub_list args)
        | _ => []
        end
      else [(true, t)]
  | _ => [(first || carrier_leaf q E t, t)]
  end.

Definition signature_source_slots first q (E : Ctx K) (t : Tm K)
    : list (bool * Tm K) :=
  match list_args same mm t with
  | Some ts => flat_map (source_leaf_slots first q E) ts
  | None => source_leaf_slots first q E t
  end.

Definition signature_entry_slots first q (E : Ctx K) j : list (bool * Tm K) :=
  match lookup E j with
  | Some A =>
      match cshape_of A with
      | Some (c_op source target) | Some (c_cells _ source target) =>
          signature_source_slots first q E source ++
          (if first then [(carrier_leaf q E target, target)]
           else source_leaf_slots true q E target)
      | _ => []
      end
  | None => []
  end.

(* The ambient context is the context of the generic fibre. Variables
   introduced by a signature are placed above it. This permits descent
   through open slots without treating bound carriers as external. *)
Fixpoint presentation_slots fuel ambient fresh (t : Tm K) : option (list (Tm K)) :=
  match fuel with
  | 0 => None
  | S remaining =>
      match t with
      | former (structure (mk_st s_form first q i)) ix s =>
          if Nat.eqb (sub_len s) q then
            match read_presentation_signature first q i ix with
            | Some E =>
                let next := fresh + (len E - q) in
                let generic := extend_sub s fresh (len E - q) in
                let slot (open : bool) (a : Tm K) :=
                  if open then
                    match a with
                    | var k => if Nat.ltb k ambient then Some [a] else Some []
                    | _ => presentation_slots remaining ambient next a
                    end
                  else fixed_slot ambient a in
                let parameter j :=
                  match lookup E j with
                  | Some star => slot (param_open st same mm first q E j) (sub_lookup s j)
                  | _ => Some []
                  end in
                let entry_slots :=
                  flat_map (signature_entry_slots first q E) (seq q (len E - q)) in
                let entry_slot '(open, a) :=
                  match a with
                  | var _ => Some []
                  | _ => slot open (subst_tm a generic)
                  end in
                match collect_slots parameter (seq 0 q), collect_slots entry_slot entry_slots with
                | Some inputs, Some bodies => Some (inputs ++ bodies)
                | _, _ => None
                end
            | None => None
            end
          else None
      | _ => fixed_slot ambient t
      end
  end.

Inductive fibre_expression :=
| ExternalObject (object : Tm K)
| SignatureObject (object : Tm K).

Definition displayed_object (expression : fibre_expression) : Tm K :=
  match expression with ExternalObject t | SignatureObject t => t end.

Definition external_objects fuel ambient (expression : fibre_expression) : option (list (Tm K)) :=
  match expression with
  | ExternalObject t => fixed_slot ambient t
  | SignatureObject (former (structure (mk_st s_form first q i)) ix s) =>
      presentation_slots fuel ambient ambient (former (structure (mk_st s_form first q i)) ix s)
  | SignatureObject _ => None
  end.

Record fibre_presentation := {
  expression : fibre_expression;
  compared_fibre : Tm K;
  object_memberships : list (Tm K * Tm K)
}.

Definition generated_family (n : nat) : list (Tm K) :=
  [entry n 3; entry n 0; entry n 4].

Definition unit_object : Tm K := relabel_tm include_fill point.
Definition map_to_unit : Tm K := relabel_tm include_fill (terminal_map (var 0)).

Definition member_type (i : nat) (s : Sub K) : Ty K :=
  match i with
  | 0 => subst_ty (relabel_ty include_fill (image_comparison_type (var 0) (var 1) (var 2))) s
  | _ => subst_ty (relabel_ty include_fill (image_arrow_type (var 0) (var 1) (var 2) (var 3))) s
  end.

Definition representation_data (family : nat) (X P t : Tm K) : list (Tm K) :=
  let args := subs ([X; P; t] ++ generated_family family) in
  [subst_tm (relabel_tm include_fill (representations (ids 6))) args;
   P;
   subst_tm (relabel_tm include_fill (representation_projection (ids 6))) args].

Definition check_local fuel es G t A : bool :=
  available_tm es t && Typing.checks K (declaration_table es) fuel G t A.

Definition check_membership fuel es family G X (w : Tm K * Tm K) : bool :=
  let '(c, d) := w in
  let data := representation_data family X unit_object (subst_tm map_to_unit (subs [X])) in
  check_local fuel es G c (member_type 0 (subs data)) &&
  check_local fuel es G d (member_type 1 (subs (data ++ [c]))).

Fixpoint check_memberships fuel es family G objects witnesses : bool :=
  match objects, witnesses with
  | [], [] => true
  | X :: tail, witness :: rest =>
      check_membership fuel es family G X witness &&
      check_memberships fuel es family G tail rest
  | _, _ => false
  end.

Definition check_presentation fuel es family G X (p : fibre_presentation) : bool :=
  let T := displayed_object (expression p) in
  check_local fuel es G T star &&
  check_local fuel es G (compared_fibre p) (eqv star X T) &&
  match external_objects fuel (len G) (expression p) with
  | Some objects => check_memberships fuel es family G objects (object_memberships p)
  | None => false
  end.

Record universe_state := {
  declaration_fields : registry;
  universe_families : list nat
}.

Definition empty_universe_state := {| declaration_fields := []; universe_families := [] |}.

Inductive universe_declaration :=
| Generate (seed : Tm K)
| Close (family : nat) (diagram : Sub K) (base total : fibre_presentation).

Definition declaration_diagram := relabel_ctx include_fill closure_diagram.

Definition check_diagram fuel es (diagram : Sub K) : bool :=
  sub_in 0 diagram && available_sub es diagram &&
  check_sub K (declaration_table es) (check_premises K (declaration_table es) fuel)
    empty diagram declaration_diagram.

Definition point_context (diagram : Sub K) (object_index : nat) : Ctx K :=
  extend empty (hom unit_object (sub_lookup diagram object_index)).

Definition fibre_at (diagram : Sub K) (fibre : Tm Fill.K) : Tm K :=
  subst_tm (relabel_tm include_fill fibre) (sub_extend diagram (var 0)).

Definition closure_fields (es : registry) family (diagram : Sub K) : list (Ty K) :=
  let data := representation_data family (sub_lookup diagram 5) (sub_lookup diagram 0)
    (subst_tm (relabel_tm include_fill composite) diagram) in
  [member_type 0 (subs data);
   member_type 1 (subs (data ++ [entry (length es) 0]))].

Definition check_closure fuel state family diagram base total : bool :=
  let es := declaration_fields state in
  existsb (Nat.eqb family) (universe_families state) &&
  check_diagram fuel es diagram &&
  check_presentation fuel es family (point_context diagram 0) (fibre_at diagram base_fibre) base &&
  check_presentation fuel es family (point_context diagram 3) (fibre_at diagram total_fibre) total.

Definition admit_declaration fuel state (d : universe_declaration) : option universe_state :=
  let es := declaration_fields state in
  match d with
  | Generate seed =>
      match admit_generation fuel es seed with
      | Some next =>
          Some {| declaration_fields := next;
                  universe_families := universe_families state ++ [length es] |}
      | None => None
      end
  | Close family diagram base total =>
      if check_closure fuel state family diagram base total then
        let fields := closure_fields es family diagram in
        if check_fields fuel es [] fields then
          Some {| declaration_fields := es ++ [fields]; universe_families := universe_families state |}
        else None
      else None
  end.

Fixpoint check_declarations fuel state (ds : list universe_declaration) : option universe_state :=
  match ds with
  | [] => Some state
  | d :: tail =>
      match admit_declaration fuel state d with
      | Some next => check_declarations fuel next tail
      | None => None
      end
  end.

Definition check_universe_program fuel := check_declarations fuel empty_universe_state.

Definition local_formed es G t A :=
  ((available_tm es t = true) * (ok_ctx K (declaration_table es) G *
    ok_tm K (declaration_table es) G t A))%type.

Lemma check_local_sound fuel es G t A :
  check_local fuel es G t A = true -> local_formed es G t A.
Proof.
  unfold check_local. intros checked.
  apply andb_true_iff in checked as [available typed].
  exact (available, checks_sound K _ fuel _ _ _ typed).
Qed.

Definition membership_formed es family G X (w : Tm K * Tm K) :=
  let '(c, d) := w in
  let data := representation_data family X unit_object (subst_tm map_to_unit (subs [X])) in
  (local_formed es G c (member_type 0 (subs data)) *
   local_formed es G d (member_type 1 (subs (data ++ [c]))))%type.

Lemma check_membership_sound fuel es family G X w :
  check_membership fuel es family G X w = true -> membership_formed es family G X w.
Proof.
  destruct w as [c d]. cbn [check_membership membership_formed].
  intros checked. apply andb_true_iff in checked as [comparison arrow].
  split; now apply (check_local_sound fuel).
Qed.

Inductive memberships_formed es family G : list (Tm K) -> list (Tm K * Tm K) -> Type :=
| no_memberships : memberships_formed es family G [] []
| next_membership X objects w witnesses :
    membership_formed es family G X w ->
    memberships_formed es family G objects witnesses ->
    memberships_formed es family G (X :: objects) (w :: witnesses).

Lemma check_memberships_sound fuel es family G objects witnesses :
  check_memberships fuel es family G objects witnesses = true ->
  memberships_formed es family G objects witnesses.
Proof.
  revert witnesses. induction objects as [|X tail IH]; intros [|w rest] checked;
    try discriminate; [constructor|].
  cbn [check_memberships] in checked.
  apply andb_true_iff in checked as [here later].
  constructor; [now apply (check_membership_sound fuel)|now apply IH].
Qed.

Record presentation_formed fuel es family G X (p : fibre_presentation) := {
  presentation_object_formed : local_formed es G (displayed_object (expression p)) star;
  presentation_comparison_formed :
    local_formed es G (compared_fibre p) (eqv star X (displayed_object (expression p)));
  external_slots : list (Tm K);
  external_slots_read : external_objects fuel (len G) (expression p) = Some external_slots;
  external_slots_formed : memberships_formed es family G external_slots (object_memberships p)
}.

Lemma check_presentation_sound fuel es family G X p :
  check_presentation fuel es family G X p = true -> presentation_formed fuel es family G X p.
Proof.
  unfold check_presentation. intros checked.
  apply andb_true_iff in checked as [prefix members].
  apply andb_true_iff in prefix as [term comparison].
  destruct (external_objects fuel (len G) (expression p)) as [objects|] eqn:read;
    [|discriminate].
  exact {| presentation_object_formed := check_local_sound _ _ _ _ _ term;
           presentation_comparison_formed := check_local_sound _ _ _ _ _ comparison;
           external_slots := objects; external_slots_read := read;
           external_slots_formed := check_memberships_sound _ _ _ _ _ _ members |}.
Qed.

Record closure_formed fuel state family diagram base total := {
  closure_family_exists : In family (universe_families state);
  closure_diagram_closed : sub_in 0 diagram = true;
  closure_diagram_available : available_sub (declaration_fields state) diagram = true;
  closure_diagram_formed :
    ok_sub K (declaration_table (declaration_fields state)) empty diagram declaration_diagram;
  closure_base_formed :
    presentation_formed fuel (declaration_fields state) family
      (point_context diagram 0) (fibre_at diagram base_fibre) base;
  closure_total_formed :
    presentation_formed fuel (declaration_fields state) family
      (point_context diagram 3) (fibre_at diagram total_fibre) total
}.

Lemma check_closure_sound fuel state family diagram base total :
  check_closure fuel state family diagram base total = true ->
  closure_formed fuel state family diagram base total.
Proof.
  unfold check_closure. intros checked.
  apply andb_true_iff in checked as [prefix total_ok].
  apply andb_true_iff in prefix as [input base_ok].
  apply andb_true_iff in input as [found diagram_ok].
  unfold check_diagram in diagram_ok.
  apply andb_true_iff in diagram_ok as [dependency diagram_typed].
  apply andb_true_iff in dependency as [scope available].
  constructor.
  - apply existsb_exists in found as [n [earlier same_family]].
    now apply Nat.eqb_eq in same_family as ->.
  - exact scope.
  - exact available.
  - exact (check_sub_sound K _ _ (check_premises_sound K _ fuel) _ _ _ diagram_typed).
  - now apply check_presentation_sound.
  - now apply check_presentation_sound.
Qed.

Inductive declarations_formed : universe_state -> Type :=
| no_declarations : declarations_formed empty_universe_state
| generation_formed state seed :
    declarations_formed state ->
    tm_in 0 seed = true ->
    local_formed (declaration_fields state) empty seed star ->
    fields_formed (declaration_fields state) []
      (generated_fields (length (declaration_fields state)) seed) ->
    declarations_formed
      {| declaration_fields := declaration_fields state ++
           [generated_fields (length (declaration_fields state)) seed];
         universe_families := universe_families state ++ [length (declaration_fields state)] |}
| closure_declaration_formed fuel state family diagram base total :
    declarations_formed state ->
    closure_formed fuel state family diagram base total ->
    fields_formed (declaration_fields state) []
      (closure_fields (declaration_fields state) family diagram) ->
    declarations_formed
      {| declaration_fields := declaration_fields state ++
           [closure_fields (declaration_fields state) family diagram];
         universe_families := universe_families state |}.

Theorem admit_declaration_sound fuel state d next :
  declarations_formed state -> admit_declaration fuel state d = Some next ->
  declarations_formed next.
Proof.
  intros earlier. destruct d as [seed|family diagram base total].
  - cbn [admit_declaration]. unfold admit_generation.
    destruct (check_seed fuel (declaration_fields state) seed) eqn:checked; [|discriminate].
    destruct (check_fields fuel (declaration_fields state) []
      (generated_fields (length (declaration_fields state)) seed)) eqn:fields; [|discriminate].
    intros [= <-]. unfold check_seed in checked.
    apply andb_true_iff in checked as [local typed].
    apply andb_true_iff in local as [scope available].
    apply generation_formed; [exact earlier|exact scope| |now apply (check_fields_sound fuel)].
    exact (available, checks_sound K _ fuel _ _ _ typed).
  - cbn [admit_declaration].
    destruct (check_closure fuel state family diagram base total) eqn:checked; [|discriminate].
    destruct (check_fields fuel (declaration_fields state) []
      (closure_fields (declaration_fields state) family diagram)) eqn:fields; [|discriminate].
    intros [= <-]. apply (closure_declaration_formed fuel state family diagram base total).
    + exact earlier.
    + now apply check_closure_sound.
    + now apply (check_fields_sound fuel).
Qed.

Theorem check_declarations_sound fuel state ds next :
  declarations_formed state -> check_declarations fuel state ds = Some next ->
  declarations_formed next.
Proof.
  revert state. induction ds as [|d tail IH]; intros state earlier checked.
  - cbn [check_declarations] in checked. now injection checked as <-.
  - cbn [check_declarations] in checked.
    destruct (admit_declaration fuel state d) as [prefix|] eqn:admitted; [|discriminate].
    apply (IH prefix); [exact (admit_declaration_sound _ _ _ _ earlier admitted)|exact checked].
Qed.

Corollary check_universe_program_sound fuel ds state :
  check_universe_program fuel ds = Some state -> declarations_formed state.
Proof.
  apply check_declarations_sound. constructor.
Qed.

Definition registry_formed es :=
  forall n i A, field_type es n i = Some A -> ok_ty K (declaration_table es) empty A.

Lemma registry_form_next es ds :
  registry_formed es -> fields_formed es [] ds -> registry_formed (es ++ [ds]).
Proof.
  intros earlier fields n i A. unfold field_type.
  destruct (Nat.ltb n (length es)) eqn:before.
  - apply Nat.ltb_lt in before. rewrite nth_error_app1 by exact before.
    intros found. apply (declaration_ty_weaken _ _ _ _ (includes_append _ _)).
    exact (earlier n i A found).
  - apply Nat.ltb_ge in before. rewrite nth_error_app2 by exact before.
    destruct (n - length es) as [|[|k]]; cbn [nth_error]; try discriminate.
    exact (fields_formed_types _ _ _ fields i A).
Qed.

Theorem declaration_types_formed state :
  declarations_formed state -> registry_formed (declaration_fields state).
Proof.
  induction 1 as [|state seed earlier IH scope typed fields|
    fuel state family diagram base total earlier IH checked fields].
  - intros [|n] i A found; discriminate.
  - exact (registry_form_next _ _ IH fields).
  - exact (registry_form_next _ _ IH fields).
Qed.

Theorem declaration_entry_typed state n i A G :
  declarations_formed state -> field_type (declaration_fields state) n i = Some A ->
  ok_tm K (declaration_table (declaration_fields state)) G (entry n i) A.
Proof.
  intros formed found.
  pose proof (declaration_types_formed state formed n i A found) as typed. unfold entry.
  rewrite <- (proj1 (subst_ids (K := K) 0) A).
  eapply ok_former with (r := {| premises := []; arity := empty; result := A |}).
  - cbn [declaration_table term_rows declaration_rows]. now rewrite found.
  - constructor; [apply ok_is_ty; [constructor|exact typed]|constructor].
  - constructor.
Qed.

Print Assumptions check_universe_program_sound.
Print Assumptions declaration_entry_typed.

Lemma collect_slots_more {A B} (read read' : A -> option (list B)) xs objects :
  (forall x here, read x = Some here -> read' x = Some here) ->
  collect_slots read xs = Some objects -> collect_slots read' xs = Some objects.
Proof.
  intros more. revert objects.
  induction xs as [|x rest IH]; cbn [collect_slots]; intros objects found; [exact found|].
  destruct (read x) as [here|] eqn:at_x; [|discriminate].
  destruct (collect_slots read rest) as [later_slots|] eqn:at_rest; [|discriminate].
  now rewrite (more _ _ at_x), (IH _ eq_refl).
Qed.

Lemma presentation_slots_more small large ambient fresh t objects :
  small <= large ->
  presentation_slots small ambient fresh t = Some objects ->
  presentation_slots large ambient fresh t = Some objects.
Proof.
  revert large ambient fresh t objects.
  induction small as [|small IH]; [discriminate|].
  intros [|large] ambient fresh t objects enough found; [lia|].
  destruct t as [i|G A s|h ix s]; try exact found.
  destruct h as [r|m|[kind first q i]|d|sh|p|l|name]; try exact found.
  destruct kind; try exact found.
  cbn [presentation_slots] in *.
  destruct (Nat.eqb (sub_len s) q); [|discriminate].
  destruct (read_presentation_signature first q i ix) as [E|]; [|discriminate].
  set (next := fresh + (len E - q)) in *.
  set (generic := extend_sub s fresh (len E - q)) in *.
  assert (slot_more : forall (opened : bool) (a : Tm K) here,
    (if opened then
      match a with
      | var k => if Nat.ltb k ambient then Some [a] else Some []
      | _ => presentation_slots small ambient next a
      end else fixed_slot ambient a) = Some here ->
    (if opened then
      match a with
      | var k => if Nat.ltb k ambient then Some [a] else Some []
      | _ => presentation_slots large ambient next a
      end else fixed_slot ambient a) = Some here).
  { intros [|] [k|D B args|key index args] here read; try exact read.
    all: eapply IH; [lia|exact read]. }
  match type of found with
  | context [collect_slots ?read (seq 0 q)] =>
      destruct (collect_slots read (seq 0 q)) as [inputs|] eqn:read_params; [|discriminate]
  end.
  match type of found with
  | context [collect_slots ?read ?entries] =>
      destruct (collect_slots read entries) as [bodies|] eqn:read_entries; [|discriminate]
  end.
  match goal with
  | |- context [collect_slots ?read (seq 0 q)] =>
      assert (checked_params : collect_slots read (seq 0 q) = Some inputs)
  end.
  { eapply collect_slots_more; [|exact read_params].
    intros j here read. cbn beta in read |- *. destruct (lookup E j) as [[|B x y g|B x y]|];
      try exact read. now apply slot_more. }
  rewrite checked_params.
  match goal with
  | |- context [collect_slots ?read ?entries] =>
      assert (checked_entries : collect_slots read entries = Some bodies)
  end.
  { eapply collect_slots_more; [|exact read_entries].
    intros [opened [j|D B args|key index args]] here read; cbn beta iota in read |- *; try exact read;
      now apply slot_more. }
  rewrite checked_entries.
  exact found.
Qed.

Lemma external_objects_more small large ambient e objects :
  small <= large -> external_objects small ambient e = Some objects ->
  external_objects large ambient e = Some objects.
Proof.
  intros enough found. destruct e as [t|[i|D A s|h ix s]]; try exact found.
  destruct h as [r|m|[kind first q i]|d|sh|p|l|name]; try exact found.
  destruct kind; try exact found.
  exact (presentation_slots_more _ _ _ _ _ _ enough found).
Qed.

Lemma check_local_complete es G t A :
  local_formed es G t A -> eventually (fun fuel => check_local fuel es G t A).
Proof.
  intros [available [context typed]].
  destruct (checks_complete K _ (declaration_table_refl es) _ _ _ context typed)
    as [bound ready].
  exists bound. intros fuel enough. unfold check_local. now rewrite available, ready.
Qed.

Lemma check_membership_complete es family G X w :
  membership_formed es family G X w ->
  eventually (fun fuel => check_membership fuel es family G X w).
Proof.
  destruct w as [c d]. cbn [check_membership membership_formed]. intros [compare arrow].
  apply both; now apply check_local_complete.
Qed.

Lemma check_memberships_complete es family G objects witnesses :
  memberships_formed es family G objects witnesses ->
  eventually (fun fuel => check_memberships fuel es family G objects witnesses).
Proof.
  induction 1 as [|X objects w witnesses here rest IH].
  - apply always. reflexivity.
  - apply both; [now apply check_membership_complete|exact IH].
Qed.

Lemma check_presentation_complete used es family G X p :
  presentation_formed used es family G X p ->
  eventually (fun fuel => check_presentation fuel es family G X p).
Proof.
  intros [typed comparison objects read witnesses].
  destruct (check_memberships_complete _ _ _ _ _ witnesses) as [w hw].
  destruct (check_local_complete _ _ _ _ typed) as [t ht].
  destruct (check_local_complete _ _ _ _ comparison) as [c hc].
  exists (used + w + t + c). intros fuel enough. unfold check_presentation.
  now rewrite (external_objects_more used fuel _ _ _ ltac:(lia) read), ht, hc, hw by lia.
Qed.

Lemma check_closure_complete used state family diagram base total :
  closure_formed used state family diagram base total ->
  eventually (fun fuel => check_closure fuel state family diagram base total).
Proof.
  intros [found scope available typed input output].
  assert (family_found : existsb (Nat.eqb family) (universe_families state) = true).
  { apply existsb_exists. exists family. now rewrite Nat.eqb_refl. }
  destruct (complete_sub K _ (declaration_table_refl (declaration_fields state)) _ _ _ typed)
    as [d hd].
  destruct (check_presentation_complete _ _ _ _ _ _ input) as [b hb].
  destruct (check_presentation_complete _ _ _ _ _ _ output) as [t ht].
  exists (d + b + t). intros fuel enough. unfold check_closure, check_diagram.
  now rewrite family_found, scope, available, hd, hb, ht by lia.
Qed.

Theorem admit_closure_complete used state family diagram base total :
  closure_formed used state family diagram base total ->
  fields_formed (declaration_fields state) []
    (closure_fields (declaration_fields state) family diagram) ->
  exists bound, forall fuel, bound <= fuel ->
    admit_declaration fuel state (Close family diagram base total) =
      Some {| declaration_fields := declaration_fields state ++
               [closure_fields (declaration_fields state) family diagram];
              universe_families := universe_families state |}.
Proof.
  intros premises typed_fields.
  destruct (check_closure_complete _ _ _ _ _ _ premises) as [c hc].
  destruct (check_fields_complete _ _ _ typed_fields) as [f hf].
  exists (c + f). intros fuel enough. cbn [admit_declaration].
  now rewrite hc, hf by lia.
Qed.

Print Assumptions admit_closure_complete.

Section DeclaredJudgments.
Context (state : universe_state).
Local Abbreviation T := (declaration_table (declaration_fields state)).

Theorem declared_term_substitution G D s t A :
  ok_ctx K T G -> ok_sub K T D s G -> ok_tm K T G t A ->
  ok_tm K T D (subst_tm t s) (subst_ty A s).
Proof.
  intros context substitution typed.
  exact (tm_subst K T _ _ _ substitution (ctx_scope K T _ context) _ _ typed).
Qed.

Theorem declared_type_unique G t A B :
  ok_tm K T G t A -> ok_tm K T G t B -> A = B.
Proof. apply ok_unique. Qed.

Corollary declared_typing_iff G t A :
  (exists fuel, Typing.checks K T fuel G t A = true) <->
  inhabited (ok_ctx K T G * ok_tm K T G t A).
Proof. apply checks_iff, declaration_table_refl. Qed.
End DeclaredJudgments.

Theorem admitted_declaration_weaken fuel state d next G t A :
  admit_declaration fuel state d = Some next ->
  ok_tm K (declaration_table (declaration_fields state)) G t A ->
  ok_tm K (declaration_table (declaration_fields next)) G t A.
Proof.
  destruct d as [seed|family diagram base total]; cbn [admit_declaration].
  - unfold admit_generation.
    destruct (check_seed fuel (declaration_fields state) seed); [|discriminate].
    destruct (check_fields fuel (declaration_fields state) []
      (generated_fields (length (declaration_fields state)) seed)); [|discriminate].
    intros [= <-]. apply declaration_tm_weaken, includes_append.
  - destruct (check_closure fuel state family diagram base total); [|discriminate].
    destruct (check_fields fuel (declaration_fields state) []
      (closure_fields (declaration_fields state) family diagram)); [|discriminate].
    intros [= <-]. apply declaration_tm_weaken, includes_append.
Qed.

(* For a fixed budget, checking admission is a decision. Unbounded typing
   inherits the ordinary kernel's eventual completeness. *)
Definition decide_program_at fuel ds :
  {state : universe_state | check_universe_program fuel ds = Some state} +
  {check_universe_program fuel ds = None}.
Proof.
  destruct (check_universe_program fuel ds) as [state|] eqn:checked.
  - left. now exists state.
  - now right.
Defined.

Print Assumptions declared_term_substitution.
Print Assumptions declared_type_unique.
Print Assumptions admitted_declaration_weaken.
Print Assumptions declared_typing_iff.

(* Use the existing shared-term checker after admitting the ordered program. *)
Definition check_shared_universe_program fuel ds (rows : list (@Shared.row_ K)) claim :=
  match check_universe_program fuel ds, Shared.read rows with
  | Some state, Some store =>
      Shared.accept (declaration_table (declaration_fields state)) store claim
  | _, _ => None
  end.

Theorem check_shared_universe_program_sound fuel ds rows claim G t A :
  check_shared_universe_program fuel ds rows claim = Some (G, t, A) ->
  {state : universe_state &
    (declarations_formed state *
      (ok_ctx K (declaration_table (declaration_fields state)) G *
       ok_tm K (declaration_table (declaration_fields state)) G t A))%type}.
Proof.
  unfold check_shared_universe_program.
  destruct (check_universe_program fuel ds) as [state|] eqn:admitted; [|discriminate].
  destruct (Shared.read rows) as [store|] eqn:read; [|discriminate].
  intros accepted. exists state. split.
  - exact (check_universe_program_sound _ _ _ admitted).
  - exact (@Shared.accept_sound K (declaration_table (declaration_fields state)) store (Shared.read_consistent _ _ read) claim G t A accepted).
Qed.

Print Assumptions check_shared_universe_program_sound.
