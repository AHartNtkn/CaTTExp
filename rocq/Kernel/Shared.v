From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia PArith.BinPos PArith.Pnat FSets.FMapPositive.
From CaTTExp Require Import Syntax Subst DerivedWithBase TypingWith CheckWith PastingCheck GrayMarks GrayMarksSubst DagTable DagIndexed DagClaims
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Definitions Kernel.Registry
  Kernel.Names DagOperations.
Import ListNotations.

(* A shared checker for kernel certificates whose formers have no premises:
   (DES) and opaque definitions. Every row is checked once, in dependency
   order, against the types already established for the rows it refers to,
   so a term is never re-checked where it is shared. The order is given by
   the producer and is untrusted.

   A claim is made in a world [top m n]: m is the root's marking [ms] or no
   marks, and n the length of the context the world was made for (the root's,
   or a coherence head's, which is checked alone). Contexts and claims are
   recorded per world.
   What is still read on the unfolded term: the arity marks of a former
   (its premise that an argument is inv), the requested verdict of the root,
   and the bodies of opaque definitions, which are checked when read. *)

Local Notation K := kernel_name.

(* A former's index (spec: the data a head is indexed by, e.g. a BREP
   declaration and its marks): a list of parts, each a context with marks, a
   type, a term or a substitution, given by references to earlier rows. *)
Inductive dpart :=
| dp_ctx : reference -> marks -> dpart
| dp_ty : rty -> dpart
| dp_tm : reference -> dpart
| dp_sub : list reference -> dpart.

Fixpoint refs_eqb (xs ys : list reference) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => Pos.eqb x y && refs_eqb xs ys
  | _, _ => false
  end.

Lemma refs_eqb_sound xs ys : refs_eqb xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; cbn [refs_eqb]; try discriminate; [reflexivity|].
  intros same. apply andb_true_iff in same as [here rest]. apply Pos.eqb_eq in here as ->. now rewrite (IH ys rest).
Qed.

Definition dpart_eqb (a b : dpart) : bool :=
  match a, b with
  | dp_ctx c ns, dp_ctx c' ns' => Pos.eqb c c' && marks_eqb ns ns'
  | dp_ty A, dp_ty A' => rty_eqb A A'
  | dp_tm t, dp_tm t' => Pos.eqb t t'
  | dp_sub xs, dp_sub ys => refs_eqb xs ys
  | _, _ => false
  end.

Fixpoint dparts_eqb (xs ys : list dpart) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => dpart_eqb x y && dparts_eqb xs ys
  | _, _ => false
  end.

Lemma dparts_eqb_sound xs ys : dparts_eqb xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; cbn [dparts_eqb]; try discriminate; [reflexivity|].
  intros same. apply andb_true_iff in same as [here rest]. rewrite (IH ys rest). f_equal.
  destruct x, y; cbn [dpart_eqb] in here; try discriminate.
  - apply andb_true_iff in here as [c ns]. apply Pos.eqb_eq in c as ->. now apply marks_eqb_sound in ns as ->.
  - now apply rty_eqb_sound in here as ->.
  - now apply Pos.eqb_eq in here as ->.
  - now apply refs_eqb_sound in here as ->.
Qed.

Fixpoint eval_data (prefix : @table K) (parts : list dpart) : option (Data K) :=
  match parts with
  | [] => Some d_nil
  | part :: rest =>
      match eval_data prefix rest with
      | None => None
      | Some d =>
          match part with
          | dp_ctx c ns => option_map (fun G => d_ctx G ns d) (ctx_at prefix c)
          | dp_ty A => option_map (fun B => d_ty B d) (eval_rty prefix A)
          | dp_tm t => option_map (fun u => d_tm u d) (term_at prefix t)
          | dp_sub args => option_map (fun s => d_sub s d) (eval_args prefix args)
          end
      end
  end.

Lemma eval_data_stable old new (more : extends old new) parts d :
  eval_data old parts = Some d -> eval_data new parts = Some d.
Proof.
  revert d. induction parts as [|part rest IH]; intros d; cbn [eval_data]; [exact id|].
  destruct (eval_data old rest) as [d'|] eqn:tail; [|discriminate]. rewrite (IH d' eq_refl).
  destruct part as [c ns|A|t|args].
  - destruct (ctx_at old c) as [G|] eqn:found; [|discriminate]. now rewrite (ctx_at_stable _ _ more c G found).
  - destruct (eval_rty old A) as [B|] eqn:found; [|discriminate]. now rewrite (eval_rty_stable _ _ more A B found).
  - destruct (term_at old t) as [u|] eqn:found; [|discriminate]. now rewrite (term_at_stable _ _ more t u found).
  - destruct (eval_args old args) as [s|] eqn:found; [|discriminate]. now rewrite (eval_args_stable _ _ more args s found).
Qed.

(* Rows as read: the raw form kept beside each decoded entry. *)
Inductive kraw :=
| kitem : DagTable.item -> kraw
| kformer : kernel_name -> list dpart -> list reference -> kraw.

Definition eval_kraw (prefix : @table K) (raw : kraw) : option (@entry K) :=
  match raw with
  | kitem it => eval_item prefix it
  | kformer k parts args =>
      match eval_data prefix parts with
      | Some d => option_map (fun s => term_entry (former k d s)) (eval_args prefix args)
      | None => None
      end
  end.

Lemma eval_kraw_stable old new (more : extends old new) raw value :
  eval_kraw old raw = Some value -> eval_kraw new raw = Some value.
Proof.
  destruct raw as [it|k parts args]; cbn [eval_kraw]; [apply eval_item_stable, more|].
  destruct (eval_data old parts) as [d|] eqn:index; [|discriminate].
  rewrite (eval_data_stable old new more parts d index).
  destruct (eval_args old args) as [s|] eqn:found; [|discriminate].
  now rewrite (eval_args_stable old new more args s found).
Qed.

(* Certificate rows: those of DagOperations, and formers with an index. *)
Inductive srow :=
| plain_row : kernel_row -> srow
| indexed_row : kernel_name -> list dpart -> list reference -> srow.

Definition shared_fuel (rows : list srow) := S (length rows).

Record shared_table := {
  shared_raw : PositiveMap.t kraw;
  shared_entries : @table K;
  shared_definitions : kernel_definitions
}.

Definition shared_sound (st : shared_table) :=
  forall id raw, PositiveMap.find id (shared_raw st) = Some raw ->
    { value : entry &
      ((PositiveMap.find id (shared_entries st) = Some value) *
       (eval_kraw (shared_entries st) raw = Some value))%type }.

Definition add_row id raw value st :=
  {| shared_raw := PositiveMap.add id raw (shared_raw st);
     shared_entries := PositiveMap.add id value (shared_entries st);
     shared_definitions := shared_definitions st |}.

Definition fresh id st :=
  match PositiveMap.find id (shared_raw st), PositiveMap.find id (shared_entries st) with
  | None, None => true
  | _, _ => false
  end.

Definition read_shared_row fuel id st row : option shared_table :=
  match row with
  | indexed_row k parts args =>
      if fresh id st then
        option_map (fun value => add_row id (kformer k parts args) value st)
          (eval_kraw (shared_entries st) (kformer k parts args))
      else None
  | plain_row (ordinary_row it) =>
      if fresh id st then
        option_map (fun value => add_row id (kitem it) value st) (eval_item (shared_entries st) it)
      else None
  | plain_row (former_row k args) =>
      if fresh id st then
        option_map (fun value => add_row id (kformer k [] args) value st)
          (eval_kraw (shared_entries st) (kformer k [] args))
      else None
  | plain_row (definition_row name interface body params declared) =>
      match PositiveMap.find interface (shared_entries st), term_at (shared_entries st) body with
      | Some (head_entry D A), Some witness =>
          option_map (fun defs => {| shared_raw := shared_raw st; shared_entries := shared_entries st;
                                     shared_definitions := defs |})
            (define_opaque fuel (shared_definitions st) name
              (Build_request kernel_names D params A declared witness))
      | _, _ => None
      end
  end.

Fixpoint read_shared_from fuel id st rows : option shared_table :=
  match rows with
  | [] => Some st
  | row :: rest =>
      match read_shared_row fuel id st row with
      | Some next => read_shared_from fuel (Pos.succ id) next rest
      | None => None
      end
  end.

Definition shared_empty :=
  {| shared_raw := PositiveMap.empty _; shared_entries := PositiveMap.empty _;
     shared_definitions := no_definitions |}.

Definition read_shared rows := read_shared_from (shared_fuel rows) 1%positive shared_empty rows.

Lemma add_row_sound id raw value st :
  shared_sound st -> fresh id st = true -> eval_kraw (shared_entries st) raw = Some value ->
  shared_sound (add_row id raw value st).
Proof.
  intros invariant new computed. unfold fresh in new.
  destruct (PositiveMap.find id (shared_raw st)); [discriminate|].
  destruct (PositiveMap.find id (shared_entries st)) eqn:none; [discriminate|].
  assert (more : extends (shared_entries st) (PositiveMap.add id value (shared_entries st))).
  { intros n v present. destruct (Pos.eq_dec id n) as [<-|different]; [congruence|].
    now rewrite PositiveMap.gso by congruence. }
  intros n raw' present. cbn [shared_raw shared_entries add_row] in *.
  destruct (Pos.eq_dec id n) as [<-|different].
  - rewrite PositiveMap.gss in present. injection present as <-.
    exists value. split; [apply PositiveMap.gss|exact (eval_kraw_stable _ _ more raw value computed)].
  - rewrite PositiveMap.gso in present by congruence.
    destruct (invariant n raw' present) as (v & old & evaluated).
    exists v. split; [exact (more n v old)|exact (eval_kraw_stable _ _ more raw' v evaluated)].
Qed.

Lemma read_shared_row_sound fuel id st row next :
  read_shared_row fuel id st row = Some next ->
  shared_sound st -> kernel_registered (shared_definitions st) ->
  shared_sound next * kernel_registered (shared_definitions next).
Proof.
  destruct row as [[it|k args|name interface body params declared]|k parts args]; cbn [read_shared_row].
  - destruct (fresh id st) eqn:new; [|discriminate].
    destruct (eval_item (shared_entries st) it) as [value|] eqn:computed; [|discriminate].
    intros [= <-] sound made. split; [|exact made].
    exact (add_row_sound id (kitem it) value st sound new computed).
  - destruct (fresh id st) eqn:new; [|discriminate].
    destruct (eval_kraw (shared_entries st) (kformer k [] args)) as [value|] eqn:computed; [|discriminate].
    intros [= <-] sound made. split; [|exact made].
    exact (add_row_sound id (kformer k [] args) value st sound new computed).
  - destruct (PositiveMap.find interface (shared_entries st)) as [[| |D A]|]; try discriminate.
    destruct (term_at (shared_entries st) body) as [witness|]; [|discriminate].
    destruct (define_opaque _ _ _ _) as [defs|] eqn:added; [|discriminate].
    intros [= <-] sound made. split; [exact sound|].
    exact (define_one _ _ _ _ _ _ _ _ made added).
  - destruct (fresh id st) eqn:new; [|discriminate].
    destruct (eval_kraw (shared_entries st) (kformer k parts args)) as [value|] eqn:computed; [|discriminate].
    intros [= <-] sound made. split; [|exact made].
    exact (add_row_sound id (kformer k parts args) value st sound new computed).
Qed.

Lemma read_shared_from_sound fuel rows : forall id st next,
  read_shared_from fuel id st rows = Some next ->
  shared_sound st -> kernel_registered (shared_definitions st) ->
  shared_sound next * kernel_registered (shared_definitions next).
Proof.
  induction rows as [|row rows IH]; intros id st next; cbn [read_shared_from].
  - intros [= <-] sound made. now split.
  - destruct (read_shared_row fuel id st row) as [middle|] eqn:here; [|discriminate].
    intros rest sound made. destruct (read_shared_row_sound _ _ _ _ _ here sound made) as [s m].
    exact (IH _ _ _ rest s m).
Qed.

Lemma read_shared_sound rows st : read_shared rows = Some st ->
  shared_sound st * kernel_registered (shared_definitions st).
Proof.
  intros read. apply (read_shared_from_sound _ _ _ _ _ read).
  - intros id raw present. rewrite PositiveMap.gempty in present. discriminate.
  - apply nothing_defined.
Qed.

(* The schedule. *)
Definition present (ids : PositiveMap.t unit) (id : reference) : bool :=
  match PositiveMap.find id ids with Some _ => true | None => false end.

Lemma present_add ids x y :
  present (PositiveMap.add x tt ids) y = true -> {x = y} + {present ids y = true}.
Proof.
  intros here. destruct (Pos.eq_dec x y) as [equal|different]; [now left|right].
  unfold present in *. now rewrite PositiveMap.gso in here by congruence.
Qed.

(* A world is named by whether it has the root's marks, and its size. *)
Definition wcode (b : bool) (n : nat) : BinNums.positive :=
  if b then xO (Pos.of_succ_nat n) else xI (Pos.of_succ_nat n).

Lemma wcode_inj b n b' n' : wcode b n = wcode b' n' -> b = b' /\ n = n'.
Proof.
  destruct b, b'; cbn [wcode]; intros same; try discriminate; injection same as same;
    apply SuccNat2Pos.inj in same; now split.
Qed.

Inductive kaction :=
| kcheck_context : bool -> nat -> reference -> kaction
| kcheck_head : reference -> kaction
| kcheck_premises : kernel_name -> list dpart -> kaction
| kcheck_claim : bool -> nat -> reference -> reference -> rty -> kaction.

Record kchecked := {
  checked_contexts : PositiveMap.t (PositiveMap.t unit);
  checked_heads : PositiveMap.t unit;
  checked_premises : list (kernel_name * list dpart);
  checked_claims : PositiveMap.t (term_claims kernel_names)
}.

Definition same_former k parts (entry : kernel_name * list dpart) :=
  kernel_name_eqb k (fst entry) && dparts_eqb parts (snd entry).
Definition premises_known cache k parts := existsb (same_former k parts) (checked_premises cache).

Definition kinitial : kchecked :=
  {| checked_contexts := PositiveMap.empty _; checked_heads := PositiveMap.empty unit;
     checked_premises := []; checked_claims := PositiveMap.empty _ |}.

Definition known_context cache b n c :=
  match PositiveMap.find (wcode b n) (checked_contexts cache) with
  | Some cs => present cs c
  | None => false
  end.

Definition claim_at cache b n c id : option (Ty K) :=
  match PositiveMap.find (wcode b n) (checked_claims cache) with
  | Some cl => claim_type kernel_names cl c id
  | None => None
  end.

Definition add_context cache b n c :=
  let cs := match PositiveMap.find (wcode b n) (checked_contexts cache) with
            | Some cs => cs | None => PositiveMap.empty unit end in
  {| checked_contexts := PositiveMap.add (wcode b n) (PositiveMap.add c tt cs) (checked_contexts cache);
     checked_heads := checked_heads cache; checked_premises := checked_premises cache;
     checked_claims := checked_claims cache |}.

Definition add_head cache h :=
  {| checked_contexts := checked_contexts cache;
     checked_heads := PositiveMap.add h tt (checked_heads cache);
     checked_premises := checked_premises cache; checked_claims := checked_claims cache |}.

Definition add_premises cache k parts :=
  {| checked_contexts := checked_contexts cache; checked_heads := checked_heads cache;
     checked_premises := (k, parts) :: checked_premises cache; checked_claims := checked_claims cache |}.

Definition add_claim cache b n c id B :=
  let cl := match PositiveMap.find (wcode b n) (checked_claims cache) with
            | Some cl => cl | None => PositiveMap.empty _ end in
  {| checked_contexts := checked_contexts cache; checked_heads := checked_heads cache;
     checked_premises := checked_premises cache;
     checked_claims := PositiveMap.add (wcode b n) (cache_claim kernel_names cl c id B) (checked_claims cache) |}.

Lemma known_context_add cache b n c b' n' c' :
  known_context (add_context cache b n c) b' n' c' = true ->
  ((b = b') * (n = n') * (c = c')) + (known_context cache b' n' c' = true).
Proof.
  unfold known_context, add_context. cbn [checked_contexts].
  destruct (Pos.eq_dec (wcode b n) (wcode b' n')) as [same|different].
  - rewrite <- same, PositiveMap.gss. destruct (wcode_inj _ _ _ _ same) as [<- <-].
    intros found. destruct (present_add _ _ _ found) as [<-|old]; [left; now repeat split|right].
    destruct (PositiveMap.find (wcode b n) (checked_contexts cache)); [exact old|].
    unfold present in old. rewrite PositiveMap.gempty in old. discriminate.
  - rewrite PositiveMap.gso by congruence. now right.
Qed.

Lemma claim_type_cache cl c n B c' n' A :
  claim_type kernel_names (cache_claim kernel_names cl c n B) c' n' = Some A ->
  ((c = c') * (n = n') * (B = A)) + (claim_type kernel_names cl c' n' = Some A).
Proof.
  unfold claim_type, cache_claim. destruct (Pos.eq_dec c c') as [<-|different_context].
  - rewrite PositiveMap.gss. destruct (Pos.eq_dec n n') as [<-|different_term].
    + rewrite PositiveMap.gss. intros [= <-]. left. now repeat split.
    + rewrite PositiveMap.gso by congruence. intros found. right.
      destruct (PositiveMap.find c cl); [exact found|rewrite PositiveMap.gempty in found; discriminate].
  - rewrite PositiveMap.gso by congruence. intros found. now right.
Qed.

Lemma claim_at_add cache b n c id B b' n' c' id' A :
  claim_at (add_claim cache b n c id B) b' n' c' id' = Some A ->
  ((b = b') * (n = n') * (c = c') * (id = id') * (B = A)) + (claim_at cache b' n' c' id' = Some A).
Proof.
  unfold claim_at, add_claim. cbn [checked_claims].
  destruct (Pos.eq_dec (wcode b n) (wcode b' n')) as [same|different].
  - rewrite <- same, PositiveMap.gss. destruct (wcode_inj _ _ _ _ same) as [<- <-].
    intros found. destruct (claim_type_cache _ _ _ _ _ _ _ found) as [[[<- <-] <-]|old];
      [left; now repeat split|right].
    destruct (PositiveMap.find (wcode b n) (checked_claims cache)); [exact old|].
    unfold claim_type in old. rewrite PositiveMap.gempty in old. discriminate.
  - rewrite PositiveMap.gso by congruence. now right.
Qed.

Section Shared.
Context (st : shared_table) (ms : marks) (fuel : nat).
Local Notation E := (shared_entries st).
Local Notation raw := (shared_raw st).
Local Notation defs := (shared_definitions st).
Local Notation R := (kernel_formers defs).
Local Notation okctx := (ok_ctx kernel_names R).
Local Notation okty := (ok_ty kernel_names R).
Local Notation oktm := (ok_tm kernel_names R).
Local Notation oksub := (ok_sub kernel_names R).
Local Notation satisfies := (satisfies_marks kernel_names R).
Local Notation matches := (type_matches kernel_names).

Local Notation premises_at := (premises_at kernel_names R).

Definition ann (b : bool) : marks := if b then ms else [].
Definition wd b n : world K := top kernel_names (ann b) n.

Definition khead_wf (D : Ctx K) (B : Ty K) : Type :=
  match B with
  | star => Empty_set
  | arr A t u =>
      (pasting D * okctx (top kernel_names [] (len D)) D * okty (top kernel_names [] (len D)) D B *
       (kernel_side (rule_of R) D A t u = true))%type
  end.

(* The world of a former's parameters at no particular occurrence: their
   declared marks, and no others. Premises that hold there hold at every
   occurrence (premises_from_generic), so they are checked once per former. *)
Definition generic_world (r : rule K) : world K :=
  top kernel_names (parameter_marks kernel_names [] r) (parameters r).

Lemma generic_le w G s k d r : fitting kernel_names w G -> head (rule_of R) k d = Some r ->
  oksub w G s (arity r) (arity_marks r) ->
  world_le kernel_names R (generic_world r) (premises_at w G s r).
Proof.
  intros [fits good] found ds.
  pose proof (parameters_bound kernel_names R w G s k d r found ds) as bound.
  destruct (ok_sub_scope kernel_names R w G s _ _ ds) as [scope sized].
  pose proof (scoped_room kernel_names w G s fits scope) as scope'.
  split.
  - intros i tag here. apply granted_in. unfold parameter_marks in *.
    apply in_app_iff in here as [here|here]; [apply in_app_iff; now left|].
    apply in_flat_map in here as (j & _ & here). destruct j; cbn in here; contradiction.
  - unfold stays, generic_world. unfold Worlds.room at 1. cbn [top values]. rewrite id_sub_len.
    apply carries_top.
    + now rewrite id_sub_len.
    + apply id_sub_scoped. unfold Worlds.room, Typing.premises_at, argument_world. cbn [values].
      rewrite compose_length. exact bound.
    + unfold Typing.premises_at, argument_world. cbn [size values].
      apply (proj2 (proj2 (proj2 (subst_scoped _ (values w) good)))). exact scope'.
    + intros i g below here. rewrite lookup_id_sub. cbn [subst_tm].
      unfold parameter_marks in here. apply in_app_iff in here as [here|here].
      2: { apply in_flat_map in here as (j & _ & here). destruct j; cbn in here; contradiction. }
      apply filter_In in here as [here _].
      destruct (satisfied_at kernel_names R w G s _ i _ (ok_sub_marks _ _ _ _ _ _ _ ds) here) as [ibound marked].
      apply object_ok_at in marked as (g' & le & marked). exists g'. split; [exact le|].
      unfold Typing.premises_at, argument_world. cbn [values ambient].
      rewrite lookup_compose by exact ibound.
      unfold grades in marked.
      now rewrite (proj2 (proj1 (proj2 (scope_test (Worlds.room kernel_names w))) _) (scoped_lookup _ s i ibound scope')) in marked.
Qed.

Lemma premises_from_generic w G s k d r : fitting kernel_names w G -> head (rule_of R) k d = Some r ->
  oksub w G s (arity r) (arity_marks r) ->
  ok_premises kernel_names R (generic_world r) (parameters r) d (premises r) ->
  ok_premises kernel_names R (premises_at w G s r) (parameters r) d (premises r).
Proof.
  intros fit found ds generic.
  apply (ok_premises_mono kernel_names R R (good_grows _ _ (kernel_good defs)) primitive_stable _ _ _ _ generic).
  - unfold generic_world, Worlds.room. cbn [top values]. now rewrite id_sub_len.
  - exact (generic_le w G s k d r fit found ds).
Qed.

Record ksound (cache : kchecked) : Type := {
  contexts_sound : forall b n c G, known_context cache b n c = true ->
    ctx_at E c = Some G -> okctx (wd b n) G;
  heads_sound : forall h D B, present (checked_heads cache) h = true ->
    PositiveMap.find h E = Some (head_entry D B) -> khead_wf D B;
  premises_sound : forall k parts d r, premises_known cache k parts = true -> eval_data E parts = Some d ->
    head (rule_of R) k d = Some r ->
    ok_premises kernel_names R (generic_world r) (parameters r) d (premises r);
  claims_sound : forall b n c id G t A, claim_at cache b n c id = Some A ->
    ctx_at E c = Some G -> term_at E id = Some t -> oktm (wd b n) G t A
}.

(* Arguments, against a context of parameter types. *)
Fixpoint check_kargs cache b n c (args : list reference) (D : Ctx K) {struct args} : option (Sub K) :=
  match args, D with
  | [], empty => Some sub_empty
  | id :: rest, extend D' A =>
      match check_kargs cache b n c rest D', term_at E id with
      | Some s, Some t =>
          if matches (claim_at cache b n c id) (subst_ty A s) then Some (sub_extend s t) else None
      | _, _ => None
      end
  | _, _ => None
  end.

Lemma check_kargs_denotation cache b n c args D s :
  check_kargs cache b n c args D = Some s -> eval_args E args = Some s.
Proof.
  revert D s. induction args as [|id args IH]; intros [|D A] s checked;
    cbn [check_kargs] in checked; try discriminate; [exact checked|].
  destruct (check_kargs cache b n c args D) as [r|] eqn:rest; [|discriminate].
  destruct (term_at E id) as [t|] eqn:term; [|discriminate].
  destruct (matches (claim_at cache b n c id) (subst_ty A r)); [|discriminate].
  injection checked as <-. cbn [eval_args]. now rewrite term, (IH D r rest).
Qed.

Lemma check_kargs_sound cache b n c args G D s : ksound cache ->
  ctx_at E c = Some G -> okctx (wd b n) G ->
  check_kargs cache b n c args D = Some s -> oksub (wd b n) G s D [].
Proof.
  intros sound ctx ambient. revert D s.
  induction args as [|id args IH]; intros [|D A] s checked;
    cbn [check_kargs] in checked; try discriminate.
  - injection checked as <-. apply ok_nil; [exact ambient|reflexivity].
  - destruct (check_kargs cache b n c args D) as [r|] eqn:rest; [|discriminate].
    destruct (term_at E id) as [t|] eqn:term; [|discriminate].
    destruct (matches (claim_at cache b n c id) (subst_ty A r)) eqn:test; [|discriminate].
    injection checked as <-. apply ok_snoc; [exact (IH D r rest)| |reflexivity].
    exact (claims_sound _ sound b n c id G t _ (type_matches_sound kernel_names _ _ test) ctx term).
Qed.

Lemma ok_sub_marked w G s D ks : oksub w G s D [] -> satisfies w G s ks = true -> oksub w G s D ks.
Proof.
  intros d marked. destruct d as [G ks' a _|G s D t A ks' prefix typed _].
  - exact (ok_nil kernel_names R w G ks a marked).
  - exact (ok_snoc kernel_names R w G s D t A ks prefix typed marked).
Qed.

Definition check_krty cache b n c A :=
  match A with
  | rstar => true
  | rarr B x y =>
      match eval_rty E B with
      | Some B' => matches (claim_at cache b n c x) B' && matches (claim_at cache b n c y) B'
      | None => false
      end
  end.

Lemma check_krty_sound cache b n c G A B : ksound cache ->
  ctx_at E c = Some G -> okctx (wd b n) G ->
  eval_rty E A = Some B -> check_krty cache b n c A = true -> okty (wd b n) G B.
Proof.
  intros sound ctx ambient. destruct A as [|A x y]; cbn [eval_rty check_krty].
  - intros [= <-] _. now apply ok_star.
  - destruct (eval_rty E A) as [A'|] eqn:base; [|discriminate].
    destruct (term_at E x) as [t|] eqn:source; [|discriminate].
    destruct (term_at E y) as [u|] eqn:target; [|discriminate].
    intros [= <-] checked. apply andb_true_iff in checked as [t_ok u_ok]. apply ok_arr.
    + exact (claims_sound _ sound b n c x G t A' (type_matches_sound kernel_names _ _ t_ok) ctx source).
    + exact (claims_sound _ sound b n c y G u A' (type_matches_sound kernel_names _ _ u_ok) ctx target).
Qed.

Definition context_ok cache b n c : bool :=
  match PositiveMap.find c raw with
  | Some (kitem item_empty) => true
  | Some (kitem (item_extend p A)) => known_context cache b n p && check_krty cache b n p A
  | _ => false
  end.

Definition head_ok cache h : bool :=
  match PositiveMap.find h raw with
  | Some (kitem (item_head c A)) =>
      match ctx_at E c, eval_rty E A with
      | Some D, Some (arr B t u) =>
          known_context cache false (len D) c &&
          (check_pasting (eqb_const kernel_names) D &&
           (kernel_side (rule_of R) D B t u && check_krty cache false (len D) c A))
      | _, _ => false
      end
  | _ => false
  end.

Definition no_premises (r : rule K) := match premises r with [] => true | _ => false end.

Lemma no_premises_nil r : no_premises r = true -> premises r = [].
Proof. unfold no_premises. destruct (premises r); [reflexivity|discriminate]. Qed.

(* A former's premises: none, or checked once at the generic world, or
   checked here at the occurrence's world. *)
Definition premise_ok cache b n k parts d (r : rule K) (G : Ctx K) s : bool :=
  no_premises r || (premises_known cache k parts && Nat.leb (len G) n) ||
  premises_ok kernel_names R false fuel (premises_at (wd b n) G s r) d r.

Lemma premise_ok_sound cache b n k parts d (r : rule K) (G : Ctx K) (s : Sub K) : ksound cache ->
  eval_data E parts = Some d -> head (rule_of R) k d = Some r ->
  oksub (wd b n) G s (arity r) (arity_marks r) -> premise_ok cache b n k parts d r G s = true ->
  ok_premises kernel_names R (premises_at (wd b n) G s r) (parameters r) d (premises r).
Proof.
  intros sound index found ds. unfold premise_ok.
  destruct (no_premises r) eqn:bare; cbn [orb].
  - intros _. exact (eq_rect_r (fun ps => ok_premises kernel_names R _ (parameters r) d ps)
      (no_premise kernel_names R _ _ _) (no_premises_nil r bare)).
  - destruct (premises_known cache k parts && Nat.leb (len G) n) eqn:cached; cbn [orb].
    + intros _. apply andb_true_iff in cached as [known' short]. apply Nat.leb_le in short.
      apply (premises_from_generic (wd b n) G s k d r); [|exact found|exact ds|].
      * unfold wd. split; unfold Worlds.room; cbn [top values Worlds.size]; [now rewrite id_sub_len|apply id_sub_scoped; lia].
      * exact (premises_sound _ sound k parts d r known' index found).
    + apply premises_ok_sound.
Qed.

Definition claim_ok cache b n c id B : bool :=
  match PositiveMap.find id raw, ctx_at E c with
  | Some (kitem (item_var i)), Some G => matches (lookup G i) B
  | Some (kitem (item_coh h args)), Some G =>
      present (checked_heads cache) h &&
      match PositiveMap.find h E with
      | Some (head_entry D T) =>
          match check_kargs cache b n c args D with
          | Some s => matches (Some (subst_ty T s)) B
          | None => false
          end
      | _ => false
      end
  | Some (kformer k parts args), Some G =>
      match eval_data E parts with
      | Some d =>
          match head (rule_of R) k d with
          | Some r =>
              match check_kargs cache b n c args (arity r) with
              | Some s =>
                  satisfies (wd b n) G s (arity_marks r) && matches (Some (subst_ty (result r) s)) B &&
                  premise_ok cache b n k parts d r G s
              | None => false
              end
          | None => false
          end
      | None => false
      end
  | _, _ => false
  end.

Definition kstep cache a : option kchecked :=
  match a with
  | kcheck_context b n c => if context_ok cache b n c then Some (add_context cache b n c) else None
  | kcheck_head h => if head_ok cache h then Some (add_head cache h) else None
  | kcheck_premises k parts =>
      match eval_data E parts with
      | Some d =>
          match head (rule_of R) k d with
          | Some r => if premises_ok kernel_names R false fuel (generic_world r) d r
                      then Some (add_premises cache k parts) else None
          | None => None
          end
      | None => None
      end
  | kcheck_claim b n c id A =>
      if known_context cache b n c then
        match eval_rty E A with
        | Some B => if claim_ok cache b n c id B then Some (add_claim cache b n c id B) else None
        | None => None
        end
      else None
  end.

Fixpoint krun cache actions :=
  match actions with
  | [] => Some cache
  | a :: rest => match kstep cache a with Some next => krun next rest | None => None end
  end.

Hypothesis consistent : shared_sound st.

Lemma context_ok_sound cache b n c G : ksound cache ->
  context_ok cache b n c = true -> ctx_at E c = Some G -> okctx (wd b n) G.
Proof.
  intros sound. unfold context_ok.
  destruct (PositiveMap.find c raw) as [[[]|]|] eqn:stored; try discriminate.
  - intros _ ctx. destruct (consistent c _ stored) as (value & entry & eval).
    cbn [eval_kraw eval_item] in eval. injection eval as <-.
    unfold ctx_at in ctx. rewrite entry in ctx. injection ctx as <-. apply ok_empty.
  - intros ok ctx. apply andb_true_iff in ok as [prefix_ok type_ok].
    destruct (consistent c _ stored) as (value & entry & eval). cbn [eval_kraw eval_item] in eval.
    destruct (ctx_at E r) as [P|] eqn:pref; [|discriminate].
    destruct (eval_rty E r0) as [A|] eqn:ty; [|discriminate].
    injection eval as <-. unfold ctx_at in ctx. rewrite entry in ctx. injection ctx as <-.
    pose proof (contexts_sound _ sound b n r P prefix_ok pref) as ambient.
    apply ok_extend; [exact ambient|exact (check_krty_sound cache b n r P r0 A sound pref ambient ty type_ok)].
Qed.

Lemma head_ok_sound cache h D B : ksound cache -> head_ok cache h = true ->
  PositiveMap.find h E = Some (head_entry D B) -> khead_wf D B.
Proof.
  intros sound. unfold head_ok.
  destruct (PositiveMap.find h raw) as [[[]|]|] eqn:stored; try discriminate.
  intros ok found.
  destruct (consistent h _ stored) as (value & entry & eval).
  rewrite found in entry. injection entry as <-. cbn [eval_kraw eval_item] in eval.
  destruct (ctx_at E r) as [G|] eqn:ctx; [|discriminate].
  destruct (eval_rty E r0) as [A|] eqn:ty; [|discriminate].
  injection eval as <- <-.
  destruct A as [|A t u]; [discriminate|].
  apply andb_true_iff in ok as [ctx_ok rest].
  apply andb_true_iff in rest as [ps_ok rest]. apply andb_true_iff in rest as [side_ok type_ok].
  pose proof (contexts_sound _ sound false (len G) r G ctx_ok ctx) as ambient.
  repeat split.
  - exact (check_pasting_sound _ (eqb_const_sound kernel_names) G ps_ok).
  - exact ambient.
  - exact (check_krty_sound cache false (len G) r G r0 (arr A t u) sound ctx ambient ty type_ok).
  - exact side_ok.
Qed.

Lemma claim_ok_sound cache b n c id G t B : ksound cache ->
  okctx (wd b n) G -> claim_ok cache b n c id B = true ->
  ctx_at E c = Some G -> term_at E id = Some t -> oktm (wd b n) G t B.
Proof.
  intros sound ambient. unfold claim_ok.
  destruct (PositiveMap.find id raw) as [[it|k parts args]|] eqn:stored; [| |discriminate].
  - destruct it as [i|h args| | |]; try (destruct (ctx_at E c); discriminate).
    + intros ok ctx term. rewrite ctx in ok.
      destruct (consistent id _ stored) as (value & entry & eval). cbn [eval_kraw eval_item] in eval.
      injection eval as <-. unfold term_at in term. rewrite entry in term. injection term as <-.
      apply ok_var; [exact ambient|exact (type_matches_sound kernel_names _ _ ok)].
    + intros ok ctx term. rewrite ctx in ok. apply andb_true_iff in ok as [head_known ok].
      destruct (PositiveMap.find h E) as [[| |D T]|] eqn:head; try discriminate.
      destruct (check_kargs cache b n c args D) as [s|] eqn:checked; [|discriminate].
      apply type_matches_sound in ok. injection ok as <-.
      destruct (consistent id _ stored) as (value & entry & eval). cbn [eval_kraw eval_item] in eval.
      rewrite head, (check_kargs_denotation cache b n c args D s checked) in eval. injection eval as <-.
      unfold term_at in term. rewrite entry in term. injection term as <-.
      pose proof (heads_sound _ sound h D T head_known head) as wf.
      destruct T as [|T x y]; [destruct wf|]. destruct wf as [[[past dctx] dty] side_ok].
      apply ok_coh; try assumption.
      exact (check_kargs_sound cache b n c args G D s sound ctx ambient checked).
  - intros ok ctx term. rewrite ctx in ok.
    destruct (eval_data E parts) as [d|] eqn:index; [|discriminate].
    destruct (head (rule_of R) k d) as [r|] eqn:found; [|discriminate].
    destruct (check_kargs cache b n c args (arity r)) as [s|] eqn:checked; [|discriminate].
    apply andb_true_iff in ok as [ok premised]. apply andb_true_iff in ok as [marked ok].
    apply type_matches_sound in ok. injection ok as <-.
    destruct (consistent id _ stored) as (value & entry & eval). cbn [eval_kraw] in eval.
    rewrite index, (check_kargs_denotation cache b n c args _ s checked) in eval. injection eval as <-.
    unfold term_at in term. rewrite entry in term. injection term as <-.
    assert (ds : oksub (wd b n) G s (arity r) (arity_marks r)).
    { apply ok_sub_marked; [exact (check_kargs_sound cache b n c args G _ s sound ctx ambient checked)|exact marked]. }
    apply ok_former; [exact found|exact ds|].
    exact (premise_ok_sound cache b n k parts d r G s sound index found ds premised).
Qed.

Lemma kstep_sound cache a next : ksound cache -> kstep cache a = Some next -> ksound next.
Proof.
  intros sound. destruct a as [b n c|h|k parts|b n c id A]; cbn [kstep].
  - destruct (context_ok cache b n c) eqn:ok; [|discriminate]. intros [= <-].
    destruct sound as [cs hs ps cl]. constructor; cbn [add_context checked_heads checked_premises checked_claims]; try assumption.
    + intros b' n' c' G known' ctx. destruct (known_context_add _ _ _ _ _ _ _ known') as [[[<- <-] <-]|old].
      * exact (context_ok_sound cache b n c G (Build_ksound _ cs hs ps cl) ok ctx).
      * exact (cs b' n' c' G old ctx).
  - destruct (head_ok cache h) eqn:ok; [|discriminate]. intros [= <-].
    destruct sound as [cs hs ps cl]. constructor; cbn [add_head]; try assumption.
    intros h' D B known' found. destruct (present_add _ _ _ known') as [<-|old]; [|exact (hs h' D B old found)].
    exact (head_ok_sound cache h D B (Build_ksound _ cs hs ps cl) ok found).
  - destruct (eval_data E parts) as [d|] eqn:index; [|discriminate].
    destruct (head (rule_of R) k d) as [r|] eqn:found; [|discriminate].
    destruct (premises_ok kernel_names R false fuel (generic_world r) d r) eqn:ok; [|discriminate].
    intros [= <-]. destruct sound as [cs hs ps cl]. constructor; cbn [add_premises]; try assumption.
    intros k' parts' d' r' known' index' found'. unfold premises_known in known'.
    cbn [add_premises checked_premises existsb] in known'.
    destruct (same_former k' parts' (k, parts)) eqn:same; cbn [orb] in known'.
    + unfold same_former in same. cbn [fst snd] in same. apply andb_true_iff in same as [same_k same_parts].
      apply kernel_name_eqb_sound in same_k as ->. apply dparts_eqb_sound in same_parts as ->.
      rewrite index in index'. injection index' as <-. rewrite found in found'. injection found' as <-.
      exact (premises_ok_sound kernel_names R fuel _ d r ok).
    + exact (ps k' parts' d' r' known' index' found').
  - destruct (known_context cache b n c) eqn:ctx_known; [|discriminate].
    destruct (eval_rty E A) as [B|] eqn:ty; [|discriminate].
    destruct (claim_ok cache b n c id B) eqn:ok; [|discriminate]. intros [= <-].
    assert (new : forall G t, ctx_at E c = Some G -> term_at E id = Some t -> oktm (wd b n) G t B).
    { intros G t ctx term.
      exact (claim_ok_sound cache b n c id G t B sound (contexts_sound _ sound b n c G ctx_known ctx) ok ctx term). }
    destruct sound as [cs hs ps cl]. constructor; cbn [add_claim checked_contexts checked_heads checked_premises]; try assumption.
    intros b' n' c' id' G t A' claimed ctx term.
    destruct (claim_at_add _ _ _ _ _ _ _ _ _ _ _ claimed) as [[[[[<- <-] <-] <-] <-]|old].
    + exact (new G t ctx term).
    + exact (cl b' n' c' id' G t A' old ctx term).
Qed.

Lemma krun_sound actions : forall cache next, ksound cache -> krun cache actions = Some next -> ksound next.
Proof.
  induction actions as [|a rest IH]; intros cache next sound; cbn [krun].
  - now intros [= <-].
  - destruct (kstep cache a) as [middle|] eqn:here; [|discriminate].
    exact (IH middle next (kstep_sound cache a middle sound here)).
Qed.

Lemma kinitial_sound : ksound kinitial.
Proof.
  constructor; unfold known_context, claim_at, present, premises_known;
    cbn [kinitial checked_contexts checked_heads checked_premises checked_claims existsb];
    intros *; rewrite ?PositiveMap.gempty; discriminate.
Qed.
End Shared.

(* The verdict: read the rows, run the schedule, and look up the root's claim
   in the root's world. *)
Definition check_shared rows actions root annotations expected_mark : bool :=
  match read_shared rows with
  | Some st =>
      match krun st annotations (shared_fuel rows) kinitial actions with
      | Some cache =>
          let defs := shared_definitions st in
          match ctx_at (shared_entries st) (query_ctx root), term_at (shared_entries st) (query_term root),
                eval_rty (shared_entries st) (query_ty root) with
          | Some G, Some t, Some A =>
              type_matches kernel_names (claim_at cache true (len G) (query_ctx root) (query_term root)) A &&
              match expected_mark with
              | Some mark => includes_verdict (judge_term defs annotations G t) mark
              | None => true
              end
          | _, _, _ => false
          end
      | None => false
      end
  | None => false
  end.

Theorem check_shared_sound rows actions root annotations expected_mark :
  check_shared rows actions root annotations expected_mark = true ->
  { st & { G & { t & { A &
    ((read_shared rows = Some st) *
     (ctx_at (shared_entries st) (query_ctx root) = Some G) *
     (term_at (shared_entries st) (query_term root) = Some t) *
     (eval_rty (shared_entries st) (query_ty root) = Some A) *
     kernel_registered (shared_definitions st) *
     kernel_typed (shared_definitions st) annotations G t A *
     (match expected_mark with
      | Some mark => verdict_le mark (judge_term (shared_definitions st) annotations G t)
      | None => True
      end))%type } } } }.
Proof.
  unfold check_shared.
  destruct (read_shared rows) as [st|] eqn:parsed; [|discriminate].
  destruct (krun st annotations (shared_fuel rows) kinitial actions) as [cache|] eqn:ran; [|discriminate].
  destruct (ctx_at (shared_entries st) (query_ctx root)) as [G|] eqn:ctx; [|discriminate].
  destruct (term_at (shared_entries st) (query_term root)) as [t|] eqn:term; [|discriminate].
  destruct (eval_rty (shared_entries st) (query_ty root)) as [A|] eqn:ty; [|discriminate].
  intros accepted. apply andb_true_iff in accepted as [typed marks_checked].
  apply type_matches_sound in typed.
  destruct (read_shared_sound rows st parsed) as [consistent made].
  pose proof (krun_sound st annotations (shared_fuel rows) consistent actions kinitial cache (kinitial_sound st annotations) ran) as sound.
  exists st, G, t, A. repeat split; try assumption.
  - exact (claims_sound st annotations cache sound true (len G) _ _ G t A typed ctx term).
  - destruct expected_mark; [now apply includes_verdict_sound|exact I].
Qed.

(* For diagnosis only: how many actions of a schedule are accepted. *)
Fixpoint krun_count st ms fuel cache actions n :=
  match actions with
  | [] => n
  | a :: rest => match kstep st ms fuel cache a with
                 | Some next => krun_count st ms fuel next rest (S n)
                 | None => n
                 end
  end.

Definition shared_progress rows actions annotations :=
  match read_shared rows with
  | Some st => Some (krun_count st annotations (shared_fuel rows) kinitial actions 0)
  | None => None
  end.
