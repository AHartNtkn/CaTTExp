(* External object positions of literal closure are read in signature order.
   Bound variables are levels above the context of the presentation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel Core.StructureNames
  Core.Contract Core.Structures Core.StructuresGrpd Core.PullbackShape Core.Variables Core.UniverseDeclarations
  Core.UniverseClosureChecking.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation st := (@structure declaration_name).
Local Abbreviation cell := (@rule declaration_name).
Local Abbreviation mm := (@multimap declaration_name).
Local Abbreviation same := (same_head declaration_eqb).
Local Abbreviation carrier first q i := (st (mk_st s_form first q i)).

(* The ordinary signature constructors, including the generated projection
   entries of a based signature. Appended grade data are properties at
   already displayed carriers and introduce no object positions. *)
Inductive presentation_signature first q i : Data K -> Ctx K -> Prop :=
| plain_signature E :
    signature st same mm first q E = true ->
    sort_entry q E i = true ->
    presentation_signature first q i (d_ctx E [] d_nil) E
| based_signature_without_suffix E s F :
    based_signature st cell same mm first q E s empty = Some F ->
    sort_entry q F i = true ->
    presentation_signature first q i (d_ctx E [] (d_sub s d_nil)) F
| based_signature_with_suffix E s D F :
    based_signature st cell same mm first q E s D = Some F ->
    sort_entry q F i = true ->
    presentation_signature first q i (d_ctx E [] (d_sub s (d_ctx D [] d_nil))) F
| graded_signature E D :
    data_ok st cell same mm first q E D = true ->
    sort_entry q E i = true ->
    presentation_signature first q i (d_ctx E [] (d_ctx D [] d_nil)) E.

Lemma read_presentation_signature_sound first q i ix E :
  read_presentation_signature first q i ix = Some E ->
  presentation_signature first q i ix E.
Proof.
  destruct ix as [|C [|a ls] rest| | |]; try discriminate.
  destruct rest as [|D [|a ls] rest| | |s rest]; try discriminate.
  - cbn [read_presentation_signature structure_sig].
    destruct (signature st same mm first q C) eqn:sig; [|discriminate].
    destruct (sort_entry q C i) eqn:sort; [|discriminate].
    intros [= <-]. now constructor.
  - destruct rest; try discriminate.
    cbn [read_presentation_signature].
    destruct (data_ok st cell same mm first q C D) eqn:data; [|discriminate].
    destruct (sort_entry q C i) eqn:sort; [|discriminate].
    intros [= <-]. now constructor.
  - destruct rest as [|D [|a ls] rest| | |]; try discriminate.
    + cbn [read_presentation_signature structure_sig].
      destruct (based_signature st cell same mm first q C s empty) as [F|] eqn:sig; [|discriminate].
      destruct (sort_entry q F i) eqn:sort; [|discriminate].
      intros [= <-]. now eapply based_signature_without_suffix.
    + destruct rest; try discriminate.
      cbn [read_presentation_signature structure_sig].
      destruct (based_signature st cell same mm first q C s D) as [F|] eqn:sig; [|discriminate].
      destruct (sort_entry q F i) eqn:sort; [|discriminate].
      intros [= <-]. now eapply based_signature_with_suffix.
Qed.

Lemma read_presentation_signature_complete first q i ix E :
  presentation_signature first q i ix E ->
  read_presentation_signature first q i ix = Some E.
Proof.
  destruct 1; cbn [read_presentation_signature structure_sig]; now rewrite H, H0.
Qed.

(* The grade suffix is checked for typing by the ordinary formation
   row, even though the occurrences are read only from the main telescope. *)
Definition formation_context (ix : Data K) (E : Ctx K) : Ctx K :=
  match ix with
  | d_ctx _ [] (d_ctx D [] d_nil) => app_ctx E D
  | _ => E
  end.

Theorem presentation_signature_formation es first q i ix E :
  presentation_signature first q i ix E ->
  term_rows K (declaration_table es) (carrier first q i) ix =
    Some (mk_row [is_ctx (formation_context ix E)] (Brep.take q (formation_context ix E)) star).
Proof.
  destruct 1;
    cbn [term_rows declaration_table declaration_rows ordinary_table kernel kernel_rows
      grpd_rows st_rows structure_sig formation_context s_first s_q s_i s_kind].
  all: now rewrite H, H0.
Qed.

Theorem presentation_signature_recognized es first q i ix row :
  term_rows K (declaration_table es) (carrier first q i) ix = Some row ->
  exists E, presentation_signature first q i ix E.
Proof.
  assert (refused : read_presentation_signature first q i ix = None ->
    term_rows K (declaration_table es) (carrier first q i) ix = None).
  { cbn [term_rows declaration_table declaration_rows ordinary_table kernel kernel_rows].
    destruct ix as [|E [|a ls] rest| | |]; try reflexivity.
    destruct rest as [|D [|a ls] rest| | |s rest]; try reflexivity.
    - cbn [read_presentation_signature grpd_rows st_rows structure_sig s_kind s_i s_q s_first].
      destruct (signature st same mm first q E); [|reflexivity].
      destruct (sort_entry q E i); cbn [andb]; congruence.
    - destruct rest;
        cbn [read_presentation_signature grpd_rows st_rows structure_sig s_kind s_i s_q s_first];
        try reflexivity;
        destruct (data_ok st cell same mm first q E D); try reflexivity;
        destruct (sort_entry q E i); cbn [andb]; congruence.
    - cbn [read_presentation_signature grpd_rows st_rows s_kind s_i s_q s_first].
      destruct (structure_sig st cell same mm first q (d_ctx E [] (d_sub s rest))) as [F|];
        [|reflexivity].
      destruct (sort_entry q F i); congruence. }
  destruct (read_presentation_signature first q i ix) as [E|] eqn:read.
  - intros _. exists E. now apply read_presentation_signature_sound.
  - rewrite (refused eq_refl). discriminate.
Qed.

Definition ambient_object ambient (t : Tm K) :=
  Forall (fun j => j < ambient) (tm_vars t).

Lemma read_fixed_slot ambient t objects :
  fixed_slot ambient t = Some objects <->
  ambient_object ambient t /\ objects = [t].
Proof.
  unfold fixed_slot, ambient_object.
  destruct (tm_in ambient t) eqn:scope.
  - split; [intros [= <-]; split; [now apply (proj1 (proj2 vars_below))|reflexivity]|now intros [_ ->]].
  - split; [discriminate|intros [scoped _]; apply (proj1 (proj2 vars_below)) in scoped; congruence].
Qed.

Definition nonvariable (t : Tm K) := forall j, t <> var j.
Definition ordinary_carrier_form (t : Tm K) :=
  exists first q i ix s, t = former (carrier first q i) ix s.

(* The ordinary classifiers determine an end's shape. These clauses
   specify which objects that shape exposes, excluding its map legs. *)
Inductive leaf_occurrences first q (E : Ctx K) (t : Tm K) :
    list (bool * Tm K) -> Prop :=
| comma_occurrences k d N P n X x :
    classify st same mm q E t = Some (p_ext k d) ->
    ext_args st same t = Some (N, P, n, X, x) ->
    leaf_occurrences first q E t [(false, N); (false, P)]
| pullback_occurrences span :
    classify st same mm q E t = Some p_open ->
    fixed_base_pullback st same q E t = true ->
    read_pullback st same t = Some span ->
    leaf_occurrences first q E t
      [(carrier_leaf q E (left_object span), left_object span);
       (false, base_object span);
       (carrier_leaf q E (right_object span), right_object span)]
| last_product_occurrences h ix s :
    classify st same mm q E t = Some p_open ->
    first = false ->
    prod_source st same q E t = true ->
    t = former h ix s ->
    leaf_occurrences first q E t (map (fun a => (carrier_leaf q E a, a)) (sub_list s))
| covariant_occurrence :
    classify st same mm q E t = Some p_open ->
    fixed_base_pullback st same q E t = false ->
    (first = true \/ prod_source st same q E t = false) ->
    leaf_occurrences first q E t [(true, t)]
| ordinary_occurrence :
    (forall k d, classify st same mm q E t <> Some (p_ext k d)) ->
    classify st same mm q E t <> Some p_open ->
    leaf_occurrences first q E t [(first || carrier_leaf q E t, t)].

Local Lemma heads_sound : forall x y, same x y = true -> x = y.
Proof. apply same_head_sound, declaration_eqb_sound. Qed.

Local Lemma heads_refl : forall x, same x x = true.
Proof. apply same_head_refl, declaration_eqb_refl. Qed.

Lemma read_leaf_occurrences first q E t occurrences :
  source_leaf_slots first q E t = occurrences <-> leaf_occurrences first q E t occurrences.
Proof.
  split.
  - intros <-. unfold source_leaf_slots.
    destruct (classify st same mm q E t) as [[k|k d| |]|] eqn:classified;
      try solve [apply ordinary_occurrence; congruence].
    + destruct (classify_ext st same mm heads_sound _ _ _ _ _ classified)
        as (dir & N & P & n & shape & _).
      assert (args : ext_args st same t = Some (N, P, n, var k, var d)).
      { rewrite shape. apply ext_args_head, heads_refl. }
      rewrite args. eapply comma_occurrences; [exact classified|exact args].
    + destruct (fixed_base_pullback st same q E t) eqn:pullback.
      * destruct (fixed_base_pullback_sound st same heads_sound _ _ _ pullback)
          as (span & shape & _).
        assert (args : read_pullback st same t = Some span).
        { rewrite shape. apply read_pullback_term, heads_refl. }
        rewrite args. eapply pullback_occurrences; eassumption.
      * destruct first.
        -- cbn. apply covariant_occurrence; auto.
        -- cbn [negb andb]. destruct (prod_source st same q E t) eqn:prod.
           ++ destruct t as [j|D A r|h ix s]; try discriminate.
              eapply last_product_occurrences; eauto.
           ++ apply covariant_occurrence; auto.
  - destruct 1 as [k d N P n X x classified args|span classified shape args|
      h ix s classified last prod form|classified not_pullback polarity|
      not_extended not_open]; unfold source_leaf_slots.
    + now rewrite classified, args.
    + now rewrite classified, shape, args.
    + assert (not_pullback : fixed_base_pullback st same q E t = false).
      { destruct (fixed_base_pullback st same q E t) eqn:test; auto.
        rewrite (pullback_not_prod st same heads_sound _ _ _ test) in prod.
        discriminate. }
      now rewrite classified, not_pullback, last, prod, form.
    + rewrite classified, not_pullback. destruct polarity as [->| ->]; [reflexivity|now destruct first].
    + destruct (classify st same mm q E t) as [[|k d| |]|] eqn:classified;
        try reflexivity.
      * exfalso. now apply (not_extended k d).
      * contradiction.
Qed.

Definition concatenates {A B} (R : A -> list B -> Prop) (xs : list A) (ys : list B) :=
  exists parts, Forall2 R xs parts /\ ys = concat parts.

Lemma read_concatenates {A B} (R : A -> list B -> Prop) (f : A -> list B) xs ys :
  (forall a b, f a = b <-> R a b) ->
  flat_map f xs = ys <-> concatenates R xs ys.
Proof.
  intros read. split.
  - intros <-. exists (map f xs). split.
    + induction xs; constructor; auto. now apply read.
    + induction xs; cbn; congruence.
  - intros (parts & derived & ->). induction derived; cbn; [reflexivity|].
    now rewrite (proj2 (read x y) H), IHderived.
Qed.

Definition explicit_source_list (t : Tm K) (ends : list (Tm K)) :=
  (t = former (mm Multimap.mm_nil) d_nil sub_empty /\ ends = []) \/
  (exists s, 2 <= sub_len s /\
    t = former (mm (Multimap.mm_list (sub_len s - 2))) d_nil s /\ ends = sub_list s).

Lemma read_explicit_source_list t ends :
  explicit_inputs same mm t = Some ends <-> explicit_source_list t ends.
Proof.
  split.
  - destruct t as [j|D A s|h ix s]; try discriminate.
    destruct ix; try discriminate.
    destruct s as [|s t].
    + cbn [explicit_inputs]. destruct (same h (mm Multimap.mm_nil)) eqn:name; [|discriminate].
      apply heads_sound in name as ->. intros [= <-]. now left.
    + cbn [explicit_inputs list_args].
      destruct (Nat.leb 2 (sub_len (sub_extend s t)) &&
        same h (mm (Multimap.mm_list (sub_len (sub_extend s t) - 2)))) eqn:checked; [|discriminate].
      apply andb_true_iff in checked as [arity name].
      apply heads_sound in name as ->. apply Nat.leb_le in arity.
      intros [= <-]. right. exists (sub_extend s t). auto.
  - intros [(-> & ->)|(s & arity & -> & ->)].
    + cbn [explicit_inputs]. now rewrite heads_refl.
    + destruct s as [|s t]; [cbn [sub_len] in arity; lia|].
      apply Nat.leb_le in arity.
      cbn [explicit_inputs list_args]. now rewrite arity, heads_refl.
Qed.

Inductive source_occurrences first q E (t : Tm K) : list (bool * Tm K) -> Prop :=
| source_single occurrences :
    (forall ends, ~ explicit_source_list t ends) ->
    leaf_occurrences first q E t occurrences ->
    source_occurrences first q E t occurrences
| source_list ends occurrences :
    explicit_source_list t ends ->
    concatenates (leaf_occurrences first q E) ends occurrences ->
    source_occurrences first q E t occurrences.

Lemma read_source_occurrences first q E t occurrences :
  signature_source_slots first q E t = occurrences <->
  source_occurrences first q E t occurrences.
Proof.
  unfold signature_source_slots. split.
  - destruct (explicit_inputs same mm t) as [ends|] eqn:shape.
    + intros read. eapply source_list; [exact (proj1 (read_explicit_source_list _ _) shape)|].
      eapply read_concatenates; [apply read_leaf_occurrences|exact read].
    + intros read. apply source_single.
      * intros ends explicit. apply read_explicit_source_list in explicit. congruence.
      * now apply read_leaf_occurrences.
  - destruct 1 as [occurrences single derived|ends occurrences source derived].
    + destruct (explicit_inputs same mm t) as [ends|] eqn:shape.
      * exfalso. exact (single ends (proj1 (read_explicit_source_list _ _) shape)).
      * now apply read_leaf_occurrences.
    + rewrite (proj2 (read_explicit_source_list _ _) source).
      eapply read_concatenates; [apply read_leaf_occurrences|exact derived].
Qed.

Definition open_target q E target :=
  classify st same mm q E target = Some p_open \/
  exists k, classify st same mm q E target = Some (p_sort k).

Inductive target_occurrences q E target : bool -> list (bool * Tm K) -> Prop :=
| covariant_target first positions :
    (first = false \/ open_target q E target) ->
    leaf_occurrences true q E target positions ->
    target_occurrences q E target first positions
| fixed_target :
    ~ open_target q E target ->
    target_occurrences q E target true [(false, target)].

Lemma read_target_occurrences (first : bool) q E target positions :
  (if first then
     match classify st same mm q E target with
     | Some p_open | Some (p_sort _) => source_leaf_slots true q E target
     | _ => [(false, target)]
     end
   else source_leaf_slots true q E target) = positions <->
  target_occurrences q E target first positions.
Proof.
  split.
  - destruct first.
    + destruct (classify st same mm q E target) as [[k| | |]|] eqn:shape;
        try solve [intros <-; apply fixed_target; unfold open_target;
          intros [e|(k & e)]; congruence].
      * intros read. apply covariant_target; [right; right; eauto|now apply read_leaf_occurrences].
      * intros read. apply covariant_target; [now right; left|now apply read_leaf_occurrences].
    + intros read. apply covariant_target; [now left|now apply read_leaf_occurrences].
  - destruct 1 as [f slots [->|[shape|(k & shape)]] derived|fixed];
      try solve [apply read_leaf_occurrences; exact derived].
    + destruct f; [rewrite shape|]; now apply read_leaf_occurrences.
    + destruct f; [rewrite shape|]; now apply read_leaf_occurrences.
    + destruct (classify st same mm q E target) as [[k| | |]|] eqn:shape; try reflexivity.
      * exfalso. apply fixed. right. now exists k.
      * exfalso. apply fixed. now left.
Qed.

Inductive object_ends (A : Ty K) : Tm K -> Tm K -> Prop :=
| operation_ends source target :
    cshape_of A = Some (c_op source target) -> object_ends A source target
| cell_ends levels source target :
    cshape_of A = Some (c_cells levels source target) -> object_ends A source target.

Inductive entry_occurrences first q (E : Ctx K) j : list (bool * Tm K) -> Prop :=
| carrier_occurrences :
    (forall A source target, lookup E j = Some A -> ~ object_ends A source target) ->
    entry_occurrences first q E j []
| operation_occurrences A source target inputs outputs :
    lookup E j = Some A ->
    object_ends A source target ->
    source_occurrences first q E source inputs ->
    target_occurrences q E target first outputs ->
    entry_occurrences first q E j (inputs ++ outputs).

Lemma read_entry_occurrences first q E j occurrences :
  signature_entry_slots first q E j = occurrences <-> entry_occurrences first q E j occurrences.
Proof.
  unfold signature_entry_slots. split.
  - intros <-. destruct (lookup E j) as [A|] eqn:entry.
    2: { constructor. congruence. }
    destruct (cshape_of A) as [[|source target|levels source target]|] eqn:shape;
      try solve [apply carrier_occurrences; intros A' u v found ends;
        assert (A' = A) by congruence; subst A'; inversion ends; congruence].
    all: eapply operation_occurrences; [exact entry|econstructor; exact shape|
      apply read_source_occurrences; reflexivity|apply read_target_occurrences; reflexivity].
  - destruct 1 as [missing|A source target inputs outputs entry ends inp out].
    + destruct (lookup E j) as [A|] eqn:entry; [|reflexivity].
      destruct (cshape_of A) as [[|source target|levels source target]|] eqn:shape;
        try reflexivity; exfalso; apply (missing A source target eq_refl);
        first [apply operation_ends; exact shape|eapply cell_ends; exact shape].
    + rewrite entry. destruct ends as [source target shape|levels source target shape];
        rewrite shape, (proj2 (read_source_occurrences _ _ _ _ _) inp),
          (proj2 (read_target_occurrences _ _ _ _ _) out); reflexivity.
Qed.

Inductive parameter_occurrence first q (E : Ctx K) (s : Sub K) j : slot_position -> Prop :=
| object_parameter :
    lookup E j = Some star ->
    parameter_occurrence first q E s j
      (ObjectSlot (param_open st same mm first q E j) (sub_lookup s j))
| other_parameter :
    lookup E j <> Some star ->
    parameter_occurrence first q E s j NoSlot.

Lemma read_parameter_occurrence first q E s j position :
  parameter_position first q E s j = position <-> parameter_occurrence first q E s j position.
Proof.
  unfold parameter_position. split.
  - intros <-. destruct (lookup E j) as [[| |]|] eqn:entry; constructor; congruence.
  - destruct 1 as [entry|entry]; [now rewrite entry|].
    destruct (lookup E j) as [[| |]|]; congruence.
Qed.

Inductive endpoint_occurrence (generic : Sub K) : bool * Tm K -> slot_position -> Prop :=
| endpoint_level opened j : endpoint_occurrence generic (opened, var j) NoSlot
| endpoint_object opened t :
    nonvariable t ->
    endpoint_occurrence generic (opened, t) (ObjectSlot opened (subst_tm t generic)).

Lemma read_endpoint_occurrence generic endpt position :
  endpoint_position generic endpt = position <-> endpoint_occurrence generic endpt position.
Proof.
  split.
  - intros <-. destruct endpt as [opened [j|D A s|h ix s]];
      [apply endpoint_level|apply endpoint_object; discriminate..].
  - destruct 1 as [opened j|opened [j|D A s|h ix s] nonvar]; try reflexivity.
    exfalso. exact (nonvar j eq_refl).
Qed.

Definition signature_occurrences first q E s fresh positions :=
  exists parameters ends entries,
    Forall2 (parameter_occurrence first q E s) (seq 0 q) parameters /\
    concatenates (entry_occurrences first q E) (seq q (len E - q)) ends /\
    Forall2 (endpoint_occurrence (extend_sub s fresh (len E - q))) ends entries /\
    positions = parameters ++ entries.

Lemma read_occurrence_map {A B} (R : A -> B -> Prop) (f : A -> B) xs ys :
  (forall a b, f a = b <-> R a b) ->
  map f xs = ys <-> Forall2 R xs ys.
Proof.
  intros read. split.
  - intros <-. induction xs; constructor; auto. now apply read.
  - induction 1; cbn; [reflexivity|]. now rewrite (proj2 (read _ _) H), IHForall2.
Qed.

Lemma read_signature_occurrences first q E s fresh positions :
  signature_positions first q E s fresh = positions <->
  signature_occurrences first q E s fresh positions.
Proof.
  unfold signature_positions, signature_occurrences.
  split.
  - intros <-. do 3 eexists. repeat split.
    + apply (proj1 (read_occurrence_map _ _ _ _ (read_parameter_occurrence first q E s))).
      reflexivity.
    + apply (proj1 (read_concatenates _ _ _ _ (read_entry_occurrences first q E))).
      reflexivity.
    + apply (proj1 (read_occurrence_map _ _ _ _ (read_endpoint_occurrence _))).
      reflexivity.
  - intros (parameters & ends & entries & params & endpoints & body & ->).
    f_equal.
    + exact (proj2 (read_occurrence_map _ _ _ _ (read_parameter_occurrence first q E s)) params).
    + rewrite (proj2 (read_concatenates _ _ _ _ (read_entry_occurrences first q E)) endpoints).
      exact (proj2 (read_occurrence_map _ _ _ _ (read_endpoint_occurrence _)) body).
Qed.

(* Inductive derivations carry no fuel. The list judgments preserve order
   and multiplicity, and distinguish fixed positions from open positions.
   Only open positions admit descent or the discharge of a bound level. *)
Inductive external_term ambient : nat -> Tm K -> list (Tm K) -> Prop :=
| atomic_object fresh t :
    ~ ordinary_carrier_form t ->
    ambient_object ambient t ->
    external_term ambient fresh t [t]
| structured_object fresh first q i ix s E positions objects :
    sub_len s = q ->
    Forall (fun j => j < fresh) (sub_vars s) ->
    presentation_signature first q i ix E ->
    signature_occurrences first q E s fresh positions ->
    external_positions ambient (fresh + (len E - q)) positions objects ->
    external_term ambient fresh (former (carrier first q i) ix s) objects
with external_positions ambient : nat -> list slot_position -> list (Tm K) -> Prop :=
| positions_nil fresh : external_positions ambient fresh [] []
| positions_skip fresh rest objects :
    external_positions ambient fresh rest objects ->
    external_positions ambient fresh (NoSlot :: rest) objects
| positions_fixed fresh t rest objects :
    ambient_object ambient t ->
    external_positions ambient fresh rest objects ->
    external_positions ambient fresh (ObjectSlot false t :: rest) (t :: objects)
| positions_ambient fresh j rest objects :
    j < ambient ->
    external_positions ambient fresh rest objects ->
    external_positions ambient fresh (ObjectSlot true (var j) :: rest) (var j :: objects)
| positions_bound fresh j rest objects :
    ambient <= j < fresh ->
    external_positions ambient fresh rest objects ->
    external_positions ambient fresh (ObjectSlot true (var j) :: rest) objects
| positions_descend fresh t rest here later :
    nonvariable t ->
    external_term ambient fresh t here ->
    external_positions ambient fresh rest later ->
    external_positions ambient fresh (ObjectSlot true t :: rest) (here ++ later).

Scheme external_term_induction := Induction for external_term Sort Prop
with external_positions_induction := Induction for external_positions Sort Prop.
Combined Scheme external_induction from external_term_induction, external_positions_induction.

Lemma collect_external_positions_sound fuel ambient fresh positions objects :
  (forall t here, presentation_slots fuel ambient fresh t = Some here ->
    external_term ambient fresh t here) ->
  collect_slots (read_position ambient fresh (presentation_slots fuel ambient fresh))
    positions = Some objects ->
  external_positions ambient fresh positions objects.
Proof.
  intros descend. revert objects.
  induction positions as [|position rest IH]; cbn [collect_slots].
  - intros objects [= <-]. constructor.
  - intros objects read.
    destruct (collect_slots _ rest) as [later|] eqn:read_rest.
    2: { destruct (read_position ambient fresh (presentation_slots fuel ambient fresh) position);
         discriminate. }
    destruct position as [|[|] t].
    + cbn [read_position] in read. injection read as <-. now apply positions_skip, IH.
    + destruct t as [j|D A s|h ix s].
      * cbn [read_position] in read.
        destruct (Nat.ltb_spec j ambient).
        -- injection read as <-. apply positions_ambient; auto.
        -- destruct (Nat.ltb_spec j fresh); [|discriminate].
           injection read as <-. apply positions_bound; [lia|auto].
      * cbn [read_position] in read.
        destruct (presentation_slots fuel ambient fresh (coh D A s)) as [here|] eqn:read_here;
          [|discriminate].
        injection read as <-. apply positions_descend; [discriminate|now apply descend|auto].
      * cbn [read_position] in read.
        destruct (presentation_slots fuel ambient fresh (former h ix s)) as [here|] eqn:read_here;
          [|discriminate].
        injection read as <-. apply positions_descend; [discriminate|now apply descend|auto].
    + cbn [read_position] in read. destruct (fixed_slot ambient t) as [here|] eqn:read_here;
        [|discriminate].
      apply read_fixed_slot in read_here as [scope ->]. injection read as <-.
      apply positions_fixed; [exact scope|now apply IH].
Qed.

Lemma presentation_slots_sound fuel ambient fresh t objects :
  presentation_slots fuel ambient fresh t = Some objects ->
  external_term ambient fresh t objects.
Proof.
  revert fresh t objects.
  induction fuel as [|fuel IH]; [discriminate|].
  intros fresh t objects read.
  assert (atomic : forall u, ~ ordinary_carrier_form u ->
    fixed_slot ambient u = Some objects -> external_term ambient fresh u objects).
  { intros u atomic scope. apply read_fixed_slot in scope as [scope ->]. now constructor. }
  destruct t as [j|D A s|h ix s];
    try solve [apply atomic; [intros (? & ? & ? & ? & ? & e); discriminate e|exact read]].
  destruct h as [r|m|[kind first q i]|d|sh|p|l|name];
    try solve [apply atomic; [intros (? & ? & ? & ? & ? & e); discriminate e|exact read]].
  destruct kind;
    try solve [apply atomic; [intros (? & ? & ? & ? & ? & e); discriminate e|exact read]].
  cbn [presentation_slots] in read.
  destruct (Nat.eqb (sub_len s) q && sub_in fresh s) eqn:args; [|discriminate].
  apply andb_true_iff in args as [arity scope].
  apply Nat.eqb_eq in arity.
  apply (proj2 (proj2 vars_below)) in scope.
  destruct (read_presentation_signature first q i ix) as [E|] eqn:sig; [|discriminate].
  eapply structured_object;
    [exact arity|exact scope|exact (read_presentation_signature_sound _ _ _ _ _ sig)|
     apply read_signature_occurrences; reflexivity|].
  eapply collect_external_positions_sound; [intros u here how; exact (IH _ _ _ how)|exact read].
Qed.

Lemma presentation_slots_complete ambient :
  (forall fresh t objects, external_term ambient fresh t objects ->
    exists bound, forall fuel, bound <= fuel ->
      presentation_slots fuel ambient fresh t = Some objects) /\
  (forall fresh ps objects, external_positions ambient fresh ps objects ->
    exists bound, forall fuel, bound <= fuel ->
      collect_slots (read_position ambient fresh (presentation_slots fuel ambient fresh)) ps =
        Some objects).
Proof.
  apply external_induction.
  - intros fresh t atomic scope.
    assert (fixed : fixed_slot ambient t = Some [t]) by (apply read_fixed_slot; auto).
    exists 1. intros [|fuel] enough; [lia|].
    destruct t as [j|D A s|h ix s]; try exact fixed.
    destruct h as [r|m|[kind first q i]|d|sh|p|l|name]; try exact fixed.
    destruct kind; try exact fixed.
    exfalso. apply atomic. repeat eexists.
  - intros fresh first q i ix s E positions objects arity scope sig occurrences _ [bound IH].
    exists (S bound). intros [|fuel] enough; [lia|].
    cbn [presentation_slots]. apply (proj2 (proj2 vars_below)) in scope.
    rewrite arity, Nat.eqb_refl, scope.
    rewrite (read_presentation_signature_complete _ _ _ _ _ sig),
      (proj2 (read_signature_occurrences _ _ _ _ _ _) occurrences).
    apply IH. lia.
  - intros fresh. exists 0. reflexivity.
  - intros fresh rest objects _ [bound IH]. exists bound.
    intros fuel enough. cbn [collect_slots read_position].
    now rewrite (IH fuel enough).
  - intros fresh t rest objects scope _ [bound IH]. exists bound.
    intros fuel enough. cbn [collect_slots read_position].
    assert (fixed : fixed_slot ambient t = Some [t]) by (apply read_fixed_slot; auto).
    now rewrite fixed, (IH fuel enough).
  - intros fresh j rest objects scope _ [bound IH]. exists bound.
    intros fuel enough. cbn [collect_slots read_position].
    apply Nat.ltb_lt in scope. now rewrite scope, (IH fuel enough).
  - intros fresh j rest objects scope _ [bound IH]. exists bound.
    intros fuel enough. cbn [collect_slots read_position].
    destruct scope as [lower upper]. apply Nat.ltb_ge in lower. apply Nat.ltb_lt in upper.
    now rewrite lower, upper, (IH fuel enough).
  - intros fresh t rest here later not_var _ [tbound term] _ [pbound positions].
    exists (Nat.max tbound pbound). intros fuel enough. cbn [collect_slots].
    rewrite (positions fuel ltac:(lia)).
    destruct t; [exfalso; eapply not_var; reflexivity|..];
      cbn [read_position]; now rewrite (term fuel ltac:(lia)).
Qed.

Inductive external_object_positions ambient : fibre_expression -> list (Tm K) -> Prop :=
| fixed_object_positions t :
    ambient_object ambient t ->
    external_object_positions ambient (ExternalObject t) [t]
| signature_object_positions t objects :
    ordinary_carrier_form t ->
    external_term ambient ambient t objects ->
    external_object_positions ambient (SignatureObject t) objects.

Theorem external_objects_sound fuel ambient expression objects :
  external_objects fuel ambient expression = Some objects ->
  external_object_positions ambient expression objects.
Proof.
  destruct expression as [t|[j|D A s|h ix s]]; try discriminate.
  - cbn [external_objects]. intros read. apply read_fixed_slot in read as [scope ->].
    now constructor.
  - destruct h as [r|m|[kind first q i]|d|sh|p|l|name]; try discriminate.
    destruct kind; try discriminate. intros read.
    apply signature_object_positions.
    + repeat eexists.
    + now apply (presentation_slots_sound fuel).
Qed.

Theorem external_objects_complete ambient expression objects :
  external_object_positions ambient expression objects ->
  exists bound, forall fuel, bound <= fuel ->
    external_objects fuel ambient expression = Some objects.
Proof.
  destruct 1 as [t scope|t objects (first & q & i & ix & s & ->) derived].
  - exists 0. intros. cbn [external_objects]. now apply read_fixed_slot.
  - exact (proj1 (presentation_slots_complete ambient) _ _ _ derived).
Qed.

Print Assumptions external_objects_sound.
Print Assumptions external_objects_complete.

Lemma external_occurrences_scoped ambient :
  (forall fresh t objects, external_term ambient fresh t objects ->
    Forall (ambient_object ambient) objects) /\
  (forall fresh ps objects, external_positions ambient fresh ps objects ->
    Forall (ambient_object ambient) objects).
Proof.
  apply external_induction; intros; auto using Forall_cons, Forall_nil.
  - constructor; [unfold ambient_object; cbn [tm_vars]; auto using Forall_cons, Forall_nil
                 |assumption].
  - now apply Forall_app.
Qed.

Corollary external_objects_scoped fuel ambient expression objects :
  external_objects fuel ambient expression = Some objects ->
  Forall (ambient_object ambient) objects.
Proof.
  intros read. apply external_objects_sound in read.
  destruct read as [t scope|t objects _ slots].
  - now constructor.
  - exact (proj1 (external_occurrences_scoped ambient) _ _ _ slots).
Qed.

Theorem external_positions_unique ambient expression objects others :
  external_object_positions ambient expression objects ->
  external_object_positions ambient expression others ->
  objects = others.
Proof.
  intros left right.
  destruct (external_objects_complete _ _ _ left) as [bound found].
  destruct (external_objects_complete _ _ _ right) as [bound' found'].
  pose proof (found (Nat.max bound bound') (Nat.le_max_l bound bound')).
  pose proof (found' (Nat.max bound bound') (Nat.le_max_r bound bound')).
  congruence.
Qed.

Print Assumptions external_positions_unique.
Print Assumptions presentation_signature_formation.
Print Assumptions presentation_signature_recognized.
Print Assumptions external_objects_scoped.
