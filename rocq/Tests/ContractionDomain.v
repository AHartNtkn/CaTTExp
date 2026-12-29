From CaTTExp.Tests Require Import Common.
From Stdlib Require Import Lia.

(* X, Y, f : X → Y, g : X → Y, c : f ≡ g. Contraction removes c and g. *)
Local Definition map_in_levels := maps [v 0] (v 1).
Local Definition parallel_context := G [star; star; map_in_levels; map_in_levels; cell Eq 0 map_in_levels (v 2) (v 3)].
Local Definition parallel_map := lower_ty (length parallel_context) map_in_levels.
Local Definition initial := State var (seq 0 (length parallel_context)).
Local Definition contracted := match try_step parallel_context initial with Some st => st | None => initial end.
Local Definition surviving := GN 2 [GE 4].
Local Definition at_map := coh parallel_context parallel_map (vs 0 (length parallel_context)).
Local Definition at_equality := coh parallel_context (cell Eq 0 parallel_map at_map (v 2)) (vs 0 (length parallel_context)).

Local Lemma contraction : ct parallel_context contracted.
Proof.
  split.
  - split.
    + eapply steps_one with (st' := contracted); [|constructor].
      eapply step_at with (c := 0) (y := 1) (u := v 2) (g := 0) (B := parallel_map) (l := v 2) (r := v 1).
      * now left.
      * now right; left.
      * reflexivity.
      * now left.
      * exists (v 1). reflexivity.
      * intros x inside eq.
        change (In x [0; 1; 2; 3; 4]) in inside.
        destruct inside as [<-|[<-|[<-|[<-|[<-|[]]]]]];
          [apply Nat.le_refl|contradiction eq|contradiction eq|contradiction eq|contradiction eq].
      * intros z eq. inversion eq. lia.
    + intros x inside.
      change (In x [2; 3; 4]) in inside.
      destruct inside as [<-|[<-|[<-|[]]]]; exact (fun impossible => impossible).
  - exists (Vertex (Glob 2 []) 0 3 [Edge 4]). split.
    + constructor; [reflexivity | cbn; lia | constructor; [reflexivity | constructor] |].
      constructor; [constructor; reflexivity | constructor].
    + apply perm_swap.
Qed.

Local Abbreviation lookup := (now parallel_context contracted).
Local Abbreviation names_left := (rest contracted).

Local Lemma only_map_declaration c Xs Y : In c names_left ->
  base_of (view (lookup c)) = Some (map var Xs, v Y) -> c = 2 /\ Xs = [4] /\ Y = 3.
Proof.
  intros inside shape.
  change (In c [2; 3; 4]) in inside.
  destruct inside as [<-|[<-|[<-|[]]]]; [|discriminate shape|discriminate shape].
  change (Some ([v 4], v 3) = Some (map var Xs, v Y)) in shape.
  destruct Xs as [|X [|X' Xs]]; inversion shape; now subst.
Qed.

Local Lemma piece_at_source G0 Xs : piece lookup names_left G0 Xs 4 -> G0 = GE 4.
Proof.
  intro part. inversion part; subst; [reflexivity|].
  match goal with
  | inside : In ?c names_left, shape : base_of (view (lookup ?c)) = _ |- _ =>
      destruct (only_map_declaration _ _ _ inside shape) as (_ & _ & impossible); discriminate
  end.
Qed.

Local Lemma unique_map z : is_map lookup names_left [4] 3 z -> z = [surviving].
Proof.
  intros (G0 & -> & part & _). inversion part; subst.
  match goal with
  | inside : In ?c names_left, shape : base_of (view (lookup ?c)) = _ |- _ =>
      destruct (only_map_declaration _ _ _ inside shape) as (-> & -> & _)
  end.
  match goal with children : pieces _ _ _ _ [4] |- _ => inversion children end.
  match goal with
  | input : ?ins ++ ?ins' = [4], output : ?X :: ?Xs = ?ins ++ ?ins' |- _ =>
      rewrite input in output; injection output as -> ->
  end.
  match goal with tail : pieces _ _ _ _ [] |- _ => inversion tail; subst end.
  match goal with child : piece _ _ ?G _ 4 |- _ => rewrite (piece_at_source G _ child) end.
  reflexivity.
Qed.

Local Lemma the_surviving_map : the_cell lookup names_left (sub_ty (kappa contracted) parallel_map) [surviving].
Proof.
  change (the_cell lookup names_left (maps (map var [4]) (v 3)) [surviving]).
  apply one_map. split.
  - exists surviving. split; [reflexivity|]. split; [|reflexivity].
    apply piece_vertex with (Xs := [4]).
    + exact (or_introl eq_refl).
    + exact (or_intror (or_introl eq_refl)).
    + reflexivity.
    + exact I.
    + apply pieces_cons with (ins := [4]) (ins' := []).
      * apply piece_edge; [exact (or_intror (or_intror (or_introl eq_refl)))|reflexivity].
      * constructor.
  - intros z map. now rewrite (unique_map _ map).
Qed.

Example contraction_preserves_coherence : coherent parallel_context parallel_map.
Proof.
  split; [discriminate|]. split; [repeat constructor|]. split; [repeat constructor|].
  exists contracted. split; [exact contraction|]. exists [surviving]. exact the_surviving_map.
Qed.

Example nested_value_uses_surviving_arguments : value_of lookup names_left at_map [surviving].
Proof.
  set (values := fun x => if x =? 2 then [surviving] else [GE x]).
  change (value_of lookup names_left (coh parallel_context parallel_map (vs 0 (length parallel_context))) (flat_map (image values) [surviving])).
  eapply value_coh with (st := contracted); [exact contraction|exact the_surviving_map|].
  intros x inside.
  change (In x [2; 3; 4]) in inside.
  destruct inside as [<-|[<-|[<-|[]]]].
  - change (value_of lookup names_left (v 2) [GN 2 (map GE [4])]).
    apply value_var with (Y := 3).
    + exact (or_introl eq_refl).
    + constructor; [exact (or_intror (or_intror (or_introl eq_refl)))|constructor].
    + exact (or_intror (or_introl eq_refl)).
    + reflexivity.
    + exact I.
  - apply value_ob; [exact (or_intror (or_introl eq_refl))|reflexivity].
  - apply value_ob; [exact (or_intror (or_intror (or_introl eq_refl)))|reflexivity].
Qed.

Example checker_ignores_removed_arguments : eval 32 lookup names_left at_map = Some [surviving].
Proof. reflexivity. Qed.

Example checker_rejects_removed_generator : eval 32 lookup names_left (v 1) = None.
Proof. reflexivity. Qed.

Example checker_rejects_removed_variable_in_surviving_slot :
  eval 32 lookup names_left (coh parallel_context parallel_map [v 0; v 2; v 1; v 3; v 4]) = None.
Proof. reflexivity. Qed.

(* X, Y, f, g, h, p : f ≡ g, q : f ≡ g, s : p ≡ q, e : g ≡ h.
   The equality s is contracted first, even though e is declared later. *)
Local Definition map_equality := cell Eq 0 map_in_levels (v 2) (v 3).
Local Definition descending_context := G [star; star; map_in_levels; map_in_levels; map_in_levels;
  map_equality; map_equality; cell Eq 0 map_equality (v 5) (v 6);
  cell Eq 0 map_in_levels (v 3) (v 4)].
Local Definition descending_map := lower_ty (length descending_context) map_in_levels.
Local Definition descending_initial := State var (seq 0 (length descending_context)).

Example contraction_removes_higher_equality_first :
  option_map rest (try_step descending_context descending_initial) = Some [0; 3; 4; 5; 6; 7; 8].
Proof. reflexivity. Qed.

(* q and p become reflexivity on f. The substitutions for h and g both end at f. *)
Example contraction_composes_descending_steps :
  option_map (fun st => (rest st, map (kappa st) [2; 3; 4; 5])) (contract descending_context) =
  Some ([6; 7; 8], [refl_at 0 descending_map (v 6); refl_at 0 descending_map (v 6); v 6; v 6]).
Proof. reflexivity. Qed.

(* X, Y, Z, f,g : X → Z, b : f ≡ g, a : X ≡ Y. The equality b is
   dimension two and must precede the dimension-one equality a. *)
Local Definition mixed_map := maps [v 0] (v 2).
Local Definition mixed_dimensions := G [star; star; star; mixed_map; mixed_map;
  cell Eq 0 mixed_map (v 3) (v 4); cell Eq 0 star (v 0) (v 1)].
Local Definition mixed_initial := State var (seq 0 (length mixed_dimensions)).

Example checker_contracts_multimap_equality_before_object_equality :
  option_map rest (try_step mixed_dimensions mixed_initial) = Some [0; 3; 4; 5; 6].
Proof. reflexivity. Qed.

Example declarative_contraction_requires_multimap_equality_first out :
  step mixed_dimensions mixed_initial out -> ~ In 1 (rest out).
Proof.
  intros next. remember mixed_initial as start in next.
  destruct next as [st c y u g B l r present present_y declaration ends absent maximal earlier].
  subst st.
  specialize (maximal 1 (or_intror (or_introl eq_refl)) I).
  assert (chosen : c = 1).
  {
    change (In c [0; 1; 2; 3; 4; 5; 6]) in present.
    destruct present as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
      try discriminate declaration.
    - change (2 <= 1) in maximal. lia.
    - reflexivity.
  }
  subst c. cbn [rest]. unfold without.
  intros survives. apply filter_In in survives as [_ kept].
  now rewrite Nat.eqb_refl in kept.
Qed.

Definition contraction_domain_tests (_ : unit) : list test :=
  [T parallel_context at_map; T parallel_context at_equality;
   T descending_context (coh descending_context descending_map (vs 0 (length descending_context)));
   T mixed_dimensions (coh mixed_dimensions (lower_ty (length mixed_dimensions) mixed_map)
     (vs 0 (length mixed_dimensions)))].
