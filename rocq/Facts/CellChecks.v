(* The positive-dimensional search on pastings, and the finite boundary-order argument. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import BoundaryOrder CellSolver GeneratorChecks TreeChecks TreeEnumeration.

Theorem find_cell_sound_with_no_positive_cycles
    (no_cycle : forall D xs g Xs Z n z, NoDup xs -> pasting D xs ->
      Forall (fun G => piece D xs G Xs Z /\ degree D G = S n /\ stands D g 0 G) z ->
      Permutation (part D false z) (part D true z) -> z = [])
    D xs g Xs Z n a b z :
  NoDup xs -> pasting D xs -> find_cell D xs g Xs Z (S n) a b = Some z ->
  exactly_one (is_cell D xs g Xs Z (S n) a b) z.
Proof.
  intros distinct pasted accepted. eapply find_cell_sound_with_candidates; [| |exact accepted].
  - intros G. rewrite filter_In, andb_true_iff, Nat.eqb_eq, stands_b_reflect.
    split; intros [recognized checked]; split; [now apply gens_of_sound|exact checked|
      now apply gens_of_complete|exact checked].
  - exact (fun chain => no_cycle D xs g Xs Z n chain distinct pasted).
Qed.

Local Lemma face_in_part D s H z : In H (part D s z) <->
  exists G, In G z /\ In (s, H) (boundary D G).
Proof.
  unfold part. rewrite in_flat_map.
  split.
  - intros (G & occurs & selected).
    apply in_map_iff in selected as ([sign face] & <- & selected).
    apply filter_In in selected as [inside checked]. cbn [fst] in checked.
    apply (proj1 (eqb_true_iff sign s)) in checked. subst sign. now exists G.
  - intros (G & occurs & inside). exists G. split; [exact occurs|].
    apply in_map_iff. exists (s, H). split; [reflexivity|].
    apply filter_In. split; [exact inside|apply eqb_reflx].
Qed.

Local Lemma finite_minimal {A} (R : A -> A -> Prop)
    (decide : forall x y, R x y \/ ~ R x y)
    (irreflexive : forall x, ~ R x x)
    (transitive : forall x y z, R x y -> R y z -> R x z)
    xs : xs <> [] -> exists x, In x xs /\ forall y, In y xs -> ~ R y x.
Proof.
  induction xs as [|x xs IH]; [contradiction|].
  intros _. destruct xs as [|head tail].
  - exists x. split; [now left|]. intros y [<-|[]]. apply irreflexive.
  - destruct (IH ltac:(discriminate)) as (best & occurs & minimal).
    destruct (decide x best) as [before | not_before].
    + exists x. split; [now left|].
      intros y [<-|inside] smaller; [now apply (irreflexive x)|].
      apply (minimal y inside). now apply (transitive y x best).
    + exists best. split; [now right|].
      intros y [<-|inside]; [exact not_before | now apply minimal].
Qed.

Theorem zero_boundary_empty_under_order D (admissible : gcell -> Prop) (R : gcell -> gcell -> Prop)
    (decide : forall G H, R G H \/ ~ R G H)
    (irreflexive : forall G, ~ R G G)
    (transitive : forall F G H, R F G -> R G H -> R F H)
    (faces_ordered : forall G s H, admissible G -> In (s, H) (boundary D G) ->
      if s then R H G else R G H)
    (negative_face : forall G, admissible G -> exists H, In (true, H) (boundary D G))
    z : Forall admissible z -> Permutation (part D false z) (part D true z) -> z = [].
Proof.
  intros valid zero. destruct z as [|head tail]; [reflexivity|]. exfalso.
  destruct (finite_minimal R decide irreflexive transitive (head :: tail) ltac:(discriminate))
    as (G & inside & minimal).
  rewrite Forall_forall in valid.
  destruct (negative_face G (valid G inside)) as [H negative].
  assert (occurs : In H (part D true (head :: tail))).
  { apply face_in_part. now exists G. }
  symmetry in zero. apply (Permutation_in H zero) in occurs.
  apply face_in_part in occurs as (F & in_chain & positive).
  apply (minimal F in_chain). eapply transitive.
  - exact (faces_ordered F false H (valid F in_chain) positive).
  - exact (faces_ordered G true H (valid G inside) negative).
Qed.

Lemma positive_chain_zero_boundary D xs g Xs Z n z :
  NoDup xs -> pasting D xs ->
  Forall (fun G => piece D xs G Xs Z /\ degree D G = S n /\ stands D g 0 G) z ->
  Permutation (part D false z) (part D true z) -> z = [].
Proof.
  intros distinct pasted allowed zero.
  destruct (pasting_boundary_order D xs distinct pasted)
    as (R & decide & irrefl & trans & ordered & faces).
  eapply (zero_boundary_empty_under_order D _ R decide irrefl trans);
    [| |exact allowed|exact zero].
  - intros G s H [formed _] boundary. exact (ordered Xs Z G H s formed boundary).
  - intros G [formed [dimension _]]. apply (faces Xs Z G true formed).
    rewrite dimension. apply Nat.lt_0_succ.
Qed.

Theorem find_cell_sound D xs g Xs Z n a b z :
  NoDup xs -> pasting D xs -> find_cell D xs g Xs Z (S n) a b = Some z ->
  exactly_one (is_cell D xs g Xs Z (S n) a b) z.
Proof. apply (find_cell_sound_with_no_positive_cycles positive_chain_zero_boundary). Qed.
