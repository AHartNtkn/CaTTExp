(* Correctness of the boundary search on a list of admissible generators. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CheckerLists GeneratorChecks.

Local Definition gcell_eq_dec (G H : gcell) : {G = H} + {G <> H}.
Proof.
  destruct (eqg G H) eqn:compared.
  - left. now apply eqg_eq.
  - right. intros same. apply eqg_eq in same. congruence.
Defined.

Local Abbreviation count := (count_occ gcell_eq_dec).

Local Lemma minus_count a b x : count (minus a b) x = count a x - count b x.
Proof.
  revert a. induction b as [|G b IH]; intros a; cbn [minus count_occ].
  - lia.
  - destruct (remove1 G a) as [tail|] eqn:removed; rewrite IH.
    + apply remove1_sound in removed.
      pose proof (proj1 (Permutation_count_occ gcell_eq_dec _ _) removed x) as counted.
      cbn [count_occ] in counted. destruct (gcell_eq_dec G x); lia.
    + assert (absent : ~ In G a).
      { intros inside. destruct (remove1_complete G a inside) as [tail found]. congruence. }
      destruct (gcell_eq_dec G x) as [->|different]; [|lia].
      apply (count_occ_not_In gcell_eq_dec) in absent. lia.
Qed.

Local Definition balances (D : look) (a b z : list gcell) : Prop :=
  Permutation (part D false z ++ a) (part D true z ++ b).

Local Lemma balances_reduce D a b z :
  balances D a b z <-> balances D (minus a b) (minus b a) z.
Proof.
  unfold balances. rewrite !(Permutation_count_occ gcell_eq_dec).
  split; intros H x; specialize (H x); rewrite !count_occ_app in *;
    rewrite !minus_count in *; lia.
Qed.

Local Lemma part_cons D s G z : part D s (G :: z) = part D s [G] ++ part D s z.
Proof. unfold part. cbn [flat_map]. now rewrite app_nil_r. Qed.

Local Lemma balances_take D a b G tail :
  balances D (minus a b ++ part D false [G]) (minus b a ++ part D true [G]) tail <->
  balances D a b (G :: tail).
Proof.
  rewrite (balances_reduce D a b (G :: tail)).
  unfold balances. rewrite (part_cons D false G tail), (part_cons D true G tail), !(Permutation_count_occ gcell_eq_dec).
  split; intros H x; specialize (H x); rewrite !count_occ_app in *; lia.
Qed.

Local Lemma in_minus_not_in_other a b x :
  In x (minus a b) -> ~ In x (minus b a).
Proof. rewrite !(count_occ_In gcell_eq_dec), !minus_count. lia. Qed.

Local Lemma missing_left D a b z x :
  balances D a b z -> In x (minus a b) -> In x (part D true z).
Proof.
  intros balanced missing.
  apply balances_reduce in balanced.
  assert (occurs : In x (part D false z ++ minus a b)) by (apply in_or_app; now right).
  apply (Permutation_in x balanced), in_app_or in occurs.
  destruct occurs as [occurs | impossible]; [exact occurs |].
  now apply (in_minus_not_in_other a b x missing) in impossible.
Qed.

Local Lemma missing_right D a b z x :
  balances D a b z -> In x (minus b a) -> In x (part D false z).
Proof.
  intros balanced missing.
  apply balances_reduce in balanced.
  assert (occurs : In x (part D true z ++ minus b a)) by (apply in_or_app; now right).
  unfold balances in balanced. symmetry in balanced. apply (Permutation_in x balanced), in_app_or in occurs.
  destruct occurs as [occurs | impossible]; [exact occurs |].
  now apply (in_minus_not_in_other b a x missing) in impossible.
Qed.

Local Lemma part_member D s z x :
  In x (part D s z) -> exists G, In G z /\ In x (part D s [G]).
Proof.
  unfold part. intros H. apply in_flat_map in H as (G & inside & boundary).
  exists G. cbn [flat_map]. now rewrite app_nil_r.
Qed.

Local Lemma balances_perm D a b z z' :
  Permutation z z' -> balances D a b z -> balances D a b z'.
Proof. unfold balances, part. now intros ->. Qed.

Local Definition consistent (zs : list (list gcell)) : Prop :=
  forall u v, In u zs -> In v zs -> Permutation u v.

Local Lemma all_same_consistent zs z : all_same zs = Some z -> In z zs /\ consistent zs.
Proof.
  destruct zs as [|head tail]; cbn [all_same]; [discriminate|].
  destruct (forallb (perm head) tail) eqn:checked; [|discriminate].
  injection 1 as <-.
  rewrite forallb_forall in checked.
  assert (same : forall v, In v (head :: tail) -> Permutation head v).
  { intros v [<-|inside]; [reflexivity|now apply perm_sound, checked]. }
  split; [now left|].
  intros u v in_u in_v. transitivity head; [symmetry|]; now apply same.
Qed.

Local Lemma sentinel_inconsistent z : ~ consistent [z; GE 0 :: z].
Proof.
  intros same.
  assert (H : Permutation z (GE 0 :: z)) by (apply same; cbn [In]; auto).
  apply Permutation_length in H. cbn in H. lia.
Qed.

Local Lemma branch_consistent {A} (f : A -> list (list gcell)) xs x :
  In x xs -> consistent (flat_map f xs) -> consistent (f x).
Proof.
  intros inside same u v in_u in_v. apply same;
    apply in_flat_map; exists x; auto.
Qed.

Section Search.
Context (D : look) (Gs : list gcell).
Local Abbreviation eligible := (fun G => In G Gs).
Local Abbreviation choices := (map (fun G => (G, part D true [G], part D false [G])) Gs).

(* The two recursive branches use the same search with opposite signs. *)
Local Definition branches fuel a b acc x (sign : bool) :=
  flat_map (fun '(G, s, t) =>
    match remove1 x (if sign then s else t) with
    | Some _ => solve fuel choices (a ++ t) (b ++ s) (G :: acc)
    | None => []
    end) choices.

Local Lemma branch_hit fuel a b acc x sign out :
  consistent (branches fuel a b acc x sign) ->
  In out (branches fuel a b acc x sign) ->
  exists G, In G Gs /\
    consistent (solve fuel choices (a ++ part D false [G]) (b ++ part D true [G]) (G :: acc)) /\
    In out (solve fuel choices (a ++ part D false [G]) (b ++ part D true [G]) (G :: acc)).
Proof.
  unfold branches. intros same inside.
  apply in_flat_map in inside as (p & listed & accepted).
  pose proof (branch_consistent _ _ _ listed same) as same_branch.
  apply in_map_iff in listed as (G & <- & occurs).
  destruct (remove1 x (if sign then part D true [G] else part D false [G])); [|contradiction].
  now exists G.
Qed.

Local Lemma branch_inclusion fuel a b acc x sign G :
  In G Gs -> In x (part D sign [G]) ->
  incl (solve fuel choices (a ++ part D false [G]) (b ++ part D true [G]) (G :: acc))
       (branches fuel a b acc x sign).
Proof.
  intros listed boundary out inside. unfold branches. apply in_flat_map.
  exists (G, part D true [G], part D false [G]).
  split; [apply in_map_iff; now exists G|].
  replace (if sign then part D true [G] else part D false [G]) with (part D sign [G])
    by (destruct sign; reflexivity).
  destruct (remove1_complete x _ boundary) as [tail removed].
  now rewrite removed.
Qed.

Local Lemma solve_sound fuel a b acc out :
  consistent (solve fuel choices a b acc) ->
  In out (solve fuel choices a b acc) ->
  exists z, Permutation out (z ++ acc) /\ Forall eligible z /\ balances D a b z.
Proof.
  revert a b acc out.
  induction fuel as [|fuel IH]; intros a b acc out same inside; cbn [solve] in same, inside.
  all: destruct (minus a b) as [|x aa] eqn:left;
    [destruct (minus b a) as [|y bb] eqn:right|].
  all: try solve [exfalso; exact (sentinel_inconsistent acc same)].
  all: try solve [
    destruct inside as [<- | []]; exists []; split; [reflexivity|];
    split; [constructor|]; apply balances_reduce; rewrite left, right; unfold balances; reflexivity].
  1: pose proof (branch_hit fuel (minus a b) (minus b a) acc y false out
       ltac:(rewrite left, right; exact same) ltac:(rewrite left, right; exact inside)) as hit.
  2: pose proof (branch_hit fuel (minus a b) (minus b a) acc x true out
       ltac:(rewrite left; exact same) ltac:(rewrite left; exact inside)) as hit.
  all: destruct hit as (G & listed & same_branch & in_branch).
  all: destruct (IH _ _ _ _ same_branch in_branch) as (tail & permuted & allowed & balanced).
  all: exists (G :: tail); split.
  all: try solve [transitivity (tail ++ G :: acc); [exact permuted | symmetry; apply Permutation_middle]].
  all: split; [now constructor | now apply balances_take].
Qed.

Local Definition searches_completely fuel :=
  forall a b acc z, consistent (solve fuel choices a b acc) ->
    Forall eligible z -> balances D a b z ->
    exists out, In out (solve fuel choices a b acc) /\ Permutation out (z ++ acc).

Local Lemma complete_branch fuel a b acc x sign z :
  searches_completely fuel ->
  consistent (branches fuel (minus a b) (minus b a) acc x sign) ->
  Forall eligible z -> balances D a b z -> In x (part D sign z) ->
  exists out, In out (branches fuel (minus a b) (minus b a) acc x sign) /\
    Permutation out (z ++ acc).
Proof.
  intros IH same allowed balanced missing.
  apply part_member in missing as (G & inside & boundary).
  assert (listed : In G Gs) by (rewrite Forall_forall in allowed; now apply allowed).
  destruct (remove1_complete G z inside) as [tail removed].
  apply remove1_sound in removed.
  assert (tail_allowed : Forall eligible tail).
  { rewrite removed in allowed. now inversion allowed. }
  assert (tail_balanced : balances D (minus a b ++ part D false [G]) (minus b a ++ part D true [G]) tail).
  { apply balances_take. eapply balances_perm; eassumption. }
  pose proof (branch_inclusion fuel (minus a b) (minus b a) acc x sign G listed boundary) as into.
  assert (same_branch : consistent (solve fuel choices (minus a b ++ part D false [G])
    (minus b a ++ part D true [G]) (G :: acc))).
  { intros u v in_u in_v. apply same; now apply into. }
  destruct (IH _ _ _ _ same_branch tail_allowed tail_balanced) as [out [found permuted]].
  exists out. split; [now apply into|].
  transitivity (tail ++ G :: acc); [exact permuted|].
  transitivity ((G :: tail) ++ acc); [symmetry; apply Permutation_middle|].
  apply Permutation_app_tail. now symmetry.
Qed.

Local Lemma solve_complete fuel
    (no_cycle : forall z, Forall eligible z -> Permutation (part D false z) (part D true z) -> z = []) :
  searches_completely fuel.
Proof.
  induction fuel as [|fuel IH]; unfold searches_completely;
    intros a b acc z same allowed balanced; cbn [solve] in same |- *.
  all: destruct (minus a b) as [|x aa] eqn:left;
    [destruct (minus b a) as [|y bb] eqn:right|].
  all: try solve [exfalso; exact (sentinel_inconsistent acc same)].
  all: try solve [
    assert (z = []) as -> by (apply no_cycle; [exact allowed|];
      apply balances_reduce in balanced; rewrite left, right in balanced;
      unfold balances in balanced; now rewrite !app_nil_r in balanced);
    exists acc; split; [now left|reflexivity]].
  - pose proof (complete_branch fuel a b acc y false z IH
      ltac:(rewrite left, right; exact same) allowed balanced) as complete.
    destruct complete as (out & found & permuted).
    + eapply missing_right; [exact balanced|]. rewrite right. now left.
    + exists out. rewrite left, right in found. auto.
  - pose proof (complete_branch fuel a b acc x true z IH
      ltac:(rewrite left; exact same) allowed balanced) as complete.
    destruct complete as (out & found & permuted).
    + eapply missing_left; [exact balanced|]. rewrite left. now left.
    + exists out. rewrite left in found. auto.
Qed.
End Search.

(* The result covers every chain with the required boundary, independent of its
   length. If the search ran out of fuel on a possible path, its two sentinels
   would have made [all_same] reject. *)
Theorem find_cell_sound_with_candidates D xs g Xs Z n a b z
    (enumerated : forall G,
      In G (filter (fun H => (degree D H =? n) && stands_b D g 0 H) (gens_of D xs Z Xs)) <->
      piece D xs G Xs Z /\ degree D G = n /\ stands D g 0 G)
    (no_cycle : forall chain,
      Forall (fun G => piece D xs G Xs Z /\ degree D G = n /\ stands D g 0 G) chain ->
      Permutation (part D false chain) (part D true chain) -> chain = []) :
  find_cell D xs g Xs Z n a b = Some z -> exactly_one (is_cell D xs g Xs Z n a b) z.
Proof.
  unfold find_cell.
  destruct (mem Z xs && forallb (fun X => mem X xs) Xs) eqn:present; [|discriminate].
  apply andb_true_iff in present as [target inputs].
  apply mem_true_iff in target. rewrite forallb_forall in inputs.
  assert (input_names : Forall (fun X => In X xs) Xs).
  { apply Forall_forall. intros X inside. now apply mem_true_iff, inputs. }
  set (Gs := filter (fun G => (degree D G =? n) && stands_b D g 0 G) (gens_of D xs Z Xs)).
  intros accepted. apply all_same_consistent in accepted as [found same].
  destruct (solve_sound D Gs _ a b [] z same found) as (chain & permuted & allowed & balanced).
  rewrite app_nil_r in permuted.
  split.
  - repeat split; try assumption.
    + rewrite permuted. eapply Forall_impl; [|exact allowed].
      intros G occurs. now apply enumerated.
    + eapply balances_perm; [symmetry; exact permuted | exact balanced].
  - intros chain' (_ & _ & admissible & balanced').
    assert (listed : Forall (fun G => In G Gs) chain').
    { eapply Forall_impl; [|exact admissible]. intros G valid. now apply enumerated. }
    assert (no_cycle_listed : forall chain'', Forall (fun G => In G Gs) chain'' ->
      Permutation (part D false chain'') (part D true chain'') -> chain'' = []).
    { intros chain'' generators closed. apply no_cycle; [|exact closed].
      eapply Forall_impl; [|exact generators]. intros G occurs. now apply enumerated. }
    destruct (solve_complete D Gs _ no_cycle_listed a b [] chain' same listed balanced') as
      (out & found' & permuted').
    rewrite app_nil_r in permuted'. transitivity out; [now apply same | exact permuted'].
Qed.
