(* A duplicate-free planar tree forces the choices made by the pasting checker. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import Equality CheckerLists PastingOrder TreeEnumeration.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.

(* A label extends a base type if it adds cell layers above that type. *)
Inductive pasting_type_extends (A : ty) : ty -> Prop :=
| pasting_type_extends_refl : pasting_type_extends A A
| pasting_type_extends_cell B k g t u : pasting_type_extends A B -> pasting_type_extends A (cell k g B t u).

Local Lemma extends_level A B : pasting_type_extends A B -> levels A <= levels B.
Proof. induction 1; cbn [levels]; lia. Qed.

Local Lemma extends_unique A B C : pasting_type_extends A C -> pasting_type_extends B C -> levels A = levels B -> A = B.
Proof.
  intros left. revert B. induction left as [|C k g t u left IH]; intros B right same.
  - inversion right as [|? ? ? ? ? under]; subst; [reflexivity|].
    apply extends_level in under. cbn [levels] in same. lia.
  - inversion right as [|? ? ? ? ? under]; subst.
    + apply extends_level in left. cbn [levels] in same. lia.
    + now apply IH.
Qed.

Local Lemma globular_extends D g :
  (forall A P, globular D g A P -> forall c, In c (globe_vars P) -> pasting_type_extends A (D c)) /\
  (forall A x Ps, globulars D g A x Ps -> D x = A ->
    forall c, In c (globe_vars (Glob x Ps)) -> pasting_type_extends A (D c)).
Proof.
  assert (weaken : forall A B C, pasting_type_extends A B -> pasting_type_extends B C -> pasting_type_extends A C)
    by (intros A B C below upper; induction upper; auto using pasting_type_extends).
  apply (local_globular_mutind D g).
  - intros A x Ps type _ IH. now apply IH.
  - intros A x type c [<-|[]]. rewrite type. constructor.
  - intros A x P y Ps nested inner target tail later source c inside.
    apply local_faces_cons in inside as [->|[inside|inside]].
    + rewrite source. constructor.
    + eapply weaken; [|exact (inner c inside)]. repeat constructor.
    + now apply later.
Qed.

Local Lemma local_ancestor D g A names B C :
  local_faces D g A names -> levels A <= levels B -> pasting_type_extends B C ->
  forall c, In c names -> D c = C -> exists z, In z names /\ D z = B.
Proof.
  intros faces bound upper. induction upper as [|C k h t u upper IH]; intros c inside type.
  - now exists c.
  - destruct (faces c inside) as [base|(E & a & b & cell_type & source & _ & inside_a & _)].
    + rewrite base in type. apply extends_level in upper. subst A.
      cbn [levels] in bound. lia.
    + rewrite cell_type in type. injection type as _ _ -> _ _. now apply (IH a).
Qed.

Local Lemma local_extended_faces D g A names h x y c :
  local_faces D g A names -> In c names ->
  pasting_type_extends (cell To h A (var x) (var y)) (D c) -> In x names /\ In y names.
Proof.
  intros faces inside upper.
  destruct (local_ancestor D g A names (cell To h A (var x) (var y)) (D c) faces ltac:(cbn [levels]; lia) upper _ inside eq_refl)
    as (z & member & type).
  destruct (faces z member) as [base|(B & a & b & cell_type & _ & _ & source & target & _)].
  - rewrite base in type. pose proof (f_equal levels type) as impossible. cbn [levels] in impossible. lia.
  - rewrite cell_type in type. now injection type as _ _ <- <-.
Qed.

Local Lemma globe_vars_more x P y Ps :
  globe_vars (Glob x ((P,y) :: Ps)) = x :: globe_vars P ++ globe_vars (Glob y Ps).
Proof. reflexivity. Qed.

Local Lemma equal_list_single {A : Type} (l : list A) x :
  NoDup l -> (forall y, In y l <-> y = x) -> l = [x].
Proof.
  intros distinct spec. destruct l as [|y l].
  - exfalso. exact (proj2 (spec x) eq_refl).
  - assert (y = x) by (apply spec; now left). subst y. f_equal.
    destruct l as [|y l]; [reflexivity|].
    assert (y = x) by (apply spec; now right; left). subst y.
    apply NoDup_cons_iff in distinct as [absent _]. exfalso. apply absent. now left.
Qed.

Local Lemma empty_list_spec {A : Type} (l : list A) :
  (forall x, ~ In x l) -> l = [].
Proof. destruct l as [|x l]; [reflexivity|]. intro none. exfalso. now apply (none x); left. Qed.

Section Check.
Context (D : look) (xs : list nat).
Local Abbreviation decls := (map (fun x => (x,D x)) xs).
Hypothesis distinct : NoDup xs.

Local Lemma typed_spec A x : In x (typed decls A) <-> In x xs /\ D x = A.
Proof.
  unfold typed. rewrite in_map_iff. split.
  - intros ([c B] & <- & selected). apply filter_In in selected as [declared equal].
    apply in_map_iff in declared as (y & [= -> <-] & inside). cbn [snd] in equal.
    now rewrite eqty_eq in equal.
  - intros [inside type]. exists (x, D x). split; [reflexivity|].
    apply filter_In. split; [apply in_map_iff; now exists x|apply eqty_eq; exact type].
Qed.

Local Lemma typed_distinct A : NoDup (typed decls A).
Proof.
  assert (shape : forall ys, typed (map (fun x => (x,D x)) ys) A =
    filter (fun x => eqty (D x) A) ys).
  { induction ys as [|x ys IH]; [reflexivity|].
    unfold typed in *. cbn [map filter snd]. destruct (eqty (D x) A); cbn [map fst]; now rewrite IH. }
  rewrite shape. now apply NoDup_filter.
Qed.

Local Definition targets g A :=
  flat_map (fun p => match snd p with
    | cell To h B _ (var y) => if (h =? g) && eqty B A then [y] else []
    | _ => [] end) decls.

Local Definition outgoing g A x :=
  flat_map (fun p => match snd p with
    | cell To h B (var z) (var y) => if (h =? g) && eqty B A && (z =? x) then [y] else []
    | _ => [] end) decls.

Local Lemma targets_spec g A y :
  In y (targets g A) <->
  exists c t, In c xs /\ D c = cell To g A t (var y).
Proof.
  unfold targets. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map.
  rewrite in_flat_map. split.
  - intros (c & inside & hit). cbn [snd] in hit.
    destruct (D c) as [| |k h B t u] eqn:type; try contradiction.
    destruct k; try contradiction.
    destruct u; try contradiction.
    destruct ((h =? g) && eqty B A) eqn:matches; try contradiction.
    apply andb_true_iff in matches as [gap base]. apply Nat.eqb_eq in gap.
    apply eqty_eq in base. destruct hit as [<-|[]]. subst.
    now exists c, t.
  - intros (c & t & inside & type). exists c. split; [exact inside|].
    cbn [snd]. rewrite type, Nat.eqb_refl, (proj2 (eqty_eq A A) eq_refl). now left.
Qed.

Local Lemma outgoing_spec g A x y :
  In y (outgoing g A x) <->
  exists c, In c xs /\ D c = cell To g A (var x) (var y).
Proof.
  unfold outgoing. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map.
  rewrite in_flat_map. split.
  - intros (c & inside & hit). cbn [snd] in hit.
    destruct (D c) as [| |k h B t u] eqn:type; try contradiction.
    destruct k; try contradiction.
    destruct t; try contradiction.
    destruct u; try contradiction.
    destruct ((h =? g) && eqty B A && (_ =? x)) eqn:matches; try contradiction.
    apply andb_true_iff in matches as [matches source].
    apply andb_true_iff in matches as [gap base]. apply Nat.eqb_eq in gap, source.
    apply eqty_eq in base. destruct hit as [<-|[]]. subst.
    now exists c.
  - intros (c & inside & type). exists c. split; [exact inside|].
    cbn [snd]. rewrite type, !Nat.eqb_refl, (proj2 (eqty_eq A A) eq_refl). now left.
Qed.

(* Starting a subglobe requires all declarations above its base. Traversing its
   remaining points only requires those whose source is still present. *)
Local Definition globe_scope A P :=
  forall c, In c xs -> pasting_type_extends A (D c) -> In c (globe_vars P).

Local Definition along_scope g A P :=
  forall c s t, In c xs -> pasting_type_extends (cell To g A (var s) (var t)) (D c) ->
    In s (globe_vars P) -> In c (globe_vars P).

Local Lemma globe_scope_along g A P : globe_scope A P -> along_scope g A P.
Proof.
  intros inside c s t declared upper _. apply inside; [exact declared|].
  induction upper; constructor; assumption || constructor.
Qed.

Local Lemma globe_restrict g A x P y Ps :
  D x = A ->
  globular D g (cell To g A (var x) (var y)) P ->
  globular D g A (Glob y Ps) ->
  NoDup (globe_vars (Glob x ((P,y) :: Ps))) ->
  along_scope g A (Glob x ((P,y) :: Ps)) ->
  globe_scope (cell To g A (var x) (var y)) P /\ along_scope g A (Glob y Ps).
Proof.
  intros source typed tail unique closed.
  pose proof (globular_local_faces _ _ _ _ tail) as faces.
  apply NoDup_cons_iff in unique as [fresh disjoint].
  split.
  - intros c inside upper.
    specialize (closed c x y inside upper (or_introl eq_refl)).
    apply local_faces_cons in closed as [->|[member|other]]; [|exact member|].
    + rewrite source in upper. apply extends_level in upper. cbn [levels] in upper. lia.
    + destruct (local_extended_faces _ _ _ _ _ _ _ _ faces other upper) as [bad _].
      exfalso. apply fresh, in_or_app. now right.
  - intros c s t inside upper present.
    assert (earlier : In s (globe_vars (Glob x ((P,y) :: Ps)))) by
      (apply local_faces_cons; now right; right).
    specialize (closed c s t inside upper earlier).
    apply local_faces_cons in closed as [->|[member|other]]; [| |exact other].
    + rewrite source in upper. apply extends_level in upper. cbn [levels] in upper. lia.
    + pose proof (proj1 (globular_extends D g) _ _ typed c member) as own.
      pose proof (extends_unique _ _ _ upper own eq_refl) as [= -> ->].
      exfalso. apply fresh, in_or_app. now right.
Qed.

Local Lemma globe_initial_not_target g A x Ps c t :
  globular D g A (Glob x Ps) -> NoDup (globe_vars (Glob x Ps)) ->
  In c (globe_vars (Glob x Ps)) -> D c = cell To g A t (var x) -> False.
Proof.
  intros typed unique inside type.
  destruct Ps as [|[P y] Ps]; inversion typed as [B z Qs source tail]; subst B z Qs.
  - destruct inside as [<-|[]]. rewrite source in type.
    pose proof (f_equal levels type) as impossible. cbn [levels] in impossible. lia.
  - inversion tail as [|B z Q w Qs nested target remaining]; subst B z Q w Qs.
    apply NoDup_cons_iff in unique as [fresh disjoint].
    apply local_faces_cons in inside as [->|[member|other]].
    + rewrite source in type.
      pose proof (f_equal levels type) as impossible. cbn [levels] in impossible. lia.
    + pose proof (proj1 (globular_extends D g) _ _ nested c member) as own.
      rewrite type in own. pose proof (extends_unique _ _ _ (pasting_type_extends_refl _) own eq_refl) as [= _ <-].
      apply fresh, in_or_app. right. now left.
    + pose proof (globular_local_faces _ _ _ _ (pss D g A y Ps target remaining)) as faces.
      destruct (faces c other) as [base|(B & a & b & cell_type & _ & _ & _ & to & _)].
      * rewrite base in type. pose proof (f_equal levels type) as impossible. cbn [levels] in impossible. lia.
      * rewrite cell_type in type. injection type as _ _ <-.
        apply fresh, in_or_app. now right.
Qed.

Local Lemma globe_other_is_target g A x Ps z :
  globulars D g A x Ps -> In z (globe_vars (Glob x Ps)) -> D z = A ->
  z <> x -> exists c t, In c (globe_vars (Glob x Ps)) /\ D c = cell To g A t (var z).
Proof.
  induction 1 as [A x|A x P y Ps nested target tail IH]; intros inside type different.
  - destruct inside as [<-|[]]. contradiction.
  - apply local_faces_cons in inside as [->|[member|other]]; [contradiction| |].
    + pose proof (proj1 (globular_extends D g) _ _ nested z member) as own.
      rewrite type in own. apply extends_level in own. cbn [levels] in own. lia.
    + destruct (Nat.eq_dec z y) as [->|not_target].
      * inversion nested as [B c Qs cell_type _]; subst B P.
        exists c, (var x). split; [apply local_faces_cons; now right; left; left|exact cell_type].
      * destruct (IH other type not_target) as (c & t & present & cell_type).
        exists c, t. split; [apply local_faces_cons; now right; right|exact cell_type].
Qed.

Local Lemma globe_roots g A x Ps :
  globular D g A (Glob x Ps) -> NoDup (globe_vars (Glob x Ps)) ->
  incl (globe_vars (Glob x Ps)) xs -> globe_scope A (Glob x Ps) ->
  filter (fun z => negb (mem z (targets g A))) (typed decls A) = [x].
Proof.
  intros typed unique included closed.
  inversion typed as [B z Qs source tail]; subst B z Qs.
  apply equal_list_single; [apply NoDup_filter, typed_distinct|].
  intro z. rewrite filter_In, typed_spec, negb_true_iff.
  assert (not_mem : mem z (targets g A) = false <-> ~ In z (targets g A)).
  { rewrite <- mem_true_iff. destruct (mem z (targets g A)); intuition discriminate. }
  rewrite not_mem, targets_spec. split.
  - intros [[inside type] absent]. destruct (Nat.eq_dec z x) as [->|different]; [reflexivity|].
    exfalso. apply absent.
    assert (member : In z (globe_vars (Glob x Ps))) by (apply closed; [exact inside|rewrite type; constructor]).
    destruct (globe_other_is_target _ _ _ _ _ tail member type different) as (c & t & belongs & cell_type).
    exists c, t. split; [now apply included|exact cell_type].
  - intros ->. repeat split; try assumption; [apply included; now left|].
    intros (c & t & inside & type).
    assert (member : In c (globe_vars (Glob x Ps))) by (apply closed; [exact inside|rewrite type; repeat constructor]).
    exact (globe_initial_not_target _ _ _ _ _ _ typed unique member type).
Qed.

Local Lemma outgoing_empty g A x :
  D x = A -> along_scope g A (Glob x []) -> outgoing g A x = [].
Proof.
  intros type closed. apply empty_list_spec. intros y hit.
  apply outgoing_spec in hit as (c & inside & cell_type).
  assert (member : In c (globe_vars (Glob x []))) by
    (apply (closed c x y); [exact inside|rewrite cell_type; constructor|now left]).
  destruct member as [<-|[]]. rewrite type in cell_type.
  pose proof (f_equal levels cell_type) as impossible. cbn [levels] in impossible. lia.
Qed.

Local Lemma outgoing_first g A x P y Ps :
  D x = A -> globular D g (cell To g A (var x) (var y)) P ->
  globular D g A (Glob y Ps) ->
  NoDup (globe_vars (Glob x ((P,y) :: Ps))) ->
  incl (globe_vars (Glob x ((P,y) :: Ps))) xs ->
  along_scope g A (Glob x ((P,y) :: Ps)) ->
  exists rest, outgoing g A x = y :: rest.
Proof.
  intros source nested tail unique included closed.
  assert (all_hits : forall z, In z (outgoing g A x) <-> z = y).
  { intro z. rewrite outgoing_spec. split.
    - intros (c & inside & type).
      assert (member : In c (globe_vars (Glob x ((P,y) :: Ps)))) by
        (apply (closed c x z); [exact inside|rewrite type; constructor|now left]).
      apply NoDup_cons_iff in unique as [fresh disjoint].
      apply local_faces_cons in member as [->|[member|other]].
      + rewrite source in type. pose proof (f_equal levels type) as impossible. cbn [levels] in impossible. lia.
      + pose proof (proj1 (globular_extends D g) _ _ nested c member) as own.
        rewrite type in own. now pose proof (extends_unique _ _ _ (pasting_type_extends_refl _) own eq_refl) as [= <-].
      + apply (local_extended_faces _ _ _ _ g x z c (globular_local_faces _ _ _ _ tail)) in other
          as [bad _]; [|rewrite type; constructor].
        exfalso. apply fresh, in_or_app. now right.
    - intros ->. inversion nested as [B c Qs type _]; subst B P. exists c. split; [|exact type].
      apply included, local_faces_cons. now right; left; left. }
  destruct (outgoing g A x) as [|z zs].
  - exfalso. exact (proj2 (all_hits y) eq_refl).
  - assert (z = y) by (apply all_hits; now left). subst z. now exists zs.
Qed.

Local Lemma globe_along_complete next g A x Ps size :
  (forall B P, globular D g B P -> NoDup (globe_vars P) -> incl (globe_vars P) xs ->
    globe_scope B P -> length (globe_vars P) < size -> next B = Some (globe_vars P)) ->
  globulars D g A x Ps -> D x = A -> NoDup (globe_vars (Glob x Ps)) ->
  incl (globe_vars (Glob x Ps)) xs -> along_scope g A (Glob x Ps) ->
  length (globe_vars (Glob x Ps)) <= size ->
  forall m acc, length (globe_vars (Glob x Ps)) < m ->
    glob_along decls next g A (typed decls A) m x acc = Some (acc ++ globe_vars (Glob x Ps)).
Proof.
  intros complete shape. induction shape as [A x|A x P y Ps nested target tail IH];
    intros source unique included closed size_bound m acc fuel; destruct m as [|m]; [lia| |lia|].
  - cbn [glob_along]. fold (outgoing g A x). now rewrite (outgoing_empty _ _ _ source closed).
  - pose proof (pss D g A y Ps target tail) as last.
    destruct (outgoing_first _ _ _ _ _ _ source nested last unique included closed) as (rest & hits).
    destruct (globe_restrict _ _ _ _ _ _ source nested last unique closed) as [child_scope tail_scope].
    assert (incl_inner : incl (globe_vars P) xs).
    { intros c present. apply included, local_faces_cons. now right; left. }
    assert (incl_tail : incl (globe_vars (Glob y Ps)) xs).
    { intros c present. apply included, local_faces_cons. now right; right. }
    apply NoDup_cons_iff in unique as [_ unique].
    assert (unique_child : NoDup (globe_vars P)) by (eapply NoDup_app_remove_r; exact unique).
    apply NoDup_app_remove_l in unique.
    rewrite globe_vars_more, length_cons, length_app in size_bound, fuel.
    pose proof (complete _ _ nested unique_child incl_inner child_scope ltac:(lia)) as parsed.
    assert (y_typed : mem y (typed decls A) = true).
    { apply mem_true_iff, typed_spec. split; [apply incl_tail; now left|exact target]. }
    cbn [glob_along]. fold (outgoing g A x). rewrite hits, y_typed, parsed.
    rewrite (IH target unique incl_tail tail_scope ltac:(lia) m (acc ++ x :: globe_vars P) ltac:(lia)).
    rewrite <- app_assoc. reflexivity.
Qed.

Local Lemma globe_complete g A P n :
  globular D g A P -> NoDup (globe_vars P) -> incl (globe_vars P) xs ->
  globe_scope A P -> length (globe_vars P) < n -> glob decls n g A [] = Some (globe_vars P).
Proof.
  revert A P. induction n as [|n IH]; intros A [x Ps] well_typed unique included closed fuel; [lia|].
  inversion well_typed as [B z Qs source tail]; subst B z Qs.
  cbn [glob]. fold (targets g A).
  assert (unfiltered : forall l : list nat, filter (fun _ => true) l = l)
    by (induction l; cbn [filter]; [reflexivity|now rewrite IHl]).
  change (fun z => negb (mem z [])) with (fun _ : nat => true). rewrite unfiltered.
  rewrite (globe_roots _ _ _ _ well_typed unique included closed).
  refine (globe_along_complete _ g A x Ps n _ tail source unique included _ _ _ [] _).
  - exact IH.
  - now apply globe_scope_along.
  - lia.
  - rewrite length_map. apply Nat.lt_succ_r. now apply NoDup_incl_length.
Qed.

End Check.

(* Include edges as well as vertices so every object determines a unique node. *)
Local Fixpoint tree_nodes (T : tree) : list tree :=
  T :: match T with Edge _ => [] | Vertex _ _ _ Ts => flat_map tree_nodes Ts end.

Local Lemma tree_nodes_split T : tree_nodes T = T :: tl (tree_nodes T).
Proof. now destruct T. Qed.

Local Lemma vertices_are_nodes T : incl (tree_vertices T) (tree_nodes T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - intros V [].
  - intros V inside. destruct inside as [<-|inside]; [now left|].
    apply in_flat_map in inside as (T & child & vertex).
    right. apply in_flat_map. exists T. split; [exact child|].
    apply Forall_forall with (x := T) in IH; auto.
Qed.

Local Lemma node_roots_permutation T :
  exists other, Permutation (tree_vars T) (map root (tree_nodes T) ++ other).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - exists []. reflexivity.
  - assert (group : exists other, Permutation (flat_map tree_vars Ts)
      (map root (flat_map tree_nodes Ts) ++ other)).
    { induction IH as [|T Ts (other & first) _ (rest & later)]; [exists []; reflexivity|].
      exists (other ++ rest). cbn [flat_map]. rewrite map_app.
      etransitivity; [apply Permutation_app; eassumption|].
      rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_swap_app. }
    destruct group as (other & grouped). exists (globe_vars P ++ other).
    cbn [tree_vars tree_nodes map app root]. apply perm_skip.
    etransitivity; [apply Permutation_app_head; exact grouped|apply Permutation_app_swap_app].
Qed.

Local Lemma same_node_root T U V :
  NoDup (tree_vars T) -> In U (tree_nodes T) -> In V (tree_nodes T) -> root U = root V -> U = V.
Proof.
  intros distinct. destruct (node_roots_permutation T) as (other & grouped).
  apply Permutation_NoDup in grouped; [|exact distinct]. apply NoDup_app_remove_r in grouped.
  revert grouped. generalize (tree_nodes T) as Ts.
  induction Ts as [|S Ts IH]; intros grouped in_U in_V same; [contradiction|].
  apply NoDup_cons_iff in grouped as [fresh tail].
  destruct in_U as [<-|in_U], in_V as [<-|in_V]; [reflexivity| | |now apply IH].
  - exfalso. apply fresh. rewrite same. now apply in_map.
  - exfalso. apply fresh. rewrite <- same. now apply in_map.
Qed.

Local Lemma root_base D T U c Zs :
  planar D T -> NoDup (tree_vars T) -> In U (tree_nodes T) -> In c (tree_vars T) ->
  base_of (view (D c)) = Some (Zs, var (root U)) -> In c (vertex_variables U).
Proof.
  intros typed distinct subtree inside base.
  destruct (planar_declaration_site D T c typed inside)
    as [object|(P & g & Y & Ts & vertex & globe & member & _)].
  - rewrite object in base. discriminate.
  - pose proof (proj1 (globe_bases D g) _ _ globe c member) as same.
    rewrite base in same. cbn [view base_of] in same. injection same as _ name.
    assert (U = Vertex P g Y Ts) as ->.
    { apply (same_node_root T); try assumption; now apply vertices_are_nodes. }
    exact member.
Qed.

Local Lemma object_at_node D T c :
  planar D T -> In c (tree_vars T) -> D c = star -> In c (map root (tree_nodes T)).
Proof.
  revert c. induction T as [X|P g Y Ts IH] using nested_tree_ind; intros c typed member type.
  - destruct member as [<-|[]]. now left.
  - destruct member as [<-|member]; [now left|].
    inversion typed as [|? ? ? ? _ _ globe children]; subst.
    apply in_app_or in member as [local|in_child].
    + pose proof (proj1 (globe_bases D g) _ _ globe c local) as base. rewrite type in base. discriminate.
    + right. apply in_flat_map in in_child as (T & child & member).
      apply Forall_forall with (x := T) in IH, children; [|exact child|exact child].
      specialize (IH c children member type). apply in_map_iff in IH as (U & <- & site).
      apply in_map, in_flat_map. now exists T.
Qed.

Local Lemma root_inputs D T z :
  planar D T ->
  In z (map root (tl (tree_nodes T))) <->
    exists c ins Y, In c (tree_vars T) /\ D c = maps ins (var Y) /\ In (var z) ins.
Proof.
  intros typed. induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - split; [contradiction|]. intros (c & ins & Z & [<-|[]] & type & _).
    pose proof (planar_root _ _ typed) as object. cbn [root] in object. congruence.
  - inversion typed as [|? ? ? ? object _ globe children]; subst.
    cbn [tree_nodes tl]. rewrite in_map_iff. split.
    + intros (U & <- & inside). apply in_flat_map in inside as (T & child & member).
      rewrite (tree_nodes_split T) in member. destruct member as [<-|lower].
      * inversion globe as [A c Ps type _]; subst A P.
        exists c, (map (fun T => var (root T)) Ts), Y. split.
        -- right. apply in_or_app. left. now left.
        -- split; [exact type|apply in_map_iff; now exists T].
      * apply Forall_forall with (x := T) in IH, children; [|exact child|exact child].
        destruct (proj1 (IH children) (in_map root _ _ lower)) as (c & ins & Z & present & type & input).
        exists c, ins, Z. split; [|now split].
        right. apply in_or_app. right. apply in_flat_map. now exists T.
    + intros (c & ins & Z & belongs & type & input).
      destruct belongs as [<-|belongs]; [congruence|].
      apply in_app_or in belongs as [local|lower].
      * pose proof (proj1 (globe_bases D g) _ _ globe c local) as base.
        rewrite type in base. cbn [view base_of] in base. injection base as -> ->.
        apply in_map_iff in input as (U & [= <-] & child).
        exists U. split; [reflexivity|]. apply in_flat_map. exists U. split; [exact child|rewrite tree_nodes_split; now left].
      * apply in_flat_map in lower as (T & child & member).
        apply Forall_forall with (x := T) in IH, children; [|exact child|exact child].
        assert (lower : In z (map root (tl (tree_nodes T)))) by
          (apply (IH children); now exists c, ins, Z).
        apply in_map_iff in lower as (U & <- & lower).
        exists U. split; [reflexivity|]. apply in_flat_map. exists T. split; [exact child|rewrite tree_nodes_split; now right].
Qed.

Local Lemma extends_base A B : pasting_type_extends A B -> base_of (view A) = base_of (view B).
Proof. induction 1; [reflexivity|exact IHpasting_type_extends]. Qed.

Section Grow.
Context (D : look) (xs : list nat).
Local Abbreviation decls := (map (fun x => (x,D x)) xs).

Local Definition incoming Y :=
  flat_map (fun p => match snd p with
    | maps _ (var Z) => if Z =? Y then [fst p] else []
    | _ => [] end) decls.

Local Definition used_inputs :=
  flat_map (fun p => match snd p with maps Xs _ =>
    flat_map (fun t => match t with var X => [X] | _ => [] end) Xs
    | _ => [] end) decls.

Local Lemma incoming_spec Y c :
  In c (incoming Y) <-> exists ins, In c xs /\ D c = maps ins (var Y).
Proof.
  unfold incoming. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map.
  rewrite in_flat_map. split.
  - intros (j & inside & hit). cbn [fst snd] in hit.
    destruct (D j) as [|ins z|] eqn:type; try contradiction.
    destruct z; try contradiction. destruct (_ =? Y) eqn:matches; try contradiction.
    apply Nat.eqb_eq in matches. destruct hit as [<-|[]]. subst. now exists ins.
  - intros (ins & inside & type). exists c. split; [exact inside|].
    cbn [fst snd]. rewrite type, Nat.eqb_refl. now left.
Qed.

Local Lemma used_inputs_spec z :
  In z used_inputs <->
    exists c ins t, In c xs /\ D c = maps ins t /\ In (var z) ins.
Proof.
  unfold used_inputs. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map.
  rewrite in_flat_map. split.
  - intros (c & inside & hit). cbn [snd] in hit.
    destruct (D c) as [|ins t|] eqn:type; try contradiction.
    apply in_flat_map in hit as (u & member & occurs). destruct u; try contradiction.
    destruct occurs as [<-|[]]. now exists c, ins, t.
  - intros (c & ins & t & inside & type & member). exists c. split; [exact inside|].
    cbn [snd]. rewrite type. apply in_flat_map. exists (var z). now split; [|left].
Qed.

Local Lemma find_declaration c :
  In c xs -> find (fun p => fst p =? c) decls = Some (c, D c).
Proof.
  induction xs as [|x more IH]; [contradiction|]. intros [<-|inside]; cbn [map find fst].
  - now rewrite Nat.eqb_refl.
  - destruct (x =? c) eqn:same; [apply Nat.eqb_eq in same; now subst|now apply IH].
Qed.

Local Definition selected_gap ins Y :=
  fold_right (fun p r => match snd p with
    | cell To h (maps ins' out) _ _ =>
        if eqty (maps ins' out) (maps ins (var Y)) then h else r
    | _ => r end) 0 decls.

Local Lemma selected_gap_spec g ins Y :
  (forall c h t u, In c xs -> D c = cell To h (maps ins (var Y)) t u -> h = g) ->
  selected_gap ins Y = g \/
  (selected_gap ins Y = 0 /\ forall c h t u, In c xs -> D c <> cell To h (maps ins (var Y)) t u).
Proof.
  unfold selected_gap. induction xs as [|c more IH]; [right; split; [reflexivity|intros ? ? ? ? []]|].
  intro gaps. cbn [selected_gap map fold_right snd].
  assert (later : forall c h t u, In c more -> D c = cell To h (maps ins (var Y)) t u -> h = g)
    by (intros j h t u inside eq; now apply (gaps j h t u); [right|]).
  destruct (IH later) as [correct|(zero & absent)].
  - destruct (D c) as [| |k h B t u] eqn:type; try now left.
    destruct k; try now left. destruct B as [|ins' out|]; try now left.
    destruct (eqty (maps ins' out) (maps ins (var Y))) eqn:same; [|now left].
    apply eqty_eq in same. rewrite same in type. left. now apply (gaps c h t u); [left|].
  - destruct (D c) as [| |k h B t u] eqn:type; try (right; split; [exact zero|]).
    all: try (intros j l a b [<-|present]; [congruence|now apply absent]).
    destruct k; try (right; split; [exact zero|]; intros j l a b [<-|present]; [congruence|now apply absent]).
    destruct B as [|ins' out|]; try (right; split; [exact zero|]; intros j l a b [<-|present]; [congruence|now apply absent]).
    destruct (eqty (maps ins' out) (maps ins (var Y))) eqn:same.
    + apply eqty_eq in same. rewrite same in type. left. now apply (gaps c h t u); [left|].
    + right. split; [exact zero|]. intros j l a b [<-|present] eq; [|now apply (absent j l a b)].
      rewrite type in eq. injection eq as _ -> -> _ _.
      rewrite (proj2 (eqty_eq _ _) eq_refl) in same. discriminate.
Qed.


Local Lemma vertex_gap g ins Y P :
  globular D g (maps ins (var Y)) P ->
  incl (globe_vars P) xs -> globe_scope D xs (maps ins (var Y)) P ->
  let h := selected_gap ins Y in
  globular D h (maps ins (var Y)) P /\ (h = g \/ h = 0).
Proof.
  intros typed inside scope h.
  assert (gaps : forall c h t u, In c xs -> D c = cell To h (maps ins (var Y)) t u -> h = g).
  { intros c j t u declared type.
    assert (member : In c (globe_vars P)).
    { apply scope; [exact declared|rewrite type; repeat constructor]. }
    destruct (globular_local_faces _ _ _ _ typed c member)
      as [base|(B & a & b & cell_type & _)].
    - rewrite base in type. discriminate.
    - congruence. }
  destruct (selected_gap_spec _ _ _ gaps) as [same|(zero & absent)].
  - unfold h. rewrite same. auto.
  - unfold h. rewrite zero. split; [|auto].
    destruct P as [c [|[Q y] Ps]].
    + inversion typed as [B z Ns type _]; subst B z Ns. now constructor; [exact type|constructor].
    + inversion typed as [B z Ns type tail]; subst B z Ns.
      inversion tail as [|B z R w Ns nested _ _]; subst B z R w Ns.
      destruct Q as [a Qs]. inversion nested as [B z Rs q_type _]; subst B z Rs.
      exfalso. eapply absent; [|exact q_type]. apply inside, local_faces_cons. now right; left; left.
Qed.

Local Lemma child_variables Ts T : In T Ts -> incl (tree_vars T) (flat_map tree_vars Ts).
Proof. intros child c member. apply in_flat_map. now exists T. Qed.

Local Lemma child_distinct Ts T : In T Ts -> NoDup (flat_map tree_vars Ts) -> NoDup (tree_vars T).
Proof.
  intros child unique. apply in_split in child as (before & after & ->).
  rewrite flat_map_app in unique. cbn [flat_map] in unique.
  apply NoDup_app_remove_l in unique. now apply NoDup_app_remove_r in unique.
Qed.

Local Lemma fold_grow_complete (next : nat -> option (list nat)) Ts :
  Forall (fun T => next (root T) = Some (tree_vars T)) Ts ->
  fold_right (fun X r => match X, r with
    | var X, Some l => match next X with Some l' => Some (l' ++ l) | None => None end
    | _, _ => None end) (Some []) (map (fun T => var (root T)) Ts) =
  Some (flat_map tree_vars Ts).
Proof. induction 1; cbn [map flat_map fold_right]; [reflexivity|now rewrite IHForall, H]. Qed.

Context (ambient : tree).
Hypothesis ambient_typed : planar D ambient.
Hypothesis ambient_unique : NoDup (tree_vars ambient).
Hypothesis ambient_permutation : Permutation (tree_vars ambient) xs.

Local Lemma declared_at_node U c ins :
  In U (tree_nodes ambient) -> In c xs ->
  base_of (view (D c)) = Some (ins, var (root U)) -> In c (vertex_variables U).
Proof.
  intros site inside type. apply (root_base D ambient U c ins); try assumption.
  exact (Permutation_in c (Permutation_sym ambient_permutation) inside).
Qed.

Local Lemma node_globe_scope P g Y Ts :
  In (Vertex P g Y Ts) (tree_nodes ambient) ->
  globe_scope D xs (maps (map (fun T => var (root T)) Ts) (var Y)) P.
Proof.
  intros site c inside upper. eapply (declared_at_node (Vertex P g Y Ts)); [exact site|exact inside|].
  rewrite <- (extends_base _ _ upper). reflexivity.
Qed.

Local Lemma vertex_incoming P g Y Ts c ins :
  In (Vertex P g Y Ts) (tree_nodes ambient) ->
  globular D g (maps (map (fun T => var (root T)) Ts) (var Y)) P ->
  In c xs -> D c = maps ins (var Y) ->
  ins = map (fun T => var (root T)) Ts.
Proof.
  intros site typed inside type.
  assert (member : In c (globe_vars P))
    by (eapply (declared_at_node (Vertex P g Y Ts)); [exact site|exact inside|rewrite type; reflexivity]).
  pose proof (proj1 (globe_bases D g) _ _ typed c member) as same.
  rewrite type in same. now injection same.
Qed.

Local Lemma grow_complete T n :
  planar D T -> NoDup (tree_vars T) -> incl (tree_vars T) xs ->
  incl (tree_nodes T) (tree_nodes ambient) ->
  length (tree_vars T) < n -> grow decls n (root T) = Some (tree_vars T).
Proof.
  revert n. induction T as [Y|P g Y Ts IH] using nested_tree_ind;
    intros n planar_T unique included sites size; destruct n as [|n]; [lia| |lia|];
    assert (typed_root : mem Y (typed decls star) = true) by
      (apply mem_true_iff, typed_spec; split; [apply included; now left|exact (planar_root _ _ planar_T)]);
    assert (site := sites _ (or_introl eq_refl));
    cbn [grow root]; rewrite typed_root; fold (incoming Y).
  - assert (no_maps : incoming Y = []).
    { apply empty_list_spec. intros c member. apply incoming_spec in member as (ins & inside & type).
      change (In c (vertex_variables (Edge Y))).
      eapply declared_at_node; [exact site|exact inside|rewrite type; reflexivity]. }
    now rewrite no_maps.
  - inversion planar_T as [|? ? ? ? _ fits body branches]; subst.
    set (ins := map (fun T => var (root T)) Ts) in *.
    assert (some_map : exists c, In c (incoming Y)).
    { destruct P as [c Ps]. inversion body as [B z Rs type _]; subst B z Rs.
      exists c. apply incoming_spec. exists ins. split; [|exact type].
      apply included. right. apply in_or_app. left. now left. }
    destruct (nodup Nat.eq_dec (incoming Y)) as [|c rest] eqn:maps_into.
    { destruct some_map as (j & inside). apply (proj2 (nodup_In Nat.eq_dec _ _)) in inside.
      now rewrite maps_into in inside. }
    assert (chosen : In c (incoming Y)).
    { apply (proj1 (nodup_In Nat.eq_dec _ _)). rewrite maps_into. now left. }
    apply incoming_spec in chosen as (Xs & declares & type).
    assert (Xs = ins) as -> by (eapply vertex_incoming; eassumption).
    rewrite (find_declaration _ declares), type. fold (selected_gap ins Y).
    assert (shape_inside : incl (globe_vars P) xs).
    { intros x member. apply included. right. apply in_or_app. now left. }
    assert (scope : globe_scope D xs (maps ins (var Y)) P) by now apply (node_globe_scope P g Y Ts).
    destruct (vertex_gap _ _ _ _ body shape_inside scope) as [body' gap].
    apply NoDup_cons_iff in unique as [_ unique].
    assert (shape_unique : NoDup (globe_vars P)) by (eapply NoDup_app_remove_r; exact unique).
    assert (glob_fuel : length (globe_vars P) < S (length decls)).
    { rewrite length_map. apply Nat.lt_succ_r. now apply NoDup_incl_length. }
    assert (xs_unique : NoDup xs) by exact (Permutation_NoDup ambient_permutation ambient_unique).
    rewrite (globe_complete D xs xs_unique _ _ _ _ body' shape_unique shape_inside scope glob_fuel).
    assert (children : Forall (fun T => grow decls n (root T) = Some (tree_vars T)) Ts).
    { apply Forall_forall. intros T child.
      apply Forall_forall with (x := T) in IH, branches; [|exact child|exact child].
      apply IH; [exact branches| | | |].
      - apply NoDup_app_remove_l in unique. now apply (child_distinct Ts).
      - intros x member. apply included. right. apply in_or_app. right.
        exact (child_variables _ _ child _ member).
      - intros U member. apply sites. right. apply in_flat_map. now exists T.
      - assert (bound : length (tree_vars T) <= length (flat_map tree_vars Ts)).
        { apply NoDup_incl_length; [|now apply child_variables].
          apply NoDup_app_remove_l in unique. now apply (child_distinct Ts). }
        destruct P. cbn [tree_vars globe_vars length] in size. rewrite !length_app in size.
        cbn [length] in size. lia. }
    unfold ins. rewrite (fold_grow_complete _ _ children).
    assert (gap_ok : (selected_gap ins Y <=? length (map (fun T => var (root T)) Ts)) = true).
    { apply Nat.leb_le. rewrite length_map. destruct gap as [-> | ->]; [exact fits|lia]. }
    unfold ins in gap_ok. now rewrite gap_ok.
Qed.

End Grow.

Local Lemma used_inputs_nodes D xs T z :
  planar D T -> Permutation (tree_vars T) xs ->
  In z (used_inputs D xs) <-> In z (map root (tl (tree_nodes T))).
Proof.
  intros typed order. rewrite used_inputs_spec, (root_inputs D T z typed). split.
  - intros (c & ins & t & inside & type & used).
    apply (Permutation_in c (Permutation_sym order)) in inside.
    destruct (planar_declaration_site D T c typed inside)
      as [object|(P & g & Y & Ts & _ & globe & member & _)].
    + congruence.
    + pose proof (proj1 (globe_bases D g) _ _ globe c member) as base.
      rewrite type in base. cbn [view base_of] in base. injection base as _ ->.
      now exists c, ins, Y.
  - intros (c & ins & Y & inside & type & used).
    exists c, ins, (var Y). split; [exact (Permutation_in c order inside)|now split].
Qed.

Local Lemma checker_root D xs T :
  planar D T -> NoDup (tree_vars T) -> Permutation (tree_vars T) xs ->
  filter (fun Y => negb (mem Y (used_inputs D xs)))
    (typed (map (fun c => (c,D c)) xs) star) = [root T].
Proof.
  intros planar_T unique order.
  assert (xs_unique : NoDup xs) by exact (Permutation_NoDup order unique).
  destruct (node_roots_permutation T) as (other & grouped).
  apply Permutation_NoDup in grouped; [|exact unique]. apply NoDup_app_remove_r in grouped.
  rewrite (tree_nodes_split T) in grouped. apply NoDup_cons_iff in grouped as [fresh _].
  apply equal_list_single; [apply NoDup_filter; now apply typed_distinct|].
  intro Y. rewrite filter_In, typed_spec, negb_true_iff.
  assert (absent : mem Y (used_inputs D xs) = false <-> ~ In Y (used_inputs D xs)).
  { rewrite <- mem_true_iff. destruct (mem Y (used_inputs D xs)); intuition discriminate. }
  rewrite absent, (used_inputs_nodes D xs T Y planar_T order). split.
  - intros [[inside type] not_input].
    apply (Permutation_in Y (Permutation_sym order)) in inside.
    pose proof (object_at_node D T Y planar_T inside type) as member.
    rewrite (tree_nodes_split T) in member. destruct member as [<-|inside_nodes]; [reflexivity|contradiction].
  - intros ->. repeat split; [apply (Permutation_in _ order), root_declared|exact (planar_root _ _ planar_T)|exact fresh].
Qed.

Theorem pasting_b_complete (D : look) (xs : list nat) :
  NoDup xs -> pasting D xs -> pasting_b D xs = true.
Proof.
  intros distinct (T & planar_T & order).
  assert (unique : NoDup (tree_vars T)) by exact (Permutation_NoDup (Permutation_sym order) distinct).
  assert (included : incl (tree_vars T) xs) by (intros c inside; exact (Permutation_in c order inside)).
  unfold pasting_b, is_pasting. fold (used_inputs D xs).
  rewrite (checker_root D xs T planar_T unique order).
  rewrite (grow_complete D xs T planar_T unique order T _ planar_T unique included (incl_refl _)).
  - rewrite (nodup_fixed_point Nat.eq_dec unique), length_map, (Permutation_length order), !Nat.eqb_refl.
    rewrite !andb_true_r, andb_true_l. apply forallb_forall.
    intros [x A] in_decl. apply in_map_iff in in_decl as (c & [= <- <-] & inside).
    apply mem_true_iff. exact (Permutation_in c (Permutation_sym order) inside).
  - rewrite length_map, (Permutation_length order). lia.
Qed.
