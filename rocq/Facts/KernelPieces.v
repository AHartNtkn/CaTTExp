(* Relating the kernel's pieces to connected parts of their ambient planar tree. *)
From CaTTExp.Kernel Require Import VariableNames.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain GeneratorChecks PastingOrder TreeEnumeration.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.
Import ListNotations.

(* A generator labels each retained vertex of the cut by one name
   from that vertex's globe. *)
Inductive generator_labels : tree -> gcell -> Prop :=
| labels_edge X : generator_labels (Edge X) (GE X)
| labels_vertex P g Y Ts c Gs : In c (globe_vars P) -> generator_children Ts Gs ->
    generator_labels (Vertex P g Y Ts) (GN c Gs)
with generator_children : list tree -> list gcell -> Prop :=
| labels_nil : generator_children [] []
| labels_cons T G Ts Gs : generator_labels T G -> generator_children Ts Gs ->
    generator_children (T :: Ts) (G :: Gs).

Scheme generator_labels_ind' := Induction for generator_labels Sort Prop
with generator_children_ind' := Induction for generator_children Sort Prop.
Combined Scheme generator_labels_mutual_ind from generator_labels_ind', generator_children_ind'.

(* Sites identify full ambient subtrees, before any branches are cut. *)
Inductive subtree_site (U : tree) : tree -> Prop :=
| site_root : subtree_site U U
| site_in_child P g Y Ts T : In T Ts -> subtree_site U T ->
    subtree_site U (Vertex P g Y Ts).

Local Lemma site_trans U T W : subtree_site U T -> subtree_site T W -> subtree_site U W.
Proof.
  intros inner outer. induction outer as [|P g Y Ts B child site IH].
  - exact inner.
  - eapply site_in_child; [exact child|exact IH].
Qed.

Local Lemma site_vars U T : subtree_site U T -> incl (tree_vars U) (tree_vars T).
Proof.
  induction 1 as [|P g Y Ts T child site IH].
  - apply incl_refl.
  - intros x in_U. cbn [tree_vars]. right. apply in_or_app. right.
    apply in_flat_map. exists T. split; [exact child|now apply IH].
Qed.

Local Lemma vertex_site U T : In U (tree_vertices T) -> subtree_site U T.
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; cbn [tree_vertices].
  - contradiction.
  - intros [<-|branch].
    + constructor.
    + apply in_flat_map in branch as (T & child & inside).
      apply Forall_forall with (x := T) in IH; [|exact child].
      eapply site_in_child; [exact child|now apply IH].
Qed.

Local Lemma site_connected S U T : rooted_cut S U -> subtree_site U T -> connected_subtree S T.
Proof.
  intros cut site. induction site as [|P g Y Ts T child site IH].
  - now apply connected_at_root.
  - eapply connected_in_branch; eassumption.
Qed.

Local Lemma locate_cut S T : connected_subtree S T ->
  exists U, subtree_site U T /\ rooted_cut S U.
Proof.
  induction 1 as [T cut|P g Y Ts T child part (U & site & cut)].
  - exists T. split; [constructor|exact cut].
  - exists U. split; [eapply site_in_child; eassumption|exact cut].
Qed.

Local Lemma tree_child_vars Ts T :
  In T Ts -> incl (tree_vars T) (flat_map tree_vars Ts).
Proof.
  intros child x in_T. apply in_flat_map. now exists T.
Qed.

Local Lemma child_nodup Ts T : In T Ts -> NoDup (flat_map tree_vars Ts) -> NoDup (tree_vars T).
Proof.
  intros child distinct.
  apply in_split in child as (pre & post & ->).
  rewrite flat_map_app in distinct. cbn [flat_map] in distinct.
  apply NoDup_app_remove_l in distinct. now apply NoDup_app_remove_r in distinct.
Qed.

Local Lemma parent_root_not_in_child P g Y Ts T :
  NoDup (tree_vars (Vertex P g Y Ts)) -> In T Ts -> ~ In Y (tree_vars T).
Proof.
  cbn [tree_vars]. rewrite NoDup_cons_iff. intros [absent _] child present.
  apply absent, in_or_app. right. exact (tree_child_vars Ts T child Y present).
Qed.

Local Lemma disjoint_app (a b : list nat) x :
  NoDup (a ++ b) -> In x a -> ~ In x b.
Proof.
  intros distinct inside common. apply in_split in inside as (pre & post & ->).
  rewrite <- app_assoc in distinct. cbn [app] in distinct.
  exact (NoDup_remove_2 pre (post ++ b) x distinct (in_or_app pre (post ++ b) x (or_intror (in_or_app post b x (or_intror common))))).
Qed.

Local Lemma child_containing_var Ts U V x :
  NoDup (flat_map tree_vars Ts) -> In U Ts -> In V Ts ->
  In x (tree_vars U) -> In x (tree_vars V) -> U = V.
Proof.
  induction Ts as [|T Ts IH]; cbn [flat_map In]; [tauto|].
  intros distinct [<-|first] [<-|second] in_U in_V; [reflexivity| | |].
  - exfalso. exact (disjoint_app _ _ x distinct in_U (tree_child_vars Ts V second x in_V)).
  - exfalso. exact (disjoint_app _ _ x distinct in_V (tree_child_vars Ts U first x in_U)).
  - apply NoDup_app_remove_l in distinct. now apply IH.
Qed.

Local Lemma sites_identified_by_root U V T :
  NoDup (tree_vars T) -> subtree_site U T -> subtree_site V T ->
  root U = root V -> U = V.
Proof.
  intros distinct site_U. revert V distinct.
  induction site_U as [|P g Y Ts B child_U site_U IH]; intros V distinct site_V same.
  - inversion site_V as [|P g Y Ts B child_V branch]; subst; [reflexivity|].
    exfalso. eapply parent_root_not_in_child; [exact distinct|exact child_V|].
    cbn [root] in same. rewrite same. exact (site_vars V B branch _ (root_declared V)).
  - inversion site_V as [|P' g' Y' Ts' C child_V site_V']; subst.
    + exfalso. eapply parent_root_not_in_child; [exact distinct|exact child_U|].
      cbn [root] in same. rewrite <- same. exact (site_vars U B site_U _ (root_declared U)).
    + assert (distinct_children : NoDup (flat_map tree_vars Ts)).
      { cbn [tree_vars] in distinct. apply NoDup_cons_iff in distinct as [_ tail].
        now apply NoDup_app_remove_l in tail. }
      assert (same_child : B = C).
      { eapply child_containing_var with (x := root U); [exact distinct_children|exact child_U|exact child_V| |].
        - exact (site_vars U B site_U _ (root_declared U)).
        - rewrite same. exact (site_vars V C site_V' _ (root_declared V)). }
      subst C. apply IH; [now apply (child_nodup Ts)|exact site_V'|exact same].
Qed.

Local Lemma cut_at_site_root S U T :
  NoDup (tree_vars T) -> subtree_site U T -> root S = root U ->
  connected_subtree S T -> rooted_cut S U.
Proof.
  intros distinct site same connected.
  destruct (locate_cut S T connected) as (V & other & cut).
  pose proof (proj1 (proj1 (rooted_cut_properties (fun _ => star)) S V cut)) as roots.
  assert (U = V) by (eapply sites_identified_by_root; [exact distinct|exact site|exact other|congruence]).
  now subst V.
Qed.

Local Lemma planar_object_site D T X :
  planar D T -> In X (tree_vars T) -> D X = star ->
  exists U, subtree_site U T /\ root U = X.
Proof.
  revert X. induction T as [Y|P g Y Ts IH] using nested_tree_ind.
  - intros X _ [<-|[]] _. exists (Edge Y). split; [constructor|reflexivity].
  - intros X typed [<-|inside] object.
    { exists (Vertex P g Y Ts). split; [constructor|reflexivity]. }
    inversion typed as [|? ? ? ? _ _ globe children]; subst.
    apply in_app_or in inside as [local|branch].
    + pose proof (proj1 (globe_bases D g) _ P globe X local) as base.
      rewrite object in base. discriminate.
    + apply in_flat_map in branch as (B & child & present).
      apply Forall_forall with (x := B) in IH, children; [|exact child|exact child].
      destruct (IH X children present object) as (U & site & roots).
      exists U. split; [eapply site_in_child; eassumption|exact roots].
Qed.

Section KernelToSupport.
Context (D : look) (xs : list nat) (T : tree)
  (typed : planar D T) (distinct : NoDup (tree_vars T)) (declared : incl xs (tree_vars T)).

Local Lemma kernel_piece_support_mutual :
  (forall G ins Z, piece D xs G ins Z -> exists S,
    connected_subtree S T /\ tree_inputs S = ins /\ root S = Z /\ generator_labels S G) /\
  (forall Gs ins Xs, pieces D xs Gs ins Xs -> forall Ts,
    map root Ts = Xs -> Forall (fun U => subtree_site U T) Ts ->
    exists Ss, rooted_cuts Ss Ts /\ flat_map tree_inputs Ss = ins /\ generator_children Ss Gs).
Proof.
  apply piece_pieces_ind.
  - intros X occurs object.
    destruct (planar_object_site D T X typed (declared X occurs) object) as (U & site & root_U).
    exists (Edge X). split.
    + apply (site_connected (Edge X) U T); [rewrite <- root_U; constructor|exact site].
    + repeat split; try reflexivity. constructor.
  - intros c Xs Y Gs ins occurs output base directed pieces_P IH.
    destruct (planar_declaration_site D T c typed (declared c occurs))
      as [object|(P & g & Z & Ts & vertex & globe & local & _)].
    { rewrite object in directed. contradiction. }
    pose proof (proj1 (globe_bases D g) _ P globe c local) as found_base.
    rewrite base in found_base. cbn [view base_of] in found_base.
    injection found_base as arguments <-.
    replace (map (fun U => var (root U)) Ts) with (map var (map root Ts)) in arguments
      by now rewrite map_map.
    apply (f_equal VariableNames.names) in arguments. rewrite !names_vars in arguments.
    injection arguments as roots.
    pose proof (vertex_site _ T vertex) as site.
    assert (sites : Forall (fun U => subtree_site U T) Ts).
    { apply Forall_forall. intros U child.
      eapply site_trans; [eapply site_in_child; [exact child|constructor]|exact site]. }
    destruct (IH Ts (eq_sym roots) sites) as (Ss & cuts & inputs & labels).
    exists (Vertex P g Y Ss). split.
    + exact (site_connected _ _ _ (cut_vertex P g Y Ss Ts cuts) site).
    + split; [exact inputs|]. split; [reflexivity|now apply labels_vertex].
  - intros Ts roots _. destruct Ts; [|discriminate].
    exists []. repeat split; constructor.
  - intros G Gs ins ins' X Xs first (S & connected & inputs & root_S & label)
      tail IH [|U Ts] roots sites; [discriminate|].
    injection roots as root_U child_roots.
    destruct (IH Ts child_roots (Forall_inv_tail sites)) as (Ss & cuts & later & labels).
    exists (S :: Ss). split.
    + constructor; [|exact cuts].
      eapply cut_at_site_root; [exact distinct|exact (Forall_inv sites)|congruence|exact connected].
    + split.
      * cbn [flat_map]. now rewrite inputs, later.
      * now apply labels_cons.
Qed.

Theorem kernel_piece_support G ins Z :
  piece D xs G ins Z -> exists S,
    connected_subtree S T /\ tree_inputs S = ins /\ root S = Z /\ generator_labels S G.
Proof. exact (proj1 kernel_piece_support_mutual G ins Z). Qed.
End KernelToSupport.

Local Lemma globe_labels_directed D g :
  (forall A P, globular D g A P -> all_to A ->
    forall c, In c (globe_vars P) -> all_to (D c)) /\
  (forall A x Ps, globulars D g A x Ps -> D x = A -> all_to A ->
    forall c, In c (globe_vars (Glob x Ps)) -> all_to (D c)).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps type _ IH. now apply IH.
  - intros A x type directed c [<-|[]]. now rewrite type.
  - intros A x P y Ps _ IHchild type_y _ IHtail type_x directed c inside.
    apply local_faces_cons in inside as [->|[inside|inside]].
    + now rewrite type_x.
    + apply IHchild; [now split|exact inside].
    + now apply IHtail.
Qed.

Theorem pasting_lookup_classification D xs :
  pasting D xs -> forall c, In c xs ->
  D c = star \/ exists Xs Y, base_of (view (D c)) = Some (map var Xs, var Y) /\ all_to (D c).
Proof.
  intros (T & typed & names) c belongs.
  apply (Permutation_in c (Permutation_sym names)) in belongs.
  destruct (planar_declaration_site D T c typed belongs)
    as [object|(P & g & Y & Ts & _ & globe & inside & _)].
  - now left.
  - right. exists (map root Ts), Y. split.
    + rewrite (proj1 (globe_bases D g) _ P globe c inside).
      cbn [view base_of]. now rewrite map_map.
    + exact (proj1 (globe_labels_directed D g) _ P globe I c inside).
Qed.

Local Lemma labelled_cut_piece_mutual D xs :
  (forall S G, generator_labels S G -> planar D S -> incl (tree_vars S) xs ->
    piece D xs G (tree_inputs S) (root S)) /\
  (forall Ss Gs, generator_children Ss Gs -> Forall (planar D) Ss ->
    incl (flat_map tree_vars Ss) xs ->
    pieces D xs Gs (flat_map tree_inputs Ss) (map root Ss)).
Proof.
  apply generator_labels_mutual_ind.
  - intros X typed occurs. cbn [root tree_inputs].
    constructor; [apply occurs; now left|exact (planar_root D (Edge X) typed)].
  - intros P g Y Ts c Gs local labels IH typed declared.
    inversion typed as [|? ? ? ? obj gap globe branches]; subst.
    cbn [tree_inputs root]. apply piece_vertex with (Xs := map root Ts).
    + apply declared. right. apply in_or_app. now left.
    + apply declared. now left.
    + rewrite (proj1 (globe_bases D g) _ P globe c local).
      cbn [view base_of]. now rewrite map_map.
    + eapply (proj1 (globe_labels_directed D g)); [exact globe|exact I|exact local].
    + apply IH; [exact branches|].
      intros x member. apply declared. right. apply in_or_app. now right.
  - intros _ _. constructor.
  - intros S G Ss Gs labels IH labels_tail IH_tail typed declared.
    cbn [map flat_map] in *. constructor.
    + apply IH; [exact (Forall_inv typed)|].
      intros x member. apply declared, in_or_app. now left.
    + apply IH_tail; [exact (Forall_inv_tail typed)|].
      intros x member. apply declared, in_or_app. now right.
Qed.

Theorem labelled_connected_piece D xs T S G :
  planar D T -> incl (tree_vars T) xs -> connected_subtree S T ->
  generator_labels S G -> piece D xs G (tree_inputs S) (root S).
Proof.
  intros typed declared connected labels.
  destruct (connected_subtree_properties D T S connected) as [preserves inside].
  apply (proj1 (labelled_cut_piece_mutual D xs)); [exact labels|now apply preserves|].
  exact (incl_tran inside declared).
Qed.

Theorem kernel_piece_iff_connected_labels D xs T G ins Z :
  planar D T -> Permutation (tree_vars T) xs -> NoDup xs ->
  (piece D xs G ins Z <-> exists S,
    connected_subtree S T /\ tree_inputs S = ins /\ root S = Z /\ generator_labels S G).
Proof.
  intros typed names distinct. split.
  - apply kernel_piece_support; [exact typed| |].
    + exact (Permutation_NoDup (Permutation_sym names) distinct).
    + intros x occurs. exact (Permutation_in x (Permutation_sym names) occurs).
  - intros (S & connected & <- & <- & labels).
    eapply labelled_connected_piece; [exact typed| |exact connected|exact labels].
    intros x occurs. exact (Permutation_in x names occurs).
Qed.

Lemma tree_inputs_declared T : incl (tree_inputs T) (tree_vars T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; [apply incl_refl|].
  intros x inside. cbn [tree_inputs] in inside.
  apply in_flat_map in inside as (U & child & input).
  rewrite Forall_forall in IH. right. apply in_or_app. right.
  eapply tree_child_vars; [exact child|now apply (IH U child)].
Qed.

Local Lemma cut_inputs_declared S T : rooted_cut S T -> incl (tree_inputs S) (tree_vars T).
Proof.
  intros cut x input.
  destruct (proj1 rooted_cut_remainders S T cut) as (discarded & reorder).
  apply (Permutation_in x (Permutation_sym reorder)), in_or_app. left.
  now apply tree_inputs_declared.
Qed.

Local Lemma children_inputs_declared Ss Ts :
  rooted_cuts Ss Ts -> incl (flat_map tree_inputs Ss) (flat_map tree_vars Ts).
Proof.
  intros cuts. induction cuts as [|S T Ss Ts first tail IH]; cbn [flat_map].
  - apply incl_refl.
  - apply incl_app.
    + apply incl_appl. now apply cut_inputs_declared.
    + now apply incl_appr.
Qed.

Local Lemma root_not_cut_input P g Y Ss Ts :
  NoDup (tree_vars (Vertex P g Y Ts)) -> rooted_cuts Ss Ts ->
  ~ In Y (flat_map tree_inputs Ss).
Proof.
  cbn [tree_vars]. rewrite NoDup_cons_iff. intros [absent _] cuts occurs.
  apply absent, in_or_app. right. now apply (children_inputs_declared Ss Ts).
Qed.

Local Lemma split_inputs (left right a b a' b' : list nat) :
  (forall x, In x left -> ~ In x right) ->
  incl a left -> incl a' left -> incl b right -> incl b' right ->
  a ++ b = a' ++ b' -> a = a' /\ b = b'.
Proof.
  intros disjoint. revert a' b b'.
  induction a as [|x a IH]; intros [|y a'] b b' ha ha' hb hb' same; cbn [app] in same.
  - now split.
  - exfalso. apply (disjoint y (ha' y (or_introl eq_refl))), hb. rewrite same. now left.
  - exfalso. apply (disjoint x (ha x (or_introl eq_refl))), hb'. rewrite <- same. now left.
  - injection same as <- tail.
    assert (ha_tail : incl a left) by (intros z inside; apply ha; now right).
    assert (ha'_tail : incl a' left) by (intros z inside; apply ha'; now right).
    destruct (IH a' b b' ha_tail ha'_tail hb hb' tail) as [-> ->]. now split.
Qed.

Local Lemma rooted_cut_inputs_unique_mutual :
  (forall S T, rooted_cut S T -> NoDup (tree_vars T) -> forall R,
    rooted_cut R T -> tree_inputs S = tree_inputs R -> S = R) /\
  (forall Ss Ts, rooted_cuts Ss Ts -> NoDup (flat_map tree_vars Ts) -> forall Rs,
    rooted_cuts Rs Ts -> flat_map tree_inputs Ss = flat_map tree_inputs Rs -> Ss = Rs).
Proof.
  apply cuts_induction.
  - intros T distinct R cut inputs.
    inversion cut as [U|P g Y Rs Ts branches]; subst; [reflexivity|].
    cbn [root tree_inputs] in inputs.
    exfalso. eapply root_not_cut_input; [exact distinct|exact branches|].
    rewrite <- inputs. now left.
  - intros P g Y Ss Ts cut IH distinct R other inputs.
    inversion other as [T|P' g' Y' Rs Ts' branches]; subst.
    + cbn [root tree_inputs] in inputs.
      exfalso. eapply root_not_cut_input; [exact distinct|exact cut|].
      rewrite inputs. now left.
    + f_equal. apply IH; [|exact branches|exact inputs].
      cbn [tree_vars] in distinct. apply NoDup_cons_iff in distinct as [_ tail].
      now apply NoDup_app_remove_l in tail.
  - intros _ Rs cut _. now inversion cut.
  - intros S T Ss Ts first IH1 tail IH2 distinct Rs other inputs.
    inversion other as [|R U Rs' Us first' tail']; subst.
    cbn [flat_map] in distinct, inputs.
    assert (disjoint : forall x, In x (tree_vars T) -> ~ In x (flat_map tree_vars Ts)).
    { intros x present. exact (disjoint_app _ _ x distinct present). }
    destruct (split_inputs _ _ _ _ _ _ disjoint
      (cut_inputs_declared S T first) (cut_inputs_declared R T first')
      (children_inputs_declared Ss Ts tail) (children_inputs_declared Rs' Ts tail') inputs)
      as [same_head same_tail].
    f_equal.
    + apply IH1; [now apply NoDup_app_remove_r in distinct|exact first'|exact same_head].
    + apply IH2; [now apply NoDup_app_remove_l in distinct|exact tail'|exact same_tail].
Qed.

Local Lemma site_nodup U T : subtree_site U T -> NoDup (tree_vars T) -> NoDup (tree_vars U).
Proof.
  induction 1 as [|P g Y Ts T child _ IH]; [auto|].
  cbn [tree_vars]. rewrite NoDup_cons_iff. intros [_ distinct].
  apply IH, (child_nodup Ts T child), (NoDup_app_remove_l _ _ distinct).
Qed.

Theorem connected_subtree_inputs_unique T S R :
  NoDup (tree_vars T) -> connected_subtree S T -> connected_subtree R T ->
  root S = root R -> tree_inputs S = tree_inputs R -> S = R.
Proof.
  intros distinct connected_S connected_R same_root same_inputs.
  destruct (locate_cut S T connected_S) as (U & site & cut_S).
  assert (root S = root U) by (destruct cut_S; reflexivity).
  assert (cut_R : rooted_cut R U) by (eapply cut_at_site_root; [exact distinct|exact site|congruence|exact connected_R]).
  apply (proj1 rooted_cut_inputs_unique_mutual S U cut_S).
  - exact (site_nodup U T site distinct).
  - exact cut_R.
  - exact same_inputs.
Qed.

Theorem piece_on_connected_subtree D xs T S G :
  planar D T -> Permutation (tree_vars T) xs -> NoDup xs -> connected_subtree S T ->
  (piece D xs G (tree_inputs S) (root S) <-> generator_labels S G).
Proof.
  intros typed names distinct support. split.
  - intros formed. apply (kernel_piece_iff_connected_labels D xs T _ _ _ typed names distinct) in formed
      as (R & connected & inputs & output & labels).
    assert (same : R = S).
    { eapply connected_subtree_inputs_unique; [ |exact connected|exact support|exact output|exact inputs].
      exact (Permutation_NoDup (Permutation_sym names) distinct). }
    now subst R.
  - intro labels. eapply labelled_connected_piece; [exact typed| |exact support|exact labels].
    intros x occurs. exact (Permutation_in x names occurs).
Qed.
