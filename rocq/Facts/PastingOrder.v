(* The position of a declaration orders the two faces of a globular cell.
   The vertex fixes a single gap even for the maps among its labels. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import TreeEnumeration.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.

Local Definition ordered_globe D g A names :=
  forall c, In c names -> D c = A \/
    exists B a b, D c = cell To g B (var a) (var b) /\
      occurs_after names a c /\ occurs_after names c b.

Local Lemma globular_declaration_order D g :
  (forall A P, globular D g A P -> ordered_globe D g A (globe_vars P)) /\
  (forall A x Ps, globulars D g A x Ps -> D x = A -> ordered_globe D g A (globe_vars (Glob x Ps))).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps type _ IH. now apply IH.
  - intros A x type c [<-|[]]. now left.
  - intros A x P y Ps _ inside ty_y _ tail ty_x c occurs.
    apply local_faces_cons in occurs as [->|[occurs|occurs]].
    + now left.
    + right. destruct (inside c occurs) as [type|(B & a & b & type & lo & hi)].
      * exists A, x, y. split; [exact type|].
        destruct (in_split _ _ occurs) as (pre & post & inside_c).
        change (occurs_after (x :: globe_vars P ++ globe_vars (Glob y Ps)) x c /\
          occurs_after (x :: globe_vars P ++ globe_vars (Glob y Ps)) c y).
        rewrite inside_c. split.
        -- exists [], pre, (post ++ globe_vars (Glob y Ps)). cbn [app].
           now rewrite <- app_assoc.
        -- destruct (globe_vars (Glob y Ps)) as [|y' suffix] eqn:rest.
           ++ discriminate.
           ++ assert (y' = y) by now injection rest. subst y'.
              exists (x :: pre), post, suffix. cbn [app]. now rewrite <- app_assoc.
      * exists B, a, b. split; [exact type|].
        change (occurs_after ([x] ++ globe_vars P ++ globe_vars (Glob y Ps)) a c /\
          occurs_after ([x] ++ globe_vars P ++ globe_vars (Glob y Ps)) c b).
        split; now apply occurs_after_app.
    + destruct (tail ty_y c occurs) as [type|(B & a & b & type & lo & hi)]; [now left|].
      right. exists B, a, b. split; [exact type|].
      change (occurs_after (x :: globe_vars P ++ globe_vars (Glob y Ps)) a c /\
        occurs_after (x :: globe_vars P ++ globe_vars (Glob y Ps)) c b).
      replace (x :: globe_vars P ++ globe_vars (Glob y Ps)) with
        ((x :: globe_vars P) ++ globe_vars (Glob y Ps) ++ []) by now rewrite app_nil_r.
      split; now apply occurs_after_app.
Qed.

Local Lemma planar_declaration_site D T c :
  planar D T -> In c (tree_vars T) -> D c = star \/
  exists P g Y Ts, In (Vertex P g Y Ts) (tree_vertices T) /\
    globular D g (maps (map (fun T => var (root T)) Ts) (var Y)) P /\
    In c (globe_vars P) /\
    exists pre post, tree_vars T = pre ++ globe_vars P ++ post.
Proof.
  revert c. induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - intros c typed [<-|[]]. left. exact (planar_root _ _ typed).
  - intros c typed [<-|belongs].
    { left. exact (planar_root _ _ typed). }
    inversion typed as [|? ? ? ? _ _ local branches]; subst.
    apply in_app_or in belongs as [belongs|belongs].
    + right. exists P, g, Y, Ts. repeat split; try assumption; [now left|].
      exists [Y], (flat_map tree_vars Ts). reflexivity.
    + apply in_flat_map in belongs as (T & child & belongs).
      apply Forall_forall with (x := T) in IH, branches; [|exact child|exact child].
      destruct (IH c branches belongs) as [object|(Q & h & Z & Ss & vertex & typed_Q & belongs_Q & pre & post & shape)].
      { now left. }
      right. exists Q, h, Z, Ss. repeat split; try assumption.
      * right. apply in_flat_map. now exists T.
      * destruct (in_split _ _ child) as (before & after & ->).
        exists (Y :: globe_vars P ++ flat_map tree_vars before ++ pre), (post ++ flat_map tree_vars after).
        cbn [tree_vars]. rewrite flat_map_app. cbn [flat_map app]. rewrite shape.
        now rewrite <- !app_assoc.
Qed.

Local Lemma vertex_roots_permutation T :
  exists rest, Permutation (tree_vars T) (map root (tree_vertices T) ++ rest).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - exists [X]. reflexivity.
  - assert (child_order : exists rest, Permutation (flat_map tree_vars Ts)
          (map root (flat_map tree_vertices Ts) ++ rest)).
    { induction IH as [|T Ts (rest & order) _ (tail & tail_order)].
      - exists []. reflexivity.
      - exists (rest ++ tail). cbn [flat_map]. rewrite map_app.
        etransitivity; [apply Permutation_app; eassumption|].
        rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_swap_app. }
    destruct child_order as (rest & order).
    exists (globe_vars P ++ rest). cbn [tree_vars tree_vertices root map app].
    apply perm_skip. etransitivity.
    + apply Permutation_app_head. exact order.
    + apply Permutation_app_swap_app.
Qed.

Local Lemma find_vertex_root Ts T :
  NoDup (map root Ts) -> In T Ts ->
  find (fun V => root V =? root T) Ts = Some T.
Proof.
  induction Ts as [|V Ts IH]; [intros _ []|].
  intros distinct [<-|inside]; cbn [find].
  - now rewrite Nat.eqb_refl.
  - inversion distinct as [|? ? absent tail]; subst.
    destruct (root V =? root T) eqn:same.
    + apply Nat.eqb_eq in same. exfalso. apply absent.
      rewrite same. now apply in_map.
    + now apply IH.
Qed.

Local Definition gap_at_vertex (T : tree) (base : option (list tm * tm)) : nat :=
  match base with
  | Some (_, var Y) =>
      match find (fun V => root V =? Y) (tree_vertices T) with
      | Some (Vertex _ g _ _) => g
      | _ => 0
      end
  | _ => 0
  end.

Local Lemma globe_cell_order D g Xs Z P c k h B t u :
  globular D g (maps Xs Z) P -> In c (globe_vars P) -> D c = cell k h B t u ->
  exists a b, t = var a /\ u = var b /\ h = g /\
    In a (globe_vars P) /\ In b (globe_vars P) /\ D a = B /\ D b = B /\
    occurs_after (globe_vars P) a c /\ occurs_after (globe_vars P) c b.
Proof.
  intros typed inside type.
  destruct (globular_local_faces _ _ _ _ typed c inside)
    as [bad|(A & a & b & cell_type & left & right & a_inside & b_inside & _)].
  { rewrite bad in type. discriminate. }
  destruct (proj1 (globular_declaration_order D g) _ _ typed c inside)
    as [bad|(A' & a' & b' & ordered_type & lo & hi)].
  { rewrite bad in type. discriminate. }
  rewrite cell_type in type, ordered_type.
  injection type as kind gap under start stop. subst k h B t u.
  injection ordered_type as under' start' stop'. subst A' a' b'.
  exists a, b. repeat split; assumption || reflexivity.
Qed.

Theorem pasting_label_order D xs :
  NoDup xs -> pasting D xs ->
  exists (position : nat -> nat) (gap : option (list tm * tm) -> nat),
    forall c k h B t u, In c xs -> D c = cell k h B t u ->
    exists a b, t = var a /\ u = var b /\ In a xs /\ In b xs /\ D a = B /\ D b = B /\
      position a < position c /\ position c < position b /\ gap (base_of (view (D c))) = h.
Proof.
  intros distinct (T & typed & permutation).
  assert (distinct_tree : NoDup (tree_vars T)).
  { eapply Permutation_NoDup; [apply Permutation_sym, permutation|exact distinct]. }
  assert (distinct_roots : NoDup (map root (tree_vertices T))).
  { destruct (vertex_roots_permutation T) as (rest & keep).
    apply Permutation_NoDup in keep; [|exact distinct_tree].
    now apply NoDup_app_remove_r in keep. }
  exists (fun x => length (tree_vars T) - declaration_rank (tree_vars T) x), (gap_at_vertex T).
  intros c k h B t u belongs type.
  apply (Permutation_in c (Permutation_sym permutation)) in belongs.
  destruct (planar_declaration_site D T c typed belongs)
    as [bad|(P & g & Y & Ts & vertex & globe & inside & pre & post & shape)].
  { rewrite bad in type. discriminate. }
  destruct (globe_cell_order D g _ _ P c k h B t u globe inside type)
    as (a & b & -> & -> & -> & a_inside & b_inside & left & right & lo & hi).
  exists a, b. repeat split; try assumption.
  - apply (Permutation_in a permutation). rewrite shape. apply in_or_app. right. apply in_or_app. now left.
  - apply (Permutation_in b permutation). rewrite shape. apply in_or_app. right. apply in_or_app. now left.
  - assert (after : occurs_after (tree_vars T) a c) by (rewrite shape; now apply occurs_after_app).
    pose proof (declaration_rank_after _ _ _ distinct_tree after).
    pose proof (declaration_rank_bounded (tree_vars T) a). lia.
  - assert (after : occurs_after (tree_vars T) c b) by (rewrite shape; now apply occurs_after_app).
    pose proof (declaration_rank_after _ _ _ distinct_tree after).
    pose proof (declaration_rank_bounded (tree_vars T) c). lia.
  - pose proof (proj1 (globe_bases D g) _ _ globe c inside) as base.
    rewrite base. cbn [view base_of]. unfold gap_at_vertex.
    exact (f_equal (fun v => match v with Some (Vertex _ gap _ _) => gap | _ => 0 end)
      (find_vertex_root _ _ distinct_roots vertex)).
Qed.
