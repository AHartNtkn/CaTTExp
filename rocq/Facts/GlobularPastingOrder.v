(* Thm 7. The globular declaration order of the surviving named entries. *)
From Stdlib Require Import Lia Sorting.Sorted.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import PastingDeclarationScope PastingOrder.
From CaTTExp.FreeStructure Require Import DeclarationOrder GlobeComplex GlobeOrder PlanarPieces.
Import ListNotations.

Lemma globular_pasting_order_permutation D xs order :
  globular_pasting_order D xs order -> Permutation order xs.
Proof.
  intros (T & _ & _ & perm & ->).
  etransitivity; [apply tree_declarations_permutation|exact perm].
Qed.

(* Traverse source, cells, then target at each dimension. This is the
   immediate-face order used by the directed complex. *)
Local Fixpoint face_walk (T : tree) : list nat :=
  match T with
  | Edge x => [x]
  | Vertex P _ y Ts => flat_map face_walk Ts ++ globe_vars P ++ [y]
  end.

Local Lemma face_walk_vertex P g y T :
  face_walk (Vertex P g y [T]) = face_walk T ++ globe_vars P ++ [y].
Proof. cbn [face_walk flat_map]. now rewrite app_nil_r. Qed.

Local Lemma face_walk_permutation T : Permutation (face_walk T) (tree_vars T).
Proof.
  induction T as [x|P g y T IH] using nested_tree_ind; [reflexivity|].
  cbn [face_walk tree_vars].
  transitivity (y :: flat_map face_walk T ++ globe_vars P).
  - rewrite app_assoc. rewrite <- (app_nil_r (flat_map face_walk T ++ globe_vars P)) at 2.
    symmetry. apply Permutation_middle.
  - apply perm_skip. transitivity (globe_vars P ++ flat_map face_walk T).
    + apply Permutation_app_comm.
    + apply Permutation_app_head.
      induction IH; cbn [flat_map]; [reflexivity|]. now apply Permutation_app.
Qed.

Local Lemma face_walk_to_root T : exists pre, face_walk T = pre ++ [root T].
Proof.
  destruct T as [x|P g y Ts]; [now exists []|].
  exists (flat_map face_walk Ts ++ globe_vars P). cbn [face_walk root]. now rewrite app_assoc.
Qed.

Inductive ends (D : look) (c a b : nat) : Prop :=
| map_ends : D c = maps [var a] (var b) -> ends D c a b
| cell_ends g A : D c = cell To g A (var a) (var b) -> ends D c a b.

Local Lemma ends_unique D c a b a' b' :
  ends D c a b -> ends D c a' b' -> a = a' /\ b = b'.
Proof. destruct 1; destruct 1; split; congruence. Qed.

Inductive face_step D : nat -> nat -> Prop :=
| step_to_cell a c b : ends D c a b -> face_step D a c
| step_from_cell a c b : ends D c a b -> face_step D c b.

Inductive face_chain D : nat -> list nat -> nat -> Prop :=
| chain_empty x : face_chain D x [] x
| chain_more x y ys z : face_step D x y -> face_chain D y ys z -> face_chain D x (y :: ys) z.

Local Lemma face_chain_app D x l y r z :
  face_chain D x l y -> face_chain D y r z -> face_chain D x (l ++ r) z.
Proof. induction 1; cbn; eauto using chain_more. Qed.

Local Lemma globe_starts_and_ends D g :
  (forall A P, globular D g A P -> exists x xs y, globe_vars P = x :: xs /\
    D x = A /\ D y = A /\ face_chain D x xs y) /\
  (forall A x Ps, globulars D g A x Ps ->
    exists y, D x = A -> D y = A /\ face_chain D x (tl (globe_vars (Glob x Ps))) y).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps start _ (y & finish). exists x, (tl (globe_vars (Glob x Ps))), y.
    destruct (finish start). repeat split; assumption || reflexivity.
  - intros A x. exists x. intros type. split; [exact type|constructor].
  - intros A x P y Ps _ (a & body & b & variables & first & last & local) y_type _ (z & tail).
    exists z. intros _. destruct (tail y_type) as [end_type rest]. split; [exact end_type|].
    change (face_chain D x (globe_vars P ++ globe_vars (Glob y Ps)) z).
    replace (globe_vars (Glob y Ps)) with (y :: tl (globe_vars (Glob y Ps))) by reflexivity.
    rewrite variables. cbn [app]. apply chain_more.
    + eapply step_to_cell, cell_ends. exact first.
    + apply (face_chain_app _ _ _ b); [exact local|].
      apply chain_more; [|exact rest]. eapply step_from_cell, cell_ends. exact last.
Qed.

Local Lemma face_walk_chain D T :
  unary_pasting T -> planar D T ->
  exists x xs, face_walk T = x :: xs /\ face_chain D x xs (root T).
Proof.
  induction 1 as [x|P g y T unary IH]; intros typed.
  - exists x, []. split; [reflexivity|constructor].
  - inversion typed as [|? ? ? ? _ _ globe branches]; subst.
    destruct (IH (Forall_inv branches)) as (x & xs & walk & chain).
    destruct (proj1 (globe_starts_and_ends D g) _ _ globe)
      as (a & body & b & variables & first & last & local).
    exists x, (xs ++ a :: body ++ [y]). split.
    + rewrite face_walk_vertex, walk, variables. reflexivity.
    + cbn [root]. apply (face_chain_app _ _ _ (root T)); [exact chain|].
      apply chain_more.
      * eapply step_to_cell, map_ends. exact first.
      * apply (face_chain_app _ _ _ b); [exact local|].
        apply chain_more; [|constructor]. eapply step_from_cell, map_ends. exact last.
Qed.

Local Lemma occurs_after_extend_right order after x y :
  occurs_after order x y -> occurs_after (order ++ after) x y.
Proof. exact (occurs_after_app order [] after x y). Qed.

Local Lemma between_faces a mid b c : In c mid ->
  occurs_after (a :: mid ++ [b]) a c /\ occurs_after (a :: mid ++ [b]) c b.
Proof.
  intros present. apply in_split in present as (pre & post & ->).
  split.
  - exists [], pre, (post ++ [b]). cbn [app]. now rewrite <- app_assoc.
  - exists (a :: pre), post, []. cbn [app]. now rewrite <- app_assoc.
Qed.

Local Lemma face_walk_oriented D T : unary_pasting T -> planar D T ->
  forall c, In c (face_walk T) -> D c = star \/
  exists a b, ends D c a b /\ occurs_after (face_walk T) a c /\ occurs_after (face_walk T) c b.
Proof.
  induction 1 as [x|P g y T unary IH]; intros typed c present.
  - cbn [face_walk] in present. destruct present as [<-|[]].
    left. exact (planar_root _ _ typed).
  - inversion typed as [|? ? ? ? output _ globe branches]; subst.
    rewrite face_walk_vertex in *. apply in_app_or in present as [child|present].
    + destruct (IH (Forall_inv branches) c child) as [type|(a & b & boundary & from & to)]; [now left|].
      right. exists a, b. repeat split; try assumption; now apply occurs_after_extend_right.
    + apply in_app_or in present as [local|[<-|[]]]; [|now left].
      right. destruct (proj1 (globular_declaration_order D g) _ _ globe c local)
        as [type|(A & a & b & type & from & to)].
      * exists (root T), y. split; [now apply map_ends|].
        destruct (face_walk_to_root T) as (pre & shape). rewrite shape, <- app_assoc. cbn [app].
        destruct (between_faces (root T) _ y c local) as [from to].
        apply (occurs_after_app _ pre []) in from, to.
        now rewrite app_nil_r in from, to.
      * exists a, b. split; [exact (cell_ends D c a b g A type)|]. split; now apply occurs_after_app.
Qed.

Local Lemma face_walk_step_rank D T a b :
  unary_pasting T -> planar D T -> NoDup (face_walk T) ->
  In a (face_walk T) -> In b (face_walk T) -> face_step D a b ->
  declaration_rank (face_walk T) b < declaration_rank (face_walk T) a.
Proof.
  intros unary typed distinct a_inside b_inside step.
  destruct step as [a c b edge|a c b edge].
  - destruct (face_walk_oriented D T unary typed c b_inside)
      as [bad|(a' & b' & edge' & from & to)].
    + destruct edge; congruence.
    + destruct (ends_unique _ _ _ _ _ _ edge edge') as [<- <-]. now apply declaration_rank_after.
  - destruct (face_walk_oriented D T unary typed c a_inside)
      as [bad|(a' & b' & edge' & from & to)].
    + destruct edge; congruence.
    + destruct (ends_unique _ _ _ _ _ _ edge edge') as [<- <-]. now apply declaration_rank_after.
Qed.

Local Lemma face_chain_sorted D rank x xs y : face_chain D x xs y ->
  (forall a b, In a (x :: xs) -> In b (x :: xs) -> face_step D a b -> rank b < rank a) ->
  StronglySorted (fun a b => rank b < rank a) (x :: xs).
Proof.
  induction 1 as [x|x z zs y edge tail IH]; intros monotone.
  - repeat constructor.
  - specialize (IH (fun a b ha hb => monotone a b (or_intror ha) (or_intror hb))).
    constructor; [exact IH|].
    assert (first : rank z < rank x) by (apply monotone; [now left|now right; left|exact edge]).
    inversion IH as [|? ? _ intervals]; subst.
    constructor; [exact first|]. eapply Forall_impl; [|exact intervals]. cbn. intros a higher. lia.
Qed.

Local Lemma rank_sort_unique (rank : nat -> nat) xs ys :
  StronglySorted (fun a b => rank b < rank a) xs ->
  StronglySorted (fun a b => rank b < rank a) ys -> Permutation xs ys -> xs = ys.
Proof.
  intros sorted. revert ys. induction sorted as [|x xs sorted IH lower]; intros ys other perm.
  - now apply Permutation_nil in perm.
  - destruct ys as [|y ys]; [symmetry in perm; now apply Permutation_nil in perm|].
    inversion other as [|? ? remaining upper]; subst.
    destruct (Nat.eq_dec x y) as [->|different].
    + f_equal. apply IH; [exact remaining|now apply Permutation_cons_inv in perm].
    + exfalso. apply Forall_forall with (x := y) in lower.
      * apply Forall_forall with (x := x) in upper; [lia|].
        assert (present : In x (x :: xs)) by now left.
        apply (Permutation_in x perm) in present. destruct present; congruence.
      * assert (present : In y (y :: ys)) by now left.
        apply (Permutation_in y (Permutation_sym perm)) in present. destruct present; congruence.
Qed.

Local Lemma face_walk_unique D S T :
  unary_pasting S -> unary_pasting T -> planar D S -> planar D T ->
  NoDup (face_walk S) -> Permutation (face_walk S) (face_walk T) -> face_walk S = face_walk T.
Proof.
  intros unary_S unary_T typed_S typed_T distinct perm.
  pose (rank := declaration_rank (face_walk S)).
  assert (monotone : forall a b, In a (face_walk S) -> In b (face_walk S) ->
    face_step D a b -> rank b < rank a) by (intros a b ha hb edge; eapply face_walk_step_rank; eassumption).
  apply (rank_sort_unique rank); [| |exact perm].
  - destruct (face_walk_chain D S unary_S typed_S) as (head & tail & shape & chain).
    rewrite shape in monotone |- *. exact (face_chain_sorted D rank head tail (root S) chain monotone).
  - destruct (face_walk_chain D T unary_T typed_T) as (head & tail & shape & chain).
    rewrite shape in perm |- *. eapply face_chain_sorted; [exact chain|].
    intros a b ha hb edge. apply monotone; [| |exact edge].
    + exact (Permutation_in _ (Permutation_sym perm) ha).
    + exact (Permutation_in _ (Permutation_sym perm) hb).
Qed.

(* The base points cut a globe into its successive higher-dimensional
   globes. The first cut in either of two equal lists is the same. *)
Local Lemma same_first_cut (is_cut : nat -> Prop) xs ys a b tail rest :
  Forall (fun x => ~ is_cut x) xs -> Forall (fun x => ~ is_cut x) ys ->
  is_cut a -> is_cut b -> xs ++ a :: tail = ys ++ b :: rest ->
  xs = ys /\ a = b /\ tail = rest.
Proof.
  intros no_x. revert ys. induction no_x as [|x xs not_x no_x IH];
    intros ys no_y at_a at_b shape; destruct no_y as [|y ys not_y no_y]; cbn [app] in shape.
  - now injection shape as -> ->.
  - injection shape as -> _. contradiction.
  - injection shape as -> _. contradiction.
  - injection shape as -> shape. destruct (IH _ no_y at_a at_b shape) as (-> & -> & ->).
    repeat split; reflexivity.
Qed.

Local Lemma globe_above_base D g A P : globular D g A P ->
  Forall (fun c => levels A <= levels (D c)) (globe_vars P).
Proof.
  intros typed. apply Forall_forall. intros c inside.
  destruct (globular_local_faces D g A P typed c inside)
    as [type|(B & a & b & type & _ & _ & _ & _ & below)]; rewrite type; cbn [levels]; lia.
Qed.

Local Lemma subglobe_above_base D g A x y P :
  globular D g (cell To g A (var x) (var y)) P ->
  Forall (fun c => D c <> A) (globe_vars P).
Proof.
  intros typed. apply globe_above_base in typed. eapply Forall_impl; [|exact typed].
  cbn [levels]. intros c above same. rewrite same in above. lia.
Qed.

Local Lemma globe_vars_start P : exists x xs, globe_vars P = x :: xs.
Proof. destruct P as [x Ps]. now exists x, (tl (globe_vars (Glob x Ps))). Qed.

Local Lemma globe_start_type D g A P x xs :
  globular D g A P -> globe_vars P = x :: xs -> D x = A.
Proof.
  destruct 1 as [A y Ps type _]. cbn [globe_vars]. intros [= <-]. exact type.
Qed.

Local Lemma globe_vars_rigid D g :
  (forall A P, globular D g A P ->
    forall h Q, globular D h A Q -> globe_vars P = globe_vars Q -> P = Q) /\
  (forall A x Ps, globulars D g A x Ps ->
    forall h Qs, globulars D h A x Qs ->
    globe_vars (Glob x Ps) = globe_vars (Glob x Qs) -> Ps = Qs).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps _ _ IH h Q typed equal. destruct typed as [A y Qs _ next].
    change (x :: tl (globe_vars (Glob x Ps)) = y :: tl (globe_vars (Glob y Qs))) in equal.
    assert (x = y) by now injection equal. subst y. f_equal. exact (IH h Qs next equal).
  - intros A x h Qs then_ equal. destruct then_ as [|A x Q y Qs nested type tail]; [reflexivity|].
    destruct (globe_vars_start Q) as (z & zs & first).
    change ([x] = x :: globe_vars Q ++ globe_vars (Glob y Qs)) in equal. rewrite first in equal. discriminate.
  - intros A x P y Ps nested IH target _ tail_IH h Qs other same.
    destruct other as [|A x Q z Qs other_nested other_target other_tail].
    { destruct (globe_vars_start P) as (a & body & first).
      change (x :: globe_vars P ++ globe_vars (Glob y Ps) = [x]) in same. rewrite first in same. discriminate. }
    change (x :: globe_vars P ++ y :: tl (globe_vars (Glob y Ps)) =
      x :: globe_vars Q ++ z :: tl (globe_vars (Glob z Qs))) in same.
    injection same as cuts.
    destruct (same_first_cut (fun c => D c = A) _ _ _ _ _ _
      (subglobe_above_base _ _ _ _ _ _ nested) (subglobe_above_base _ _ _ _ _ _ other_nested)
      target other_target cuts) as (same_body & <- & same_tail).
    destruct (globe_vars_start P) as (a & body & start).
    assert (start_Q : globe_vars Q = a :: body) by now rewrite <- same_body.
    pose proof (globe_start_type _ _ _ _ _ _ nested start) as type_P.
    pose proof (globe_start_type _ _ _ _ _ _ other_nested start_Q) as type_Q.
    assert (g = h) by congruence. subst h.
    assert (P = Q) by exact (IH g Q other_nested same_body). subst Q. f_equal. apply (tail_IH g _ other_tail).
    exact (f_equal (cons y) same_tail).
Qed.

Local Lemma globe_not_objects D g A P :
  globular D g A P -> A <> star -> Forall (fun c => D c <> star) (globe_vars P).
Proof.
  intros typed non_object. apply Forall_forall. intros c member.
  destruct (globular_local_faces D g A P typed c member) as [eq|(B & a & b & eq & _)];
    rewrite eq; congruence.
Qed.

Local Lemma face_walk_declarations_rigid D S T :
  unary_pasting S -> unary_pasting T -> planar D S -> planar D T ->
  face_walk S = face_walk T -> tree_declarations S = tree_declarations T.
Proof.
  intros unary_S. revert T.
  induction unary_S as [x|P g y S unary_S IH]; intros T unary_T typed_S typed_T same;
    inversion unary_T as [z|Q h z T' unary_T']; subst T; clear unary_T.
  - cbn [face_walk tree_declarations] in *. exact same.
  - rewrite face_walk_vertex in same. cbn [face_walk] in same.
    destruct (face_walk_to_root T') as (pre & walk). rewrite walk in same.
    apply (f_equal (@length nat)) in same. rewrite !length_app in same. cbn [length] in same. lia.
  - rewrite face_walk_vertex in same. cbn [face_walk] in same.
    destruct (face_walk_to_root S) as (pre & walk). rewrite walk in same.
    apply (f_equal (@length nat)) in same. rewrite !length_app in same. cbn [length] in same. lia.
  - inversion typed_S as [|? ? ? ? type_S _ globe_S branches_S]; subst.
    inversion typed_T as [|? ? ? ? type_T _ globe_T branches_T]; subst.
    assert (typed_child_S := Forall_inv branches_S).
    assert (typed_child_T := Forall_inv branches_T).
    destruct (face_walk_to_root S) as (pre & walk_S).
    destruct (face_walk_to_root T') as (post & walk_T).
    rewrite !face_walk_vertex, !app_assoc in same.
    apply app_inj_tail in same as [before <-].
    apply (f_equal (@rev nat)) in before. rewrite walk_S, walk_T, !rev_app_distr in before.
    cbn [rev app] in before.
    assert (no_S : Forall (fun c => ~ D c = star) (rev (globe_vars P))).
    { apply Forall_rev. eapply globe_not_objects; [exact globe_S|discriminate]. }
    assert (no_T : Forall (fun c => ~ D c = star) (rev (globe_vars Q))).
    { apply Forall_rev. eapply globe_not_objects; [exact globe_T|discriminate]. }
    destruct (same_first_cut (fun c => D c = star) _ _ _ _ _ _ no_S no_T
      (planar_root _ _ typed_child_S) (planar_root _ _ typed_child_T) before)
      as (same_globes & roots & prefixes).
    apply (f_equal (@rev nat)) in same_globes, prefixes. rewrite !rev_involutive in same_globes, prefixes.
    assert (same_child : face_walk S = face_walk T') by now rewrite walk_S, walk_T, roots, prefixes.
    specialize (IH T' unary_T' typed_child_S typed_child_T same_child).
    assert (same_globe : P = Q).
    { eapply (proj1 (globe_vars_rigid D g)); [exact globe_S| |exact same_globes].
      cbn [map] in globe_T |- *. rewrite roots. exact globe_T. }
    subst Q. cbn [tree_declarations flat_map]. now rewrite !app_nil_r, IH.
Qed.

Local Lemma globular_lookup_on D E g :
  (forall A P, globular D g A P ->
    (forall x, In x (globe_vars P) -> D x = E x) -> globular E g A P) /\
  (forall A x Ps, globulars D g A x Ps ->
    (forall c, In c (globe_vars (Glob x Ps)) -> D c = E c) -> globulars E g A x Ps).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps type _ tail agrees. constructor; [rewrite <- agrees; [exact type|now left]|auto].
  - intros. constructor.
  - intros A x P y Ps _ inner type _ tail agrees. constructor.
    + apply inner. intros c inside. apply agrees, local_faces_cons. now right; left.
    + rewrite <- agrees; [exact type|]. apply local_faces_cons. right. right. now left.
    + apply tail. intros c inside. apply agrees, local_faces_cons. now right; right.
Qed.

Local Lemma unary_planar_lookup_on D E T : unary_pasting T -> planar D T ->
  (forall x, In x (tree_vars T) -> D x = E x) -> planar E T.
Proof.
  induction 1 as [x|P g y T unary IH]; intros typed agrees.
  - constructor. rewrite <- agrees; [exact (planar_root _ _ typed)|now left].
  - inversion typed as [|? ? ? ? type within local branches]; subst.
    constructor; [rewrite <- agrees; [exact type|now left]|exact within| |].
    + eapply (proj1 (globular_lookup_on D E g)); [exact local|].
      intros c inside. apply agrees. right. apply in_or_app. now left.
    + constructor; [|constructor]. apply IH; [exact (Forall_inv branches)|].
      intros c inside. apply agrees. right. apply in_or_app. right.
      apply in_flat_map. exists T. now split; [left|].
Qed.

Theorem globular_pasting_order_unique D E xs first second :
  NoDup xs -> (forall x, In x xs -> D x = E x) ->
  globular_pasting_order D xs first -> globular_pasting_order E xs second -> first = second.
Proof.
  intros distinct agrees (S & unary_S & typed_S & names_S & ->) (T & unary_T & typed_T & names_T & ->).
  assert (typed_T_D : planar D T).
  { eapply unary_planar_lookup_on; [exact unary_T|exact typed_T|].
    intros x inside. symmetry. apply agrees. exact (Permutation_in x names_T inside). }
  assert (S_keep : Permutation (face_walk S) xs) by (etransitivity; [apply face_walk_permutation|exact names_S]).
  assert (T_keep : Permutation (face_walk T) xs) by (etransitivity; [apply face_walk_permutation|exact names_T]).
  apply (face_walk_declarations_rigid D); try assumption. apply (face_walk_unique D); try assumption.
  - eapply Permutation_NoDup; [symmetry; exact S_keep|exact distinct].
  - etransitivity; [exact S_keep|symmetry; exact T_keep].
Qed.
