(* The named stream of a unary kernel tree follows (pss), (pse), (psd), (ps). *)
From CaTTExp.Kernel Require Import PastingRules.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.
From CaTTExp.Facts Require Import PastingDeclarationScope.
Import ListNotations.

Local Lemma fresh_in_prefix (x : nat) pre post : NoDup (pre ++ x :: post) -> ~ In x pre.
Proof.
  intros distinct inside. apply (NoDup_remove_2 pre post x distinct). apply in_or_app. now left.
Qed.

Local Lemma attachment_nonstar g A x y : attached_type g A x y <> star.
Proof. destruct A; discriminate. Qed.

Local Lemma attached_type_for_cell g A x y :
  A <> star -> attached_type g A x y = cell To g A (var x) (var y).
Proof. destruct A; cbn [attached_type]; congruence. Qed.

Local Lemma globe_pasting_rules D g : g <= 1 ->
  (forall A P, globular D g A P ->
    forall pre B x y, A = attached_type g B x y ->
    named_dangling D pre x B (active_gap B g) -> D y = B -> NoDup (pre ++ y :: globe_declarations P) ->
    exists f, named_dangling D (pre ++ y :: globe_declarations P) f A (Some g)) /\
  (forall A x Ps, globulars D g A x Ps -> A <> star ->
    forall pre, named_dangling D pre x A (Some g) ->
    NoDup (pre ++ tl (globe_declarations (Glob x Ps))) ->
    exists y, named_dangling D (pre ++ tl (globe_declarations (Glob x Ps))) y A (Some g)).
Proof.
  intros gap. apply (local_globular_mutind D g).
  - intros A f Ps type _ tail pre B x y -> before target distinct.
    change (NoDup (pre ++ y :: f :: tl (globe_declarations (Glob f Ps)))) in distinct.
    assert (fresh_y : ~ In y pre) by (eapply fresh_in_prefix; exact distinct).
    assert (fresh_f : ~ In f (pre ++ [y])).
    { eapply fresh_in_prefix. rewrite <- app_assoc. exact distinct. }
    pose proof (named_pse D pre x B y f g before gap target type fresh_y fresh_f) as attached.
    destruct (tail (attachment_nonstar g B x y) _ attached) as (z & after).
    + rewrite <- app_assoc. exact distinct.
    + exists z. rewrite <- app_assoc in after. exact after.
  - intros A x _ pre dangling distinct. exists x. now rewrite app_nil_r.
  - intros A x P y Ps _ inside type _ tail nonstar pre dangling distinct.
    change (NoDup (pre ++ y :: globe_declarations P ++ tl (globe_declarations (Glob y Ps)))) in distinct.
    change (exists z, named_dangling D
      (pre ++ y :: globe_declarations P ++ tl (globe_declarations (Glob y Ps))) z A (Some g)).
    set (attached := (pre ++ y :: globe_declarations P)).
    assert (whole : attached ++ tl (globe_declarations (Glob y Ps)) =
      pre ++ y :: globe_declarations P ++ tl (globe_declarations (Glob y Ps))).
    { unfold attached. rewrite <- app_assoc. reflexivity. }
    rewrite <- whole in distinct |- *.
    assert (fresh : NoDup attached) by (eapply NoDup_app_remove_r; exact distinct).
    assert (higher : cell To g A (var x) (var y) = attached_type g A x y) by now rewrite attached_type_for_cell.
    assert (selected : active_gap A g = Some g) by (destruct A; cbn [active_gap]; congruence).
    assert (before : named_dangling D pre x A (active_gap A g)) by now rewrite selected.
    destruct (inside pre A x y higher before type fresh) as (f & after).
    rewrite higher in after. apply tail; [exact nonstar| |exact distinct].
    rewrite <- selected. exact (named_psd D attached f A x y g after).
Qed.

Local Lemma unary_tree_dangling D T :
  unary_pasting T -> planar D T -> NoDup (tree_declarations T) ->
  named_dangling D (tree_declarations T) (root T) star None.
Proof.
  induction 1 as [x|P g y T unary IH]; intros typed distinct.
  - constructor. exact (planar_root _ _ typed).
  - inversion typed as [|? ? ? ? output gap globe branches]; subst.
    cbn [tree_declarations flat_map root] in distinct |- *. rewrite app_nil_r in distinct |- *.
    assert (before : named_dangling D (tree_declarations T) (root T) star None).
    { apply IH; [exact (Forall_inv branches)|]. eapply NoDup_app_remove_r. exact distinct. }
    destruct (proj1 (globe_pasting_rules D g gap) _ _ globe (tree_declarations T) star (root T) y
      eq_refl before output distinct) as (f & after).
    exact (named_psd D _ f star (root T) y g after).
Qed.

Theorem globular_pasting_order_follows_rules D xs order :
  NoDup xs -> globular_pasting_order D xs order -> named_ps D order.
Proof.
  intros distinct (T & unary & typed & names & ->).
  exists (root T). apply unary_tree_dangling; [exact unary|exact typed|].
  eapply Permutation_NoDup; [|exact distinct].
  symmetry. etransitivity; [apply tree_declarations_permutation|exact names].
Qed.

(* Completing a branch appends one pair to the outer list of a globe. *)
Local Fixpoint globe_end_from x (branches : list (globe * nat)) :=
  match branches with
  | [] => x
  | (_, y) :: rest => globe_end_from y rest
  end.

Local Definition globe_end P :=
  match P with Glob x branches => globe_end_from x branches end.

Local Definition append_branch P Q y :=
  match P with Glob x branches => Glob x (branches ++ [(Q, y)]) end.

Local Lemma globulars_append_branch D g A x branches Q y :
  globulars D g A x branches ->
  globular D g (cell To g A (var (globe_end_from x branches)) (var y)) Q ->
  D y = A -> globulars D g A x (branches ++ [(Q, y)]).
Proof.
  intros typed. induction typed; cbn [app globe_end_from]; intros child target.
  - constructor; [exact child|exact target|constructor].
  - constructor; [assumption|assumption|now apply IHtyped].
Qed.

Local Lemma append_branch_typed D g A P Q y :
  globular D g A P ->
  globular D g (cell To g A (var (globe_end P)) (var y)) Q ->
  D y = A -> globular D g A (append_branch P Q y).
Proof.
  destruct 1. cbn [append_branch globe_end]. intros child target.
  constructor; [assumption|now apply globulars_append_branch].
Qed.

Local Lemma append_branch_end P Q y : globe_end (append_branch P Q y) = y.
Proof.
  destruct P as [x branches]. cbn [append_branch globe_end].
  revert x. induction branches as [|[R z] branches IH]; intros x; [reflexivity|apply IH].
Qed.

Local Lemma append_branch_declarations P Q y :
  globe_declarations (append_branch P Q y) = globe_declarations P ++ y :: globe_declarations Q.
Proof.
  destruct P as [x branches]. cbn [append_branch].
  revert x. induction branches as [|[R z] branches IH]; intros x.
  - cbn [app globe_declarations]. now rewrite app_nil_r.
  - change (x :: z :: globe_declarations R ++ tl (globe_declarations (Glob z (branches ++ [(Q, y)]))) =
      x :: z :: ((globe_declarations R ++ tl (globe_declarations (Glob z branches))) ++ y :: globe_declarations Q)).
    pose proof (f_equal (@tl nat) (IH z)) as suffix.
    change (tl (globe_declarations (Glob z (branches ++ [(Q, y)]))) =
      tl (globe_declarations (Glob z branches)) ++ y :: globe_declarations Q) in suffix.
    now rewrite suffix, app_assoc.
Qed.

(* The open branch contains exactly the unmatched (pse) steps. *)
Inductive partial_globe D g : ty -> list nat -> nat -> ty -> Prop :=
| partial_globe_base A P :
    globular D g A P -> partial_globe D g A (globe_declarations P) (globe_end P) A
| partial_globe_branch A P y more f B :
    globular D g A P -> D y = A ->
    partial_globe D g (cell To g A (var (globe_end P)) (var y)) more f B ->
    partial_globe D g A (globe_declarations P ++ y :: more) f B.

Local Lemma partial_globe_extend D g A order x B :
  partial_globe D g A order x B ->
  forall y f, B <> star -> D y = B -> D f = attached_type g B x y ->
  partial_globe D g A (order ++ [y; f]) f (attached_type g B x y).
Proof.
  induction 1 as [A P typed|A P z more x B typed target progress IH]; intros y f nonstar type_y type_f.
  - change (partial_globe D g A (globe_declarations P ++ y :: [f]) f (attached_type g A (globe_end P) y)).
    constructor; [exact typed|exact type_y|].
    rewrite attached_type_for_cell in type_f |- * by exact nonstar.
    apply (partial_globe_base D g _ (Glob f [])).
    constructor; [exact type_f|constructor].
  - rewrite <- app_assoc. change (partial_globe D g A (globe_declarations P ++ z :: (more ++ [y; f])) f
      (attached_type g B x y)). constructor; [exact typed|exact target|now apply IH].
Qed.

Local Lemma partial_globe_descend D g A order f F :
  partial_globe D g A order f F ->
  forall B x y, F = attached_type g B x y ->
  partial_globe D g A order y B \/
  (F = A /\ exists P, globular D g A P /\ order = globe_declarations P).
Proof.
  induction 1 as [A P typed|A P z more f F typed target progress IH]; intros B x y same.
  - right. split; [reflexivity|now exists P].
  - destruct (IH B x y same) as [inside|(outer & Q & typed_Q & ->)].
    + left. now constructor.
    + left. rewrite outer in same.
      assert (nonstar : B <> star) by (intros ->; discriminate).
      rewrite attached_type_for_cell in same by exact nonstar.
      assert (B = A) by congruence. assert (y = z) by congruence. subst B y.
      pose proof (partial_globe_base D g A _
        (append_branch_typed D g A P Q z typed typed_Q target)) as closed.
      now rewrite append_branch_declarations, append_branch_end in closed.
Qed.

Local Lemma partial_globe_nonstar D g A order x B :
  partial_globe D g A order x B -> A <> star -> B <> star.
Proof.
  induction 1 as [A P typed|A P y more f B typed target progress IH]; intros nonstar.
  - exact nonstar.
  - apply IH. discriminate.
Qed.

Inductive tree_progress D : list nat -> nat -> ty -> option nat -> Prop :=
| tree_progress_closed T : unary_pasting T -> planar D T ->
    tree_progress D (tree_declarations T) (root T) star None
| tree_progress_open T y g more f A : unary_pasting T -> planar D T ->
    D y = star -> g <= 1 -> A <> star ->
    partial_globe D g (maps [var (root T)] (var y)) more f A ->
    tree_progress D (tree_declarations T ++ y :: more) f A (Some g).

Local Lemma tree_progress_extend D prefix x A y f g :
  tree_progress D prefix x A (active_gap A g) ->
  g <= 1 -> D y = A -> D f = attached_type g A x y ->
  tree_progress D (prefix ++ [y; f]) f (attached_type g A x y) (Some g).
Proof.
  intros progress gap target type_f.
  inversion progress as [T unary typed|T z h more a B unary typed type_z within nonstar opened]; subst prefix x.
  - assert (start_type : A = star) by congruence. rewrite start_type in target, type_f.
    apply (tree_progress_open D T y g [f]); try assumption; [apply attachment_nonstar|].
    apply (partial_globe_base D g _ (Glob f [])).
    constructor; [exact type_f|constructor].
  - subst B. assert (h = g) by (destruct A; cbn [active_gap] in *; congruence). subst h.
    rewrite <- app_assoc. change (tree_progress D (tree_declarations T ++ z :: (more ++ [y; f])) f
      (attached_type g A a y) (Some g)).
    apply tree_progress_open; try assumption; [apply attachment_nonstar|].
    apply partial_globe_extend; assumption.
Qed.

Local Lemma tree_progress_descend D order f A x y g :
  tree_progress D order f (attached_type g A x y) (Some g) ->
  tree_progress D order y A (active_gap A g).
Proof.
  inversion 1 as [|T z ? more ? ? unary typed target gap nonstar opened]; subst.
  destruct (partial_globe_descend _ _ _ _ _ _ opened A x y eq_refl) as [inside|(outer & Q & typed_Q & ->)].
  - assert (nonstar_A : A <> star) by (eapply partial_globe_nonstar; [exact inside|discriminate]).
    assert (selected : active_gap A g = Some g) by (destruct A; cbn [active_gap]; congruence).
    rewrite selected. now apply tree_progress_open.
  - destruct A; cbn [attached_type] in outer; try discriminate.
    assert (y = z) by congruence. subst y.
    change (tree_progress D (tree_declarations T ++ z :: globe_declarations Q) (root (Vertex Q g z [T])) star None).
    replace (tree_declarations T ++ z :: globe_declarations Q) with (tree_declarations (Vertex Q g z [T])).
    + apply tree_progress_closed; [now constructor|].
      constructor; [exact target|exact gap|exact typed_Q|].
      constructor; [exact typed|constructor].
    + cbn [tree_declarations flat_map]. now rewrite app_nil_r.
Qed.

Local Lemma named_dangling_tree_progress D order x A gap :
  named_dangling D order x A gap -> tree_progress D order x A gap.
Proof.
  induction 1.
  - change (tree_progress D (tree_declarations (Edge x)) (root (Edge x)) star None).
    constructor; [constructor|now constructor].
  - now apply tree_progress_extend.
  - eapply (tree_progress_descend D order f A x y g); eassumption.
Qed.

Theorem named_ps_gives_globular_pasting_order D order :
  named_ps D order -> globular_pasting_order D order order.
Proof.
  intros (x & dangling). apply named_dangling_tree_progress in dangling.
  inversion dangling as [T unary typed|]; subst.
  exists T. split; [exact unary|]. split; [exact typed|]. split; [|reflexivity].
  symmetry. apply tree_declarations_permutation.
Qed.

Theorem named_ps_nodup D order : named_ps D order -> NoDup order.
Proof.
  intros (x & dangling). induction dangling as [|prefix x A y f g _ distinct _ _ _ fresh_y fresh_f|].
  - constructor; [simpl; tauto|constructor].
  - assert (snoc : forall (pre : list nat) z, NoDup pre -> ~ In z pre -> NoDup (pre ++ [z])).
    { intros pre z unique fresh. apply NoDup_app; [exact unique| |].
      - constructor; [simpl; tauto|constructor].
      - intros w inside [<-|[]]. contradiction. }
    change (NoDup (prefix ++ [y] ++ [f])). rewrite app_assoc.
    apply snoc; [now apply snoc|exact fresh_f].
  - assumption.
Qed.

Theorem globular_pasting_order_iff_named_ps D xs order :
  NoDup xs ->
  (globular_pasting_order D xs order <-> Permutation order xs /\ named_ps D order).
Proof.
  intros distinct. split.
  - intros ordered. split.
    + destruct ordered as (T & _ & _ & names & ->).
      etransitivity; [apply tree_declarations_permutation|exact names].
    + now apply (globular_pasting_order_follows_rules D xs order).
  - intros (names & rules). apply named_ps_gives_globular_pasting_order in rules.
    destruct rules as (T & unary & typed & ordered & shape).
    exists T. split; [exact unary|]. split; [exact typed|]. split; [|exact shape].
    now transitivity order.
Qed.
