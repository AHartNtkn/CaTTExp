(* The operation case of the planar condition does not depend on the order of Γ₀.

   Core/PlanarTree.v's [op_case] reads Γ₀ through its objects and its nodes
   (X⃗ ▸ Y) only. A renaming f of the variables (injective) that permutes the
   objects and the nodes, sending a node n : (X⃗ ▸ Y) to f n : (f X⃗ ▸ f Y),
   gives the same answer, and the tree, its leaves and its root are carried by f
   ([total_free], [op_case_free]). This is what the rule needs when the term
   lists Γ₀ in Δ's order, which the rule does when a map of several inputs is left
   (Core/Contract.v, [arranged]; repair E of notes/planar-order-of-gamma0.md).

   The one fact about Γ₀ used besides the permutation: the output of every node is
   an object, which holds in a context (the type (X⃗ ▸ y) asks y : ⋆).

   Also coh_case, the coherence case between two maps ([coh_case_free]): the
   values of map terms are carried by the renaming ([value_free], with planar
   substitution and nested operation-case coherences). And cell_case, cells at
   one vertex in a chain ([cell_case_free]): the cells are permuted too, and
   the chain is found the same way because Core/PlanarTree.v's cell_case now
   refuses a node that is the source of two cells (before, [find] picked one of
   them by the order of the cells). Its check that no node is the target of two
   cells (which makes the case its own dual, Core/ContractDualPlanarCases.v) is
   kept the same way ([uniqt_free]).

   Not here: that the reordering of Γ₀ the rule does (by keep, with the variables
   renamed) gives the hypotheses of these theorems (the objects, nodes and cells
   permuted, node_io carried by f, lookup carried by the renaming); they are
   stated as hypotheses. And word_case: it depends on the order through
   the CaTT context it builds, which it puts in pasting order
   (PasteOrder.canonical); that this makes it independent of the order of Γ₀
   is not proved here. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp Require Import Core.Syntax Core.Contract Core.Multimap Core.PlanarTree.
Import ListNotations.

Local Abbreviation node := (nat * (list nat * nat))%type.

(* The tree of a list of objects and a list of nodes, as Generic.total computes it *)
Section Data.
Variables (os : list nat) (ns : list node).
Definition a_producer (x : nat) := find (fun '(_, (_, y)) => Nat.eqb x y) ns.
Fixpoint a_grow (fuel : nat) (x : nat) : option tr := match fuel with 0 => None | S fu =>
  match a_producer x with
  | None => Some Lf
  | Some (n, (xs, _)) => option_map (Nd n) (all_some (map (a_grow fu) xs)) end end.
Fixpoint a_leaves (fuel : nat) (x : nat) : list nat := match fuel with 0 => [] | S fu =>
  match a_producer x with None => [x] | Some (_, (xs, _)) => flat_map (a_leaves fu) xs end end.
Definition a_inputs := flat_map (fun '(_, (xs, _)) => xs) ns.
Definition a_outputs := map (fun '(_, (_, y)) => y) ns.
Definition a_linear := forallb (fun x => Nat.leb (count x a_inputs) 1 && Nat.leb (count x a_outputs) 1) os.
Definition a_total : option (tr * list nat * nat) :=
  if negb a_linear then None else
  match filter (fun x => negb (mem x a_inputs)) os with
  | [z] => let fu := S (length ns) in
      match a_grow fu z with
      | Some t => let ls := a_leaves fu z in
          if Nat.eqb (length (tr_nodes t)) (length ns) && forallb (fun x => mem x ls || mem x a_outputs) os then Some (t, ls, z) else None
      | None => None end
  | _ => None end.
End Data.

Section Same.
Context {K : Type} (view_ : K -> option mm_name).
Lemma filter_all {A} (l : list A) : filter (fun _ => true) l = l. Proof. induction l; cbn; congruence. Qed.
Lemma nodes_nil G : Generic.nodes view_ G [] = Generic.all_nodes view_ G.
Proof. unfold Generic.nodes. rewrite <- (filter_all (Generic.all_nodes view_ G)) at 2. apply filter_ext. now intros [i ?]. Qed.
Lemma producer_as G x : Generic.producer view_ G [] x = a_producer (Generic.all_nodes view_ G) x.
Proof. unfold Generic.producer, a_producer. now rewrite nodes_nil. Qed.
Lemma grow_as G fuel x : Generic.grow view_ G [] fuel x = a_grow (Generic.all_nodes view_ G) fuel x.
Proof.
  revert x; induction fuel as [|fu IH]; intros x; cbn; [reflexivity|]. rewrite producer_as.
  destruct (a_producer _ x) as [[n [xs y]]|]; [|reflexivity]. f_equal. f_equal. apply map_ext. exact IH.
Qed.
Lemma leaves_as G fuel x : Generic.leaves_of view_ G [] fuel x = a_leaves (Generic.all_nodes view_ G) fuel x.
Proof.
  revert x; induction fuel as [|fu IH]; intros x; cbn; [reflexivity|]. rewrite producer_as.
  destruct (a_producer _ x) as [[n [xs y]]|]; [|reflexivity]. apply flat_map_ext. exact IH.
Qed.
Theorem total_as G : Generic.total view_ G [] = a_total (Generic.objs G) (Generic.all_nodes view_ G).
Proof.
  unfold Generic.total, a_total, Generic.linear, a_linear, Generic.all_inputs, a_inputs, Generic.all_outputs, a_outputs.
  rewrite nodes_nil. destruct (forallb _ _); cbn [negb]; [|reflexivity].
  destruct (filter _ _) as [|z [|? ?]]; try reflexivity. rewrite grow_as. destruct (a_grow _ _ _); [|reflexivity]. now rewrite leaves_as.
Qed.
(* The same with nodes left out *)
Lemma producer_as_d G d x : Generic.producer view_ G d x = a_producer (Generic.nodes view_ G d) x.
Proof. reflexivity. Qed.
Lemma grow_as_d G d fuel x : Generic.grow view_ G d fuel x = a_grow (Generic.nodes view_ G d) fuel x.
Proof.
  revert x; induction fuel as [|fu IH]; intros x; cbn; [reflexivity|]. rewrite producer_as_d.
  destruct (a_producer _ x) as [[n [xs y]]|]; [|reflexivity]. now rewrite (map_ext _ _ IH).
Qed.
Lemma leaves_as_d G d fuel x : Generic.leaves_of view_ G d fuel x = a_leaves (Generic.nodes view_ G d) fuel x.
Proof.
  revert x; induction fuel as [|fu IH]; intros x; cbn; [reflexivity|]. rewrite producer_as_d.
  destruct (a_producer _ x) as [[n [xs y]]|]; [|reflexivity]. apply flat_map_ext. exact IH.
Qed.
Theorem total_as_d G d : Generic.total view_ G d = a_total (Generic.objs G) (Generic.nodes view_ G d).
Proof.
  unfold Generic.total, a_total, Generic.linear, a_linear, Generic.all_inputs, a_inputs, Generic.all_outputs, a_outputs.
  destruct (forallb _ _); cbn [negb]; [|reflexivity].
  all: reflexivity.
Qed.
End Same.

(* Carrying everything by an injective renaming *)
Section Free.
Variable f : nat -> nat.
Hypothesis f_inj : forall a b, f a = f b -> a = b.
Definition mapn (e : node) : node := let '(i, (xs, y)) := e in (f i, (map f xs, f y)).
Fixpoint mapt (t : tr) : tr := match t with Lf => Lf | Nd n cs => Nd (f n) (map mapt cs) end.

Lemma count_perm x l l' : Permutation l l' -> count x l = count x l'.
Proof. induction 1; cbn; lia. Qed.
Lemma count_map x l : count (f x) (map f l) = count x l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. rewrite IH. destruct (Nat.eqb_spec x a) as [->|n]; [now rewrite Nat.eqb_refl|]. destruct (Nat.eqb_spec (f x) (f a)) as [e|_]; [now apply f_inj in e|reflexivity]. Qed.
Lemma mem_count x l : mem x l = Nat.ltb 0 (count x l).
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. unfold mem in *. cbn. rewrite IH. destruct (Nat.eqb x a); reflexivity. Qed.
Lemma mem_perm x l l' : Permutation l l' -> mem x l = mem x l'. Proof. intros p. now rewrite !mem_count, (count_perm x l l' p). Qed.
Lemma mem_map x l : mem (f x) (map f l) = mem x l. Proof. now rewrite !mem_count, count_map. Qed.
Lemma forallb_perm {A} (p : A -> bool) l l' : Permutation l l' -> forallb p l = forallb p l'.
Proof. induction 1; cbn; try congruence. now rewrite !andb_assoc, (andb_comm (p y)). Qed.
Lemma forallb_ext {A} (p q : A -> bool) l : (forall x, p x = q x) -> forallb p l = forallb q l.
Proof. intros h. induction l; cbn; congruence. Qed.
Lemma forallb_map_ {A B} (p : B -> bool) (g : A -> B) l : forallb p (map g l) = forallb (fun x => p (g x)) l.
Proof. induction l; cbn; congruence. Qed.

Variables (os : list nat) (ns : list node) (os' : list nat) (ns' : list node).
Hypothesis po : Permutation os' (map f os).
Hypothesis pn : Permutation ns' (map mapn ns).
(* The output of a node is an object *)
Hypothesis out_obj : forall i xs y, In (i, (xs, y)) ns -> In y os.

Lemma inputs_perm : Permutation (a_inputs ns') (map f (a_inputs ns)).
Proof.
  unfold a_inputs. eapply perm_trans; [apply Permutation_flat_map, pn|]. clear. induction ns as [|[i [xs y]] l IH]; cbn; [constructor|]. rewrite map_app. now apply Permutation_app_head.
Qed.
Lemma outputs_perm : Permutation (a_outputs ns') (map f (a_outputs ns)).
Proof. unfold a_outputs. eapply perm_trans; [apply Permutation_map, pn|]. rewrite !map_map. apply Permutation_refl'. apply map_ext. now intros [i [xs y]]. Qed.
Lemma len_nodes : length ns' = length ns. Proof. rewrite (Permutation_length pn). apply length_map. Qed.

Lemma linear_free : a_linear os' ns' = a_linear os ns.
Proof.
  unfold a_linear. rewrite (forallb_perm _ _ _ po), forallb_map_. apply forallb_ext; intros x.
  now rewrite (count_perm _ _ _ inputs_perm), (count_perm _ _ _ outputs_perm), !count_map.
Qed.

(* With one producer for each output *)
Lemma nodup_out : a_linear os ns = true -> forall e1 e2, In e1 ns -> In e2 ns -> snd (snd e1) = snd (snd e2) -> e1 = e2.
Proof.
  intros lin [i1 [xs1 y]] [i2 [xs2 y2]] h1 h2. cbn [snd]. intros <-.
  unfold a_linear in lin. rewrite forallb_forall in lin. specialize (lin y (out_obj _ _ _ h1)). apply andb_true_iff in lin as [_ lin]. apply Nat.leb_le in lin.
  unfold a_outputs in lin. clear po pn os' ns' out_obj.
  assert (pos : forall l, In (i2, (xs2, y)) l -> 0 < count y (map (fun '(_, (_, y)) => y) l)).
  { clear. intros l h. induction l as [|[j [zs w]] l IH]; [destruct h|]. cbn. destruct h as [[= -> -> ->]|h]; [rewrite Nat.eqb_refl; lia|]. specialize (IH h). lia. }
  assert (pos1 : forall l, In (i1, (xs1, y)) l -> 0 < count y (map (fun '(_, (_, y)) => y) l)).
  { clear. intros l h. induction l as [|[j [zs w]] l IH]; [destruct h|]. cbn. destruct h as [[= -> -> ->]|h]; [rewrite Nat.eqb_refl; lia|]. specialize (IH h). lia. }
  induction ns as [|e l IH]; [destruct h1|]. destruct h1 as [e1|h1], h2 as [e2|h2]; try subst e.
  - congruence.
  - exfalso. cbn in lin. rewrite Nat.eqb_refl in lin. specialize (pos l h2). lia.
  - exfalso. cbn in lin. rewrite Nat.eqb_refl in lin. specialize (pos1 l h1). lia.
  - apply IH; auto. cbn in lin. destruct e as [? [? ?]]. destruct (Nat.eqb y _); lia.
Qed.
Lemma find_none_all {A} (p : A -> bool) l : (forall a, In a l -> p a = false) -> find p l = None.
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. intros h. rewrite (h a (or_introl eq_refl)). auto. Qed.
Lemma producer_free : a_linear os ns = true -> forall x, a_producer ns' (f x) = option_map mapn (a_producer ns x).
Proof.
  intros lin x. unfold a_producer. destruct (find _ ns) as [e|] eqn:fe.
  - apply find_some in fe as [ine pe]. destruct e as [i [xs y]]. apply Nat.eqb_eq in pe as <-.
    assert (ine' : In (mapn (i, (xs, x))) ns') by (apply (Permutation_in _ (Permutation_sym pn)), in_map, ine).
    destruct (find _ ns') as [e'|] eqn:fe'.
    + apply find_some in fe' as [ine2 pe']. apply (Permutation_in _ pn) in ine2. apply in_map_iff in ine2 as [e'' [<- ine'']].
      destruct e'' as [j [zs w]]. cbn in pe'. apply Nat.eqb_eq, f_inj in pe' as <-. now rewrite (nodup_out lin _ _ ine'' ine eq_refl).
    + exfalso. pose proof (find_none _ _ fe' _ ine') as h. cbn in h. now rewrite Nat.eqb_refl in h.
  - apply find_none_all. intros [i [xs y]] h. apply (Permutation_in _ pn), in_map_iff in h as [[j [zs w]] [e h]]. cbn in e. injection e as <- <- <-.
    pose proof (find_none _ _ fe _ h) as n. cbn in n. apply Nat.eqb_neq. intros e. apply f_inj in e. subst. now rewrite Nat.eqb_refl in n.
Qed.
Lemma all_some_free {A B} (g : nat -> option A) (g' : nat -> option B) (h : A -> B) l :
  (forall y, In y l -> g' (f y) = option_map h (g y)) -> all_some (map g' (map f l)) = option_map (map h) (all_some (map g l)).
Proof.
  induction l as [|y l IH]; intros e; cbn; [reflexivity|]. rewrite (e y (or_introl eq_refl)). destruct (g y); cbn; [|reflexivity].
  rewrite IH; [now destruct (all_some (map g l))|]. intros z hz. apply e. now right.
Qed.
Lemma grow_free : a_linear os ns = true -> forall fuel x, a_grow ns' fuel (f x) = option_map mapt (a_grow ns fuel x).
Proof.
  intros lin. induction fuel as [|fu IH]; intros x; cbn; [reflexivity|]. rewrite (producer_free lin). destruct (a_producer ns x) as [[n [xs y]]|]; cbn; [|reflexivity].
  rewrite (all_some_free (a_grow ns fu) (a_grow ns' fu) mapt xs (fun y _ => IH y)). now destruct (all_some _).
Qed.
Lemma leaves_free : a_linear os ns = true -> forall fuel x, a_leaves ns' fuel (f x) = map f (a_leaves ns fuel x).
Proof.
  intros lin. induction fuel as [|fu IH]; intros x; cbn; [reflexivity|]. rewrite (producer_free lin). destruct (a_producer ns x) as [[n [xs y]]|]; cbn; [|reflexivity].
  clear -IH. induction xs as [|y xs IHx]; cbn; [reflexivity|]. now rewrite map_app, IH, IHx.
Qed.
Lemma tr_nodes_free t : tr_nodes (mapt t) = map f (tr_nodes t).
Proof.
  revert t. fix IH 1. intros [|n cs]; cbn; [reflexivity|]. f_equal.
  induction cs as [|c cs IHc]; cbn; [reflexivity|]. now rewrite map_app, IH, IHc.
Qed.
Lemma perm_filter {A} (p : A -> bool) l l' : Permutation l l' -> Permutation (filter p l) (filter p l').
Proof. induction 1; cbn; try destruct (p x); try destruct (p y); eauto using Permutation, perm_trans. Qed.
Lemma filter_map_ {A B} (p : B -> bool) (g : A -> B) l : filter p (map g l) = map g (filter (fun x => p (g x)) l).
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. destruct (p (g a)); cbn; congruence. Qed.
Lemma filter_free (p : nat -> bool) : (forall x, p (f x) = p x) -> Permutation (filter p os') (map f (filter p os)).
Proof.
  intros h. eapply perm_trans; [apply perm_filter, po|]. rewrite filter_map_. apply Permutation_refl'. f_equal. apply filter_ext. exact h.
Qed.

Theorem total_free : a_total os' ns' = option_map (fun '(t, ls, z) => (mapt t, map f ls, f z)) (a_total os ns).
Proof.
  unfold a_total. rewrite linear_free. destruct (a_linear os ns) eqn:lin; cbn [negb]; [|reflexivity].
  assert (pf : Permutation (filter (fun x => negb (mem x (a_inputs ns'))) os') (map f (filter (fun x => negb (mem x (a_inputs ns))) os))).
  { eapply perm_trans; [apply perm_filter, po|]. rewrite filter_map_. apply Permutation_refl'. f_equal. apply filter_ext. intros x.
    now rewrite (mem_perm _ _ _ inputs_perm), mem_map. }
  destruct (filter _ os) as [|z [|z2 l]] eqn:e.
  - cbn in pf. apply Permutation_sym, Permutation_nil in pf. now rewrite pf.
  - cbn in pf. apply Permutation_sym, Permutation_length_1_inv in pf. rewrite pf. rewrite len_nodes, (grow_free lin). destruct (a_grow ns _ z) as [t|]; cbn -[a_leaves]; [|reflexivity].
    cbv zeta. rewrite (leaves_free lin), tr_nodes_free, length_map.
    replace (forallb (fun x => mem x (map f (a_leaves ns (S (length ns)) z)) || mem x (a_outputs ns')) os')
      with (forallb (fun x => mem x (a_leaves ns (S (length ns)) z) || mem x (a_outputs ns)) os).
    + destruct (_ && _); reflexivity.
    + rewrite (forallb_perm _ _ _ po), forallb_map_. apply forallb_ext; intros x. now rewrite mem_map, (mem_perm _ _ _ outputs_perm), mem_map.
  - apply Permutation_length in pf. cbn in pf. destruct (filter _ os') as [|? [|? ?]]; cbn in pf; try lia; reflexivity.
Qed.
End Free.

(* The operation case *)
Section Op.
Context {K : Type} (view_ : K -> option mm_name).
Variable f : nat -> nat.
Hypothesis f_inj : forall a b, f a = f b -> a = b.
Lemma list_eqb_true xs ys : list_eqb xs ys = true <-> xs = ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys]; cbn; split; try discriminate; try reflexivity; try (intros; discriminate).
  - intros h. apply andb_true_iff in h as [h1 h2]. apply Nat.eqb_eq in h1 as ->. f_equal. now apply IH.
  - intros [= -> ->]. rewrite Nat.eqb_refl. now apply IH.
Qed.
Lemma map_inj xs : forall ys, map f xs = map f ys -> xs = ys.
Proof. induction xs as [|x xs IH]; intros [|y ys] h; try discriminate; [reflexivity|]. injection h as h1 h2. f_equal; [now apply f_inj|now apply IH]. Qed.
Lemma list_eqb_map xs ys : list_eqb (map f xs) (map f ys) = list_eqb xs ys.
Proof.
  destruct (list_eqb xs ys) eqn:e, (list_eqb (map f xs) (map f ys)) eqn:e'; try reflexivity.
  - apply list_eqb_true in e as ->. exfalso. assert (h : list_eqb (map f ys) (map f ys) = true) by (apply list_eqb_true; reflexivity). congruence.
  - apply list_eqb_true, map_inj in e' as ->. exfalso. assert (h : list_eqb ys ys = true) by (apply list_eqb_true; reflexivity). congruence.
Qed.
Theorem op_case_free G G' A A' :
  Permutation (Generic.objs G') (map f (Generic.objs G)) ->
  Permutation (Generic.all_nodes view_ G') (map (mapn f) (Generic.all_nodes view_ G)) ->
  length (es G') = length (es G) ->
  (forall i xs y, In (i, (xs, y)) (Generic.all_nodes view_ G) -> In y (Generic.objs G)) ->
  Generic.node_io view_ A' = option_map (fun '(xs, y) => (map f xs, f y)) (Generic.node_io view_ A) ->
  Generic.op_case view_ G' A' = Generic.op_case view_ G A.
Proof.
  intros po pn le out io. unfold Generic.op_case, Generic.only_trees. rewrite (Permutation_length po), (Permutation_length pn), !length_map, le.
  rewrite !total_as, (total_free f f_inj _ _ _ _ po pn out), io.
  destruct (Generic.node_io view_ A) as [[xs z]|]; cbn; [|now rewrite andb_false_r].
  destruct (a_total _ _) as [[[t ls] root]|]; cbn; [|reflexivity].
  rewrite list_eqb_map. destruct (Nat.eqb_spec (f z) (f root)) as [e|e]; [apply f_inj in e as ->; now rewrite Nat.eqb_refl|].
  destruct (Nat.eqb_spec z root); [congruence|reflexivity].
Qed.
End Op.

(* Values of map terms, carried by a renaming of the variables: the tree of
   ren(t) over Γ₀′ is the tree of t over Γ₀ with its vertices renamed. *)
Section Values.
Context {K : Type} (rule_ : coh_name -> K) (same : K -> K -> bool) (view_ : K -> option mm_name).
Variable f : nat -> nat.
Variable sg : Sub K.
Hypothesis sg_var : forall i, sub_lookup sg i = var (f i).

Lemma sub_terms_compose s : Generic.sub_terms (compose s sg) = map (fun a => subst_tm a sg) (Generic.sub_terms s).
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. now rewrite IH, map_app. Qed.
Lemma var_of_ren a : Generic.var_of (subst_tm a sg) = option_map f (Generic.var_of a).
Proof. destruct a; cbn; [now rewrite sg_var|reflexivity|reflexivity]. Qed.
Lemma all_some_opt {A} (g : A -> option nat) l : all_some (map (fun a => option_map f (g a)) l) = option_map (map f) (all_some (map g l)).
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. destruct (g a); cbn; [|reflexivity]. rewrite IH. now destruct (all_some (map g l)). Qed.
Lemma objects_ren x : Generic.objects view_ (subst_tm x sg) = option_map (map f) (Generic.objects view_ x).
Proof.
  destruct x as [i|D A r|k ix r]; cbn; [now rewrite sg_var|reflexivity|]. destruct ix; try reflexivity.
  destruct (view_ k) as [[m| |a b c]|]; try reflexivity. rewrite sub_terms_compose, map_map.
  rewrite (map_ext (fun x => Generic.var_of (subst_tm x sg)) (fun x => option_map f (Generic.var_of x))) by (intros; apply var_of_ren). apply all_some_opt.
Qed.
Lemma node_io_ren B : Generic.node_io view_ (subst_ty B sg) = option_map (fun '(xs, y) => (map f xs, f y)) (Generic.node_io view_ B).
Proof.
  destruct B as [|C x u [|g]|C x u]; try reflexivity. 2: { destruct C; try reflexivity; destruct u; cbn; rewrite ?sg_var; reflexivity. } destruct C; try reflexivity. destruct u as [y| |]; cbn; try reflexivity.
  rewrite sg_var. cbn. rewrite objects_ren. now destruct (Generic.objects view_ x).
Qed.

Lemma mapt_repeat n : map (mapt f) (repeat Lf n) = repeat Lf n. Proof. induction n; cbn; congruence. Qed.
Lemma fill_map t : forall cs, Generic.fill (mapt f t) (map (mapt f) cs) = option_map (fun '(v, r) => (mapt f v, map (mapt f) r)) (Generic.fill t cs).
Proof.
  revert t. fix IH 1. intros [|n ts] cs; cbn.
  - destruct cs; reflexivity.
  - assert (go : forall cs, (fix go (ts : list tr) (cs : list tr) : option (list tr * list tr) := match ts with
        | [] => Some ([], cs)
        | t :: ts => match Generic.fill t cs with Some (t', cs) => match go ts cs with Some (ts', cs) => Some (t' :: ts', cs) | None => None end | None => None end end) (map (mapt f) ts) (map (mapt f) cs)
      = option_map (fun '(v, r) => (map (mapt f) v, map (mapt f) r)) ((fix go (ts : list tr) (cs : list tr) : option (list tr * list tr) := match ts with
        | [] => Some ([], cs)
        | t :: ts => match Generic.fill t cs with Some (t', cs) => match go ts cs with Some (ts', cs) => Some (t' :: ts', cs) | None => None end | None => None end end) ts cs)).
    { induction ts as [|t ts IHt]; intros cs'; cbn; [reflexivity|]. rewrite IH. destruct (Generic.fill t cs') as [[t' r]|]; cbn; [|reflexivity].
      rewrite IHt. destruct (_ ts r) as [[ts' r']|]; reflexivity. }
    rewrite go. destruct (_ ts cs) as [[ts' r]|]; reflexivity.
Qed.
Lemma replace_ext (g h : nat -> option tr) t : (forall n, g n = h n) -> Generic.replace g t = Generic.replace h t.
Proof.
  intros e. revert t. fix IH 1. intros [|n cs]; cbn; [reflexivity|]. rewrite e.
  replace (all_some (map (Generic.replace g) cs)) with (all_some (map (Generic.replace h) cs)); [reflexivity|].
  f_equal. induction cs as [|c cs IHc]; cbn; [reflexivity|]. now rewrite IH, IHc.
Qed.
Lemma replace_map g t : Generic.replace (fun n => option_map (mapt f) (g n)) t = option_map (mapt f) (Generic.replace g t).
Proof.
  revert t. fix IH 1. intros [|n cs]; cbn; [reflexivity|].
  assert (a : all_some (map (Generic.replace (fun n => option_map (mapt f) (g n))) cs) = option_map (map (mapt f)) (all_some (map (Generic.replace g) cs))).
  { induction cs as [|c cs IHc]; cbn; [reflexivity|]. rewrite IH. destruct (Generic.replace g c); cbn; [|reflexivity]. rewrite IHc. destruct (all_some (map (Generic.replace g) cs)); reflexivity. }
  rewrite a. destruct (g n) as [u|]; cbn; [|reflexivity]. destruct (all_some (map (Generic.replace g) cs)) as [cs'|]; cbn; [|reflexivity].
  rewrite fill_map. destruct (Generic.fill u cs') as [[v [|? ?]]|]; reflexivity.
Qed.
(* nl gv i t fills leaf i − 1 of t (counted from 0) by gv, and 0 means done: Generic.value
   calls it at a + 1 for planar substitution at slot a *)
Definition nl (gv : tr) := fix nth_leaf (i : nat) (t : tr) {struct t} : option (tr * nat) := match t with
  | Lf => match i with 0 => Some (Lf, 0) | S 0 => Some (gv, 0) | S j => Some (Lf, j) end
  | Nd n cs => let fix go (cs : list tr) (i : nat) : option (list tr * nat) := match cs with
      | [] => Some ([], i)
      | c :: cs => match nth_leaf i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end in
      match go cs i with Some (cs', j) => Some (Nd n cs', j) | None => None end end.
Lemma nl_map gv t : forall i, nl (mapt f gv) i (mapt f t) = option_map (fun '(v, j) => (mapt f v, j)) (nl gv i t).
Proof.
  revert t. fix IH 1. intros [|n cs] i; cbn.
  - destruct i as [|[|]]; reflexivity.
  - assert (go : forall i, (fix go (cs : list tr) (i : nat) : option (list tr * nat) := match cs with
      | [] => Some ([], i)
      | c :: cs => match nl (mapt f gv) i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end) (map (mapt f) cs) i
      = option_map (fun '(v, j) => (map (mapt f) v, j)) ((fix go (cs : list tr) (i : nat) : option (list tr * nat) := match cs with
      | [] => Some ([], i)
      | c :: cs => match nl gv i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end) cs i)).
    { induction cs as [|c cs IHc]; intros i'; cbn; [reflexivity|]. rewrite IH. destruct (nl gv i' c) as [[c' j]|]; cbn; [|reflexivity].
      rewrite IHc. destruct (_ cs j) as [[cs' k']|]; reflexivity. }
    change (match (fix go (cs : list tr) (i : nat) : option (list tr * nat) := match cs with
      | [] => Some ([], i)
      | c :: cs => match nl (mapt f gv) i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end) (map (mapt f) cs) i with
      | Some (cs', j) => Some (Nd (f n) cs', j) | None => None end =
      option_map (fun '(v, j) => (mapt f v, j)) (match (fix go (cs : list tr) (i : nat) : option (list tr * nat) := match cs with
      | [] => Some ([], i)
      | c :: cs => match nl gv i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end) cs i with
      | Some (cs', j) => Some (Nd n cs', j) | None => None end)).
    rewrite go. destruct (_ cs i) as [[cs' j]|]; reflexivity.
Qed.
Variables (G G' : Ctx K).
Hypothesis look : forall n, lookup G' (f n) = option_map (fun B => subst_ty B sg) (lookup G n).
Theorem value_free fuel : forall t, Generic.value rule_ same view_ fuel G' (subst_tm t sg) = option_map (mapt f) (Generic.value rule_ same view_ fuel G t).
Proof.
  induction fuel as [|fu IH]; intros t; [reflexivity|]. destruct t as [i|D A r|k ix r].
  - cbn [subst_tm]. rewrite sg_var. cbn. rewrite look. destruct (lookup G i) as [B|]; cbn; [|reflexivity]. rewrite node_io_ren.
    destruct (Generic.node_io view_ B) as [[xs y]|]; cbn; [|reflexivity]. now rewrite length_map, mapt_repeat.
  - reflexivity.
  - cbn [subst_tm]. destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try reflexivity.
    + cbn. destruct (view_ k) as [[| |a b c]|]; try reflexivity. rewrite sub_terms_compose, !nth_error_map.
      destruct (nth_error (Generic.sub_terms r) (a + c + b + 3)) as [ft|]; cbn; [|reflexivity].
      destruct (nth_error (Generic.sub_terms r) (a + c + b + 4)) as [gt|]; cbn; [|reflexivity]. rewrite !IH.
      destruct (Generic.value rule_ same view_ fu G ft) as [fv|]; cbn; [|reflexivity].
      destruct (Generic.value rule_ same view_ fu G gt) as [gv|]; cbn; [|reflexivity].
      fold (nl (mapt f gv)). fold (nl gv). rewrite nl_map. destruct (nl gv (S a) fv) as [[v ?]|]; reflexivity.
    + cbn -[Generic.replace Generic.op_case Generic.total]. destruct (_ && _); [|reflexivity]. destruct (Generic.total _ _ _) as [[[tree ?] ?]|]; [|reflexivity].
      rewrite <- replace_map. apply replace_ext. intros p. unfold Generic.kept. destruct (nth_error (Generic.sub_terms keep) p) as [[m| |]|]; try reflexivity.
      rewrite sub_terms_compose, nth_error_map. destruct (nth_error _ m); cbn; [apply IH|reflexivity].
Qed.

Lemma depth_ren : (forall t, Generic.tdepth (subst_tm t sg) = Generic.tdepth t) /\ (forall r, Generic.sdepth (compose r sg) = Generic.sdepth r).
Proof.
  apply (syntax_ind K (fun _ => True) (fun t => Generic.tdepth (subst_tm t sg) = Generic.tdepth t) (fun r => Generic.sdepth (compose r sg) = Generic.sdepth r));
    intros; cbn [subst_tm compose Generic.tdepth Generic.sdepth]; try rewrite sg_var; auto; congruence.
Qed.
Lemma vvalue_free t : Generic.vvalue rule_ same view_ G' (subst_tm t sg) = option_map (mapt f) (Generic.vvalue rule_ same view_ G t).
Proof. unfold Generic.vvalue. rewrite (proj1 depth_ren). apply value_free. Qed.
(* The coherence case between two maps *)
Hypothesis f_inj : forall a b, f a = f b -> a = b.
Lemma tr_eqb_true t : forall u, Generic.tr_eqb t u = true <-> t = u.
Proof.
  revert t. fix IH 1. intros [|n cs] [|m ds]; cbn; split; intros h; try discriminate; try reflexivity.
  - apply andb_true_iff in h as [e h]. apply Nat.eqb_eq in e as ->. f_equal.
    revert ds h. induction cs as [|c cs IHc]; intros [|d ds] h; try discriminate; [reflexivity|]. apply andb_true_iff in h as [h1 h2]. f_equal; [now apply IH|now apply IHc].
  - injection h as <- <-. rewrite Nat.eqb_refl. cbn. induction cs as [|c cs IHc]; [reflexivity|]. apply andb_true_iff. split; [now apply IH|exact IHc].
Qed.
Lemma mapt_inj t : forall u, mapt f t = mapt f u -> t = u.
Proof.
  revert t. fix IH 1. intros [|n cs] [|m ds] h; try discriminate; [reflexivity|]. injection h as e h. apply f_inj in e as ->. f_equal.
  revert ds h. induction cs as [|c cs IHc]; intros [|d ds] h; try discriminate; [reflexivity|]. injection h as h1 h2. f_equal; [now apply IH|now apply IHc].
Qed.
Lemma tr_eqb_map t u : Generic.tr_eqb (mapt f t) (mapt f u) = Generic.tr_eqb t u.
Proof.
  destruct (Generic.tr_eqb t u) eqn:e, (Generic.tr_eqb (mapt f t) (mapt f u)) eqn:e'; try reflexivity.
  - apply tr_eqb_true in e as ->. exfalso. assert (h : Generic.tr_eqb (mapt f u) (mapt f u) = true) by (apply tr_eqb_true; reflexivity). congruence.
  - apply tr_eqb_true, mapt_inj in e' as ->. exfalso. assert (h : Generic.tr_eqb u u = true) by (apply tr_eqb_true; reflexivity). congruence.
Qed.
Hypothesis po : Permutation (Generic.objs G') (map f (Generic.objs G)).
Hypothesis pn : Permutation (Generic.all_nodes view_ G') (map (mapn f) (Generic.all_nodes view_ G)).
Hypothesis les : length (es G') = length (es G).
Lemma only_trees_free : Generic.only_trees view_ G' = Generic.only_trees view_ G.
Proof. unfold Generic.only_trees. now rewrite (Permutation_length po), (Permutation_length pn), !length_map, les. Qed.
Lemma ends_perm : Permutation (flat_map (fun '(_, (xs, y)) => y :: xs) (Generic.all_nodes view_ G')) (map f (flat_map (fun '(_, (xs, y)) => y :: xs) (Generic.all_nodes view_ G))).
Proof.
  eapply perm_trans; [apply Permutation_flat_map, pn|]. clear. induction (Generic.all_nodes view_ G) as [|[i [xs y]] l IH]; cbn; [constructor|].
  rewrite map_app. apply perm_skip. now apply Permutation_app_head.
Qed.
Theorem coh_case_free B s t : Generic.coh_case rule_ same view_ G' (subst_ty B sg) (subst_tm s sg) (subst_tm t sg) = Generic.coh_case rule_ same view_ G B s t.
Proof.
  unfold Generic.coh_case. rewrite !vvalue_free.
  destruct B as [|C x y [|g]|C x y]; try reflexivity. 2: { destruct C; reflexivity. } destruct C; try reflexivity. cbn [subst_ty option_map].
  destruct (Generic.vvalue rule_ same view_ G s) as [v|]; [|reflexivity]. destruct (Generic.vvalue rule_ same view_ G t) as [w|]; [|reflexivity]. cbn -[Generic.node_io mem tr_nodes Generic.only_trees].
  rewrite only_trees_free, tr_eqb_map. f_equal; [f_equal|].
  - rewrite (forallb_perm _ _ _ pn), forallb_map_. apply forallb_ext. intros [n [xs z]]. cbn. now rewrite !tr_nodes_free, !(mem_map f f_inj).
  - rewrite (forallb_perm _ _ _ po), forallb_map_. apply forallb_ext. intros z. rewrite (mem_perm _ _ _ ends_perm), (mem_map f f_inj).
    change (arr star (subst_tm x sg) (subst_tm y sg)) with (subst_ty (arr star x y) sg). rewrite node_io_ren.
    destruct (Generic.node_io view_ (arr star x y)) as [[xs y']|]; cbn; [|reflexivity]. pose proof (mem_map f f_inj z (y' :: xs)) as h. unfold mem in h. cbn in h. now rewrite h.
Qed.

(* The cell case *)
Definition mapc (e : nat * (nat * nat)) : nat * (nat * nat) := let '(i, (a, b)) := e in (f i, (f a, f b)).
Hypothesis pc : Permutation (Generic.cells view_ G') (map mapc (Generic.cells view_ G)).
Hypothesis out_obj : forall i xs y, In (i, (xs, y)) (Generic.all_nodes view_ G) -> In y (Generic.objs G).
Definition srcs (cs : list (nat * (nat * nat))) := map (fun '(_, (a', _)) => a') cs.
Definition tgts (cs : list (nat * (nat * nat))) := map (fun '(_, (_, b)) => b) cs.
Lemma srcs_map cs : srcs (map mapc cs) = map f (srcs cs). Proof. unfold srcs. rewrite !map_map. apply map_ext. now intros [? [? ?]]. Qed.
Lemma tgts_map cs : tgts (map mapc cs) = map f (tgts cs). Proof. unfold tgts. rewrite !map_map. apply map_ext. now intros [? [? ?]]. Qed.
Lemma existsb_mem x l : existsb (Nat.eqb x) l = mem x l. Proof. reflexivity. Qed.
Definition uniq (cs : list (nat * (nat * nat))) := forallb (fun '(_, (a, _)) => Nat.leb (count a (srcs cs)) 1) cs.
Lemma find_src_uniq cs : uniq cs = true -> forall e, In e cs -> forall l, Permutation l cs ->
  find (fun '(_, (a, _)) => Nat.eqb a (fst (snd e))) l = Some e.
Proof.
  intros u e ie. unfold uniq in u. rewrite forallb_forall in u. pose proof (u e ie) as ue. destruct e as [i [a b]]. cbn [fst snd] in *.
  apply Nat.leb_le in ue. intros l pl. assert (ue' : count a (srcs l) <= 1) by (pose proof (count_perm a _ _ (Permutation_map (fun '((_, (a', _)) : nat * (nat * nat)) => a') pl)) as hc; unfold srcs in *; lia).
  assert (il : In (i, (a, b)) l) by (eapply Permutation_in; [apply Permutation_sym, pl|exact ie]). clear pl ie u. unfold srcs in *.
  induction l as [|[j [a' b']] l IH]; [destruct il|]. cbn in ue' |- *. rewrite (Nat.eqb_sym a' a). destruct (Nat.eqb_spec a a') as [<-|ne]; cbn in ue'.
  - destruct il as [e|il]; [now rewrite e|]. exfalso. assert (0 < count a (map (fun '((_, (a', _)) : nat * (nat * nat)) => a') l)); [|lia].
    clear -il. induction l as [|[? [? ?]] ? IH]; [destruct il|]. destruct il as [e|il]; [injection e as -> -> ->; cbn; rewrite Nat.eqb_refl; lia|]. cbn. specialize (IH il). lia.
  - destruct il as [e|il]; [injection e as _ -> _; congruence|]. now apply IH.
Qed.
Lemma find_src_none cs n : mem n (srcs cs) = false -> find (fun '(_, (a, _)) => Nat.eqb a n) cs = None.
Proof. induction cs as [|[i [a b]] cs IH]; cbn; [reflexivity|]. rewrite (Nat.eqb_sym n a). destruct (Nat.eqb a n); [discriminate|]. exact IH. Qed.
Lemma find_src_some cs n (e : nat * (nat * nat)) : find (fun '(_, (a, _)) => Nat.eqb a n) cs = Some e -> In e cs /\ fst (snd e) = n.
Proof.
  induction cs as [|[i [a b]] cs IH]; cbn; [discriminate|]. destruct (Nat.eqb_spec a n) as [->|_].
  - intros h; injection h as <-. auto.
  - intros h. destruct (IH h). auto.
Qed.
Lemma mem_in x l : mem x l = true <-> In x l.
Proof. induction l as [|y l IH]; cbn; [split; [discriminate|tauto]|]. rewrite orb_true_iff, IH, Nat.eqb_eq. intuition. Qed.
Lemma find_free cs cs' n : uniq cs = true -> Permutation cs' (map mapc cs) ->
  find (fun '(_, (a, _)) => Nat.eqb a (f n)) cs' = option_map mapc (find (fun '(_, (a, _)) => Nat.eqb a n) cs).
Proof.
  intros u p. destruct (find _ cs) as [e|] eqn:fe; cbn.
  - apply find_src_some in fe as [ie <-]. destruct e as [i [a b]]. cbn.
    assert (u' : uniq (map mapc cs) = true).
    { unfold uniq in *. rewrite forallb_map_, srcs_map. rewrite forallb_forall in u |- *. intros [? [a' ?]] h. specialize (u _ h). cbn in *. now rewrite count_map. }
    pose proof (find_src_uniq (map mapc cs) u' (mapc (i, (a, b))) (in_map _ _ _ ie) cs' p) as h. exact h.
  - apply find_src_none. rewrite (mem_perm (f n) (srcs cs') (srcs (map mapc cs)) (Permutation_map _ p)), srcs_map, (mem_map f f_inj).
    destruct (mem n (srcs cs)) eqn:m; [|reflexivity]. exfalso. apply mem_in in m. apply in_map_iff in m as [[i [a b]] [e ie]]. cbn in e. subst a.
    assert (h : find (fun '(_, (a, _)) => Nat.eqb a n) cs <> None).
    { clear -ie. induction cs as [|[j [a' b']] cs IH]; [destruct ie|]. cbn. destruct (Nat.eqb_spec a' n); [discriminate|]. destruct ie as [e|ie]; [injection e; intros; congruence|]. now apply IH. }
    congruence.
Qed.
Lemma chain_free cs cs' : uniq cs = true -> Permutation cs' (map mapc cs) -> forall fuel n, Generic.chain fuel cs' (f n) = map f (Generic.chain fuel cs n).
Proof.
  intros u p fuel. induction fuel as [|fu IH]; intros n; cbn; [reflexivity|]. rewrite (find_free cs cs' n u p).
  destruct (find _ cs) as [[i [a b]]|]; cbn; [|reflexivity]. now rewrite IH.
Qed.
Lemma nodes_free d : Permutation (Generic.nodes view_ G' (map f d)) (map (mapn f) (Generic.nodes view_ G d)).
Proof.
  unfold Generic.nodes. eapply perm_trans; [apply perm_filter, pn|]. rewrite filter_map_.
  erewrite filter_ext; [reflexivity|]. intros [i [xs y]]. cbn. now rewrite (mem_map f f_inj).
Qed.
Lemma total_d_free d : Generic.total view_ G' (map f d) = option_map (fun '(t, ls, z) => (mapt f t, map f ls, f z)) (Generic.total view_ G d).
Proof.
  rewrite !total_as_d. apply (total_free f f_inj _ _ _ _ po (nodes_free d)).
  intros i xs y h. apply filter_In in h as [h _]. eapply out_obj, h.
Qed.
Lemma removelast_map (l : list nat) : removelast (map f l) = map f (removelast l).
Proof. induction l as [|x [|y l] IH]; cbn in *; congruence. Qed.
Lemma starts_free : Permutation
  (filter (fun '(_, (a, _)) => negb (existsb (fun '(_, (_, b)) => Nat.eqb a b) (Generic.cells view_ G'))) (Generic.cells view_ G'))
  (map mapc (filter (fun '(_, (a, _)) => negb (existsb (fun '(_, (_, b)) => Nat.eqb a b) (Generic.cells view_ G))) (Generic.cells view_ G))).
Proof.
  assert (ex : forall cs a, existsb (fun '(_, (_, b)) => Nat.eqb a b) cs = mem a (tgts cs)).
  { intros cs a. unfold tgts, mem. induction cs as [|[? [? ?]] ? IH]; cbn; congruence. }
  eapply perm_trans; [apply perm_filter, pc|]. rewrite filter_map_. erewrite filter_ext; [reflexivity|]. intros [i [a b]]. cbn.
  rewrite !ex. rewrite (mem_perm (f a) (tgts (Generic.cells view_ G')) (tgts (map mapc (Generic.cells view_ G))) (Permutation_map _ pc)), tgts_map. now rewrite (mem_map f f_inj).
Qed.
Lemma eqb_f a b : Nat.eqb (f a) (f b) = Nat.eqb a b.
Proof. destruct (Nat.eqb_spec a b) as [->|ne]; [apply Nat.eqb_refl|]. apply Nat.eqb_neq. intros e. now apply f_inj in e. Qed.
Lemma uniq_free cs cs' : Permutation cs' (map mapc cs) -> uniq cs' = uniq cs.
Proof.
  intros p. unfold uniq. rewrite (forallb_perm _ _ _ p), forallb_map_. apply forallb_ext. intros [i [a b]]. cbn.
  rewrite (count_perm (f a) (srcs cs') (srcs (map mapc cs)) (Permutation_map _ p)), srcs_map. now rewrite count_map.
Qed.
Definition uniqt (cs : list (nat * (nat * nat))) := forallb (fun '(_, (_, b)) => Nat.leb (count b (tgts cs)) 1) cs.
Lemma uniqt_free cs cs' : Permutation cs' (map mapc cs) -> uniqt cs' = uniqt cs.
Proof.
  intros p. unfold uniqt. rewrite (forallb_perm _ _ _ p), forallb_map_. apply forallb_ext. intros [i [a b]]. cbn.
  rewrite (count_perm (f b) (tgts cs') (tgts (map mapc cs)) (Permutation_map _ p)), tgts_map. now rewrite count_map.
Qed.
Lemma tl_map (l : list nat) : tl (map f l) = map f (tl l). Proof. now destruct l. Qed.
Theorem cell_case_free B s t : Generic.cell_case rule_ same view_ G' (subst_ty B sg) (subst_tm s sg) (subst_tm t sg) = Generic.cell_case rule_ same view_ G B s t.
Proof.
  unfold Generic.cell_case. cbv zeta.
  pose proof starts_free as ps. pose proof (uniq_free _ _ pc) as uf. pose proof (Permutation_length pc) as lc. rewrite length_map in lc.
    remember (Generic.cells view_ G) as cs eqn:ecs. remember (Generic.cells view_ G') as cs' eqn:ecs'. clear ecs ecs'.
  destruct cs as [|c0 r]; [cbn in pc; apply Permutation_sym, Permutation_nil in pc; now subst|].
  destruct cs' as [|c0' r']; [discriminate|].
  remember (filter _ (c0 :: r)) as st eqn:est. remember (filter _ (c0' :: r')) as st' eqn:est'. clear est est'.
  destruct st as [|[i [n0 b0]] [|e2 st]].
  - cbn in ps. apply Permutation_sym, Permutation_nil in ps. now subst.
  - cbn in ps. apply Permutation_sym, Permutation_length_1_inv in ps. subst st'. cbn [mapc].
    change (forallb (fun '(_, (a, _)) => Nat.leb (count a (map (fun '(_, (a', _)) => a') (c0' :: r'))) 1) (c0' :: r')) with (uniq (c0' :: r')).
    change (forallb (fun '(_, (a, _)) => Nat.leb (count a (map (fun '(_, (a', _)) => a') (c0 :: r))) 1) (c0 :: r)) with (uniq (c0 :: r)).
    change (forallb (fun '(_, (_, b)) => Nat.leb (count b (map (fun '(_, (_, b')) => b') (c0' :: r'))) 1) (c0' :: r')) with (uniqt (c0' :: r')).
    change (forallb (fun '(_, (_, b)) => Nat.leb (count b (map (fun '(_, (_, b')) => b') (c0 :: r))) 1) (c0 :: r)) with (uniqt (c0 :: r)).
    rewrite uf, lc, (uniqt_free _ _ pc).
    destruct (uniq (c0 :: r)) eqn:u; [|now rewrite !andb_false_r, !andb_false_l].
    rewrite (chain_free _ _ u pc), length_map, tl_map, removelast_map, !total_d_free, node_io_ren, !vvalue_free.
    rewrite (Permutation_length po), (Permutation_length pn), !length_map, les. apply f_equal.
    destruct (Generic.node_io view_ B) as [[xs z]|]; cbn [option_map]; [|reflexivity].
    destruct (Generic.total view_ G (tl _)) as [[[ts ls] r0]|]; cbn [option_map]; [|reflexivity].
    destruct (Generic.total view_ G (removelast _)) as [[[tg ls'] r1]|]; cbn [option_map]; [|reflexivity].
    destruct (Generic.vvalue rule_ same view_ G s) as [v|]; cbn [option_map]; [|reflexivity].
    destruct (Generic.vvalue rule_ same view_ G t) as [w|]; cbn [option_map]; [|reflexivity].
    now rewrite !(list_eqb_map f f_inj), !eqb_f, !tr_eqb_map.
  - destruct st' as [|? [|? ?]]; apply Permutation_length in ps; cbn in ps; try discriminate. now destruct p as [? [? ?]], p0 as [? [? ?]].
Qed.
End Values.
