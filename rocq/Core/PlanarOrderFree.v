(* The operation case of the planar condition does not depend on the order of Γ₀.

   Core/PlanarTree.v's [op_case] reads Γ₀ through its objects and its nodes
   (X⃗ ▸ Y) only. A renaming f of the variables (injective) that permutes the
   objects and the nodes, sending a node n : (X⃗ ▸ Y) to f n : (f X⃗ ▸ f Y),
   gives the same answer, and the tree, its leaves and its root are carried by f
   ([total_free], [op_case_free]). This is what the rule needs when the term
   stores no order of Γ₀ and the rule lists Γ₀ in Δ's order (repair E, from
   "Move the formalization to Rocq"; notes/planar-order-of-gamma0.md lists only A to D
   so far).

   The one fact about Γ₀ used besides the permutation: the output of every node is
   an object, which holds in a context (the type (X⃗ ▸ y) asks y : ⋆).

   Not here: that the reordering of Γ₀ the rule does (by keep, with the variables
   renamed) gives the hypotheses of [op_case_free] (the objects and nodes
   permuted, node_io carried by f); they are stated as hypotheses. And the cases
   with cells. coh_case and cell_case are tested in
   Core/PlanarOrderExamples.v's note; vertex_case and leaf_case depend on the
   order through the CaTT context they build, which has to be sorted into
   pasting order. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp Require Import Core.Syntax Core.Multimap Core.PlanarTree.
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
