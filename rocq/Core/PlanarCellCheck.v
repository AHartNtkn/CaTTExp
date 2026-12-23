(* The check of Core/PlanarTree.v's cell_case that no node is the target of
   two cells refuses no pattern that cell_case accepted without it
   (notes/open-issues.md S129). The sheet asks for it already: the cells at a
   vertex form a globular pasting context Θ_v (spec/kernel-summary.md §5), so
   no node is the target of two cells there; the check brings Rocq to the
   sheet, and this file shows that it changes nothing that Rocq accepted.

   [cell_case_old] is cell_case without the check. If a node is the target of
   two cells, the chain's end is one of its earlier nodes (Core/PlanarChain.v,
   targets_once, contrapositive). Then every node that tl path drops is also
   dropped by removelast path, which drops n₀ as well. The output y of n₀ is
   produced in the tree with n₀, so it is no leaf there; in the other tree
   nothing produces y (the first tree is linear), so y is a leaf there. The
   leaves of the two trees must be the same word, so cell_case_old refuses. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Multimap Core.PlanarTree Core.PlanarChain.
Import ListNotations.

Section Check.
Context {K : Type} (rule_ : coh_name -> K) (same : K -> K -> bool) (view_ : K -> option mm_name) (T : table K).
Definition cell_case_old (G0 : Ctx K) (B : Ty K) (s t : Tm K) : bool :=
  let cs := Generic.cells view_ G0 in
  let starts := filter (fun '(_, (a, _)) => negb (existsb (fun '(_, (_, b)) => Nat.eqb a b) cs)) cs in
  match cs, starts with
  | _ :: _, [(_, (n0, _))] =>
      let path := Generic.chain (length cs) cs n0 in
      Nat.eqb (length path) (S (length cs)) &&
      forallb (fun '(_, (a, _)) => Nat.leb (Generic.count a (map (fun '(_, (a', _)) => a') cs)) 1) cs &&
      Nat.eqb (length (Generic.objs G0) + length (Generic.all_nodes view_ G0) + length cs) (length (Generic.es G0)) &&
      match Generic.node_io view_ B, Generic.total view_ G0 (tl path), Generic.total view_ G0 (removelast path), Generic.value rule_ same view_ 50 G0 s, Generic.value rule_ same view_ 50 G0 t with
      | Some (xs, z), Some (ts, ls, r), Some (tg, ls', r'), Some v, Some w =>
          Generic.list_eqb xs ls && Generic.list_eqb xs ls' && Nat.eqb z r && Nat.eqb z r' && Generic.tr_eqb v ts && Generic.tr_eqb w tg
      | _, _, _, _, _ => false end
  | _, _ => false end.

Lemma list_eqb_sound xs ys : Generic.list_eqb xs ys = true -> xs = ys.
Proof. revert ys. induction xs as [|x xs IH]; intros [|y ys] e; try discriminate; [reflexivity|]. cbn in e. apply andb_true_iff in e as [e1 e2]. apply Nat.eqb_eq in e1. subst. f_equal. now apply IH. Qed.
Lemma leaves_free G d fuel x w : In w (Generic.leaves_of view_ G d fuel x) -> Generic.producer view_ G d w = None.
Proof.
  revert x. induction fuel as [|f IH]; intros x i; cbn [Generic.leaves_of] in i; [destruct i|]. destruct (Generic.producer view_ G d x) as [[n [xs y]]|] eqn:e.
  - apply in_flat_map in i as [x' [_ i]]. exact (IH x' i).
  - destruct i as [<-|[]]. exact e.
Qed.
Lemma total_facts G d t ls z : Generic.total view_ G d = Some (t, ls, z) ->
  Generic.linear view_ G d = true /\ ls = Generic.leaves_of view_ G d (S (length (Generic.nodes view_ G d))) z /\
  forallb (fun x => Generic.mem x ls || Generic.mem x (Generic.all_outputs view_ G d)) (Generic.objs G) = true.
Proof.
  unfold Generic.total. destruct (Generic.linear view_ G d) eqn:lin; [|discriminate]. cbn [negb].
  destruct (filter _ _) as [|z0 [|]]; try discriminate. destruct (Generic.grow _ _ _ _ _) as [t0|]; [|discriminate].
  destruct (_ && _) eqn:ck; [|discriminate]. intros [= <- <- <-]. apply andb_true_iff in ck as [_ ck]. split; [reflexivity|]. split; [reflexivity|exact ck].
Qed.

Lemma lookup_lt' (G : Ctx K) n A : lookup G n = Some A -> n < len G.
Proof. induction G as [|G IH B]; cbn [lookup len]; [discriminate|]. destruct (Nat.eqb_spec n (len G)); [lia|]. intros h. specialize (IH h). lia. Qed.
Lemma lookup_ext (G : Ctx K) B n A : lookup G n = Some A -> lookup (extend G B) n = Some A.
Proof. intros h. pose proof (lookup_lt' G n A h). cbn [lookup]. now rewrite (proj2 (Nat.eqb_neq n (len G))) by lia. Qed.
Lemma lookup_in (G : Ctx K) n B : lookup G n = Some B -> In (n, B) (Multimap.entries G).
Proof.
  induction G as [|G IH A]; cbn [lookup Multimap.entries]; [discriminate|]. destruct (Nat.eqb_spec n (len G)) as [->|ne]; intros e.
  - injection e as ->. apply in_or_app. right. now left.
  - apply in_or_app. left. exact (IH e).
Qed.
Lemma entry_prefix G : ok_ctx K T G -> forall i B, In (i, B) (Multimap.entries G) ->
  exists G', inhabited (ok_ty K T G' B) /\ forall n A, lookup G' n = Some A -> lookup G n = Some A.
Proof.
  intros d. induction d as [|G A dG IH dA]; intros i B inn; [destruct inn|]. cbn [Multimap.entries] in inn. apply in_app_or in inn as [inn|[e|[]]].
  - destruct (IH i B inn) as [G' [dB h]]. exists G'. split; [exact dB|]. intros n A' l. apply lookup_ext, h, l.
  - injection e as _ <-. exists G. split; [exact (inhabits dA)|]. intros n A' l. apply lookup_ext, l.
Qed.
(* The source of a cell is a node, whose output is an object *)
Lemma cell_node G0 i n0 b : ok_ctx K T G0 -> In (i, (n0, b)) (Generic.cells view_ G0) ->
  exists xs0 y, In (n0, (xs0, y)) (Generic.all_nodes view_ G0) /\ In y (Generic.objs G0).
Proof.
  intros w inn. unfold Generic.cells, Generic.es in inn. apply in_flat_map in inn as [[i' B'] [ie h]].
  destruct B' as [|C x y' [|gB]|C x y']; try destruct h; [|destruct x, y'; destruct h]. destruct x as [a| |]; try destruct h. destruct y' as [b'| |]; try destruct h.
  destruct (Generic.node_io view_ C) as [[xs0 y]|] eqn:en; [|destruct h]. destruct h as [e|[]]. injection e as -> -> ->.
  destruct (entry_prefix G0 w i _ ie) as [G' [[d] pre]]. inversion d as [|? ? ? ? _ dC dn _| |]; subst.
  inversion dn as [? ? ? ln| |]; subst. pose proof (pre _ _ ln) as l0.
  destruct C as [|C0 X Y [|gC]|C0 X Y]; try discriminate en; [|destruct C0, Y; discriminate en]. destruct C0; try discriminate en. destruct Y as [yv| |]; try discriminate en.
  pose proof en as en'. cbn [Generic.node_io] in en'. destruct (Generic.objects view_ X); [|discriminate]. injection en' as _ ey. subst yv.
  inversion dC as [|? ? ? ? _ _ _ dy| |]; subst. inversion dy as [? ? ? ly| |]; subst. pose proof (pre _ _ ly) as l1.
  exists xs0, y. split.
  - unfold Generic.all_nodes, Generic.es. apply in_flat_map. exists (n0, arr star X (var y)). split; [exact (lookup_in G0 n0 _ l0)|]. rewrite en. now left.
  - unfold Generic.objs, Generic.es. apply in_map_iff. exists (y, star). split; [reflexivity|]. apply filter_In. split; [exact (lookup_in G0 y _ l1)|reflexivity].
Qed.
Lemma nth_removelast (l : list nat) i : S i < length l -> In (nth i l 0) (removelast l).
Proof.
  intros lt. rewrite removelast_firstn_len. replace (nth i l 0) with (nth i (firstn (Nat.pred (length l)) l) 0) by (rewrite nth_firstn; destruct (Nat.ltb_spec i (Nat.pred (length l))); [reflexivity|lia]).
  apply nth_In. rewrite length_firstn. lia.
Qed.
Lemma mem_in x l : Generic.mem x l = true <-> In x l.
Proof. unfold Generic.mem. rewrite existsb_exists. split; [intros [y [i e]]; apply Nat.eqb_eq in e; now subst|intros i; exists x; split; [exact i|apply Nat.eqb_refl]]. Qed.

(* The trees of tl path and removelast path, when the second drops n₀ and all
   that the first drops, cannot have the same leaves *)
Lemma trees_differ G0 n0 xs0 y d1 d2 t1 t2 ls r1 r2 :
  In (n0, (xs0, y)) (Generic.all_nodes view_ G0) -> In y (Generic.objs G0) ->
  Generic.mem n0 d1 = false -> Generic.mem n0 d2 = true -> (forall x, Generic.mem x d1 = true -> Generic.mem x d2 = true) ->
  Generic.total view_ G0 d1 = Some (t1, ls, r1) -> Generic.total view_ G0 d2 = Some (t2, ls, r2) -> False.
Proof.
  intros inn iy m1 m2 sub T1 T2. destruct (total_facts G0 d1 _ _ _ T1) as [lin [els _]]. destruct (total_facts G0 d2 _ _ _ T2) as [_ [_ cov]].
  assert (n1 : In (n0, (xs0, y)) (Generic.nodes view_ G0 d1)) by (unfold Generic.nodes; apply filter_In; split; [exact inn|now rewrite m1]).
  (* y is produced in the first tree, so it is no leaf there *)
  assert (nl : ~ In y ls).
  { intros i. rewrite els in i. pose proof (leaves_free G0 d1 _ _ _ i) as h. unfold Generic.producer in h.
    pose proof (find_none _ _ h _ n1) as q. cbn in q. now rewrite Nat.eqb_refl in q. }
  (* nothing produces y in the second tree *)
  assert (no : Generic.mem y (Generic.all_outputs view_ G0 d2) = false).
  { apply not_true_iff_false. intros h. apply mem_in in h. unfold Generic.all_outputs in h. apply in_map_iff in h as [[m [xs' y']] [ey im]]. cbn in ey. subst y'.
    unfold Generic.nodes in im. apply filter_In in im as [imall md2]. apply negb_true_iff in md2.
    assert (md1 : Generic.mem m d1 = false) by (destruct (Generic.mem m d1) eqn:q; [rewrite (sub m q) in md2; discriminate|reflexivity]).
    assert (m1' : In (m, (xs', y)) (Generic.nodes view_ G0 d1)) by (unfold Generic.nodes; apply filter_In; split; [exact imall|now rewrite md1]).
    unfold Generic.linear in lin. rewrite forallb_forall in lin. specialize (lin y iy). apply andb_true_iff in lin as [_ lo]. apply Nat.leb_le in lo.
    assert (eo : Generic.all_outputs view_ G0 d1 = map (fun e => snd (snd e)) (Generic.nodes view_ G0 d1)) by (unfold Generic.all_outputs; apply map_ext; now intros [? [? ?]]).
    rewrite eo in lo. assert (e : (m, (xs', y)) = (n0, (xs0, y))) by exact (count_one (fun e => snd (snd e)) _ y _ _ lo m1' n1 eq_refl eq_refl).
    injection e as -> _. congruence. }
  rewrite forallb_forall in cov. specialize (cov y iy). rewrite no, orb_false_r in cov. apply mem_in in cov. contradiction.
Qed.
Theorem cell_case_same G0 B s t : ok_ctx K T G0 -> cell_case_old G0 B s t = Generic.cell_case rule_ same view_ G0 B s t.
Proof.
  intros w. unfold cell_case_old, Generic.cell_case. cbv zeta.
  remember (Generic.cells view_ G0) as cs eqn:ecs. destruct cs as [|c0 cs']; [reflexivity|]. set (cs := c0 :: cs') in *.
  destruct (filter _ cs) as [|[i0 [n0 b0]] [|? ?]] eqn:est; try reflexivity.
  rewrite <- !andb_assoc. set (p := Generic.chain (length cs) cs n0).
  destruct (Nat.eqb (length p) (S (length cs))) eqn:L; [|reflexivity]. apply Nat.eqb_eq in L. cbn [andb].
  destruct (forallb (fun '(_, (a, _)) => Nat.leb (Generic.count a (map (fun '(_, (a', _)) => a') cs)) 1) cs) eqn:U1; [|reflexivity]. cbn [andb].
  match goal with |- ?X = ?U && ?X => destruct X eqn:cm; [|now rewrite andb_false_r] end. rewrite andb_true_r. symmetry.
  assert (U1' : forall e, In e cs -> Generic.count (src e) (srcs cs) <= 1).
  { intros e ie. rewrite forallb_forall in U1. specialize (U1 e ie). assert (es_ : map (fun '(_, (a', _)) => a') cs = srcs cs) by (unfold srcs; apply map_ext; now intros [? [? ?]]).
    rewrite es_ in U1. destruct e as [i [a b]]. now apply Nat.leb_le in U1. }
  assert (first' : forall e, In e cs -> tgt e <> n0).
  { assert (inn : In (i0, (n0, b0)) (filter (fun '(_, (a, _)) => negb (existsb (fun '(_, (_, b)) => Nat.eqb a b) cs)) cs)) by (rewrite est; now left).
    apply filter_In in inn as [_ q]. apply negb_true_iff in q. intros [i [a b]] ie eq. cbn [tgt fst snd] in eq. subst b.
    assert (z : existsb (fun '(_, (_, b)) => Nat.eqb n0 b) cs = true) by (apply existsb_exists; exists (i, (a, n0)); split; [exact ie|apply Nat.eqb_refl]). congruence. }
  assert (fresh : forall j, j < length cs -> nth (length cs) p 0 <> nth j p 0).
  { intros j lj eq. apply andb_true_iff in cm as [_ M].
    destruct (Generic.node_io view_ B) as [[xs z]|]; [|discriminate M].
    destruct (Generic.total view_ G0 (tl p)) as [[[ts ls] r]|] eqn:T1; [|discriminate M]. destruct (Generic.total view_ G0 (removelast p)) as [[[tg ls'] r']|] eqn:T2; [|discriminate M].
    destruct (Generic.value rule_ same view_ 50 G0 s); [|discriminate M]. destruct (Generic.value rule_ same view_ 50 G0 t); [|discriminate M].
    rewrite !andb_true_iff in M. destruct M as [[[[[e1 e2] _] _] _] _]. apply list_eqb_sound in e1, e2. subst ls'. subst ls.
    destruct (chain_steps (length cs) cs n0 L 0 ltac:(cbn; lia)) as [[i [a b]] [ie [se _]]]. fold p in se. cbn [src fst snd] in se. unfold p in se. rewrite chain_head in se. subst a.
    destruct (cell_node G0 i n0 b w ltac:(rewrite <- ecs; exact ie)) as [xs0 [y [inn iy]]].
    refine (trees_differ G0 n0 xs0 y (tl p) (removelast p) ts tg xs r r' inn iy _ _ _ T1 T2).
    - apply not_true_iff_false. intros h. apply mem_in in h. destruct (tail_at cs n0 L n0 h) as [k [lk ek]].
      destruct (chain_steps (length cs) cs n0 L k lk) as [c [ic [_ tc]]]. apply (first' c ic). rewrite tc. symmetry. exact ek.
    - apply mem_in. replace n0 with (nth 0 p 0) by (unfold p; apply chain_head). apply nth_removelast. rewrite L. cbn. lia.
    - intros x h. apply mem_in in h. apply mem_in. destruct (tail_at cs n0 L x h) as [k [lk ->]]. fold p.
      destruct (Nat.eq_dec (S k) (length cs)) as [ek|nk].
      + rewrite ek, eq. apply nth_removelast. rewrite L. lia.
      + apply nth_removelast. rewrite L. lia. }
  apply forallb_forall. intros [i [a b]] ie. apply Nat.leb_le.
  assert (et : map (fun '(_, (_, b')) => b') cs = tgts cs) by (unfold tgts; apply map_ext; now intros [? [? ?]]). rewrite et.
  exact (targets_once cs n0 L U1' fresh (i, (a, b)) ie).
Qed.
End Check.
