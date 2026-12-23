(* S136 (a): a reading of the input word covers the pattern. Every entry of Γ₀
   that is not an object is an entry of the layout of the columns, from which Θ′
   is read entry by entry, or it is the one node of its vertex. So the planar
   rule leaves no cell or node of Γ₀ unread except a vertex that is one map,
   as the sheet has it (spec/kernel-summary.md §5). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.PlanarTree.
Import ListNotations.

Section Cover.
Context {K : Type} (rule_ : coh_name -> K) (same : K -> K -> bool) (view_ : K -> option mm_name).

Lemma first_some_some {A B} (f : A -> option B) xs b : Generic.first_some f xs = Some b -> exists x, In x xs /\ f x = Some b.
Proof. induction xs as [|x xs IH]; cbn; [discriminate|]. destruct (f x) eqn:e; [intros [= <-]; exists x; split; [left; reflexivity|exact e]|]. intros h. destruct (IH h) as (y & i & fy). exists y. now split; [right|]. Qed.
Lemma count_two {A} (p q : A -> bool) l : (forall a, p a = true -> q a = false) ->
  length (filter p l) + length (filter q l) = length l -> forall a, In a l -> p a = true \/ q a = true.
Proof.
  intros dis. assert (le : forall l0, length (filter p l0) + length (filter q l0) <= length l0).
  { induction l0 as [|a l0 IH]; cbn; [lia|]. destruct (p a) eqn:pa; [rewrite (dis a pa)|destruct (q a)]; cbn; lia. }
  induction l as [|a l IH]; [intros _ b []|]. cbn [filter length In]. pose proof (le l) as lp.
  intros e b [<-|i].
  - destruct (p a) eqn:pa; [now left|]. destruct (q a) eqn:qa; [now right|]. cbn [length] in e. lia.
  - apply IH; [|exact i]. destruct (p a) eqn:pa; [rewrite (dis a pa) in e|destruct (q a)]; cbn [length] in e; lia.
Qed.
Lemma mem_in x xs : Generic.mem x xs = true -> In x xs.
Proof. unfold Generic.mem. rewrite existsb_exists. now intros (y & i & ->%Nat.eqb_eq). Qed.

Theorem word_cover G0 A0 r : Generic.word_reading rule_ same view_ G0 A0 = Some r ->
  exists p cols, Generic.wparts_of view_ G0 = Some p /\
    forall e B, In (e, B) (Generic.es G0) -> B <> star -> exists y, Generic.out_of view_ B = Some y /\ In y (Generic.w_outs p) /\
      (In (Generic.ws_entry e) (Generic.wlayout view_ G0 cols) \/ Generic.in_vertex view_ G0 y = [e]).
Proof.
  unfold Generic.word_reading. destruct (negb _); [discriminate|].
  destruct (Generic.wparts_of view_ G0) as [p|] eqn:wp; [|discriminate]. destruct (Generic.wbase view_ A0) as [io|]; [|discriminate].
  destruct (negb _); [discriminate|]. destruct (Generic.all_some _) as [places|]; [|discriminate].
  intros (asg & _ & found)%first_some_some. destruct (Generic.wcolumns view_ G0 p asg) as [[[cols after] n]|]; [|discriminate].
  destruct (forallb _ _ && _) eqn:cond; [|discriminate]. apply andb_true_iff in cond as [cover _]. rewrite forallb_forall in cover.
  exists p, cols. split; [reflexivity|]. intros e B inn nB.
  unfold Generic.wparts_of in wp. destruct (Nat.eqb _ _ && _) eqn:chk; [|discriminate]. apply andb_true_iff in chk as [cnt _].
  destruct (Generic.total _ _ _) as [[[t ls] z]|]; [|discriminate]. injection wp as <-. cbn [Generic.w_outs] in cover |- *.
  set (outs := Generic.firsts _ []) in *. unfold Generic.objs in cnt. rewrite length_map, Nat.eqb_eq in cnt.
  pose proof (fun d => count_two _ _ _ d cnt) as two. edestruct two as [h|h]; [intros [? C] hC; destruct C; [reflexivity|discriminate hC..]|exact inn|..]; [destruct B; [now contradiction nB|discriminate..]|].
  assert (h' : match Generic.out_of view_ B with Some y => Generic.mem y outs | None => false end = true) by (destruct B; [discriminate|exact h..]). clear h.
  destruct (Generic.out_of view_ B) as [y|] eqn:oy; [|discriminate]. apply mem_in in h'.
  exists y. split; [reflexivity|]. split; [exact h'|].
  assert (iv : In e (Generic.in_vertex view_ G0 y)).
  { unfold Generic.in_vertex. apply in_map_iff. exists (e, B). split; [reflexivity|]. apply filter_In. split; [exact inn|]. rewrite oy. apply Nat.eqb_refl. }
  specialize (cover y h'). apply orb_true_iff in cover as [c|c].
  - left. apply mem_in, In_nth_error in c as [j nj]. unfold Generic.wlayout. right. apply in_flat_map. exists j. split.
    + apply in_seq. split; [lia|]. rewrite Nat.add_0_l. apply nth_error_Some. rewrite nj. discriminate.
    + right. rewrite nj. apply in_map. exact iv.
  - right. apply Nat.eqb_eq in c. destruct (Generic.in_vertex view_ G0 y) as [|x [|? ?]]; [destruct iv| |discriminate c]. destruct iv as [<-|[]]. reflexivity.
Qed.
End Cover.
