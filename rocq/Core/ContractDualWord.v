(* D and the input word (word_case, Core/PlanarTree.v), notes/open-issues.md
   S129, step (3). D keeps the frame that word_case reads off a context: the
   base node, the gap and the kind of every cell (`frame_dual`), and on a context
   whose entries are objects and types over a node, everything word_reading reads
   before the types of the chain (`word_frame_kept`). Left: the types and terms of
   the chain (wty, wtm). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.Multimap Core.PlanarTree Core.ContractDual Core.ContractDualPlanar Core.ContractDualPlanarCases.
Import ListNotations.

Section Word.
Context {K : Type} (rule_ : coh_name -> K) (T : table K) (view_ : K -> option mm_name).
Context (name_of : K -> option coh_name) (terms : K -> Data K -> Data K -> option (nat * Tm K)).
Context (mm : mm_name -> K) (view_sound : forall k p, view_ k = Some p -> k = mm p).
Hypothesis has_mm : forall p ix, term_rows K T (mm p) ix = mm_rows mm p ix.
Hypothesis mm_unnamed : forall k m, view_ k = Some m -> name_of k = None.
Hypothesis mm_self : forall k m r, view_ k = Some m -> term_rows K T k d_nil = Some r ->
  terms k d_nil d_nil = Some (len (arity r), former k d_nil (ids (len (arity r)))).
Local Abbreviation D := (planar_dual rule_ T view_ name_of terms).
Local Abbreviation D_ty := (map_ty D). Local Abbreviation D_tm := (map_tm D).
Local Abbreviation D_ctx := (map_ctx D).
Local Abbreviation node := (dual_node rule_ T view_ name_of terms mm view_sound has_mm mm_unnamed mm_self).

Lemma D_arr A t u : D_ty (arrg A t u 0) = directed (reverse D (dim A)) (D_ty A) (D_tm t) (D_tm u). Proof. reflexivity. Qed.
Lemma D_gap A t u g : D_ty (arrg A t u (S g)) = directed_gap (reverse D (dim A)) (D_ty A) (D_tm t) (D_tm u) (S g). Proof. reflexivity. Qed.
Lemma D_eqv A t u : D_ty (eqv A t u) = directed_eqv (reverse D (dim A)) (D_ty A) (D_tm t) (D_tm u). Proof. reflexivity. Qed.
Definition on_star (B : Ty K) : bool := match B with arrg star _ _ _ => true | _ => false end.
Lemma wgap_arrg (C : Ty K) t u g : Generic.wgap (arrg C t u g) = if on_star C then Some g else Generic.wgap C.
Proof. destruct C as [|C0 ? ? ?|? ? ?]; [reflexivity| |reflexivity]. now destruct C0. Qed.
Lemma wgap_eqv (C : Ty K) t u : Generic.wgap (eqv C t u) = Generic.wgap C. Proof. reflexivity. Qed.
Lemma wbase_arrg (C : Ty K) t u g : C <> star -> Generic.wbase view_ (arrg C t u g) = Generic.wbase view_ C.
Proof. destruct C; [now intros []|reflexivity..]. Qed.
(* A typed type over a node keeps its node, its gap and its kind *)
Theorem frame_dual G B io : ok_ty K T G B -> Generic.wbase view_ B = Some io ->
  Generic.wbase view_ (D_ty B) = Some io /\ Generic.wgap (D_ty B) = Generic.wgap B /\ Generic.wcell (D_ty B) = Generic.wcell B /\ on_star (D_ty B) = on_star B.
Proof.
  intros d. revert io. induction d as [G|G A t u ha dA IH dt du|G A t u dA IH dt du|G A t u g gk dA IH dt du]; intros io h; [discriminate|..].
  - destruct A as [|C x y g0|C x y].
    + pose proof (node G (arr star t u) io ltac:(constructor; assumption) h) as e. rewrite e. now repeat split.
    + set (A := arrg C x y g0) in *. assert (nA : A <> star) by discriminate.
      rewrite wbase_arrg in h by assumption. destruct (IH io h) as [h1 [h2 [h3 h4]]]. rewrite D_arr. unfold directed.
      assert (nA' : D_ty A <> star) by (intros e; rewrite e in h1; discriminate).
      destruct (reverse _ _); (rewrite wbase_arrg, !wgap_arrg, h4, h2 by assumption; split; [exact h1|split; [reflexivity|]]; destruct (D_ty A); [contradiction|..]; unfold A; split; reflexivity).
    + set (A := eqv C x y) in *. assert (nA : A <> star) by discriminate.
      rewrite wbase_arrg in h by assumption. destruct (IH io h) as [h1 [h2 [h3 h4]]]. rewrite D_arr. unfold directed.
      assert (nA' : D_ty A <> star) by (intros e; rewrite e in h1; discriminate).
      destruct (reverse _ _); (rewrite wbase_arrg, !wgap_arrg, h4, h2 by assumption; split; [exact h1|split; [reflexivity|]]; destruct (D_ty A); [contradiction|..]; unfold A; split; reflexivity).
  - cbn [Generic.wbase] in h. destruct (IH io h) as [h1 [h2 [h3 h4]]]. rewrite D_eqv. unfold directed_eqv.
    destruct (reverse _ _); cbn [Generic.wbase]; rewrite !wgap_eqv; repeat split; assumption.
  - destruct A as [|C x y g0|C x y]; [simpl in h; destruct u; discriminate h|..];
      [set (A := arrg C x y g0) in *|set (A := eqv C x y) in *]; assert (nA : A <> star) by discriminate;
      rewrite wbase_arrg in h by assumption; destruct (IH io h) as [h1 [h2 [h3 h4]]]; rewrite D_gap; unfold directed_gap;
      assert (nA' : D_ty A <> star) by (intros e; rewrite e in h1; discriminate);
      (destruct (reverse _ _); (rewrite wbase_arrg, !wgap_arrg, h4, h2 by assumption; split; [exact h1|split; [reflexivity|]]; destruct (D_ty A); [contradiction|..]; unfold A; split; reflexivity)).
Qed.
Lemma filter_map_swap' {A B} (p : B -> bool) (f : A -> B) l : filter p (map f l) = map f (filter (fun x => p (f x)) l).
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [map filter]. destruct (p (f a)); cbn [map]; now rewrite IH. Qed.
Lemma off_star (B : Ty K) : on_star B = false -> Generic.node_io view_ B = None.
Proof. destruct B as [|[] ? ? ?|]; try reflexivity; discriminate. Qed.
(* Every context that has parts, so every context word_reading accepts, is of the kind
   below: its entries are objects and types over a node (`kinds_of`) *)
Lemma part_len_w {A} (p : A -> bool) l : length (filter p l) + length (filter (fun x => negb (p x)) l) = length l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. destruct (p a); cbn; lia. Qed.
Lemma strict_w {A} (s q : A -> bool) l x : (forall y, q y = true -> s y = false) -> In x l -> s x = false -> q x = false ->
  length (filter q l) < length (filter (fun y => negb (s y)) l).
Proof. intros h. induction l as [|a l IH]; [contradiction|]. intros [<-|i] sx qx; cbn.
  - rewrite sx, qx. cbn. assert (length (filter q l) <= length (filter (fun y => negb (s y)) l)).
    { clear IH. induction l as [|b l IH2]; cbn; [lia|]. destruct (q b) eqn:qb; [rewrite (h b qb)|destruct (negb (s b))]; cbn; lia. }
    lia.
  - specialize (IH i sx qx). destruct (q a) eqn:qa; [rewrite (h a qa)|destruct (negb (s a))]; cbn; lia. Qed.
Lemma kinds_of (G : Ctx K) p : Generic.wparts_of view_ G = Some p ->
  forall i B, In (i, B) (entries G) -> B = star \/ Generic.wbase view_ B <> None.
Proof.
  intros w i B inn. destruct B as [|C t u g|C t u] eqn:eB; [now left|right|right]; rewrite <- eB in *;
  intros e; unfold Generic.wparts_of in w; cbv zeta in w;
  match type of w with (if ?c && _ then _ else _) = _ => destruct c eqn:ce; [|discriminate w] end;
  apply Nat.eqb_eq in ce; unfold Generic.objs, Generic.es in ce; rewrite length_map in ce;
  match type of ce with length (filter ?s ?l) + length (filter ?q ?l) = _ =>
    pose proof (part_len_w s l); assert (length (filter q l) < length (filter (fun y => negb (s y)) l)); [|lia];
    apply (strict_w s q l (i, B)); [intros [? []]; cbn; try discriminate; reflexivity|exact inn|subst B; reflexivity|];
    cbn; unfold Generic.out_of; rewrite e; subst B; reflexivity end.
Qed.
(* The entries of a tree context that word_case reads: objects, and types over a node *)
Section Kinds.
Variable G : Ctx K.
Hypothesis wG : ok_ctx K T G.
Hypothesis kinds : forall i B, In (i, B) (Multimap.entries G) -> B = star \/ Generic.wbase view_ B <> None.
Lemma typed_entry i B : In (i, B) (Multimap.entries G) -> exists G', inhabited (ok_ty K T G' B).
Proof. now apply entry_typed. Qed.
(* D keeps every entry's star, node, base, gap and kind *)
Lemma kept i B : In (i, B) (Multimap.entries G) ->
  (B = star /\ D_ty B = star) \/
  exists io, Generic.wbase view_ B = Some io /\ Generic.wbase view_ (D_ty B) = Some io /\ Generic.wgap (D_ty B) = Generic.wgap B /\
    Generic.wcell (D_ty B) = Generic.wcell B /\ Generic.node_io view_ (D_ty B) = Generic.node_io view_ B /\ D_ty B <> star.
Proof.
  intros inn. destruct (kinds i B inn) as [->|w]; [now left|right].
  destruct (Generic.wbase view_ B) as [io|] eqn:e; [|contradiction]. destruct (typed_entry i B inn) as [G' [dB]].
  destruct (frame_dual G' B io dB e) as (h1 & h2 & h3 & h4). exists io. repeat split; try assumption.
  - destruct (on_star B) eqn:o.
    + assert (n : Generic.node_io view_ B = Some io) by (destruct B as [|[] ? ? ?|]; try discriminate o; exact e).
      now rewrite (node G' B io dB n), n.
    + rewrite (off_star B o), (off_star (D_ty B)) by now rewrite h4. reflexivity.
  - intros d. rewrite d in h1. discriminate h1.
Qed.
Lemma nodes_kept : Generic.all_nodes view_ (D_ctx G) = Generic.all_nodes view_ G.
Proof.
  unfold Generic.all_nodes, Generic.es. erewrite entries_dual. rewrite flat_map_map'. apply flat_map_ext_in'. intros [i B] inn. cbn beta iota.
  destruct (kept i B inn) as [[-> ->]|(io & _ & _ & _ & _ & e & _)]; [reflexivity|now rewrite e].
Qed.
Lemma out_kept i B : In (i, B) (Multimap.entries G) -> Generic.out_of view_ (D_ty B) = Generic.out_of view_ B.
Proof. intros inn. unfold Generic.out_of. destruct (kept i B inn) as [[-> ->]|(io & e1 & e2 & _)]; [reflexivity|now rewrite e1, e2]. Qed.
Lemma vout_kept n : Generic.vout view_ (D_ctx G) n = Generic.vout view_ G n.
Proof.
  unfold Generic.vout. erewrite lookup_dual. destruct (lookup G n) as [B|] eqn:l; [|reflexivity]. cbn [option_map].
  exact (out_kept n B (lookup_entries G n B l)).
Qed.
Lemma rep_of_kept y : Generic.rep_of view_ (D_ctx G) y = Generic.rep_of view_ G y.
Proof. unfold Generic.rep_of. now rewrite nodes_kept. Qed.
Lemma in_vertex_kept y : Generic.in_vertex view_ (D_ctx G) y = Generic.in_vertex view_ G y.
Proof.
  unfold Generic.in_vertex, Generic.es. erewrite entries_dual. rewrite filter_map_swap'. rewrite map_map. rewrite (map_ext _ fst) by (intros [i B]; reflexivity). f_equal.
  apply filter_ext_in'. intros [i B] inn. cbn beta iota. now rewrite (out_kept i B inn).
Qed.
Lemma lookup_kept e B : lookup G e = Some B -> (B = star /\ D_ty B = star) \/
  exists io, Generic.wbase view_ B = Some io /\ Generic.wbase view_ (D_ty B) = Some io /\ Generic.wgap (D_ty B) = Generic.wgap B /\
    Generic.wcell (D_ty B) = Generic.wcell B /\ Generic.node_io view_ (D_ty B) = Generic.node_io view_ B /\ D_ty B <> star.
Proof. intros l. exact (kept e B (lookup_entries G e B l)). Qed.
Lemma wcell_at e : match lookup (D_ctx G) e with Some B => Generic.wcell B | None => false end = match lookup G e with Some B => Generic.wcell B | None => false end.
Proof. erewrite lookup_dual. destruct (lookup G e) as [B|] eqn:l; [|reflexivity]. cbn [option_map].
  destruct (lookup_kept e B l) as [[-> ->]|(io & _ & _ & _ & h & _)]; [reflexivity|exact h]. Qed.
Lemma has_cells_kept y : Generic.has_cells view_ (D_ctx G) y = Generic.has_cells view_ G y.
Proof. unfold Generic.has_cells. rewrite in_vertex_kept. induction (Generic.in_vertex view_ G y) as [|e l IH]; [reflexivity|]. cbn [existsb]. now rewrite wcell_at, IH. Qed.
Lemma shape_places_kept y : Generic.shape_places view_ (D_ctx G) y = Generic.shape_places view_ G y.
Proof.
  unfold Generic.shape_places. rewrite rep_of_kept. destruct (Generic.rep_of view_ G y) as [[n [xs z]]|]; [|reflexivity].
  rewrite in_vertex_kept.
  match goal with |- context [flat_map ?f1 ?l] => match goal with |- context [flat_map ?f2 l] =>
    tryif unify f1 f2 then fail else replace (flat_map f1 l) with (flat_map f2 l); [reflexivity|symmetry] end end.
  apply flat_map_ext_in'. intros e _. erewrite lookup_dual. destruct (lookup G e) as [B|] eqn:l; [|reflexivity]. cbn [option_map].
  destruct (lookup_kept e B l) as [[-> ->]|(io & _ & _ & g & c & _)]; [reflexivity|now rewrite g, c].
Qed.
Definition count_ok (H : Ctx K) : bool :=
  let ns := Generic.all_nodes view_ H in
  let outs := Generic.firsts (map (fun '(_, (_, y)) => y) ns) [] in
  Nat.eqb (length (Generic.objs H) + length (filter (fun '(_, B) => match B with star => false | _ =>
        match Generic.out_of view_ B with Some y => Generic.mem y outs | None => false end end) (Generic.es H))) (length (Generic.es H)).
Lemma count_kept : count_ok (D_ctx G) = count_ok G.
Proof.
  unfold count_ok. rewrite nodes_kept, objs_dual. cbv zeta. unfold Generic.es. erewrite entries_dual. rewrite length_map, length_filter_map'.
  f_equal. f_equal. f_equal. apply filter_ext_in'. intros [i B] inn. cbn beta iota.
  destruct (kept i B inn) as [[-> ->]|(io & e1 & e2 & _ & _ & _ & ns)]; [reflexivity|].
  rewrite (out_kept i B inn). destruct (D_ty B); [contradiction|..]; destruct B; try reflexivity; discriminate e1.
Qed.
Lemma rep_kept n : (match Generic.vout view_ (D_ctx G) n with Some y => match Generic.rep_of view_ (D_ctx G) y with Some (r, _) => r | None => n end | None => n end) =
  (match Generic.vout view_ G n with Some y => match Generic.rep_of view_ G y with Some (r, _) => r | None => n end | None => n end).
Proof. rewrite vout_kept. destruct (Generic.vout view_ G n); [now rewrite rep_of_kept|reflexivity]. Qed.
(* D keeps the parts of the context: its tree, leaves, root, vertices and the first node of each *)
Lemma wparts_kept : match Generic.wparts_of view_ (D_ctx G), Generic.wparts_of view_ G with
  | Some p', Some p => Generic.w_tree p' = Generic.w_tree p /\ Generic.w_leaves p' = Generic.w_leaves p /\ Generic.w_root p' = Generic.w_root p /\
      Generic.w_outs p' = Generic.w_outs p /\ (forall n, Generic.w_rep p' n = Generic.w_rep p n)
  | None, None => True | _, _ => False end.
Proof.
  pose proof count_kept as ck. unfold count_ok in ck. cbv zeta in ck.
  unfold Generic.wparts_of. cbv zeta. rewrite ck. rewrite nodes_kept.
  match goal with |- context [Generic.total view_ (D_ctx G) ?d] => rewrite (total_same view_ (D_ctx G) G d nodes_kept (objs_dual rule_ T view_ name_of terms G)) end.
  match goal with |- context [Generic.total view_ G (map fst (filter ?f1 ?l))] => match goal with |- context [Generic.total view_ G (map fst (filter ?f2 l))] =>
    tryif unify f1 f2 then fail else replace (filter f1 l) with (filter f2 l) by (apply filter_ext_in'; intros [i io] _; cbn beta iota; now rewrite rep_kept) end end.
  match goal with |- context [forallb ?f1 ?l] => match goal with |- context [forallb ?f2 l] =>
    tryif unify f1 f2 then fail else replace (forallb f1 l) with (forallb f2 l) by (apply forallb_ext_in'; intros [i io] _; cbn beta iota; now rewrite rep_of_kept) end end.
  destruct (_ && _); [|exact I]. destruct (Generic.total view_ G _) as [[[t ls] z]|]; [|exact I]. cbn [Generic.w_tree Generic.w_leaves Generic.w_root Generic.w_outs Generic.w_rep].
  repeat split. exact rep_kept.
Qed.
Lemma wcolumns_kept p' p asg : Generic.w_tree p' = Generic.w_tree p -> Generic.wcolumns view_ (D_ctx G) p' asg = Generic.wcolumns view_ G p asg.
Proof.
  intros et. unfold Generic.wcolumns. rewrite et. cbv zeta.
  destruct (filter _ _) as [|f0 sh]; [reflexivity|]. destruct (existsb _ _); [reflexivity|].
  match goal with |- context [flat_map ?f1 ?l] => match goal with |- context [flat_map ?f2 l] =>
    tryif unify f1 f2 then fail else replace (flat_map f1 l) with (flat_map f2 l); [reflexivity|symmetry] end end.
  apply flat_map_ext_in'. intros i _. destruct (nth i _ _) as [|n k]; [reflexivity|]. rewrite vout_kept.
  destruct (Generic.vout view_ G n) as [y|]; [|reflexivity]. now rewrite has_cells_kept.
Qed.
Lemma wlayout_kept cols : Generic.wlayout view_ (D_ctx G) cols = Generic.wlayout view_ G cols.
Proof. unfold Generic.wlayout. f_equal. apply flat_map_ext_in'. intros j _. destruct (nth_error cols j); [now rewrite in_vertex_kept|reflexivity]. Qed.
(* So D keeps all that word_reading reads off G0 and A0 before the types of the chain:
   the parts, the base node, the gap and kind of A0, the places of the shapes, the columns
   for every placement, the test that a vertex outside the columns has one node, and the
   layout of the chain *)
Theorem word_frame_kept A0 io : ok_ty K T G A0 -> Generic.wbase view_ A0 = Some io ->
  match Generic.wparts_of view_ (D_ctx G), Generic.wparts_of view_ G with
  | Some p', Some p =>
      Generic.wbase view_ (D_ty A0) = Some io /\ Generic.wgap (D_ty A0) = Generic.wgap A0 /\ Generic.wcell (D_ty A0) = Generic.wcell A0 /\
      (Generic.w_leaves p', Generic.w_root p') = (Generic.w_leaves p, Generic.w_root p) /\
      Generic.all_some (map (Generic.shape_places view_ (D_ctx G)) (filter (Generic.has_cells view_ (D_ctx G)) (Generic.w_outs p'))) =
        Generic.all_some (map (Generic.shape_places view_ G) (filter (Generic.has_cells view_ G) (Generic.w_outs p))) /\
      (forall asg, Generic.wcolumns view_ (D_ctx G) p' asg = Generic.wcolumns view_ G p asg) /\
      (forall cols, forallb (fun y => Generic.mem y cols || Nat.eqb (length (Generic.in_vertex view_ (D_ctx G) y)) 1) (Generic.w_outs p') =
                    forallb (fun y => Generic.mem y cols || Nat.eqb (length (Generic.in_vertex view_ G y)) 1) (Generic.w_outs p)) /\
      (forall cols, Generic.wlayout view_ (D_ctx G) cols = Generic.wlayout view_ G cols)
  | None, None => True | _, _ => False end.
Proof.
  intros dA e. destruct (frame_dual G A0 io dA e) as (h1 & h2 & h3 & _). pose proof wparts_kept as w.
  destruct (Generic.wparts_of view_ (D_ctx G)) as [p'|], (Generic.wparts_of view_ G) as [p|]; try contradiction; [|exact I].
  destruct w as (et & el & er & eo & _). rewrite el, er, eo. repeat split; try assumption.
  - f_equal. rewrite (filter_ext_in' _ (Generic.has_cells view_ G)) by (intros y _; apply has_cells_kept).
    apply map_ext. apply shape_places_kept.
  - intros asg. now apply wcolumns_kept.
  - intros cols. apply forallb_ext_in'. intros y _. now rewrite in_vertex_kept.
  - intros cols. apply wlayout_kept.
Qed.
End Kinds.
End Word.
