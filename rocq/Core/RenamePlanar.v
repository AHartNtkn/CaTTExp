(* The planar acceptance test of the coherence rule does not see a renaming of
   declared names. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Kernel Core.Typing Core.Multimap
  Core.PlanarTree Core.Side Core.Cells Core.Contract Core.RenameHeads Core.Relabel.
From CaTTExp Require PasteOrder.
From CaTTExp Require Import Core.RenameContraction Core.RenameGlobular.
Import ListNotations.
Section Renaming.
Context {M N : Type} {eqM : M -> M -> bool} {eqN : N -> N -> bool} {rho : M -> N} `{same_f : respects _ _ eqM eqN rho}.
Local Abbreviation K := (head M).
Local Abbreviation L := (head N).
Local Abbreviation label := (rename_head rho).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation vw := (@as_multimap M).
Local Abbreviation vw' := (@as_multimap N).
Local Lemma view_relabel k : vw' (label k) = vw k.
Proof. destruct k; try reflexivity; apply same_f. Qed.
Local Lemma sub_terms_relabel s : Generic.sub_terms (rsub s) = map rtm (Generic.sub_terms s).
Proof.
  induction s; cbn [Generic.sub_terms relabel_sub]; [reflexivity|].
  now rewrite map_app, IHs.
Qed.
Local Lemma objects_relabel t : Generic.objects vw' (rtm t) = Generic.objects vw t.
Proof.
  destruct t as [| |k ix s]; [reflexivity..|]. destruct ix; try reflexivity.
  cbn [Generic.objects relabel_tm relabel_data]. rewrite view_relabel.
  destruct (vw k) as [[| |]|]; try reflexivity.
  rewrite sub_terms_relabel, map_map. f_equal. apply map_ext.
  now destruct a.
Qed.
Local Lemma node_io_relabel A : Generic.node_io vw' (rty A) = Generic.node_io vw A.
Proof.
  destruct A as [|B s t [|g]|]; try reflexivity.
  all: destruct B; try reflexivity; destruct t; try reflexivity.
  all: cbn [Generic.node_io relabel_ty relabel_tm].
  all: fold (relabel_tm label); try now rewrite objects_relabel.
Qed.
Local Definition tag (it : nat * Ty K) := (fst it, rty (snd it)).
Local Lemma es_relabel D : Generic.es (rctx D) = map tag (Generic.es D).
Proof.
  unfold Generic.es. induction D as [|D IH A]; cbn [Multimap.entries relabel_ctx]; [reflexivity|].
  rewrite map_app, relabel_len, IH. reflexivity.
Qed.
Local Lemma objs_relabel D : Generic.objs (rctx D) = Generic.objs D.
Proof.
  unfold Generic.objs. rewrite es_relabel.
  induction (Generic.es D) as [|[i A] es IH]; cbn [map filter]; [reflexivity|].
  destruct A; cbn [tag relabel_ty fst snd]; cbn [map]; now rewrite IH.
Qed.
Local Lemma flat_map_map {A B C : Type} (f : A -> B) (g : B -> list C) xs :
  flat_map g (map f xs) = flat_map (fun x => g (f x)) xs.
Proof. induction xs; cbn; congruence. Qed.
Local Lemma flat_map_ext {A B : Type} (f g : A -> list B) xs :
  (forall x, f x = g x) -> flat_map f xs = flat_map g xs.
Proof. intros point. induction xs; cbn; [reflexivity|now rewrite point, IHxs]. Qed.
Local Lemma all_nodes_relabel D : Generic.all_nodes vw' (rctx D) = Generic.all_nodes vw D.
Proof.
  unfold Generic.all_nodes. rewrite es_relabel, flat_map_map.
  apply flat_map_ext. intros [i A]. cbn [tag]. now rewrite node_io_relabel.
Qed.
Local Lemma cells_relabel D : Generic.cells vw' (rctx D) = Generic.cells vw D.
Proof.
  unfold Generic.cells. rewrite es_relabel, flat_map_map.
  apply flat_map_ext. intros [i A]. cbn [tag].
  destruct A as [|B s t [|g]|]; try reflexivity.
  all: destruct s, t; try reflexivity.
  all: cbn [fst snd relabel_ty relabel_tm]; fold (relabel_ty label); try reflexivity; try now rewrite node_io_relabel.
Qed.
Local Lemma only_trees_relabel D : Generic.only_trees vw' (rctx D) = Generic.only_trees vw D.
Proof.
  unfold Generic.only_trees. now rewrite objs_relabel, all_nodes_relabel, es_relabel, map_length.
Qed.
Local Lemma nodes_relabel D drop : Generic.nodes vw' (rctx D) drop = Generic.nodes vw D drop.
Proof. unfold Generic.nodes. now rewrite all_nodes_relabel. Qed.
Local Lemma producer_relabel D drop x :
  Generic.producer vw' (rctx D) drop x = Generic.producer vw D drop x.
Proof. unfold Generic.producer. now rewrite nodes_relabel. Qed.
Local Lemma grow_relabel D drop fuel x :
  Generic.grow vw' (rctx D) drop fuel x = Generic.grow vw D drop fuel x.
Proof.
  revert x. induction fuel as [|f IH]; intros x; [reflexivity|].
  cbn [Generic.grow]. rewrite producer_relabel.
  destruct (Generic.producer vw D drop x) as [[i [xs y]]|]; [|reflexivity].
  f_equal. f_equal. apply map_ext. exact IH.
Qed.
Local Lemma leaves_of_relabel D drop fuel x :
  Generic.leaves_of vw' (rctx D) drop fuel x = Generic.leaves_of vw D drop fuel x.
Proof.
  revert x. induction fuel as [|f IH]; intros x; [reflexivity|].
  cbn [Generic.leaves_of]. rewrite producer_relabel.
  destruct (Generic.producer vw D drop x) as [[i [xs y]]|]; [|reflexivity].
  apply flat_map_ext, IH.
Qed.
Local Lemma all_inputs_relabel D drop : Generic.all_inputs vw' (rctx D) drop = Generic.all_inputs vw D drop.
Proof. unfold Generic.all_inputs. now rewrite nodes_relabel. Qed.
Local Lemma all_outputs_relabel D drop : Generic.all_outputs vw' (rctx D) drop = Generic.all_outputs vw D drop.
Proof. unfold Generic.all_outputs. now rewrite nodes_relabel. Qed.
Local Lemma linear_relabel D drop : Generic.linear vw' (rctx D) drop = Generic.linear vw D drop.
Proof. unfold Generic.linear. now rewrite all_inputs_relabel, all_outputs_relabel, objs_relabel. Qed.
Local Lemma total_relabel D drop : Generic.total vw' (rctx D) drop = Generic.total vw D drop.
Proof.
  unfold Generic.total. rewrite linear_relabel, all_inputs_relabel, objs_relabel.
  destruct (negb (Generic.linear vw D drop)); [reflexivity|].
  destruct (filter (fun x => negb (Generic.mem x (Generic.all_inputs vw D drop))) (Generic.objs D))
    as [|x [|y xs]]; try reflexivity.
  now rewrite nodes_relabel, grow_relabel, leaves_of_relabel, all_outputs_relabel.
Qed.
Local Lemma op_case_relabel D A : Generic.op_case vw' (rctx D) (rty A) = Generic.op_case vw D A.
Proof. unfold Generic.op_case. now rewrite only_trees_relabel, node_io_relabel, total_relabel. Qed.

Local Abbreviation val := (Generic.value (@rule M) (same_head eqM) vw).
Local Abbreviation val' := (Generic.value (@rule N) (same_head eqN) vw').
Local Abbreviation vval := (Generic.vvalue (@rule M) (same_head eqM) vw).
Local Abbreviation vval' := (Generic.vvalue (@rule N) (same_head eqN) vw').
Local Lemma tree_head_relabel k :
  Generic.is_plain (@rule N) (same_head eqN) (label k) =
    Generic.is_plain (@rule M) (same_head eqM) k.
Proof. destruct k; try reflexivity; apply same_f. Qed.
Local Lemma replace_ext (f g : nat -> option Generic.tr) :
  (forall i, f i = g i) -> forall t, Generic.replace f t = Generic.replace g t.
Proof.
  intros agree. fix walk 1. intros [|i cs]; [reflexivity|].
  cbn [Generic.replace]. rewrite agree. assert (children : map (Generic.replace f) cs = map (Generic.replace g) cs).
  { induction cs as [|c cs IH]; cbn [map]; [reflexivity|]. now rewrite (walk c), IH. }
  now rewrite children.
Qed.
Local Lemma value_relabel fuel D t : val' fuel (rctx D) (rtm t) = val fuel D t.
Proof.
  revert t. induction fuel as [|fuel IH]; intros [i|C A s|k ix s]; cbn [Generic.value relabel_tm]; try reflexivity.
  - rewrite relabel_lookup. destruct (lookup D i) as [B|]; cbn [option_map]; [now rewrite node_io_relabel|reflexivity].
  - destruct ix as [|C [|x xs] rest| | |]; try reflexivity.
    + cbn [Generic.value relabel_data]. rewrite view_relabel.
      destruct (vw k) as [[| |a b c]|]; try reflexivity.
      rewrite sub_terms_relabel, !nth_error_map.
      destruct (nth_error (Generic.sub_terms s) (a + c + b + 3)),
        (nth_error (Generic.sub_terms s) (a + c + b + 4)); cbn [option_map]; try reflexivity.
      now rewrite !IH.
    + destruct rest as [| |A rest| |]; try reflexivity.
      destruct rest as [|C' [|x xs] rest| | |]; try reflexivity.
      destruct rest as [| |A' rest| |]; try reflexivity.
      destruct rest as [| | | |keep rest]; try reflexivity.
      destruct rest; try reflexivity.
      cbn [Generic.value relabel_data].
      fold (relabel_ctx label) (relabel_ty label) (relabel_sub label).
      rewrite tree_head_relabel, op_case_relabel, total_relabel.
      destruct (_ && _); [|reflexivity].
      destruct (Generic.total vw C' []) as [[[tree xs] root]|]; [|reflexivity].
      apply replace_ext. intros i. unfold Generic.kept. rewrite sub_terms_relabel, nth_error_map.
      destruct (nth_error (Generic.sub_terms keep) i) as [[m| |]|]; cbn [option_map relabel_tm]; try reflexivity.
      rewrite sub_terms_relabel, nth_error_map. destruct (nth_error (Generic.sub_terms s) m); cbn [option_map]; [apply IH|reflexivity].
Qed.
Local Lemma depth_relabel : (forall t, Generic.tdepth (rtm t) = Generic.tdepth t) /\ (forall r, Generic.sdepth (relabel_sub label r) = Generic.sdepth r).
Proof.
  apply (syntax_ind K (fun _ => True) (fun t => Generic.tdepth (rtm t) = Generic.tdepth t) (fun r => Generic.sdepth (relabel_sub label r) = Generic.sdepth r));
    intros; cbn [relabel_tm relabel_sub Generic.tdepth Generic.sdepth]; auto; congruence.
Qed.
Local Lemma wdepth_relabel : (forall A, Generic.ydepth (rty A) = Generic.ydepth A) /\ (forall t, Generic.mdepth (rtm t) = Generic.mdepth t) /\
  (forall D, Generic.cdepth (rctx D) = Generic.cdepth D) /\ (forall r, Generic.udepth (relabel_sub label r) = Generic.udepth r) /\
  (forall ix, Generic.ddepth (relabel_data label ix) = Generic.ddepth ix).
Proof.
  apply (syntax_data_ind K (fun A => Generic.ydepth (rty A) = Generic.ydepth A) (fun t => Generic.mdepth (rtm t) = Generic.mdepth t)
    (fun D => Generic.cdepth (rctx D) = Generic.cdepth D) (fun r => Generic.udepth (relabel_sub label r) = Generic.udepth r)
    (fun ix => Generic.ddepth (relabel_data label ix) = Generic.ddepth ix));
    intros; cbn [relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data Generic.ydepth Generic.mdepth Generic.cdepth Generic.udepth Generic.ddepth]; auto; congruence.
Qed.
Local Lemma wfuel_relabel D A : Generic.wfuel (rctx D) (rty A) = Generic.wfuel D A.
Proof. unfold Generic.wfuel. now rewrite (proj1 (proj2 (proj2 wdepth_relabel))), (proj1 wdepth_relabel). Qed.
Local Lemma vvalue_relabel D t : vval' (rctx D) (rtm t) = vval D t.
Proof. unfold Generic.vvalue. rewrite (proj1 depth_relabel). apply value_relabel. Qed.

Local Lemma coh_case_relabel D B s t :
  Generic.coh_case (@rule N) (same_head eqN) vw' (rctx D) (rty B) (rtm s) (rtm t) =
    Generic.coh_case (@rule M) (same_head eqM) vw D B s t.
Proof.
  unfold Generic.coh_case. rewrite !vvalue_relabel.
  destruct B as [|B x y [|g]|]; try reflexivity.
  all: destruct B; try reflexivity.
  cbn [relabel_ty]. fold (relabel_tm label).
  destruct (vval D s), (vval D t); try reflexivity.
  rewrite only_trees_relabel, all_nodes_relabel, objs_relabel.
  pose proof (node_io_relabel (arr star x y)) as io.
  change (Generic.node_io vw' (arr star (rtm x) (rtm y)) = Generic.node_io vw (arr star x y)) in io.
  now rewrite io.
Qed.
Local Lemma cell_case_relabel D B s t :
  Generic.cell_case (@rule N) (same_head eqN) vw' (rctx D) (rty B) (rtm s) (rtm t) =
    Generic.cell_case (@rule M) (same_head eqM) vw D B s t.
Proof.
  unfold Generic.cell_case. rewrite cells_relabel.
  destruct (Generic.cells vw D) as [|[n [a b]] cs]; [reflexivity|].
  destruct (filter _ ((n,(a,b))::cs)) as [|[p [i j]] [|x xs]]; try reflexivity.
  now rewrite objs_relabel, all_nodes_relabel, es_relabel, map_length, node_io_relabel, !total_relabel, !vvalue_relabel.
Qed.
Local Lemma wbase_relabel B : Generic.wbase vw' (rty B) = Generic.wbase vw B.
Proof.
  induction B as [|B IH s t g|B IH s t]; try reflexivity.
  - destruct B; try exact IH. cbn [Generic.wbase relabel_ty]. fold (relabel_tm label).
    now rewrite <- (node_io_relabel (arrg star s t g)).
  - exact IH.
Qed.
Local Lemma wgap_relabel B : Generic.wgap (rty B) = Generic.wgap B.
Proof.
  induction B as [|B IH s t g|B IH s t]; try reflexivity.
  - destruct B as [|B a b h|]; [exact IH| |exact IH].
    destruct B; try exact IH; reflexivity.
  - exact IH.
Qed.
Local Lemma wcell_relabel B : Generic.wcell (rty B) = Generic.wcell B.
Proof. destruct B as [|[]|]; reflexivity. Qed.
Local Lemma out_of_relabel B : Generic.out_of vw' (rty B) = Generic.out_of vw B.
Proof. unfold Generic.out_of. now rewrite wbase_relabel. Qed.
Local Lemma vout_relabel D n : Generic.vout vw' (rctx D) n = Generic.vout vw D n.
Proof.
  unfold Generic.vout. rewrite relabel_lookup.
  destruct (lookup D n); cbn [option_map]; [now rewrite out_of_relabel|reflexivity].
Qed.
Local Lemma rep_of_relabel D y : Generic.rep_of vw' (rctx D) y = Generic.rep_of vw D y.
Proof. unfold Generic.rep_of. now rewrite all_nodes_relabel. Qed.
Local Lemma vertex_filter_relabel D (keep : Ty K -> bool) (keep' : Ty L -> bool) :
  (forall B, keep' (rty B) = keep B) ->
  filter (fun it => keep' (snd it)) (Generic.es (rctx D)) =
    map tag (filter (fun it => keep (snd it)) (Generic.es D)).
Proof.
  intro agrees. rewrite es_relabel. induction (Generic.es D) as [|[i A] es IH]; cbn [map filter tag snd];
    [reflexivity|]. now rewrite agrees, IH; destruct (keep A).
Qed.
Local Lemma in_vertex_relabel D y : Generic.in_vertex vw' (rctx D) y = Generic.in_vertex vw D y.
Proof.
  unfold Generic.in_vertex. rewrite es_relabel.
  induction (Generic.es D) as [|[i A] es IH]; cbn [map filter tag fst snd]; [reflexivity|].
  rewrite out_of_relabel. destruct (Generic.out_of vw A) as [y'|]; [destruct (y =? y')|];
    cbn [map fst snd]; now rewrite IH.
Qed.
Local Lemma has_cells_relabel D y : Generic.has_cells vw' (rctx D) y = Generic.has_cells vw D y.
Proof.
  unfold Generic.has_cells. rewrite in_vertex_relabel.
  induction (Generic.in_vertex vw D y) as [|n ns IH]; cbn [existsb]; [reflexivity|].
  rewrite IH. rewrite relabel_lookup.
  destruct (lookup D n); cbn [option_map]; [now rewrite wcell_relabel|reflexivity].
Qed.



Local Definition parts_agree (p q : Generic.wparts) : Prop :=
  Generic.w_tree p = Generic.w_tree q /\
  Generic.w_leaves p = Generic.w_leaves q /\
  Generic.w_root p = Generic.w_root q /\
  Generic.w_outs p = Generic.w_outs q /\
  (forall n, Generic.w_rep p n = Generic.w_rep q n).
Local Definition option_agrees {A B : Type} (R : A -> B -> Prop) (x : option A) (y : option B) : Prop :=
  match x, y with
  | Some a, Some b => R a b
  | None, None => True
  | _, _ => False
  end.
Local Lemma parts_relabel D :
  option_agrees parts_agree (Generic.wparts_of vw' (rctx D)) (Generic.wparts_of vw D).
Proof.
  unfold Generic.wparts_of, Generic.rep_of.
  rewrite !all_nodes_relabel, objs_relabel.
  set (ns := Generic.all_nodes vw D).
  set (outs := Generic.firsts (map (fun '(_, (_, y)) => y) ns) []).
  set (rep' := fun n => match Generic.vout vw' (rctx D) n with
      | Some y => match find (fun '(_, (_, y')) => y =? y') (Generic.all_nodes vw D) with Some (i, _) => i | None => n end
      | None => n end).
  set (rep := fun n => match Generic.vout vw D n with
      | Some y => match find (fun '(_, (_, y')) => y =? y') (Generic.all_nodes vw D) with Some (i, _) => i | None => n end
      | None => n end).
  assert (agree : forall n, rep' n = rep n) by (intros n; unfold rep', rep; now rewrite vout_relabel).
  assert (drop : filter (fun '(i, _) => negb (rep' i =? i)) ns =
    filter (fun '(i, _) => negb (rep i =? i)) ns).
  { apply filter_ext. intros [i io]. now rewrite agree. }
  unfold rep, rep' in drop. fold ns in drop.
  rewrite drop, total_relabel.
  assert (entry_length : length (filter (fun '(_, B) => match B with star => false | _ =>
      match Generic.out_of vw' B with Some y => Generic.mem y outs | None => false end end) (Generic.es (rctx D))) =
      length (filter (fun '(_, B) => match B with star => false | _ =>
      match Generic.out_of vw B with Some y => Generic.mem y outs | None => false end end) (Generic.es D))).
  { rewrite es_relabel. induction (Generic.es D) as [|[i B] es IH]; cbn [filter map]; [reflexivity|].
    assert (predicate : (match rty B with star => false | _ =>
        match Generic.out_of vw' (rty B) with Some y => Generic.mem y outs | None => false end end) =
      match B with star => false | _ =>
        match Generic.out_of vw B with Some y => Generic.mem y outs | None => false end end).
    { rewrite out_of_relabel. now destruct B. }
    cbn [tag fst snd].
    rewrite predicate.
    destruct (match B with star => false | _ =>
        match Generic.out_of vw B with Some y => Generic.mem y outs | None => false end end);
      cbn [length]; now rewrite IH. }
  rewrite entry_length, es_relabel, map_length.
  destruct (_ && _); [|exact I].
  destruct (Generic.total vw D _) as [[[tree ls] z]|]; [|exact I].
  cbn [option_agrees parts_agree]. repeat split; auto.
Qed.

Local Lemma wlayout_relabel D cols : Generic.wlayout vw' (rctx D) cols = Generic.wlayout vw D cols.
Proof.
  unfold Generic.wlayout. f_equal. apply flat_map_ext. intros j.
  destruct (nth_error cols j); [now rewrite in_vertex_relabel|reflexivity].
Qed.
Local Lemma shape_places_relabel D y :
  Generic.shape_places vw' (rctx D) y = Generic.shape_places vw D y.
Proof.
  unfold Generic.shape_places. rewrite rep_of_relabel, in_vertex_relabel.
  destruct (Generic.rep_of vw D y) as [[n [xs z]]|]; [|reflexivity].
  assert (flat : flat_map
    (fun e => match lookup (rctx D) e with Some B => if Generic.wcell B then
      match Generic.wgap B with Some g => [g] | None => [] end else [] | None => [] end)
    (Generic.in_vertex vw D y) =
    flat_map (fun e => match lookup D e with Some B => if Generic.wcell B then
      match Generic.wgap B with Some g => [g] | None => [] end else [] | None => [] end)
    (Generic.in_vertex vw D y)).
  { apply flat_map_ext. intros e. rewrite relabel_lookup.
    destruct (lookup D e); cbn [option_map]; [now rewrite wcell_relabel, wgap_relabel|reflexivity]. }
  now rewrite flat.
Qed.

Local Lemma cell_gap_relabel D g : Generic.cell_gap vw' (rctx D) g = Generic.cell_gap vw D g.
Proof.
  unfold Generic.cell_gap. rewrite cells_relabel.
  pose proof (parts_relabel D) as parts.
  destruct (Generic.wparts_of vw' (rctx D)) as [p'|], (Generic.wparts_of vw D) as [p|];
    cbn [option_agrees] in parts; try contradiction; try reflexivity.
  destruct parts as [tree _].
  destruct (Generic.cells vw D) as [|[i [n m]] cs]; [reflexivity|].
  rewrite vout_relabel. destruct (Generic.vout vw D n); [|reflexivity].
  rewrite rep_of_relabel. destruct (Generic.rep_of vw D n0) as [[j [xs y]]|]; [now rewrite tree|reflexivity].
Qed.

Local Lemma columns_relabel D p' p asg : parts_agree p' p ->
  Generic.wcolumns vw' (rctx D) p' asg = Generic.wcolumns vw D p asg.
Proof.
  intros [tree _]. unfold Generic.wcolumns. rewrite tree.
  set (W := Generic.word_of (Generic.w_tree p)).
  destruct (filter (fun i => Generic.shape_at asg (nth i W Generic.w_obj)) (seq 0 (length W))) as [|first sh]; [reflexivity|].
  destruct (existsb _ _); [reflexivity|].
  f_equal. f_equal. f_equal. f_equal. apply flat_map_ext. intros i.
  destruct (nth i W Generic.w_obj) as [|n k]; [reflexivity|].
  rewrite vout_relabel. destruct (Generic.vout vw D n); [now rewrite has_cells_relabel|reflexivity].
Qed.

Local Definition env_agree (p q : Generic.wenv) : Prop :=
  Generic.e_io p = Generic.e_io q /\
  Generic.e_m p = Generic.e_m q /\
  Generic.e_cols p = Generic.e_cols q /\
  parts_agree (Generic.e_parts p) (Generic.e_parts q) /\
  (forall i, Generic.e_col p i = Generic.e_col q i) /\
  (forall i, Generic.e_slot p i = Generic.e_slot q i) /\
  (forall i, Generic.e_obj p i = Generic.e_obj q i).
Local Lemma env_relabel D p' p cols : parts_agree p' p ->
  env_agree (Generic.make_env vw' (rctx D) p' cols) (Generic.make_env vw D p cols).
Proof.
  intros same. pose proof same as [_ [leaves [root _]]].
  unfold Generic.make_env, env_agree. rewrite wlayout_relabel.
  cbn. rewrite leaves, root. unfold parts_agree in *. intuition.
Qed.
Local Lemma first_some_ext {A B : Type} (f g : A -> option B) xs :
  (forall x, f x = g x) -> Generic.first_some f xs = Generic.first_some g xs.
Proof.
  intros agree. induction xs; cbn [Generic.first_some]; [reflexivity|].
  now rewrite agree; destruct (g a).
Qed.
Local Lemma tr_map_ext (f g : nat -> nat) :
  (forall i, f i = g i) -> forall t, Generic.tr_map f t = Generic.tr_map g t.
Proof.
  intros agree. fix walk 1. intros [|i cs]; [reflexivity|].
  cbn [Generic.tr_map]. rewrite agree.
  assert (children : map (Generic.tr_map f) cs = map (Generic.tr_map g) cs).
  { induction cs as [|c cs IH]; cbn [map]; [reflexivity|]. now rewrite (walk c), IH. }
  now rewrite children.
Qed.
Local Lemma all_some_map {A B : Type} (f : A -> B) os :
  Generic.all_some (map (option_map f) os) = option_map (map f) (Generic.all_some os).
Proof.
  induction os as [|[a|] os IH]; cbn [map option_map Generic.all_some]; try reflexivity.
  rewrite IH. now destruct (Generic.all_some os).
Qed.
Local Lemma list_map_agree {A B C : Type} (m : B -> C) (f : A -> option B) (g : A -> option C) xs :
  (forall x, g x = option_map m (f x)) ->
  Generic.all_some (map g xs) = option_map (map m) (Generic.all_some (map f xs)).
Proof.
  intros agree. rewrite <- all_some_map, map_map. apply f_equal, map_ext, agree.
Qed.

Local Lemma chain_go_relabel o0 o acc os ts :
  Generic.chain_go (rtm o0) (rtm o) (rtm acc) (map rtm os) (map rtm ts) =
    option_map rtm (Generic.chain_go o0 o acc os ts).
Proof.
  revert o acc os. induction ts as [|t ts IH]; intros o acc [|o' os]; cbn [map Generic.chain_go option_map]; try reflexivity.
  pose proof ((RenameContraction.then_relabel (rho := rho)) star o0 o o' acc t) as chained.
  change (rtm (then_ star o0 o o' acc t) = then_ star (rtm o0) (rtm o) (rtm o') (rtm acc) (rtm t)) in chained.
  rewrite <- chained.
  apply IH.
Qed.
Local Lemma chain_of_relabel p' p ts : env_agree p' p ->
  Generic.chain_of p' (map rtm ts) = option_map rtm (Generic.chain_of p ts).
Proof.
  intros [_ [m [_ [_ [_ [_ obj]]]]]].
  unfold Generic.chain_of, Generic.chain_comp.
  destruct ts as [|t [|u ts]].
  - destruct (Generic.e_m p'), (Generic.e_m p); reflexivity.
  - reflexivity.
  - rewrite m.
  change (match (map (fun i => var (Generic.e_obj p' i)) (seq 0 (S (Generic.e_m p)))) with
    | x :: y :: os => Generic.chain_go x y (rtm t) os (map rtm (u::ts))
    | _ => None end =
    option_map rtm (match (map (fun i => var (Generic.e_obj p i)) (seq 0 (S (Generic.e_m p)))) with
    | x :: y :: os => Generic.chain_go x y t os (u::ts) | _ => None end)).
  assert (names : map (fun i => var (Generic.e_obj p' i)) (seq 0 (S (Generic.e_m p))) =
    map rtm (map (fun i => var (Generic.e_obj p i)) (seq 0 (S (Generic.e_m p))))).
  { rewrite map_map. apply map_ext. intros i. cbn [relabel_tm]. now rewrite obj. }
  rewrite names. destruct (map (fun i => var (Generic.e_obj p i)) (seq 0 (S (Generic.e_m p))))
    as [|x [|y os]]; cbn [map option_map]; [reflexivity..|exact (chain_go_relabel x y t os (u :: ts))].
Qed.
Local Definition sorted (r : Ctx K * Ty K * list nat) :=
  let '(D,A,xs) := r in (rctx D, rty A, xs).
Local Lemma sorted_reading_relabel D A :
  Generic.sorted_reading (rctx D) (rty A) = sorted (Generic.sorted_reading D A).
Proof.
  unfold Generic.sorted_reading, sorted.
  rewrite (proj1 (proj2 (proj2 (plain_relabel label)))), relabel_len.
  set (xs := PasteOrder.canonical no_name (plain_ctx D)).
  set (ren := @arguments K (map (fun i => var (index_in i xs)) (seq 0 (len D)))).
  assert (renames : rsub ren =
    arguments (map (fun i => var (index_in i xs)) (seq 0 (len D)))).
  { unfold ren. rewrite (RenameContraction.arguments_relabel (rho := rho)), map_map.
    apply f_equal, map_ext. reflexivity. }
  rewrite <- renames, <- (proj1 (relabel_substitution label)).
  rewrite (RenameContraction.context_relabel (rho := rho)), map_map.
  f_equal. f_equal. apply f_equal, map_ext. intros i.
  now rewrite (RenameContraction.entry_relabel (rho := rho)), (proj1 (relabel_substitution label)).
Qed.

Local Abbreviation rc := (@Kernel.rule M).
Local Abbreviation rc' := (@Kernel.rule N).
Local Abbreviation rk := (same_head eqN).
Local Abbreviation wty := (Generic.wty rc (same_head eqM) vw).
Local Abbreviation wty' := (Generic.wty rc' rk vw').
Local Abbreviation wtm := (Generic.wtm rc (same_head eqM) vw).
Local Abbreviation wtm' := (Generic.wtm rc' rk vw').


Local Lemma map_columns_relabel D p' p v : env_agree p' p ->
  Generic.all_some (map (fun y =>
    match find (fun n => match Generic.vout vw' (rctx D) n with
      | Some y' => y =? y' | None => false end) (Generic.tr_nodes v) with
    | Some n => option_map (@var L) (Generic.e_slot p' n)
    | None => None end) (Generic.e_cols p')) =
  option_map (map rtm) (Generic.all_some (map (fun y =>
    match find (fun n => match Generic.vout vw D n with
      | Some y' => y =? y' | None => false end) (Generic.tr_nodes v) with
    | Some n => option_map (@var K) (Generic.e_slot p n)
    | None => None end) (Generic.e_cols p))).
Proof.
  intros [_ [_ [cols [_ [_ [slots _]]]]]]. rewrite cols.
  apply list_map_agree. intros y.
  assert (look : find (fun n => match Generic.vout vw' (rctx D) n with
      | Some y' => y =? y' | None => false end) (Generic.tr_nodes v) =
    find (fun n => match Generic.vout vw D n with Some y' => y =? y' | None => false end)
      (Generic.tr_nodes v)).
  { induction (Generic.tr_nodes v); cbn [find]; [reflexivity|].
    rewrite vout_relabel. now destruct (match Generic.vout vw D a with Some y' => y =? y' | None => false end). }
  rewrite look. destruct (find (fun n => match Generic.vout vw D n with
    | Some y' => y =? y' | None => false end) (Generic.tr_nodes v)) as [n|]; [|reflexivity].
  rewrite slots. now destruct (Generic.e_slot p n).
Qed.

Local Lemma word_type_cases f (IHty : forall D p' p B, env_agree p' p ->
    wty' f (rctx D) p' (rty B) = option_map rty (wty f D p B))
  (IHtm : forall D p' p t, env_agree p' p ->
    wtm' f (rctx D) p' (rtm t) = option_map rtm (wtm f D p t)) :
  forall D p' p B, env_agree p' p ->
    wty' (S f) (rctx D) p' (rty B) = option_map rty (wty (S f) D p B).
Proof.
  intros D p' p B agrees.
  destruct B as [|C a b [|g]|C a b]; [reflexivity| | |].
  - destruct C.
    + change ((match Generic.node_io vw' (rty (arr star a b)) with
       | Some io => if Generic.io_eqb io (Generic.e_io p') then
           Some (arr star (var (Generic.e_obj p' 0)) (var (Generic.e_obj p' (Generic.e_m p'))))
         else match Generic.e_col p' (snd io) with
            | Some j => Some (arr star (var (Generic.e_obj p' j)) (var (Generic.e_obj p' (S j))))
            | None => None end
       | None => None end) = option_map rty (wty (S f) D p (arr star a b))).
      destruct agrees as [io [m [_ [_ [col [_ obj]]]]]].
      rewrite node_io_relabel, io. cbn [Generic.wty].
      destruct (Generic.node_io vw (arr star a b)) as [v|]; [|reflexivity].
      destruct (Generic.io_eqb v (Generic.e_io p)); [now rewrite m, !obj|].
      rewrite col. destruct (Generic.e_col p (snd v)); [now rewrite !obj|reflexivity].
    + cbn [Generic.wty relabel_ty]. fold (relabel_ty label) (relabel_tm label).
      pose proof (IHty D p' p (arrg C t t0 n) agrees) as e. cbn [relabel_ty] in e.
      fold (relabel_ty label) (relabel_tm label) in e. rewrite e, !(IHtm D p' p _ agrees).
      fold wty wtm.
      destruct (wty f D p (arrg C t t0 n)),
        (wtm f D p a), (wtm f D p b); reflexivity.
    + cbn [Generic.wty relabel_ty]. fold (relabel_ty label) (relabel_tm label).
      pose proof (IHty D p' p (eqv C t t0) agrees) as e. cbn [relabel_ty] in e.
      fold (relabel_ty label) (relabel_tm label) in e. rewrite e, !(IHtm D p' p _ agrees).
      fold wty wtm.
      destruct (wty f D p (eqv C t t0)),
        (wtm f D p a), (wtm f D p b); reflexivity.
  - cbn [Generic.wty relabel_ty]. fold (relabel_ty label) (relabel_tm label).
    rewrite (IHty D p' p _ agrees), !(IHtm D p' p _ agrees). fold wty wtm. destruct (wty f D p C), (wtm f D p a), (wtm f D p b); now destruct C.
  - cbn [Generic.wty relabel_ty]. fold (relabel_ty label) (relabel_tm label).
    rewrite (IHty D p' p _ agrees), !(IHtm D p' p _ agrees). fold wty wtm. destruct (wty f D p C), (wtm f D p a), (wtm f D p b); reflexivity.
Qed.

Local Lemma word_map_branch_relabel D p' p v : env_agree p' p ->
  (let q := Generic.e_parts p' in
    if Generic.tr_eqb (Generic.tr_map (Generic.w_rep q) v) (Generic.w_tree q) then
      match Generic.all_some (map (fun y =>
        match find (fun n => match Generic.vout vw' (rctx D) n with
          | Some y' => y =? y' | None => false end) (Generic.tr_nodes v) with
        | Some n => option_map (@var L) (Generic.e_slot p' n)
        | None => None end) (Generic.e_cols p')) with
        | Some ns => Generic.chain_of p' ns | None => None end
    else None) =
  option_map rtm
    (let q := Generic.e_parts p in
      if Generic.tr_eqb (Generic.tr_map (Generic.w_rep q) v) (Generic.w_tree q) then
        match Generic.all_some (map (fun y =>
          match find (fun n => match Generic.vout vw D n with
            | Some y' => y =? y' | None => false end) (Generic.tr_nodes v) with
          | Some n => option_map (@var K) (Generic.e_slot p n)
          | None => None end) (Generic.e_cols p)) with
          | Some ns => Generic.chain_of p ns | None => None end
      else None).
Proof.
  intros same. pose proof same as [_ [_ [_ [[tree [_ [_ [_ rep]]]] _]]]].
  cbv zeta. rewrite tree, (tr_map_ext _ _ rep).
  destruct (Generic.tr_eqb _ _); [|reflexivity].
  rewrite (map_columns_relabel _ _ _ _ same).
  destruct (Generic.all_some _); cbn [option_map]; [now apply chain_of_relabel|reflexivity].
Qed.

Local Definition evaluates_ends {H : Type} (i : nat) (item : nat * Ty H) :=
  let '(_, A) := item in match A with arrg star (var a) (var b) 0 => (a =? i) || (b =? i) | _ => false end.
Local Lemma ends_relabel i (it : nat * Ty K) : evaluates_ends i (tag it) = evaluates_ends i it.
Proof.
  destruct it as [n A]. change (evaluates_ends i (n, rty A) = evaluates_ends i (n, A)).
  unfold evaluates_ends. cbn [snd].
  destruct A as [|B s t [|g]|]; try reflexivity.
  all: destruct B; try reflexivity; destruct s, t; reflexivity.
Qed.
Local Lemma find_map_tag (f : nat * Ty L -> bool) (g : nat * Ty K -> bool) es :
  (forall x, f (tag x) = g x) -> find f (map tag es) = option_map tag (find g es).
Proof.
  intros agrees. induction es as [|e es IH]; cbn [find map]; [reflexivity|].
  rewrite agrees. now destruct (g e).
Qed.
Local Definition word_coh_spec {N : Type} (T : Ctx (head N) -> Ty (head N) -> option (Ty (head N)))
  (U : Tm (head N) -> option (Tm (head N))) (F : Ctx (head N)) (s : Sub (head N))
  (it : nat * Ty (head N)) : option (Tm (head N)) :=
  let '(i, B) := it in let args := Generic.sub_terms s in
  match B with
  | star => match find (evaluates_ends i) (Generic.es F) with
    | Some (_, arrg star (var a) (var b) 0) =>
        match T F (subst_ty (arr star (var a) (var b)) s) with
        | Some (arrg star a' b' 0) => Some (if a =? i then a' else b')
        | _ => None end
    | _ => None end
  | _ => match nth_error args i with Some t => U t | None => None end end.
Local Lemma word_coh_spec_relabel f D p' p :
  env_agree p' p ->
  (forall G q' q B, env_agree q' q ->
    wty' f (rctx G) q' (rty B) = option_map rty (wty f G q B)) ->
  (forall G q' q t, env_agree q' q ->
    wtm' f (rctx G) q' (rtm t) = option_map rtm (wtm f G q t)) ->
  forall F s it,
  word_coh_spec (fun _ => wty' f (rctx D) p') (wtm' f (rctx D) p') (rctx F) (rsub s) (tag it) =
    option_map rtm (word_coh_spec (fun _ => wty f D p) (wtm f D p) F s it).
Proof.
  intros env ty tm F s [i A]. destruct A as [|B x y g|B x y].
  - unfold word_coh_spec. cbn [tag fst snd relabel_ty].
    rewrite es_relabel, (find_map_tag _ _ _ (ends_relabel i)).
    destruct (find (evaluates_ends i) (Generic.es F)) as [[j A]|]; cbn [option_map tag fst snd]; [|reflexivity].
    destruct A as [|B x y [|g]|]; try reflexivity.
    all: destruct B; try reflexivity; destruct x, y; try reflexivity.
    cbn [relabel_ty relabel_tm].
    pose proof (proj1 (relabel_substitution label) (arr star (var n) (var n0)) s) as substitute.
    change (rty (subst_ty (arr star (var n) (var n0)) s) =
      subst_ty (arr star (var n) (var n0)) (rsub s)) in substitute.
    rewrite <- substitute, (ty D p' p _ env).
    destruct (wty f D p (subst_ty (arr star (var n) (var n0)) s)) as [[|B a b [|g]|]|];
      cbn [option_map]; try reflexivity.
    all: destruct B; try reflexivity.
    now destruct (n =? i).
  - cbn [word_coh_spec tag fst snd relabel_ty].
    rewrite sub_terms_relabel, nth_error_map.
    destruct (nth_error (Generic.sub_terms s) i); cbn [option_map]; [apply (tm D p' p _ env)|reflexivity].
  - cbn [word_coh_spec tag fst snd relabel_ty].
    rewrite sub_terms_relabel, nth_error_map.
    destruct (nth_error (Generic.sub_terms s) i); cbn [option_map]; [apply (tm D p' p _ env)|reflexivity].
Qed.

Local Lemma raw_word_coh_relabel f D p' p :
  env_agree p' p ->
  (forall G q' q B, env_agree q' q ->
    wty' f (rctx G) q' (rty B) = option_map rty (wty f G q B)) ->
  (forall G q' q t, env_agree q' q ->
    wtm' f (rctx G) q' (rtm t) = option_map rtm (wtm f G q t)) ->
  forall F A s, vval D (coh F A s) = None ->
  wtm' (S f) (rctx D) p' (rtm (coh F A s)) = option_map rtm (wtm (S f) D p (coh F A s)).
Proof.
  intros env ty tm F A s none.
  cbn [relabel_tm Generic.wtm].
  fold (relabel_ctx label) (relabel_ty label) (relabel_sub label) val val'.
  pose proof (vvalue_relabel D (coh F A s)) as ve.
  change (vval' (rctx D) (coh (rctx F) (rty A) (rsub s)) = vval D (coh F A s)) in ve.
  rewrite ve, none.
  change (option_map (fun ts => coh (rctx F) (rty A) (fold_left sub_extend ts sub_empty))
    (Generic.all_some (map (word_coh_spec (fun _ => wty' f (rctx D) p') (wtm' f (rctx D) p')
      (rctx F) (rsub s)) (Generic.es (rctx F)))) =
    option_map rtm (option_map (fun ts => coh F A (fold_left sub_extend ts sub_empty))
      (Generic.all_some (map (word_coh_spec (fun _ => wty f D p) (wtm f D p)
        F s) (Generic.es F))))).
  rewrite es_relabel, map_map.
  rewrite (list_map_agree rtm (word_coh_spec (fun _ => wty f D p) (wtm f D p) F s) _ (Generic.es F)).
  - destruct (Generic.all_some _); cbn [option_map]; [|reflexivity].
    f_equal.
    change (coh (rctx F) (rty A) (fold_left sub_extend (map rtm l) sub_empty) =
      rtm (coh F A (fold_left sub_extend l sub_empty))).
    pose proof ((RenameContraction.fold_sub_relabel (rho := rho)) l sub_empty) as folded.
    change (rsub (fold_left sub_extend l sub_empty) = fold_left sub_extend (map rtm l) sub_empty) in folded.
    now rewrite <- folded.
  - apply (word_coh_spec_relabel f D p' p env ty tm).
Qed.

Local Definition word_span {N : Type}
 (view : head N -> option mm_name) (T : Ty (head N) -> option (Ty (head N)))
 (G F : Ctx (head N)) (env : Generic.wenv) (s : Sub (head N)) (y : nat) :
 option (option (nat * nat)) :=
  let args := Generic.sub_terms s in
  let os := map (Generic.e_obj env) (seq 0 (S (Generic.e_m env))) in
  match Generic.rep_of view F y with
  | Some (n, _) => match lookup F n, nth_error args n with
    | Some B, Some a => match T (subst_ty B s) with
      | Some (arrg star (var l) (var r) 0) =>
        match Generic.index_of l os, Generic.index_of r os with
        | Some jl, Some jr => Some (Some (jl, jr))
        | _, _ => None end
      | _ => match a with
        | var i => match Generic.vout view G i with
           | Some v => match Generic.e_col env v with
              | None => if Generic.has_cells view F y then None else Some None
              | Some _ => None end
           | None => None end
        | _ => None end end
    | _, _ => None end
  | None => None end.

Local Lemma span_relabel f G F p' p s y :
  env_agree p' p ->
  (forall B, wty' f (rctx G) p' (rty B) = option_map rty (wty f G p B)) ->
  word_span vw' (wty' f (rctx G) p') (rctx G) (rctx F) p' (rsub s) y =
  word_span vw (wty f G p) G F p s y.
Proof.
  intros [_ [m [_ [_ [cols [_ obj]]]]]] ty.
  unfold word_span. rewrite rep_of_relabel, sub_terms_relabel, m.
  assert (objects : map (Generic.e_obj p') (seq 0 (S (Generic.e_m p))) =
    map (Generic.e_obj p) (seq 0 (S (Generic.e_m p)))) by now apply map_ext.
  rewrite objects. destruct (Generic.rep_of vw F y) as [[n components]|]; [|reflexivity].
  rewrite relabel_lookup, nth_error_map.
  destruct (lookup F n) as [B|], (nth_error (Generic.sub_terms s) n) as [a|]; cbn [option_map]; try reflexivity.
  rewrite <- (proj1 (relabel_substitution label)), ty.
  assert (fallback : (match rtm a with
    | var i => match Generic.vout vw' (rctx G) i with Some v =>
        match Generic.e_col p' v with
        | None => if Generic.has_cells vw' (rctx F) y then None else Some (None : option (nat * nat))
        | Some _ => None end | None => None end
    | _ => None end) =
    match a with
    | var i => match Generic.vout vw G i with Some v =>
        match Generic.e_col p v with
        | None => if Generic.has_cells vw F y then None else Some None
        | Some _ => None end | None => None end
    | _ => None end).
  { destruct a; try reflexivity. cbn [relabel_tm]. rewrite vout_relabel.
    destruct (Generic.vout vw G n0); try reflexivity. now rewrite cols; destruct (Generic.e_col p n1); try rewrite has_cells_relabel. }
  destruct (wty f G p (subst_ty B s)) as [[|C l r [|g]|]|]; cbn [option_map]; try exact fallback.
  all: destruct C, l, r; try exact fallback; reflexivity.
Qed.

Local Definition word_layout_ty {N : Type} (T : Ty (head N) -> option (Ty (head N))) (D : Ctx (head N))
  (sl : Generic.wslot) : option (Ty (head N)) :=
  match sl with
  | Generic.ws_obj _ => Some star
  | Generic.ws_entry i => match lookup D i with Some B => T B | None => None end end.
Local Lemma layout_ty_relabel f D p' p sl :
  (forall B, wty' f (rctx D) p' (rty B) = option_map rty (wty f D p B)) ->
  word_layout_ty (wty' f (rctx D) p') (rctx D) sl =
  option_map rty (word_layout_ty (wty f D p) D sl).
Proof.
  intros ty. destruct sl as [j|i]; [reflexivity|].
  cbn [word_layout_ty]. rewrite relabel_lookup.
  destruct (lookup D i); cbn [option_map]; [apply ty|reflexivity].
Qed.
Local Definition word_layout_term {N : Type} (U : Tm (head N) -> option (Tm (head N))) (s : Sub (head N))
  (env : Generic.wenv) (starts : list nat) (sl : Generic.wslot) : option (Tm (head N)) :=
  let args := Generic.sub_terms s in
  match sl with
  | Generic.ws_obj j =>
      Some (var (Generic.e_obj env (match nth_error starts j with Some a => a | None => Generic.e_m env end)))
  | Generic.ws_entry i => match nth_error args i with Some a => U a | None => None end end.
Local Lemma layout_term_relabel f D p' p s starts sl :
  env_agree p' p ->
  (forall a, wtm' f (rctx D) p' (rtm a) = option_map rtm (wtm f D p a)) ->
  word_layout_term (wtm' f (rctx D) p') (rsub s) p' starts sl =
    option_map rtm (word_layout_term (wtm f D p) s p starts sl).
Proof.
  intros [_ [m [_ [_ [_ [_ obj]]]]]] tm.
  destruct sl as [j|i]; cbn [word_layout_term].
  - now rewrite obj, m.
  - rewrite sub_terms_relabel, nth_error_map.
    destruct (nth_error (Generic.sub_terms s) i); cbn [option_map]; [apply tm|reflexivity].
Qed.

Local Definition candidate {N : Type}
  (cell : coh_name -> head N)
  (T : Ctx (head N) -> Generic.wenv -> Ty (head N) -> option (Ty (head N)))
  (U : Tm (head N) -> option (Tm (head N)))
  (view : head N -> option mm_name)
  (F : Ctx (head N)) (A : Ty (head N))
  (s : Sub (head N)) (env : Generic.wenv)
  (pF : Generic.wparts) (cols starts : list nat) : option (Tm (head N)) :=
  let envF := Generic.make_env view F pF cols in
  let ls := Generic.wlayout view F cols in
  match Generic.all_some (map (word_layout_ty (T F envF) F) ls),
        T F envF A,
        Generic.all_some (map (word_layout_term U s env starts) ls) with
  | Some Ts, Some A', Some ts =>
    let '(Th, A'', xs) := Generic.sorted_reading (fold_left extend Ts empty) A' in
    if globular_accept Th A'' then
      Some (coh_ cell Th A''
        (arguments (map (fun x => match nth_error ts x with Some a => a | None => var 0 end) xs)))
    else None
  | _, _, _ => None end.
Local Lemma candidate_relabel f D p' p F A s pF' pF cols starts :
  env_agree p' p -> parts_agree pF' pF ->
  (forall G q' q B, env_agree q' q ->
    wty' f (rctx G) q' (rty B) = option_map rty (wty f G q B)) ->
  (forall t, wtm' f (rctx D) p' (rtm t) = option_map rtm (wtm f D p t)) ->
  candidate rc' (wty' f) (wtm' f (rctx D) p') vw' (rctx F) (rty A) (rsub s) p' pF' cols starts =
    option_map rtm (candidate rc (wty f) (wtm f D p) vw F A s p pF cols starts).
Proof.
  intros env parts ty tm. unfold candidate. rewrite wlayout_relabel.
  pose proof (env_relabel F pF' pF cols parts) as envF.
  rewrite (ty F _ _ A envF).
  rewrite (list_map_agree rty (word_layout_ty (wty f F (Generic.make_env vw F pF cols)) F)).
  2: intros sl; apply layout_ty_relabel; intros; now apply ty.
  rewrite (list_map_agree rtm (word_layout_term (wtm f D p) s p starts)).
  2: intros; now apply layout_term_relabel.
  destruct (Generic.all_some (map (word_layout_ty (wty f F (Generic.make_env vw F pF cols)) F)
      (Generic.wlayout vw F cols))) as [Ts|],
    (wty f F (Generic.make_env vw F pF cols) A) as [B|],
    (Generic.all_some (map (word_layout_term (wtm f D p) s p starts) (Generic.wlayout vw F cols))) as [ts|];
    cbn [option_map]; try reflexivity.
  pose proof ((RenameContraction.fold_ctx_relabel (rho := rho)) Ts empty) as read_context.
  change (rctx (fold_left extend Ts empty) = fold_left extend (map rty Ts) empty) in read_context.
  rewrite <- read_context, sorted_reading_relabel.
  destruct (Generic.sorted_reading (fold_left extend Ts empty) B) as [[Th C] xs].
  cbn [sorted]. rewrite globular_accept_relabel.
  destruct (globular_accept Th C); cbn [option_map]; [|reflexivity].
  f_equal. rewrite (coh_relabel (rho := rho)), (RenameContraction.arguments_relabel (rho := rho)), map_map.
  f_equal. apply f_equal, map_ext. intros i.
  rewrite nth_error_map. now destruct (nth_error ts i).
Qed.

Local Lemma spans_relabel f D p' p F s pF' pF :
  env_agree p' p -> parts_agree pF' pF ->
  (forall B, wty' f (rctx D) p' (rty B) = option_map rty (wty f D p B)) ->
  Generic.all_some (map (fun y => option_map (fun z => (y,z))
    (word_span vw' (wty' f (rctx D) p') (rctx D) (rctx F) p' (rsub s) y)) (Generic.w_outs pF')) =
  Generic.all_some (map (fun y => option_map (fun z => (y,z))
    (word_span vw (wty f D p) D F p s y)) (Generic.w_outs pF)).
Proof.
  intros env [_ [_ [_ [outs _]]]] ty.
  rewrite outs. apply f_equal, map_ext. intros y. now rewrite (span_relabel f D F p' p s y env ty).
Qed.

Local Definition nested_word_branch {N : Type}
   (cell : coh_name -> head N)
   (T : Ctx (head N) -> Generic.wenv -> Ty (head N) -> option (Ty (head N)))
   (U : Tm (head N) -> option (Tm (head N)))
   (view : head N -> option mm_name)
   (G F : Ctx (head N)) (env : Generic.wenv) (A : Ty (head N)) (s : Sub (head N)) :=
  match Generic.wparts_of view F with
  | Some pF => match Generic.all_some (map (fun y => option_map (fun z => (y,z))
       (word_span view (T G env) G F env s y)) (Generic.w_outs pF)) with
    | Some spans =>
      let inside := flat_map (fun '(y, sp) => match sp with Some (a,b) => [(a,b,y)] | None => [] end) spans in
      let ordered := flat_map (fun j => match find (fun '(a, _, _) => a =? j) inside with
        | Some c => [c] | None => [] end) (seq 0 (Generic.e_m env)) in
      let fix tiles (j : nat) (xs : list (nat * nat * nat)) : bool := match xs with
        | [] => j =? Generic.e_m env | (a,b,_)::xs => (a =? j) && (a <? b) && tiles b xs end in
      if tiles 0 ordered && (length ordered =? length inside) &&
        forallb (fun '(y,sp) => match sp with Some _ => true | None =>
          length (Generic.in_vertex view F y) =? 1 end) spans then
        candidate cell T U view F A s env pF
          (map (fun '(_,_,y) => y) ordered) (map (fun '(a,_,_) => a) ordered)
      else None
    | None => None end
  | None => None end.
Local Lemma nested_word_relabel f D p' p F A s :
  env_agree p' p ->
  (forall G q' q B, env_agree q' q ->
    wty' f (rctx G) q' (rty B) = option_map rty (wty f G q B)) ->
  (forall t, wtm' f (rctx D) p' (rtm t) = option_map rtm (wtm f D p t)) ->
  nested_word_branch rc' (wty' f) (wtm' f (rctx D) p') vw' (rctx D) (rctx F) p' (rty A) (rsub s) =
    option_map rtm (nested_word_branch rc (wty f) (wtm f D p) vw D F p A s).
Proof.
  intros env ty tm. unfold nested_word_branch.
  pose proof (parts_relabel F) as pfs.
  destruct (Generic.wparts_of vw' (rctx F)) as [pF'|], (Generic.wparts_of vw F) as [pF|];
    cbn [option_agrees] in pfs; try contradiction; try reflexivity.
  pose proof env as [_ [m _]].
  rewrite (spans_relabel f D p' p F s pF' pF env pfs) by (intros; now apply ty).
  destruct (Generic.all_some _); [|reflexivity].
  rewrite m.
  assert (vertices : forallb (fun '(y,sp) => match sp with Some _ => true | None =>
      length (Generic.in_vertex vw' (rctx F) y) =? 1 end) l =
    forallb (fun '(y,sp) => match sp with Some _ => true | None =>
      length (Generic.in_vertex vw F y) =? 1 end) l).
  { induction l as [|[y [[a b]|]] l IH]; cbn [forallb]; now rewrite ?in_vertex_relabel, ?IH. }
  rewrite vertices. destruct (_ && _); [|reflexivity].
  now apply candidate_relabel.
Qed.

Local Lemma kept_relabel keep s n : Generic.kept (rsub keep) (rsub s) n = option_map rtm (Generic.kept keep s n).
Proof.
  unfold Generic.kept. rewrite !sub_terms_relabel, !nth_error_map. destruct (nth_error (Generic.sub_terms keep) n) as [[m| |]|]; cbn [option_map relabel_tm]; try reflexivity.
  now rewrite nth_error_map.
Qed.
Local Lemma args_relabel l r : rsub (fold_left sub_extend l r) = fold_left sub_extend (map rtm l) (rsub r).
Proof. revert r. induction l as [|a l IH]; intros r; [reflexivity|]. exact (IH (sub_extend r a)). Qed.
Lemma word_relabel f :
  (forall D p' p B, env_agree p' p ->
    wty' f (rctx D) p' (rty B) = option_map rty (wty f D p B)) /\
  (forall D p' p t, env_agree p' p ->
    wtm' f (rctx D) p' (rtm t) = option_map rtm (wtm f D p t)).
Proof.
  induction f as [|f [ty tm]]; [now split|].
  split; [now apply word_type_cases|].
  intros D p' p t env.
  destruct t as [i|F A s|k ix s].
  - pose proof env as [_ [_ [_ [_ [_ [slot _]]]]]].
    cbn [relabel_tm Generic.wtm]. rewrite slot. now destruct (Generic.e_slot p i).
  - destruct (vval D (coh F A s)) as [tree|] eqn:reading;
      [|now apply raw_word_coh_relabel].
    pose proof (vvalue_relabel D (coh F A s)) as values.
    cbn [Generic.wtm].
    fold (relabel_tm label) val val'. rewrite values, reading.
    apply word_map_branch_relabel, env.
  - pose proof (vvalue_relabel D (former k ix s)) as values.
    destruct (vval D (former k ix s)) as [tree|] eqn:reading.
    + cbn [Generic.wtm].
      fold (relabel_tm label) val val'. rewrite values, reading.
      apply word_map_branch_relabel, env.
    + cbn [Generic.wtm].
      fold (relabel_tm label) val val'. rewrite values, reading.
      destruct ix as [|F1 [|? ?] [| | A1 [|F [|? ?] [| | A [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try reflexivity.
      cbn [relabel_tm relabel_data].
      fold (relabel_ctx label) (relabel_ty label) (relabel_sub label).
      rewrite tree_head_relabel. destruct (Generic.is_plain rc (same_head eqM) k); [|reflexivity].
      rewrite relabel_sub_len, (list_map_agree rtm (Generic.kept keep s)) by (intros n; apply kept_relabel).
      destruct (Generic.all_some (map (Generic.kept keep s) (seq 0 (sub_len keep)))) as [args|]; [|reflexivity]. cbn [option_map].
      change (fold_left sub_extend (map rtm args) sub_empty) with (fold_left sub_extend (map rtm args) (rsub sub_empty)). rewrite <- args_relabel.
      set (s1 := fold_left sub_extend args sub_empty).
      change (nested_word_branch rc' (wty' f) (wtm' f (rctx D) p') vw' (rctx D) (rctx F) p' (rty A) (rsub s1) =
      option_map rtm (nested_word_branch rc (wty f) (wtm f D p) vw D F p A s1)).
      apply (nested_word_relabel f D p' p F A s1 env ty). intros. now apply tm.
Qed.

Local Definition reading_result (r : Ctx K * Ty K * list (option nat)) :=
  let '(D,A,slots) := r in (rctx D, rty A, slots).
Local Definition top_candidate {N : Type}
   (T : Ctx (head N) -> Generic.wenv -> Ty (head N) -> option (Ty (head N)))
   (view : head N -> option mm_name)
   (D : Ctx (head N)) (A : Ty (head N)) (p : Generic.wparts) (cols : list nat) :=
  let env := Generic.make_env view D p cols in
  let layout := Generic.wlayout view D cols in
  match Generic.all_some (map (word_layout_ty (T D env) D) layout),
    T D env A with
  | Some Ts, Some A' =>
    let '(Th,A'',xs) := Generic.sorted_reading (fold_left extend Ts empty) A' in
    if globular_accept Th A'' then
      Some (Th,A'',map (fun x => match nth_error layout x with
        | Some (Generic.ws_entry i) => Some i | _ => None end) xs)
    else None
  | _, _ => None end.
Local Lemma top_candidate_relabel f D A p' p cols : parts_agree p' p ->
  top_candidate (wty' f) vw' (rctx D) (rty A) p' cols =
  option_map reading_result (top_candidate (wty f) vw D A p cols).
Proof.
  intros parts. unfold top_candidate. rewrite wlayout_relabel.
  pose proof (env_relabel D p' p cols parts) as agrees.
  destruct (word_relabel f) as [ty _].
  rewrite (ty D _ _ A agrees).
  rewrite (list_map_agree rty (word_layout_ty (wty f D (Generic.make_env vw D p cols)) D)).
  2: intros sl; apply layout_ty_relabel; intros; now apply ty.
  destruct (Generic.all_some (map (word_layout_ty (wty f D (Generic.make_env vw D p cols)) D)
    (Generic.wlayout vw D cols))) as [Ts|],
    (wty f D (Generic.make_env vw D p cols) A) as [B|]; cbn [option_map]; try reflexivity.
  pose proof ((RenameContraction.fold_ctx_relabel (rho := rho)) Ts empty) as read_context.
  change (rctx (fold_left extend Ts empty) = fold_left extend (map rty Ts) empty) in read_context.
  rewrite <- read_context, sorted_reading_relabel.
  destruct (Generic.sorted_reading (fold_left extend Ts empty) B) as [[Th C] xs].
  cbn [sorted]. rewrite globular_accept_relabel.
  now destruct (globular_accept Th C).
Qed.
Local Lemma first_some_option_map {A B C : Type} (m : B -> C) (f : A -> option B) (g : A -> option C) xs :
  (forall x, g x = option_map m (f x)) ->
  Generic.first_some g xs = option_map m (Generic.first_some f xs).
Proof.
  intros agrees. induction xs; cbn [Generic.first_some]; [reflexivity|].
  rewrite agrees. now destruct (f a).
Qed.
Local Lemma forallb_pointwise {A : Type} (f g : A -> bool) xs :
  (forall x, f x = g x) -> forallb f xs = forallb g xs.
Proof. intros same. induction xs; cbn [forallb]; [reflexivity|now rewrite same, IHxs]. Qed.
Lemma word_reading_relabel D A :
  Generic.word_reading rc' rk vw' (rctx D) (rty A) =
    option_map reading_result (Generic.word_reading rc (same_head eqM) vw D A).
Proof.
  unfold Generic.word_reading. rewrite wcell_relabel, wbase_relabel.
  destruct (negb (Generic.wcell A)); [reflexivity|].
  pose proof (parts_relabel D) as parts.
  destruct (Generic.wparts_of vw' (rctx D)) as [p'|], (Generic.wparts_of vw D) as [p|];
    cbn [option_agrees] in parts; try contradiction; try reflexivity.
  destruct (Generic.wbase vw A); [|reflexivity].
  pose proof parts as [_ [leaves [root [outs _]]]].
  rewrite leaves, root, outs.
  destruct (negb (Generic.io_eqb p0 (Generic.w_leaves p, Generic.w_root p))); [reflexivity|].
  assert (have : filter (Generic.has_cells vw' (rctx D)) (Generic.w_outs p) =
    filter (Generic.has_cells vw D) (Generic.w_outs p)).
  { apply filter_ext, has_cells_relabel. }
  rewrite have.
  assert (places : map (Generic.shape_places vw' (rctx D)) (filter (Generic.has_cells vw D) (Generic.w_outs p)) =
    map (Generic.shape_places vw D) (filter (Generic.has_cells vw D) (Generic.w_outs p))).
  { apply map_ext, shape_places_relabel. }
  rewrite places.
  destruct (Generic.all_some _); [|reflexivity].
  apply first_some_option_map. intros asg. rewrite (columns_relabel D p' p asg parts).
  destruct (Generic.wcolumns vw D p asg) as [[[cols after] n]|]; [|reflexivity].
  rewrite wgap_relabel.
  assert (outside : forallb (fun y => Generic.mem y cols || (length (Generic.in_vertex vw' (rctx D) y) =? 1))
      (Generic.w_outs p) =
    forallb (fun y => Generic.mem y cols || (length (Generic.in_vertex vw D y) =? 1)) (Generic.w_outs p)).
  { apply forallb_pointwise. intros y. now rewrite in_vertex_relabel. }
  rewrite outside.
  destruct (_ && _); [|reflexivity].
  rewrite wfuel_relabel.
  change (top_candidate (wty' (Generic.wfuel D A)) vw' (rctx D) (rty A) p' cols =
    option_map reading_result (top_candidate (wty (Generic.wfuel D A)) vw D A p cols)).
  now apply top_candidate_relabel.
Qed.

Local Lemma word_case_relabel D A :
  Generic.word_case rc' rk vw' (rctx D) (rty A) =
    Generic.word_case rc (same_head eqM) vw D A.
Proof. unfold Generic.word_case. rewrite word_reading_relabel. now destruct (Generic.word_reading rc (same_head eqM) vw D A). Qed.
Local Lemma tree_side_relabel D A :
  Generic.tree_side rc' rk vw' (rctx D) (rty A) =
    Generic.tree_side rc (same_head eqM) vw D A.
Proof.
  destruct A as [|B s t [|g]|B s t]; [reflexivity|..].
  - destruct B as [|B b0 b1 g|B b0 b1].
    + exact (op_case_relabel D (arr star s t)).
    + pose proof (coh_case_relabel D (arrg B b0 b1 g) s t) as coh_eq.
      pose proof (cell_case_relabel D (arrg B b0 b1 g) s t) as cell_eq.
      pose proof (word_case_relabel D (arr (arrg B b0 b1 g) s t)) as word_eq.
      cbn [Generic.tree_side relabel_ty] in *.
      fold (relabel_ty label) (relabel_tm label) in *.
      now rewrite coh_eq, cell_eq, cell_gap_relabel, word_eq.
    + pose proof (coh_case_relabel D (eqv B b0 b1) s t) as coh_eq.
      pose proof (cell_case_relabel D (eqv B b0 b1) s t) as cell_eq.
      pose proof (word_case_relabel D (arr (eqv B b0 b1) s t)) as word_eq.
      cbn [Generic.tree_side relabel_ty] in *.
      fold (relabel_ty label) (relabel_tm label) in *.
      now rewrite coh_eq, cell_eq, cell_gap_relabel, word_eq.
  - pose proof (word_case_relabel D (arrg B s t (S g))) as word_eq.
    cbn [Generic.tree_side relabel_ty] in *.
    fold (relabel_ty label) (relabel_tm label) in *.
    rewrite coh_case_relabel, cell_case_relabel, cell_gap_relabel, word_eq. now destruct B.
  - pose proof (word_case_relabel D (eqv B s t)) as word_eq.
    cbn [Generic.tree_side relabel_ty] in *.
    fold (relabel_ty label) (relabel_tm label) in *.
    now rewrite coh_case_relabel, word_eq.
Qed.
Lemma kernel_accept_relabel D A :
  accept eqN (rctx D) (rty A) = accept eqM D A.
Proof.
  unfold accept, Generic.tree_accept.
  now rewrite globular_half_relabel, classic_relabel, tree_side_relabel.
Qed.
End Renaming.

Print Assumptions kernel_accept_relabel.
