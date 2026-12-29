(* Assembly and typing of a coherence that plugs one multimap into a binary map. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionIdentity Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

(* A single multimap plugged into a binary multimap. The two declarations
   follow the objects, with the inner multimap first. *)
Local Definition input_names (offset count : nat) := rev (seq offset count).
Local Definition vars_at (offset count : nat) := map var (input_names offset count).
Local Definition inserted_name (lf : bool) n := if lf then S n else S (S n).
Local Definition untouched_name (lf : bool) n := if lf then S (S n) else S n.
Local Definition insert_inputs {X : Type} (lf : bool) (x : X) (xs : list X) :=
  if lf then x :: xs else xs ++ [x].
Local Definition binary_inner lf n : ty := maps (vars_at 0 n) (var (inserted_name lf n)).
Local Definition binary_outer n : ty := maps [var (n+3); var (n+2)] (var (n+1)).
Local Definition binary_context lf n := binary_outer n :: binary_inner lf n :: repeat star (n+3).
Local Definition binary_result lf n :=
  maps (map var (insert_inputs lf (untouched_name lf (n+2)) (input_names 2 n))) (var (n+2)).

Local Lemma input_names_member offset count i :
  In i (input_names offset count) <-> offset <= i < offset + count.
Proof. unfold input_names. now rewrite <- in_rev, in_seq. Qed.

Local Lemma reverse_lower_names o n :
  map (fun i => o+n-1-i) (seq 0 n) = input_names o n.
Proof.
  apply nth_ext with (d := (o+n-1)) (d' := 0).
  - unfold input_names. now rewrite length_map, length_rev, !length_seq.
  - rewrite length_map, length_seq. intros i inside.
    rewrite (@nth_indep nat _ i (o+n-1) (o+n-1-0)) by now rewrite length_map, length_seq.
    unfold input_names. rewrite map_nth, seq_nth, rev_nth, length_seq, seq_nth; try lia.
    now rewrite length_seq.
Qed.

Local Lemma lower_vars_at o n : map (lower (o+n)) (vs 0 n) = vars_at o n.
Proof. unfold vs, lower, vars_at. now rewrite !map_map, <- reverse_lower_names, map_map. Qed.

Local Lemma lower_vars_from n o k :
  map (lower (o+k+n)) (vs k n) = vars_at o n.
Proof.
  assert (numbered : seq k n = map (Nat.add k) (seq 0 n)).
  { revert k. induction n; intros k; [reflexivity|].
    rewrite !seq_S, map_app, <- IHn. reflexivity. }
  unfold vs. rewrite numbered, map_map.
  transitivity (map (lower (o+n)) (vs 0 n)).
  - unfold vs. rewrite !map_map. apply map_ext_in.
    intros i inside. apply in_seq in inside. unfold lower. cbn [ren tr_tm]. f_equal. lia.
  - apply lower_vars_at.
Qed.

Local Lemma tel_context_stars n i acc :
  tel_ctx_from i (repeat star n) acc = repeat star n ++ acc.
Proof.
  revert i acc. induction n as [|n IH]; intros i acc; [reflexivity|].
  cbn [repeat tel_ctx_from lower_ty ren_ty tr_ty]. rewrite IH.
  change (repeat star n ++ [star] ++ acc = repeat star (S n) ++ acc).
  rewrite app_assoc. f_equal. change (repeat star n ++ repeat star 1 = repeat star (S n)).
  rewrite <- repeat_app. now replace (n+1) with (S n) by lia.
Qed.

Local Lemma tel_context_app i D E acc :
  tel_ctx_from i (D ++ E) acc = tel_ctx_from (length D + i) E (tel_ctx_from i D acc).
Proof.
  revert i acc. induction D as [|A D IH]; intros i acc; [reflexivity|].
  cbn [app tel_ctx_from length]. rewrite IH.
  now replace (length D + S i) with (S (length D) + i) by lia.
Qed.

Local Lemma binary_whisk_formula (lf : bool) A R C Ws f g :
  term (whisk (if lf then [None; Some (Ws, f)] else [Some (Ws, f); None]) None
    (map_cel (if lf then [A;R] else [R;A]) C g)) =
  coh (binary_context lf (length Ws)) (binary_result lf (length Ws))
    (g :: f :: rev Ws ++ C :: if lf then [R; A] else [A; R]).
Proof.
  set (n := length Ws).
  destruct lf;
    cbn [term whisk dim hom_of map_cel whisk_ trivial forallb andb faces inputs base_of length
      plug_obs plug_maps plug_ob_args plug_map_args flat_map output generic seq combine
      app map face_args ty_of fold_left whisk_hom base_ty flat_ins firstn gap_of Nat.add].
  all: unfold gencoh, tel_ctx.
  all: fold n.
  all: repeat rewrite app_nil_r.
  all: rewrite !length_app, repeat_length.
  all: rewrite !tel_context_app, !tel_context_stars, !repeat_length.
  all: cbn [tel_ctx_from length app rev lower_ty ren_ty tr_ty].
  all: rewrite !rev_app_distr; cbn [rev app].
  all: unfold binary_context, binary_inner, binary_outer, binary_result, insert_inputs,
     untouched_name, inserted_name.
  all: change (vs 0 2) with [var 0; var 1].
  all: cbn [flat_ins map app].
  all: repeat rewrite app_nil_r.
  all: rewrite <- repeat_app.
  all: repeat rewrite <- app_assoc.
  all: cbn [app map].
  all: try rewrite !map_app; cbn [map app].
  all: assert (inner_lower : map (lower (n+3)) (vs 3 n) = vars_at 0 n)
    by (replace (n+3) with (0+3+n) by lia; apply lower_vars_from).
  all: assert (result_lower : map (lower (3+(n+2))) (vs 3 n) = vars_at 2 n)
    by (replace (3+(n+2)) with (2+3+n) by lia; apply lower_vars_from).
  all: match goal with
    | |- coh (_ :: maps ?xs _ :: _) _ _ = _ =>
      change xs with (map (lower (n+3)) (vs 3 n))
    end.
  all: rewrite inner_lower.
  all: match goal with
    | |- context [map ?lowering (vs 3 ?N)] =>
      change (map lowering (vs 3 N)) with (map (lower (3+(N+2))) (vs 3 N))
    end.
  all: rewrite result_lower.
  all: try rewrite <- map_app.
  all: repeat (f_equal; try lia).
Qed.

Local Lemma named_sources_injective Xs Ys : map var Xs = map var Ys -> Xs = Ys.
Proof.
  revert Ys. induction Xs as [|X Xs IH]; intros [|Y Ys] same; try discriminate; auto.
  injection same as -> same. f_equal. now apply IH.
Qed.

Local Lemma pieces_of_edges D names Xs Gs ins :
  (forall X, In X Xs -> forall c Ys, base_of (view (D c)) <> Some (map var Ys, var X)) ->
  pieces D names Gs ins Xs -> Gs = map GE Xs /\ ins = Xs.
Proof.
  intros no_vertices built. revert no_vertices.
  induction built as [|G Gs input ins X Xs root tail IH]; intros no_vertices; [auto|].
  destruct (IH (fun Y inside => no_vertices Y (or_intror inside))) as [-> ->].
  inversion root as [Y inside typed | c Ys Y Ks ls inside output binding directed subtrees]; subst.
  - now split.
  - specialize (no_vertices X (or_introl eq_refl) c Ys). contradiction.
Qed.

Local Lemma edge_pieces D names Xs :
  Forall (fun X => In X names /\ D X = star) Xs ->
  pieces D names (map GE Xs) Xs Xs.
Proof.
  induction 1 as [|X Xs [inside typed] _ IH]; [constructor|].
  change (pieces D names (GE X :: map GE Xs) ([X] ++ Xs) (X :: Xs)).
  constructor; [now constructor|exact IH].
Qed.

Local Lemma only_edge_piece D names X G ins :
  (forall c Ys, base_of (view (D c)) <> Some (map var Ys, var X)) ->
  piece D names G ins X -> G = GE X /\ ins = [X].
Proof.
  intros no_vertices typed. inversion typed; subst; [auto|].
  exfalso. eapply no_vertices; eassumption.
Qed.

Local Lemma piece_shape D names G ins X :
  piece D names G ins X ->
  (G = GE X /\ ins = [X]) \/
  exists c roots Gs, G = GN c Gs /\
    base_of (view (D c)) = Some (map var roots, var X) /\ pieces D names Gs ins roots.
Proof. inversion 1; subst; eauto 8. Qed.

Local Lemma pieces_shape_cons D names Gs ins X Xs :
  pieces D names Gs ins (X :: Xs) ->
  exists G Hs first rest, Gs = G :: Hs /\ ins = first ++ rest /\
    piece D names G first X /\ pieces D names Hs rest Xs.
Proof. inversion 1; subst; eauto 8. Qed.

Section BinaryMaps.
Context (lf : bool) (D : look) (names Ws : list nat) (A R C : nat).

Local Definition binary_map :=
  GN 0 (insert_inputs lf (GE A) [GN 1 (map GE Ws)]).

Context (outer : D 0 = maps (map var (insert_inputs lf A [R])) (var C)).
Context (inner : D 1 = maps (map var Ws) (var R)).
Context (objects : forall c, 2 <= c -> D c = star).
Context (different : A <> R /\ A <> C /\ R <> C).
Context (sources : forall W, In W Ws -> W <> R /\ W <> C).

Local Lemma only_map_outputs c Ys X :
  base_of (view (D c)) = Some (map var Ys, var X) ->
  (c = 0 /\ X = C /\ Ys = insert_inputs lf A [R]) \/ (c = 1 /\ X = R /\ Ys = Ws).
Proof.
  intros binding. destruct c as [|[|c]].
  - rewrite outer in binding. cbn [view base_of] in binding.
    injection binding as word ->. left. repeat split. now apply named_sources_injective.
  - rewrite inner in binding. cbn [view base_of] in binding.
    injection binding as word ->. right. repeat split. now apply named_sources_injective.
  - rewrite objects in binding by lia. discriminate.
Qed.

Local Lemma binary_map_inner_only G ins :
  piece D names G ins R ->
  (G = GE R /\ ins = [R]) \/ (G = GN 1 (map GE Ws) /\ ins = Ws).
Proof.
  intros built. apply piece_shape in built as [edge|(c & roots & Gs & -> & binding & subtrees)].
  - now left.
  - apply only_map_outputs in binding as [(-> & same & ->)|(-> & _ & ->)]; [tauto|].
    right. apply pieces_of_edges in subtrees as [-> ->]; [auto|].
    intros X here c Ys binding. apply only_map_outputs in binding as [(_ & -> & _)|(_ & -> & _)];
      specialize (sources _ here); tauto.
Qed.

Local Lemma binary_map_piece_only G :
  piece D names G (insert_inputs lf A Ws) C -> G = binary_map.
Proof.
  assert (excluded : ~ In R (insert_inputs lf A Ws) /\ ~ In C (insert_inputs lf A Ws)).
  { assert (all : forall X, In X (insert_inputs lf A Ws) -> X = A \/ In X Ws).
    { intros X. destruct lf; cbn [insert_inputs].
      - cbn [In]. intuition congruence.
      - rewrite in_app_iff. cbn [In]. intuition congruence. }
    split; intro found; apply all in found as [->|here]; try tauto;
      specialize (sources _ here); tauto. }
  assert (one_A : forall G ins, piece D names G ins A -> G = GE A /\ ins = [A]).
  { intros H ls. apply only_edge_piece. intros c Ys binding.
    apply only_map_outputs in binding. tauto. }
  intros built. apply piece_shape in built as [[_ leaf]|(c & roots & Gs & -> & binding & subtrees)].
  - exfalso. apply (Logic.proj2 excluded). rewrite leaf. now left.
  - apply only_map_outputs in binding as [(-> & _ & ->)|(-> & same & ->)]; [|intuition congruence].
    pose proof (binary_map_inner_only) as inner_only.
    unfold binary_map. destruct lf; cbn [insert_inputs app] in subtrees |- *.
    + apply pieces_shape_cons in subtrees as (G0 & Gs0 & ls0 & ls_rest & -> & leaves & first & rest).
      apply pieces_shape_cons in rest as (G1 & Gs1 & ls1 & ls2 & -> & -> & second & last).
      inversion last; subst.
      destruct (one_A _ _ first) as [-> ->].
      apply inner_only in second as [[-> ->]|[-> ->]].
      * exfalso. apply (Logic.proj1 excluded). change (In R (A :: Ws)). rewrite leaves. now right; left.
      * reflexivity.
    + apply pieces_shape_cons in subtrees as (G0 & Gs0 & ls0 & ls_rest & -> & leaves & first & rest).
      apply pieces_shape_cons in rest as (G1 & Gs1 & ls1 & ls2 & -> & -> & second & last).
      inversion last; subst.
      destruct (one_A _ _ second) as [-> ->].
      apply inner_only in first as [[-> ->]|[-> ->]].
      * exfalso. apply (Logic.proj1 excluded). change (In R (Ws ++ [A])). rewrite leaves. now left.
      * reflexivity.
Qed.

Local Lemma binary_map_is_map :
  In 0 names -> In 1 names -> In A names -> In R names -> In C names ->
  2 <= A ->
  Forall (fun W => In W names /\ 2 <= W) Ws ->
  exactly_one (is_map D names (insert_inputs lf A Ws) C) [binary_map].
Proof.
  intros use_outer use_inner use_A use_R use_C pos_A use_Ws.
  assert (edge_A : piece D names (GE A) [A] A).
  { constructor; [exact use_A|now apply objects]. }
  assert (node_R : piece D names (GN 1 (map GE Ws)) Ws R).
  { eapply piece_vertex with (Xs := Ws).
    - exact use_inner.
    - exact use_R.
    - now rewrite inner.
    - rewrite inner. exact I.
    - apply edge_pieces. eapply Forall_impl; [|exact use_Ws].
      intros W [included bound]. now split; [|apply objects]. }
  split.
  - exists binary_map. split; [reflexivity|]. split.
    + unfold binary_map. eapply piece_vertex.
      * exact use_outer.
      * exact use_C.
      * now rewrite outer.
      * rewrite outer. exact I.
      * destruct lf; cbn [insert_inputs app].
        -- change (pieces D names [GE A; GN 1 (map GE Ws)] ([A] ++ Ws) [A; R]).
           constructor; [exact edge_A|].
           rewrite <- (app_nil_r Ws) at 2. constructor; [exact node_R|constructor].
        -- constructor; [exact node_R|].
           change (pieces D names [GE A] ([A] ++ []) [A]).
           constructor; [exact edge_A|constructor].
    + assert (edges_degree : forall Xs, fold_right (fun G k => degree D G + k) 0 (map GE Xs) = 0).
      { induction Xs; cbn [map fold_right degree]; auto. }
      unfold binary_map. destruct lf; cbn [insert_inputs app degree fold_right];
        rewrite outer, inner, (edges_degree Ws); reflexivity.
  - intros z (G & -> & built & _). now rewrite (binary_map_piece_only G built).
Qed.
End BinaryMaps.

Local Lemma seq_add_start n k o : seq (k+o) n = map (Nat.add k) (seq o n).
Proof.
  induction n as [|n IH] in o |- *; [reflexivity|].
  rewrite !seq_S, map_app, <- IH. replace (k + o + n) with (k + (o + n)) by lia. reflexivity.
Qed.

Local Lemma shift_vars_at m o n :
  map (wk m) (vars_at o n) = vars_at (m+o) n.
Proof.
  unfold vars_at, input_names. rewrite map_map, seq_add_start, <- map_rev, map_map. reflexivity.
Qed.

Local Lemma binary_lookup_outer lf n :
  tyat (binary_context lf n) 0 =
  maps (map var (insert_inputs lf (untouched_name lf (n+2)) [inserted_name lf (n+2)])) (var (n+2)).
Proof.
  destruct lf; unfold binary_context, binary_outer, untouched_name, inserted_name;
    cbn [tyat nth_error wk_ty ren_ty tr_ty map wk ren tr_tm insert_inputs app]; repeat (f_equal; try lia).
Qed.

Local Lemma binary_lookup_inner lf n :
  tyat (binary_context lf n) 1 = maps (vars_at 2 n) (var (inserted_name lf (n+2))).
Proof.
  change (wk_ty 2 (binary_inner lf n) = maps (vars_at 2 n) (var (inserted_name lf (n+2)))).
  unfold binary_inner. change (maps (map (wk 2) (vars_at 0 n)) (wk 2 (var (inserted_name lf n))) =
    maps (vars_at 2 n) (var (inserted_name lf (n+2)))).
  rewrite shift_vars_at. destruct lf; cbn [inserted_name wk ren tr_tm]. all: repeat (f_equal; try lia).
Qed.

Local Lemma typed_context_cons Σ Γ B :
  derivable Σ (j_ty Γ B) -> derivable Σ (j_ctx (B :: Γ)).
Proof. intros formed. eapply derive; [apply r_ext|now constructor]. Qed.

Local Lemma star_context Σ n : derivable Σ (j_ctx (repeat star n)).
Proof.
  induction n as [|n IH].
  - eapply derive; [apply r_empty|constructor].
  - apply typed_context_cons. eapply derive; [apply r_star|now constructor].
Qed.

Local Lemma named_map_formed Σ Γ Xs Z :
  derivable Σ (j_ctx Γ) ->
  (forall i, In i (Z :: Xs) -> nth_error Γ i = Some star) ->
  derivable Σ (j_ty Γ (maps (map var Xs) (var Z))).
Proof.
  intros ctx lookup. eapply derive; [apply r_maps|].
  constructor; [exact ctx|]. apply Forall_map. constructor.
  - apply (variable_derivable Σ Γ Z star); [exact ctx|apply lookup; now left].
  - apply Forall_map, Forall_forall. intros i here.
    apply (variable_derivable Σ Γ i star); [exact ctx|apply lookup; now right].
Qed.

Local Lemma binary_context_formed Σ lf n : derivable Σ (j_ctx (binary_context lf n)).
Proof.
  unfold binary_context. apply typed_context_cons, (named_map_formed Σ _ [n+3;n+2]).
  - apply typed_context_cons, named_map_formed; [apply star_context|].
    intros i [<-|inside]; apply nth_error_repeat.
    + destruct lf; cbn [inserted_name]; lia.
    + apply input_names_member in inside. lia.
  - intros i inside. change (In i [n+1;n+3;n+2]) in inside.
    destruct i as [|i]; [cbn [In] in inside; lia|].
    cbn [nth_error]. apply nth_error_repeat. cbn [In] in inside. lia.
Qed.

Local Lemma binary_result_formed Σ lf n :
  derivable Σ (j_ty (binary_context lf n) (binary_result lf n)).
Proof.
  apply named_map_formed; [apply binary_context_formed|].
  assert (bound : forall i, In i (n+2 :: insert_inputs lf (untouched_name lf (n+2)) (input_names 2 n)) ->
    2 <= i < n+5).
  { intros i [<-|inside]; [lia|].
    destruct lf; cbn [insert_inputs untouched_name] in inside;
      try rewrite in_app_iff in inside; cbn [In] in inside;
      destruct inside as [this|this]; try (apply input_names_member in this; lia); intuition lia. }
  intros i inside. apply bound in inside. destruct i as [|[|i]]; try lia.
  cbn [binary_context nth_error]. apply nth_error_repeat. lia.
Qed.

Local Lemma object_args Σ Γ s :
  derivable Σ (j_ctx Γ) -> Forall (fun t => derivable Σ (j_tm Γ t star)) s ->
  derivable Σ (j_args Γ s (repeat star (length s))).
Proof.
  intros ctx. induction 1; [now apply arguments_empty_iff|].
  apply arguments_ext_iff. now split.
Qed.

Local Lemma vars_at_arguments prefix Ws suffix :
  map (at_ (prefix ++ rev Ws ++ suffix)) (input_names (length prefix) (length Ws)) = Ws.
Proof.
  apply nth_ext with (d := var 0) (d' := var 0).
  - unfold input_names. now rewrite length_map, length_rev, length_seq.
  - unfold input_names. rewrite length_map, length_rev, length_seq.
    intros i inside.
    rewrite (@nth_indep tm _ i (var 0) (at_ (prefix ++ rev Ws ++ suffix) 0))
      by now rewrite length_map, length_rev, length_seq.
    rewrite map_nth, rev_nth by now rewrite ?length_seq.
    rewrite length_seq, seq_nth by lia. unfold at_.
    rewrite app_nth2 by lia.
    replace (length prefix + (length Ws - S i) - length prefix) with (length Ws - S i) by lia.
    rewrite app_nth1 by (rewrite length_rev; lia).
    rewrite rev_nth by lia.
    replace (length Ws - S (length Ws - S i)) with i by lia.
    now apply nth_indep.
Qed.

Local Lemma at_after_rev prefix Ws suffix i :
  at_ (prefix ++ rev Ws ++ suffix) (length prefix + length Ws + i) = at_ suffix i.
Proof.
  unfold at_. rewrite app_nth2 by lia. rewrite app_nth2 by (rewrite length_rev; lia).
  rewrite !length_app, length_rev.
  replace (length prefix + length Ws + i - length prefix - length Ws) with i by lia.
  repeat (f_equal; try lia).
Qed.

Local Lemma named_map_substitute f Xs Z :
  sub_ty f (maps (map var Xs) (var Z)) = maps (map f Xs) (f Z).
Proof. cbn [sub_ty tr_ty tr_tm]. now rewrite map_map. Qed.

Local Lemma binary_instantiation (lf : bool) A R C Ws f g :
  let n := length Ws in
  let obs := rev Ws ++ C :: (if lf then [R; A] else [A; R]) in
  (binary_inner lf n)[^ obs] = maps Ws R /\
  (binary_outer n)[^ f :: obs] = maps (if lf then [A; R] else [R; A]) C /\
  (binary_result lf n)[^ g :: f :: obs] = maps (insert_inputs lf A Ws) C.
Proof.
  cbn zeta. set (n := length Ws).
  set (tail := C :: (if lf then [R; A] else [A; R])).
  set (obs := rev Ws ++ tail).
  assert (lookup0 : forall i j, i = n+j -> at_ obs i = at_ tail j).
  { intros i j ->. exact (at_after_rev [] Ws tail j). }
  assert (lookup1 : forall i j, i = S n+j -> at_ (f :: obs) i = at_ tail j).
  { intros i j ->. exact (at_after_rev [f] Ws tail j). }
  assert (lookup2 : forall i j, i = S (S n)+j -> at_ (g :: f :: obs) i = at_ tail j).
  { intros i j ->. exact (at_after_rev [g; f] Ws tail j). }
  assert (W0 : map (at_ obs) (input_names 0 n) = Ws).
  { exact (vars_at_arguments [] Ws tail). }
  assert (W2 : map (at_ (g :: f :: obs)) (input_names 2 n) = Ws).
  { exact (vars_at_arguments [g; f] Ws tail). }
  split.
  - unfold binary_inner, vars_at. rewrite named_map_substitute, W0.
    destruct lf; cbn [inserted_name].
    + rewrite (lookup0 _ 1) by lia. reflexivity.
    + rewrite (lookup0 _ 2) by lia. reflexivity.
  - split.
    + unfold binary_outer.
      change (sub_ty (at_ (f :: obs)) (maps (map var [n+3;n+2]) (var (n+1))) =
        maps (if lf then [A; R] else [R; A]) C).
      rewrite named_map_substitute. cbn [map].
      rewrite (lookup1 (n+3) 2), (lookup1 (n+2) 1), (lookup1 (n+1) 0) by lia.
      destruct lf; reflexivity.
    + unfold binary_result. rewrite named_map_substitute.
      rewrite (lookup2 (n+2) 0) by lia.
      destruct lf; cbn [insert_inputs untouched_name map].
      * rewrite W2, (lookup2 _ 2) by lia. reflexivity.
      * rewrite map_app, W2. cbn [map]. rewrite (lookup2 _ 1) by lia. reflexivity.
Qed.

Local Lemma binary_instantiated_args Σ Γ (lf : bool) A R C Ws f g :
  derivable Σ (j_ctx Γ) ->
  Forall (fun W => derivable Σ (j_tm Γ W star)) Ws ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ f (maps Ws R)) ->
  derivable Σ (j_tm Γ g (maps (if lf then [A;R] else [R;A]) C)) ->
  derivable Σ (j_sub Γ (g :: f :: rev Ws ++ C :: if lf then [R; A] else [A; R])
    (binary_context lf (length Ws))).
Proof.
  intros ctx inputs domain residual codomain inner outer.
  apply substitution_iff. split; [apply binary_context_formed|].
  unfold binary_context. rewrite !arguments_ext_iff.
  destruct (binary_instantiation lf A R C Ws f g) as (f_type & g_type & _).
  rewrite f_type, g_type. repeat split; try assumption.
  replace (length Ws + 3) with (length (rev Ws ++ C :: if lf then [R; A] else [A; R]))
    by (destruct lf; rewrite length_app, length_rev; cbn [length]; lia).
  apply object_args; [exact ctx|]. apply Forall_app. split.
  - now apply Forall_rev.
  - destruct lf; now repeat constructor.
Qed.

Local Lemma binary_lookup_object lf n i : 2 <= i -> tyat (binary_context lf n) i = star.
Proof.
  intros lower. destruct i as [|[|i]]; try lia.
  unfold tyat, binary_context. cbn [nth_error].
  destruct (nth_error (repeat star (n+3)) i) as [A|] eqn:binding; [|reflexivity].
  apply nth_error_In, repeat_spec in binding. now subst A.
Qed.

Local Lemma tree_edge_names Xs : flat_map tree_vars (map Edge Xs) = Xs.
Proof. induction Xs; cbn [flat_map tree_vars map app]; congruence. Qed.

Local Lemma planar_edges D Xs :
  Forall (fun i => D i = star) Xs -> Forall (planar D) (map Edge Xs).
Proof. induction 1; cbn [map]; constructor; auto using planar_edge. Qed.

Local Lemma binary_pasting lf n :
  pasting (tyat (binary_context lf n)) (seq 0 (length (binary_context lf n))).
Proof.
  set (C := n+2). set (A := untouched_name lf (n+2)).
  set (R := inserted_name lf (n+2)). set (Xs := input_names 2 n).
  set (D := tyat (binary_context lf n)).
  assert (obj : forall i, 2 <= i -> D i = star) by exact (binary_lookup_object lf n).
  assert (leaves : forall X, In X Xs -> 2 <= X < n+2).
  { intros X inside. unfold Xs in inside. apply input_names_member in inside. lia. }
  assert (nodeR : planar D (Vertex (Glob 1 []) 0 R (map Edge Xs))).
  { constructor.
    - apply obj. destruct lf; unfold R, inserted_name; lia.
    - lia.
    - constructor; [|constructor]. unfold D. rewrite binary_lookup_inner. f_equal. now rewrite map_map.
    - apply planar_edges, Forall_forall. intros X inside. specialize (leaves _ inside). now apply obj. }
  assert (edgeA : planar D (Edge A)).
  { constructor. apply obj. destruct lf; unfold A, untouched_name; lia. }
  exists (Vertex (Glob 0 []) 0 C (insert_inputs lf (Edge A) [Vertex (Glob 1 []) 0 R (map Edge Xs)])).
  split.
  - constructor.
    + apply obj. unfold C. lia.
    + lia.
    + constructor; [|constructor]. unfold D. rewrite binary_lookup_outer.
      destruct lf; reflexivity.
    + destruct lf; cbn [insert_inputs app]; repeat (first [assumption | constructor]).
  - assert (width : length (binary_context lf n) = S (S (n+3))).
    { cbn [binary_context length]. now rewrite repeat_length. }
    rewrite width. change (seq 0 (S (S (n+3)))) with (0 :: 1 :: seq 2 (n+3)).
    rewrite (seq_app n 3 2).
    replace (2+n) with (n+2) by lia. cbn [seq].
    replace (S (S (n+2))) with (n+4) by lia.
    replace (S (n+2)) with (n+3) by lia.
    change (Permutation (tree_vars (Vertex (Glob 0 []) 0 C
      (insert_inputs lf (Edge A) [Vertex (Glob 1 []) 0 R (map Edge Xs)])))
      (0 :: 1 :: seq 2 n ++ [n+2; n+3; n+4])).
    cbn [tree_vars globe_vars app]. destruct lf; cbn [insert_inputs flat_map tree_vars globe_vars app];
      rewrite tree_edge_names, ?app_nil_r.
    + change (Permutation ([C;0;A;R;1] ++ Xs) (0 :: 1 :: seq 2 n ++ [C;n+3;n+4])).
      eapply Permutation_trans with (l' := [0;1;C;n+3;n+4] ++ Xs).
      * apply Permutation_app_tail. unfold A, R, untouched_name, inserted_name.
        replace (S (S (n+2))) with (n+4) by lia.
        replace (S (n+2)) with (n+3) by lia.
        eapply Permutation_trans with (l' := [0;C;n+4;n+3;1]); [apply perm_swap|].
        apply perm_skip. eapply Permutation_trans with (l' := [1;C;n+4;n+3]).
        -- exact (Permutation_sym (Permutation_middle [C;n+4;n+3] [] 1)).
        -- apply perm_skip, perm_skip, perm_swap.
      * apply perm_skip, perm_skip.
        eapply Permutation_trans with (l' := Xs ++ [C;n+3;n+4]).
        -- exact (Permutation_app_comm [C;n+3;n+4] Xs).
        -- apply Permutation_app_tail, Permutation_sym, Permutation_rev.
    + change (Permutation ([C;0;R;1] ++ Xs ++ [A]) (0 :: 1 :: seq 2 n ++ [C;n+3;n+4])).
      eapply Permutation_trans with (l' := ([C;0;R;1] ++ [A]) ++ Xs).
      * rewrite <- app_assoc. apply (Permutation_app_head [C;0;R;1]), Permutation_app_comm.
      * eapply Permutation_trans with (l' := [0;1;C;n+3;n+4] ++ Xs).
        -- apply Permutation_app_tail. unfold A, R, untouched_name, inserted_name.
           replace (S (S (n+2))) with (n+4) by lia.
           replace (S (n+2)) with (n+3) by lia.
           eapply Permutation_trans with (l' := [0;C;n+4;1;n+3]); [apply perm_swap|].
           apply perm_skip. eapply Permutation_trans with (l' := [1;C;n+4;n+3]).
           ++ exact (Permutation_sym (Permutation_middle [C;n+4] [n+3] 1)).
           ++ apply perm_skip, perm_skip, perm_swap.
        -- apply perm_skip, perm_skip.
           eapply Permutation_trans with (l' := Xs ++ [C;n+3;n+4]).
           ++ exact (Permutation_app_comm [C;n+3;n+4] Xs).
           ++ apply Permutation_app_tail, Permutation_sym, Permutation_rev.
Qed.

Local Lemma maps_with_variables_free Xs Z : operation_free_ty (maps (map var Xs) (var Z)).
Proof. constructor; [apply Forall_map, Forall_forall; intros; constructor|constructor]. Qed.

Local Lemma binary_coherent lf n : coherent (binary_context lf n) (binary_result lf n).
Proof.
  assert (context_frees : Forall operation_free_ty (binary_context lf n)).
  { constructor; [constructor; repeat constructor|].
    constructor; [apply maps_with_variables_free|].
    apply Forall_forall. intros B inside. apply repeat_spec in inside as ->. constructor. }
  split; [discriminate|]. split; [exact context_frees|]. split; [apply maps_with_variables_free|].
  set (T := binary_context lf n).
  set (names := seq 0 (length T)).
  exists (State var names).
  assert (lookup : forall c, now T (State var names) c = tyat T c).
  { intros c. exact (sub_ty_identity (tyat T c) var (fun _ => eq_refl)). }
  split.
  - assert (no_eq : Forall (fun B => ~ is_eq B) T).
    { constructor; [simpl; tauto|]. constructor; [simpl; tauto|].
      apply Forall_forall. intros B inside. apply repeat_spec in inside. subst B. simpl; tauto. }
    apply (Logic.proj2 (equality_free_contraction T _ no_eq)).
    split; [reflexivity|apply binary_pasting].
  - change (SC (now T (State var names)) names (sub_ty var (binary_result lf n))).
    rewrite (sub_ty_identity _ var (fun _ => eq_refl)). unfold binary_result.
    assert (outer := binary_lookup_outer lf n).
    assert (inner := binary_lookup_inner lf n).
    set (D := now T (State var names)).
    assert (width : length T = n + 5).
    { unfold T. cbn [binary_context length]. rewrite repeat_length. lia. }
    exists [binary_map lf (input_names 2 n) (untouched_name lf (n+2))].
    apply Coherence.one_map. apply (binary_map_is_map lf D names (input_names 2 n)
      (untouched_name lf (n+2)) (inserted_name lf (n+2)) (n+2)).
    + unfold D. now rewrite lookup.
    + unfold D. now rewrite lookup.
    + unfold D. intros c lower. rewrite lookup. now apply binary_lookup_object.
    + destruct lf; unfold untouched_name, inserted_name; lia.
    + intros W inside. apply input_names_member in inside. destruct lf; unfold inserted_name; lia.
    + unfold names. apply in_seq. lia.
    + unfold names. apply in_seq. lia.
    + unfold names. apply in_seq. destruct lf; unfold untouched_name; lia.
    + unfold names. apply in_seq. destruct lf; unfold inserted_name; lia.
    + unfold names. apply in_seq. lia.
    + destruct lf; unfold untouched_name; lia.
    + apply Forall_forall. intros W inside. apply input_names_member in inside.
      split; [unfold names; apply in_seq|]; lia.
Qed.

Theorem binary_whisk_typed Σ Γ (lf : bool) A R C Ws f g :
  derivable Σ (j_ctx Γ) ->
  Forall (fun W => derivable Σ (j_tm Γ W star)) Ws ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ f (maps Ws R)) ->
  derivable Σ (j_tm Γ g (maps (if lf then [A; R] else [R; A]) C)) ->
  derivable Σ (j_tm Γ
    (term (whisk (if lf then [None; Some (Ws, f)] else [Some (Ws, f); None]) None
      (map_cel (if lf then [A; R] else [R; A]) C g)))
    (maps (if lf then A :: Ws else Ws ++ [A]) C)).
Proof.
  intros ctx inputs domain residual codomain inner outer.
  rewrite binary_whisk_formula.
  destruct (binary_instantiation lf A R C Ws f g) as (_ & _ & result).
  change (derivable Σ (j_tm Γ
    (coh (binary_context lf (length Ws)) (binary_result lf (length Ws))
      (g :: f :: rev Ws ++ C :: if lf then [R; A] else [A; R]))
    (maps (insert_inputs lf A Ws) C))).
  rewrite <- result.
  eapply derive; [apply r_tm; reflexivity|].
  constructor; [apply binary_result_formed|]. constructor.
  - eapply derive; [apply r_side, binary_coherent|constructor].
  - constructor; [|constructor]. now apply binary_instantiated_args.
Qed.
