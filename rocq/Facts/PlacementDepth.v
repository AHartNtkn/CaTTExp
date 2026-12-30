(* Depth of the displayed syntax inspected by placement. A generated pullback
   adds a fixed amount of depth, even when its arguments occur more than once. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import Substitution SourceSubstitution RelativePlacementSupport CoreFormation StarCommaWitnesses.

Fixpoint max_depth {A} (depth : A -> nat) (xs : list A) : nat :=
  match xs with [] => 0 | x :: xs => Nat.max (depth x) (max_depth depth xs) end.

Fixpoint ty_depth (A : ty) : nat :=
  match A with
  | star => 1
  | maps Xs Z => S (Nat.max (max_depth tm_depth Xs) (tm_depth Z))
  | cell _ _ B t u => S (Nat.max (ty_depth B) (Nat.max (tm_depth t) (tm_depth u)))
  end
with tm_depth (t : tm) : nat :=
  match t with
  | gen P _ => S (sg_depth P)
  | lft P args _ => S (Nat.max (sg_depth P) (max_depth tm_depth args))
  | coh _ _ args => S (max_depth tm_depth args)
  | _ => 1
  end
with sg_depth (P : sg) : nat :=
  match P with Sg _ es =>
    S ((fix depth es := match es with
       | [] => 0
       | e :: es => S (Nat.max (entry_depth e) (depth es))
       end) es)
  end
with entry_depth (e : entry) : nat :=
  match e with
  | proj B | over B => S (tm_depth B)
  | field A _ => S (ty_depth A)
  | over_value w _ | over_value_first w _ => S (value_depth w)
  | star_cell _ F G _ _ | star_cell_first F G _ _ => S (Nat.max (value_depth F) (value_depth G))
  | _ => 1
  end
with value_depth (w : value) : nat :=
  match w with
  | pulled X t N F => 16 + Nat.max (tm_depth X) (Nat.max (tm_depth t) (Nat.max (tm_depth N) (family_depth F)))
  | itself N F => S (Nat.max (tm_depth N) (family_depth F))
  | structure Z P => S (Nat.max (tm_depth Z) (sg_depth P))
  end
with family_depth (F : family) : nat :=
  match F with
  | Fam _ _ G => S (max_depth tm_depth G)
  | Val w => S (value_depth w)
  end.

Fixpoint entries_depth (es : list entry) : nat :=
  match es with [] => 0 | e :: es => S (Nat.max (entry_depth e) (entries_depth es)) end.

Lemma sg_entries_depth P : sg_depth P = S (entries_depth (entries P)).
Proof. now destruct P. Qed.

Lemma max_depth_member {A} (depth : A -> nat) xs x :
  In x xs -> depth x <= max_depth depth xs.
Proof. induction xs as [|y ys IH]; cbn [max_depth In]; [contradiction|].
  intros [<-|member]; [apply Nat.le_max_l|specialize (IH member); lia].
Qed.

Lemma entries_depth_member es e : In e es -> entry_depth e < entries_depth es.
Proof. induction es as [|y ys IH]; cbn [entries_depth In]; [contradiction|].
  intros [<-|member]; [lia|specialize (IH member); lia].
Qed.

Lemma base_type_depth A :
  max_depth tm_depth (fst (base_type A)) <= ty_depth A /\
  tm_depth (snd (base_type A)) <= ty_depth A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [base_type ty_depth tm_depth fst snd max_depth]; lia.
Qed.

Local Definition maximum_traverses {V : Type} (action : V -> tm -> tm) (margin : nat)
    (fits : V -> Prop) (t : tm) : Prop :=
  forall f, fits f -> tm_depth (action f t) <= tm_depth t + margin.

Local Lemma map_max_depth {V : Type} (action : V -> tm -> tm) margin fits f ts :
  list_all tm (maximum_traverses action margin fits) ts -> fits f ->
  max_depth tm_depth (map (action f) ts) <= max_depth tm_depth ts + margin.
Proof.
  intros all ready. induction all as [|t IH ts _ tail]; cbn [map max_depth]; try lia.
  pose proof (IH f ready). lia.
Qed.

Section TraverseDepth.
Context {V : Type} (v : V -> nat -> tm) (up : nat -> V -> V) (margin : nat).
Local Definition images_fit f := forall i, tm_depth (v f i) <= 1 + margin.
Context (lift_fit : forall k f, images_fit f -> images_fit (up k f)).
Local Definition depth_traverses {A} (depth : A -> nat) (action : V -> A -> A) (x : A) :=
  forall f, images_fit f -> depth (action f x) <= depth x + margin.

Local Lemma placement_depth_traversal :
  (forall A, depth_traverses ty_depth (tr_ty V v up) A) /\
  (forall t, maximum_traverses (tr_tm V v up) margin images_fit t) /\
  (forall E : tel, True) /\
  (forall P, depth_traverses sg_depth (tr_sg V v up) P) /\
  (forall e, depth_traverses entry_depth (tr_entry V v up) e) /\
  (forall w, depth_traverses value_depth (tr_value V v up) w) /\
  (forall F, depth_traverses family_depth (tr_fam V v up) F) /\
  (forall M : contraction_motive, True) /\
  (forall w : motive_value, True).
Proof.
  apply syntax_ind; intros; unfold depth_traverses, maximum_traverses in *; intros.
  all: try exact I.
  all: cbn [tr_ty tr_tm tr_entry tr_value tr_fam ty_depth tm_depth entry_depth value_depth family_depth].
  all: fold (tr_ty V v up) (tr_tm V v up) (tr_entry V v up) (tr_sg V v up)
    (tr_value V v up) (tr_fam V v up) in *.
  all: repeat match goal with
    | ready : images_fit ?f, IH : forall g, images_fit g -> _ |- _ =>
        pose proof (IH f ready); clear IH
    end.
  all: try solve [lia | now apply H].
  all: try match goal with
    | all_terms : list_all tm _ ?ts, ready : images_fit ?f
      |- context [max_depth tm_depth (map (tr_tm V v up ?f) ?ts)] =>
        pose proof (map_max_depth (tr_tm V v up) margin images_fit f ts all_terms ready)
    end.
  all: try solve [lia].
  match goal with all_entries : list_all entry _ _ |- _ =>
    induction all_entries as [|e head es all tail]
  end.
  - cbn [tr_sg sg_depth]. lia.
  - set (rest := entries (tr_sg V v up f (Sg d es))).
    change (S (entries_depth rest) <= S (entries_depth es) + margin) in tail.
    change (S (S (Nat.max (entry_depth (tr_entry V v up (up (total entry_size es) f) e))
      (entries_depth rest))) <= S (S (Nat.max (entry_depth e) (entries_depth es))) + margin).
    match goal with ready : images_fit ?f |- _ =>
      pose proof (head (up (total entry_size es) f) (lift_fit _ _ ready))
    end. lia.
Qed.
End TraverseDepth.

Local Lemma renaming_depth_bounds :
  (forall t f, tm_depth (ren f t) <= tm_depth t) /\
  (forall w f, value_depth (tr_value (nat -> nat) (fun f i => var (f i)) up_ren f w) <= value_depth w) /\
  (forall F f, family_depth (tr_fam (nat -> nat) (fun f i => var (f i)) up_ren f F) <= family_depth F).
Proof.
  pose proof (@placement_depth_traversal (nat -> nat) (fun f i => var (f i)) up_ren 0
    (fun _ _ _ _ => Nat.le_refl 1)) as (_ & terms & _ & _ & _ & values & families & _).
  unfold depth_traverses, maximum_traverses, images_fit in *.
  repeat split; intros; rewrite <- Nat.add_0_r; first [apply terms | apply values | apply families];
    intros; reflexivity.
Qed.

Lemma tm_depth_unwk n t : tm_depth (unwk n t) <= tm_depth t.
Proof. exact (Logic.proj1 renaming_depth_bounds t (fun i => i - n)). Qed.

Lemma tm_depth_wk n t : tm_depth (wk n t) = tm_depth t.
Proof.
  apply Nat.le_antisymm; [exact (Logic.proj1 renaming_depth_bounds t (Nat.add n))|].
  rewrite <- (unwk_wk n t) at 1. apply tm_depth_unwk.
Qed.

Lemma value_depth_wkv n w : value_depth (wkv n w) = value_depth w.
Proof.
  apply Nat.le_antisymm.
  - exact (Logic.proj1 (Logic.proj2 renaming_depth_bounds) w (Nat.add n)).
  - pose proof (Logic.proj1 (Logic.proj2 renaming_depth_bounds) (wkv n w) (fun i => i - n)) as lower.
    rewrite ren_value_as_sub, RelativePlacementSupport.lower_weakened_value in lower.
    exact lower.
Qed.

Lemma family_depth_wk n F : family_depth (wk_fam n F) <= family_depth F.
Proof. exact (Logic.proj2 (Logic.proj2 renaming_depth_bounds) F (Nat.add n)). Qed.

Lemma substituted_term_depth t f margin :
  (forall i, tm_depth (f i) <= 1 + margin) ->
  tm_depth (sub f t) <= tm_depth t + margin.
Proof.
  intros fits.
  assert (lift : forall k f, images_fit (fun f i => f i) margin f ->
    images_fit (fun f i => f i) margin (up_sub k f)).
  { intros k g ready i. unfold up_sub. destruct (i <? k).
    - cbn [tm_depth]. lia.
    - rewrite tm_depth_wk. apply ready. }
  exact (Logic.proj1 (Logic.proj2 (@placement_depth_traversal (nat -> tm)
    (fun f i => f i) up_sub margin lift)) t f fits).
Qed.

Local Lemma pull_template_depth i :
  tm_depth (gen (pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) i) <= 16.
Proof. vm_compute. lia. Qed.

Lemma pull_part_depth E X N p f i :
  tm_depth (gen (pull_sg E X N p f) i) <= 16 + max_depth tm_depth [f; p; N; X; E].
Proof.
  set (args := [f; p; N; X; E]).
  change (tm_depth (gen (pull_sg (sub (at_ args) (var 4)) (sub (at_ args) (var 3))
    (sub (at_ args) (var 2)) (sub (at_ args) (var 1)) (sub (at_ args) (var 0))) i) <=
    16 + max_depth tm_depth args).
  rewrite <- subst_pull_part.
  pose proof (pull_template_depth i).
  eapply Nat.le_trans; [apply substituted_term_depth with (margin := max_depth tm_depth args)|lia].
  intro j. destruct (Nat.lt_ge_cases j (length args)) as [inside|outside].
  - unfold at_. eapply Nat.le_trans; [apply max_depth_member, nth_In, inside|lia].
  - unfold at_. rewrite nth_overflow by exact outside. cbn [tm_depth]. lia.
Qed.

Local Lemma part_depth G i : tm_depth (part_of G i) <= S (max_depth tm_depth G).
Proof.
  unfold part_of. destruct (Nat.lt_ge_cases (7 - i) (length G)) as [inside|outside].
  - eapply Nat.le_trans; [apply max_depth_member, nth_In, inside|lia].
  - rewrite nth_overflow by exact outside. cbn [tm_depth]. lia.
Qed.

Fixpoint value_parts_depth w :
  tm_depth (val_total w) <= value_depth w /\ tm_depth (val_map w) <= value_depth w
with family_parts_depth F :
  tm_depth (fam_total F) <= family_depth F /\ tm_depth (fam_map F) <= family_depth F.
Proof.
  - destruct w as [X t N F|N F|Z P]; cbn [val_total val_map value_depth].
    + pose proof (family_parts_depth F) as [total map_]. unfold pull.
      split; eapply Nat.le_trans; [apply pull_part_depth| |apply pull_part_depth|].
      all: cbn [max_depth]; lia.
    + pose proof (family_parts_depth F) as [total map_]. split; lia.
    + cbn [tm_depth]. split; lia.
  - destruct F as [v s G|w]; cbn [fam_total fam_map family_depth].
    + split; apply part_depth.
    + pose proof (value_parts_depth w) as [total map_]. split; lia.
Qed.

Lemma value_total_depth w : tm_depth (val_total w) <= value_depth w.
Proof. exact (Logic.proj1 (value_parts_depth w)). Qed.

Lemma value_map_depth w : tm_depth (val_map w) <= value_depth w.
Proof. exact (Logic.proj2 (value_parts_depth w)). Qed.

Lemma value_source_depth w : tm_depth (val_source w) <= value_depth w.
Proof.
  destruct w as [X t N F|N F|Z P]; cbn [val_source value_depth]; try lia.
  destruct (nth_error (rev (entries P)) 1) as [e|] eqn:written; [|lia].
  assert (member : In e (entries P))
    by (apply (Logic.proj2 (in_rev _ _)); eapply nth_error_In; exact written).
  pose proof (entries_depth_member _ _ member) as smaller.
  rewrite sg_entries_depth.
  destruct e; try lia.
  - pose proof (tm_depth_unwk 1 B). cbn [entry_depth] in smaller. lia.
  - destruct A as [|Xs T|k g A t u]; try lia.
    pose proof (tm_depth_unwk 1 T). cbn [entry_depth ty_depth] in smaller. lia.
Qed.

Lemma family_depth_wk_eq n F : family_depth (wk_fam n F) = family_depth F.
Proof.
  apply Nat.le_antisymm; [apply family_depth_wk|].
  pose proof (Logic.proj2 (Logic.proj2 renaming_depth_bounds) (wk_fam n F) (fun i => i - n)) as lower.
  now rewrite StarCommaWitnesses.undo_family_weakening in lower.
Qed.

Lemma core_argument_depth Z : tm_depth Z < tm_depth (core Z).
Proof.
  assert (in_core : In (field (maps [var 0] (wk 1 Z)) [Some 1]) (entries (core_sg Z))).
  { rewrite CoreFormation.core_signature_shape. cbn [CoreFormation.core_entries entries In]. tauto. }
  pose proof (entries_depth_member _ _ in_core) as member.
  cbn [entry_depth ty_depth] in member. rewrite tm_depth_wk in member.
  cbn [core tm_depth]. rewrite sg_entries_depth. lia.
Qed.

Lemma structure_origin_depth Z P :
  over_core Z (entries P) -> value_depth (structure Z P) = tm_depth (gen P 0).
Proof.
  intro core_shape.
  assert (bound : tm_depth (core Z) <= entries_depth (entries P)).
  { unfold over_core in core_shape.
    remember (rev (entries P)) as reversed eqn:layout.
    destruct reversed as [|e [|f rest]]; [contradiction|now destruct e|].
    destruct e; try contradiction. destruct f as [|B| |A r| | | | | | | ]; try contradiction.
    - assert (member : In (proj B) (entries P)).
      { apply (Logic.proj2 (in_rev _ _)). rewrite <- layout. now right; left. }
      pose proof (entries_depth_member _ _ member) as depth.
      cbn [entry_depth] in depth. rewrite core_shape, tm_depth_wk in depth. lia.
    - assert (member : In (field A r) (entries P)).
      { apply (Logic.proj2 (in_rev _ _)). rewrite <- layout. now right; left. }
      pose proof (entries_depth_member _ _ member) as depth.
      rewrite core_shape in depth. cbn [entry_depth ty_depth] in depth.
      rewrite tm_depth_wk in depth. lia. }
  pose proof (core_argument_depth Z).
  cbn [value_depth tm_depth]. rewrite sg_entries_depth. lia.
Qed.

Lemma pull_origin_depth E X N p f : tm_depth E < tm_depth (pull E X N p f).
Proof.
  assert (written : exists r, nth_error (entries (pull_sg E X N p f)) 2 =
    Some (field (maps [var 0] (wk 1 E)) r)) by now eexists.
  destruct written as [r written]. apply nth_error_In in written.
  pose proof (entries_depth_member _ _ written) as depth.
  cbn [entry_depth ty_depth] in depth. rewrite tm_depth_wk in depth.
  cbn [pull tm_depth]. rewrite sg_entries_depth. lia.
Qed.

Local Ltac bound_subdepth :=
  first [assumption | apply Nat.le_refl | apply Nat.lt_le_incl; assumption |
    lazymatch goal with
    | |- _ < S _ => apply Nat.lt_succ_r; bound_subdepth
    | |- _ <= S _ => apply Nat.le_le_succ_r; bound_subdepth
    | |- _ <= Nat.max ?x ?y =>
        first [eapply Nat.le_trans with (m := x); [bound_subdepth | apply Nat.le_max_l] |
               eapply Nat.le_trans with (m := y); [bound_subdepth | apply Nat.le_max_r]]
    end].

Lemma star_comma_depth flip N X F x M G r :
  let depth := tm_depth (gen (star_comma_sg flip N X F x M G r) 0) in
  tm_depth N < depth /\ tm_depth X < depth /\ family_depth F < depth /\
  tm_depth M < depth /\ family_depth G < depth.
Proof.
  cbv zeta. cbn [tm_depth]. rewrite sg_entries_depth.
  destruct flip; cbn [star_comma_sg entries entries_depth entry_depth value_depth ty_depth].
  all: rewrite !tm_depth_wk, !family_depth_wk_eq.
  all: cbn [Nat.add]; repeat split; bound_subdepth.
Qed.

Lemma thenm_source_projection_depth X Y Z p q : tm_depth q < tm_depth (thenm X Y Z p q).
Proof.
  assert (shape : exists D A args, thenm X Y Z p q = coh D A (q :: args))
    by repeat eexists.
  destruct shape as (D & A & args & ->). cbn [tm_depth max_depth]. lia.
Qed.

Lemma ordinary_comma_depth flip g N X P n x :
  let depth := tm_depth (gen (comma_ob_sg flip g N X P n x) 0) in
  tm_depth N < depth /\ tm_depth X < depth /\ tm_depth P < depth /\
  tm_depth n < depth /\ tm_depth x < depth.
Proof.
  cbv zeta. cbn [tm_depth]. rewrite sg_entries_depth.
  destruct flip.
  - assert (shape : exists r r' r'',
      entries (comma_ob_sg true g N X P n x) =
      [field (cell To g (maps [var 2] (wk 3 P))
        (thenm (var 2) (wk 3 X) (wk 3 P) (var 1) (wk 3 x))
        (thenm (var 2) (wk 3 N) (wk 3 P) (var 0) (wk 3 n))) r;
        field (maps [var 1] (wk 2 N)) r'; field (maps [var 0] (wk 1 X)) r''; carrier])
      by repeat eexists.
    destruct shape as (r & r' & r'' & ->).
    pose proof (thenm_source_projection_depth (var 2) (wk 3 X) (wk 3 P) (var 1) (wk 3 x)) as first.
    pose proof (thenm_source_projection_depth (var 2) (wk 3 N) (wk 3 P) (var 0) (wk 3 n)) as second.
    cbn [entries_depth entry_depth ty_depth].
    rewrite !tm_depth_wk in *. repeat split; bound_subdepth.
  - assert (shape : exists r r' r'',
      entries (comma_ob_sg false g N X P n x) =
      [field (cell To g (maps [var 2] (wk 3 P))
        (thenm (var 2) (wk 3 N) (wk 3 P) (var 1) (wk 3 n))
        (thenm (var 2) (wk 3 X) (wk 3 P) (var 0) (wk 3 x))) r;
        field (maps [var 1] (wk 2 X)) r'; field (maps [var 0] (wk 1 N)) r''; carrier])
      by repeat eexists.
    destruct shape as (r & r' & r'' & ->).
    pose proof (thenm_source_projection_depth (var 2) (wk 3 N) (wk 3 P) (var 1) (wk 3 n)) as first.
    pose proof (thenm_source_projection_depth (var 2) (wk 3 X) (wk 3 P) (var 0) (wk 3 x)) as second.
    cbn [entries_depth entry_depth ty_depth].
    rewrite !tm_depth_wk in *. repeat split; bound_subdepth.
Qed.
