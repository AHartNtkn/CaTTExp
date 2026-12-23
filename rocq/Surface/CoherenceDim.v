From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Pasting Weakening GraySupport GraySupportFacts GrayDual
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.DualCoh.
From CaTTExp Require Surface.Collapse.
Import ListNotations.

(* A well typed coherence of T has no cell in its context above its own dimension.
   This is the hypothesis [coherence_dim] of Collapse.v, for every table of formers
   in which no head has a shape. Only (DES)'s destructors have one, so tables with
   (DES) are not covered. *)
Section CoherenceDim.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K).
Hypothesis no_shapes : forall k ix r, head (rule_of kit) k ix = Some r -> shape r = None.
Local Abbreviation okctx := (ok_ctx sig kit).
Local Abbreviation okty := (ok_ty sig kit).
Local Abbreviation oktm := (ok_tm sig kit).
Local Abbreviation oksub := (ok_sub sig kit).

(* The dimension of a variable in its hom, and the total of a tuple *)
Definition weight (G : Ctx K) v := match lookup G v with Some A => pred (dim K A) | None => 0 end.
Definition total G (x : tuple) := fold_right (fun v n => weight G v + n) 0 x.
Definition bounded G n (X : support) := forall x, In x X -> total G x <= n.

Lemma total_app G x y : total G (x ++ y) = total G x + total G y.
Proof. induction x; cbn; [reflexivity|]. unfold total in *. lia. Qed.

(* ** The entries of a context *)
Lemma entries_lookup (G : Ctx K) v A : In (v, A) (entries G) <-> lookup G v = Some A.
Proof.
  induction G as [|G IH B]; cbn [entries lookup]; [easy|]. rewrite in_app_iff, IH. cbn [In].
  destruct (Nat.eqb_spec v (len G)) as [->|other].
  - split; [|intros [= ->]; auto]. intros [found|[[= <-]|[]]]; [|reflexivity].
    apply lookup_bound in found. lia.
  - split; [intros [found|[[= <- _]|[]]]; [exact found|easy]|auto].
Qed.

(* In a pasting context the ends of a type are variables, and the last object is
   not the first entry *)
Inductive good (G : Ctx K) : Ty K -> Prop :=
| good_star : good G star
| good_arr A x y : good G A -> (A = star -> y <> 0 /\ lookup G y = Some star) -> good G (arr A (var x) (var y)).
Lemma good_extend G A B : good G A -> good (extend G B) A.
Proof.
  induction 1 as [|A x y _ IH object]; constructor; [exact IH|]. intros e. destruct (object e) as [no found].
  split; [exact no|now apply lookup_extend].
Qed.
Lemma good_endpoints G A : good G A -> A <> star ->
  exists a b, endpoints A = Some (a, var b) /\ b <> 0 /\ lookup G b = Some star.
Proof.
  induction 1 as [|A x y g IH object]; [easy|]. intros _. destruct A as [|A t u].
  - destruct (object eq_refl). cbn. eauto.
  - destruct (IH ltac:(discriminate)) as (a & b & rest). exists a, b. exact rest.
Qed.

Lemma dangling_good (G : Ctx K) x A : dangling G x A ->
  good G A /\ len G <> 0 /\ lookup G 0 = Some star /\ forall v B, lookup G v = Some B -> good G B.
Proof.
  induction 1 as [|G x A d (gA & no & first & all)|G f A x y d (gA & no & first & all)].
  - split; [constructor|]. split; [easy|]. split; [reflexivity|]. intros v B. cbn.
    destruct (Nat.eqb v 0); [|easy]. intros [= <-]. constructor.
  - assert (last : lookup (extend (extend G A) (arr A (var x) (var (len G)))) (len G) = Some A).
    { apply lookup_extend. cbn [lookup]. now rewrite Nat.eqb_refl. }
    assert (new : good (extend (extend G A) (arr A (var x) (var (len G)))) (arr A (var x) (var (len G)))).
    { constructor; [now do 2 apply good_extend|]. intros e. split; [exact no|now rewrite last, e]. }
    split; [exact new|]. split; [easy|]. split; [now do 2 apply lookup_extend|]. intros v B. cbn [lookup len].
    destruct (Nat.eqb v (S (len G))); [now intros [= <-]|].
    destruct (Nat.eqb v (len G)); [intros [= <-]|intros found]; do 2 apply good_extend; eauto.
  - split; [now inversion gA|auto].
Qed.
Lemma pasting_good (G : Ctx K) v B : pasting G -> lookup G v = Some B -> good G B.
Proof. intros [D x d]. destruct (dangling_good D x star d) as (_ & _ & _ & all). exact (all v B). Qed.
Lemma pasting_first (G : Ctx K) : pasting G -> lookup G 0 = Some star.
Proof. intros [D x d]. now destruct (dangling_good D x star d) as (_ & _ & first & _). Qed.

(* ** The cells of a context and their dimensions *)
Lemma cell_entry (G : Ctx K) c : In c (cells G) -> exists A, lookup G (level c) = Some A /\
  hom_dim c = pred (dim K A) /\ (cell_src c, cell_tgt c) = cell_boundary A.
Proof.
  unfold cells. rewrite in_flat_map. intros ([v A] & entry & here). apply entries_lookup in entry.
  cbn [entry_cell] in here. destruct (endpoints A) as [[a [b|? ? ?|?|? ? ?]]|]; try easy.
  destruct (position b (objects G)); [|easy]. destruct (cell_boundary A) as [s t] eqn:ends.
  destruct here as [<-|[]]. cbn [level hom_dim cell_src cell_tgt]. exists A.
  split; [exact entry|]. split; [lia|now rewrite ends].
Qed.
Lemma cell_weight G c : In c (cells G) -> weight G (level c) = hom_dim c.
Proof. intros here. destruct (cell_entry G c here) as (A & found & e & _). unfold weight. now rewrite found, e. Qed.

Lemma hom_cell (G : Ctx K) h c : In h (homs G) -> In c (hom_cells h) -> In c (cells G).
Proof.
  unfold homs. rewrite in_map_iff. intros (k & <- & _). cbn [hom_cells]. rewrite filter_In. tauto.
Qed.

(* ** The top cells of a context have its total dimension *)
Lemma top_total (G : Ctx K) hs : (forall h, In h hs -> In h (homs G)) ->
  forall positive x, In x (maximal_chain positive hs) -> total G x = tensor_dim hs.
Proof.
  induction hs as [|h hs IH]; intros inside positive x; cbn [maximal_chain].
  - now intros [<-|[]].
  - rewrite product_cell_in. intros (v & y & -> & iv & iy). cbn [total fold_right tensor_dim].
    f_equal; [|exact (IH (fun h here => inside h (or_intror here)) _ y iy)].
    unfold piece in iv. rewrite Nat.eqb_refl in iv. apply in_map_iff in iv as (c & <- & here).
    apply filter_In in here as [here e]. apply Nat.eqb_eq in e. rewrite <- e. apply cell_weight.
    exact (hom_cell G h c (inside h (or_introl eq_refl)) here).
Qed.

(* ** The dimensions in the support of a typed term *)
Lemma image_total G D tops x : (forall v u, In u (nth v tops []) -> total G u <= weight D v) ->
  forall w, In w (image_tuple tops x) -> total G w <= total D x.
Proof.
  intros each. induction x as [|v x IH]; intros w; cbn [image_tuple]; [intros [<-|[]]; cbn; lia|].
  rewrite product_support_in. intros (u & y & -> & iu & iy). rewrite total_app.
  specialize (each v u iu). specialize (IH y iy). cbn [total fold_right]. unfold total in *. lia.
Qed.

Lemma nth_snoc_support (X : list support) x v :
  nth v (X ++ [x]) [] = if Nat.eqb v (length X) then x else nth v X [].
Proof.
  revert v. induction X as [|y X IH]; intros [|v]; cbn; try reflexivity; [now destruct v|apply IH].
Qed.

Fixpoint tm_bounded w G t A (d : oktm w G t A) {struct d} : pure_tm t -> bounded G (pred (dim K A)) (top_support t)
with sub_bounded w G s D ns (d : oksub w G s D ns) {struct d} : pure_sub s ->
  forall v u, In u (nth v (sub_tops s) []) -> total G u <= weight D v.
Proof.
  - destruct d as [G i A wf found|G D A t u s p wf ty side ds|G k ix r s found ds ps]; intros pt.
    + intros x [<-|[]]. cbn. unfold weight. rewrite found. lia.
    + destruct pt as (pD & pA & ps). pose proof (sub_bounded _ _ _ _ _ ds ps) as each.
      destruct (side_pure (rule_of kit) no_shapes D A t u side) as (_ & _ & _ & _ & gray).
      cbn [subst_ty dim]. rewrite GrayMarksSubst.subst_dim. cbn [pred].
      assert (top : A = star \/ GraySupport.coherence_case D A (term_support t A) (term_support u A) = false ->
        tensor_dim (homs D) = dim K A).
      { intros op. unfold gray_side, gray_coherence, gray_operation in gray. destruct A as [|B a b].
        - cbn [orb] in gray. apply andb_true_iff in gray as [e _]. now apply Nat.eqb_eq in e.
        - destruct op as [|op]; [discriminate|]. rewrite op in gray. cbn [orb] in gray.
          rewrite !andb_true_iff in gray. destruct gray as (_ & e & _). apply Nat.eqb_eq in e. now symmetry. }
      assert (all : tensor_dim (homs D) = dim K A -> bounded G (dim K A) (image_support (sub_tops s) (top_chain (homs D)))).
      { intros e w'. unfold image_support. rewrite in_flat_map. intros (x & ix & iw).
        pose proof (image_total G D (sub_tops s) x each w' iw) as le.
        rewrite (top_total D (homs D) (fun h here => here) true x ix) in le. lia. }
      cbn [top_support]. destruct A as [|B a b]; [apply all, top; now left|].
      fold (term_support t (arr B a b)). fold (term_support u (arr B a b)).
      destruct (GraySupport.coherence_case D (arr B a b) (term_support t (arr B a b)) (term_support u (arr B a b))) eqn:op;
        [|apply all, top; now right].
      intros w'. unfold image_support. now intros [].
    + destruct pt.
  - destruct d as [G ns wf ok|G s D t A ns ds dt ok]; intros ps v u; cbn [sub_tops].
    + now destruct v.
    + destruct ps as [ps pt]. rewrite nth_snoc_support, sub_tops_length, (proj2 (ok_sub_scope sig kit _ _ _ _ _ ds)).
      destruct (Nat.eqb_spec v (len D)) as [->|other].
      * intros here. unfold weight. cbn [lookup]. rewrite Nat.eqb_refl.
        rewrite <- (GrayMarksSubst.subst_dim sig A s). exact (tm_bounded _ _ _ _ dt pt u here).
      * intros here. unfold weight. cbn [lookup]. rewrite (proj2 (Nat.eqb_neq _ _) other).
        exact (sub_bounded _ _ _ _ _ ds ps v u here).
Qed.

(* Proved for the kernel's tables in Kernel/Presupposition.v ([ok_type]) *)
Hypothesis presupposed : forall w G t A, fitting sig w G -> oktm w G t A -> okty w G A.

Lemma type_bounded w G A : fitting sig w G -> okty w G A -> pure_ty A -> bounded G (pred (dim K A)) (type_support A).
Proof.
  intros fits. induction A as [|A IH t u]; intros typed pA; [easy|].
  destruct A as [|C a b]; [easy|]. destruct pA as (pB & pt & pu).
  assert (parts : inhabited (oktm w G t (arr C a b)) /\ inhabited (oktm w G u (arr C a b)))
    by (inversion typed; subst; split; now constructor).
  destruct parts as [[dt] [du]]. intros x.
  change (type_support (arr (arr C a b) t u)) with (type_support (arr C a b) ++ top_support t ++ top_support u).
  rewrite !in_app_iff. intros [here|[here|here]].
  - pose proof (IH (presupposed w G t _ fits dt) pB x here). cbn [dim pred] in *. lia.
  - pose proof (tm_bounded _ _ _ _ dt pt x here). cbn [dim pred] in *. lia.
  - pose proof (tm_bounded _ _ _ _ du pu x here). cbn [dim pred] in *. lia.
Qed.

(* ** Faces have a lower dimension *)
Lemma ends_found w (G : Ctx K) v A x y : okctx w G -> lookup G v = Some (arr A (var x) (var y)) ->
  lookup G x = Some A /\ lookup G y = Some A.
Proof.
  induction G as [|G IH B]; intros okG; [discriminate|]. cbn [lookup].
  assert (parts : inhabited (okctx w G) /\ inhabited (okty w G B)) by (inversion okG; subst; split; now constructor).
  destruct parts as [[okG'] [typed]]. destruct (Nat.eqb v (len G)).
  - intros [= ->]. inversion typed as [|G' A' t u dt du]; subst.
    inversion dt; subst. inversion du; subst. split; now apply (lookup_extend G).
  - intros found. destruct (IH okG' found). split; now apply (lookup_extend G).
Qed.

Section Faces.
Context (D : Ctx K) (shape : pasting D) (w : world K) (okD : okctx w D).

Lemma face_weight v u : In u (entry_faces (cells D) v) -> weight D u <= weight D v.
Proof.
  unfold entry_faces. destruct (find _ (cells D)) as [c|] eqn:here; [|easy].
  apply find_some in here as [here e]. apply Nat.eqb_eq in e. subst v.
  destruct (cell_entry D c here) as (A & found & hd & ends).
  destruct (Nat.eqb (hom_dim c) 0) eqn:flat; [easy|]. apply Nat.eqb_neq in flat.
  destruct (pasting_good D _ A shape found) as [|A x y gA _]; [easy|].
  destruct (ends_found w D _ _ _ _ okD found) as [ex ey]. unfold weight. rewrite found. cbn [dim pred].
  destruct A as [|C a b]; [now cbn in hd|]. injection ends as -> ->.
  intros [<-|[<-|[]]]; [rewrite ex|rewrite ey]; lia.
Qed.

Lemma faces_total x y : In y (tuple_faces (cells D) x) -> total D y <= total D x.
Proof.
  revert y. induction x as [|v x IH]; intros y; cbn [tuple_faces]; [easy|].
  rewrite in_app_iff, !in_map_iff. intros [(u & <- & here)|(z & <- & here)]; cbn [total fold_right].
  - pose proof (face_weight v u here). lia.
  - specialize (IH z here). unfold total in *. lia.
Qed.

Lemma down_bounded n X : bounded D n X -> bounded D n (down D X).
Proof.
  intros all. unfold down.
  assert (start : bounded D n (dedup X)) by (intros x here; apply all; now apply dedup_in).
  revert start. generalize (dedup X) as Y. induction (tensor_dim (homs D)) as [|fuel IH]; intros Y ok; [exact ok|].
  cbn [close_faces]. apply IH. intros x here. apply (proj1 (dedup_in _ _)) in here. apply in_app_iff in here as [here|here]; [now apply ok|].
  apply in_flat_map in here as (y & iy & here). pose proof (faces_total y x here). pose proof (ok y iy). lia.
Qed.
End Faces.

Lemma total_member (G : Ctx K) v x : In v x -> weight G v <= total G x.
Proof.
  induction x as [|u x IH]; [easy|]. cbn [total fold_right]. intros [->|here]; [lia|].
  specialize (IH here). unfold total in *. lia.
Qed.

(* ** The cells of a context are at most as high as their hom, and the homs add up *)
Lemma height_bound (hcs : list cell) c : In c hcs -> hom_dim c <= fold_right (fun c => Nat.max (hom_dim c)) 0 hcs.
Proof. induction hcs as [|d hcs IH]; [easy|]. cbn [fold_right]. intros [->|here]; [lia|specialize (IH here); lia]. Qed.
Lemma tensor_bound h hs : In h hs -> hom_height h <= tensor_dim hs.
Proof. induction hs as [|g hs IH]; [easy|]. cbn [tensor_dim fold_right]. intros [->|here]; [lia|]. specialize (IH here). unfold tensor_dim in IH. lia. Qed.

Lemma position_in n xs : In n xs -> exists k, position n xs = Some k /\ k < length xs.
Proof.
  induction xs as [|x xs IH]; [easy|]. cbn [position length]. intros here.
  destruct (Nat.eqb_spec n x); [exists 0; split; [reflexivity|lia]|].
  destruct here as [->|here]; [easy|]. destruct (IH here) as (k & -> & below). exists (S k). split; [reflexivity|lia].
Qed.
Lemma objects_in (G : Ctx K) b : lookup G b = Some star -> In b (objects G).
Proof.
  intros found. unfold objects. apply in_map_iff. exists (b, star). split; [reflexivity|].
  apply filter_In. split; [now apply entries_lookup|reflexivity].
Qed.

Lemma objects_first (G : Ctx K) : pasting G -> exists rest, objects G = 0 :: rest.
Proof.
  intros shape. pose proof (pasting_first G shape) as first. clear shape. induction G as [|G IH A]; [discriminate|].
  cbn [lookup] in first. unfold objects in *. cbn [entries]. rewrite filter_app, map_app.
  destruct G as [|G' A']; [injection first as ->; now exists []|].
  destruct (IH first) as [rest ->]. cbn [app]. eauto.
Qed.

Lemma weight_tensor (G : Ctx K) v : pasting G -> weight G v <= tensor_dim (homs G).
Proof.
  intros shape. unfold weight. destruct (lookup G v) as [A|] eqn:found; [|lia].
  assert (A = star \/ A <> star) as [->|e] by (destruct A; [now left|now right]); [cbn; lia|].
  destruct (good_endpoints G A (pasting_good G v _ shape found) e) as (a & b & ends & no & object).
  destruct (position_in b (objects G) (objects_in G b object)) as (k & pos & below).
  assert (k <> 0).
  { intros ->. destruct (objects G) as [|o os] eqn:list; [easy|]. cbn [position] in pos.
    destruct (Nat.eqb_spec b o) as [->|]; [|now destruct (position b os)].
    destruct (objects_first G shape) as [rest first]. rewrite list in first. injection first as -> _. now apply no. }
  destruct (cell_boundary A) as [s t'] eqn:bd.
  set (c := {| level := v; hom_index := k; hom_dim := dim K A - 1; cell_src := s; cell_tgt := t' |}).
  assert (here : In c (cells G)).
  { unfold cells. apply in_flat_map. exists (v, A). split; [now apply entries_lookup|].
    unfold entry_cell. rewrite ends, pos, bd. now left. }
  set (hcs := filter (fun c => Nat.eqb (hom_index c) k) (cells G)).
  assert (member : In c hcs) by (apply filter_In; split; [exact here|apply Nat.eqb_refl]).
  pose proof (height_bound hcs c member) as low. cbn [hom_dim c] in low.
  assert (inside : In {| hom_height := fold_right (fun c => Nat.max (hom_dim c)) 0 hcs; hom_cells := hcs |} (homs G)).
  { unfold homs. apply in_map_iff. exists k. split; [reflexivity|]. apply in_seq. lia. }
  pose proof (tensor_bound _ _ inside) as up. cbn [hom_height] in up. lia.
Qed.

Theorem coherence_dim D A t u i B : pasting D -> okty (top sig [] (len D)) D (arr A t u) ->
  kernel_side (rule_of kit) D A t u = true -> lookup D i = Some B -> dim K B <= S (dim K A).
Proof.
  intros shape typed side found. pose proof (ok_ty_ambient sig kit _ _ _ typed) as okD.
  destruct (side_pure (rule_of kit) no_shapes D A t u side) as (pD & pA & pt & pu & gray).
  assert (tm_ok : inhabited (oktm (top sig [] (len D)) D t A)) by (inversion typed; now constructor).
  destruct tm_ok as [dt]. pose proof (fitting_top sig [] D) as fits.
  assert (operation : tensor_dim (homs D) = dim K A -> weight D i <= dim K A)
    by (intros <-; now apply weight_tensor).
  assert (enough : weight D i <= dim K A).
  { unfold gray_side, gray_coherence, gray_operation in gray. destruct A as [|C a b].
    - cbn [orb] in gray. apply andb_true_iff in gray as [e _]. apply operation. now apply Nat.eqb_eq in e.
    - apply orb_true_iff in gray as [full|op].
      + unfold GraySupport.coherence_case in full. rewrite !andb_true_iff in full. destruct full as (_ & _ & full & _).
        unfold variable_full in full. rewrite forallb_forall in full.
        pose proof (lookup_bound _ _ _ found). specialize (full i ltac:(apply in_seq; lia)).
        apply orb_true_iff in full as [object|used].
        * apply existsb_exists in object as (o & here & e). apply Nat.eqb_eq in e. subst o.
          unfold objects in here. apply in_map_iff in here as ([o B'] & e & here). cbn in e. subst o.
          apply filter_In in here as [here star]. apply entries_lookup in here. rewrite found in here.
          injection here as <-. cbn in star. destruct B; [|discriminate]. unfold weight. rewrite found. cbn. lia.
        * apply uses_variable_spec in used as (x & here & member).
          assert (all : bounded D (pred (dim K (arr C a b))) (term_support t (arr C a b))).
          { intros y. unfold term_support. rewrite in_app_iff. intros [iy|iy].
            - exact (tm_bounded _ _ _ _ dt pt y iy).
            - exact (type_bounded _ _ _ fits (presupposed _ _ _ _ fits dt) pA y iy). }
          pose proof (down_bounded D shape _ okD _ _ all x here). pose proof (total_member D i x member). lia.
      + rewrite !andb_true_iff in op. destruct op as (_ & e & _). apply Nat.eqb_eq in e. now apply operation. }
  unfold weight in enough. rewrite found in enough. lia.
Qed.

(* The collapse lemma without that hypothesis. It has [presupposed] and [no_shapes]
   in its place, and the hypotheses about V_∞ and (P) as before. *)
Hypothesis eqb_const_refl : forall k, eqb_const sig k k = true.
Definition collapse_cell_no_shapes same_value value_subst P_input :=
  Collapse.collapse_cell sig eqb_const_refl kit same_value value_subst P_input presupposed coherence_dim.
Definition collapse_shape_no_shapes same_value value_subst J closed P_input :=
  Collapse.collapse_shape sig eqb_const_refl kit same_value value_subst J closed P_input presupposed coherence_dim.
End CoherenceDim.

Print Assumptions collapse_cell_no_shapes.
Print Assumptions collapse_shape_no_shapes.
