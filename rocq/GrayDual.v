From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp Require Import Syntax Pasting TypingWith Weakening Subst DerivedWithBase
  PasteTree PasteDual Duality GraySupport GraySupportFacts Pure.
Import ListNotations.

(* Theorem D2 for the Gray side condition, in Rocq: gray_side is symmetric
   under D = D_{2,3,...} at well-formed coherences (side_dual of PasteDual.v).

   D keeps the objects and the order of the hom factors, and reverses every
   cell of hom dimension >= 1. So the cells of the dual pasting context are
   the cells of the original, renamed by the variable correspondence, with
   source and target exchanged. A piece of a hom below its top dimension then
   swaps sign, so every chain swaps sign (the sign rule of the tensor is
   unchanged, because the rule depends only on dimensions); maximal chains,
   lower chains and face closures do not depend on the sign. Supports of
   terms are renamed along the correspondence, and the two ends of a
   coherence are exchanged. Each conjunct of gray_side is therefore
   preserved, with the two boundary tests exchanged. *)

(* Supports up to their sets of tuples. *)
Definition seteq {A} (X Y : list A) := forall x, In x X <-> In x Y.
Infix "≈" := seteq (at level 70).

Lemma seteq_refl {A} (X : list A) : X ≈ X.
Proof. intros x. reflexivity. Qed.
Lemma seteq_sym {A} (X Y : list A) : X ≈ Y -> Y ≈ X.
Proof. intros h x. symmetry. apply h. Qed.
Lemma seteq_trans {A} (X Y Z : list A) : X ≈ Y -> Y ≈ Z -> X ≈ Z.
Proof. intros h1 h2 x. rewrite (h1 x). apply h2. Qed.
Lemma seteq_app {A} (X X' Y Y' : list A) : X ≈ X' -> Y ≈ Y' -> X ++ Y ≈ X' ++ Y'.
Proof. intros h1 h2 x. rewrite !in_app_iff, (h1 x), (h2 x). reflexivity. Qed.
Lemma seteq_app_comm {A} (X Y : list A) : X ++ Y ≈ Y ++ X.
Proof. intros x. rewrite !in_app_iff. tauto. Qed.
Lemma seteq_perm {A} (X Y : list A) : Permutation X Y -> X ≈ Y.
Proof. intros p x. split; apply Permutation_in; [exact p|now apply Permutation_sym]. Qed.
Lemma seteq_map {A B} (f : A -> B) X Y : X ≈ Y -> map f X ≈ map f Y.
Proof. intros h x. rewrite !in_map_iff. split; intros [a [e i]]; exists a; split; auto; now apply h. Qed.

Lemma support_eqb_seteq (X X' Y Y' : support) : X ≈ X' -> Y ≈ Y' -> support_eqb X Y = support_eqb X' Y'.
Proof.
  intros h1 h2. destruct (support_eqb X Y) eqn:e1; destruct (support_eqb X' Y') eqn:e2; auto.
  - rewrite support_eqb_spec in e1. assert (support_eqb X' Y' = true); [|congruence].
    rewrite support_eqb_spec. intros x. rewrite <- (h1 x), <- (h2 x). apply e1.
  - rewrite support_eqb_spec in e2. assert (support_eqb X Y = true); [|congruence].
    rewrite support_eqb_spec. intros x. rewrite (h1 x), (h2 x). apply e2.
Qed.

Lemma support_eqb_comm X Y : support_eqb X Y = support_eqb Y X.
Proof. unfold support_eqb. apply andb_comm. Qed.

Definition ren (s : nat -> nat) (X : support) : support := map (map s) X.

Definition injective (s : nat -> nat) := forall a b, s a = s b -> a = b.

Lemma map_injective (s : nat -> nat) : injective s -> forall x y, map s x = map s y -> x = y.
Proof.
  intros inj x. induction x as [|a x IH]; intros [|b y]; simpl; try discriminate; [reflexivity|].
  intros e. injection e as e1 e2. f_equal; auto.
Qed.

Lemma support_eqb_ren s (X Y : support) : injective s -> support_eqb (ren s X) (ren s Y) = support_eqb X Y.
Proof.
  intros inj. destruct (support_eqb X Y) eqn:e; destruct (support_eqb (ren s X) (ren s Y)) eqn:e'; auto.
  - rewrite support_eqb_spec in e. assert (support_eqb (ren s X) (ren s Y) = true); [|congruence].
    rewrite support_eqb_spec. intros x. unfold ren. now apply seteq_map.
  - rewrite support_eqb_spec in e'. assert (support_eqb X Y = true); [|congruence].
    rewrite support_eqb_spec. intros x.
    split; intros i; pose proof (in_map (map s) _ _ i) as h; apply e' in h;
      apply in_map_iff in h as [y [ey iy]]; apply map_injective in ey; auto; now subst.
Qed.

Lemma product_cell_in xs ys w :
  In w (product_cell xs ys) <-> exists x y, w = x :: y /\ In x xs /\ In y ys.
Proof.
  unfold product_cell. rewrite in_flat_map. split.
  - intros [x [ix h]]. apply in_map_iff in h as [y [<- iy]]. eauto.
  - intros (x & y & -> & ix & iy). exists x. split; [exact ix|]. now apply in_map.
Qed.

Lemma product_cell_seteq xs xs' ys ys' : xs ≈ xs' -> ys ≈ ys' -> product_cell xs ys ≈ product_cell xs' ys'.
Proof.
  intros h1 h2 w. rewrite !product_cell_in.
  split; intros (x & y & e & ix & iy); exists x, y; split; auto; split; [now apply h1|now apply h2|now apply h1|now apply h2].
Qed.

Lemma product_cell_ren s xs ys : product_cell (map s xs) (ren s ys) = ren s (product_cell xs ys).
Proof.
  unfold product_cell, ren. induction xs as [|x xs IH]; [reflexivity|].
  simpl. rewrite map_app, IH, !map_map. reflexivity.
Qed.

Lemma product_support_in xs ys w :
  In w (product_support xs ys) <-> exists x y, w = x ++ y /\ In x xs /\ In y ys.
Proof.
  unfold product_support. rewrite in_flat_map. split.
  - intros [x [ix h]]. apply in_map_iff in h as [y [<- iy]]. eauto.
  - intros (x & y & -> & ix & iy). exists x. split; [exact ix|]. now apply in_map.
Qed.

Lemma product_support_seteq xs xs' ys ys' :
  xs ≈ xs' -> ys ≈ ys' -> product_support xs ys ≈ product_support xs' ys'.
Proof.
  intros h1 h2 w. rewrite !product_support_in.
  split; intros (x & y & e & ix & iy); exists x, y; split; auto; split; [now apply h1|now apply h2|now apply h1|now apply h2].
Qed.

Lemma product_support_ren s xs ys : product_support (ren s xs) (ren s ys) = ren s (product_support xs ys).
Proof.
  unfold product_support, ren. induction xs as [|x xs IH]; [reflexivity|].
  simpl. rewrite map_app, IH, !map_map. f_equal. apply map_ext. intros y. now rewrite map_app.
Qed.

Lemma ren_app s X Y : ren s (X ++ Y) = ren s X ++ ren s Y.
Proof. apply map_app. Qed.

Lemma ren_seteq s X Y : X ≈ Y -> ren s X ≈ ren s Y.
Proof. apply seteq_map. Qed.

Lemma flat_map_seteq {A B} (f g : A -> list B) X Y :
  X ≈ Y -> (forall x, In x X -> f x ≈ g x) -> flat_map f X ≈ flat_map g Y.
Proof.
  intros h fg w. rewrite !in_flat_map. split.
  - intros [x [ix iw]]. exists x. split; [now apply h|]. now apply (fg x ix).
  - intros [x [ix iw]]. assert (ix' : In x X) by now apply h. exists x. split; [exact ix'|]. now apply (fg x ix').
Qed.

Lemma dedup_seteq X : dedup X ≈ X.
Proof. intros w. apply dedup_in. Qed.

(* The objects of the dual context are those of the original, and the
   correspondence fixes them. *)
Fixpoint rootys (u : lforest) : list nat :=
  match u with lleaf => [] | lbr ly _ _ r => ly :: rootys r end.

Lemma rootys_ldual_root u : rootys (ldual_root u) = rootys u.
Proof. induction u; simpl; congruence. Qed.

Lemma rootys_lmap p u : rootys (lmap p u) = map p (rootys u).
Proof. induction u; simpl; congruence. Qed.

Lemma edges_rev_acc f : forall acc, edges (rev_acc f acc) = edges f + edges acc.
Proof.
  induction f as [|c IHc r IHr]; intros acc; [reflexivity|]. simpl.
  rewrite IHr. simpl. rewrite IHc. simpl. lia.
Qed.

Lemma rootys_posf_dual f : forall n, rootys (posf (dual_forest f) n) = rootys (posf f n).
Proof.
  induction f as [|c IHc r IHr]; intros n; [reflexivity|]. simpl.
  rewrite edges_rev_acc, IHr. simpl. now rewrite !Nat.add_0_r.
Qed.

Lemma map_fixed (p : nat -> nat) xs : map p xs = xs -> forall x, In x xs -> p x = x.
Proof.
  induction xs as [|a xs IH]; simpl; [tauto|]. intros e x [<-|i]; injection e as e1 e2; auto.
Qed.

Section Objects.
Context {K : Type}.

Lemma entries_ents (G : Ctx K) : entries G = ents G.
Proof. induction G; simpl; congruence. Qed.

Definition is_star (e : nat * Ty K) : bool := match snd e with star => true | _ => false end.

Lemma lgen_nonstar u : forall (A : Ty K) x e, A <> star -> In e (lgen u A x) -> is_star e = false.
Proof.
  induction u as [|ly lf c IHc r IHr]; intros A x e nA h; [destruct h|].
  simpl in h. destruct h as [<-|[<-|h]].
  - unfold is_star. simpl. destruct A; [congruence|reflexivity].
  - reflexivity.
  - apply in_app_or in h as [h|h]; [eapply IHc; [|exact h]; discriminate|eapply IHr; eauto].
Qed.

Lemma filter_nonstar (l : list (nat * Ty K)) : (forall e, In e l -> is_star e = false) -> filter is_star l = [].
Proof.
  induction l as [|e l IH]; intros h; [reflexivity|]. simpl.
  rewrite (h e (or_introl eq_refl)). apply IH. intros e' i. apply h. now right.
Qed.

Lemma filter_lgen_root u : forall x, filter is_star (lgen u (@star K) x) = map (fun l => (l, star)) (rootys u).
Proof.
  induction u as [|ly lf c IHc r IHr]; intros x; [reflexivity|]. simpl.
  rewrite filter_app, (filter_nonstar (lgen c _ lf)), IHr; [reflexivity|].
  intros e h. eapply lgen_nonstar; [|exact h]. discriminate.
Qed.

Lemma objects_ctx_of f : objects (ctx_of (K := K) f) = 0 :: rootys (posf f 1).
Proof.
  unfold objects. rewrite entries_ents, ents_ctx_of. simpl.
  change (filter (fun e => match snd e with star => true | _ => false end) (lgen (posf f 1) star 0))
    with (filter is_star (lgen (posf f 1) (@star K) 0)).
  rewrite filter_lgen_root, map_map. simpl. now rewrite map_id.
Qed.

Lemma objects_pcd (D : Ctx K) : inhabited (pasting D) -> objects (pcd D) = objects D.
Proof.
  intros [p]. rewrite <- (pasting_parse D p) at 2. unfold pcd.
  rewrite !objects_ctx_of. unfold dlab.
  rewrite erase_ldual_root, erase_posf, rootys_posf_dual. reflexivity.
Qed.

Lemma pcq_objects (D : Ctx K) : inhabited (pasting D) -> forall o, In o (objects D) -> pcq D o = o.
Proof.
  intros [p]. pose proof (f_equal rootys (pcq_lmap D)) as e.
  rewrite rootys_lmap in e. unfold dlab in e at 2. rewrite rootys_ldual_root in e.
  unfold dlab in e. rewrite erase_ldual_root, erase_posf, rootys_posf_dual in e.
  rewrite <- (pasting_parse D p). rewrite objects_ctx_of. intros o [<-|i]; [reflexivity|].
  rewrite (pasting_parse D p). apply (map_fixed _ _ e o i).
Qed.

Lemma pcq_beyond (G : Ctx K) j : inhabited (pasting G) -> len G <= j -> pcq G j = j.
Proof.
  intros [p] bound. unfold pcq. apply nth_overflow. simpl.
  rewrite labs_length. unfold dlab. rewrite erase_ldual_root, erase_posf.
  rewrite <- (pasting_parse G p), ctx_of_len in bound.
  assert (edges (dual_forest (parse G)) = edges (parse G)).
  { clear. induction (parse G) as [|c IHc r IHr]; [reflexivity|]. simpl.
    rewrite edges_rev_acc, IHr. simpl. lia. }
  lia.
Qed.

Lemma pcq_back (G : Ctx K) k : inhabited (pasting G) -> k < len G -> pcq (pcd G) (pcq G k) = k.
Proof.
  intros p bk. pose proof (pcq_invol (pcd G) k (inhabits (pcd_pasting G))) as e.
  rewrite (pcd_invol G p) in e. apply e. now rewrite (pcd_len G p).
Qed.

Lemma pcq_injective (G : Ctx K) : inhabited (pasting G) -> injective (pcq G).
Proof.
  intros p a b e.
  destruct (Nat.lt_ge_cases a (len G)) as [la|la]; destruct (Nat.lt_ge_cases b (len G)) as [lb|lb].
  - rewrite <- (pcq_back G a p la), <- (pcq_back G b p lb). now f_equal.
  - pose proof (pcq_range G a p la). rewrite (pcq_beyond G b p lb) in e. lia.
  - pose proof (pcq_range G b p lb). rewrite (pcq_beyond G a p la) in e. lia.
  - now rewrite (pcq_beyond G a p la), (pcq_beyond G b p lb) in e.
Qed.

(* Cells of the dual context. *)
Definition dcell (s : nat -> nat) (c : cell) : cell :=
  {| level := s (level c); hom_index := hom_index c; hom_dim := hom_dim c;
     cell_src := s (cell_tgt c); cell_tgt := s (cell_src c) |}.

Lemma flip_invol (A : Ty K) : flip (flip A) = A.
Proof.
  induction A as [|B IH t u]; [reflexivity|]. simpl.
  destruct (Nat.eqb (dim K B) 0) eqn:e; simpl; rewrite flip_dim, e, IH; reflexivity.
Qed.

Lemma ents_pcd (D : Ctx K) : inhabited (pasting D) ->
  Permutation (ents (pcd D)) (map (fun e => dent (rent (pcq (pcd D)) e)) (ents D)).
Proof.
  intros p. pose proof (pcd_perm (pcd D) (inhabits (pcd_pasting D))) as h.
  rewrite (pcd_invol D p) in h. apply (Permutation_map dent) in h.
  rewrite !map_map in h. unfold dent at 2 in h. simpl in h.
  replace (map (fun x => (fst x, flip (flip (snd x)))) (ents (pcd D))) with (ents (pcd D)) in h.
  - apply Permutation_sym. exact h.
  - rewrite <- (map_id (ents (pcd D))) at 1. apply map_ext. intros [a b]. simpl. now rewrite flip_invol.
Qed.

Lemma flip_arr (B : Ty K) a b : exists X y z, flip (arr B a b) = arr X y z.
Proof. simpl. destruct (Nat.eqb (dim K B) 0); eauto. Qed.

Lemma endpoints_flip (A : Ty K) : endpoints (flip A) = endpoints A.
Proof.
  induction A as [|B IH t u]; [reflexivity|].
  destruct B as [|B' a b]; [reflexivity|].
  assert (fl : flip (arr (arr B' a b) t u) = arr (flip (arr B' a b)) u t) by reflexivity.
  rewrite fl. destruct (flip_arr B' a b) as (X & y & z & e). rewrite e in IH |- *.
  exact IH.
Qed.

Lemma endpoints_vren s (A : Ty K) :
  endpoints (vren s A) = option_map (fun q => (vren_tm s (fst q), vren_tm s (snd q))) (endpoints A).
Proof.
  induction A as [|B IH t u]; [reflexivity|].
  destruct B as [|B' a b]; [reflexivity|]. exact IH.
Qed.

Lemma position_fixed s os b : injective s -> (forall o, In o os -> s o = o) ->
  position (s b) os = position b os.
Proof.
  intros inj fx. induction os as [|o os IH]; [reflexivity|]. simpl.
  rewrite IH by (intros o' i; apply fx; now right).
  pose proof (fx o (or_introl eq_refl)) as so.
  destruct (Nat.eqb_spec (s b) o) as [e|ne]; destruct (Nat.eqb_spec b o) as [e'|ne']; auto.
  - rewrite <- so in e. apply inj in e. contradiction.
  - subst. contradiction.
Qed.

Lemma vren_dim s (A : Ty K) : dim K (vren s A) = dim K A.
Proof. induction A; simpl; congruence. Qed.

Lemma endpoints_vo (A : Ty K) x y : vo A -> endpoints A = Some (x, y) -> exists j, y = var j.
Proof.
  induction A as [|B IH t u]; [discriminate|]. intros [hB [_ [j ->]]].
  destruct B as [|B' a b]; [simpl; intros e; injection e as _ <-; eauto|].
  intros e. exact (IH hB e).
Qed.

Lemma cell_boundary_dual s (A : Ty K) : vo A -> s 0 = 0 ->
  cell_boundary (flip (vren s A)) = (s (snd (cell_boundary A)), s (fst (cell_boundary A))).
Proof.
  intros hA z. destruct A as [|B t u]; [simpl; now rewrite z|].
  destruct hA as [hB [[x ->] [y ->]]].
  destruct B as [|B' a b]; [simpl; now rewrite z|].
  assert (fl : flip (vren s (arr (arr B' a b) (var x) (var y))) =
               arr (flip (vren s (arr B' a b))) (var (s y)) (var (s x))).
  { cbn [vren vren_tm]. change (flip (arr (arr (vren s B') (vren_tm s a) (vren_tm s b)) (var (s x)) (var (s y))) =
      arr (flip (arr (vren s B') (vren_tm s a) (vren_tm s b))) (var (s y)) (var (s x))). reflexivity. }
  rewrite fl. destruct (flip_arr (vren s B') (vren_tm s a) (vren_tm s b)) as (X & p & q & e).
  change (vren s (arr B' a b)) with (arr (vren s B') (vren_tm s a) (vren_tm s b)).
  rewrite e. reflexivity.
Qed.

Lemma entry_cell_dual os s (e : nat * Ty K) : vo (snd e) -> s 0 = 0 -> injective s ->
  (forall o, In o os -> s o = o) ->
  entry_cell os (dent (rent s e)) = map (dcell s) (entry_cell os e).
Proof.
  destruct e as [v A]. unfold dent, rent. simpl. intros hA z inj fx.
  unfold entry_cell. rewrite endpoints_flip, endpoints_vren.
  destruct (endpoints A) as [[x y]|] eqn:eA; [|reflexivity]. simpl.
  destruct (endpoints_vo A x y hA eA) as [j ->]. simpl.
  rewrite position_fixed by assumption.
  destruct (position j os) as [k|]; [|reflexivity].
  rewrite (cell_boundary_dual s A hA z).
  destruct (cell_boundary A) as [p q]. simpl. unfold dcell. simpl.
  now rewrite flip_dim, vren_dim.
Qed.

Lemma flat_map_map_dcell s (f : nat * Ty K -> list cell) l :
  flat_map (fun e => map (dcell s) (f e)) l = map (dcell s) (flat_map f l).
Proof. induction l as [|e l IH]; simpl; [reflexivity|]. now rewrite map_app, IH. Qed.

Theorem cells_pcd (D : Ctx K) : inhabited (pasting D) ->
  Permutation (cells (pcd D)) (map (dcell (pcq (pcd D))) (cells D)).
Proof.
  intros p. set (s := pcq (pcd D)).
  assert (pp : inhabited (pasting (pcd D))) by exact (inhabits (pcd_pasting D)).
  unfold cells. rewrite !entries_ents, (objects_pcd D p).
  eapply perm_trans; [apply (Permutation_flat_map (entry_cell (objects D))); apply (ents_pcd D p)|].
  rewrite flat_map_concat_map, map_map, <- flat_map_concat_map.
  rewrite <- flat_map_map_dcell. apply Permutation_refl'.
  assert (ext : forall (f g : nat * Ty K -> list cell) l,
    (forall e, In e l -> f e = g e) -> flat_map f l = flat_map g l).
  { intros f g l h. induction l as [|e l IH]; [reflexivity|]. simpl.
    rewrite (h e (or_introl eq_refl)), IH; [reflexivity|]. intros e' i. apply h. now right. }
  apply ext. intros [v A] i. apply entry_cell_dual.
  - destruct p as [q]. apply ents_lookup in i. rewrite <- (pasting_parse D q) in i.
    exact (ctx_of_vo _ _ _ i).
  - reflexivity.
  - exact (pcq_injective (pcd D) pp).
  - intros o io. apply (pcq_objects (pcd D) pp). now rewrite (objects_pcd D p).
Qed.

(* Homs of the dual context. *)
Definition hrel (s : nat -> nat) (h' h : hom) : Prop :=
  hom_height h' = hom_height h /\ Permutation (hom_cells h') (map (dcell s) (hom_cells h)).

Lemma filter_perm {A} (f : A -> bool) l l' : Permutation l l' -> Permutation (filter f l) (filter f l').
Proof.
  induction 1 as [|x l l' p IH|x y l|l l' l'' p1 IH1 p2 IH2]; simpl.
  - constructor.
  - destruct (f x); auto.
  - destruct (f x), (f y); auto using Permutation_refl. apply perm_swap.
  - eapply perm_trans; eauto.
Qed.

Lemma existsb_perm {A} (f : A -> bool) l l' : Permutation l l' -> existsb f l = existsb f l'.
Proof.
  induction 1; simpl; try congruence. destruct (f x), (f y); reflexivity.
Qed.

Lemma fold_max_perm (l l' : list cell) : Permutation l l' ->
  fold_right (fun c => Nat.max (hom_dim c)) 0 l = fold_right (fun c => Nat.max (hom_dim c)) 0 l'.
Proof. induction 1; simpl; lia. Qed.

Lemma filter_map_dcell s (f : cell -> bool) l :
  filter f (map (dcell s) l) = map (dcell s) (filter (fun c => f (dcell s c)) l).
Proof. induction l as [|c l IH]; simpl; [reflexivity|]. destruct (f (dcell s c)); simpl; congruence. Qed.

Lemma fold_max_dcell s (l : list cell) :
  fold_right (fun c => Nat.max (hom_dim c)) 0 (map (dcell s) l) = fold_right (fun c => Nat.max (hom_dim c)) 0 l.
Proof. induction l; simpl; congruence. Qed.

Theorem homs_pcd (D : Ctx K) : inhabited (pasting D) ->
  Forall2 (hrel (pcq (pcd D))) (homs (pcd D)) (homs D).
Proof.
  intros p. unfold homs. rewrite (objects_pcd D p).
  pose proof (cells_pcd D p) as pc.
  induction (seq 1 (length (objects D) - 1)) as [|k ks IH]; simpl; constructor; [|exact IH].
  set (f := fun c : cell => Nat.eqb (hom_index c) k).
  assert (pf : Permutation (filter f (cells (pcd D))) (map (dcell (pcq (pcd D))) (filter f (cells D)))).
  { eapply perm_trans; [apply filter_perm; exact pc|]. rewrite filter_map_dcell. apply Permutation_refl. }
  split; simpl; [|exact pf].
  rewrite (fold_max_perm _ _ pf). apply fold_max_dcell.
Qed.

End Objects.

Section Chains.
Variable s : nat -> nat.
Hypothesis inj : injective s.

Lemma hits_face_dcell i pos c w :
  hits_face i pos (dcell s c) (dcell s w) = hits_face i (negb pos) c w.
Proof.
  unfold hits_face, dcell. simpl. f_equal.
  destruct pos; simpl; destruct (Nat.eqb_spec (s (cell_tgt w)) (s (level c))) as [e|e];
    destruct (Nat.eqb_spec (cell_tgt w) (level c)); try apply inj in e; try congruence;
    destruct (Nat.eqb_spec (s (cell_src w)) (s (level c))) as [e'|e'];
    destruct (Nat.eqb_spec (cell_src w) (level c)); try apply inj in e'; congruence.
Qed.

Lemma map_level_dcell (l : list cell) : map level (map (dcell s) l) = map s (map level l).
Proof. rewrite !map_map. reflexivity. Qed.

Lemma existsb_dcell i pos c l :
  existsb (hits_face i pos (dcell s c)) (map (dcell s) l) = existsb (hits_face i (negb pos) c) l.
Proof. induction l as [|w l IH]; simpl; [reflexivity|]. now rewrite hits_face_dcell, IH. Qed.

Theorem piece_dual h' h : hrel s h' h -> forall i pos, piece h' i pos ≈ map s (piece h i (negb pos)).
Proof.
  intros [eh pc] i pos. unfold piece. rewrite eh.
  destruct (Nat.eqb i (hom_height h)).
  - apply seteq_perm. rewrite <- map_level_dcell. apply Permutation_map.
    eapply perm_trans; [apply filter_perm; exact pc|]. rewrite filter_map_dcell. apply Permutation_refl.
  - destruct (Nat.ltb i (hom_height h)); [|apply seteq_refl].
    apply seteq_perm. rewrite <- map_level_dcell. apply Permutation_map.
    set (P := fun c => (Nat.eqb (hom_dim c) i && negb (existsb (hits_face i pos c) (hom_cells h')))%bool).
    change (Permutation (filter P (hom_cells h'))
      (map (dcell s) (filter (fun c => (Nat.eqb (hom_dim c) i &&
         negb (existsb (hits_face i (negb pos) c) (hom_cells h)))%bool) (hom_cells h)))).
    eapply perm_trans; [apply filter_perm; exact pc|]. rewrite filter_map_dcell.
    apply Permutation_refl'. f_equal. apply filter_ext. intros c. unfold P.
    rewrite (existsb_perm _ _ _ pc). simpl. f_equal. f_equal.
    apply existsb_dcell.
Qed.

Lemma ren_flat_map {A} (f : A -> support) l : ren s (flat_map f l) = flat_map (fun x => ren s (f x)) l.
Proof. induction l; simpl; [reflexivity|]. now rewrite ren_app, IHl. Qed.

Theorem chain_dual hs' hs : Forall2 (hrel s) hs' hs ->
  forall k pos, chain pos k hs' ≈ ren s (chain (negb pos) k hs).
Proof.
  induction 1 as [|h' h hs' hs hh rel IH]; intros k pos.
  - simpl. destruct (Nat.eqb k 0); apply seteq_refl.
  - cbn [chain]. rewrite ren_flat_map. apply flat_map_seteq; [apply seteq_refl|]. intros i _.
    rewrite <- product_cell_ren. apply product_cell_seteq; [now apply piece_dual|].
    destruct (Nat.odd i); apply IH.
Qed.

Lemma piece_top_sign h p q : piece h (hom_height h) p = piece h (hom_height h) q.
Proof. unfold piece. now rewrite Nat.eqb_refl. Qed.

Lemma maximal_chain_sign hs : forall p q, maximal_chain p hs = maximal_chain q hs.
Proof.
  induction hs as [|h hs IH]; intros p q; [reflexivity|]. simpl.
  now rewrite (piece_top_sign h p q), (IH _ (if Nat.odd (hom_height h) then negb q else q)).
Qed.

Theorem maximal_chain_dual hs' hs : Forall2 (hrel s) hs' hs ->
  forall pos, maximal_chain pos hs' ≈ ren s (maximal_chain pos hs).
Proof.
  induction 1 as [|h' h hs' hs hh rel IH]; intros pos; [apply seteq_refl|].
  simpl. rewrite <- product_cell_ren. destruct hh as [eh pc].
  rewrite eh. apply product_cell_seteq.
  - rewrite (piece_top_sign h pos (negb pos)). exact (piece_dual h' h (conj eh pc) (hom_height h) pos).
  - apply IH.
Qed.

Lemma tensor_dim_dual hs' hs : Forall2 (hrel s) hs' hs -> tensor_dim hs' = tensor_dim hs.
Proof. induction 1 as [|h' h hs' hs [eh _] rel IH]; simpl; congruence. Qed.

Theorem lower_chains_dual hs' hs : Forall2 (hrel s) hs' hs ->
  forall k, lower_chains k hs' ≈ ren s (lower_chains k hs).
Proof.
  intros rel k. induction k as [|d IH]; [apply seteq_refl|]. simpl.
  rewrite !ren_app. apply seteq_app; [exact IH|].
  eapply seteq_trans; [|apply seteq_app_comm].
  apply seteq_app; [apply (chain_dual _ _ rel d false)|apply (chain_dual _ _ rel d true)].
Qed.

Theorem boundary_dual hs' hs : Forall2 (hrel s) hs' hs ->
  forall pos, boundary pos hs' ≈ ren s (boundary (negb pos) hs).
Proof.
  intros rel pos. unfold boundary. rewrite (tensor_dim_dual _ _ rel), ren_app.
  apply seteq_app; [apply lower_chains_dual|apply chain_dual]; exact rel.
Qed.

End Chains.

(* Face closure. *)
Lemma find_level_spec (l : list cell) x c : NoDup (map level l) ->
  find (fun w => Nat.eqb (level w) x) l = Some c <-> In c l /\ level c = x.
Proof.
  intros nd. split.
  - intros e. pose proof (find_some _ _ e) as [i t]. apply Nat.eqb_eq in t. auto.
  - intros [i e]. induction l as [|w l IH]; [destruct i|]. simpl.
    inversion nd as [|a b nw nd']; subst.
    destruct (Nat.eqb_spec (level w) (level c)) as [ew|ew].
    + destruct i as [<-|i]; [reflexivity|]. exfalso. apply nw. rewrite ew. now apply in_map.
    + destruct i as [<-|i]; [contradiction|]. now apply IH.
Qed.

Lemma find_level_perm (l l' : list cell) x : NoDup (map level l) -> Permutation l l' ->
  find (fun w => Nat.eqb (level w) x) l = find (fun w => Nat.eqb (level w) x) l'.
Proof.
  intros nd p. assert (nd' : NoDup (map level l')) by (eapply Permutation_NoDup; [apply Permutation_map; exact p|exact nd]).
  destruct (find _ l) as [c|] eqn:e.
  - apply (find_level_spec _ _ _ nd) in e as [i lv]. symmetry. apply (find_level_spec _ _ _ nd').
    split; [eapply Permutation_in; eauto|exact lv].
  - destruct (find _ l') as [c'|] eqn:e'; [|reflexivity].
    apply (find_level_spec _ _ _ nd') in e' as [i lv].
    assert (i' : In c' l) by (eapply Permutation_in; [apply Permutation_sym; exact p|exact i]).
    pose proof (proj2 (find_level_spec l x c' nd) (conj i' lv)). congruence.
Qed.

Lemma find_map_dcell s (inj : injective s) (l : list cell) v :
  find (fun w => Nat.eqb (level w) (s v)) (map (dcell s) l) =
  option_map (dcell s) (find (fun w => Nat.eqb (level w) v) l).
Proof.
  induction l as [|w l IH]; [reflexivity|]. simpl.
  destruct (Nat.eqb_spec (s (level w)) (s v)) as [e|e]; destruct (Nat.eqb_spec (level w) v) as [e'|e'];
    try apply inj in e; try congruence; try reflexivity; exact IH.
Qed.

Section Closure.
Variable s : nat -> nat.
Hypothesis inj : injective s.
Variables cs' cs : list cell.
Hypothesis pc : Permutation cs' (map (dcell s) cs).
Hypothesis nd : NoDup (map level cs').

Lemma entry_faces_dual v : entry_faces cs' (s v) ≈ map s (entry_faces cs v).
Proof.
  unfold entry_faces. rewrite (find_level_perm _ _ _ nd pc), find_map_dcell by exact inj.
  destruct (find _ cs) as [c|]; simpl; [|apply seteq_refl].
  destruct (Nat.eqb (hom_dim c) 0); [apply seteq_refl|].
  intros x. simpl. tauto.
Qed.

Lemma tuple_faces_dual x : tuple_faces cs' (map s x) ≈ ren s (tuple_faces cs x).
Proof.
  induction x as [|v vs IH]; [apply seteq_refl|]. simpl. rewrite ren_app. apply seteq_app.
  - unfold ren. rewrite map_map. simpl.
    eapply seteq_trans; [apply seteq_map; apply entry_faces_dual|]. rewrite map_map. apply seteq_refl.
  - unfold ren in *. rewrite map_map. simpl. replace (map (fun x => s v :: map s x) (tuple_faces cs vs)) with (map (cons (s v)) (map (map s) (tuple_faces cs vs))) by (rewrite map_map; reflexivity). apply seteq_map. exact IH.
Qed.

Theorem close_faces_dual fuel : forall X X', X' ≈ ren s X ->
  close_faces fuel cs' X' ≈ ren s (close_faces fuel cs X).
Proof.
  induction fuel as [|fuel IH]; intros X X' h; [exact h|]. simpl. apply IH.
  eapply seteq_trans; [apply dedup_seteq|]. eapply seteq_trans; [|apply ren_seteq; apply seteq_sym; apply dedup_seteq].
  rewrite ren_app. apply seteq_app; [exact h|].
  eapply seteq_trans; [apply flat_map_seteq with (g := tuple_faces cs'); [exact h|intros; apply seteq_refl]|].
  unfold ren at 1. rewrite ren_flat_map. intros w. rewrite !in_flat_map. split.
  - intros [y [iy iw]]. apply in_map_iff in iy as [x [<- ix]]. exists x. split; [exact ix|]. now apply tuple_faces_dual.
  - intros [x [ix iw]]. exists (map s x). split; [now apply in_map|]. now apply tuple_faces_dual.
Qed.

End Closure.

Section ContextLemmas.
Context {K : Type}.

Lemma ents_fst (G : Ctx K) : map fst (ents G) = seq 0 (len G).
Proof. induction G as [|G IH A]; simpl; [reflexivity|]. rewrite map_app, IH. simpl. rewrite <- seq_S. reflexivity. Qed.

Lemma entry_cell_level os (e : nat * Ty K) : map level (entry_cell os e) = [] \/ map level (entry_cell os e) = [fst e].
Proof.
  destruct e as [v A]. unfold entry_cell. simpl.
  destruct (endpoints A) as [[x [i| | |]]|]; auto. destruct (position i os); auto.
  destruct (cell_boundary A). auto.
Qed.

Lemma cells_nodup (G : Ctx K) : NoDup (map level (cells G)).
Proof.
  unfold cells. rewrite entries_ents.
  assert (h : forall l : list (nat * Ty K), NoDup (map fst l) ->
    NoDup (map level (flat_map (entry_cell (objects G)) l))).
  { induction l as [|e l IH]; intros nd; [constructor|]. simpl in nd |- *. inversion nd as [|a b ne nd']; subst.
    rewrite map_app. destruct (entry_cell_level (objects G) e) as [h|h]; rewrite h; [now apply IH|].
    simpl. constructor; [|now apply IH]. intros i.
    rewrite flat_map_concat_map, concat_map, map_map in i. apply in_concat in i as [l' [il' i]].
    apply in_map_iff in il' as [e' [<- ie']]. destruct (entry_cell_level (objects G) e') as [h'|h']; rewrite h' in i; [destruct i|].
    destruct i as [ee|[]]. apply ne. rewrite <- ee. now apply in_map. }
  apply h. rewrite ents_fst. apply seq_NoDup.
Qed.

End ContextLemmas.

(* The dual of one pasting context D. sigma = pcq (pcd D) sends the variables
   of D to those of pcd D. *)
Section DualContext.
Context {K : Type} (D : Ctx K).
Hypothesis p : inhabited (pasting D).

Local Notation sg := (pcq (pcd D)).
Local Notation pi := (pcq D).

Lemma pp : inhabited (pasting (pcd D)).
Proof. exact (inhabits (pcd_pasting D)). Qed.

Lemma sg_inj : injective sg.
Proof. exact (pcq_injective (pcd D) pp). Qed.

Lemma sg_objects o : In o (objects D) -> sg o = o.
Proof. intros i. apply (pcq_objects (pcd D) pp). now rewrite (objects_pcd D p). Qed.

Lemma len_pcd : len (pcd D) = len D.
Proof. exact (pcd_len D p). Qed.

Lemma sg_range v : v < len D -> sg v < len D.
Proof. intros b. rewrite <- len_pcd. apply pcq_range; [exact pp|now rewrite len_pcd]. Qed.

Lemma pi_sg v : v < len D -> pi (sg v) = v.
Proof. intros b. now apply pcq_invol. Qed.

Lemma sg_pi v : v < len D -> sg (pi v) = v.
Proof. intros b. now apply pcq_back. Qed.

Lemma homs_rel : Forall2 (hrel sg) (homs (pcd D)) (homs D).
Proof. exact (homs_pcd D p). Qed.

Lemma down_dual X X' : X' ≈ ren sg X -> down (pcd D) X' ≈ ren sg (down D X).
Proof.
  intros h. unfold down. rewrite (tensor_dim_dual sg _ _ homs_rel).
  apply (close_faces_dual sg sg_inj _ _ (cells_pcd D p) (cells_nodup (pcd D))).
  eapply seteq_trans; [apply dedup_seteq|]. eapply seteq_trans; [exact h|].
  apply ren_seteq. apply seteq_sym. apply dedup_seteq.
Qed.

Lemma variable_full_dual X X' : X' ≈ ren sg X -> variable_full (pcd D) X' = variable_full D X.
Proof.
  intros h. unfold variable_full. rewrite (objects_pcd D p), len_pcd.
  set (os := objects D). set (m := Nat.max 1 (len D)).
  assert (mle : m = len D).
  { unfold m. destruct p as [q]. pose proof (ctx_of_len (K := K) (parse D)) as hl. rewrite (pasting_parse D q) in hl. lia. }
  assert (used' : forall v, uses_variable v X' = true <-> exists y u, In y X /\ In u y /\ sg u = v).
  { intros v. rewrite uses_variable_spec. split.
    - intros [x [ix iv]]. apply h in ix. apply in_map_iff in ix as [y [<- iy]].
      apply in_map_iff in iv as [u [<- iu]]. eauto.
    - intros (y & u & iy & iu & <-). exists (map sg y). split; [apply h; now apply in_map|now apply in_map]. }
  assert (obj : forall v, existsb (Nat.eqb v) os = true <-> In v os).
  { intros v. rewrite existsb_exists. split; [intros [w [iw e]]; apply Nat.eqb_eq in e; now subst|intros i; exists v; split; [exact i|apply Nat.eqb_refl]]. }
  destruct (forallb _ (seq 0 m)) eqn:e1; destruct (forallb (fun v => existsb (Nat.eqb v) os || uses_variable v X) (seq 0 m)) eqn:e2; auto.
  - exfalso. rewrite forallb_forall in e1. apply Bool.not_true_iff_false in e2. apply e2.
    apply forallb_forall. intros v iv. apply in_seq in iv. rewrite mle in iv.
    assert (iw : In (sg v) (seq 0 m)) by (apply in_seq; rewrite mle; pose proof (sg_range v ltac:(lia)); lia).
    specialize (e1 _ iw). apply orb_true_iff in e1 as [o|u]; apply orb_true_iff.
    + left. apply obj in o. apply obj. pose proof (pcq_objects D p _ o) as fo.
      rewrite (pi_sg v) in fo by lia. rewrite fo. exact o.
    + right. apply used' in u as (y & w & iy & iw' & e). apply sg_inj in e. subst w.
      apply uses_variable_spec. eauto.
  - exfalso. rewrite forallb_forall in e2. apply Bool.not_true_iff_false in e1. apply e1.
    apply forallb_forall. intros v iv. apply in_seq in iv. rewrite mle in iv.
    assert (bp : pi v < len D) by (apply pcq_range; [exact p|lia]).
    assert (iw : In (pi v) (seq 0 m)) by (apply in_seq; rewrite mle; lia).
    specialize (e2 _ iw). apply orb_true_iff in e2 as [o|u]; apply orb_true_iff.
    + left. apply obj in o. apply obj. pose proof (sg_objects _ o) as fo.
      rewrite (sg_pi v) in fo by lia. rewrite fo. exact o.
    + right. apply used'. apply uses_variable_spec in u as (y & iy & iv').
      exists y, (pi v). repeat split; auto. apply sg_pi. lia.
Qed.

End DualContext.

(* Supports of dual terms. *)
Section Terms.
Context {K : Type} (dk : K -> K).

Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).

Definition renames (r : Sub K) (s : nat -> nat) := forall i, sub_lookup K r i = var (s i).

Lemma dty_arr (B : Ty K) a b : exists X y z, dty (arr B a b) = arr X y z.
Proof. simpl. destruct (Nat.eqb (dim K B) 0); eauto. Qed.

Lemma endpoints_subst (A : Ty K) r :
  endpoints (subst_ty A r) = option_map (fun q => (subst_tm K (fst q) r, subst_tm K (snd q) r)) (endpoints A).
Proof.
  induction A as [|B IH t u]; [reflexivity|].
  destruct B as [|B' a b]; [reflexivity|]. exact IH.
Qed.

Lemma endpoints_dty (A : Ty K) : endpoints (dty A) = option_map (fun q => (dtm (fst q), dtm (snd q))) (endpoints A).
Proof.
  induction A as [|B IH t u]; [reflexivity|].
  destruct B as [|B' a b]; [reflexivity|].
  assert (e1 : dty (arr (arr B' a b) t u) = arr (dty (arr B' a b)) (dtm u) (dtm t)) by reflexivity.
  rewrite e1. destruct (dty_arr B' a b) as (X & y & z & e). rewrite e in IH |- *. exact IH.
Qed.

Lemma subst_dty_arr (B : Ty K) a b r : exists X y z, subst_ty (dty (arr B a b)) r = arr X y z.
Proof. destruct (dty_arr B a b) as (X & y & z & ->). simpl. eauto. Qed.

Lemma var_at_dual r s (t : Tm K) o : renames r s -> injective s -> s o = o ->
  var_at (subst_tm K (dtm t) r) o = var_at t o.
Proof.
  intros rn inj so. destruct t as [i|G A q|k|k ix q]; simpl; try reflexivity.
  rewrite rn. simpl. rewrite <- so at 1.
  destruct (Nat.eqb_spec (s i) (s o)) as [e|e]; destruct (Nat.eqb_spec i o); try apply inj in e; congruence.
Qed.

Lemma last_in (l : list nat) d : l <> [] -> In (List.last l d) l.
Proof.
  induction l as [|a l IH]; [congruence|]. intros _. destruct l as [|b l]; [now left|].
  right. apply IH. discriminate.
Qed.

Section InContext.
Variable D : Ctx K.
Hypothesis p : inhabited (pasting D).

Lemma objects_shape : exists rest, objects D = 0 :: rest.
Proof.
  destruct p as [q]. rewrite <- (pasting_parse D q), objects_ctx_of. eauto.
Qed.

Lemma ends_ok_dual (A : Ty K) r : renames r (pcq (pcd D)) ->
  ends_ok (pcd D) (subst_ty (dty A) r) = ends_ok D A.
Proof.
  intros rn. unfold ends_ok. rewrite (objects_pcd D p), endpoints_subst, endpoints_dty.
  destruct (endpoints A) as [[a b]|]; [|reflexivity]. simpl.
  destruct objects_shape as [rest e]. rewrite e.
  assert (inos : forall o, In o (0 :: rest) -> pcq (pcd D) o = o) by (intros o i; apply sg_objects; [exact p|now rewrite e]).
  pose proof (sg_inj D) as inj.
  assert (h0 : pcq (pcd D) (hd 0 (0 :: rest)) = hd 0 (0 :: rest)) by (apply inos; now left).
  assert (h1 : pcq (pcd D) (List.last (0 :: rest) 0) = List.last (0 :: rest) 0).
  { apply inos. apply last_in. discriminate. }
  rewrite (var_at_dual r _ a _ rn inj h0), (var_at_dual r _ b _ rn inj h1). reflexivity.
Qed.

Lemma coherence_case_dual (A : Ty K) r st st' su su' : renames r (pcq (pcd D)) ->
  st' ≈ ren (pcq (pcd D)) su -> su' ≈ ren (pcq (pcd D)) st ->
  coherence_case (pcd D) (subst_ty (dty A) r) st' su' = coherence_case D A st su.
Proof.
  intros rn h1 h2. unfold coherence_case. rewrite (ends_ok_dual A r rn). f_equal.
  pose proof (down_dual D p su st' h1) as d1. pose proof (down_dual D p st su' h2) as d2.
  rewrite (support_eqb_seteq _ _ _ _ d1 d2), (support_eqb_ren _ _ _ (sg_inj D)), support_eqb_comm.
  f_equal. rewrite (variable_full_dual D p _ _ d1), (variable_full_dual D p _ _ d2). apply andb_comm.
Qed.

End InContext.

Lemma renames_pct (G : Ctx K) : inhabited (pasting G) ->
  renames (reorder (pcq (pcd G)) (id_sub_n K (len G))) (pcq (pcd G)).
Proof.
  intros p i. destruct (Nat.lt_ge_cases i (len G)) as [b|b].
  - apply reorder_id_lookup; [exact b|]. now apply sg_range.
  - rewrite lookup_beyond by (now rewrite reorder_len, id_sub_len).
    rewrite pcq_beyond; [reflexivity|exact (inhabits (pcd_pasting G))|now rewrite (pcd_len G p)].
Qed.

Lemma nth_sub_tops (r : Sub K) x : x < sub_len K r -> nth x (sub_tops r) [] = top_support (sub_lookup K r x).
Proof.
  induction r as [|r IH t]; simpl; [lia|]. intros b.
  assert (lt : length (sub_tops r) = sub_len K r).
  { clear. induction r; simpl; [reflexivity|]. rewrite length_app. simpl. lia. }
  destruct (Nat.eqb_spec x (sub_len K r)) as [->|ne].
  - rewrite app_nth2 by lia. now rewrite lt, Nat.sub_diag.
  - rewrite app_nth1 by lia. apply IH. lia.
Qed.

Lemma sub_tops_length (r : Sub K) : length (sub_tops r) = sub_len K r.
Proof. induction r; simpl; [reflexivity|]. rewrite length_app. simpl. lia. Qed.

Lemma image_tuple_dual s s' tops' tops (x : tuple) :
  (forall v, nth (s' v) tops' [] ≈ ren s (nth v tops [])) ->
  image_tuple tops' (map s' x) ≈ ren s (image_tuple tops x).
Proof.
  intros h. induction x as [|v vs IH]; [apply seteq_refl|]. simpl.
  rewrite <- product_support_ren. apply product_support_seteq; [apply h|exact IH].
Qed.

Lemma image_support_dual s s' tops' tops top top' :
  top' ≈ ren s' top -> (forall v, nth (s' v) tops' [] ≈ ren s (nth v tops [])) ->
  image_support tops' top' ≈ ren s (image_support tops top).
Proof.
  intros ht h. unfold image_support. rewrite ren_flat_map.
  eapply seteq_trans; [apply flat_map_seteq with (g := image_tuple tops'); [exact ht|intros; apply seteq_refl]|].
  intros w. rewrite !in_flat_map. split.
  - intros [y [iy iw]]. apply in_map_iff in iy as [x [<- ix]]. exists x. split; [exact ix|].
    now apply (image_tuple_dual s s' tops' tops x h).
  - intros [x [ix iw]]. exists (map s' x). split; [now apply in_map|]. now apply (image_tuple_dual s s' tops' tops x h).
Qed.

Definition ty_terms_ok (A : Ty K) (r : Sub K) (s : nat -> nat) : Prop :=
  match A with
  | star => True
  | arr B t u => type_support (subst_ty (dty B) r) ≈ ren s (type_support B) /\
                 top_support (subst_tm K (dtm t) r) ≈ ren s (top_support t) /\
                 top_support (subst_tm K (dtm u) r) ≈ ren s (top_support u)
  end.

Lemma top_coh_star (G : Ctx K) v w q :
  top_support (coh G (arr star v w) q) = image_support (sub_tops q) (top_chain (homs G)).
Proof. reflexivity. Qed.

Lemma top_coh_arr (G : Ctx K) B a b v w q :
  top_support (coh G (arr (arr B a b) v w) q) =
  image_support (sub_tops q)
    (if coherence_case G (arr B a b) (top_support v ++ type_support (arr B a b))
                                     (top_support w ++ type_support (arr B a b))
     then [] else top_chain (homs G)).
Proof. reflexivity. Qed.

Theorem supports_dual :
  (forall A : Ty K, coh_args_ty A -> forall r s, renames r s ->
     type_support (subst_ty (dty A) r) ≈ ren s (type_support A) /\ ty_terms_ok A r s) /\
  (forall t : Tm K, coh_args_tm t -> forall r s, renames r s ->
     top_support (subst_tm K (dtm t) r) ≈ ren s (top_support t)) /\
  (forall G : Ctx K, True) /\
  (forall q : Sub K, coh_args_sub q -> forall r s, renames r s -> forall x, x < sub_len K q ->
     top_support (subst_tm K (dtm (sub_lookup K q x)) r) ≈ ren s (top_support (sub_lookup K q x))).
Proof.
  apply syntax_ind.
  - intros _ r s _. split; [apply seteq_refl|exact I].
  - intros B IB t It u Iu [hB [ht hu]] r s rn.
    split; [|split; [now apply IB|split; [now apply It|now apply Iu]]].
    destruct B as [|B' a b]; [apply seteq_refl|].
    assert (e1 : dty (arr (arr B' a b) t u) = arr (dty (arr B' a b)) (dtm u) (dtm t)) by reflexivity.
    rewrite e1. cbn [subst_ty].
    destruct (subst_dty_arr B' a b r) as (X & y & z & e). rewrite e.
    change (type_support (arr (arr X y z) (subst_tm K (dtm u) r) (subst_tm K (dtm t) r)))
      with (type_support (arr X y z) ++ top_support (subst_tm K (dtm u) r) ++ top_support (subst_tm K (dtm t) r)).
    change (type_support (arr (arr B' a b) t u)) with (type_support (arr B' a b) ++ top_support t ++ top_support u).
    rewrite <- e, !ren_app. apply seteq_app; [now apply IB|].
    eapply seteq_trans; [|apply seteq_app_comm]. apply seteq_app; [now apply Iu|now apply It].
  - intros i _ r s rn. simpl. rewrite rn. apply seteq_refl.
  - intros G _ A IA q Iq [[pg] [hA [lq hq]]] r s rn.
    set (rg := reorder (pcq (pcd G)) (id_sub_n K (len G))).
    assert (rng : renames rg (pcq (pcd G))) by exact (renames_pct G (inhabits pg)).
    assert (tops : forall v, nth (pcq (pcd G) v) (sub_tops (compose K (reorder (pcq G) (dsub q)) r)) [] ≈
                             ren s (nth v (sub_tops q) [])).
    { intros v. destruct (Nat.lt_ge_cases v (len G)) as [b|b].
      - assert (bs : pcq (pcd G) v < len G) by (apply sg_range; [exact (inhabits pg)|exact b]).
        rewrite nth_sub_tops by (rewrite compose_length, reorder_len, dual_sub_len; lia).
        rewrite nth_sub_tops by lia.
        rewrite lookup_compose by (rewrite reorder_len, dual_sub_len; lia).
        unfold reorder. rewrite reorder_upto_lookup by (rewrite dual_sub_len; lia).
        rewrite dual_sub_len, (pi_sg G (inhabits pg) v b).
        rewrite (proj2 (Nat.ltb_lt _ _)) by lia. rewrite dual_sub_lookup. apply Iq; [exact hq|exact rn|lia].
      - rewrite pcq_beyond; [|exact (inhabits (pcd_pasting G))|now rewrite (pcd_len G (inhabits pg))].
        rewrite !nth_overflow; [apply seteq_refl|rewrite sub_tops_length; lia|].
        rewrite sub_tops_length, compose_length, reorder_len, dual_sub_len. lia. }
    change (dtm (coh G A q)) with (coh (pcd G) (pct G (dty A)) (reorder (pcq G) (dsub q))).
    change (pct G (dty A)) with (subst_ty (dty A) rg).
    cbn [subst_tm].
    destruct A as [|B v w]; [apply seteq_refl|].
    destruct (IA hA rg (pcq (pcd G)) rng) as [_ [IB [Iv Iw]]].
    destruct hA as [hB [hv hw]].
    destruct B as [|B' a b].
    + change (top_support (coh (pcd G) (subst_ty (dty (arr star v w)) rg)
                (compose K (reorder (pcq G) (dsub q)) r)))
        with (image_support (sub_tops (compose K (reorder (pcq G) (dsub q)) r)) (top_chain (homs (pcd G)))).
      apply (image_support_dual s (pcq (pcd G))); [|exact tops].
      apply maximal_chain_dual; [exact (sg_inj G)|exact (homs_rel G (inhabits pg))].
    + assert (e1 : dty (arr (arr B' a b) v w) = arr (dty (arr B' a b)) (dtm w) (dtm v)) by reflexivity.
      rewrite e1. cbn [subst_ty].
      destruct (subst_dty_arr B' a b rg) as (X & y & z & e). rewrite e.
      assert (cc : coherence_case (pcd G) (arr X y z)
          (top_support (subst_tm K (dtm w) rg) ++ type_support (arr X y z))
          (top_support (subst_tm K (dtm v) rg) ++ type_support (arr X y z)) =
        coherence_case G (arr B' a b) (top_support v ++ type_support (arr B' a b))
                                     (top_support w ++ type_support (arr B' a b))).
      { rewrite <- e. apply (coherence_case_dual G (inhabits pg) (arr B' a b) rg _ _ _ _ rng);
          rewrite ren_app; apply seteq_app; assumption. }
      rewrite !top_coh_arr, cc.
      apply (image_support_dual s (pcq (pcd G))); [|exact tops].
      destruct (coherence_case G _ _ _); [apply seteq_refl|].
      apply maximal_chain_dual; [exact (sg_inj G)|exact (homs_rel G (inhabits pg))].
  - intros k _ r s _. apply seteq_refl.
  - intros k ix q _ _ r s _. apply seteq_refl.
  - exact I.
  - intros; exact I.
  - intros _ r s _ x b. simpl in b. lia.
  - intros q Iq t It [hq ht] r s rn x b. simpl in b |- *.
    destruct (Nat.eqb_spec x (sub_len K q)) as [->|ne]; [now apply It|]. apply Iq; [exact hq|exact rn|lia].
Qed.

End Terms.

(* Well-typed terms have well-formed coherences. *)
Section WellFormed.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Hypothesis const_args : forall k, coh_args_ty (const_ty sig k).

Lemma coh_args_lookup (s : Sub K) i : coh_args_sub s -> coh_args_tm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; simpl; [intros; exact I|]. intros [hs ht].
  destruct (Nat.eqb i (sub_len K s)); auto.
Qed.

Lemma coh_args_subst (s : Sub K) : coh_args_sub s ->
  (forall A : Ty K, coh_args_ty A -> coh_args_ty (subst_ty A s)) /\
  (forall t : Tm K, coh_args_tm t -> coh_args_tm (subst_tm K t s)) /\
  (forall G : Ctx K, True) /\
  (forall r : Sub K, coh_args_sub r -> coh_args_sub (compose K r s)).
Proof.
  intros hs. apply syntax_ind; simpl; try tauto.
  - intros i _. now apply coh_args_lookup.
  - intros G _ A _ r Ir [pg [hA [lr hr]]]. split; [exact pg|split; [exact hA|split; [rewrite compose_length; exact lr|now apply Ir]]].
Qed.

Lemma coh_args_ctx_lookup (G : Ctx K) i A : coh_args_ctx G -> lookup G i = Some A -> coh_args_ty A.
Proof.
  induction G as [|G IH B]; simpl; [discriminate|]. intros [hG hB].
  destruct (Nat.eqb i (len G)); [intros e; now injection e as <-|auto].
Qed.

Fixpoint wf_ctx_args G (d : wf_ctx sig side G) {struct d} : coh_args_ctx G
with wf_ty_args G A (d : wf_ty sig side G A) {struct d} : coh_args_ty A
with wf_tm_args G t A (d : wf_tm sig side G t A) {struct d} : coh_args_tm t /\ coh_args_ty A
with wf_sub_args G s D (d : wf_sub sig side G s D) {struct d} : coh_args_sub s /\ sub_len K s = len D.
Proof.
  - destruct d as [|G A dG dA]; simpl; [exact I|]. split; [exact (wf_ctx_args _ dG)|exact (wf_ty_args _ _ dA)].
  - destruct d as [G dG|G A t u dt du]; simpl; [exact I|].
    destruct (wf_tm_args _ _ _ dt) as [ht hA]. destruct (wf_tm_args _ _ _ du) as [hu _]. auto.
  - destruct d as [G i A dG found|G D A t u s p dD dA test ds|G k dG ok].
    + split; [exact I|]. exact (coh_args_ctx_lookup G i A (wf_ctx_args _ dG) found).
    + destruct (wf_sub_args _ _ _ ds) as [hs ls]. pose proof (wf_ty_args _ _ dA) as hA.
      split; [split; [exact (inhabits p)|split; [exact hA|split; [exact ls|exact hs]]]|].
      exact (proj1 (coh_args_subst s hs) _ hA).
    + split; [exact I|apply const_args].
  - destruct d as [G dG|G s D t A ds dt]; simpl; [auto|].
    destruct (wf_sub_args _ _ _ ds) as [hs ls]. split; [split; [exact hs|exact (proj1 (wf_tm_args _ _ _ dt))]|].
    now rewrite ls.
Qed.

End WellFormed.

(* Theorem D2 for gray_side. It uses no more of typing than that coherences
   have their arguments. *)
Section Arguments.
Context {K : Type} (dk : K -> K).
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Theorem gray_side_dual_args : forall D A t u A' t' u',
  pasting D -> coh_args_ty (arr A t u) -> gray_side D A t u = true ->
  pct D (dty (arr A t u)) = arr A' t' u' -> gray_side (pcd D) A' t' u' = true.
Proof.
  intros D A t u A' t' u' pd args ok eq.
  pose proof (inhabits pd) as p.
  set (r := reorder (pcq (pcd D)) (id_sub_n K (len D))).
  assert (rn : renames r (pcq (pcd D))) by exact (renames_pct D p).
  change (pct D (dty (arr A t u))) with (subst_ty (dty (arr A t u)) r) in eq.
  destruct args as [hA [ht hu]].
  destruct (supports_dual dk) as [STy [STm _]].
  destruct A as [|B a b].
  - (* 1-cells *)
    cbn [dual_ty dim Nat.eqb subst_ty] in eq. injection eq as <- <- <-.
    revert ok. unfold gray_side, gray_coherence, gray_operation. simpl orb.
    rewrite (tensor_dim_dual _ _ _ (homs_rel D p)), (objects_pcd D p).
    destruct (objects_shape D p) as [rest e]. rewrite e.
    assert (inos : forall o, In o (0 :: rest) -> pcq (pcd D) o = o) by (intros o i; apply sg_objects; [exact p|now rewrite e]).
    rewrite (var_at_dual dk r _ t _ rn (sg_inj D)), (var_at_dual dk r _ u _ rn (sg_inj D)).
    + auto.
    + apply inos. apply last_in. discriminate.
    + apply inos. now left.
  - assert (e1 : dty (arr (arr B a b) t u) = arr (dty (arr B a b)) (dtm u) (dtm t)) by reflexivity.
    rewrite e1 in eq.
    change (subst_ty (arr (dty (arr B a b)) (dtm u) (dtm t)) r) with
      (arr (subst_ty (dty (arr B a b)) r) (subst_tm K (dtm u) r) (subst_tm K (dtm t) r)) in eq.
    remember (subst_ty (dty (arr B a b)) r) as Y eqn:eY.
    injection eq as eA <- <-. subst A'.
    destruct (STy (arr B a b) hA r (pcq (pcd D)) rn) as [TB _].
    rewrite <- eY in TB.
    assert (h1 : term_support (subst_tm K (dtm u) r) Y ≈ ren (pcq (pcd D)) (term_support u (arr B a b))).
    { unfold term_support. rewrite ren_app. apply seteq_app; [now apply STm|exact TB]. }
    assert (h2 : term_support (subst_tm K (dtm t) r) Y ≈ ren (pcq (pcd D)) (term_support t (arr B a b))).
    { unfold term_support. rewrite ren_app. apply seteq_app; [now apply STm|exact TB]. }
    pose proof (coherence_case_dual dk D p (arr B a b) r _ _ _ _ rn h1 h2) as cc. rewrite <- eY in cc.
    pose proof (ends_ok_dual dk D p (arr B a b) r rn) as en. rewrite <- eY in en.
    assert (dA : dim K Y = dim K (arr B a b)).
    { rewrite eY, subst_ty_dim. apply dual_ty_dim. }
    destruct (subst_dty_arr dk B a b r) as (X & y & z & ex). rewrite ex in eY. subst Y.
    revert ok. unfold gray_side, gray_coherence, gray_operation. rewrite cc, en, dA.
    rewrite (tensor_dim_dual _ _ _ (homs_rel D p)).
    pose proof (down_dual D p _ _ h1) as d1. pose proof (down_dual D p _ _ h2) as d2.
    pose proof (down_dual D p _ _ (boundary_dual _ (sg_inj D) _ _ (homs_rel D p) false)) as b1.
    pose proof (down_dual D p _ _ (boundary_dual _ (sg_inj D) _ _ (homs_rel D p) true)) as b2.
    simpl negb in b1, b2.
    rewrite (support_eqb_seteq _ _ _ _ d1 b1), (support_eqb_seteq _ _ _ _ d2 b2), !support_eqb_ren by exact (sg_inj D).
    rewrite (andb_comm (support_eqb (down D (term_support u _)) _)). auto.
Qed.

End Arguments.

Section GrayDualTheorem.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Hypothesis const_args : forall k, coh_args_ty (const_ty sig k).
Context (dk : K -> K).

Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).

Theorem gray_side_dual : forall D A t u A' t' u',
  pasting D -> wf_ctx sig side D -> wf_ty sig side D (arr A t u) -> gray_side D A t u = true ->
  pct D (dty (arr A t u)) = arr A' t' u' -> gray_side (pcd D) A' t' u' = true.
Proof.
  intros D A t u A' t' u' pd _ wA. apply (gray_side_dual_args dk D A t u A' t' u' pd).
  exact (wf_ty_args sig side const_args _ _ wA).
Qed.

(* So D preserves Gray typing at pasting contexts. *)
End GrayDualTheorem.

(* D preserves the typing of Gray CaTT. *)
Section GrayTyping.
Context (sig : Signature).
Local Notation K := (constants sig).
Hypothesis closed : forall k, scoped_ty 0 (const_ty sig k).
Hypothesis const_ty_wf : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k).
Hypothesis const_args : forall k, coh_args_ty (const_ty sig k).
Context (dk : K -> K).
Hypothesis dk_ty : forall k, const_ty sig (dk k) = dual_ty dk (@pcd K) (@pct K) (@pcq K) (const_ty sig k).
Hypothesis dk_valid : forall k, valid sig k -> valid sig (dk k).

Definition gray_dual_wf_tm :=
  pasting_dual_wf_tm sig gray_side closed const_ty_wf dk dk_ty dk_valid
    (gray_side_dual sig gray_side const_args dk).
Definition gray_dual_wf_ty :=
  pasting_dual_wf_ty sig gray_side closed const_ty_wf dk dk_ty dk_valid
    (gray_side_dual sig gray_side const_args dk).

End GrayTyping.

(* For pure Gray CaTT (no constants), with no premises left. *)
Theorem pure_gray_dual G t A :
  wf_tm pure gray_side G t A ->
  wf_tm pure gray_side (dual_ctx (fun k => k) (@pcd _) (@pct _) (@pcq _) G)
    (dual_tm (fun k => k) (@pcd _) (@pct _) (@pcq _) t)
    (dual_ty (fun k => k) (@pcd _) (@pct _) (@pcq _) A).
Proof.
  apply (gray_dual_wf_tm pure); intros [].
Qed.
