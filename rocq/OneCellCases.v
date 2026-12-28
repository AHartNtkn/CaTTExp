(* What the two cases of CaTT's rule accept, the test for exactly one cell accepts (OneCellTest.v):
   if the ends are equal, the empty chain is the only cell between them, and if the type is
   total, the total chain is. The second holds because a chain between the total ends has
   generators of the top dimension only, and the total chain has all of them. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith Sorting.Permutation Lia.
From CaTTExp Require Import Syntax Pasting Weakening GraySupport GraySupportFacts StrictCell StrictComplex StrictInterpret StrictTypedMap StrictOrder StrictFaces StrictIntervals
  StrictSupports StrictTensorRows StrictHomIndex StrictHomAttachment StrictClosureReconstruct OneCell OneCellSearch OneCellTest.
Import ListNotations.

Section Total.
Context {K : Type} (G : Ctx K) (diagram : pasting G).
Local Notation os := (objects G).
Local Notation inv := (pasting_context_invariant G diagram).

Lemma step_object l r a v b : os = l ++ a :: r -> variable_endpoints G v = Some (a, b) -> exists r', r = b :: r' /\
  exists c, In c (hom_cells (hom_at G (S (length l)))) /\ level c = v /\ hom_dim c = hom_degree G v.
Proof.
  intros shape ends. unfold variable_endpoints, hom_degree in *. destruct (lookup G v) as [A|] eqn:found; [|discriminate].
  destruct (endpoints A) as [[[p| | |] [q| | |]]|] eqn:e; try discriminate. injection ends as -> ->.
  assert (next : exists l' r', os = l' ++ a :: b :: r').
  { pose proof (proj1 (pasting_intervals G diagram) v A found) as h. destruct A as [|A t u]; [discriminate|]. destruct h as (s & t' & e' & l' & r' & h). rewrite e in e'. injection e' as <- <-. eauto. }
  destruct next as (l' & r' & shape'). pose proof (objects_nodup G) as nd.
  assert (l = l' /\ r = b :: r') as [<- ->].
  { rewrite shape in shape', nd. clear - shape' nd. revert l' shape'. induction l as [|x l IH]; intros [|y l'] e; cbn in *.
    - injection e as ->. auto.
    - injection e as -> e. inversion nd; subst. exfalso. rewrite in_app_iff in *. cbn in *. tauto.
    - injection e as -> <-. inversion nd as [|? ? out _]; subst. exfalso. apply out, in_app_iff. right. now left.
    - injection e as -> e. inversion nd; subst. destruct (IH ltac:(assumption) l' e) as [-> ->]. auto. }
  exists r'. split; [reflexivity|]. destruct (find_cell G v A a b inv found e) as [c entry]. apply find_some in entry as [member at_v]. apply Nat.eqb_eq in at_v.
  exists c. split; [|split; [exact at_v|]].
  - apply hom_cells_in. split; [exact member|]. apply (cell_at_index G c A a b); auto; [now rewrite at_v|].
    replace (os) with ((l ++ [a]) ++ [b] ++ r') by (rewrite shape; now rewrite <- app_assoc).
    assert (out : ~ In b (l ++ [a])).
    { rewrite shape in nd. change (l ++ a :: b :: r') with (l ++ [a] ++ b :: r') in nd. rewrite app_assoc in nd. intros h. apply NoDup_remove_2 in nd. apply nd, in_app_iff. now left. }
    pose proof (position_of_last b _ out) as p. rewrite length_app, Nat.add_1_r in p. clear - p. rewrite app_assoc. induction r' as [|x r' IH] using rev_ind; [now rewrite app_nil_r|].
    rewrite app_assoc. now apply position_snoc_found.
  - destruct (cell_entry G c member) as (B & fB & rank & _). rewrite at_v, found in fB. now injection fB as <-.
Qed.

Lemma height_above h c : In c (hom_cells h) -> hom_height h = fold_right (fun c => Nat.max (hom_dim c)) 0 (hom_cells h) -> hom_dim c <= hom_height h.
Proof. intros here ->. induction (hom_cells h) as [|d cs IH]; [easy|]. cbn. destruct here as [->|here]; [lia|]. apply IH in here. lia. Qed.
Lemma total_from w : forall l r a, os = l ++ a :: r -> composable G a (last os 0) w ->
  let hs := map (hom_at G) (seq (S (length l)) (length r)) in degree G w <= tensor_dim hs /\ (degree G w = tensor_dim hs -> forall up, In w (maximal_chain up hs)).
Proof.
  pose proof (objects_nodup G) as nd. induction w as [|v w IH]; intros l r a shape path; cbn [composable] in path.
  - assert (r = []) as ->.
    { rewrite shape in path, nd. destruct r as [|b r] using rev_ind; [reflexivity|]. exfalso. rewrite app_comm_cons, app_assoc in path, nd. rewrite last_snoc in path. subst b.
      apply NoDup_remove_2 in nd. rewrite app_nil_r in nd. apply nd, in_app_iff. right. now left. }
    cbn. split; [lia|]. intros _ _. now left.
  - destruct path as (b & ends & path). destruct (step_object l r a v b shape ends) as (r' & -> & c & here & lv & deg).
    cbn [length seq map]. set (h := hom_at G (S (length l))) in *. pose proof (height_above h c here eq_refl) as high.
    specialize (IH (l ++ [a]) r' b ltac:(now rewrite shape, <- app_assoc) path). cbv zeta in IH. rewrite length_app, Nat.add_1_r in IH. destruct IH as [low all].
    change (tensor_dim (h :: ?hs)) with (hom_height h + tensor_dim hs). cbn [degree]. split; [lia|]. intros e up. cbn [maximal_chain]. unfold product_cell. apply in_flat_map.
    exists v. split; [|apply in_map, all; lia]. unfold piece. rewrite Nat.eqb_refl. apply in_map_iff. exists c. split; [exact lv|]. apply filter_In. split; [exact here|]. apply Nat.eqb_eq. lia.
Qed.
Theorem total_has_all w : tensor_basis G (hd 0 os) (last os 0) (tensor_dim (homs G)) w -> In w (chain true (tensor_dim (homs G)) (homs G)).
Proof.
  intros [path deg]. rewrite chain_at_top. destruct (pasting_intervals G diagram) as [_ (before & j & shape)].
  assert (exists a r, os = a :: r) as (a & r & e) by (rewrite shape; destruct before; cbn; eauto).
  destruct (total_from w [] r a e) as [_ all]; [rewrite e in path at 1; exact path|]. rewrite homs_by_index in *. replace (length os - 1) with (length r) in * by (rewrite e; cbn; lia). now apply all.
Qed.

Lemma incl_rest (d : bag) : forall t : bag, NoDup d -> incl d t -> exists e, bag_eq t (d ++ e).
Proof.
  induction d as [|w d IH]; intros t nd sub; [exists t; reflexivity|]. inversion nd as [|? ? out nd']; subst.
  destruct (in_split w t (sub w (or_introl eq_refl))) as (l & r & ->). destruct (IH (l ++ r) nd') as [e h].
  { intros v iv. pose proof (sub v (or_intror iv)) as h. apply in_app_iff in h as [h|[<-|h]]; [| contradiction|]; apply in_app_iff; auto. }
  exists e. cbn [app]. symmetry. apply Permutation_cons_app. now symmetry.
Qed.
(* A chain between the ends of the total one is the total one *)
Theorem total_alone n X Y d : S n = tensor_dim (homs G) -> let C := tensor_complex G (hd 0 os) (last os 0) in
  is_cell C (S n) (cell_step X Y (chain true (S n) (homs G))) -> is_cell C (S n) (cell_step X Y d) -> bag_eq d (chain true (S n) (homs G)).
Proof.
  intros dim_ C total other. set (t := chain true (S n) (homs G)) in *. destruct (pasting_order G diagram) as [r oriented].
  assert (nd : NoDup d) by (apply (NoDup_count_occ tuple_eq_dec); exact (tensor_radical G inv _ _ r oriented (S n) _ other)).
  destruct total as (_ & _ & _ & et & gt). destruct other as (_ & _ & _ & ed & gd).
  assert (sub : incl d t) by (intros w h; unfold t; rewrite dim_; apply total_has_all; rewrite <- dim_; exact (proj1 (Forall_forall _ _) gd w h)).
  assert (split_ : exists e, bag_eq t (d ++ e)).
  { exact (incl_rest d t nd sub). }
  destruct split_ as [e se]. assert (e = []) as ->; [|now rewrite app_nil_r in se; symmetry].
  apply (alone_over G (hd 0 os) (last os 0) diagram n d e (top X) (top Y)); [exact (Permutation_Forall se gt)|exact ed|].
  unfold chain_equation, boundary_bag in *. transitivity (flat_map (boundary_piece C true) t ++ top X); [apply Permutation_app_tail, bag_map_congr; now symmetry|].
  transitivity (flat_map (boundary_piece C false) t ++ top Y); [exact et|]. now apply Permutation_app_tail, bag_map_congr.
Qed.
End Total.

(* ** The two cases as conditions, and what they give *)
Definition total_case {K : Type} (G : Ctx K) (A : Ty K) (st su : support) : bool := let hs := homs G in
  ends_ok G A && (Nat.eqb (dim K A) (tensor_dim hs) && (support_eqb (down G st) (down G (boundary false hs)) && support_eqb (down G su) (down G (boundary true hs)))).
Section Accepted.
Context {K : Type} (G : Ctx K) (diagram : pasting G).
Local Notation inv := (pasting_context_invariant G diagram).
Local Notation C := (tensor_complex G).

Lemma difference_zero u s : is_zero (difference u s) = true <-> bag_eq (dedup u) (dedup s).
Proof.
  rewrite (zero_spec _ (difference_names u s)). unfold bag_eq. rewrite bag_counts. unfold difference. split; intros h a; specialize (h a); rewrite ?coef_add_all in *; cbn [coef] in *; lia.
Qed.
Lemma loop_generators x : x < len G -> generators G x x 0 = [[]].
Proof.
  intros low. pose proof (tuples_spec G diagram (S (len G)) x x 0) as spec. pose proof (tuples_nodup G (S (len G)) x x 0) as nd. unfold generators in *.
  set (l := tuples (steps G) (S (len G)) x x 0) in *.
  assert (all : forall w, In w l -> w = []).
  { intros w h. apply spec in h; [|lia|lia]. destruct h as [path _]. destruct w as [|v w]; [reflexivity|]. exfalso.
    assert (up : forall w a b, composable G a b w -> a <= b).
    { clear - diagram. induction w as [|v w IH]; intros a b p; cbn in p; [lia|]. destruct p as (m & e & p). apply (ends_grow_in G diagram) in e. apply IH in p. lia. }
    destruct path as (m & e & p). apply (ends_grow_in G diagram) in e. apply up in p. lia. }
  assert (here : In [] l) by (apply spec; [lia|lia|now split]).
  destruct l as [|a [|b l]]; [easy|now rewrite (all a) by now left|]. exfalso. inversion nd as [|? ? out _]. apply out. rewrite (all a), (all b) by (cbn; auto). now left.
Qed.

(* Equal values: the cell is the identity *)
Theorem same_only A t u : cell_term G t A -> cell_term G u A -> gray_coherence G A t u = true -> only_cell G A t u (top_support t) (top_support u) = Some (match A with star => [[]] | _ => [] end).
Proof.
  destruct A as [|A a b].
  - intros (x & -> & fx) (y & -> & _). unfold gray_coherence, same_cell. intros e. apply Nat.eqb_eq in e as <-. unfold only_cell. now rewrite (loop_generators x (lookup_bound G x _ fx)).
  - intros (x & y & ends & fx & _ & ct) (x' & y' & ends' & _ & _ & cu) same. rewrite ends in ends'. injection ends' as <- <-.
    unfold gray_coherence, same_cell in same. apply difference_zero in same. unfold only_cell. rewrite ends. cbn [dim]. rewrite Nat.sub_succ, Nat.sub_0_r.
    pose proof (cell_nodup G diagram x y (dim K A) _ ct) as nt. pose proof (cell_nodup G diagram x y (dim K A) _ cu) as nu. rewrite !top_tower_of in *. rewrite !dedup_same in same by assumption.
    destruct (one_chain_complete G diagram x y (dim K A) _ _ ct cu (same_type_parallel t u A a b) []) as (d & e & h).
    + cbn [is_cell]. split; [exact ct|]. split; [exact cu|]. split; [apply same_type_parallel|]. split; [|constructor]. unfold chain_equation. cbn [boundary_bag flat_map app]. rewrite !top_tower_of. now symmetry.
    + intros d (_ & _ & _ & eq & graded). apply (alone_empty G x y diagram (dim K A) d (top (tower_of t (arr A a b))) (top (tower_of u (arr A a b)))) in eq; [now subst| |exact graded]. rewrite !top_tower_of. now symmetry.
    + rewrite !top_tower_of in e. rewrite e. apply Permutation_sym, Permutation_nil in h. now subst.
Qed.
Corollary same_accepted A t u : cell_term G t A -> cell_term G u A -> gray_coherence G A t u = true -> gray_side G A t u = true.
Proof. intros ct cu same. unfold gray_side, gray_operation. now rewrite (same_only A t u ct cu same). Qed.
Lemma same_value B a b t u : top_support t = top_support u -> gray_coherence G (arr B a b) t u = true.
Proof. intros e. apply difference_zero. now rewrite e. Qed.
Lemma same_value_refl B a b t : gray_coherence G (arr B a b) t t = true.
Proof. now apply same_value. Qed.
Lemma same_refl A t : cell_term G t A -> gray_coherence G A t t = true.
Proof. destruct A; [intros (x & -> & _); cbn; apply Nat.eqb_refl|]. intros _. apply same_value_refl. Qed.

(* Total ends: the cell is the total one *)
Theorem total_only A t u : cell_term G t A -> cell_term G u A -> match A with star => tensor_dim (homs G) = 0 /\ t = var (hd 0 (objects G)) /\ u = var (last (objects G) 0)
    | _ => total_case G A (term_support t A) (term_support u A) = true end ->
  exists c, only_cell G A t u (top_support t) (top_support u) = Some c /\ bag_eq c (top_chain (homs G)).
Proof.
  pose proof (pasting_hom_path G diagram) as path. rewrite top_chain_correct. destruct A as [|A a b].
  - intros (x & -> & fx) (y & -> & _) (dim0 & [= ->] & [= ->]). rewrite dim0. unfold only_cell. set (x := hd 0 (objects G)) in *. set (y := last (objects G) 0) in *.
    pose proof (lookup_bound G x star fx) as low. destruct (chain_path_unit G x y _ path true) as [w one].
    pose proof (tuples_spec G diagram (S (len G)) x y 0) as spec. pose proof (tuples_nodup G (S (len G)) x y 0) as nd. unfold generators. set (l := tuples (steps G) (S (len G)) x y 0) in *.
    assert (all : forall v, In v l -> v = w).
    { intros v h. apply spec in h; [|lia|lia]. rewrite <- dim0 in h. apply (total_has_all G diagram) in h. rewrite dim0 in h. apply (Permutation_in _ one) in h. now destruct h as [->|[]]. }
    assert (here : In w l) by (apply spec; [lia|lia|]; pose proof (chain_path_basis G x y _ path true 0) as g; exact (proj1 (Forall_forall _ _) g w (Permutation_in _ (Permutation_sym one) (or_introl eq_refl)))).
    exists [w]. split; [|now symmetry]. destruct l as [|p [|q l]]; [easy|now rewrite (all p) by now left|]. exfalso. inversion nd as [|? ? out _]. apply out. rewrite (all p), (all q) by (cbn; auto). now left.
  - intros (x & y & ends & fx & _ & ct) (x' & y' & ends' & _ & _ & cu) total. rewrite ends in ends'. injection ends' as <- <-.
    unfold total_case in total. repeat rewrite andb_true_iff in total. destruct total as [valid [grade [source target]]]. apply Nat.eqb_eq in grade.
    unfold ends_ok in valid. rewrite ends in valid. cbn [var_at] in valid. apply andb_true_iff in valid as [first_ last_]. apply Nat.eqb_eq in first_, last_. subst x y.
    set (x := hd 0 (objects G)) in *. set (y := last (objects G) 0) in *. set (n := dim K A) in *. cbn [dim] in grade. fold n in grade.
    assert (side : forall v (up : bool), is_cell (C x y) n (tower_of v (arr A a b)) -> support_eqb (down G (term_support v (arr A a b))) (down G (boundary up (homs G))) = true ->
      tower_eq (tensor_tower (homs G) up n) (tower_of v (arr A a b))).
    { intros v up cv same. eapply pasting_reconstruct; [exact diagram|exact (tensor_tower_cell G x y _ path up n)|exact cv|]. intros w.
      assert (sup : forall z, In z (flatten (tensor_tower (homs G) up n)) <-> In z (boundary up (homs G))).
      { intros z. rewrite tensor_tower_support. unfold boundary. rewrite <- grade, Nat.sub_1_r. reflexivity. }
      rewrite (down_congr G _ _ sup w), (down_congr G _ _ (flat_term_support A v a b) w). symmetry. now apply support_eqb_spec. }
    pose proof (side t false ct source) as es. pose proof (side u true cu target) as et.
    assert (whole : is_cell (C x y) (S n) (cell_step (tower_of t (arr A a b)) (tower_of u (arr A a b)) (chain true (S n) (homs G)))).
    { eapply is_cell_invariant; [|exact (tensor_tower_cell G x y _ path true (S n))]. cbn [tower_eq tensor_tower]. split; [exact es|]. split; [exact et|reflexivity]. }
    destruct (one_chain_complete G diagram x y n _ _ ct cu (same_type_parallel t u A a b) _ whole) as (d & e & h).
    { intros d cell. exact (total_alone G diagram n _ _ d grade whole cell). }
    exists d. split; [|rewrite <- grade; exact h]. unfold only_cell. rewrite ends. cbn [dim]. rewrite Nat.sub_succ, Nat.sub_0_r. rewrite !top_tower_of in e. exact e.
Qed.
Corollary total_accepted A t u : cell_term G t A -> cell_term G u A -> A <> star -> total_case G A (term_support t A) (term_support u A) = true -> gray_side G A t u = true.
Proof.
  intros ct cu high total. destruct (total_only A t u ct cu) as (c & e & _); [now destruct A|]. unfold gray_side, gray_operation. now rewrite e.
Qed.
End Accepted.

(* The value of a coherence, by the one cell of its type *)
Lemma coh_value {K : Type} (D : Ctx K) A t u s c : only_cell D A t u (top_support t) (top_support u) = Some c -> top_support (coh D (arr A t u) s) = image_support (sub_tops s) c.
Proof. intros e. cbn [top_support]. now rewrite e. Qed.
