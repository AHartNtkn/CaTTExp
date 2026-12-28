From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import Syntax Subst GraySupport StrictCell StrictInterpret.
Import ListNotations.

Lemma product_left_unit X : product_support [[]] X = X.
Proof. unfold product_support. simpl. now rewrite map_id, app_nil_r. Qed.

Lemma product_right_unit X : product_support X [[]] = X.
Proof.
  induction X as [|x X IH]; [reflexivity|].
  change ((x ++ []) :: product_support X [[]] = x :: X).
  now rewrite app_nil_r, IH.
Qed.

Lemma product_left_congr X X' Y : bag_eq X X' ->
  bag_eq (product_support X Y) (product_support X' Y).
Proof. unfold product_support. apply bag_map_congr. Qed.

Lemma product_right_congr X Y Y' : bag_eq Y Y' ->
  bag_eq (product_support X Y) (product_support X Y').
Proof.
  intros eq. induction X as [|x X IH]; simpl; [reflexivity|].
  apply Permutation_app; [now apply Permutation_map|exact IH].
Qed.

Lemma flat_map_map_comp {A B C} (f : B -> list C) (g : A -> B) xs :
  flat_map f (map g xs) = flat_map (fun x => f (g x)) xs.
Proof. induction xs; simpl; congruence. Qed.

Lemma map_flat_map_comp {A B C} (f : B -> C) (g : A -> list B) xs :
  map f (flat_map g xs) = flat_map (fun x => map f (g x)) xs.
Proof.
  induction xs; simpl; [reflexivity|]. now rewrite map_app, IHxs.
Qed.

Local Lemma flat_map_extensional {A B} (f g : A -> list B) xs :
  (forall x, f x = g x) -> flat_map f xs = flat_map g xs.
Proof. intros equal. induction xs; simpl; [reflexivity|now rewrite equal, IHxs]. Qed.

Lemma product_assoc X Y Z :
  product_support (product_support X Y) Z = product_support X (product_support Y Z).
Proof.
  unfold product_support. rewrite bag_map_fuse.
  apply flat_map_extensional. intros x.
  rewrite flat_map_map_comp, map_flat_map_comp.
  apply flat_map_extensional. intros y.
  rewrite map_map. apply map_ext. intros z. symmetry. apply app_assoc.
Qed.

Lemma flat_map_sum {X} (f g : X -> bag) xs :
  bag_eq (flat_map (fun x => f x ++ g x) xs) (flat_map f xs ++ flat_map g xs).
Proof.
  apply bag_counts. intros a. induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite !count_occ_app in *. lia.
Qed.

Lemma flat_map_swap {X Y} (f : X -> Y -> bag) xs ys :
  bag_eq (flat_map (fun x => flat_map (f x) ys) xs)
         (flat_map (fun y => flat_map (fun x => f x y) xs) ys).
Proof.
  induction xs as [|x xs IH]; simpl.
  - symmetry. induction ys; simpl; [reflexivity|exact IHys].
  - transitivity (flat_map (f x) ys ++ flat_map (fun y => flat_map (fun z => f z y) xs) ys).
    + apply Permutation_app_head. exact IH.
    + symmetry. apply flat_map_sum.
Qed.

Lemma image_tuple_product tops u v :
  image_tuple tops (u ++ v) = product_support (image_tuple tops u) (image_tuple tops v).
Proof.
  induction u; cbn [app image_tuple].
  - now rewrite product_left_unit.
  - now rewrite IHu, product_assoc.
Qed.

Lemma flat_map_pointwise (f g : tuple -> bag) (X : bag) :
  (forall x, bag_eq (f x) (g x)) -> bag_eq (flat_map f X) (flat_map g X).
Proof. intros same. induction X; simpl; [reflexivity|].
  apply Permutation_app; [apply same|exact IHX].
Qed.

Lemma image_product tops X Y :
  bag_eq (image_support tops (product_support X Y))
         (product_support (image_support tops X) (image_support tops Y)).
Proof.
  unfold image_support, product_support.
  rewrite !bag_map_fuse.
  apply flat_map_pointwise. intros x.
  rewrite flat_map_map_comp.
  transitivity (flat_map (fun y => product_support (image_tuple tops x) (image_tuple tops y)) Y).
  { apply flat_map_pointwise. intros y. now rewrite image_tuple_product. }
  unfold product_support.
  transitivity (flat_map (fun a => flat_map (fun y => map (app a) (image_tuple tops y)) Y)
                (image_tuple tops x)).
  { symmetry. apply flat_map_swap. }
  apply flat_map_pointwise. intros a.
  now rewrite map_flat_map_comp.
Qed.

Lemma image_nth R S n :
  nth n (map (image_support S) R) [] = image_support S (nth n R []).
Proof. revert n. induction R; intros [|n]; simpl; auto. Qed.

Lemma image_tuple_fuse R S w :
  bag_eq (image_support S (image_tuple R w))
         (image_tuple (map (image_support S) R) w).
Proof.
  induction w as [|v w IH]; cbn [image_tuple].
  - reflexivity.
  - transitivity (product_support (image_support S (nth v R []))
      (image_support S (image_tuple R w))).
    + apply image_product.
    + rewrite image_nth.
      now apply product_right_congr.
Qed.

Lemma image_support_fuse R S C :
  bag_eq (image_support S (image_support R C))
         (image_support (map (image_support S) R) C).
Proof.
  unfold image_support at 1 2 3. rewrite bag_map_fuse.
  apply flat_map_pointwise. apply image_tuple_fuse.
Qed.

Lemma image_tuple_congr R S w :
  Forall2 bag_eq R S -> bag_eq (image_tuple R w) (image_tuple S w).
Proof.
  intros related. induction w as [|v w IH]; cbn [image_tuple]; [reflexivity|].
  transitivity (product_support (nth v S []) (image_tuple R w)).
  - apply product_left_congr. clear IH. revert v. induction related; intros [|v]; simpl; auto; reflexivity.
  - now apply product_right_congr.
Qed.

Lemma image_support_congr R S C :
  Forall2 bag_eq R S -> bag_eq (image_support R C) (image_support S C).
Proof. intros related. apply flat_map_pointwise. now intros w; apply image_tuple_congr. Qed.

Section Substitution.
Context {K : Type}.

Lemma sub_tops_len (s : Sub K) : length (sub_tops s) = sub_len K s.
Proof. induction s; cbn [sub_tops sub_len]; [reflexivity|]. rewrite length_app, IHs. simpl. lia. Qed.

Lemma sub_tops_lookup (s : Sub K) i :
  i < sub_len K s -> nth i (sub_tops s) [] = top_support (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; cbn [sub_tops sub_len sub_lookup]; intros bound; [lia|].
  destruct (Nat.eqb i (sub_len K s)) eqn:test.
  - apply Nat.eqb_eq in test. subst i.
    rewrite app_nth2 by (rewrite sub_tops_len; lia).
    rewrite sub_tops_len. now replace (sub_len K s - sub_len K s) with 0 by lia.
  - apply Nat.eqb_neq in test. rewrite app_nth1; [apply IH; lia|rewrite sub_tops_len; lia].
Qed.

Fixpoint top_substitution t (s : Sub K) (scope : scoped_tm (sub_len K s) t) {struct t} :
  bag_eq (top_support (subst_tm K t s)) (image_support (sub_tops s) (top_support t))
with tops_substitution r (s : Sub K) (scope : scoped_sub (sub_len K s) r) {struct r} :
  Forall2 bag_eq (sub_tops (compose K r s)) (map (image_support (sub_tops s)) (sub_tops r)).
Proof.
  - destruct t as [v|D A r|k|k D ms A r]; try reflexivity.
    + cbn [subst_tm top_support image_support image_tuple flat_map].
      now rewrite product_right_unit, app_nil_r, (sub_tops_lookup s v scope).
    + cbn [subst_tm]. destruct A as [|A t u]; [reflexivity|].
      cbn [top_support]. set (C := match A with
        | star => top_chain (homs D)
        | arr _ _ _ =>
            if coherence_case D A (top_support t ++ type_support A)
                                  (top_support u ++ type_support A)
            then [] else top_chain (homs D)
        end).
      transitivity (image_support (map (image_support (sub_tops s)) (sub_tops r)) C).
      * now apply image_support_congr, tops_substitution.
      * symmetry. apply image_support_fuse.
  - destruct r as [|r t]; cbn [compose sub_tops]; [constructor|].
    destruct scope as [r_ok t_ok]. rewrite map_app. apply Forall2_app.
    + now apply tops_substitution.
    + constructor; [now apply top_substitution|constructor].
Qed.

Theorem tower_substitution t A (s : Sub K) :
  scoped_tm (sub_len K s) t -> scoped_ty (sub_len K s) A ->
  tower_eq (tower_of (subst_tm K t s) (subst_ty A s))
           (map_tower (image_tuple (sub_tops s)) (tower_of t A)).
Proof.
  revert t. induction A as [|A IH x y]; intros t t_ok A_ok.
  - apply tower_eq_refl.
  - destruct A_ok as [A_ok [x_ok y_ok]]. destruct A as [|A a b].
    + exact (top_substitution t s t_ok).
    + change (tower_eq (tower_of (subst_tm K x s) (subst_ty (arr A a b) s))
                       (map_tower (image_tuple (sub_tops s)) (tower_of x (arr A a b))) /\
              tower_eq (tower_of (subst_tm K y s) (subst_ty (arr A a b) s))
                       (map_tower (image_tuple (sub_tops s)) (tower_of y (arr A a b))) /\
              bag_eq (top_support (subst_tm K t s)) (image_support (sub_tops s) (top_support t))).
      split; [exact (IH x x_ok A_ok)|].
      split; [exact (IH y y_ok A_ok)|exact (top_substitution t s t_ok)].
Qed.

End Substitution.
