(* Transport tables along a map of bases that preserves the complex data. *)
From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.BinInt.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu.

Record basis_map (K L : directed_complex) (f : dc_basis K -> dc_basis L) : Prop := {
  basis_map_degree : forall a, dc_degree (f a) = dc_degree a;
  basis_map_augmentation : forall a, dc_augmentation (f a) = dc_augmentation a;
  basis_map_boundary : forall a test,
    evaluate (dc_boundary (f a)) test = evaluate (dc_boundary a) (fun b => test (f b))
}.

Definition map_table K L (f : dc_basis K -> dc_basis L) (x : table K) : table L :=
  fun i side => map f (x i side).

Lemma row_map_table K L (f : dc_basis K -> dc_basis L) x i side test :
  row L (map_table K L f x) i side test = row K x i side (fun b => test (f b)).
Proof.
  unfold row, map_table. induction (x i side) as [|a xs IH]; [reflexivity|].
  cbn [map]. now rewrite !evaluate_positive_cons, IH.
Qed.

Lemma row_test_agree K x i side (f g : dc_basis K -> Z) :
  (forall b, f b = g b) -> row K x i side f = row K x i side g.
Proof. intro same. apply evaluate_agree. intros b coeff _. apply same. Qed.

Lemma map_table_respects K L (f : dc_basis K -> dc_basis L) x y :
  table_eq K x y -> table_eq L (map_table K L f x) (map_table K L f y).
Proof. intros same i side test. rewrite !row_map_table. apply same. Qed.

Lemma map_table_cell K L (f : dc_basis K -> dc_basis L) n x :
  basis_map K L f -> nu_cell K n x -> nu_cell L n (map_table K L f x).
Proof.
  intros [degree aug boundary] [graded augmented balanced top truncated]. constructor.
  - intros i side. unfold map_table. apply Forall_map.
    eapply Forall_impl; [|exact (graded i side)]. intros a at_i. now rewrite degree.
  - intros side. rewrite row_map_table.
    rewrite <- (augmented side). apply row_test_agree. exact aug.
  - intros i side test. rewrite !row_map_table. rewrite <- (balanced i side).
    apply row_test_agree. exact (fun a => boundary a test).
  - intros test. rewrite !row_map_table. apply top.
  - intros i side above. unfold map_table. now rewrite truncated.
Qed.

Definition transport_nu K L f (preserves : basis_map K L f) n (x : nu K n) : nu L n :=
  exist _ (map_table K L f (proj1_sig x)) (map_table_cell K L f n _ preserves (proj2_sig x)).

Lemma basis_map_inverse K L (f : dc_basis K -> dc_basis L) (g : dc_basis L -> dc_basis K) :
  (forall a, g (f a) = a) -> (forall b, f (g b) = b) -> basis_map K L f -> basis_map L K g.
Proof.
  intros inverse_left inverse_right [degree aug boundary]. constructor.
  - intro b. rewrite <- degree. now rewrite inverse_right.
  - intro b. rewrite <- aug. now rewrite inverse_right.
  - intros b test.
    pose proof (boundary (g b) (fun c => test (g c))) as preserved.
    rewrite inverse_right in preserved. rewrite preserved.
    symmetry. apply evaluate_agree. intros a coeff _. now rewrite inverse_left.
Qed.

Lemma transport_nu_inverse K L f g (forward : basis_map K L f) (back : basis_map L K g) n (x : nu K n) :
  (forall a, g (f a) = a) ->
  nu_equal K n (transport_nu L K g back n (transport_nu K L f forward n x)) x.
Proof.
  intros inverse i side test. cbn [transport_nu proj1_sig].
  rewrite !row_map_table. apply row_test_agree. intro a. now rewrite inverse.
Qed.

Lemma map_table_face K L (f : dc_basis K -> dc_basis L) k s x :
  table_eq L (map_table K L f (face K k s x)) (face L k s (map_table K L f x)).
Proof.
  intros i side test. unfold row, map_table, face. now destruct (Nat.compare i k).
Qed.

Lemma basis_map_compose K L M (f : dc_basis K -> dc_basis L) (g : dc_basis L -> dc_basis M) :
  basis_map K L f -> basis_map L M g -> basis_map K M (fun a => g (f a)).
Proof.
  intros [degree_f aug_f boundary_f] [degree_g aug_g boundary_g]. constructor.
  - intro a. now rewrite degree_g, degree_f.
  - intro a. now rewrite aug_g, aug_f.
  - intros a test. now rewrite boundary_g, boundary_f.
Qed.

Lemma transport_nu_respects K L f (preserves : basis_map K L f) n (x y : nu K n) :
  nu_equal K n x y ->
  nu_equal L n (transport_nu K L f preserves n x) (transport_nu K L f preserves n y).
Proof. apply map_table_respects. Qed.

Lemma map_table_matches K L (f : dc_basis K -> dc_basis L) k x y :
  matches K k x y -> matches L k (map_table K L f x) (map_table K L f y).
Proof.
  intros same. unfold matches in *.
  eapply table_eq_trans; [apply table_eq_sym, map_table_face|].
  eapply table_eq_trans; [now apply map_table_respects|apply map_table_face].
Qed.

Lemma map_table_compose K L (f : dc_basis K -> dc_basis L) k x y :
  table_eq L (map_table K L f (compose K k x y))
    (compose L k (map_table K L f x) (map_table K L f y)).
Proof.
  intros i side test. unfold row, map_table, compose.
  destruct (Nat.compare i k); [now destruct side|reflexivity|now rewrite map_app].
Qed.

Lemma transport_nu_compose K L f (preserves : basis_map K L f) n k below
    (x y : nu K n) (matching : matches K k (proj1_sig x) (proj1_sig y)) :
  nu_equal L n
    (transport_nu K L f preserves n (nu_compose K n k below x y matching))
    (nu_compose L n k below (transport_nu K L f preserves n x) (transport_nu K L f preserves n y)
      (map_table_matches K L f k _ _ matching)).
Proof. apply map_table_compose. Qed.
