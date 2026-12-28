From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Logic.Eqdep_dec
  ZArith.BinInt setoid_ring.ZArithRing Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex.
Import ListNotations.

(* Def 6 (§2). The basis of λΘ is the set of names of the kernel globe.
   A Boolean membership witness makes equality depend only on the name. *)
Definition name_present (names : list nat) (x : nat) : bool :=
  existsb (Nat.eqb x) names.

Lemma name_present_spec names x : name_present names x = true <-> In x names.
Proof.
  unfold name_present. rewrite existsb_exists. split.
  - intros (y & inside & equal). now apply Nat.eqb_eq in equal; subst.
  - intro inside. exists x. now rewrite Nat.eqb_refl.
Qed.

Definition named_basis names := {x : nat | name_present names x = true}.
Definition basis_name {names} (a : named_basis names) : nat := proj1_sig a.

Lemma basis_present names (a : named_basis names) : In (basis_name a) names.
Proof. apply name_present_spec. exact (proj2_sig a). Qed.

Lemma basis_name_injective names (a b : named_basis names) :
  basis_name a = basis_name b -> a = b.
Proof.
  destruct a as [x px], b as [y py]. cbn. unfold basis_name; cbn.
  intros ->. f_equal. apply UIP_dec. decide equality.
Qed.

Definition named_basis_eq_dec names (a b : named_basis names) : {a = b} + {a <> b}.
Proof.
  destruct (Nat.eq_dec (basis_name a) (basis_name b)) as [eq|neq].
  - left. now apply basis_name_injective.
  - right. intros ->. now apply neq.
Defined.

Definition basis_lookup names (x : nat) : option (named_basis names) :=
  match Bool.bool_dec (name_present names x) true with
  | left present => Some (exist _ x present)
  | right _ => None
  end.

Lemma basis_lookup_present names x : In x names ->
  exists a, basis_lookup names x = Some a /\ basis_name a = x.
Proof.
  intro present. apply name_present_spec in present. unfold basis_lookup.
  destruct (Bool.bool_dec (name_present names x) true) as [found|missing].
  - exists (exist _ x found). auto.
  - contradiction.
Qed.

Definition enumerate_basis names : list (named_basis names) :=
  flat_map (fun x => match basis_lookup names x with Some a => [a] | None => [] end) names.

Lemma enumerate_basis_labels names : map basis_name (enumerate_basis names) = names.
Proof.
  unfold enumerate_basis.
  assert (enumerates : forall xs, incl xs names ->
    map basis_name
      (flat_map (fun x => match basis_lookup names x with Some a => [a] | None => [] end) xs) = xs).
  { induction xs as [|x xs IH]; intros inside; [reflexivity|].
    destruct (basis_lookup_present names x (inside x (or_introl eq_refl)))
      as (a & lookup & label).
    cbn [flat_map]. rewrite lookup. cbn [app map]. rewrite label, IH; [reflexivity|].
    intros y member. apply inside. now right. }
  apply enumerates, incl_refl.
Qed.

Lemma enumerate_basis_complete names (a : named_basis names) : In a (enumerate_basis names).
Proof.
  pose proof (basis_present names a) as inside.
  rewrite <- enumerate_basis_labels in inside.
  apply in_map_iff in inside as (b & label & occurs).
  apply basis_name_injective in label. now subst b.
Qed.

Lemma enumerate_basis_distinct names : NoDup names -> NoDup (enumerate_basis names).
Proof.
  rewrite <- enumerate_basis_labels at 1.
  generalize (enumerate_basis names). induction l as [|a l IH]; intros distinct.
  - constructor.
  - inversion distinct as [|? ? absent tail]; subst. constructor.
    + intro member. apply absent. now apply in_map.
    + now apply IH.
Qed.

Section GlobularFacts.
Context (D : look) (g : nat).

(* Every positive dimensional generator has both immediate faces in the
   globe, of the same type. The base type may itself be a cell type. *)
Definition local_faces (A : ty) (names : list nat) : Prop :=
  forall c, In c names ->
  D c = A \/
  exists B s t, D c = cell To g B (var s) (var t) /\
    D s = B /\ D t = B /\ In s names /\ In t names /\
    (levels A <= levels B)%nat.

Lemma local_faces_cons x P y Ps c :
  In c (globe_vars (Glob x ((P, y) :: Ps))) <->
  c = x \/ In c (globe_vars P) \/ In c (globe_vars (Glob y Ps)).
Proof.
  change (In c (x :: globe_vars P ++ globe_vars (Glob y Ps)) <-> c = x \/ In c (globe_vars P) \/ In c (globe_vars (Glob y Ps))).
  cbn [In]. rewrite in_app_iff. intuition congruence.
Qed.

Scheme local_globular_ind := Induction for globular Sort Prop
  with local_globulars_ind := Induction for globulars Sort Prop.
Combined Scheme local_globular_mutind from local_globular_ind, local_globulars_ind.

Lemma globular_local_mutual :
  (forall A P, globular D g A P -> local_faces A (globe_vars P)) /\
  (forall A x Ps, globulars D g A x Ps -> D x = A -> local_faces A (globe_vars (Glob x Ps))).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps base _ IH. now apply IH.
  - intros A x base c [root|[]]. subst c. now left.
  - intros A x P y Ps _ inner target _ tail source c member.
    apply local_faces_cons in member as [->|[inside|inside]].
    + now left.
    + destruct (inner c inside) as [cell_type|(B & s & t & top & src & dst & has_s & has_t & lev)].
      * right. exists A, x, y. repeat split; try assumption; try lia.
        -- apply local_faces_cons. now left.
        -- apply local_faces_cons. right. right. now left.
      * right. exists B, s, t. repeat split; try assumption.
        -- apply local_faces_cons. now right; left.
        -- apply local_faces_cons. now right; left.
        -- cbn [levels] in lev. lia.
    + destruct (tail target c inside) as [base|(B & s & t & top & src & dst & has_s & has_t & lev)].
      * now left.
      * right. exists B, s, t. repeat split; try assumption.
        -- apply local_faces_cons. now right; right.
        -- apply local_faces_cons. now right; right.
Qed.

Theorem globular_local_faces A P : globular D g A P -> local_faces A (globe_vars P).
Proof. apply (proj1 globular_local_mutual). Qed.

End GlobularFacts.

Section GlobeComplex.
Context (D : look) (A : ty) (P : globe).
Open Scope Z_scope.

Definition globe_basis := named_basis (globe_vars P).

Definition globe_degree (a : globe_basis) : nat :=
  levels (D (basis_name a)) - levels A.

Definition globe_boundary (a : globe_basis) : chain globe_basis :=
  if Nat.eqb (globe_degree a) O then [] else
    match D (basis_name a) with
    | cell To _ _ (var x) (var y) =>
      match basis_lookup (globe_vars P) x, basis_lookup (globe_vars P) y with
      | Some s, Some t => [(t, 1); (s, -1)]
      | _, _ => []
      end
    | _ => []
    end.

Definition globe_augmentation (a : globe_basis) : Z :=
  if Nat.eqb (globe_degree a) O then 1 else 0.

Lemma globe_degree_on_type (a b : globe_basis) : D (basis_name a) = D (basis_name b) ->
  globe_degree a = globe_degree b.
Proof. unfold globe_degree. now intros ->. Qed.

Lemma globe_boundary_on_type (a b : globe_basis) : D (basis_name a) = D (basis_name b) ->
  globe_boundary a = globe_boundary b.
Proof. intro eq. unfold globe_boundary, globe_degree. now rewrite eq. Qed.

Context (g : nat) (shape : globular D g A P).

Local Lemma globe_boundary_zero a : globe_degree a = O -> globe_boundary a = [].
Proof. intro degree. unfold globe_boundary. now rewrite degree. Qed.

(* A positive dimensional generator has the two faces of its kernel
   declaration, with differential target minus source. *)
Theorem globe_boundary_faces a : (O < globe_degree a)%nat ->
  exists B (s t : globe_basis),
    D (basis_name a) = cell To g B (var (basis_name s)) (var (basis_name t)) /\
    D (basis_name s) = B /\ D (basis_name t) = B /\
    S (globe_degree s) = globe_degree a /\ globe_degree s = globe_degree t /\
    globe_boundary a = [(t, 1); (s, -1)].
Proof.
  intro positive.
  destruct (globular_local_faces D g A P shape _ (basis_present _ a))
    as [base|(B & x & y & cell_type & sx & ty & has_x & has_y & dim)].
  - unfold globe_degree in positive. rewrite base in positive. lia.
  - destruct (basis_lookup_present _ _ has_x) as (s & found_s & name_s).
    destruct (basis_lookup_present _ _ has_y) as (t & found_t & name_t).
    exists B, s, t. repeat split.
    + now rewrite name_s, name_t.
    + now rewrite name_s.
    + now rewrite name_t.
    + unfold globe_degree. rewrite name_s, sx, cell_type. cbn [levels]. lia.
    + apply globe_degree_on_type. now rewrite name_s, name_t, sx, ty.
    + unfold globe_boundary. destruct (Nat.eqb (globe_degree a) O) eqn:zero.
      * apply Nat.eqb_eq in zero. lia.
      * now rewrite cell_type, found_s, found_t.
Qed.

Local Lemma globe_boundary_degree a b k : In (b, k) (globe_boundary a) ->
  S (globe_degree b) = globe_degree a.
Proof.
  destruct (Nat.eq_dec (globe_degree a) O) as [zero|nonzero].
  - rewrite globe_boundary_zero by assumption. contradiction.
  - destruct (globe_boundary_faces a ltac:(lia)) as (B & s & t & _ & _ & _ & degree & eq & boundary).
    rewrite boundary. intros [same|[same|[]]].
    + injection same as label coeff. subst b. now rewrite <- eq.
    + injection same as label coeff. now subst b.
Qed.

Local Lemma globe_boundary_square a f :
  evaluate (globe_boundary a) (fun b => evaluate (globe_boundary b) f) = 0.
Proof.
  destruct (Nat.eq_dec (globe_degree a) O) as [zero|nonzero].
  - now rewrite globe_boundary_zero.
  - destruct (globe_boundary_faces a ltac:(lia)) as (B & s & t & _ & src & dst & _ & _ & boundary).
    rewrite boundary. cbn [evaluate].
    rewrite (globe_boundary_on_type t s (eq_trans dst (eq_sym src))). ring.
Qed.

Local Lemma globe_augmentation_degree a : globe_degree a <> O -> globe_augmentation a = 0.
Proof.
  intro positive. unfold globe_augmentation.
  destruct (Nat.eqb (globe_degree a) O) eqn:zero; [|reflexivity].
  apply Nat.eqb_eq in zero. contradiction.
Qed.

Local Lemma globe_augmentation_boundary a :
  evaluate (globe_boundary a) globe_augmentation = 0.
Proof.
  destruct (Nat.eq_dec (globe_degree a) O) as [zero|nonzero].
  - now rewrite globe_boundary_zero.
  - destruct (globe_boundary_faces a ltac:(lia)) as (B & s & t & _ & _ & _ & _ & eq & boundary).
    rewrite boundary. cbn [evaluate]. unfold globe_augmentation. rewrite eq. ring.
Qed.

Definition lambda_complex : directed_complex :=
  {| dc_basis := globe_basis;
     dc_degree := globe_degree;
     dc_boundary := globe_boundary;
     dc_augmentation := globe_augmentation;
     dc_boundary_degree := globe_boundary_degree;
     dc_boundary_square := globe_boundary_square;
     dc_augmentation_degree := globe_augmentation_degree;
     dc_augmentation_boundary := globe_augmentation_boundary |}.

Definition lambda_basis_eq_dec :
  forall a b : dc_basis lambda_complex, {a = b} + {a <> b} :=
  named_basis_eq_dec (globe_vars P).

Definition lambda_basis : list (dc_basis lambda_complex) :=
  nodup lambda_basis_eq_dec (enumerate_basis (globe_vars P)).

Theorem lambda_basis_labels :
  NoDup (globe_vars P) -> map basis_name lambda_basis = globe_vars P.
Proof.
  intros distinct. unfold lambda_basis.
  rewrite nodup_fixed_point by now apply enumerate_basis_distinct.
  apply enumerate_basis_labels.
Qed.

Theorem lambda_basis_complete (a : dc_basis lambda_complex) : In a lambda_basis.
Proof. unfold lambda_basis. apply nodup_In, enumerate_basis_complete. Qed.

Theorem lambda_basis_distinct : NoDup lambda_basis.
Proof. apply NoDup_nodup. Qed.

Definition lambda_basis_in_degree n :=
  filter (fun a => Nat.eqb (dc_degree a) n) lambda_basis.

Lemma lambda_basis_in_degree_spec n (a : dc_basis lambda_complex) :
  In a (lambda_basis_in_degree n) <-> dc_degree a = n.
Proof.
  unfold lambda_basis_in_degree. rewrite filter_In, Nat.eqb_eq.
  now split; [intros [_ degree]|split; [apply lambda_basis_complete|]].
Qed.

Lemma lambda_basis_in_degree_distinct n : NoDup (lambda_basis_in_degree n).
Proof. apply NoDup_filter, lambda_basis_distinct. Qed.

End GlobeComplex.
