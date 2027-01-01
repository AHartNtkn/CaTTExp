(* Degreewise normal forms for K×Δ¹ glued to the two copies of L. *)
From Stdlib Require Import Logic.ProofIrrelevance.
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingEndpoints
  SimplicialSets SimplicialProducts SimplicialSubsets.

Section Endpoint.
  Context {K L : SimplicialSet} (j : SimplicialMap K L).

  Local Definition interior n (a : SimplexMap n 1) :=
    a <> simplicial_interval_constant n false /\ a <> simplicial_interval_constant n true.
  Local Definition pieces n :=
    ((simplices K n * { a : SimplexMap n 1 | interior n a }) + (bool * simplices L n))%type.

  Local Definition pack n (x : simplices K n) (a : SimplexMap n 1) : pieces n.
  Proof.
    destruct (simplicial_interval_end_dec n a false) as [equal | left].
    - exact (inr (false, simplicial_at j n x)).
    - destruct (simplicial_interval_end_dec n a true) as [equal | right].
      + exact (inr (true, simplicial_at j n x)).
      + exact (inl (x, exist _ a (conj left right))).
  Defined.

  Local Lemma pack_interior n x a (h : interior n a) :
    pack n x a = inl (x, exist _ a h).
  Proof.
    unfold pack.
    destruct (simplicial_interval_end_dec n a false) as [equal | left]; [exact (False_rect _ (proj1 h equal))|].
    destruct (simplicial_interval_end_dec n a true) as [equal | right]; [exact (False_rect _ (proj2 h equal))|].
    f_equal. f_equal. f_equal. apply proof_irrelevance.
  Qed.

  Local Lemma pack_end n x b :
    pack n x (simplicial_interval_constant n b) = inr (b, simplicial_at j n x).
  Proof.
    destruct b; unfold pack.
    - destruct (simplicial_interval_end_dec n _ false) as [equal | left].
      + exfalso. apply (simplicial_interval_constants_distinct n). now symmetry.
      + destruct (simplicial_interval_end_dec n _ true) as [equal | right]; [reflexivity|contradiction].
    - destruct (simplicial_interval_end_dec n _ false) as [equal | left]; [reflexivity|contradiction].
  Qed.

  Local Definition restrict m n (f : SimplexMap m n) (p : pieces n) : pieces m :=
    match p with
    | inl (x, a) => pack m (simplex_restrict K f x) (simplex_comp (proj1_sig a) f)
    | inr (b, y) => inr (b, simplex_restrict L f y)
    end.

  Local Lemma restrict_pack m n (f : SimplexMap m n) x a :
    restrict m n f (pack n x a) =
    pack m (simplex_restrict K f x) (simplex_comp a f).
  Proof.
    destruct (simplicial_interval_end_dec n a false) as [-> | left].
    - rewrite pack_end, simplicial_interval_constant_restrict, pack_end.
      cbn. now rewrite simplicial_natural.
    - destruct (simplicial_interval_end_dec n a true) as [-> | right].
      + rewrite pack_end, simplicial_interval_constant_restrict, pack_end.
        cbn. now rewrite simplicial_natural.
      + rewrite (pack_interior n x a (conj left right)). reflexivity.
  Qed.

  Definition simplicial_endpoint_pushout_object : SimplicialSet.
  Proof.
    refine (Build_SimplicialSet pieces restrict _ _).
    - intros n [[x [a h]] | [b y]]; cbn.
      + rewrite simplex_restrict_id, simplex_comp_id_right. apply pack_interior.
      + now rewrite simplex_restrict_id.
    - intros l m n f g [[x [a h]] | [b y]]; cbn.
      + rewrite restrict_pack, <- simplex_restrict_comp, <- simplex_comp_assoc. reflexivity.
      + now rewrite simplex_restrict_comp.
  Defined.

  Definition simplicial_endpoint_prescribed :
    SimplicialMap (simplicial_interval_object K) simplicial_endpoint_pushout_object.
  Proof.
    refine (Build_SimplicialMap (simplicial_interval_object K) simplicial_endpoint_pushout_object (fun n x => pack n (fst x) (snd x)) _).
    intros m n f [x a]. symmetry. apply restrict_pack.
  Defined.

  Definition simplicial_endpoint_side (b : bool) : SimplicialMap L simplicial_endpoint_pushout_object.
  Proof. refine (Build_SimplicialMap L simplicial_endpoint_pushout_object (fun n y => inr (b, y)) _). reflexivity. Defined.

  Lemma simplicial_endpoint_overlap b :
    simplicial_comp (simplicial_endpoint_side b) j =
    simplicial_comp simplicial_endpoint_prescribed (simplicial_interval_end_map K b).
  Proof.
    apply simplicial_map_ext. intros n x.
    change (inr (b, simplicial_at j n x) =
      pack n (fst (simplicial_at (simplicial_interval_end_map K b) n x))
        (snd (simplicial_at (simplicial_interval_end_map K b) n x))).
    rewrite simplicial_interval_end_at. symmetry. apply pack_end.
  Qed.


  Section UniversalProperty.
    Context {X : SimplicialSet} (a : SimplicialMap (simplicial_interval_object K) X)
      (side : bool -> SimplicialMap L X)
      (agree : forall b, simplicial_comp (side b) j =
        simplicial_comp a (simplicial_interval_end_map K b)).

    Local Definition assemble n (p : pieces n) : simplices X n :=
      match p with
      | inl (x, u) => simplicial_at a n (x, proj1_sig u)
      | inr (b, y) => simplicial_at (side b) n y
      end.

    Local Lemma assemble_pack n x u : assemble n (pack n x u) = simplicial_at a n (x, u).
    Proof.
      unfold pack.
      destruct (simplicial_interval_end_dec n u false) as [equal | not_left].
      - subst u. exact (f_equal (fun f => simplicial_at f n x) (agree false)).
      - destruct (simplicial_interval_end_dec n u true) as [equal | not_right].
        + subst u. exact (f_equal (fun f => simplicial_at f n x) (agree true)).
        + reflexivity.
    Qed.

    Definition simplicial_endpoint_assemble : SimplicialMap simplicial_endpoint_pushout_object X.
    Proof.
      refine (Build_SimplicialMap simplicial_endpoint_pushout_object X assemble _).
      intros m n f [[x [u h]] | [b y]]; cbn.
      - rewrite assemble_pack. exact (simplicial_natural a f (x,u)).
      - apply simplicial_natural.
    Defined.

    Lemma simplicial_endpoint_assemble_prescribed :
      simplicial_comp simplicial_endpoint_assemble simplicial_endpoint_prescribed = a.
    Proof. apply simplicial_map_ext. intros n [x u]. apply assemble_pack. Qed.

    Lemma simplicial_endpoint_assemble_side b :
      simplicial_comp simplicial_endpoint_assemble (simplicial_endpoint_side b) = side b.
    Proof. apply simplicial_map_ext. reflexivity. Qed.
  End UniversalProperty.

  Lemma simplicial_endpoint_ext {X} (f g : SimplicialMap simplicial_endpoint_pushout_object X)
    (same_prescribed : simplicial_comp f simplicial_endpoint_prescribed =
      simplicial_comp g simplicial_endpoint_prescribed)
    (same_side : forall b, simplicial_comp f (simplicial_endpoint_side b) =
      simplicial_comp g (simplicial_endpoint_side b)) : f = g.
  Proof.
    apply simplicial_map_ext. intros n [[x [u h]] | [b y]].
    - pose proof (f_equal (fun hmap : SimplicialMap (simplicial_interval_object K) X => simplicial_at hmap n (x,u)) same_prescribed) as equal.
      change (simplicial_at f n (pack n x u) = simplicial_at g n (pack n x u)) in equal.
      now rewrite (pack_interior n x u h) in equal.
    - exact (f_equal (fun u => simplicial_at u n y) (same_side b)).
  Qed.

  Local Definition choose_side {X} (s t : SimplicialMap L X) (b : bool) := if b then t else s.
  Local Lemma choose_side_agrees {X} a (s t : SimplicialMap L X)
    (hs : simplicial_comp s j = simplicial_comp a (simplicial_interval_end_map K false))
    (ht : simplicial_comp t j = simplicial_comp a (simplicial_interval_end_map K true)) b :
    simplicial_comp (choose_side s t b) j = simplicial_comp a (simplicial_interval_end_map K b).
  Proof. now destruct b. Qed.

  Definition simplicial_endpoint_pushout :
    @EndpointPushout simplicial_category K L (simplicial_interval K) j.
  Proof.
    refine (@Build_EndpointPushout simplicial_category K L (simplicial_interval K) j
      simplicial_endpoint_pushout_object simplicial_endpoint_prescribed
      (simplicial_endpoint_side false) (simplicial_endpoint_side true)
      (simplicial_endpoint_overlap false) (simplicial_endpoint_overlap true)
      (fun X a s t hs ht => simplicial_endpoint_assemble a (choose_side s t)
        (choose_side_agrees a s t hs ht)) _ _ _ _).
    - intros. apply simplicial_endpoint_assemble_prescribed.
    - intros X a s t hs ht. exact (simplicial_endpoint_assemble_side a (choose_side s t) (choose_side_agrees a s t hs ht) false).
    - intros X a s t hs ht. exact (simplicial_endpoint_assemble_side a (choose_side s t) (choose_side_agrees a s t hs ht) true).
    - intros X a b same start finish. apply simplicial_endpoint_ext; [exact same|].
      intros end_at. now destruct end_at.
  Defined.


  Definition simplicial_endpoint_pushout_map :
    SimplicialMap simplicial_endpoint_pushout_object (simplicial_interval_object L) :=
    simplicial_endpoint_assemble (simplicial_interval_map j) (simplicial_interval_end_map L)
      (fun b => simplicial_interval_end_natural j b).

  Theorem simplicial_endpoint_pushout_levelwise_injective
    (injective_j : forall n (x y : simplices K n),
      simplicial_at j n x = simplicial_at j n y -> x = y) n
    (u v : simplices simplicial_endpoint_pushout_object n) :
    simplicial_at simplicial_endpoint_pushout_map n u =
    simplicial_at simplicial_endpoint_pushout_map n v -> u = v.
  Proof.
    destruct u as [[x [s hs]] | [b x]], v as [[y [t ht]] | [c y]].
    - intros same. change ((simplicial_at j n x, s) = (simplicial_at j n y, t)) in same. injection same as a equal. subst t.
      apply injective_j in a. subst y. f_equal. f_equal. f_equal. apply proof_irrelevance.
    - intros same. change ((simplicial_at j n x, s) = simplicial_at (simplicial_interval_end_map L c) n y) in same.
      rewrite simplicial_interval_end_at in same. injection same as _ equal.
      exfalso. destruct c; [apply (proj2 hs)|apply (proj1 hs)]; exact equal.
    - intros same. change (simplicial_at (simplicial_interval_end_map L b) n x = (simplicial_at j n y, t)) in same.
      rewrite simplicial_interval_end_at in same. injection same as _ equal.
      exfalso. destruct b; [apply (proj2 ht)|apply (proj1 ht)]; symmetry; exact equal.
    - intros same. change (simplicial_at (simplicial_interval_end_map L b) n x =
        simplicial_at (simplicial_interval_end_map L c) n y) in same.
      rewrite !simplicial_interval_end_at in same. injection same as -> equal.
      destruct b, c; try reflexivity; exfalso; apply (simplicial_interval_constants_distinct n);
        first [exact equal | symmetry; exact equal].
  Qed.
  Theorem simplicial_endpoint_pushout_vertex
    (v : SimplicialMap (standard_simplex 0) simplicial_endpoint_pushout_object) :
    exists b (u : SimplicialMap (standard_simplex 0) L),
      v = simplicial_comp (simplicial_endpoint_side b) u.
  Proof.
    destruct (map_to_simplex _ _ v) as [[x [a hs]] | [b y]] eqn:read.
    - destruct (simplicial_interval_zero_is_end a) as [[|] equal]; destruct hs as [left right]; contradiction.
    - exists b, (simplex_to_map L 0 y).
      transitivity (simplex_to_map simplicial_endpoint_pushout_object 0 (map_to_simplex _ _ v)).
      + symmetry. apply map_to_simplex_to_map.
      + rewrite read. symmetry. apply simplicial_map_on_vertex.
  Qed.
  Lemma simplicial_endpoint_pushout_map_comparison :
    @endpoint_pushout_product simplicial_category K L (simplicial_interval K) (simplicial_interval L)
      j (simplicial_interval_map j) (simplicial_interval_end_natural j false)
      (simplicial_interval_end_natural j true) simplicial_endpoint_pushout =
    simplicial_endpoint_pushout_map.
  Proof. apply simplicial_map_ext. intros n [[x u] | [[] y]]; reflexivity. Qed.
End Endpoint.
