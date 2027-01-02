(* A representable chain admits a unique extension of each composable
   pair from the concrete binary spine. The extension reads the long
   edge as the composite of the two represented arrows. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeCellIdentification SimplicialSets
  SimplicialPresheaves SimplicialPresheafRepresentables UnaryChainSite UnaryChainSpine.

Local Abbreviation Site := unary_chain_site.
Local Abbreviation Model := (simplicial_presheaf_category Site).
Local Abbreviation Hom := (SimplicialPresheafMap Site).
Local Abbreviation read m := (@representable_vertex Site m _).
Local Infix "●" := (@mapping_comp Model _ _ _) (at level 40, left associativity).
Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
Local Arguments pushout_overlap {_ _ _ _ _ _} _.
Local Arguments pushout_ext {_ _ _ _ _ _} _ {_} _ _ _ _.

Local Lemma chain_vertex_read {m n} (f : SimplexMap m n) :
  read m (unary_chain_site_map f) = f.
Proof. apply simplex_comp_id_right. Qed.

Local Lemma chain_vertex_write {m n} (f : Hom (unary_chain m) (unary_chain n)) :
  unary_chain_site_map (read m f) = f.
Proof.
  rewrite <- (@representable_map_round_trip Site m _ (unary_chain_site_map (read m f))).
  rewrite chain_vertex_read. apply representable_map_round_trip.
Qed.

Local Definition first {n} (f : SimplexMap 1 n) := simplex_at f (exist _ 0 (Nat.le_0_l 1)).
Local Definition last {n} (f : SimplexMap 1 n) := simplex_at f (exist _ 1 (Nat.le_refl 1)).

Section OrdinalExtension.
  Context {n : nat} (f g : SimplexMap 1 n) (joined : last f = first g).

  Definition ordinal_binary_extension : SimplexMap 2 n.
  Proof.
    refine (Build_SimplexMap 2 n (fun x =>
      match proj1_sig x with 0 => first f | 1 => last f | _ => last g end) _).
    intros [[|[|x]] bx] [[|[|y]] by0] ordered; cbn in *; try lia; try reflexivity.
    - apply simplex_monotone. cbn. lia.
    - transitivity (proj1_sig (last f)).
      + apply simplex_monotone. cbn. lia.
      + rewrite joined. apply simplex_monotone. cbn. lia.
    - rewrite joined. apply simplex_monotone. cbn. lia.
  Defined.

  Lemma ordinal_binary_extension_first :
    simplex_comp ordinal_binary_extension unary_chain_first_edge = f.
  Proof.
    apply simplex_map_ext. intros [[|x] bound]; [|assert (x = 0) by lia; subst x].
    - change (first f = simplex_at f (exist _ 0 bound)). unfold first.
      f_equal. apply simplex_vertex_ext. reflexivity.
    - change (last f = simplex_at f (exist _ 1 bound)). unfold last.
      f_equal. apply simplex_vertex_ext. reflexivity.
  Qed.

  Lemma ordinal_binary_extension_last :
    simplex_comp ordinal_binary_extension unary_chain_last_edge = g.
  Proof.
    apply simplex_map_ext. intros [[|x] bound]; [|assert (x = 0) by lia; subst x].
    - change (last f = simplex_at g (exist _ 0 bound)). rewrite joined.
      unfold first. f_equal. apply simplex_vertex_ext. reflexivity.
    - change (last g = simplex_at g (exist _ 1 bound)).
      unfold last. f_equal. apply simplex_vertex_ext. reflexivity.
  Qed.
End OrdinalExtension.

Local Lemma ordinal_binary_extension_unique n (u v : SimplexMap 2 n) :
  simplex_comp u unary_chain_first_edge = simplex_comp v unary_chain_first_edge ->
  simplex_comp u unary_chain_last_edge = simplex_comp v unary_chain_last_edge -> u = v.
Proof.
  intros same_first same_last. apply simplex_map_ext.
  intros [[|[|k]] bound].
  - replace (exist (fun j => j <= 2) 0 bound) with (first unary_chain_first_edge)
      by (apply simplex_vertex_ext; reflexivity).
    exact (f_equal first same_first).
  - replace (exist (fun j => j <= 2) 1 bound) with (last unary_chain_first_edge)
      by (apply simplex_vertex_ext; reflexivity).
    exact (f_equal last same_first).
  - assert (k = 0) by lia. subst k.
    replace (exist (fun j => j <= 2) 2 bound) with (last unary_chain_last_edge)
      by (apply simplex_vertex_ext; reflexivity).
    exact (f_equal last same_last).
Qed.

Section RepresentableExtension.
  Context {n : nat} (d : Hom unary_binary_spine (unary_chain n)).
  Local Abbreviation f := (read 1 (d ● unary_binary_spine_first)).
  Local Abbreviation g := (read 1 (d ● unary_binary_spine_last)).
  Local Lemma composable : last f = first g.
  Proof.
    pose proof (f_equal (fun u => d ● u) (pushout_overlap unary_binary_spine_pushout)) as same.
    rewrite !mapping_comp_assoc in same.
    change (((d ● unary_binary_spine_first) ● unary_chain_site_map unary_chain_last_vertex) =
      ((d ● unary_binary_spine_last) ● unary_chain_site_map unary_chain_first_vertex)) in same.
    rewrite <- (chain_vertex_write (d ● unary_binary_spine_first)),
      <- (chain_vertex_write (d ● unary_binary_spine_last)) in same.
    change (presheaf_map_comp (unary_chain_site_map f) (unary_chain_site_map unary_chain_last_vertex) =
      presheaf_map_comp (unary_chain_site_map g) (unary_chain_site_map unary_chain_first_vertex)) in same.
    rewrite <- !unary_chain_site_map_comp in same.
    apply (f_equal (read 0)) in same. rewrite !chain_vertex_read in same.
    exact (f_equal (fun u => simplex_at u simplex_zero) same).
  Qed.

  Definition representable_binary_spine_extension : Hom (unary_chain 2) (unary_chain n) :=
    unary_chain_site_map (ordinal_binary_extension f g composable).

  Theorem representable_binary_spine_extension_restricts :
    representable_binary_spine_extension ● unary_binary_spine_inclusion = d.
  Proof.
    apply (pushout_ext unary_binary_spine_pushout).
    - change ((representable_binary_spine_extension ● unary_binary_spine_inclusion) ● unary_binary_spine_first =
        d ● unary_binary_spine_first).
      rewrite <- mapping_comp_assoc, unary_binary_spine_inclusion_first.
      change (presheaf_map_comp representable_binary_spine_extension (unary_chain_site_map unary_chain_first_edge) =
        d ● unary_binary_spine_first).
      unfold representable_binary_spine_extension.
      now rewrite <- unary_chain_site_map_comp, ordinal_binary_extension_first, chain_vertex_write.
    - change ((representable_binary_spine_extension ● unary_binary_spine_inclusion) ● unary_binary_spine_last =
        d ● unary_binary_spine_last).
      rewrite <- mapping_comp_assoc, unary_binary_spine_inclusion_last.
      change (presheaf_map_comp representable_binary_spine_extension (unary_chain_site_map unary_chain_last_edge) =
        d ● unary_binary_spine_last).
      unfold representable_binary_spine_extension.
      now rewrite <- unary_chain_site_map_comp, ordinal_binary_extension_last, chain_vertex_write.
  Qed.
End RepresentableExtension.

Theorem representable_binary_spine_extension_unique n
  (u v : Hom (unary_chain 2) (unary_chain n)) :
  u ● unary_binary_spine_inclusion = v ● unary_binary_spine_inclusion -> u = v.
Proof.
  intros same.
  pose proof (f_equal (fun d => d ● unary_binary_spine_first) same) as same_first.
  pose proof (f_equal (fun d => d ● unary_binary_spine_last) same) as same_last.
  change ((u ● unary_binary_spine_inclusion) ● unary_binary_spine_first =
    (v ● unary_binary_spine_inclusion) ● unary_binary_spine_first) in same_first.
  change ((u ● unary_binary_spine_inclusion) ● unary_binary_spine_last =
    (v ● unary_binary_spine_inclusion) ● unary_binary_spine_last) in same_last.
  rewrite <- !mapping_comp_assoc, unary_binary_spine_inclusion_first in same_first.
  rewrite <- !mapping_comp_assoc, unary_binary_spine_inclusion_last in same_last.
  rewrite <- (chain_vertex_write u), <- (chain_vertex_write v).
  apply (f_equal unary_chain_site_map). apply ordinal_binary_extension_unique.
  - rewrite <- (chain_vertex_write u), <- (chain_vertex_write v) in same_first.
    change (presheaf_map_comp (unary_chain_site_map (read 2 u)) (unary_chain_site_map unary_chain_first_edge) =
      presheaf_map_comp (unary_chain_site_map (read 2 v)) (unary_chain_site_map unary_chain_first_edge)) in same_first.
    rewrite <- !unary_chain_site_map_comp in same_first.
    apply (f_equal (read 1)) in same_first. now rewrite !chain_vertex_read in same_first.
  - rewrite <- (chain_vertex_write u), <- (chain_vertex_write v) in same_last.
    change (presheaf_map_comp (unary_chain_site_map (read 2 u)) (unary_chain_site_map unary_chain_last_edge) =
      presheaf_map_comp (unary_chain_site_map (read 2 v)) (unary_chain_site_map unary_chain_last_edge)) in same_last.
    rewrite <- !unary_chain_site_map_comp in same_last.
    apply (f_equal (read 1)) in same_last. now rewrite !chain_vertex_read in same_last.
Qed.

Theorem unary_binary_spine_lifts_against_representable_maps {m n}
  (q : Hom (unary_chain m) (unary_chain n)) :
  @MappingRightLiftingOperation Model _ _ _ _ unary_binary_spine_inclusion q.
Proof.
  intros datum extension square.
  exists (representable_binary_spine_extension datum). split.
  - apply representable_binary_spine_extension_restricts.
  - apply representable_binary_spine_extension_unique.
    rewrite <- mapping_comp_assoc, representable_binary_spine_extension_restricts. exact square.
Defined.
