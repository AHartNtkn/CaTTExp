(* Functoriality of endpoint pushouts under commuting squares of
   simplicial sets. This is the restriction operation used to take
   endpoint pushouts of simplicial presheaves objectwise. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn SimplicialSets SimplicialProducts
  SimplicialEndpointPushouts.

Local Infix "∘" := simplicial_comp (at level 40, left associativity).

Local Lemma assoc {A B C D} (f : SimplicialMap C D) (g : SimplicialMap B C) (h : SimplicialMap A B) :
  f ∘ (g ∘ h) = (f ∘ g) ∘ h.
Proof. exact (@mapping_comp_assoc simplicial_category A B C D f g h). Qed.

Section Square.
  Context {A R B T : SimplicialSet} (i : SimplicialMap A R) (j : SimplicialMap B T)
    (a : SimplicialMap A B) (b : SimplicialMap R T) (square : b ∘ i = j ∘ a).
  Local Abbreviation prescribed := (simplicial_endpoint_prescribed j ∘ simplicial_interval_map a).
  Local Abbreviation side := (fun e => simplicial_endpoint_side j e ∘ b).

  Local Lemma agrees e : side e ∘ i = prescribed ∘ simplicial_interval_end_map A e.
  Proof.
    rewrite <- !assoc, square, assoc, simplicial_endpoint_overlap, <- !assoc.
    now rewrite simplicial_interval_end_natural.
  Qed.

  Definition simplicial_endpoint_square_map :
    SimplicialMap (simplicial_endpoint_pushout_object i) (simplicial_endpoint_pushout_object j) :=
    simplicial_endpoint_assemble i prescribed side agrees.

  Lemma simplicial_endpoint_square_prescribed :
    simplicial_endpoint_square_map ∘ simplicial_endpoint_prescribed i = prescribed.
  Proof. apply simplicial_endpoint_assemble_prescribed. Qed.

  Lemma simplicial_endpoint_square_side e :
    simplicial_endpoint_square_map ∘ simplicial_endpoint_side i e = side e.
  Proof. apply simplicial_endpoint_assemble_side. Qed.
End Square.

Lemma simplicial_interval_map_id A :
  simplicial_interval_map (simplicial_id A) = simplicial_id (simplicial_interval_object A).
Proof. apply simplicial_map_ext. intros n [x a]. reflexivity. Qed.

Lemma simplicial_interval_map_comp {A B D} (f : SimplicialMap B D) (g : SimplicialMap A B) :
  simplicial_interval_map (f ∘ g) = simplicial_interval_map f ∘ simplicial_interval_map g.
Proof. apply simplicial_map_ext. reflexivity. Qed.

Lemma simplicial_endpoint_square_id {A R} (i : SimplicialMap A R)
  (square : simplicial_id R ∘ i = i ∘ simplicial_id A) :
  simplicial_endpoint_square_map i i (simplicial_id A) (simplicial_id R) square =
  simplicial_id (simplicial_endpoint_pushout_object i).
Proof.
  apply (simplicial_endpoint_ext i).
  - rewrite simplicial_endpoint_square_prescribed, simplicial_interval_map_id.
    apply simplicial_map_ext. reflexivity.
  - intros e. rewrite simplicial_endpoint_square_side.
    apply simplicial_map_ext. reflexivity.
Qed.

Lemma simplicial_endpoint_square_comp {A R B T D E}
  (i : SimplicialMap A R) (j : SimplicialMap B T) (k : SimplicialMap D E)
  (a : SimplicialMap A B) (b : SimplicialMap R T)
  (c : SimplicialMap B D) (d : SimplicialMap T E)
  (square₁ : b ∘ i = j ∘ a) (square₂ : d ∘ j = k ∘ c)
  (composite : (d ∘ b) ∘ i = k ∘ (c ∘ a)) :
  simplicial_endpoint_square_map i k (c ∘ a) (d ∘ b) composite =
  simplicial_endpoint_square_map j k c d square₂ ∘ simplicial_endpoint_square_map i j a b square₁.
Proof.
  apply (simplicial_endpoint_ext i).
  - rewrite <- assoc, !simplicial_endpoint_square_prescribed, assoc, simplicial_endpoint_square_prescribed.
    now rewrite <- assoc, <- simplicial_interval_map_comp.
  - intros e. rewrite <- (assoc (simplicial_endpoint_square_map j k c d square₂)
      (simplicial_endpoint_square_map i j a b square₁) (simplicial_endpoint_side i e)).
    rewrite !simplicial_endpoint_square_side.
    rewrite (assoc (simplicial_endpoint_square_map j k c d square₂) (simplicial_endpoint_side j e) b).
    rewrite simplicial_endpoint_square_side. apply assoc.
Qed.
