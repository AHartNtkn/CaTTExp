(** * τ_r is derived for CF-1's restriction (1-categorical shadow)

    Port of [src/CaTTExp/Descent/HalfAdjointCF1.agda] (spec §9.2, CF-1;
    ledger S59 (E); argued in
    [notes/reviews/comparison-triangles-check-2026-12-22.md] §4).

    Over the point base [X = ⊤], the marked comma [(p ↓ ⊤)^♮] is [E], the
    marked cotensor [[D¹, E]^♮] is the arrow category [Arr(E)], and
    [r^♮ = dom]. CF-1's data with ONE triangle, on source components
    (all that [r^♮] sees):
    - [L0], [L1a]: a functor [ℓ : E → Arr(E)] on source components;
    - [η e : e → src (L0 e)], invertible;
    - [εa g : src (L0 (src g)) → src g], natural in squares;
    - [τℓ]: [εa (L0 e) ∘ L1a (η e) = 1].

    Proved: [eps_at_l], [eps_at_any] (connection square [(1, g)]),
    [eps_at_id], [r_eps_iso], [u_iso], [eps_id_inv] and [tau_r]:
    [εa g ∘ η (src g) = 1]. [HalfAdjointGeneral.v] shows that without the
    connection squares (a general [r]) [τ_r] can fail. Unlike the Agda,
    [eps_at_id] is proved from [eps_id_inv] (ε at [1_e] is [η_e⁻¹]); the
    Agda's ε-at-id-ℓ is its instance at [src (L0 e)], and iso-id is not
    restated.

    Scope (not hidden): a 1-categorical shadow over [X = ⊤], strict
    equalities of components; the general base, higher levels of CF-hom
    and contractibility of half-adjoint data are argued on paper. *)

Record Cat := {
  Ob : Type;
  Hom : Ob -> Ob -> Type;
  id : forall {x}, Hom x x;
  comp : forall {x y z}, Hom y z -> Hom x y -> Hom x z;
  idl : forall {x y} (f : Hom x y), comp id f = f;
  idr : forall {x y} (f : Hom x y), comp f id = f;
  assoc : forall {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
      comp (comp h g) f = comp h (comp g f)
}.

Arguments id {c x}. Arguments comp {c x y z}.
Arguments idl {c x y}. Arguments idr {c x y}. Arguments assoc {c w x y z}.

Section CF1.
Variable C : Cat.

Local Notation "g ∘ f" := (comp (c := C) g f) (at level 40, left associativity).

Definition IsIso {x y : Ob C} (f : Hom C x y) : Type :=
  { g : Hom C y x & ((g ∘ f = id) * (f ∘ g = id))%type }.

Lemma iso_comp {x y z} {g : Hom C y z} {f : Hom C x y} :
  IsIso g -> IsIso f -> IsIso (g ∘ f).
Proof.
  intros [g' [gl gr]] [f' [fl fr]]. exists (f' ∘ g'). split.
  - rewrite assoc, <- (assoc g' g f), gl, idl. exact fl.
  - rewrite assoc, <- (assoc f f' g'), fr, idl. exact gr.
Defined.

Lemma iso_eq {x y} {f f' : Hom C x y} : f = f' -> IsIso f -> IsIso f'.
Proof. intros <-; exact (fun i => i). Defined.

Definition inv_iso {x y} {f : Hom C x y} (i : IsIso f) : IsIso (projT1 i) :=
  existT _ f (snd (projT2 i), fst (projT2 i)).

(** Arrows and squares: the 1- and 2-cells of the marked cotensor. *)
Record Arr := arr { src : Ob C; tgt : Ob C; map : Hom C src tgt }.

Definition idArr (e : Ob C) : Arr := arr e e id.

Record Sq (g h : Arr) := {
  sa : Hom C (src g) (src h);
  sb : Hom C (tgt g) (tgt h);
  comm : sb ∘ map g = map h ∘ sa
}.
Arguments sa {g h}. Arguments sb {g h}.

(** Connection square [(1, g) : 1_{src g} → g]. *)
Definition conn (g : Arr) : Sq (idArr (src g)) g.
Proof. refine (Build_Sq (idArr (src g)) g id (map g) _). simpl. now rewrite idr. Defined.

(** Square [(f, f) : 1_x → 1_y]. *)
Definition idSq {x y} (f : Hom C x y) : Sq (idArr x) (idArr y).
Proof. refine (Build_Sq (idArr x) (idArr y) f f _). simpl. now rewrite idr, idl. Defined.

Record HalfAdj := {
  L0 : Ob C -> Arr;
  L1a : forall {x y}, Hom C x y -> Hom C (src (L0 x)) (src (L0 y));
  L1_id : forall {x}, L1a (@id C x) = id;
  L1_comp : forall {x y z} (g : Hom C y z) (f : Hom C x y), L1a (g ∘ f) = L1a g ∘ L1a f;
  eta : forall e, Hom C e (src (L0 e));
  eta_iso : forall e, IsIso (eta e);
  epsa : forall (g : Arr), Hom C (src (L0 (src g))) (src g);
  eps_nat : forall {g h} (s : Sq g h), sa s ∘ epsa g = epsa h ∘ L1a (sa s);
  tau_l : forall e, epsa (L0 e) ∘ L1a (eta e) = id
}.

Section Derive.
Variable H : HalfAdj.
Local Abbreviation L1 := (L1a H).
Local Abbreviation η := (eta H).
Local Abbreviation ε := (epsa H).

Lemma L1_iso {x y} {f : Hom C x y} : IsIso f -> IsIso (L1 f).
Proof.
  intros [g [gl gr]]. exists (L1 g). split.
  - now rewrite <- L1_comp, gl, L1_id.
  - now rewrite <- L1_comp, gr, L1_id.
Defined.

(** ε at ℓ e is the inverse of ℓ(η_e). *)
Lemma eps_at_l_eq e : ε (L0 H e) = L1 (projT1 (eta_iso H e)).
Proof.
  set (m := L1 (projT1 (eta_iso H e))).
  assert (mr : L1 (η e) ∘ m = id).
  { unfold m. rewrite <- L1_comp, (snd (projT2 (eta_iso H e))). apply L1_id. }
  rewrite <- (idr (ε (L0 H e))), <- mr, <- assoc, tau_l, idl. reflexivity.
Qed.

Lemma eps_at_l e : IsIso (ε (L0 H e)).
Proof.
  apply (iso_eq (eq_sym (eps_at_l_eq e))).
  exists (L1 (η e)). split.
  - rewrite <- L1_comp, (snd (projT2 (eta_iso H e))). apply L1_id.
  - rewrite <- L1_comp, (fst (projT2 (eta_iso H e))). apply L1_id.
Defined.

(** For any [g], [ε g = ε (1_{src g})], by the connection square [(1, g)]. *)
Lemma eps_at_any g : ε g = ε (idArr (src g)).
Proof.
  pose proof (eps_nat H (conn g)) as n. cbn [sa conn] in n.
  rewrite idl, L1_id, idr in n. exact (eq_sym n).
Qed.

Lemma eps_id_inv e : ε (idArr e) = projT1 (eta_iso H e).
Proof.
  set (ηi := projT1 (eta_iso H e)).
  assert (lem : ε (idArr (src (L0 H e))) ∘ L1 (η e) = id).
  { rewrite <- eps_at_any. apply tau_l. }
  assert (nat2 : η e ∘ ε (idArr e) = id).
  { pose proof (eps_nat H (idSq (η e))) as n. cbn [sa idSq] in n. exact (eq_trans n lem). }
  refine (eq_trans (eq_sym (idl _)) _).
  refine (eq_trans (f_equal (fun k => k ∘ ε (idArr e)) (eq_sym (fst (projT2 (eta_iso H e))))) _).
  refine (eq_trans (assoc _ _ _) _).
  refine (eq_trans (f_equal (comp ηi) nat2) _).
  apply idr.
Qed.

Lemma eps_at_id e : IsIso (ε (idArr e)).
Proof. apply (iso_eq (eq_sym (eps_id_inv e))). exact (inv_iso (eta_iso H e)). Defined.

(** [r^♮ ε] is invertible at every arrow. *)
Lemma r_eps_iso g : IsIso (ε g).
Proof. apply (iso_eq (eq_sym (eps_at_any g))). apply eps_at_id. Defined.

Lemma u_iso g : IsIso (ε g ∘ η (src g)).
Proof. apply iso_comp; [apply r_eps_iso | apply eta_iso]. Defined.

(** The second triangle, strictly. *)
Theorem tau_r g : ε g ∘ η (src g) = id.
Proof. rewrite eps_at_any, eps_id_inv. exact (fst (projT2 (eta_iso H (src g)))). Qed.

End Derive.
End CF1.
