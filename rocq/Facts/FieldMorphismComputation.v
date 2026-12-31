(* Compute the identity point of a field using the signature prefixes
   recorded by its sources. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Structures.
Import ListNotations.

Local Lemma skipn_fold_cons {A B} (f : list B -> A -> B) ys xs :
  skipn (length ys) (fold_left (fun acc y => f acc y :: acc) ys xs) = xs.
Proof.
  revert xs. induction ys as [|y ys IH]; intro xs; [reflexivity|].
  cbn [fold_left length]. rewrite <- (Nat.add_1_l (length ys)), <- skipn_skipn, IH.
  reflexivity.
Qed.

Local Lemma skipn_one_mor_entry d es e σ :
  skipn (mor_size e) (one_mor d (e :: es) σ) =
    one_mor d es (skipn (entry_size e) σ).
Proof.
  cbn [one_mor]. rewrite <- (length_seq (mor_size e) 0) at 1.
  apply skipn_fold_cons.
Qed.

Local Lemma skipn_one_mor_entries d es σ n :
  skipn (total mor_size (firstn n es)) (one_mor d es σ) =
    one_mor d (skipn n es) (skipn (total entry_size (firstn n es)) σ).
Proof.
  revert es σ. induction n as [|n IH]; intros [|e es] σ; try reflexivity.
  cbn [firstn skipn total].
  rewrite (Nat.add_comm (mor_size e)), (Nat.add_comm (entry_size e)).
  rewrite <- !skipn_skipn, skipn_one_mor_entry. apply IH.
Qed.

Local Definition field_source_map d es σ
    (identity_prefix : nat -> list tm) (s : tm * option nat) :=
  let '(t, r) := s in
  match r with
  | None => None
  | Some m =>
      let drop := length es - m in
      let a := total entry_size (firstn drop es) in
      Some (object_source_map d (skipn drop es) (skipn a σ) (skipn a σ)
        (identity_prefix drop) (unwk a t))
  end.

Local Definition largest_recorded_prefix (ss : list (tm * option nat)) :=
  fold_right (fun s width => match snd s with Some m => Nat.max m width | None => width end) 0 ss.

Local Lemma recorded_prefix_le ss t m :
  In (t, Some m) ss -> m <= largest_recorded_prefix ss.
Proof.
  induction ss as [|[u [n|]] ss IH]; cbn [In largest_recorded_prefix fold_right snd];
    intros listed; try contradiction.
  - destruct listed as [head|tail].
    + injection head as <- <-. apply Nat.le_max_l.
    + exact (Nat.le_trans _ _ _ (IH tail) (Nat.le_max_r _ _)).
  - destruct listed as [impossible|tail]; [discriminate|now apply IH].
Qed.

Local Lemma firstn_morphism_width_mono es i j :
  i <= j -> total mor_size (firstn i es) <= total mor_size (firstn j es).
Proof.
  revert i j. induction es as [|e es IH]; intros [|i] [|j] le; cbn; try lia.
  apply Nat.add_le_mono_l, IH. lia.
Qed.

Local Definition field_prefix_identities d es σ ss : nat -> list tm :=
  match largest_recorded_prefix ss with
  | 0 => fun _ => []
  | S width =>
      let drop := length es - S width in
      let unused := firstn drop es in
      let removed := total mor_size unused in
      let prefix := one_mor d (skipn drop es) (skipn (total entry_size unused) σ) in
      fun n => skipn (total mor_size (firstn n es) - removed) prefix
  end.

Local Lemma field_prefix_identities_eq d es σ ss t m :
  In (t, Some m) ss ->
  field_prefix_identities d es σ ss (length es - m) =
    skipn (total mor_size (firstn (length es - m) es)) (one_mor d es σ).
Proof.
  intro listed. pose proof (recorded_prefix_le ss t m listed) as bound.
  unfold field_prefix_identities.
  destruct (largest_recorded_prefix ss) as [|width].
  - assert (m = 0) as -> by lia. rewrite Nat.sub_0_r, skipn_one_mor_entries, skipn_all.
    reflexivity.
  - set (drop := length es - S width).
    set (source_drop := length es - m).
    rewrite <- (skipn_one_mor_entries d es σ drop), skipn_skipn.
    assert (total mor_size (firstn drop es) <= total mor_size (firstn source_drop es)).
    { apply firstn_morphism_width_mono. unfold drop, source_drop. lia. }
    f_equal. lia.
Qed.

Local Lemma field_along_independent d es A r σ τ h ones x :
  along self_pull d es (Atom A (with_records (inputs (view A)) r)) σ τ h [] x =
    along self_pull d es (Atom A (with_records (inputs (view A)) r)) σ τ h ones x.
Proof.
  unfold along, with_records. cbn [sources]. rewrite !map_map.
  f_equal.
Qed.

Local Lemma field_gen_C_independent d es A r σ ones :
  gen_C self_pull d es (Atom A (with_records (inputs (view A)) r)) σ [] =
    gen_C self_pull d es (Atom A (with_records (inputs (view A)) r)) σ ones.
Proof.
  unfold gen_C, along, wk_atom, with_records. cbn [sources atom_ty]. rewrite !map_map.
  f_equal.
Qed.

Local Definition field_point d es A r σ x :=
  let ss := combine (inputs (view A)) r in
  let identity_prefix := field_prefix_identities d es σ ss in
  let plugs := map (field_source_map d es σ identity_prefix) ss in
  term (whisk plugs None (Cel (view (sub_ty (at_ σ) A)) x)).

Local Lemma field_point_eq d es A r σ x :
  field_point d es A r σ x =
    point_of self_pull d es (Atom A (with_records (inputs (view A)) r))
      σ (one_mor d es σ) x.
Proof.
  unfold field_point, point_of, along, with_records. cbn [atom_ty sources].
  rewrite map_map. f_equal. f_equal. apply map_ext_in.
  intros [t [m|]] listed; [|reflexivity].
  cbn [field_source_map fst snd].
  now rewrite (field_prefix_identities_eq d es σ _ t m listed).
Qed.

Local Definition field_component d es A r σ τ h x y :=
  let atom := Atom A (with_records (inputs (view A)) r) in
  let R := along self_pull d es atom σ τ h [] y in
  let carried := con (ordinary_motive (eMor (Sg d es) σ))
    (gen_C self_pull d es atom σ []) (field_point d es A r σ x) (h ++ τ) in
  eqT (ty_of (hom_of R)) carried (term R).

Local Lemma field_component_eq d es A r σ τ h x y :
  field_component d es A r σ τ h x y =
    comp_at self_pull d es (Atom A (with_records (inputs (view A)) r))
      σ τ h (one_mor d es σ) x y.
Proof.
  unfold field_component, comp_at, carried. cbn zeta.
  rewrite (field_along_independent d es A r σ τ h (one_mor d es σ) y).
  rewrite (field_gen_C_independent d es A r σ (one_mor d es σ)), field_point_eq.
  reflexivity.
Qed.

Fixpoint compute_morphism_component_type d es i σ τ h : ty :=
  match es with
  | [] => star
  | e :: rest =>
      let m := total mor_size rest in
      if m <=? i then
        let j := i - m in
        match e, j with
        | field A r, 0 =>
            field_component d rest A r (tl σ) (tl τ) h (hd (var 0) σ) (hd (var 0) τ)
        | carrier, _ | el _ _, _ => comp_ty d rest e j σ τ h []
        | _, _ => comp_ty d rest e j σ τ h
            (skipn (mor_size e - j) (one_mor d es σ))
        end
      else compute_morphism_component_type d rest i
        (skipn (entry_size e) σ) (skipn (entry_size e) τ) h
  end.

Lemma compute_morphism_component_type_eq d es i σ τ h :
  compute_morphism_component_type d es i σ τ h = mor_ty d es i σ τ h (one_mor d es σ).
Proof.
  revert σ τ. induction es as [|e rest IH]; intros σ τ; [reflexivity|].
  cbn [compute_morphism_component_type mor_ty]. destruct (total mor_size rest <=? i).
  - destruct e; try reflexivity.
    destruct (i - total mor_size rest); [|reflexivity].
    rewrite field_component_eq. cbn [comp_ty cut part_ty part_sources entry_size mor_size].
    now destruct σ, τ.
  - rewrite skipn_one_mor_entry. apply IH.
Qed.
