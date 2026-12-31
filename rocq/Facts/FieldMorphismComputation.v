(* Compute the identity point of a field using the signature prefixes
   recorded by its sources. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import SourceMap.
Import ListNotations.

Lemma skipn_fold_cons {A B} (f : list B -> A -> B) ys xs :
  skipn (length ys) (fold_left (fun acc y => f acc y :: acc) ys xs) = xs.
Proof.
  revert xs. induction ys as [|y ys IH]; intro xs; [reflexivity|].
  cbn [fold_left length]. rewrite <- (Nat.add_1_l (length ys)), <- skipn_skipn, IH.
  reflexivity.
Qed.

Lemma skipn_one_mor_entry d es e σ :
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

Local Lemma total_morphism_reverse es :
  total mor_size (rev es) = total mor_size es.
Proof.
  assert (append : forall before after,
    total mor_size (before ++ after) = total mor_size before + total mor_size after).
  { induction before as [|e before IH]; intros after; cbn [app total]; [reflexivity|]. rewrite IH. lia. }
  induction es as [|e es IH]; cbn [rev total]; [reflexivity|].
  rewrite append, IH. cbn [total]. lia.
Qed.

Local Lemma skip_identity_prefix d before after σ :
  skipn (total mor_size before) (one_mor d (before ++ after) σ) =
  one_mor d after (skipn (total entry_size before) σ).
Proof.
  revert σ. induction before as [|e before IH]; intros σ; [reflexivity|].
  cbn [app total].
  rewrite (Nat.add_comm (mor_size e)), (Nat.add_comm (entry_size e)).
  rewrite <- !skipn_skipn, skipn_one_mor_entry. apply IH.
Qed.

Local Lemma source_identity d es σ i j :
  comp_index es i = Some j ->
  nth j (one_mor d es σ) (var 0) = id_ob (nth i σ (var 0)).
Proof.
  unfold comp_index, locate.
  destruct (locate_ [] es i) as [(((later, entry), earlier), part)|] eqn:found;
    [|discriminate].
  destruct (locate_decomposition _ _ _ _ _ _ _ found) as (layout & inside & offset).
  cbn [rev app total Nat.add] in layout, offset. rewrite <- layout.
  destruct entry; try discriminate.
  - cbn [entry_size] in inside. assert (part = 0) as -> by lia.
    rewrite Nat.add_0_r in offset. intros [= <-].
    rewrite <- (total_morphism_reverse later). rewrite <- (reversed_entry_width later) in offset.
    rewrite <- (Nat.add_0_r (total mor_size (rev later))) at 1.
    rewrite <- nth_skipn, skip_identity_prefix.
    rewrite <- offset, <- (Nat.add_0_r (total entry_size (rev later))), <- nth_skipn.
    now rewrite Nat.add_0_r.
  - destruct (S part =? fib_size) eqn:selected; [|discriminate].
    apply Nat.eqb_eq in selected. replace part with (fib_size - 1) in offset by lia.
    intros [= <-]. rewrite <- (total_morphism_reverse later). rewrite <- (reversed_entry_width later) in offset.
    rewrite <- nth_skipn, skip_identity_prefix, <- offset, <- nth_skipn.
    destruct earlier; reflexivity.
Qed.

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

CoInductive suspended_field_identities :=
| suspended_identity_prefix (read : nat -> list tm).

Local CoFixpoint delay_field_identities (make : unit -> nat -> list tm) : suspended_field_identities :=
  suspended_identity_prefix (make tt).

Local Definition field_identity_at identities drop :=
  match identities with suspended_identity_prefix read => read drop end.

Local Definition field_source_map d es σ identities (s : tm * option nat) :=
  let '(t, r) := s in
  match r with
  | None => None
  | Some m =>
      let drop := length es - m in
      let width := total entry_size (firstn drop es) in
      let prefix := skipn drop es in
      let args := skipn width σ in
      let source := unwk width t in
      let unindexed _ := object_source_map d prefix args args (field_identity_at identities drop) source in
      Some (match source with
            | var i => match comp_index prefix i with
                       | Some _ => ([sub (at_ args) source], id_ob (nth i args (var 0)))
                       | None => unindexed tt
                       end
            | _ => unindexed tt
            end)
  end.

Local Lemma field_source_map_exact d es σ ss t r :
  In (t, r) ss ->
  field_source_map d es σ (delay_field_identities (fun _ => field_prefix_identities d es σ ss)) (t, r) =
  source_map self_pull d es σ σ (one_mor d es σ) (one_mor d es σ) (of_ty t r).
Proof.
  intros listed. destruct r as [m|]; [|reflexivity].
  cbn [field_source_map source_map].
  set (drop := length es - m). set (prefix := skipn drop es).
  set (width := total entry_size (firstn drop es)).
  rewrite skipn_one_mor_entries. fold width prefix.
  assert (identities :
    field_identity_at (delay_field_identities (fun _ => field_prefix_identities d es σ ss)) drop =
    one_mor d prefix (skipn width σ)).
  { unfold drop, prefix, width. cbn [field_identity_at delay_field_identities].
    now rewrite (field_prefix_identities_eq d es σ ss t m listed), skipn_one_mor_entries. }
  destruct (unwk width t) as [i| | | | | | | | |];
    unfold object_source_map; cbn [source_comp_index]; try now rewrite identities.
  destruct (comp_index prefix i) as [j|] eqn:selected.
  - now rewrite (source_identity _ _ _ _ _ selected).
  - now rewrite identities.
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
  let identities := delay_field_identities (fun _ => field_prefix_identities d es σ ss) in
  let plugs := map (field_source_map d es σ identities) ss in
  term (whisk plugs None (Cel (view (sub_ty (at_ σ) A)) x)).

Local Lemma field_point_eq d es A r σ x :
  field_point d es A r σ x =
    point_of self_pull d es (Atom A (with_records (inputs (view A)) r))
      σ (one_mor d es σ) x.
Proof.
  unfold field_point, point_of, along, with_records. cbn [atom_ty sources].
  rewrite map_map. f_equal. f_equal. apply map_ext_in.
  intros [t recorded] listed. now apply field_source_map_exact.
Qed.

Definition field_component d es A r σ τ h x y C :=
  let atom := Atom A (with_records (inputs (view A)) r) in
  let R := along self_pull d es atom σ τ h [] y in
  let carried := con (ordinary_motive (eMor (Sg d es) σ))
    C (field_point d es A r σ x) (h ++ τ) in
  eqT (ty_of (hom_of R)) carried (term R).

Lemma field_component_eq d es A r σ τ h x y C :
  C = gen_C self_pull d es (Atom A (with_records (inputs (view A)) r)) σ [] ->
  field_component d es A r σ τ h x y C =
    comp_at self_pull d es (Atom A (with_records (inputs (view A)) r))
      σ τ h (one_mor d es σ) x y.
Proof.
  intros ->. unfold field_component, comp_at, carried. cbn zeta.
  rewrite (field_along_independent d es A r σ τ h (one_mor d es σ) y).
  rewrite (field_gen_C_independent d es A r σ (one_mor d es σ)), field_point_eq.
  reflexivity.
Qed.
