(* Unfolding definitions carries the kernel's structure rows (Core/StructuresGrpd.v)
   to the rows of the unfolded index: the premise [structures] of [kernel_natural]
   (Core/Kernel.v), S128. This file: at an index that displays no data (a frame of (nat) or (unit) is none), where the
   rows are those of Core/Structures.v and [st_natural] applies. The index with
   data, d_ctx E₀ [] (d_ctx D [] rest), is not covered yet. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Maps Core.Definitions Core.Contract Core.ContractNatural Core.Structures Core.CarrierData Core.StructuresGrpd Core.StructuresNatural Core.Kernel.
Import ListNotations.

Section Natural.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation H := (head N).
Local Abbreviation KT := (kernel eq_name eq_sound).

Definition shows_data (ix : Data H) : bool := match ix with d_ctx _ [] (d_ctx _ [] (d_sub _ _)) => false | d_ctx _ [] (d_ctx _ [] _) => true | _ => false end.
Lemma map_with_data (m : @table_map H H) ix : shows_data (map_data m ix) = shows_data ix.
Proof. destruct ix as [|E ls d| | |]; try reflexivity. destruct ls; [|reflexivity]. destruct d as [|G l d'| | |]; try reflexivity. destruct l; [|reflexivity]. now destruct d'. Qed.
Lemma grpd_plain b ix : shows_data ix = false -> grpd_rows structure rule (same_head eq_name) b ix = st_rows structure rule (same_head eq_name) b ix.
Proof. intros h. unfold grpd_rows. destruct ix as [|E ls d| | |]; try reflexivity. destruct ls; [|reflexivity]. destruct d as [|G l d'| | |]; try reflexivity. destruct l; [|reflexivity]. destruct d'; try discriminate h. reflexivity. Qed.
Lemma st_with_data b ix : shows_data ix = true -> st_rows (K := H) structure rule (same_head eq_name) b ix = None.
Proof.
  intros h. destruct ix as [|E ls d| | |]; try discriminate. destruct ls; [|discriminate]. destruct d as [| G ls' d'| | |]; try discriminate.
  destruct ls'; [|discriminate]. unfold st_rows. destruct d'; try discriminate h; destruct (s_kind b); try reflexivity.
  all: cbn; repeat match goal with |- context [match ?x with _ => _ end] => destruct x; try reflexivity end.
Qed.
Lemma whiskL_kcheck dir w x h y f g al : settle_check rule (same_head eq_name) (in_patterns (N := N)) (accept eq_name) (whiskL rule dir w x h y f g al) = true.
Proof. destruct dir; vm_compute; reflexivity. Qed.
Lemma whiskL3_kcheck d1 d2 w x h y f g al al' G : settle_check rule (same_head eq_name) (in_patterns (N := N)) (accept eq_name) (whiskL3 rule d1 d2 w x h y f g al al' G) = true.
Proof. destruct d1, d2; vm_compute; reflexivity. Qed.

Theorem structure_natural_plain b : forall defs, separate KT defs -> forall ix r, shows_data ix = false ->
  kernel_rows eq_name (structure b) ix = Some r -> ok_all H (with_definitions KT defs) (given r) ->
  kernel_rows eq_name (structure b) (map_data (unfold KT defs) ix) = Some (map_row (unfold KT defs) r).
Proof.
  intros defs apart ix r plain found all. cbn [kernel_rows] in *. rewrite grpd_plain in * by (try rewrite map_with_data; exact plain).
  assert (cell_image : forall c ix0 ix' r', coh_rows_with rule (same_head eq_name) in_patterns (accept eq_name) c ix' = Some r' ->
    tm_image (unfold KT defs) (rule c) ix0 ix' = Some (len (arity r'), former (rule c) ix' (ids (len (arity r'))))).
  { intros c' ix0 ix' r' here. exact (separate_itself KT defs (rule c') ix0 ix' r' apart here). }
  pose proof (settled_by rule (same_head eq_name) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) in_patterns (accept eq_name)
    (unfold KT defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) cell_image) as settle.
  apply (st_natural structure rule (same_head eq_name) (same_head_refl eq_name eq_refl_) (same_head_sound eq_name eq_sound) in_patterns (accept eq_name) (unfold KT defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) cell_image).
  - intros. apply settle, whiskL_kcheck.
  - intros. apply settle, whiskL3_kcheck.
  - intros b' ix0 ix' r' here. destruct (shows_data ix') eqn:wd; [now rewrite st_with_data in here|].
    apply (separate_itself KT defs (structure b') ix0 ix' r' apart). cbn [term_rows kernel kernel_rows]. now rewrite grpd_plain.
  - exact found.
  - intros D inD. exact (premise_in _ _ D all (or_intror inD)).
Qed.
End Natural.
