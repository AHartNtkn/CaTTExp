(* Unfolding of the template constructors used in relative placement. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import DiskProjectionSubstitution NamedHeadBounds OperationHeadBounds
  PlacesAmbientSyntax PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds SignatureHeadBounds
  UnfoldingBuilders UnfoldingHeadBounds UnfoldingHom UnfoldingSubstitution
  UnfoldingPlaceLookups WhiskHeadBounds.
Import ListNotations.

Section Terms.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation Fam' := (unfold_fam h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation H' := (unfold_hom h b).

Local Lemma fixed_term t : term_head_bound t <= h -> U t = t.
Proof. exact (Logic.proj1 (Logic.proj2 (unfold_head_bounded_syntax h b)) t). Qed.

Lemma unfold_core Z : 1 <= h -> U (core Z) = core (U Z).
Proof.
  intro primitives.
  pose proof (core_ambient_substitution (fun _ => Z) (var 0)) as symbolic.
  change (sub (fun _ => Z) (core (var 0)) = core Z) in symbolic.
  rewrite <- symbolic, unfold_sub_tm.
  rewrite (fixed_term (core (var 0))) by (apply bounded_core; [exact primitives|apply bounded_var]).
  now rewrite core_ambient_substitution.
Qed.

Lemma unfold_core_at vis Z : 1 <= h ->
  U (core_at vis Z) = core_at (unfold_entries h b vis) (U Z).
Proof. intro primitives. unfold core_at. now rewrite unfold_entry_width, unfold_wk, unfold_core. Qed.

Lemma unfold_comma_ob_sg flip g N X P n x :
  Sg' (comma_ob_sg flip g N X P n x) = comma_ob_sg flip g (U N) (U X) (U P) (U n) (U x).
Proof.
  unfold comma_ob_sg. destruct flip; apply unfold_sig; apply list_head_bound_iff;
    do 4 (constructor; [apply Nat.le_0_l|]); constructor.
Qed.

Lemma unfold_star_comma_sg flip N X F x M G r :
  Sg' (star_comma_sg flip N X F x M G r) =
    star_comma_sg flip (U N) (U X) (Fam' F) (option_map U x) (U M) (Fam' G) r.
Proof.
  unfold star_comma_sg. destruct flip, x; cbn [unfold_sg unfold_entry unfold_ty unfold_value map option_map].
  all: fold (unfold_tm h b) (unfold_fam h b).
  all: now rewrite ?unfold_thenm, !unfold_wk, !unfold_wk_fam.
Qed.

Local Fixpoint disk_level_type j : ty :=
  match j with
  | 0 => maps [] (var 0)
  | S j => cell To 0 (disk_level_type j) (var (2*j+1)) (var (2*j+2))
  end.

Local Lemma bounded_disk_level n j : type_head_bound (disk_level_type j) <= n.
Proof.
  induction j; cbn [disk_level_type].
  - apply Nat.le_0_l.
  - apply bounded_cell. repeat split; auto using bounded_var.
Qed.

Local Lemma bounded_placement_disk n k : term_head_bound (disk k) <= n.
Proof.
  change (signature_head_bound
    (sig First 0 (carrier :: flat_map (fun j => [op_ (disk_level_type j); op_ (disk_level_type j)]) (seq 0 k)
      ++ [op_ (disk_level_type k)]) []) <= n).
  apply signature_template_head_bound; [|apply Nat.le_0_l].
  apply list_head_bound_iff. constructor; [apply Nat.le_0_l|].
  apply Forall_app. split.
  - apply Forall_forall. intros e member. apply in_flat_map in member as [j [_ where_from]].
    cbn [In] in where_from. destruct where_from as [<-|[<-|[]]]; apply bounded_disk_level.
  - constructor; [apply bounded_disk_level|constructor].
Qed.

Lemma unfold_disk k : U (disk k) = disk k.
Proof. apply fixed_term, bounded_placement_disk. Qed.

Lemma unfold_with_disk flip X k :
  U (with_disk flip X k) = with_disk flip (U X) k.
Proof. destruct flip; cbn [with_disk]; now rewrite unfold_tensor, unfold_disk. Qed.

Lemma unfold_on_disk flip X k :
  Args (on_disk flip X k) = on_disk flip (U X) k.
Proof. destruct flip; cbn [on_disk unfold_args map]; now rewrite unfold_disk. Qed.

Local Lemma bounded_disk_list_proj n flip X k C q :
  1 <= n -> term_head_bound X <= n -> term_head_bound C <= n -> term_head_bound q <= n ->
  term_head_bound (list_proj flip X k C q) <= n.
Proof.
  intros primitives x_bound c_bound q_bound. unfold list_proj, postc.
  refine (Logic.proj2 (bounded_whisk n _ _ _ _ _ _)); [constructor| |].
  - repeat split; try assumption; constructor.
  - apply bounded_map_cel; [|exact x_bound|].
    + destruct flip; repeat constructor; auto using bounded_placement_disk.
    + destruct flip; unfold proj1 || unfold proj2;
        apply bounded_discard; auto using bounded_placement_disk.
Qed.

Lemma unfold_disk_list_proj flip X k C q : 1 <= h ->
  U (list_proj flip X k C q) = list_proj flip (U X) k (U C) (U q).
Proof.
  intro primitives.
  pose proof (list_proj_substitution (at_ [X; C; q]) flip (var 0) k (var 1) (var 2)) as symbolic.
  change (sub (at_ [X; C; q]) (list_proj flip (var 0) k (var 1) (var 2)) = list_proj flip X k C q) in symbolic.
  rewrite <- symbolic, unfold_sub_tm.
  rewrite (fixed_term (list_proj flip (var 0) k (var 1) (var 2))) by (apply bounded_disk_list_proj; auto using bounded_var).
  rewrite list_proj_substitution. reflexivity.
Qed.

Local Lemma unfold_tensor_signature X Y :
  Sg' (tensor_sg X Y) = tensor_sg (U X) (U Y).
Proof. apply unfold_sig, Nat.le_0_l. Qed.

Lemma unfold_disk_proj flip X k C q : 1 <= h ->
  U (disk_proj flip X k C q) = disk_proj flip (U X) k (U C) (U q).
Proof.
  intro primitives. destruct flip; cbn [disk_proj unfold_tm map];
    now rewrite unfold_disk_list_proj, unfold_tensor_signature, unfold_disk by exact primitives.
Qed.

Lemma unfold_based H w q o :
  U (based H w q o) = based (H' H) (U w) (U q) (U o).
Proof.
  unfold based. rewrite unfold_gencoh.
  rewrite unfold_generic_shape, unfold_generic_context_shape, unfold_shape_size.
  rewrite <- unfold_shape_args.
  unfold unfold_args, unfold_ctx. rewrite !map_app. cbn [map unfold_ty unfold_tm].
  fold (unfold_ctx h b) (unfold_ty h b) (unfold_tm h b).
  rewrite unfold_generic_context_fixed, !unfold_ty_of, !unfold_generic_fixed, unfold_eqT.
  rewrite unfold_inputs. unfold unfold_args. rewrite length_map.
  assert (fixed_base : T (base_ty (base_of (generic 0 H))) = base_ty (base_of (generic 0 H))).
  {
    pose proof (f_equal (fun G => base_ty (base_of G)) (unfold_generic_fixed h b 0 H)) as fixed_base.
    now destruct (generic 0 H) as [[[Xs Z]|] g faces].
  }
  now rewrite fixed_base.
Qed.
End Terms.
