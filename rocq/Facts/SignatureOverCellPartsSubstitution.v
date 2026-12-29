(* Substitution in both displayed types of a cell over El, and in the cut. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import SignatureContextSubstitution SignatureOverValuePartsSubstitution
  CellTransportSubstitution StructurePairSubstitution PlacesAmbientFamilies PlacesAmbientSyntax
  ConeSubstitution NamedTermSubstitution StructureSourceSubstitution.

Lemma cell_transport_substitution f es A rs o k g B t u v s G :
  declared es = (A, rs, o) ->
  A = cell k g B t u ->
  el_of es (target_of B) = Some (Fam v s G) ->
  cell_transport (substitute_entries f es) =
  sub_pair (up_sub (total entry_size es) f) (cell_transport es).
Proof.
  intros declaration -> family.
  assert (target : el_of es (target_of (cell k g B t u)) = Some (Fam v s G)) by exact family.
  destruct (protected_el_substitution f _ _ _ target) as [_ unchanged].
  set (local := up_sub (total entry_size es) f) in *.
  unfold cell_transport. rewrite declared_substituted_entries, declaration.
  unfold target_fam. rewrite target_el_of_substituted_entries. fold local.
  rewrite target, view_substitution, subst_hom_dim.
  assert (inside : o < total entry_size es) by (eapply declared_index_inside; [exact declaration|discriminate]).
  replace (var o) with (sub local (var o)) at 1 by now apply up_sub_keeps.
  pose proof (el_of_fibration_width _ _ _ target (var 0)) as width.
  inversion width as [|? ? size ?]; subst. change (length G = fib_size) in size.
  assert (keeps_zero : local 0 = var 0) by (unfold local; apply up_sub_keeps; lia).
  rewrite <- unchanged at 1. symmetry. now apply transport_substitution.
Qed.

Local Lemma checked_cell_transport_substitution f es k g B t u v s G :
  fst (fst (declared es)) = cell k g B t u ->
  el_of es (target_of B) = Some (Fam v s G) ->
  cell_transport (substitute_entries f es) =
  sub_pair (up_sub (total entry_size es) f) (cell_transport es).
Proof.
  intros shape found. destruct (declared es) as [[A rs] o] eqn:declaration.
  eapply cell_transport_substitution; [exact declaration|exact shape|exact found].
Qed.

Lemma over_cell_parts_substitution f d m vis hid bz es w c invs records :
  entry_ok m vis hid bz es (over_cell w c invs records) ->
  entry_parts_substitution f d (over_cell w c invs records) es.
Proof.
  intros placed j bound.
  inversion placed as [| | | | | |? ? ? ? ? ? ? ? ? k g B t u v s G ? ? shape found| | | |]; subst.
  set (local := up_sub (total entry_size es) f).
  change (part_ty (substitute_entries f es) (over_cell (sub local w) (sub local c)
      (sub_args local invs) records) j =
    sub_ty (up_sub j local) (part_ty es (over_cell w c invs records) j)).
  pose proof (checked_cell_transport_substitution f es k (gap_at s) B t u v s G shape found) as action.
  fold local in action. cbn [part_ty cell_over]. rewrite action.
  set (T := cell_transport es).
  change (Pair (pT (sub_pair local T)) (pS (sub_pair local T)) (sub local w) (sub local c))
    with (sub_pair local (Pair (pT T) (pS T) w c)).
  destruct j as [|[|j]].
  - rewrite <- eq_fst_substitution. apply sub_ty_agree_globally.
    symmetry. apply SignatureContextSubstitution.up_sub_zero.
  - symmetry. apply eq_snd_over_substitution.
  - cbn [entry_size] in bound. lia.
Qed.

Lemma over_cell_first_parts_substitution f d m vis hid bz es w records :
  entry_ok m vis hid bz es (over_cell_first w records) ->
  entry_parts_substitution f d (over_cell_first w records) es.
Proof.
  intros placed j bound.
  inversion placed as [| | | | | | | | |? ? ? ? ? ? k g B t u v s G ? shape found|]; subst.
  assert (j = 0) by (cbn [entry_size] in bound; lia). subst j.
  set (local := up_sub (total entry_size es) f).
  change (part_ty (substitute_entries f es) (over_cell_first (sub local w) records) 0 =
    sub_ty (up_sub 0 local) (part_ty es (over_cell_first w records) 0)).
  pose proof (checked_cell_transport_substitution f es k (gap_at s) B t u v s G shape found) as action.
  fold local in action. cbn [part_ty]. rewrite action.
  rewrite (sub_ty_agree_globally (up_sub 0 local) local
    (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w)
    (SignatureContextSubstitution.up_sub_zero local)).
  symmetry. apply subst_eqT.
Qed.
