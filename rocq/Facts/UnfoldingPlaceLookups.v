(* Signature lookups and records under one opaque declaration unfolding. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingHom UnfoldingRules UnfoldingSubstitution UnfoldingTraversal.
Import ListNotations.

Section LocalLookups.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation E := (unfold_entry h b).
Local Abbreviation Es := (unfold_entries h b).
Local Abbreviation Fam' := (unfold_fam h b).

Lemma unfold_entry_width es : total entry_size (Es es) = total entry_size es.
Proof. apply unfold_total, unfold_entry_size. Qed.

Lemma unfold_morphism_width es : total mor_size (Es es) = total mor_size es.
Proof. apply unfold_total, unfold_mor_size. Qed.

Lemma unfold_places_app es fs : Es (es ++ fs) = Es es ++ Es fs.
Proof. apply map_app. Qed.

Local Definition map_location (x : list entry * entry * list entry * nat) :=
  let '(later, e, earlier, j) := x in (Es later, E e, Es earlier, j).

Local Lemma unfold_locate_ later es i :
  locate_ (Es later) (Es es) i = option_map map_location (locate_ later es i).
Proof.
  revert later i. induction es as [|e es IH]; intros later i; [reflexivity|].
  change (locate_ (Es later) (E e :: Es es) i = option_map map_location (locate_ later (e :: es) i)).
  cbn [locate_]. rewrite unfold_entry_size.
  destruct (i <? entry_size e); [reflexivity|]. apply (IH (e :: later)).
Qed.

Lemma unfold_comp_index es i : comp_index (Es es) i = comp_index es i.
Proof.
  unfold comp_index, locate.
  replace (@nil entry) with (Es []) at 1 by reflexivity.
  rewrite unfold_locate_. destruct (locate_ [] es i) as [[[[later e] earlier] j]|];
    [|reflexivity]. destruct e; cbn [option_map map_location unfold_entry];
    try reflexivity; now rewrite unfold_morphism_width.
Qed.

Lemma unfold_carrier_at es i : carrier_at es i -> carrier_at (Es es) i.
Proof.
  intros [later earlier]. rewrite unfold_places_app.
  change (carrier_at (Es later ++ carrier :: Es earlier) (total entry_size later)).
  rewrite <- unfold_entry_width. apply carrier_at_prefix.
Qed.

Lemma unfold_proj_of es i :
  proj_of (Es es) i = option_map (fun '(p,B) => (U p,U B)) (proj_of es i).
Proof.
  unfold proj_of, locate.
  replace (@nil entry) with (Es []) at 1 by reflexivity.
  rewrite unfold_locate_. destruct (locate_ [] es i) as [[[[later e] earlier] j]|];
    [|reflexivity]. destruct later as [|a later], e;
    cbn [option_map map_location unfold_entries map unfold_entry]; try reflexivity.
  all: destruct a; cbn [option_map map_location unfold_entries map unfold_entry unfold_tm]; try reflexivity.
  now rewrite unfold_wk.
Qed.

Lemma unfold_el_of es i : el_of (Es es) i = option_map Fam' (el_of es i).
Proof.
  unfold el_of, locate.
  replace (@nil entry) with (Es []) at 1 by reflexivity.
  rewrite unfold_locate_. destruct (locate_ [] es i) as [[[[later e] earlier] j]|];
    [|reflexivity]. destruct later as [|a later], e;
    cbn [option_map map_location unfold_entries map unfold_entry]; try reflexivity.
  all: destruct a; cbn [option_map map_location unfold_entries map unfold_entry]; try reflexivity.
  all: destruct later as [|d later]; [reflexivity|]; destruct d; try reflexivity.
Qed.

Lemma unfold_place_output H : output (unfold_hom h b H) = U (output H).
Proof. destruct H as [[[Xs Z]|] g fs]; reflexivity. Qed.

Lemma unfold_target_of A : not_var b -> target_of (T A) = target_of A.
Proof.
  intro nonvariable. unfold target_of. rewrite <- unfold_view, unfold_place_output.
  set (t := output (view A)).
  destruct (U t) eqn:image;
    [apply (Logic.proj1 (unfold_var_iff h b _ _ nonvariable)) in image; now rewrite image
    | .. ]; destruct t; try reflexivity; discriminate.
Qed.

Lemma unfold_target_projection es A :
  not_var b -> proj_of (Es es) (target_of (T A)) = None <-> proj_of es (target_of A) = None.
Proof.
  intro nonvariable. rewrite unfold_target_of, unfold_proj_of by exact nonvariable.
  destruct (proj_of es (target_of A)) as [[p B]|]; [split; discriminate|reflexivity].
Qed.

Lemma unfold_target_family_lookup es A : not_var b ->
  el_of (Es es) (target_of (T A)) = option_map Fam' (el_of es (target_of A)).
Proof. intro nonvariable. now rewrite unfold_target_of, unfold_el_of. Qed.

Lemma unfold_closed es : not_var b -> closed es -> closed (Es es).
Proof.
  intros nonvariable close. destruct es as [|e es]; [exact I|].
  destruct e; try exact I.
  - change (proj_of (Es es) (target_of (T A)) = None /\
      el_of (Es es) (target_of (T A)) = None).
    destruct close as [proj_none el_none]. split.
    + now apply unfold_target_projection.
    + now rewrite unfold_target_family_lookup, el_none.
  - destruct es as [|e es]; [exact I|]. destruct e; try exact I.
    change (el_of (Es es) (target_of (T A)) = None).
    now rewrite unfold_target_family_lookup, close.
Qed.

Lemma unfold_full_entry e : full_entry e -> full_entry (E e).
Proof. now destruct e. Qed.

Lemma unfold_recorded es t r : recorded es t r -> recorded (Es es) (U t) r.
Proof.
  destruct r as [r|]; cbn [recorded].
  - intros [bound [X image]]. unfold over_ctx, unfold_entries.
    rewrite !length_map, firstn_map.
    split; [exact bound|]. fold (Es (firstn (length es-r) es)).
    rewrite unfold_entry_width. exists (U X). now rewrite <- unfold_wk, image.
  - intros [X image]. rewrite unfold_entry_width. exists (U X). now rewrite <- unfold_wk, image.
Qed.

Lemma unfold_wk_fam k F : Fam' (wk_fam k F) = wk_fam k (Fam' F).
Proof.
  destruct F as [v s G|w].
  - cbn [unfold_fam wk_fam tr_fam]. f_equal. rewrite !map_map.
    apply map_ext. apply unfold_wk.
  - change (Val (V (wk_value k w)) = Val (wk_value k (V w))).
    now rewrite unfold_wk_value.
Qed.

Lemma unfold_value_over_ctx k w : value_over_ctx k w -> value_over_ctx k (V w).
Proof. intros [u image]. exists (V u). now rewrite <- unfold_wk_value, image. Qed.

Lemma unfold_declared es :
  declared (Es es) = let '(A, r, o) := declared es in (T A, r, o).
Proof.
  destruct es as [|e es]; [reflexivity|].
  destruct e; try reflexivity.
  - cbn [unfold_entries map unfold_entry declared]. now rewrite unfold_wk_ty.
  - destruct es as [|e es]; [reflexivity|]. destruct e; try reflexivity.
    cbn [unfold_entries map unfold_entry declared]. now rewrite unfold_wk_ty.
Qed.

Lemma unfold_from_declaration es : from_declaration (Es es) = from_declaration es.
Proof. unfold from_declaration. rewrite unfold_declared. now destruct (declared es) as [[A r] o]. Qed.

Lemma unfold_star_type A : star_type A -> star_type (T A).
Proof. induction A as [|Xs Z|k g A IH t u]; try exact (fun form => form).
  destruct k; [destruct A|]; cbn [star_type unfold_ty] in *; auto.
Qed.
End LocalLookups.
