(* Intrinsic pasting and contraction under typed renaming (Thm 1). *)
From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import ContractionChecks ContractionIdentity ContractionReindex
  TypedRenaming.
Import ListNotations.

Local Definition initial (D : list ty) := State var (seq 0 (length D)).

Local Lemma object_type Σ Γ :
  derivable Σ (j_ctx Γ) -> derivable Σ (j_ty Γ star).
Proof.
  intro formed. apply (derive _ _ [j_ctx Γ]); [apply r_star|].
  constructor; [exact formed|constructor].
Qed.

Local Lemma extend_object Σ Γ :
  derivable Σ (j_ctx Γ) -> derivable Σ (j_ctx (star :: Γ)).
Proof.
  intro formed. apply (derive _ _ [j_ty Γ star]); [apply r_ext|].
  constructor; [now apply object_type|constructor].
Qed.

Local Lemma two_objects_formed Σ : derivable Σ (j_ctx [star; star]).
Proof.
  apply extend_object, extend_object. apply (derive _ _ []); constructor.
Qed.

Local Lemma one_edge D x : D x = star -> pasting D [x].
Proof.
  intro object. exists (Edge x). split; [now constructor|reflexivity].
Qed.

(* Weakening sends the one-edge diagram to an edge in a context with a
   second object. The whole context cannot be the names of a planar tree. *)
Local Lemma two_objects_lookup x : tyat [star; star] x = star.
Proof. destruct x as [|[|[|x]]]; reflexivity. Qed.

Local Lemma two_objects_not_pasting : ~ pasting (tyat [star; star]) [0; 1].
Proof.
  intros ([x|[head tail] g y Ts] & tree & names).
  - apply Permutation_length in names. discriminate.
  - inversion tree as [|P h Y children _ _ globe _]; subst.
    inversion globe as [A first rest lookup _]; subst.
    rewrite two_objects_lookup in lookup. discriminate.
Qed.

Example weakening_fails_for_whole_context Σ :
  typed_renaming Σ [star] [star; star] S /\
  pasting (tyat [star]) [0] /\
  ct [star] (initial [star]) /\
  ~ pasting (tyat [star; star]) [0; 1] /\
  (forall out, ~ ct [star; star] out).
Proof.
  assert (single : pasting (tyat [star]) [0]) by (apply one_edge; reflexivity).
  split.
  - exact (typed_renaming_weaken Σ [star] [star] (two_objects_formed Σ)).
  - split; [exact single|]. split.
    + assert (objects : Forall (fun A => ~ is_eq A) [star])
        by (repeat constructor; cbn; tauto).
      apply (Logic.proj2 (equality_free_contraction [star] _ objects)).
      exact (conj eq_refl single).
    + split; [exact two_objects_not_pasting|].
      assert (objects : Forall (fun A => ~ is_eq A) [star; star])
        by (repeat constructor; cbn; tauto).
      intros out contracted.
      apply (equality_free_contraction [star; star] out objects) in contracted as [_ pasted].
      exact (two_objects_not_pasting pasted).
Qed.

(* Source declarations are x, y, c : x ≡ y. The target declares y, x,
   c : x ≡ y. Both runs retain the earlier object at index 2. *)
Local Definition equality_decl := cell Eq 0 star (var 1) (var 0).
Local Definition equality_source := [equality_decl; star; star].
Local Definition swap_objects i := match i with 0 => 1 | 1 => 0 | _ => i end.
Local Definition equality_swap := up_ren 1 swap_objects.
Local Definition equality_target := [ren_ty swap_objects equality_decl; star; star].

Local Lemma two_objects_swap_typed Σ :
  typed_renaming Σ [star; star] [star; star] swap_objects.
Proof.
  split; [apply two_objects_formed|]. split; [apply two_objects_formed|].
  intros [|[|[|i]]] A found; try discriminate.
  all: injection found as <-; now exists star.
Qed.

Local Lemma object_equality_type Σ i j :
  nth_error [star; star] i = Some star ->
  nth_error [star; star] j = Some star ->
  derivable Σ (j_ty [star; star] (cell Eq 0 star (var i) (var j))).
Proof.
  intros left right.
  eapply derive; [apply r_cell|].
  constructor; [apply object_type, two_objects_formed|].
  constructor; [exact (variable_derivable Σ [star; star] i star (two_objects_formed Σ) left)|].
  constructor; [exact (variable_derivable Σ [star; star] j star (two_objects_formed Σ) right)|].
  constructor; [|constructor].
  apply (derive _ _ []); [apply r_side|constructor].
  split; [intros; exact I|now split].
Qed.

Local Lemma equality_swap_typed Σ :
  typed_renaming Σ equality_source equality_target equality_swap.
Proof.
  apply typed_renaming_extend.
  - apply two_objects_swap_typed.
  - apply object_equality_type; reflexivity.
  - change (derivable Σ (j_ty [star; star] (cell Eq 0 star (var 0) (var 1)))).
    apply object_equality_type; reflexivity.
Qed.

Local Lemma equality_swap_permutation :
  Permutation (map equality_swap (seq 0 (length equality_source)))
    (seq 0 (length equality_target)).
Proof.
  change (Permutation [0; 2; 1] [0; 1; 2]). apply perm_skip, perm_swap.
Qed.

Local Definition keep_earlier :=
  State (fun x => if x =? 1 then var 2
    else if x =? 0 then refl_at 0 star (var 2) else var x) [2].

Local Lemma equality_contexts_contract :
  ct equality_source keep_earlier /\ ct equality_target keep_earlier.
Proof.
  split; (split; [apply contract_sound; reflexivity|apply one_edge; reflexivity]).
Qed.

Local Lemma swapped_first_step_survivors out :
  step equality_target (initial equality_target) out -> rest out = [2].
Proof.
  intro first. remember (initial equality_target) as start in first.
  destruct first as [st c y u g B l r inside _ declaration ends _ _ later].
  subst st.
  assert (carrier : c = 0).
  { destruct c as [|[|[|c]]]; try reflexivity; try discriminate declaration.
    cbn in inside. intuition lia. }
  subst c.
  change (cell Eq 0 star (var 1) (var 2) = cell Eq g B l r) in declaration.
  injection declaration as <- <- <- <-.
  destruct ends as [[same endpoint]|[endpoint same]].
  - injection endpoint as position. subst y.
    specialize (later 1 (eq_sym same)). lia.
  - injection endpoint as position. subst y. reflexivity.
Qed.

Local Lemma swapped_run_survivors out :
  contracts equality_target out -> List.incl (rest out) [2].
Proof.
  intros [run exhausted].
  change (steps equality_target (initial equality_target) out) in run.
  inversion run as [start|start middle finish first tail]; subst.
  - exfalso. apply (exhausted 0); [now left|exact I].
  - pose proof (swapped_first_step_survivors _ first) as remaining.
    assert (distinct : NoDup (rest middle)).
    { rewrite remaining. constructor; [cbn; tauto|constructor]. }
    destruct (steps_rest _ _ _ tail distinct) as [_ included].
    now rewrite remaining in included.
Qed.

Example equality_swap_requires_a_new_contraction_witness Σ :
  typed_renaming Σ equality_source equality_target equality_swap /\
  Permutation (map equality_swap (seq 0 (length equality_source)))
    (seq 0 (length equality_target)) /\
  exists source target,
    ct equality_source source /\ ct equality_target target /\
    rest source = [2] /\ rest target = [2] /\
    map equality_swap (rest source) = [1] /\
    (forall out, contracts equality_target out ->
      rest out <> map equality_swap (rest source)).
Proof.
  split; [apply equality_swap_typed|]. split; [exact equality_swap_permutation|].
  destruct equality_contexts_contract as [source target].
  exists keep_earlier, keep_earlier.
  split; [exact source|]. split; [exact target|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros out run transported.
  assert (inside : In 1 (rest out)) by (rewrite transported; now left).
  apply (swapped_run_survivors _ run) in inside. cbn in inside. intuition discriminate.
Qed.

Example equality_swap_reindexes_contraction :
  exists target ψ,
    ct equality_target target /\
    rest target = [2] /\
    ψ 2 = 2 /\
    forall i, i < length equality_source ->
      ren ψ (kappa keep_earlier i) = kappa target (equality_swap i).
Proof.
  destruct (contraction_reindex [] _ _ _ _ no_definitions (equality_swap_typed [])
    equality_swap_permutation (Logic.proj1 equality_contexts_contract))
    as (target & ψ & contracted & [[permutation _] [_ square]]).
  change (Permutation [ψ 2] (rest target)) in permutation.
  apply Permutation_length_1_inv in permutation.
  assert (inside : In (ψ 2) [2]).
  { apply (swapped_run_survivors _ (Logic.proj1 contracted)).
    rewrite permutation. now left. }
  destruct inside as [image|[]].
  exists target, ψ. split; [exact contracted|]. split.
  - now rewrite permutation, <- image.
  - exact (conj (eq_sym image) square).
Qed.
