(* The relative image signature from the kernel sheet. The source of the
   diagonal law depends on the generated projection to the base. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Structures Core.Contract Core.Subst Core.Desc Core.FibData Core.Equations Core.RelativeImage Core.PullbackShape Core.Cells
  Core.StructuresGenerated.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := (v 0).
Local Abbreviation H := (v 1).
Local Abbreviation a := (v 2).
Local Abbreviation M := (v 3).
Local Abbreviation p := (v 4).
Local Abbreviation eta := (v 5).

Definition image_pairs : Tm K := pull st M H p M p.
Definition first_projection : Tm K := p_up st M H p M p.
Definition second_projection : Tm K := p_down st M H p M p.

Local Abbreviation image_carrier_context := (relative_image_carriers (K := K)).
Local Abbreviation image_base_substitution := (relative_image_base (K := K)).
Definition image_base_index : Data K :=
  d_ctx image_carrier_context [] (d_sub image_base_substitution d_nil).

Definition image_based_prefix : Ctx K :=
  based st cell bare_same (@multimap Empty_set) 3 image_carrier_context image_base_substitution.

Example image_based_prefix_read :
  structure_sig st cell bare_same (@multimap Empty_set) true 3 image_base_index =
    Some image_based_prefix.
Proof. reflexivity. Qed.

Local Abbreviation image_entries := (relative_image_entries st cell).

Definition image_signature : Ctx K := app_ctx image_based_prefix image_entries.

(* Exercise the ordinary entries of a based signature independently of
   its prescribed comparisons. *)
Definition based_entry_suffix : Ctx K :=
  ctx_of [ob 0 3; eqv (hom image_pairs M) first_projection second_projection].

Definition based_entry_index : Data K :=
  d_ctx image_carrier_context [] (d_sub image_base_substitution (d_ctx based_entry_suffix [] d_nil)).

Definition based_entry_signature : Ctx K := app_ctx image_based_prefix based_entry_suffix.

Example based_entries_read :
  structure_sig st cell bare_same (@multimap Empty_set) true 3 based_entry_index =
    Some based_entry_signature.
Proof. reflexivity. Qed.

Example based_entries_refused_as_last :
  structure_sig st cell bare_same (@multimap Empty_set) false 3 based_entry_index = None.
Proof. reflexivity. Qed.

Example unrelated_base_map_refused :
  let D := ctx_of [ob 3 1] in
  let ix := d_ctx image_carrier_context [] (d_sub image_base_substitution (d_ctx D [] d_nil)) in
  structure_sig st cell bare_same (@multimap Empty_set) true 3 ix = None.
Proof. reflexivity. Qed.

Example based_entries_with_parameters_in_suffix_refused :
  let t := subs [G; H; a; M] in
  let ix := d_ctx image_carrier_context [] (d_sub t (d_ctx based_entry_suffix [] d_nil)) in
  structure_sig st cell bare_same (@multimap Empty_set) true 5 ix = None.
Proof. reflexivity. Qed.

Local Definition based_carrier : Tm K :=
  at_head st s_form true 3 3 based_entry_index (ids 3).
Local Definition based_entry_lift : Tm K :=
  at_head st s_lift true 3 3 based_entry_index (ids 7).

Example based_entry_factor_checked :
  checks K bare_kernel 60 (Brep.take 3 based_entry_signature)
    (at_head st s_gen true 3 5 based_entry_index (ids 3)) (hom G based_carrier) = true.
Proof. vm_compute. reflexivity. Qed.

Example based_entry_lift_over_base_checked :
  let projection := at_head st s_gen true 3 4 based_entry_index (ids 3) in
  checks K bare_kernel 60 based_entry_signature
    (usual_lift_cell st cell bare_same (@multimap Empty_set) true 3 4 based_entry_index)
    (eqv (hom based_carrier H) projection (comp based_carrier M based_entry_lift H p)) = true.
Proof. vm_compute. reflexivity. Qed.

Example based_entry_lift_on_generator_checked :
  checks K bare_kernel 60 (Brep.take 3 based_entry_signature)
    (usual_unit st cell bare_same (@multimap Empty_set) true 3 3 based_entry_index)
    (eqv (hom based_carrier based_carrier)
      (subst_tm based_entry_lift (gen_sub st true 3 based_entry_index based_entry_signature))
      (unit_ star based_carrier)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma image_signature_ok : ok_ctx K bare_kernel image_signature.
Proof.
  apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Abbreviation image_index := (relative_image_index st cell).

Example image_signature_read :
  structure_sig st cell bare_same (@multimap Empty_set) true 3 image_index = Some image_signature.
Proof. reflexivity. Qed.

Local Abbreviation I := (relative_image st cell G H a).
Local Abbreviation pi := (relative_image_projection st cell G H a).
Local Abbreviation factor := (relative_image_factor st cell G H a).
Definition image_parameters := Brep.take 3 image_signature.

Theorem image_generators_ok :
  ok_sub K bare_kernel image_parameters (gen_sub st true 3 image_index image_signature)
    image_signature.
Proof.
  apply ordinary_signature_generators_typed.
  - exact image_signature_read.
  - repeat constructor.
  - exact image_signature_ok.
Qed.

Theorem image_generators_at D s :
  ok_sub K bare_kernel D s image_parameters ->
  ok_sub K bare_kernel D (compose (gen_sub st true 3 image_index image_signature) s)
    image_signature.
Proof.
  intros parameters.
  apply (sub_subst K bare_kernel image_parameters D s parameters).
  - apply (ctx_scope K bare_kernel), Desc.take_ok, image_signature_ok.
  - exact image_generators_ok.
  - exact (ctx_scope K bare_kernel _ image_signature_ok).
Qed.

Print Assumptions image_generators_at.

Example image_factorization_checked :
  checks K bare_kernel 60 image_parameters I star = true /\
  checks K bare_kernel 60 image_parameters pi (hom I H) = true /\
  checks K bare_kernel 60 image_parameters factor (hom G I) = true /\
  checks K bare_kernel 60 image_parameters (at_head st s_gen true 3 6 image_index (ids 3))
    (eqv (hom G H) (comp G I factor H pi) a) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition image_lift : Tm K := at_head st s_lift true 3 3 image_index (ids 9).

Definition check_image_row kind entry ix : bool :=
  let head := st (mk_st kind true 3 entry) in
  match term_rows K bare_kernel head ix with
  | Some r => checks K bare_kernel 60 (arity r)
      (former head ix (ids (len (arity r)))) (result r)
  | None => false
  end.

Example image_diagonal_checked :
  forallb (fun j => check_image_row s_gen j image_index) [7; 8] = true.
Proof. vm_compute. reflexivity. Qed.

Example image_lift_checked :
  checks K bare_kernel 60 image_signature image_lift (hom I M) = true /\
  forallb (fun j => check_image_row s_lift_cell j image_index) [4; 5; 6; 7; 8] = true.
Proof. vm_compute. split; reflexivity. Qed.

(* The generic morphism from the image generators to a test
   factorization has the same carrier map as the canonical lift. *)
Definition image_test_morphism_context : Ctx K :=
  ucx st cell bare_same (@multimap Empty_set) true 3 image_index image_signature.

Definition image_lift_comparison : Ty K :=
  eqv (hom I M) image_lift (uh image_signature 3 3).

Definition image_lift_comparison_index : Data K :=
  d_ctx image_carrier_context [] (d_sub image_base_substitution
    (d_ctx image_entries [] (d_ty image_lift_comparison d_nil))).

Definition image_lift_comparison_term : Tm K :=
  at_head st s_unit true 3 0 image_lift_comparison_index
    (sub_extend (ids (len image_test_morphism_context)) (refl_ cell (hom I M) image_lift)).

Example image_lift_comparison_checked :
  checks K bare_kernel 60 image_test_morphism_context image_lift_comparison_term image_lift_comparison = true.
Proof. vm_compute. reflexivity. Qed.

Lemma image_test_morphism_context_ok : ok_ctx K bare_kernel image_test_morphism_context.
Proof. exact (fst (checks_sound K bare_kernel 60 _ _ _ image_lift_comparison_checked)). Qed.

Definition image_lift_arguments : Sub K := lift_sub st true 3 image_index image_signature.

Lemma image_lift_arguments_ok :
  ok_sub K bare_kernel image_signature image_lift_arguments image_test_morphism_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Theorem image_lift_arguments_at D s :
  ok_sub K bare_kernel D s image_signature ->
  ok_sub K bare_kernel D (compose image_lift_arguments s) image_test_morphism_context.
Proof.
  intros test.
  exact (sub_subst K bare_kernel _ _ _ test (ctx_scope K bare_kernel _ image_signature_ok)
    _ _ image_lift_arguments_ok (ctx_scope K bare_kernel _ image_test_morphism_context_ok)).
Qed.

Print Assumptions image_lift_arguments_at.

Lemma image_lift_comparison_ok :
  ok_tm K bare_kernel image_test_morphism_context image_lift_comparison_term image_lift_comparison.
Proof. exact (snd (checks_sound K bare_kernel 60 _ _ _ image_lift_comparison_checked)). Qed.

Theorem image_lift_comparison_at D s :
  ok_sub K bare_kernel D s image_test_morphism_context ->
  ok_tm K bare_kernel D (subst_tm image_lift_comparison_term s)
    (subst_ty image_lift_comparison s).
Proof.
  intros typed.
  pose proof (checks_sound K bare_kernel 60 _ _ _ image_lift_comparison_checked) as [wctx wterm].
  exact (tm_subst K bare_kernel _ _ _ typed (ctx_scope K bare_kernel _ wctx) _ _ wterm).
Qed.

Example image_lift_on_generators_checked :
  checks K bare_kernel 60 image_parameters
    (usual_unit st cell bare_same (@multimap Empty_set) true 3 3 image_index)
    (eqv (hom I I)
      (subst_tm image_lift (gen_sub st true 3 image_index image_signature))
      (unit_ star I)) = true.
Proof. vm_compute. reflexivity. Qed.

Example image_unrelated_comparison_refused :
  based_comparison cell bare_same 3 image_carrier_context image_base_substitution image_signature 6
    (eqv (hom G H) a a) = false.
Proof. reflexivity. Qed.

Example image_self_dependent_comparison_refused :
  let projected := comp G M eta H p in
  based_comparison cell bare_same 3 image_carrier_context image_base_substitution image_signature 6
    (eqv (hom G H) projected projected) = false.
Proof. reflexivity. Qed.

(* The prefix ends after p. Counting only object variables would stop
   after M, leaving the two appearances of p outside the prefix. *)
Example image_pairs_prefix :
  open_top 3 image_signature image_pairs = 5.
Proof. reflexivity. Qed.

(* The recognizer reads two copies of the same earlier map. It
   also checks scope and refuses a base involving the varying carrier. *)
Example image_pairs_recognized :
  fixed_base_pullback st bare_same 3 (Brep.take 5 image_signature) image_pairs = true.
Proof. reflexivity. Qed.

Example image_pairs_before_projection_refused :
  fixed_base_pullback st bare_same 3 (Brep.take 4 image_signature) image_pairs = false.
Proof. reflexivity. Qed.

Example pullback_over_varying_carrier_refused :
  fixed_base_pullback st bare_same 3 (Brep.take 5 image_signature) (pull st M M p M p) = false.
Proof. reflexivity. Qed.

Example pullback_with_wrong_map_codomain_refused :
  fixed_base_pullback st bare_same 3 (Brep.take 5 image_signature) (pull st M G p M p) = false.
Proof. reflexivity. Qed.

(* Naturality of the pullback source in the two copies of the carrier
   projection. The original source belongs to the source structure and
   both target legs belong to the target structure. *)
Definition image_pairs_motive : Ty K :=
  hom image_pairs (pull st (v 5) H (v 6) (v 5) (v 6)).

Definition image_pairs_nat_index : Data K :=
  d_ctx image_based_prefix [] (d_ty image_pairs_motive d_nil).

Definition check_image_pairs_naturality kind : bool :=
  let head := st (mk_st kind true 3 0) in
  match term_rows K bare_kernel head image_pairs_nat_index with
  | Some row =>
      checks K bare_kernel 60 (arity row)
        (former head image_pairs_nat_index (ids (len (arity row)))) (result row)
  | None => false
  end.

Example image_pairs_naturality_checked :
  check_image_pairs_naturality s_nat = true /\
  check_image_pairs_naturality s_nat_beta = true.
Proof. vm_compute. split; reflexivity. Qed.

Example image_pairs_nat_varying_base_refused :
  c_covariant st bare_same (@multimap Empty_set) 3 3 3 image_based_prefix
    (hom image_pairs (pull st (v 5) (v 5) (v 6) (v 5) (v 6))) = false.
Proof. reflexivity. Qed.

Example image_pairs_nat_object_path_refused :
  c_covariant st bare_same (@multimap Empty_set) 3 3 3 image_based_prefix
    (eqv star image_pairs (pull st (v 5) H (v 6) (v 5) (v 6))) = false.
Proof. reflexivity. Qed.

(* Build the source action using just the generated morphism context.
   Its identity comparison is the same expression the lift machinery
   uses for the other open sources. *)
Definition image_pairs_morphism_context : Ctx K :=
  ncx st cell bare_same (@multimap Empty_set) 3 image_based_prefix 5.

Definition image_pairs_action : Tm K :=
  open_action st 3 image_based_prefix (ids 5) (tsub 3 5)
    (hv 3 5) (hv 3 5) image_pairs.

Example image_pairs_action_selected :
  shat st bare_same (@multimap Empty_set) 3 image_based_prefix
    (ids 5) (tsub 3 5) (hv 3 5) (hv 3 5) image_pairs = Some image_pairs_action /\
  one_cell st bare_same (@multimap Empty_set) 3 image_based_prefix image_pairs =
    Some (open_action_beta st 3 image_based_prefix image_pairs).
Proof. split; reflexivity. Qed.

Example image_diagonal_ordinary_first_entry :
  entry_ok st bare_same (@multimap Empty_set) true 3 image_based_prefix
    (eqv (hom image_pairs M) first_projection second_projection) = true.
Proof. reflexivity. Qed.

Example image_pullback_invalid_dependencies_refused :
  classify st bare_same (@multimap Empty_set) 3 (Brep.take 4 image_signature) image_pairs = None /\
  classify st bare_same (@multimap Empty_set) 3 image_based_prefix
    (pull st M M p M p) = None.
Proof. split; reflexivity. Qed.

Example image_pairs_action_checked :
  checks K bare_kernel 60 image_pairs_morphism_context
    image_pairs_action image_pairs_motive = true.
Proof. vm_compute. reflexivity. Qed.

Definition image_pairs_action_at_identity : Tm K :=
  subst_tm image_pairs_action
    (one_sub st cell bare_same (@multimap Empty_set) 3 image_based_prefix 5).

Example image_pairs_action_beta_checked :
  checks K bare_kernel 60 image_based_prefix
    (open_action_beta st 3 image_based_prefix image_pairs)
    (eqv (hom image_pairs image_pairs)
      image_pairs_action_at_identity (unit_ star image_pairs)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Duality reverses the comparison in the last signature while
   leaving both object and map arguments in place. *)
Definition reversed_image_pairs : Tm K :=
  pullback_term st (span_at true M H p M p).

Definition reversed_image_pairs_target : Tm K :=
  pullback_term st (span_at true (v 5) H (v 6) (v 5) (v 6)).

Example reversed_image_pairs_action_checked :
  checks K bare_kernel 60 image_pairs_morphism_context
    (open_action st 3 image_based_prefix (ids 5) (tsub 3 5)
      (hv 3 5) (hv 3 5) reversed_image_pairs)
    (hom reversed_image_pairs reversed_image_pairs_target) = true.
Proof. vm_compute. reflexivity. Qed.

(* The induced map on pullbacks over a fixed base. The map on each leg
   comes with its own triangle. This supplies a term for the covariance
   calculation needed when a morphism changes the image carrier. *)
Definition pullback_map_context : Ctx K :=
  ctx_of [star; star; star; ob 1 0; ob 2 0;
          star; star; ob 5 0; ob 6 0; ob 1 5; ob 2 6;
          eqv (ob 1 0) (comp (v 1) (v 5) (v 9) (v 0) (v 7)) (v 3);
          eqv (ob 2 0) (comp (v 2) (v 6) (v 10) (v 0) (v 8)) (v 4)].

Definition pullback_map_source := pull st (v 1) (v 0) (v 3) (v 2) (v 4).
Definition pullback_map_target := pull st (v 5) (v 0) (v 7) (v 6) (v 8).

Local Abbreviation S := pullback_map_source.
Local Abbreviation T := pullback_map_target.

Definition induced_pullback_cone : map_ (K := K) * map_ (K := K) * eq_ (K := K) :=
  let l := mp S (v 1) (p_up st (v 1) (v 0) (v 3) (v 2) (v 4)) in
  let r := mp S (v 2) (p_down st (v 1) (v 0) (v 3) (v 2) (v 4)) in
  let f := mp (v 1) (v 5) (v 9) in
  let g := mp (v 2) (v 6) (v 10) in
  let p' := mp (v 5) (v 0) (v 7) in
  let q' := mp (v 6) (v 0) (v 8) in
  let alpha := eqn (v 1) (v 0) (tm (cmp f p')) (v 3) (v 11) in
  let beta := eqn (v 2) (v 0) (tm (cmp g q')) (v 4) (v 12) in
  let c := eqn S (v 0)
    (tm (cmp l (mp (v 1) (v 0) (v 3))))
    (tm (cmp r (mp (v 2) (v 0) (v 4))))
    (p_cell st (v 1) (v 0) (v 3) (v 2) (v 4)) in
  (cmp l f, cmp r g,
   path cell (assoc cell l f p')
     [pre_ cell l alpha; c; turn cell (pre_ cell r beta);
      turn cell (assoc cell r g q')]).

Definition induced_pullback_map : Tm K :=
  let '(l, r, c) := induced_pullback_cone in
  pair_ st (v 5) (v 0) (v 7) (v 6) (v 8) S (tm l) (tm r) (pf c).

Lemma induced_pullback_map_checked :
  checks K bare_kernel 60 pullback_map_context induced_pullback_map (hom S T) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma induced_pullback_map_ok :
  ok_tm K bare_kernel pullback_map_context induced_pullback_map (hom S T).
Proof.
  exact (snd (checks_sound K bare_kernel 60 _ _ _ induced_pullback_map_checked)).
Qed.

Lemma induced_pullback_map_legs_checked :
  let '(l, r, c) := induced_pullback_cone in
  let project_left := p_up st (v 5) (v 0) (v 7) (v 6) (v 8) in
  let project_right := p_down st (v 5) (v 0) (v 7) (v 6) (v 8) in
  checks K bare_kernel 60 pullback_map_context
    (pair_up st cell (v 5) (v 0) (v 7) (v 6) (v 8) S (tm l) (tm r) (pf c))
    (eqv (hom S (v 5)) (tm l) (comp S T induced_pullback_map (v 5) project_left)) = true /\
  checks K bare_kernel 60 pullback_map_context
    (pair_down st cell (v 5) (v 0) (v 7) (v 6) (v 8) S (tm l) (tm r) (pf c))
    (eqv (hom S (v 6)) (tm r) (comp S T induced_pullback_map (v 6) project_right)) = true.
Proof. vm_compute. split; reflexivity. Qed.

(* Test a relative image projection on two maps with a supplied comparison
   over the base. The pullback cone and its projection comparisons let the
   image's diagonal entry compare the two maps themselves. *)
Definition image_cancellation_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; hom (v 3) I; hom (v 3) I;
    eqv (hom (v 3) H) (comp (v 3) I (v 4) H pi) (comp (v 3) I (v 5) H pi)].

Local Abbreviation test_source := (v 3).
Local Abbreviation test_left := (v 4).
Local Abbreviation test_right := (v 5).
Local Abbreviation test_over := (v 6).
Local Abbreviation image_self_pullback := (pull st I H pi I pi).

Definition image_cancellation_cone : Tm K :=
  pair_ st I H pi I pi test_source test_left test_right test_over.

Definition image_cancellation : Tm K :=
  let cone := mp test_source image_self_pullback image_cancellation_cone in
  let left := mp image_self_pullback I (p_up st I H pi I pi) in
  let right := mp image_self_pullback I (p_down st I H pi I pi) in
  let to_left := eqn test_source I test_left (tm (cmp cone left))
    (pair_up st cell I H pi I pi test_source test_left test_right test_over) in
  let to_right := eqn test_source I test_right (tm (cmp cone right))
    (pair_down st cell I H pi I pi test_source test_left test_right test_over) in
  let compare := eqn image_self_pullback I (tm left) (tm right)
    (relative_image_diagonal st cell G H a) in
  pf (path cell to_left [pre_ cell cone compare; turn cell to_right]).

Definition image_cancellation_type : Ty K :=
  eqv (hom test_source I) test_left test_right.

Lemma image_cancellation_checked :
  checks K bare_kernel 60 image_cancellation_context
    image_cancellation image_cancellation_type = true.
Proof. vm_compute. reflexivity. Qed.

Theorem image_cancellation_at D s :
  ok_sub K bare_kernel D s image_cancellation_context ->
  ok_tm K bare_kernel D (subst_tm image_cancellation s) (subst_ty image_cancellation_type s).
Proof.
  intros args.
  destruct (checks_sound K bare_kernel 60 _ _ _ image_cancellation_checked) as [ctx typed].
  exact (tm_subst K bare_kernel _ _ _ args (ctx_scope K bare_kernel _ ctx) _ _ typed).
Qed.

Print Assumptions image_cancellation_at.
