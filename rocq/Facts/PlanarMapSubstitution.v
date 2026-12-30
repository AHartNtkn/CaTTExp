(* Substitution of degree-zero generators by grafting the images of their
   arguments at the leaves of the image of each vertex. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps.
From CaTTExp.Facts Require Import CoherenceDomain ContractionChecks KernelPieces OperationFreeTyping
  PlanarMapValues SubstitutionInduction SubstitutionJudgment TypedOperationFreeValues.
Import ListNotations.

Local Fixpoint graft_forest (Gs args : list gcell) : list gcell * list gcell :=
  match Gs with
  | [] => ([], args)
  | G :: Gs =>
      let '(H, args') := graft G args in
      let '(Hs, args'') := graft_forest Gs args' in
      (H :: Hs, args'')
  end.

Local Lemma forest_split D xs Ks all left right :
  pieces D xs Ks all (left ++ right) ->
  exists Ks_left Ks_right ins_left ins_right,
    Ks = Ks_left ++ Ks_right /\ all = ins_left ++ ins_right /\
    pieces D xs Ks_left ins_left left /\ pieces D xs Ks_right ins_right right.
Proof.
  revert Ks all. induction left as [|Y left IH]; intros Ks all formed.
  - exists [], Ks, [], all. repeat split; [constructor|exact formed].
  - cbn [app] in formed.
    inversion formed as [|K rest ins ins' X Xs head tail]; subst.
    destruct (IH _ _ tail) as (Ks_left & Ks_right & ins_left & ins_right & split_args &
      split_inputs & formed_left & formed_right).
    subst rest ins'.
    exists (K :: Ks_left), Ks_right, (ins ++ ins_left), ins_right.
    split; [reflexivity|]. split; [now rewrite app_assoc|].
    split; [now constructor|exact formed_right].
Qed.

Local Lemma degree_sum_app D left right :
  sum (degree D) (left ++ right) = sum (degree D) left + sum (degree D) right.
Proof.
  induction left as [|G left IH]; [reflexivity|].
  unfold sum in *. cbn [app fold_right]. rewrite IH. lia.
Qed.

Local Lemma graft_preserves_pieces D xs :
  (forall G ins out, piece D xs G ins out ->
    forall args leaves rest, pieces D xs args leaves ins ->
    exists H, graft G (args ++ rest) = (H, rest) /\
      piece D xs H leaves out /\ degree D H = degree D G + sum (degree D) args) /\
  (forall Gs ins outs, pieces D xs Gs ins outs ->
    forall args leaves rest, pieces D xs args leaves ins ->
    exists Hs, graft_forest Gs (args ++ rest) = (Hs, rest) /\
      pieces D xs Hs leaves outs /\
      sum (degree D) Hs = sum (degree D) Gs + sum (degree D) args).
Proof.
  apply piece_pieces_ind.
  - intros X _ _ args leaves rest formed.
    inversion formed as [|K Ks ins ins' X' Xs head tail]; subst.
    inversion tail; subst. exists K. split; [reflexivity|].
    split; [now rewrite ?app_nil_r|]. cbn [degree sum fold_right]. lia.
  - intros c Xs Y Gs ins declared output base directed forest IH args leaves rest formed.
    destruct (IH args leaves rest formed) as (Hs & grafted & rebuilt & degrees).
    exists (GN c Hs). split.
    + cbn [graft]. fold graft_forest. now rewrite grafted.
    + split; [eapply piece_vertex; eassumption|].
      change (levels (D c) + sum (degree D) Hs =
        levels (D c) + sum (degree D) Gs + sum (degree D) args).
      rewrite degrees. lia.
  - intros args leaves rest formed. inversion formed; subst.
    exists []. repeat split; constructor.
  - intros G Gs ins ins' X Xs head IH_head tail IH_tail args leaves rest formed.
    destruct (forest_split D xs args leaves ins ins' formed)
      as (args_head & args_tail & leaves_head & leaves_tail & -> & -> & formed_head & formed_tail).
    destruct (IH_head args_head leaves_head (args_tail ++ rest) formed_head)
      as (H & grafted_head & rebuilt_head & degree_head).
    destruct (IH_tail args_tail leaves_tail rest formed_tail)
      as (Hs & grafted_tail & rebuilt_tail & degree_tail).
    exists (H :: Hs). split.
    + rewrite <- app_assoc. cbn [graft_forest]. now rewrite grafted_head, grafted_tail.
    + split; [now constructor|]. rewrite degree_sum_app.
      change (degree D H + sum (degree D) Hs =
        degree D G + sum (degree D) Gs + (sum (degree D) args_head + sum (degree D) args_tail)).
      rewrite degree_head, degree_tail. lia.
Qed.

Theorem graft_piece_arguments D xs G ins out args leaves rest :
  piece D xs G ins out -> pieces D xs args leaves ins ->
  exists H, graft G (args ++ rest) = (H, rest) /\
    piece D xs H leaves out /\ degree D H = degree D G + sum (degree D) args.
Proof. exact (fun formed => Logic.proj1 (graft_preserves_pieces D xs) G ins out formed args leaves rest). Qed.

(* The degree-zero data of a diagram consists of object images and of
   map images whose ordered inputs and output are the corresponding objects. *)
Record map_image_assignment D xs E ys (object_image : nat -> nat)
    (v : nat -> list gcell) : Prop := {
  object_image_value : forall X, In X xs -> D X = star ->
    In (object_image X) ys /\ E (object_image X) = star /\ v X = [GE (object_image X)];
  map_image_value : forall c ins out, In c xs -> D c = maps (map var ins) (var out) ->
    is_map E ys (map object_image ins) (object_image out) (v c)
}.

Local Definition image_arguments v Gs : list (list gcell) :=
  fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]]
    (map (image v) Gs).

Local Lemma degree_zero_base (D : look) c ins out :
  levels (D c) = 0 -> base_of (view (D c)) = Some (map var ins, var out) ->
  D c = maps (map var ins) (var out).
Proof.
  destruct (D c); cbn [levels view base_of]; intros zero base; try discriminate.
  now injection base as -> ->.
Qed.

Section Image.
Context (D E : look) (xs ys : list nat) (rho : nat -> nat) (v : nat -> list gcell).
Context (assignment : map_image_assignment D xs E ys rho v).

Local Lemma map_image_pieces :
  (forall G ins out, piece D xs G ins out -> degree D G = 0 ->
    is_map E ys (map rho ins) (rho out) (image v G)) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> sum (degree D) Gs = 0 ->
    exists args, image_arguments v Gs = [args] /\ pieces E ys args (map rho ins) (map rho outs) /\
      sum (degree E) args = 0).
Proof.
  apply piece_pieces_ind.
  - intros X declared object _.
    destruct (object_image_value _ _ _ _ _ _ assignment X declared object)
      as (known & star_type & image_value).
    exists (GE (rho X)). split; [exact image_value|].
    split; [now constructor|reflexivity].
  - intros c Xs out Gs ins declared _ base _ forest IH zero.
    change (levels (D c) + sum (degree D) Gs = 0) in zero.
    destruct (IH ltac:(lia)) as (args & choices & formed & args_zero).
    assert (type : D c = maps (map var Xs) (var out))
      by (apply degree_zero_base; [lia|exact base]).
    destruct (map_image_value _ _ _ _ _ _ assignment c Xs out declared type)
      as (H & c_image & H_map & H_zero).
    destruct (graft_piece_arguments E ys H (map rho Xs) (rho out) args (map rho ins) []
      H_map formed) as (result & filled & valid & result_degree).
    exists result. split.
    + change (flat_map (fun H => map (fun Ks => fst (graft H Ks)) (image_arguments v Gs))
        (v c) = [result]).
      rewrite c_image, choices. cbn [flat_map map app].
      now rewrite app_nil_r in filled; rewrite filled.
    + split; [exact valid|lia].
  - intros _. exists []. repeat split; constructor.
  - intros G Gs ins ins' X Xs head IH_head forest IH_tail zero.
    change (degree D G + sum (degree D) Gs = 0) in zero.
    destruct (IH_head ltac:(lia)) as (K & K_image & K_map & K_zero).
    destruct (IH_tail ltac:(lia)) as (Ks & Ks_images & Ks_map & Ks_zero).
    exists (K :: Ks). split.
    + change (flat_map (fun H => map (cons H) (image_arguments v Gs)) (image v G) = [K :: Ks]).
      now rewrite K_image, Ks_images.
    + split.
      * rewrite map_app. now constructor.
      * change (degree E K + sum (degree E) Ks = 0). lia.
Qed.

Theorem map_image_preserves ins out z :
  is_map D xs ins out z ->
  is_map E ys (map rho ins) (rho out) (flat_map (image v) z).
Proof.
  intros (G & -> & built & zero).
  cbn [flat_map]. rewrite app_nil_r.
  exact (Logic.proj1 map_image_pieces G ins out built zero).
Qed.
End Image.

Theorem planar_map_image_value D E T U xs ys rho v ins out
    (f : planar_map D T ins out) :
  planar D T -> Permutation (tree_vars T) xs -> NoDup xs ->
  planar E U -> Permutation (tree_vars U) ys -> NoDup ys ->
  map_image_assignment D xs E ys rho v ->
  exists h : planar_map E U (map rho ins) (rho out),
    planar_map_chain E U (map rho ins) (rho out) h =
    flat_map (image v) (planar_map_chain D T ins out f).
Proof.
  intros source source_names source_distinct target target_names target_distinct assignment.
  apply (planar_map_chain_complete E U target ys target_names target_distinct).
  apply (map_image_preserves D E xs ys rho v assignment).
  now apply planar_map_chain_sound.
Qed.

Local Lemma map_var_names_injective ns ms :
  map var ns = map var ms -> ns = ms.
Proof.
  intros same.
  apply (f_equal (map (fun t => match t with var x => x | _ => 0 end))) in same.
  rewrite !map_map in same.
  change (map (fun n : nat => n) ns = map (fun n : nat => n) ms) in same.
  now rewrite !map_id in same.
Qed.

Theorem map_coherence_image_value E U ys Θ A s st v rho ins out z :
  planar E U -> Permutation (tree_vars U) ys -> NoDup ys ->
  ct Θ st ->
  sub_ty (kappa st) A = maps (map var ins) (var out) ->
  the_cell (now Θ st) (rest st) (sub_ty (kappa st) A) z ->
  (forall x, In x (rest st) -> value_of E ys (nth x s (var 0)) (v x)) ->
  map_image_assignment (now Θ st) (rest st) E ys rho v ->
  exists h : planar_map E U (map rho ins) (rho out),
    planar_map_chain E U (map rho ins) (rho out) h = flat_map (image v) z /\
    value_of E ys (coh Θ A s) (planar_map_chain E U (map rho ins) (rho out) h).
Proof.
  intros target names distinct contracted map_type one arguments assignment.
  assert (formed : is_map (now Θ st) (rest st) ins out z).
  { rewrite map_type in one. inversion one; subst.
    match goal with H : map var _ = map var _ |- _ => apply map_var_names_injective in H; subst end.
    match goal with H : exactly_one _ z |- _ => exact (Logic.proj1 H) end. }
  destruct (planar_map_chain_complete E U target ys names distinct _ _ _
    (map_image_preserves _ _ _ _ _ _ assignment _ _ _ formed)) as (h & chain).
  exists h. split; [exact chain|]. rewrite chain. now apply value_coh with (st := st).
Qed.

(* Assemble the values of a map coherence's arguments from the diagram
   over the surviving names. Positive-dimensional arguments are still
   checked by the kernel rule, but do not contribute to the map image. *)
Theorem map_coherence_value_from_arguments E U ys Θ A s st rho ins out :
  planar E U -> Permutation (tree_vars U) ys -> NoDup ys ->
  ct Θ st ->
  sub_ty (kappa st) A = maps (map var ins) (var out) ->
  SC (now Θ st) (rest st) (sub_ty (kappa st) A) ->
  (forall X, In X (rest st) -> now Θ st X = star ->
    nth X s (var 0) = var (rho X) /\ In (rho X) ys /\ E (rho X) = star) ->
  (forall c inputs output, In c (rest st) ->
    now Θ st c = maps (map var inputs) (var output) ->
    exists f : planar_map E U (map rho inputs) (rho output),
      value_of E ys (nth c s (var 0))
        (planar_map_chain E U (map rho inputs) (rho output) f)) ->
  (forall c, In c (rest st) -> 0 < levels (now Θ st c) ->
    exists z, value_of E ys (nth c s (var 0)) z) ->
  exists h : planar_map E U (map rho ins) (rho out),
    value_of E ys (coh Θ A s) (planar_map_chain E U (map rho ins) (rho out) h).
Proof.
  intros target names distinct contracted map_type [z one] objects maps_at positive.
  set (D := now Θ st).
  set (xs := rest st).
  assert (choose_argument : forall c, In c xs -> exists a,
      value_of E ys (nth c s (var 0)) a /\
      (D c = star -> In (rho c) ys /\ E (rho c) = star /\ a = [GE (rho c)]) /\
      (forall inputs output, D c = maps (map var inputs) (var output) ->
        is_map E ys (map rho inputs) (rho output) a)).
  { intros c declared.
    destruct (pasting_lookup_classification D xs (Logic.proj2 contracted) c declared)
      as [object|(inputs & output & base & directed)].
    - destruct (objects c declared object) as (arg & known & typed).
      exists [GE (rho c)]. split; [rewrite arg; now constructor|].
      split; [now intros _|intros input' output' clash; congruence].
    - destruct (Nat.eq_dec (levels (D c)) 0) as [zero|nonzero].
      + pose proof (degree_zero_base D c inputs output zero base) as typed.
        destruct (maps_at c inputs output declared typed) as (f & value).
        exists (planar_map_chain E U (map rho inputs) (rho output) f).
        split; [exact value|]. split; [congruence|].
        intros inputs' output' typed'.
        assert (same_inputs : map var inputs = map var inputs') by congruence.
        assert (same_output : output = output') by congruence.
        apply map_var_names_injective in same_inputs. subst inputs' output'.
        now apply planar_map_chain_sound.
      + assert (high : 0 < levels (D c)) by lia.
        destruct (positive c declared high) as (a & value).
        exists a. split; [exact value|]. split.
        * intros clash. now rewrite clash in nonzero.
        * intros inputs' output' clash. now rewrite clash in nonzero. }
  destruct (choose_on_names [] _ xs choose_argument) as (v & chosen).
  assert (assignment : map_image_assignment D xs E ys rho v).
  { constructor.
    - intros c declared object. exact (Logic.proj1 (Logic.proj2 (chosen c declared)) object).
    - intros c inputs output declared map. exact (Logic.proj2 (Logic.proj2 (chosen c declared)) inputs output map). }
  destruct (map_coherence_image_value E U ys Θ A s st v rho ins out z target names distinct
    contracted map_type one (fun c declared => Logic.proj1 (chosen c declared)) assignment)
    as (h & chain & value).
  now exists h.
Qed.

Definition coherence_object_images (s : list tm) (x : nat) : nat :=
  match nth x s (var 0) with var y => y | _ => 0 end.

Local Lemma typed_coherence_object_image Σ Γ Θ s st X :
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  ct Θ st -> In X (rest st) -> now Θ st X = star ->
  nth X s (var 0) = var (coherence_object_images s X) /\
  In (coherence_object_images s X) (seq 0 (length Γ)) /\
  tyat Γ (coherence_object_images s X) = star.
Proof.
  intros typed free contracted survives object.
  pose proof (substitution_length Σ Γ s Θ typed) as width.
  pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) X survives) as bound.
  destruct (complete_substitution_action Σ Θ Γ s typed) as (_ & _ & images).
  unfold now, tyat in object. destruct (nth_error Θ X) as [B|] eqn:declared.
  2:{ apply nth_error_Some in bound. contradiction. }
  assert (original : B = star) by (destruct B; try reflexivity; discriminate object).
  subst B. pose proof (images X star declared) as argument.
  change (derivable Σ (j_tm Γ (at_ s X) star)) in argument.
  assert (present : X < length s) by now rewrite width.
  unfold at_ in argument. rewrite (nth_indep _ (var (X - length s)) (var 0) present) in argument.
  destruct (operation_free_object_variable Σ Γ (nth X s (var 0)) argument)
    as (Y & var_image).
  { rewrite Forall_forall in free. apply free, nth_In, present. }
  unfold coherence_object_images. rewrite var_image.
  rewrite var_image in argument.
  destruct (typed_variable_lookup Σ Γ Y star argument) as [known type].
  split; [reflexivity|]. split; [apply in_seq; lia|exact type].
Qed.

Theorem map_coherence_value_from_typed_arguments Σ Γ U Θ A s st ins out :
  planar (tyat Γ) U -> Permutation (tree_vars U) (seq 0 (length Γ)) ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  ct Θ st ->
  sub_ty (kappa st) A = maps (map var ins) (var out) ->
  SC (now Θ st) (rest st) (sub_ty (kappa st) A) ->
  (forall c inputs output, In c (rest st) ->
    now Θ st c = maps (map var inputs) (var output) ->
    exists f : planar_map (tyat Γ) U
      (map (coherence_object_images s) inputs) (coherence_object_images s output),
      value_of (tyat Γ) (seq 0 (length Γ)) (nth c s (var 0))
        (planar_map_chain (tyat Γ) U
          (map (coherence_object_images s) inputs) (coherence_object_images s output) f)) ->
  exists h : planar_map (tyat Γ) U
    (map (coherence_object_images s) ins) (coherence_object_images s out),
    value_of (tyat Γ) (seq 0 (length Γ)) (coh Θ A s)
      (planar_map_chain (tyat Γ) U
        (map (coherence_object_images s) ins) (coherence_object_images s out) h).
Proof.
  intros ambient names typed free contracted map_type unique maps_at.
  apply map_coherence_value_from_arguments with (st := st); try assumption.
  - apply seq_NoDup.
  - intros X. exact (typed_coherence_object_image Σ Γ Θ s st X typed free contracted).
  - intros c survives _.
    apply (typed_operation_free_pasting_arguments_have_values Σ Γ Θ s); try assumption.
    + now exists U.
    + exact (contracts_rest_in_range Θ st (Logic.proj1 contracted) c survives).
Qed.
