From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import StructureSourceSubstitution SelfPullComputation Substitution
  SharedPullbackSignature SharedArgumentSubstitution SelfPullSubstitution PlaceChecks ConeSubstitution.
From CaTTExp.Facts Require Import PreparedOrigins ComposedOrigin PreparedShifts.
Import ListNotations.

Local Definition shared_pull (w : prepared_argument * prepared_argument) X Y f :=
  gen (prepared_pull_signature (fst w) X Y (snd w) f) 0.

Local Lemma shared_pull_exact w X Y f :
  shared_pull w X Y f =
    pull (fst (read_prepared_pair w)) (original_argument X) (original_argument Y)
      (snd (read_prepared_pair w)) (original_argument f).
Proof. unfold shared_pull, pull, read_prepared_pair. now rewrite prepared_pull_signature_exact. Qed.

Local Definition prepared_self_pull_first
    (projected : prepared_argument * prepared_argument) (Y : prepared_argument) : tm :=
  let args := [fst projected; Y; snd projected] in
  let raw := map original_argument args in
  match SharedArgumentSubstitution.shared_sub_ty_at raw (length raw) (prepared_arguments args)
      (maps [] SelfPullComputation.self_pull_template) with
  | maps _ first => first
  | _ => fst (self_pull (original_argument (fst projected)) (original_argument Y)
      (original_argument (snd projected)))
  end.

Local Lemma prepared_self_pull_first_exact projected Y :
  prepared_self_pull_first projected Y =
    fst (self_pull (fst (read_prepared_pair projected)) (original_argument Y)
      (snd (read_prepared_pair projected))).
Proof.
  unfold prepared_self_pull_first.
  rewrite SharedArgumentSubstitution.shared_sub_ty_at_eq by
    apply SharedPullbackSignature.prepared_arguments_exact.
  unfold SelfPullComputation.self_pull_template, read_prepared_pair.
  cbn [sub_ty tr_ty map fst snd].
  now rewrite self_pull_substitution.
Qed.

Local Definition instantiate_source arguments base P :=
  let prepared := prepare_argument_origins arguments in
  (composed_origin prepared P, composed_argument prepared base).

Local Lemma instantiated_source_exact arguments base P :
  let '(origin, Y) := instantiate_source arguments base P in
  structure (original_argument Y) (signature_of_origin origin) =
    sub_value (at_ arguments) (structure base P).
Proof.
  unfold instantiate_source. cbn beta iota zeta.
  rewrite composed_origin_exact, composed_argument_exact, prepare_argument_origins_exact.
  reflexivity.
Qed.

Local Definition value_from_origin origin prepared_base :=
  structure (original_argument prepared_base) (signature_of_origin origin).

Local Definition value_from_origin_at origin prepared_base depth :=
  structure (prepared_at prepared_base depth) (signature_at origin depth).

Local Lemma value_from_origin_at_exact origin prepared_base depth :
  value_from_origin_at origin prepared_base depth = wk_value depth (value_from_origin origin prepared_base).
Proof. unfold value_from_origin_at, value_from_origin. now rewrite prepared_at_exact, signature_at_exact. Qed.

Local Definition prepared_source arguments base scope origin prepared_base :=
  if over_core_b base (entries scope)
  then composed_argument (prepare_argument_origins arguments) (val_source (structure base scope))
  else prepare_argument (val_source (value_from_origin origin prepared_base)).

Local Lemma prepared_source_exact arguments base scope :
  let '(origin, prepared_base) := instantiate_source arguments base scope in
  original_argument (prepared_source arguments base scope origin prepared_base) =
    val_source (value_from_origin origin prepared_base).
Proof.
  unfold instantiate_source, prepared_source, value_from_origin.
  destruct (over_core_b base (entries scope)) eqn:core; [|reflexivity].
  rewrite !composed_argument_exact, composed_origin_exact, !prepare_argument_origins_exact.
  change (sub (at_ arguments) (val_source (structure base scope)) =
    val_source (sub_value (at_ arguments) (structure base scope))).
  symmetry. now apply structure_source_substitution, over_core_b_sound.
Qed.

Local Definition shift_prepared_source base scope origin prepared_base source depth :=
  if over_core_b base (entries scope) then shift_argument depth source
  else prepare_argument (val_source (value_from_origin_at origin prepared_base depth)).

Local Lemma shift_prepared_source_exact arguments base scope depth :
  let '(origin, prepared_base) := instantiate_source arguments base scope in
  original_argument (shift_prepared_source base scope origin prepared_base
    (prepared_source arguments base scope origin prepared_base) depth) =
  val_source (value_from_origin_at origin prepared_base depth).
Proof.
  unfold instantiate_source, shift_prepared_source. cbn beta iota zeta.
  destruct (over_core_b base (entries scope)) eqn:core; [|reflexivity].
  rewrite shift_argument_exact, value_from_origin_at_exact.
  pose proof (prepared_source_exact arguments base scope) as source_exact.
  unfold instantiate_source in source_exact. cbn beta iota zeta in source_exact.
  rewrite source_exact.
  pose proof (instantiated_source_exact arguments base scope) as instantiated.
  unfold instantiate_source in instantiated. cbn beta iota zeta in instantiated.
  change (value_from_origin (composed_origin (prepare_argument_origins arguments) scope)
    (composed_argument (prepare_argument_origins arguments) base) =
    sub_value (at_ arguments) (structure base scope)) in instantiated.
  rewrite instantiated.
  unfold wk_value. rewrite ren_value_as_sub.
  rewrite StructureSourceSubstitution.structure_source_substitution_after by now apply over_core_b_sound.
  now rewrite <- SourceSubstitution.wk_as_sub.
Qed.

Local Definition prepare_structured_source (d : dir) (prefix : list entry)
    (sigma identities : list tm) (a : nat) (Z : tm) (P : sg) :
    option (list tm) -> certified_list -> option (list tm * tm) :=
  let lookup n := n - a in
  let base := ren lookup Z in
  let scope := tr_sg (nat -> nat) (fun f n => var (f n)) up_ren lookup P in
  let w := structure base scope in
  let n := total entry_size prefix in let m := total mor_size prefix in
  let K := n + m in
  let '(origin, prepared_base) := instantiate_source sigma base scope in
  let prepared_Y := prepared_source sigma base scope origin prepared_base in
  let projections := (prepare_generator origin 0, prepare_generator origin 1) in
  let wg := sub_value (fun x => if x <? n then var (m + x) else var (x + m)) w in
  let Y := original_argument prepared_Y in
  let WS := value_from_origin_at origin prepared_base K in
  let prepared_S := shift_prepared_source base scope origin prepared_base prepared_Y K in
  let S_ := original_argument prepared_S in
  let G := val_source wg in
  let CS := maps [S_] G in
  let prefix_sig := Sg d prefix in
  let template := scoped_contraction_template prefix_sig sigma CS prepared_Y in
  let Sh0 args := con (ordinary_motive (eMor prefix_sig sigma)) CS (id_ob Y) args in
  let prepared_ShK := prepared_open_contraction prefix_sig sigma CS prepared_Y template K (vs 0 K)
    (fun _ _ => eq_refl) in
  let ShK := original_argument prepared_ShK in
  let C := eqT star (val_total WS)
    (shared_pull (prepared_value_projections wg)
      prepared_S (prepare_argument G) prepared_ShK) in
  let M := family_motive (Sg d prefix) sigma [S_] (Some (Cocart, After))
    (motive_direct WS) (motive_after wg ShK) in
  let W := original_argument (fst projections) in
  let shifted := (shift_argument 2 (fst projections), shift_argument 2 (snd projections)) in
  let W2 := original_argument (fst shifted) in
  let Y2 := shift_argument 2 prepared_Y in
  let p := con (ordinary_motive (ePt false 1 (maps [Y] Y) (id_ob Y)))
    (eqT star W2 (shared_pull shifted Y2 Y2 (prepare_argument (var 1))))
    (prepared_self_pull_first projections prepared_Y)
    [conb (ordinary_motive (eMor (Sg d prefix) sigma)) CS (id_ob Y); Sh0 (identities ++ sigma)] in
  fun partners h =>
  let tau := match partners with Some args => args | None => sigma end in
  let '(target_Y, target) :=
    match partners with
    | Some args =>
        let '(target_origin, target_base) := instantiate_source args base scope in
        (prepared_source args base scope target_origin target_base,
          (prepare_generator target_origin 0, prepare_generator target_origin 1))
    | None => (prepared_Y, projections)
    end in
  let tau_view := match partners with Some args => prepare_terms args | None => prepare_terms sigma end in
  let args := raw_list h ++ tau in
  let k := con M C p args in
  let T := original_argument (fst target) in
  let f := PreparedShifts.prepare_contraction prefix_sig sigma CS prepared_Y template (proj1_sig h) (proj1_sig tau_view)
    (fun _ _ => eq_refl) (proj2_sig h) (proj2_sig tau_view) in
  let B := prepared_pull_signature (fst target) prepared_Y target_Y (snd target) f in
  Some ([W], thenm W (gen B 0) T (cong_T star W (gen B 0) k) (gen B 1)).

Definition prepare_recorded_structure_view d es sigma identities m Z P :=
  let drop := length es - m in
  let later := firstn drop es in
  let a := total entry_size later in let b := total mor_size later in
  let finish := prepare_structured_source d (skipn drop es) (skipn a sigma)
    (skipn b identities) a Z P in
  fun partners h => finish (option_map (skipn a) partners) (skip_view b h).

Definition prepare_recorded_structure d es sigma identities m Z P :=
  let finish := prepare_recorded_structure_view d es sigma identities m Z P in
  fun partners h => finish partners (prepare_terms h).

Definition shared_source d es sigma partners h identities source :=
  let tau := match partners with Some args => args | None => sigma end in
  match source with
  | of_value (structure Z P) (Some m) =>
      prepare_recorded_structure d es sigma identities m Z P partners h
  | _ => source_map self_pull d es sigma tau h identities source
  end.

Local Lemma map_wk_zero args : map (wk 0) args = args.
Proof. rewrite <- (map_id args) at 2. apply map_ext. apply SourceSubstitution.wk_zero. Qed.

Theorem prepare_recorded_structure_view_exact d es sigma tau h identities Z P m :
  prepare_recorded_structure_view d es sigma identities m Z P tau h =
  source_map self_pull d es sigma (match tau with Some args => args | None => sigma end)
    (raw_list h) identities (of_value (structure Z P) (Some m)).
Proof.
  destruct tau; cbn [source_map].
  all: unfold prepare_recorded_structure_view, prepare_structured_source;
    cbn [option_map]; cbn zeta iota beta.
  all: unfold instantiate_source; cbn beta iota zeta.
  all: rewrite !shared_pull_exact, !prepared_pull_signature_exact, !prepared_self_pull_first_exact.
  all: rewrite !prepared_open_contraction_exact, !apply_contraction_template_exact.
  all: rewrite !shift_argument_exact, !value_from_origin_at_exact,
    !prepared_value_projections_exact, skip_view_exact.
  all: cbn [prepare_generator original_argument read_prepared_pair
    prepare_argument PreparedShifts.prepare_contraction raw_list prepare_terms proj1_sig skip_view skip_list_view
    prepare_list terms_of_view fst snd].
  all: rewrite ?shift_argument_exact; cbn [prepare_generator original_argument].
  all: rewrite !shift_prepared_source_exact, !value_from_origin_at_exact.
  all: repeat rewrite (prepared_source_exact) by reflexivity.
  all: unfold value_from_origin.
  all: rewrite ?composed_origin_exact, ?composed_argument_exact, ?prepare_argument_origins_exact.
  all: rewrite !StructureSourceSubstitution.wk_sg_zero, !StructureSourceSubstitution.wk_in_zero,
    !SourceSubstitution.wk_zero, !map_wk_zero.
  all: reflexivity.
Qed.

Theorem shared_source_exact d es sigma partners h identities source :
  shared_source d es sigma partners h identities source =
  source_map self_pull d es sigma
    (match partners with Some args => args | None => sigma end) h identities source.
Proof.
  destruct source as [t m|[X f Y F|Y F|Z P] [m|]]; try reflexivity.
  unfold shared_source, prepare_recorded_structure.
  rewrite prepare_recorded_structure_view_exact.
  reflexivity.
Qed.

Definition shared_along d es a sigma partners h identities x :=
  let tau := match partners with Some args => args | None => sigma end in
  whisk (map (shared_source d es sigma partners h identities) (sources a)) None
    (Cel (view (substitute_with_origins tau (atom_ty a))) x).

Theorem shared_along_exact d es a sigma partners h identities x :
  shared_along d es a sigma partners h identities x =
  along self_pull d es a sigma
    (match partners with Some args => args | None => sigma end) h identities x.
Proof.
  unfold shared_along, along. cbn zeta. rewrite substitute_with_origins_exact.
  f_equal. apply map_ext. intro source. apply shared_source_exact.
Qed.
