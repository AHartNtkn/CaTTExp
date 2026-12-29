(* Whiskering and postcomposition commute with opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import CompositionSubstitution UnfoldingBuilders UnfoldingCell UnfoldingHom.

Section Whisk.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation H' := (unfold_hom h b).
Local Abbreviation C' := (unfold_cel h b).
Local Abbreviation B' := (unfold_face h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation Args := (unfold_args h b).

Definition unfold_plugs (ps : plugs) : plugs :=
  map (option_map (fun '(Xs, t) => (Args Xs, U t))) ps.

Definition unfold_post (q : option post) : option post :=
  option_map (fun r => Post (Args (left_ins r)) (Args (right_ins r)) (U (new_out r)) (U (post_map r))) q.

Local Abbreviation P' := unfold_plugs.
Local Abbreviation Q' := unfold_post.

Local Lemma unfold_args_app l r : Args (l ++ r) = Args l ++ Args r.
Proof. apply map_app. Qed.

Local Lemma unfold_ctx_app l r : Ctx (l ++ r) = Ctx l ++ Ctx r.
Proof. apply map_app. Qed.

Local Lemma unfold_stars n : Ctx (repeat star n) = repeat star n.
Proof. apply map_repeat. Qed.

Local Lemma unfold_plugs_app l r : P' (l ++ r) = P' l ++ P' r.
Proof. apply map_app. Qed.

Local Lemma unfold_plugs_repeat n : P' (repeat None n) = repeat None n.
Proof. apply map_repeat. Qed.

Local Lemma unfold_whisk_trivial ps q : trivial (P' ps) (Q' q) = trivial ps q.
Proof.
  assert (only_none : forall ps, forallb (fun p => match p with None => true | Some _ => false end) (P' ps) =
    forallb (fun p => match p with None => true | Some _ => false end) ps).
  { intro plugs. induction plugs as [|[p|] plugs IH]; [reflexivity|reflexivity|exact IH]. }
  unfold trivial. now rewrite only_none; destruct q.
Qed.

Local Lemma unfold_plug_obs ps o : plug_obs o (P' ps) = plug_obs o ps.
Proof.
  induction ps as [|[[Xs t]|] ps IH] in o |- *; cbn [unfold_plugs map option_map plug_obs]; [reflexivity| |].
  - fold (P' ps). unfold unfold_args. now rewrite length_map, IH.
  - fold (P' ps). now rewrite IH.
Qed.

Local Lemma unfold_generic_plug_obs ps o :
  let '(D, qs, _) := plug_obs o ps in Ctx D = D /\ P' qs = qs.
Proof.
  induction ps as [|[[Xs t]|] ps IH] in o |- *; cbn [plug_obs]; [now split| |].
  - specialize (IH (o + length Xs)). destruct (plug_obs (o + length Xs) ps) as [[D qs] next].
    destruct IH as [types plugs]. split.
    + now rewrite unfold_ctx_app, unfold_stars, types.
    + cbn [unfold_plugs map option_map]. fold (P' qs). now rewrite unfold_vs, plugs.
  - specialize (IH o). destruct (plug_obs o ps) as [[D qs] next].
    destruct IH as [types plugs]. split; [exact types|].
    cbn [unfold_plugs map option_map]. fold (P' qs). now rewrite plugs.
Qed.

Local Lemma unfold_generic_plug_maps qs o i : P' qs = qs ->
  let '(D, rs, _) := plug_maps o i qs in Ctx D = D /\ P' rs = rs.
Proof.
  induction qs as [|[[Xs t]|] qs IH] in o, i |- *; intro stable;
    cbn [plug_maps]; [now split| |].
  - change (Some (Args Xs, U t) :: P' qs = Some (Xs, t) :: qs) in stable.
    injection stable as ins _ rest.
    specialize (IH (S o) (S i) rest). destruct (plug_maps (S o) (S i) qs) as [[D rs] next].
    destruct IH as [types plugs]. split.
    + change (maps (Args Xs) (var i) :: Ctx D = maps Xs (var i) :: D). now rewrite ins, types.
    + change (Some (Args Xs, var o) :: P' rs = Some (Xs, var o) :: rs). now rewrite ins, plugs.
  - change (None :: P' qs = None :: qs) in stable. injection stable as rest.
    specialize (IH o (S i) rest). destruct (plug_maps o (S i) qs) as [[D rs] next].
    destruct IH as [types plugs]. split; [exact types|].
    change (None :: P' rs = None :: rs). now rewrite plugs.
Qed.

Local Lemma unfold_plug_ob_args ps : plug_ob_args (P' ps) = Args (plug_ob_args ps).
Proof.
  induction ps as [|[[Xs t]|] ps IH]; try exact IH; [reflexivity|].
  change (Args Xs ++ plug_ob_args (P' ps) = Args (Xs ++ plug_ob_args ps)).
  now rewrite unfold_args_app, IH.
Qed.

Local Lemma unfold_plug_map_args ps : plug_map_args (P' ps) = Args (plug_map_args ps).
Proof.
  induction ps as [|[[Xs t]|] ps IH]; try exact IH; [reflexivity|].
  change (U t :: plug_map_args (P' ps) = U t :: Args (plug_map_args ps)). now rewrite IH.
Qed.

Local Lemma unfold_face_args H : face_args (H' H) = Args (face_args H).
Proof.
  destruct H as [dom g fs]. unfold face_args, unfold_hom. cbn [faces].
  induction fs as [|[[k t] u] fs IH]; [reflexivity|].
  change (U t :: U u :: flat_map (fun '(_, v, w) => [v; w]) (map B' fs) =
    U t :: U u :: Args (flat_map (fun '(_, v, w) => [v; w]) fs)). now rewrite IH.
Qed.

Lemma unfold_output H : output (H' H) = U (output H).
Proof. now destruct H as [[[Xs Z]|] g fs]. Qed.

Lemma unfold_map_cel Xs Z f : C' (map_cel Xs Z f) = map_cel (Args Xs) (U Z) (U f).
Proof. reflexivity. Qed.

Local Lemma unfold_args_length ts : length (Args ts) = length ts.
Proof. apply length_map. Qed.

Local Lemma unfold_inputs_length H : length (inputs (H' H)) = length (inputs H).
Proof. rewrite unfold_inputs. apply length_map. Qed.

Local Lemma unfold_flat_ins Xs ps : flat_ins (Args Xs) (P' ps) = Args (flat_ins Xs ps).
Proof.
  induction Xs as [|X Xs IH] in ps |- *; destruct ps as [|[[Ws p]|] ps]; try reflexivity.
  - change (Args Ws ++ flat_ins (Args Xs) (P' ps) = Args (Ws ++ flat_ins Xs ps)).
    now rewrite unfold_args_app, IH.
  - change (U X :: flat_ins (Args Xs) (P' ps) = U X :: Args (flat_ins Xs ps)). now rewrite IH.
Qed.

Local Lemma unfold_whisk_hom up up' ps q H :
  (forall i t, U (up i t) = up' i (U t)) ->
  H' (whisk_hom up ps q H) = whisk_hom up' (P' ps) (Q' q) (H' H).
Proof.
  intro under. unfold whisk_hom. rewrite unfold_dim, unfold_inputs, unfold_output, unfold_flat_ins.
  assert (gap : length (flat_ins (firstn (gap_of H) (Args (inputs H))) (firstn (gap_of H) (P' ps))) =
    length (flat_ins (firstn (gap_of H) (inputs H)) (firstn (gap_of H) ps))).
  { unfold unfold_args, unfold_plugs. rewrite !firstn_map.
    change (length (flat_ins (Args (firstn (gap_of H) (inputs H))) (P' (firstn (gap_of H) ps))) =
      length (flat_ins (firstn (gap_of H) (inputs H)) (firstn (gap_of H) ps))).
    rewrite unfold_flat_ins. apply length_map. }
  change (gap_of (H' H)) with (gap_of H). rewrite gap.
  cbn [unfold_hom base_of gap_of faces]. apply (f_equal3 Hom).
  - destruct q as [[Xs Ys Z t]|]; [|reflexivity].
    change (Some (Args (Xs ++ flat_ins (inputs H) ps ++ Ys), U Z) =
      Some (Args Xs ++ Args (flat_ins (inputs H) ps) ++ Args Ys, U Z)).
    now rewrite !unfold_args_app.
  - destruct (faces H), q as [[Xs Ys Z t]|]; try reflexivity.
    cbn [unfold_post option_map left_ins]. unfold unfold_args. now rewrite length_map.
  - cbn [faces]. rewrite combine_map_right, !map_map. apply map_ext.
    intros [i [[k t] u]]. cbn [unfold_face]. now rewrite !under.
Qed.

Local Definition whisk_generic H o := Hom (base_of (generic 0 H)) (gap_of (generic 0 H))
  (map (fun p : nat * (kind * tm * tm) =>
      (fst (fst (snd p)), var (o + 2 * fst p), var (o + 2 * fst p + 1)))
    (combine (seq 0 (dim H)) (faces H))).

Local Lemma unfold_whisk_generic_shape H o : whisk_generic (H' H) o = whisk_generic H o.
Proof.
  unfold whisk_generic. rewrite unfold_generic_shape, unfold_dim. apply (f_equal (Hom _ _)).
  change (faces (H' H)) with (map B' (faces H)).
  rewrite combine_map_right, map_map. apply map_ext. now intros [i [[k s] t]].
Qed.

Local Lemma unfold_whisk_generic_fixed H o : H' (whisk_generic H o) = whisk_generic H o.
Proof.
  unfold whisk_generic, unfold_hom. cbn [base_of gap_of faces].
  assert (base_fixed : option_map (fun '(Xs, Z) => (Args Xs, U Z)) (base_of (generic 0 H)) = base_of (generic 0 H))
    by exact (f_equal base_of (unfold_generic_fixed h b 0 H)).
  rewrite base_fixed. apply (f_equal (Hom _ _)).
  rewrite map_map. apply map_ext. now intros [i [[k s] t]].
Qed.

Local Lemma unfold_numbered_context G ns : H' G = G ->
  Ctx (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) ns) =
  flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) ns.
Proof.
  intro stable. induction ns as [|n ns IH]; [reflexivity|].
  change (T (ty_of (upto n G)) :: T (ty_of (upto n G)) ::
    Ctx (flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) ns) =
    ty_of (upto n G) :: ty_of (upto n G) :: flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) ns).
  now rewrite unfold_ty_of, unfold_upto, stable, IH.
Qed.

Local Lemma unfold_numbered_map left width middle right width' target :
  T (maps (vs left width ++ [var middle] ++ vs right width') (var target)) =
  maps (vs left width ++ [var middle] ++ vs right width') (var target).
Proof.
  change (maps (Args (vs left width ++ [var middle] ++ vs right width')) (var target) =
    maps (vs left width ++ [var middle] ++ vs right width') (var target)).
  now rewrite !unfold_args_app, !unfold_vs.
Qed.

Theorem unfold_whisk_fuel fuel ps q c : C' (whisk_ fuel ps q c) = whisk_ fuel (P' ps) (Q' q) (C' c).
Proof.
  induction fuel as [|fuel IH] in ps, q, c |- *.
  { cbn [whisk_]. rewrite unfold_whisk_trivial. now destruct (trivial ps q). }
  destruct c as [H t]. cbn [whisk_]. rewrite unfold_whisk_trivial.
  destruct (trivial ps q); [reflexivity|].
  set (whole := fun ps q H => whisk_hom (fun i s => term (whisk_ fuel ps q (Cel (upto i H) s))) ps q H).
  assert (translate : forall ps q H, H' (whole ps q H) = whole (P' ps) (Q' q) (H' H)).
  { intros p r K. unfold whole. apply unfold_whisk_hom. intros i s.
    rewrite <- unfold_upto. exact (f_equal term (IH p r (Cel (upto i K) s))). }
  change (C' (Cel H t)) with (Cel (H' H) (U t)). cbn [hom_of term].
  assert (nothing : trivial (P' ps) None = trivial ps None) by exact (unfold_whisk_trivial ps None).
  rewrite nothing.
  assert (inspect : (if trivial ps None then faces (H' H) else [dface]) =
    map B' (if trivial ps None then faces H else [dface])) by (now destruct (trivial ps None)).
  rewrite inspect. destruct (if trivial ps None then faces H else [dface]) as [|face fs];
    destruct q as [[Xs Ys Z f]|]; cbn [map option_map unfold_post left_ins right_ins new_out post_map].
  1: { rewrite IH, !unfold_plugs_app, !unfold_plugs_repeat, unfold_inputs, unfold_output.
    change (C' (Cel (Hom (Some (Xs ++ [output H] ++ Ys, Z)) 0 []) f))
      with (C' (map_cel (Xs ++ [output H] ++ Ys) Z f)).
    rewrite unfold_map_cel, !unfold_args_app. unfold unfold_args. now rewrite !length_map. }
  all: rewrite unfold_inputs_length, unfold_plug_obs.

  all: pose proof (unfold_generic_plug_obs ps (S (length (inputs H)))) as observed.
  all: destruct (plug_obs (S (length (inputs H))) ps) as [[D1 qs] o1].
  all: destruct observed as [D1_fixed qs_fixed].
  all: rewrite ?unfold_args_length.
  all: match goal with fixed : P' ?qs = ?qs |- context [plug_maps ?o2 0 ?qs] =>
    pose proof (unfold_generic_plug_maps qs o2 0 fixed) as mapped;
    destruct (plug_maps o2 0 qs) as [[D3 rs] o3]; destruct mapped as [D3_fixed rs_fixed] end.
  all: repeat match goal with
    | |- context [map (fun p : nat * (kind * tm * tm) => (_, var (?o + 2 * fst p), _))
        (combine (seq 0 (dim ?K)) (faces ?K))] => progress fold (whisk_generic K o)
    end.
  all: repeat match goal with
    | |- context [whisk_hom (fun i s => term (whisk_ ?fuel ?ps ?q (Cel (upto i ?K) s))) ?ps ?q ?K] =>
      progress fold (whole ps q K)
    end.
  all: rewrite unfold_whisk_generic_shape, unfold_dim.
  all: lazymatch goal with
    | |- C' (Cel ?L ?x) = Cel ?R ?y => change (Cel (H' L) (U x) = Cel R y)
    end.
  all: apply (f_equal2 Cel); [apply translate|].
  all: rewrite unfold_gencoh; apply (f_equal3 gencoh).
  all: try solve [rewrite !unfold_ctx_app, !unfold_stars, D1_fixed, D3_fixed;
    rewrite ?unfold_numbered_context by apply unfold_whisk_generic_fixed;
    cbn [unfold_ctx map]; now rewrite ?unfold_ty_of, ?unfold_whisk_generic_fixed, ?unfold_numbered_map].
  all: try solve [rewrite unfold_ty_of, translate, rs_fixed, unfold_whisk_generic_fixed;
    cbn [unfold_post option_map left_ins right_ins new_out post_map]; now rewrite ?unfold_vs].
  all: try solve [rewrite !unfold_args_app, <- unfold_inputs, <- unfold_face_args,
    <- unfold_plug_ob_args, <- unfold_plug_map_args;
    change (Args [output H]) with [U (output H)]; now rewrite <- unfold_output].
Qed.

Theorem unfold_whisk ps q c : C' (whisk ps q c) = whisk (P' ps) (Q' q) (C' c).
Proof.
  unfold whisk. change (dim (hom_of (C' c))) with (dim (H' (hom_of c))).
  rewrite unfold_dim. apply unfold_whisk_fuel.
Qed.

Lemma unfold_pre X t c : C' (pre X t c) = pre (U X) (U t) (C' c).
Proof. apply unfold_whisk. Qed.

Lemma unfold_postc c Z f : C' (postc c Z f) = postc (C' c) (U Z) (U f).
Proof. apply unfold_whisk. Qed.
End Whisk.
