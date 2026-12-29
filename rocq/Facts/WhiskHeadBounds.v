(* Whiskering only uses the operation heads of the cell and the supplied maps. *)
From CaTTExp.Kernel Require Import Named.
From CaTTExp.Facts Require Import OperationHeadBounds NamedHeadBounds.

Definition bounded_plug n (p : option (list tm * tm)) :=
  match p with None => True | Some (Ws, f) => bounded_terms n Ws /\ term_head_bound f <= n end.

Definition bounded_plugs n := Forall (bounded_plug n).

Definition bounded_post n (q : option post) :=
  match q with
  | None => True
  | Some r => bounded_terms n (left_ins r) /\ bounded_terms n (right_ins r) /\
      term_head_bound (new_out r) <= n /\ term_head_bound (post_map r) <= n
  end.

Local Lemma bounded_flat_ins n Xs ps :
  bounded_terms n Xs -> bounded_plugs n ps -> bounded_terms n (flat_ins Xs ps).
Proof.
  revert Xs. induction ps as [|p ps IH]; intros [|X Xs] ins plugs; cbn [flat_ins].
  - constructor.
  - exact ins.
  - constructor.
  - destruct p as [[Ws f]|]; cbn [flat_ins].
    + apply Forall_app. split.
      * exact (Logic.proj1 (Forall_inv plugs)).
      * apply IH; [exact (Forall_inv_tail ins)|exact (Forall_inv_tail plugs)].
    + constructor; [exact (Forall_inv ins)|].
      apply IH; [exact (Forall_inv_tail ins)|exact (Forall_inv_tail plugs)].
Qed.

Local Lemma bounded_plug_args n ps :
  bounded_plugs n ps -> bounded_terms n (plug_ob_args ps) /\ bounded_terms n (plug_map_args ps).
Proof.
  induction 1 as [|p ps head tail [obs maps]]; [split; constructor|].
  destruct p as [[Ws f]|]; [|exact (conj obs maps)].
  destruct head as [sources t].
  split.
  - change (bounded_terms n (Ws ++ plug_ob_args ps)). now apply Forall_app.
  - change (bounded_terms n (f :: plug_map_args ps)). now constructor.
Qed.

Local Lemma bounded_none_plugs n k : bounded_plugs n (repeat None k).
Proof. induction k; constructor; [exact I|exact IHk]. Qed.

Local Lemma bounded_plug_obs n ps offset :
  let '(D, qs, _) := plug_obs offset ps in bounded_types n D /\ bounded_plugs n qs.
Proof.
  revert offset. induction ps as [|p ps IH]; intros offset; [split; constructor|].
  destruct p as [[Ws f]|]; cbn [plug_obs].
  - specialize (IH (offset + length Ws)). destruct (plug_obs (offset + length Ws) ps) as [[D qs] finish].
    destruct IH as [types plugs]. split.
    + apply Forall_app. split; [apply bounded_stars|exact types].
    + constructor; [split; [apply bounded_vs|apply bounded_var]|exact plugs].
  - specialize (IH offset). destruct (plug_obs offset ps) as [[D qs] finish].
    destruct IH as [types plugs]. split; [exact types|now constructor].
Qed.

Local Lemma bounded_plug_maps n qs offset i :
  bounded_plugs n qs ->
  let '(D, next, _) := plug_maps offset i qs in bounded_types n D /\ bounded_plugs n next.
Proof.
  revert offset i. induction qs as [|q qs IH]; intros offset i known; [split; constructor|].
  destruct q as [[Ws f]|]; cbn [plug_maps].
  - specialize (IH (S offset) (S i) (Forall_inv_tail known)).
    destruct (plug_maps (S offset) (S i) qs) as [[D next] finish].
    destruct IH as [types plugs]. destruct (Forall_inv known) as [sources _].
    split.
    + constructor; [apply bounded_maps; split; [exact sources|apply bounded_var]|exact types].
    + constructor; [split; [exact sources|apply bounded_var]|exact plugs].
  - specialize (IH offset (S i) (Forall_inv_tail known)).
    destruct (plug_maps offset (S i) qs) as [[D next] finish].
    destruct IH as [types plugs]. split; [exact types|now constructor].
Qed.

Local Lemma bounded_whisk_hom n up ps q H :
  bounded_plugs n ps -> bounded_post n q -> bounded_hom n H ->
  (forall i s, term_head_bound s <= n -> bounded_hom n (upto i H) -> term_head_bound (up i s) <= n) ->
  bounded_hom n (whisk_hom up ps q H).
Proof.
  intros plugs post shape rise.
  destruct shape as [sources [out faces_bound]].
  pose proof (bounded_flat_ins n _ _ sources plugs) as flat.
  unfold whisk_hom, bounded_hom. cbn [inputs output faces base_of].
  split.
  - destruct q as [r|]; [|exact flat].
    destruct post as (left & right & _). apply Forall_app; split; [exact left|now apply Forall_app].
  - split.
    + destruct q as [r|]; [|exact out]. exact (Logic.proj1 (Logic.proj2 (Logic.proj2 post))).
    + apply Forall_map, Forall_forall. intros [i [[k s] t]] inside.
      apply in_combine_r in inside. rewrite Forall_forall in faces_bound.
      destruct (faces_bound _ inside) as [s_bound t_bound]. split; apply rise; try assumption;
        apply bounded_upto; exact (conj sources (conj out (Logic.proj2 (Forall_forall _ _) faces_bound))).
Qed.

Local Lemma bounded_whisk_generic n H offset :
  bounded_hom n (Hom (base_of (generic 0 H)) (gap_of (generic 0 H))
    (map (fun p => (fst (fst (snd p)), var (offset + 2 * fst p), var (offset + 2 * fst p + 1)))
      (combine (seq 0 (dim H)) (faces H)))).
Proof.
  destruct (bounded_generic n 0 H) as [sources [out _]].
  split; [exact sources|]. split; [exact out|].
  apply Forall_map, Forall_forall. intros. split; apply bounded_var.
Qed.

Lemma bounded_whisk_fuel n fuel ps q c :
  bounded_plugs n ps -> bounded_post n q -> bounded_cel n c -> bounded_cel n (whisk_ fuel ps q c).
Proof.
  revert ps q c. induction fuel as [|fuel IH]; intros ps q [H t] plugs post [shape t_bound];
    cbn [whisk_ hom_of term]; destruct (trivial ps q); try exact (conj shape t_bound).
  assert (whole_bound : forall ps q H, bounded_plugs n ps -> bounded_post n q -> bounded_hom n H ->
     bounded_hom n (whisk_hom (fun i s => term (whisk_ fuel ps q (Cel (upto i H) s))) ps q H)).
  { intros p r K p_bound r_bound K_bound. apply bounded_whisk_hom; try assumption.
    intros i s s_bound prefix.
    exact (Logic.proj2 (IH p r (Cel (upto i K) s) p_bound r_bound (conj prefix s_bound))). }
  destruct (if trivial ps None then faces H else [dface]) as [|face faces_left];
    destruct q as [r|].
  1: { destruct shape as [sources [out faces_bound]].
    destruct post as (left & right & new_target & map_bound).
    apply IH.
    - apply Forall_app. split; [apply bounded_none_plugs|].
      constructor; [exact (conj sources t_bound)|apply bounded_none_plugs].
    - exact I.
    - split; [|exact map_bound]. split.
      + apply Forall_app. split; [exact left|now constructor].
      + split; [exact new_target|constructor]. }
  all: pose proof (bounded_plug_obs n ps (S (length (inputs H)))) as prepared.
  all: destruct (plug_obs (S (length (inputs H))) ps) as [[D1 qs] o1].
  all: destruct prepared as [D1_bound qs_bound].
  all: match goal with |- context [plug_maps ?offset 0 ?prepared_plugs] =>
    pose proof (bounded_plug_maps n prepared_plugs offset 0 qs_bound) as mapped;
    destruct (plug_maps offset 0 prepared_plugs) as [[D3 next] o3];
    destruct mapped as [D3_bound next_bound] end.
  all: split; [now apply whole_bound|].
  all: apply bounded_gencoh.
  all: try solve [apply bounded_ty_of, whole_bound; [exact next_bound| |apply bounded_whisk_generic];
    cbn [bounded_post left_ins right_ins new_out post_map];
    split; [apply bounded_vs|]; split; [apply bounded_vs|]; split; apply bounded_var].
  all: try solve [apply bounded_ty_of, whole_bound; [exact next_bound|exact I|apply bounded_whisk_generic]].
  all: try solve [repeat (apply Forall_app; split);
    try solve [constructor | assumption | apply bounded_stars |
      apply bounded_numbered_types, bounded_whisk_generic |
      constructor; [apply bounded_ty_of, bounded_whisk_generic|constructor] |
      constructor; [apply bounded_maps; split;
        [apply Forall_app; split; [apply bounded_vs|constructor; [apply bounded_var|apply bounded_vs]]|apply bounded_var]
      |constructor]]].
  all: destruct shape as [sources [out faces_bound]];
    destruct (bounded_plug_args n ps plugs) as [objects maps].
  all: try destruct post as (left & right & out_r & map_r).
  all: repeat (apply Forall_app; split);
    try solve [assumption | now constructor | apply bounded_face_args; exact (conj sources (conj out faces_bound))].
Qed.

Lemma bounded_whisk n ps q c :
  bounded_plugs n ps -> bounded_post n q -> bounded_cel n c -> bounded_cel n (whisk ps q c).
Proof. apply bounded_whisk_fuel. Qed.
