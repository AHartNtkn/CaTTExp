(* Generators and values use only the declared names, including after substitution into a nested coherence. *)
From CaTTExp.Kernel Require Import Coherence.

Inductive supported (xs : list nat) : gcell -> Prop :=
| supported_edge X : In X xs -> supported xs (GE X)
| supported_node c Gs : In c xs -> Forall (supported xs) Gs -> supported xs (GN c Gs).

Scheme piece_ind_mut := Induction for piece Sort Prop
with pieces_ind_mut := Induction for pieces Sort Prop.
Combined Scheme piece_pieces_ind from piece_ind_mut, pieces_ind_mut.

Lemma pieces_supported D xs :
  (forall G ins Z, piece D xs G ins Z -> supported xs G) /\
  (forall Gs ins Zs, pieces D xs Gs ins Zs -> Forall (supported xs) Gs).
Proof.
  apply piece_pieces_ind; intros; constructor; assumption.
Qed.

Lemma map_supported D xs Xs Z z : is_map D xs Xs Z z -> Forall (supported xs) z.
Proof.
  intros (G & -> & part & _). constructor; [|constructor].
  eapply (proj1 (pieces_supported D xs)); exact part.
Qed.

Lemma cell_supported D xs g Xs Z n a b z : is_cell D xs g Xs Z n a b z -> Forall (supported xs) z.
Proof.
  intros (_ & _ & parts & _). induction parts as [|G Gs [part _] _ IH]; constructor; [|exact IH].
  eapply (proj1 (pieces_supported D xs)); exact part.
Qed.

Local Lemma gcell_ind_nested (P : gcell -> Prop) : (forall X, P (GE X)) ->
  (forall c Gs, Forall P Gs -> P (GN c Gs)) -> forall G, P G.
Proof.
  intros edge node. fix IH 1. intros [X|c Gs]; [apply edge|apply node].
  revert Gs. fix all 1. intros [|G Gs]; constructor; [apply IH|apply all].
Qed.

Local Fixpoint graft_args (Gs Ks : list gcell) : list gcell * list gcell := match Gs with
  | [] => ([], Ks)
  | G :: Gs => let '(G, Ks) := graft G Ks in let '(Gs, Ks) := graft_args Gs Ks in (G :: Gs, Ks)
  end.

Local Lemma graft_supported xs G : supported xs G -> forall Ks, Forall (supported xs) Ks ->
  supported xs (fst (graft G Ks)) /\ Forall (supported xs) (snd (graft G Ks)).
Proof.
  induction G as [X|c Gs IH] using gcell_ind_nested.
  - intros edge Ks args. destruct Ks; inversion args; cbn; auto.
  - intros H Ks args. inversion H as [|? ? inside children]; subst.
    assert (result : Forall (supported xs) (fst (graft_args Gs Ks)) /\
                     Forall (supported xs) (snd (graft_args Gs Ks))).
    { clear H. revert Ks args children. induction IH as [|G Gs graft_one _ graft_tail]; intros Ks args children.
      - cbn. auto.
      - inversion children as [|? ? child tail]; subst.
        specialize (graft_one child Ks args). cbn [graft_args]. destruct (graft G Ks) as [G' Ks'].
        destruct graft_one as [supported_G' supported_Ks'].
        specialize (graft_tail Ks' supported_Ks' tail). destruct (graft_args Gs Ks') as [Gs' Ks''].
        destruct graft_tail as [supported_Gs' supported_Ks'']; cbn in *. auto. }
    cbn [graft]. fold graft_args.
    destruct (graft_args Gs Ks) as [Gs' Ks']; cbn in result. destruct result as [supported_Gs' supported_Ks'].
    split; [now constructor|exact supported_Ks'].
Qed.

Local Lemma image_args_supported xs (rows : list (list gcell)) : Forall (Forall (supported xs)) rows ->
  Forall (Forall (supported xs))
    (fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]] rows).
Proof.
  induction 1 as [|Ks rows choices _ IH]; cbn.
  - repeat constructor.
  - apply Forall_forall. intros args inside. apply in_flat_map in inside as (K & in_Ks & in_args).
    apply in_map_iff in in_args as (Kss & <- & in_Kss). constructor.
    + rewrite Forall_forall in choices. now apply choices.
    + rewrite Forall_forall in IH. now apply IH.
Qed.

Local Lemma image_supported xs ys v G : supported xs G ->
  (forall x, In x xs -> Forall (supported ys) (v x)) -> Forall (supported ys) (image v G).
Proof.
  induction G as [X|c Gs IH] using gcell_ind_nested; intros Hg Hv.
  - inversion Hg; now apply Hv.
  - inversion Hg as [|? ? inside children]; subst.
    assert (images : Forall (Forall (supported ys)) (map (image v) Gs)).
    { apply Forall_map, Forall_forall. intros G in_Gs.
      rewrite Forall_forall in IH, children.
      apply IH; [exact in_Gs|now apply children|exact Hv]. }
    pose proof (image_args_supported ys _ images) as args.
    cbn [image]. apply Forall_forall. intros G in_image.
    apply in_flat_map in in_image as (H & in_value & in_grafts).
    apply in_map_iff in in_grafts as (Ks & <- & in_args).
    pose proof (Hv c inside) as values. rewrite Forall_forall in values, args.
    exact (proj1 (graft_supported ys H (values H in_value) Ks (args Ks in_args))).
Qed.

Scheme value_of_ind_mut := Induction for value_of Sort Prop
with the_cell_ind_mut := Induction for the_cell Sort Prop.
Combined Scheme value_the_cell_ind from value_of_ind_mut, the_cell_ind_mut.

Theorem values_supported :
  (forall D xs t z, value_of D xs t z -> Forall (supported xs) z) /\
  (forall D xs A z, the_cell D xs A z -> Forall (supported xs) z).
Proof.
  apply value_the_cell_ind.
  - intros D xs X inside _. repeat constructor. exact inside.
  - intros D xs c Xs Y inside inputs _ _ _. constructor; [|constructor].
    constructor; [exact inside|]. apply Forall_map. induction inputs; constructor; [now constructor|assumption].
  - intros D xs Θ A s st z v _ _ source _ args.
    apply Forall_forall. intros G inside. apply in_flat_map in inside as (H & in_z & in_image).
    rewrite Forall_forall in source.
    pose proof (image_supported _ _ v H (source H in_z) args) as images.
    rewrite Forall_forall in images. now apply images.
  - intros D xs Xs Z z [map _]. now apply (map_supported D xs Xs Z).
  - intros D xs g A t u Xs Z a b z _ _ _ _ _ [cell _]. now apply (cell_supported D xs g Xs Z (S (levels A)) a b).
  - intros. constructor.
Qed.

Corollary contracted_cells_supported Θ st A z : the_cell (now Θ st) (rest st) (sub_ty (kappa st) A) z ->
  Forall (supported (rest st)) z.
Proof. apply (proj2 values_supported). Qed.
