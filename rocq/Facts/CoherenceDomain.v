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

Local Lemma flat_map_permutation_on {A B} (f g : A -> list B) xs :
  (forall x, In x xs -> Permutation (f x) (g x)) ->
  Permutation (flat_map f xs) (flat_map g xs).
Proof.
  induction xs as [|x xs IH]; intros same; cbn [flat_map]; [reflexivity|].
  apply Permutation_app.
  - apply same. now left.
  - apply IH. intros y inside. apply same. now right.
Qed.

Local Definition image_choices (rows : list (list gcell)) : list (list gcell) :=
  fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]] rows.

Local Lemma image_choices_permutation rows rows' :
  Forall2 (@Permutation gcell) rows rows' -> Permutation (image_choices rows) (image_choices rows').
Proof.
  induction 1 as [|left right rows rows' heads _ tails]; [reflexivity|].
  change (Permutation (flat_map (fun G => map (cons G) (image_choices rows)) left)
    (flat_map (fun G => map (cons G) (image_choices rows')) right)).
  transitivity (flat_map (fun G => map (cons G) (image_choices rows)) right).
  - now apply Permutation_flat_map.
  - apply flat_map_permutation_on. intros G _. now apply Permutation_map.
Qed.

Lemma image_permutation names v v' G :
  supported names G ->
  (forall x, In x names -> Permutation (v x) (v' x)) ->
  Permutation (image v G) (image v' G).
Proof.
  induction G as [X|c Gs IH] using gcell_ind_nested; intros support agrees.
  - inversion support. now apply agrees.
  - inversion support as [|? ? declared children]; subst.
    assert (rows : Forall2 (@Permutation gcell) (map (image v) Gs) (map (image v') Gs)).
    { clear support. induction IH as [|G Gs compare _ compare_tail]; [constructor|].
      inversion children as [|? ? child tail]; subst. cbn [map]. constructor.
      - now apply compare.
      - now apply compare_tail. }
    pose proof (image_choices_permutation _ _ rows) as choices.
    change (Permutation
      (flat_map (fun H => map (fun Ks => fst (graft H Ks)) (image_choices (map (image v) Gs))) (v c))
      (flat_map (fun H => map (fun Ks => fst (graft H Ks)) (image_choices (map (image v') Gs))) (v' c))).
    transitivity
      (flat_map (fun H => map (fun Ks => fst (graft H Ks)) (image_choices (map (image v) Gs))) (v' c)).
    + apply Permutation_flat_map. now apply agrees.
    + apply flat_map_permutation_on. intros H _. now apply Permutation_map.
Qed.

Theorem image_chain_permutation names v v' z z' :
  Forall (supported names) z -> Permutation z z' ->
  (forall x, In x names -> Permutation (v x) (v' x)) ->
  Permutation (flat_map (image v) z) (flat_map (image v') z').
Proof.
  intros supported_chain same agrees.
  transitivity (flat_map (image v') z).
  - apply flat_map_permutation_on. rewrite Forall_forall in supported_chain.
    intros G inside. eapply image_permutation; [now apply supported_chain|exact agrees].
  - now apply Permutation_flat_map.
Qed.

Lemma exactly_one_cell_permute_endpoints D xs g Xs Z n a b a' b' z :
  Permutation a a' -> Permutation b b' ->
  exactly_one (is_cell D xs g Xs Z n a b) z ->
  exactly_one (is_cell D xs g Xs Z n a' b') z.
Proof.
  intros left right [formed unique].
  assert (same : forall w, is_cell D xs g Xs Z n a b w <-> is_cell D xs g Xs Z n a' b' w).
  { intros w. unfold is_cell. now rewrite left, right. }
  split.
  - now apply same.
  - intros w other. apply unique. now apply same.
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
