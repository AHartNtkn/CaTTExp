(* Scope of built-in operation types and of a well-formed opaque registry. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope RuleResultScope RuleScope ScopeTraversal Substitution.
Import ListNotations.

(* Computing in bool keeps the proof of each closed check small. *)
Local Fixpoint scope_bindings_b {A} (width : list A -> nat)
    (check : nat -> A -> bool) n xs := match xs with
  | [] => true
  | x :: xs => check (width xs + n) x && scope_bindings_b width check n xs
  end.
Local Definition scope_faces_b (check : nat -> tm -> bool) n :=
  forallb (fun '(t, u) => check n t && check n u).

Local Fixpoint sc_ty n A := match A with
  | star => true
  | maps Xs Z => forallb (sc_tm n) Xs && sc_tm n Z
  | cell _ _ A t u => sc_ty n A && sc_tm n t && sc_tm n u
  end
with sc_tm n t := match t with
  | var i => i <? n
  | coh D A s => scope_bindings_b (@length ty) sc_ty 0 D &&
      sc_ty (length D) A && forallb (sc_tm n) s
  | op _ s => forallb (sc_tm n) s
  | con E C p e => sc_tel n E && sc_ty (tel_size E+n) C &&
      sc_tm n p && forallb (sc_tm n) e
  | conb E C p => sc_tel n E && sc_ty (tel_size E+n) C && sc_tm n p
  | inv _ _ A x y t s s' l r => sc_ty n A && sc_tm n x && sc_tm n y &&
      sc_tm n t && sc_tm n s && sc_tm n s' && sc_tm n l && sc_tm n r
  | gen P _ => sc_sg n P
  | lft P s _ => sc_sg n P && forallb (sc_tm n) s
  | arr Xs Ys Z bs p q r _ => forallb (sc_tm n) Xs && forallb (sc_tm n) Ys &&
      sc_tm n Z && scope_faces_b sc_tm n bs && sc_tm n p && sc_tm n q && sc_tm n r
  | res _ A C Ws t _ => sc_tm n A && sc_tm n C && forallb (sc_tm n) Ws && sc_tm n t
  end
with sc_tel n E := match E with
  | ePt _ _ A u => sc_ty n A && sc_tm n u
  | eLift P s | eMor P s => sc_sg n P && forallb (sc_tm n) s
  | eArr Xs Ys Z bs p q r => forallb (sc_tm n) Xs && forallb (sc_tm n) Ys &&
      sc_tm n Z && scope_faces_b sc_tm n bs && sc_tm n p && sc_tm n q && sc_tm n r
  | eRes _ A C Ws t => sc_tm n A && sc_tm n C && forallb (sc_tm n) Ws && sc_tm n t
  end
with sc_sg n P := match P with
  | Sg _ es => scope_bindings_b (total entry_size) sc_entry n es
  end
with sc_entry n e := match e with
  | carrier | el _ _ => true
  | proj B => sc_tm n B
  | field A _ => sc_ty n A
  | over w | over_cell_first w _ => sc_tm n w
  | over_value w _ | over_value_first w _ => sc_value n w
  | over_cell w c i _ => sc_tm n w && sc_tm n c && forallb (sc_tm n) i
  | star_cell _ F G _ bs | star_cell_first F G _ bs =>
      sc_value n F && sc_value n G && scope_faces_b sc_tm n bs
  end
with sc_value n w := match w with
  | pulled X t N F => sc_tm n X && sc_tm n t && sc_tm n N && sc_fam n F
  | itself N F => sc_tm n N && sc_fam n F
  | structure Z P => sc_tm n Z && sc_sg n P
  end
with sc_fam n F := match F with
  | Fam _ _ G => forallb (sc_tm n) G
  | Val w => sc_value n w
  end.

Local Lemma scope_list_sound {A} (check : nat -> A -> bool) scope n xs :
  list_all A (fun x => forall d, check d x = true -> scope d x) xs ->
  forallb (check n) xs = true -> scoped_all (scope n) xs.
Proof.
  intros all. induction all; cbn [forallb scoped_all]; [intros; exact I|].
  rewrite andb_true_iff. intros [head tail]. auto.
Qed.

Local Lemma scope_faces_sound n bs :
  list_all (tm * tm)
    (prod_all tm (fun t => forall d, sc_tm d t = true -> scoped_tm d t)
              tm (fun u => forall d, sc_tm d u = true -> scoped_tm d u)) bs ->
  scope_faces_b sc_tm n bs = true -> scoped_faces scoped_tm n bs.
Proof.
  intros all. induction all as [|b both bs tail IH].
  - intros. exact I.
  - destruct both as [t t_scope u u_scope].
    cbn [scope_faces_b scoped_faces forallb scoped_all].
    rewrite !andb_true_iff. intros [[t_checked u_checked] rest]. auto.
Qed.

Local Lemma scope_bindings_sound {A} (width : list A -> nat) check scope n xs :
  list_all A (fun x => forall d, check d x = true -> scope d x) xs ->
  scope_bindings_b width check n xs = true -> scoped_bindings width scope n xs.
Proof.
  intros all. induction all; cbn [scope_bindings_b scoped_bindings]; [intros; exact I|].
  rewrite andb_true_iff. intros [head tail]. auto.
Qed.

Local Lemma syntax_scope_sound :
  (forall A n, sc_ty n A = true -> scoped_ty n A) /\
  (forall t n, sc_tm n t = true -> scoped_tm n t) /\
  (forall E n, sc_tel n E = true -> scoped_tel n E) /\
  (forall P n, sc_sg n P = true -> scoped_sg n P) /\
  (forall e n, sc_entry n e = true -> scoped_entry n e) /\
  (forall w n, sc_value n w = true -> scoped_value n w) /\
  (forall F n, sc_fam n F = true -> scoped_fam n F).
Proof.
  apply syntax_ind; intros;
    cbn [sc_ty sc_tm sc_tel sc_sg sc_entry sc_value sc_fam
      scoped_ty scoped_tm scoped_tel scoped_sg scoped_entry scoped_value scoped_fam] in *;
    repeat rewrite andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; eauto using scope_list_sound, scope_faces_sound, scope_bindings_sound.
  now apply Nat.ltb_lt.
Qed.

Local Lemma signature_template_scope n d k es s :
  scoped_sg k (Sg d (fold_left (fun es e => record es
              (lower_entry (k + total entry_size es) e) :: es) es [])) ->
  length s = k -> scoped_args n s -> scoped_sg n (sig d k es s).
Proof.
  intros template width args.
  unfold sig, sig_with.
  change (scoped_tm n (sub (at_ (rev s)) (gen
    (Sg d (fold_left (fun es e => record es
      (lower_entry (k + total entry_size es) e) :: es) es [])) 0))).
  eapply substitute_tm_scope; [|exact template].
  intros i bound. apply scoped_args_nth.
  - now apply scoped_all_iff_Forall, Forall_rev, scoped_all_iff_Forall.
  - now rewrite length_rev, width.
Qed.

Local Lemma compose_map_scope n X Y Z f g :
  scoped_tm n X -> scoped_tm n Y -> scoped_tm n Z -> scoped_tm n f -> scoped_tm n g ->
  scoped_tm n (thenm X Y Z f g).
Proof.
  intros X_scope Y_scope Z_scope f_scope g_scope.
  split; [vm_compute; repeat constructor|].
  split; [vm_compute; repeat constructor|].
  change (scoped_args n [g; f; X; Z; Y]). cbn [scoped_args scoped_all]. tauto.
Qed.

Local Lemma object_congruence_scope n X Y c :
  scoped_tm n X -> scoped_tm n Y -> scoped_tm n c ->
  scoped_tm n (cong_T star X Y c).
Proof.
  intros X_scope Y_scope c_scope.
  split; [vm_compute; repeat constructor|].
  split; [vm_compute; repeat constructor|].
  change (scoped_args n [c; Y; X]). cbn [scoped_args scoped_all]. tauto.
Qed.

Local Lemma core_scope n X : scoped_tm n X -> scoped_tm n (core X).
Proof.
  intro X_scope. change (scoped_sg n (core_sg X)).
  unfold core_sg.
  eapply signature_template_scope; [|reflexivity|now split].
  destruct syntax_scope_sound as (_ & _ & _ & signature_scope & _).
  apply signature_scope.
  vm_compute. reflexivity.
Qed.

Local Lemma core_map_scope n X Y f :
  scoped_tm n X -> scoped_tm n Y -> scoped_tm n f -> scoped_tm n (core_map X Y f).
Proof.
  intros X_scope Y_scope f_scope.
  pose proof (core_scope n X X_scope) as src.
  pose proof (core_scope n Y Y_scope) as dst.
  change (scoped_sg n (core_sg X)) in src.
  change (scoped_sg n (core_sg Y)) in dst.
  split; [exact dst|].
  set (P := core_sg X) in *.
  change (scoped_sg n P /\ scoped_sg n P /\ scoped_sg n P /\ scoped_sg n P /\
    scoped_tm n (thenm (gen P 0) X Y (gen P 1) f) /\ scoped_sg n P /\ True).
  refine (conj src (conj src (conj src (conj src (conj _ (conj src I)))))).
  apply compose_map_scope; assumption.
Qed.

(* Elaborating a signature lowers each level in its own context. The source
   records filled in by the elaborator do not contribute to scope. *)
Local Fixpoint entry_levels_b n es := match es with
  | [] => true
  | e :: es => sc_entry n e && entry_levels_b (entry_size e + n) es
  end.

Local Lemma lowered_entry_scope n es e :
  scoped_entry n e -> scoped_entry n (record es (lower_entry n e)).
Proof.
  intro input.
  assert (lowered : scoped_entry n (lower_entry n e)).
  { apply (rename_entry_scope e n n (fun i => n - 1 - i)); [|exact input].
    intros i within. change (n - 1 - i < n). lia. }
  now destruct (lower_entry n e).
Qed.

Local Lemma recorded_entry_size n es e :
  entry_size (record es (lower_entry n e)) = entry_size e.
Proof.
  transitivity (entry_size (lower_entry n e)).
  - now destruct (lower_entry n e).
  - apply entry_size_tr.
Qed.

Local Lemma signature_level_template_scope k es acc :
  entry_levels_b (k + total entry_size acc) es = true ->
  scoped_bindings (total entry_size) scoped_entry k acc ->
  scoped_bindings (total entry_size) scoped_entry k
    (fold_left (fun es e => record es (lower_entry (k + total entry_size es) e) :: es) es acc).
Proof.
  revert acc. induction es as [|e es IH]; intros acc computed scoped; [exact scoped|].
  cbn [entry_levels_b fold_left] in *.
  apply andb_true_iff in computed as [head tail].
  apply IH.
  - cbn [total]. rewrite recorded_entry_size.
    replace (k + (entry_size e + total entry_size acc)) with (entry_size e + (k + total entry_size acc)) by lia.
    exact tail.
  - split; [|exact scoped].
    replace (total entry_size acc + k) with (k + total entry_size acc) by lia.
    apply lowered_entry_scope.
    destruct syntax_scope_sound as (_ & _ & _ & _ & entry_scope & _).
    now apply entry_scope.
Qed.

(* The source records computed by shortest carry no terms. *)
Local Opaque shortest.

Local Lemma image_signature_scope n G L g :
  scoped_tm n G -> scoped_tm n L -> scoped_tm n g -> scoped_sg n (Img_sg G L g).
Proof.
  intros G_scope L_scope g_scope. unfold Img_sg.
  apply (signature_template_scope n First 3); [|reflexivity|now repeat split].
  apply signature_level_template_scope; [|exact I].
  vm_compute. reflexivity.
Qed.

Local Lemma image_result_scopes :
  scoped_ty 5 (fst (img_type (var 0) (var 1) (var 2) (op 4 (rev (vs 0 5))))) /\
  scoped_ty 5 (snd (img_type (var 0) (var 1) (var 2) (op 4 (rev (vs 0 5))))).
Proof.
  unfold img_type.
  set (G := var 1). set (L := var 0).
  set (g := thenm G (core L) L (var 2) (incl L)).
  assert (G_scope : scoped_tm 5 G) by (unfold G; cbn [scoped_tm]; lia).
  assert (L_scope : scoped_tm 5 L) by (unfold L; cbn [scoped_tm]; lia).
  assert (g_scope : scoped_tm 5 g).
  { unfold g. apply compose_map_scope; try assumption.
    - now apply core_scope.
    - cbn [scoped_tm]. lia.
    - exact (core_scope 5 L L_scope). }
  pose proof (image_signature_scope 5 G L g G_scope L_scope g_scope) as image.
  assert (I_scope : scoped_tm 5 (Img G L g)) by exact image.
  cbn [fst snd]. split.
  - apply eqT_scope; [exact I|now apply core_scope|now apply core_scope].
  - apply eqT_scope.
    + exact (conj (conj (core_scope 5 G G_scope) I) (core_scope _ _ I_scope)).
    + apply object_congruence_scope; [exact (core_scope 5 G G_scope)|exact (core_scope _ _ I_scope)|].
      cbn [scoped_tm scoped_all vs seq map rev app]. repeat split; lia.
    + apply core_map_scope; assumption.
Qed.

Theorem kernel_symbols_scoped : scoped_kernel_symbols.
Proof.
  unfold scoped_kernel_symbols.
  intros [|[|[|[|[|[|[|[|h]]]]]]]] range.
  all: try (exfalso; unfold symbol_count in range; lia).
  - apply (Logic.proj1 syntax_scope_sound). vm_compute. reflexivity.
  - apply (Logic.proj1 syntax_scope_sound). vm_compute. reflexivity.
  - apply (Logic.proj1 syntax_scope_sound). vm_compute. reflexivity.
  - apply (Logic.proj1 syntax_scope_sound). vm_compute. reflexivity.
  - change (scoped_ty 5 (lower_ty 5 (fst (img_type (var 0) (var 1) (var 2)
      (op 4 (rev (vs 0 5))))))).
    apply (rename_ty_scope _ 5 5); [lia|exact (Logic.proj1 image_result_scopes)].
  - change (scoped_ty 5 (lower_ty 5 (snd (img_type (var 0) (var 1) (var 2)
      (op 4 (rev (vs 0 5))))))).
    apply (rename_ty_scope _ 5 5); [lia|exact (Logic.proj2 image_result_scopes)].
  - change (scoped_ty 5 (lower_ty 5 (Inv1 (var 0) (var 1)))).
    apply (Logic.proj1 syntax_scope_sound). vm_compute. reflexivity.
  - change (scoped_ty 5 (lower_ty 5 (Inv2 (var 0) (var 1) (var 2) (op 6 (rev (vs 0 5)))))).
    apply (Logic.proj1 syntax_scope_sound). vm_compute. reflexivity.
Qed.

Theorem definitions_ok_scoped_registry
    (results : forall Σ, scoped_opaque_registry Σ -> term_result_scope Σ) Σ :
  definitions_ok Σ -> scoped_opaque_registry Σ.
Proof.
  intros defined. induction defined as [|Σ D A t earlier IH typed formed nonvar].
  - constructor.
  - unfold scoped_opaque_registry in *. apply Forall_app. split; [exact IH|].
    constructor; [|constructor].
    exact (Logic.proj2 (derivable_type_scope Σ (results Σ IH) D A formed)).
Qed.
