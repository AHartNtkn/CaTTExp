From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax Kernel.Rules Kernel.Typing Kernel.Brep Kernel.Multimap Kernel.Names
  Kernel.GlobeTensor.
Import ListNotations.

(* W ⊗ Dᵏ in the kernel at k = 1 and 2: the object, the projection, the two
   faces, and a cell read as a map. Each is inferred over (W : ⋆) and then
   holds for every object W of every context, by substitution. *)

Definition K := kernel_name.
Definition kctx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition W0 := kctx [star].
Definition tensor k W := GlobeTensor.tensor brep k W.
Definition proj k W := GlobeTensor.proj brep k W.
Definition face k b W := GlobeTensor.face primitive brep k b W.
Definition read k W C cells := GlobeTensor.read brep k W C cells.
Definition boundary k W := GlobeTensor.boundary brep k W.
Definition boundary_incl k W := GlobeTensor.boundary_incl primitive brep k W.
Definition I t := infer_term (kernel_fuel W0 t) no_definitions [] W0 t.

Definition generic k := [(tensor k (var 0), @star K); (proj k (var 0), arr star (tensor k (var 0)) (var 0));
  (face k false (var 0), arr star (tensor (k - 1) (var 0)) (tensor k (var 0)));
  (face k true (var 0), arr star (tensor (k - 1) (var 0)) (tensor k (var 0)));
  (boundary k (var 0), @star K);
  (boundary_incl k (var 0), arr star (boundary k (var 0)) (tensor k (var 0)))].
Definition all_typed k := forallb (fun p => match I (fst p) with Some B => eqb_ty K kernel_name_eqb (snd p) B | None => false end) (generic k).

Example disk_one : all_typed 1 = true.
Proof. vm_compute. reflexivity. Qed.
Example disk_two : all_typed 2 = true.
Proof. vm_compute. reflexivity. Qed.

(* The unfolding: each is the BREP term it is defined as. *)
Example tensor_unfolds k W : tensor k W =
  forall_at brep (globe_decl k) [] 1 1 (subs [W]).
Proof. reflexivity. Qed.

(* Every object W: substitution of W for the variable. *)
Lemma one_sub ns G W : kernel_typed no_definitions ns G W star ->
  ok_sub kernel_names (kernel_formers no_definitions) (kernel_world ns G) G (subs [W]) W0 [].
Proof.
  intros typed. eapply ok_snoc.
  - eapply ok_nil; [eapply ok_tm_ambient; exact typed|reflexivity].
  - exact typed.
  - reflexivity.
Qed.

(* Every object W, by substitution of W for the variable: whatever is
   inferred over (W : ⋆) holds at every object of every context. *)
Theorem at_every_object t A ns G W : I t = Some A -> kernel_typed no_definitions ns G W star ->
  kernel_typed no_definitions ns G (subst_tm K t (subs [W])) (subst_ty A (subs [W])).
Proof.
  intros inferred typed.
  exact (kernel_substitution no_definitions [] ns W0 G t A (subs [W])
           (infer_term_sound _ _ _ _ _ _ inferred) (one_sub ns G W typed)).
Qed.

(* Substitution acts on the parameter alone, so the instances are the terms
   at W. *)
Example tensor_subst k W : subst_tm K (tensor k (var 0)) (subs [W]) = tensor k W.
Proof. reflexivity. Qed.
Example proj_subst W : subst_tm K (proj 1 (var 0)) (subs [W]) = proj 1 W /\
  subst_tm K (proj 2 (var 0)) (subs [W]) = proj 2 W.
Proof. split; reflexivity. Qed.
Example boundary_subst k W : subst_tm K (boundary k (var 0)) (subs [W]) = boundary k W.
Proof. reflexivity. Qed.

Theorem tensor_typed k ns G W : k = 1 \/ k = 2 -> kernel_typed no_definitions ns G W star ->
  kernel_typed no_definitions ns G (tensor k W) star.
Proof.
  intros small typed. rewrite <- tensor_subst.
  refine (at_every_object _ star ns G W _ typed). destruct small as [-> | ->]; vm_compute; reflexivity.
Qed.

(* A 2-cell α : f ⇒ g between parallel 1-cells u, v : a ⇒ b of maps W → C,
   read as a map W ⊗ D² → C. Context: W, C, a, b, u, v, α. *)
Definition two_cell := kctx [star; star; arr star (var 0) (var 1); arr star (var 0) (var 1);
  arr (arr star (var 0) (var 1)) (var 2) (var 3); arr (arr star (var 0) (var 1)) (var 2) (var 3);
  arr (arr (arr star (var 0) (var 1)) (var 2) (var 3)) (var 4) (var 5)].
Definition alpha_map := read 2 (var 0) (var 1) [var 2; var 3; var 4; var 5; var 6].
Example alpha_read : infer_term (kernel_fuel two_cell alpha_map) no_definitions [] two_cell alpha_map =
  Some (arr star (tensor 2 (var 0)) (var 1)).
Proof. vm_compute. reflexivity. Qed.
(* A cell with the wrong boundary is not a model: α between u and itself *)
Definition bad_map := read 2 (var 0) (var 1) [var 2; var 3; var 4; var 4; var 6].
Example bad_read_rejected : infer_term (kernel_fuel two_cell bad_map) no_definitions [] two_cell bad_map = None.
Proof. vm_compute. reflexivity. Qed.

(* The typing of all of them at every object, at k = 1 and 2 *)
Theorem globe_typed k ns G W t A : k = 1 \/ k = 2 -> In (t, A) (generic k) ->
  kernel_typed no_definitions ns G W star ->
  kernel_typed no_definitions ns G (subst_tm K t (subs [W])) (subst_ty A (subs [W])).
Proof.
  intros small member typed. apply (at_every_object t A ns G W); [|exact typed].
  assert (inferred : Forall (fun p => I (fst p) = Some (snd p)) (generic k))
    by (destruct small as [-> | ->]; repeat constructor; vm_compute; reflexivity).
  rewrite Forall_forall in inferred. exact (inferred _ member).
Qed.

Example disk_three : all_typed 3 = true.
Proof. vm_compute. reflexivity. Qed.


(* The generic model is a model: each constructor at entry e has the type of
   entry e of G_k at (W, W ⊗ Dᵏ, the earlier constructors); in particular the
   fallback of `ctor` is never reached. *)
Definition ctor_ok k :=
  let D := globe_decl (K:=K) k in
  let cs := map (GlobeTensor.ctor primitive brep k) (seq 2 (len D - 2)) in
  forallb (fun e => match lookup D e, I (nth (e - 2) cs (var 0)) with
    | Some T, Some B => eqb_ty K kernel_name_eqb (subst_ty T (subs ([var 0; tensor k (var 0)] ++ firstn (e - 2) cs))) B
    | _, _ => false end) (seq 2 (len D - 2)).
Example generic_model_one : ctor_ok 1 = true.
Proof. vm_compute. reflexivity. Qed.
Example generic_model_two : ctor_ok 2 = true.
Proof. vm_compute. reflexivity. Qed.
Example generic_model_three : ctor_ok 3 = true.
Proof. vm_compute. reflexivity. Qed.
