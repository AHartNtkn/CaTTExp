(* The total dual and mirror on variables, coherences and opaque calls. The second pass
   recognizes closed reflexivity annotations and reindexes the canonical
   bound names and their arguments. *)
From CaTTExp.Kernel Require Import Equal Rules.
Import ListNotations.

Inductive pasting_symmetry := TotalDual | Mirror.

Definition orient_inputs {A : Type} (sym : pasting_symmetry) (xs : list A) : list A :=
  match sym with TotalDual => xs | Mirror => rev xs end.

Definition orient_gap sym arity gap :=
  match sym with TotalDual => gap | Mirror => arity - gap end.

(* The exponent is the degree of the base of the cell type. The new
   dimension inside its target object is one greater. *)
Definition exchange_faces sym degree :=
  match sym with TotalDual => true | Mirror => Nat.odd degree end.

Definition declaration_arity A := length (inputs (view A)).

Definition orient_exchanges sym A :=
  match A with star => false | _ => exchange_faces sym (levels A) end.

Fixpoint orient_free_tm sym t :=
  match t with
  | coh D A s => coh (map (orient_free_ty sym) D) (orient_free_ty sym A)
      (map (orient_free_tm sym) s)
  | op h s => op h (map (orient_free_tm sym) s)
  | _ => t
  end
with orient_free_ty sym A :=
  match A with
  | star => star
  | maps xs y => maps (orient_inputs sym (map (orient_free_tm sym) xs)) (orient_free_tm sym y)
  | cell k g B x y =>
      cell k (orient_gap sym (declaration_arity B) g) (orient_free_ty sym B)
        (if orient_exchanges sym B then orient_free_tm sym y else orient_free_tm sym x)
        (if orient_exchanges sym B then orient_free_tm sym x else orient_free_tm sym y)
  end.

(* Read only the input arity and the kinds of successive faces. Kinds
   are newest first, just like the closed template's arguments. *)
Fixpoint reflexivity_shape_of A : option nat * list kind :=
  match A with
  | star => (None, [])
  | maps xs _ => (Some (length xs), [])
  | cell k _ B _ _ =>
      let '(arity, kinds) := reflexivity_shape_of B in (arity, k :: kinds)
  end.

Definition canonical_shape_hom shape g :=
  let '(arity, kinds) := shape in
  Hom (option_map (fun n => (repeat (var 0) n, var 0)) arity) g
    (map (fun k => (k, var 0, var 0)) (rev kinds)).

Definition pair_exchange sym (arity : option nat) depth :=
  match arity, depth with
  | None, 0 => false
  | _, _ => exchange_faces sym depth
  end.

Fixpoint reindex_shape_args {A} sym (arity : option nat) (kinds : list kind)
  (args : list A) : list A :=
  match kinds with
  | [] =>
      match sym, arity, args with
      | Mirror, Some _, output :: ins => output :: rev ins
      | _, _, _ => args
      end
  | _ :: kinds' =>
      match args with
      | y :: x :: rest =>
          let rest' := reindex_shape_args sym arity kinds' rest in
          if pair_exchange sym arity (length kinds') then x :: y :: rest' else y :: x :: rest'
      | _ => args
      end
  end.

Definition reindex_all_reflexivity_args {A} sym shape (args : list A) :=
  match args with
  | point :: rest => point :: reindex_shape_args sym (fst shape) (snd shape) rest
  | [] => []
  end.

(* Canonical closed annotations come from the kernel's named reflexivity
   constructor. The actual arguments are supplied separately when reindexing. *)
Definition reflexivity_annotation H :=
  match refl H (var 0) with
  | coh D A _ => (D, A)
  | _ => ([], star)
  end.

(* Both recognition and reconstruction use the same canonical template,
   independently of its number of lower faces. *)
Definition reflexivity_reindex_plan sym D A :=
  match A with
  | cell Eq g B _ _ =>
      let shape := reflexivity_shape_of B in
      let source := canonical_shape_hom shape (orient_gap sym (declaration_arity B) g) in
      let '(D', A') := reflexivity_annotation source in
      if leqb eqty D (map (orient_free_ty sym) D') && eqty A (orient_free_ty sym A')
      then Some (canonical_shape_hom shape g, shape)
      else None
  | _ => None
  end.

Definition reindex_reflexivity_template sym D A D' A' (s : list tm) :=
  match reflexivity_reindex_plan sym D A with
  | Some (H, shape) =>
      let '(C, B) := reflexivity_annotation H in
      coh C B (reindex_all_reflexivity_args sym shape s)
  | None => coh D' A' s
  end.

Fixpoint reindex_reflexivity_tm sym t :=
  match t with
  | coh D A s => reindex_reflexivity_template sym D A
      (map (reindex_reflexivity_ty sym) D) (reindex_reflexivity_ty sym A)
      (map (reindex_reflexivity_tm sym) s)
  | op h s => op h (map (reindex_reflexivity_tm sym) s)
  | _ => t
  end
with reindex_reflexivity_ty sym A :=
  match A with
  | star => star
  | maps xs Z => maps (map (reindex_reflexivity_tm sym) xs) (reindex_reflexivity_tm sym Z)
  | cell k g B x y => cell k g (reindex_reflexivity_ty sym B)
      (reindex_reflexivity_tm sym x) (reindex_reflexivity_tm sym y)
  end.

Definition orient_reindexed_tm sym t := reindex_reflexivity_tm sym (orient_free_tm sym t).
Definition orient_reindexed_ty sym A := reindex_reflexivity_ty sym (orient_free_ty sym A).

(* These constructors can be mapped before specifying the images of the
   individual operation symbols. *)
Inductive orientable_tm (head : nat -> Prop) : tm -> Prop :=
| orientable_var x : orientable_tm head (var x)
| orientable_coh D A s : Forall (orientable_ty head) D -> orientable_ty head A ->
    Forall (orientable_tm head) s -> orientable_tm head (coh D A s)
| orientable_op h s : head h -> Forall (orientable_tm head) s -> orientable_tm head (op h s)
with orientable_ty (head : nat -> Prop) : ty -> Prop :=
| orientable_star : orientable_ty head star
| orientable_maps Xs Z : Forall (orientable_tm head) Xs -> orientable_tm head Z ->
    orientable_ty head (maps Xs Z)
| orientable_cell k g A t u : orientable_ty head A -> orientable_tm head t -> orientable_tm head u ->
    orientable_ty head (cell k g A t u).

Definition opaque_orientation_head h := symbol_count <= h.
Definition orientable_opaque o :=
  Forall (orientable_ty opaque_orientation_head) (arity o) /\
  orientable_ty opaque_orientation_head (result o) /\
  orientable_tm opaque_orientation_head (body o).

Definition orient_opaque sym o :=
  Opaque (map (orient_reindexed_ty sym) (arity o)) (orient_reindexed_ty sym (result o))
    (orient_reindexed_tm sym (body o)).

Definition orient_registry sym := map (orient_opaque sym).

(* The structural judgments supported by an orientation action. *)
Definition orientation_judgment Σ sym (term : tm -> Prop) (typ : ty -> Prop) J : Prop :=
  match J with
  | j_ctx Γ => Forall typ Γ ->
      derivable Σ (j_ctx (map (orient_reindexed_ty sym) Γ))
  | j_ty Γ A => Forall typ Γ -> typ A ->
      derivable Σ (j_ty (map (orient_reindexed_ty sym) Γ) (orient_reindexed_ty sym A))
  | j_tm Γ t A => Forall typ Γ -> term t ->
      derivable Σ (j_tm (map (orient_reindexed_ty sym) Γ) (orient_reindexed_tm sym t) (orient_reindexed_ty sym A))
  | j_args Γ s Δ => Forall typ Γ -> Forall term s -> Forall typ Δ ->
      derivable Σ (j_args (map (orient_reindexed_ty sym) Γ) (map (orient_reindexed_tm sym) s) (map (orient_reindexed_ty sym) Δ))
  | j_sub Γ s Δ => Forall typ Γ -> Forall term s -> Forall typ Δ ->
      derivable Σ (j_sub (map (orient_reindexed_ty sym) Γ) (map (orient_reindexed_tm sym) s) (map (orient_reindexed_ty sym) Δ))
  | _ => True
  end.

Definition reindexed_judgment Σ sym :=
  orientation_judgment Σ sym operation_free operation_free_ty.

Definition operation_free_orientation_preservation sym : Prop :=
  (forall Σ J, definitions_ok Σ -> derivable Σ J -> reindexed_judgment Σ sym J) /\
  (forall f t, operation_free t ->
    orient_reindexed_tm sym (sub f t) = sub (fun i => orient_reindexed_tm sym (f i)) (orient_reindexed_tm sym t)) /\
  (forall f A, operation_free_ty A ->
    orient_reindexed_ty sym (sub_ty f A) = sub_ty (fun i => orient_reindexed_tm sym (f i)) (orient_reindexed_ty sym A)).

(* Calls keep their head index in the image registry. Primitive operations
   have a fixed table and are outside this fragment. *)
Definition opaque_orientation_preservation sym : Prop :=
  (forall Σ, definitions_ok Σ -> Forall orientable_opaque Σ ->
    definitions_ok (orient_registry sym Σ) /\
    (forall J, derivable Σ J -> orientation_judgment (orient_registry sym Σ) sym
      (orientable_tm opaque_orientation_head) (orientable_ty opaque_orientation_head) J)) /\
  (forall f t, orientable_tm opaque_orientation_head t ->
    orient_reindexed_tm sym (sub f t) = sub (fun i => orient_reindexed_tm sym (f i)) (orient_reindexed_tm sym t)) /\
  (forall f A, orientable_ty opaque_orientation_head A ->
    orient_reindexed_ty sym (sub_ty f A) = sub_ty (fun i => orient_reindexed_tm sym (f i)) (orient_reindexed_ty sym A)).
