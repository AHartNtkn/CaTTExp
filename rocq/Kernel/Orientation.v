(* The total dual and mirror on operation-free syntax. The second pass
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

(* The preserved structural judgments of the operation-free fragment. *)
Definition reindexed_judgment Σ sym J : Prop :=
  match J with
  | j_ctx Γ => Forall operation_free_ty Γ ->
      derivable Σ (j_ctx (map (orient_reindexed_ty sym) Γ))
  | j_ty Γ A => Forall operation_free_ty Γ -> operation_free_ty A ->
      derivable Σ (j_ty (map (orient_reindexed_ty sym) Γ) (orient_reindexed_ty sym A))
  | j_tm Γ t A => Forall operation_free_ty Γ -> operation_free t ->
      derivable Σ (j_tm (map (orient_reindexed_ty sym) Γ) (orient_reindexed_tm sym t) (orient_reindexed_ty sym A))
  | j_args Γ s Δ => Forall operation_free_ty Γ -> Forall operation_free s -> Forall operation_free_ty Δ ->
      derivable Σ (j_args (map (orient_reindexed_ty sym) Γ) (map (orient_reindexed_tm sym) s) (map (orient_reindexed_ty sym) Δ))
  | j_sub Γ s Δ => Forall operation_free_ty Γ -> Forall operation_free s -> Forall operation_free_ty Δ ->
      derivable Σ (j_sub (map (orient_reindexed_ty sym) Γ) (map (orient_reindexed_tm sym) s) (map (orient_reindexed_ty sym) Δ))
  | _ => True
  end.

Definition operation_free_orientation_preservation sym : Prop :=
  (forall Σ J, definitions_ok Σ -> derivable Σ J -> reindexed_judgment Σ sym J) /\
  (forall f t, operation_free t ->
    orient_reindexed_tm sym (sub f t) = sub (fun i => orient_reindexed_tm sym (f i)) (orient_reindexed_tm sym t)) /\
  (forall f A, operation_free_ty A ->
    orient_reindexed_ty sym (sub_ty f A) = sub_ty (fun i => orient_reindexed_tm sym (f i)) (orient_reindexed_ty sym A)).
