(* Enumerate the values of raw terms and the cells accepted by kernel SC. *)
From CaTTExp.Kernel Require Import VariableNames.
From CaTTExp.Checker Require Export Decide.
From CaTTExp.Checker Require Import CoherenceEvalRank.
Import ListNotations.

Definition option_values {A} (candidate : option A) : list A :=
  match candidate with Some value => [value] | None => [] end.

(* One assignment fixes a value for each survivor throughout the image. *)
Fixpoint argument_assignments (choices : nat -> list (list gcell)) (indices : list nat) :
    list (nat -> list gcell) :=
  match indices with
  | [] => [fun _ => []]
  | i :: rest =>
      let tails := argument_assignments choices rest in
      flat_map (fun z => map (fun v j => if j =? i then z else v j) tails) (choices i)
  end.

Definition check_cell_between D xs k g A (a b : list gcell) : option (list gcell) :=
  match k with
  | Eq => if perm a b then Some [] else None
  | To =>
      match base_of (view A) with
      | Some (Xs, var Z) =>
          match VariableNames.names Xs with
          | Some ins => find_cell D xs g ins Z (S (levels A)) a b
          | None => None
          end
      | _ => None
      end
  end.

Fixpoint eval_all fuel D xs t : list (list gcell) :=
  match fuel with
  | 0 => []
  | S fuel =>
      match t with
      | var _ => option_values (eval 1 D xs t)
      | coh Θ A s =>
          flat_map (fun st =>
            let cells := one_all fuel (now Θ st) (rest st) (sub_ty (kappa st) A) in
            let assignments := argument_assignments
              (fun x => eval_all fuel D xs (nth x s (var 0))) (rest st) in
            flat_map (fun z => map (fun v => flat_map (image v) z) assignments) cells)
            (ct_all Θ)
      | _ => []
      end
  end
with one_all fuel D xs A : list (list gcell) :=
  match fuel with
  | 0 => []
  | S fuel =>
      match A with
      | star => []
      | maps _ _ => option_values (one 1 D xs A)
      | cell k g B t u =>
          let targets := eval_all fuel D xs u in
          flat_map (fun a =>
            flat_map (fun b => option_values (check_cell_between D xs k g B a b)) targets)
            (eval_all fuel D xs t)
      end
  end.

(* Decide kernel SC in a pasting context with distinct names. *)
Definition raw_sc_b D xs A : bool :=
  match one_all (coherence_fuel ct_all (eval_type A)) D xs A with
  | [] => false
  | _ :: _ => true
  end.

Definition coherence_input_b Θ A : bool :=
  (match A with star => false | _ => true end) && forallb free_ty Θ && free_ty A.

(* Accept the deterministic checker's witnesses before searching other choices. *)
Definition complete_coherent_b fuel Θ A : bool :=
  if coherent_b fuel Θ A then true
  else if coherence_input_b Θ A then
    existsb (fun st => raw_sc_b (now Θ st) (rest st) (sub_ty (kappa st) A)) (ct_all Θ)
  else false.
