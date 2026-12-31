(* Instantiate the self-pull over three variables, sharing the weakened
   arguments and the inverse witnesses used by its two components. *)
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import SelfPullSubstitution SharedArgumentSubstitution.
Import ListNotations.

Local Definition self_pull_template := fst (self_pull (var 0) (var 1) (var 2)).

Definition compute_self_pull E X p :=
  match shared_sub_ty [E; X; p] (maps [] self_pull_template) with
  | maps _ (inv b g A x y t s s' l r as first) =>
      (first, inv true g A x y t s s' l r)
  | _ => self_pull E X p
  end.

Lemma compute_self_pull_eq E X p : compute_self_pull E X p = self_pull E X p.
Proof.
  unfold compute_self_pull. rewrite shared_sub_ty_eq.
  change (match sub (at_ [E; X; p]) self_pull_template with
    | inv b g A x y t s s' l r as first => (first, inv true g A x y t s s' l r)
    | _ => self_pull E X p
    end = self_pull E X p).
  unfold self_pull_template. rewrite self_pull_substitution.
  reflexivity.
Qed.
