From CaTTExp.FreeStructure Require Import Syntax.

(* Finster–Mimram's pasting context judgment tracks the dangling cell. *)
Section Pasting.
Context {K : Type}.

Inductive dangling : Ctx K -> nat -> Ty K -> Type :=
| pss : dangling (extend empty star) 0 star
| pse : forall G x A, dangling G x A ->
    dangling (extend (extend G A) (arr A (var x) (var (len G))))
             (S (len G)) (arr A (var x) (var (len G)))
| psd : forall G f A x y, dangling G f (arr A (var x) (var y)) ->
    dangling G y A.

Inductive pasting : Ctx K -> Type :=
| ps : forall G x, dangling G x star -> pasting G.

End Pasting.
