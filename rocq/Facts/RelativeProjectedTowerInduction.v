(* Iterate the checked construction over the full equality spine of a unary boundary. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DiagonalComparedFields PullbackFormation RelativeOnePairTransport
  RelativeProjectedReflectionStep RelativeProjectedSpine RelativeProjectedSquareLevel RelativeProjectedSquareReflection RelativeProjectedTowerJudgments
  RelativeProjectedTowerSuccessor RelativeProjectedTowerSyntax RelativeZeroInnerTransport ResultTypeFormation.
Import ListNotations.

Section Tower.
Context (W X B p : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition square a b h k :=
  let seed := carrier_fields_base W X B p a in
  relative_projected_square_level W X B p a b h k (fst seed) (snd seed).

Definition relative_projected_diagonal_tower :=
  relative_projected_tower W X B p D d square.

Lemma relative_projected_diagonal_tower_raw spine :
  relative_raw_hom (relative_projected_diagonal_tower spine) =
    Hom (Some ([W],X)) 1 (relative_spine_faces spine).
Proof. apply relative_projected_tower_raw_hom. reflexivity. Qed.

Section Typing.
Context (Sigma : list opaque) (Gamma : list ty).
Context (checked : definitions_ok Sigma).
Context (Wt : derivable Sigma (j_tm Gamma W star)) (Xt : derivable Sigma (j_tm Gamma X star)).
Context (Bt : derivable Sigma (j_tm Gamma B star)) (pt : derivable Sigma (j_tm Gamma p (mapT X B))).

Theorem relative_projected_diagonal_tower_typed spine :
  derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) 1 (relative_spine_faces spine)))) ->
  relative_projected_level_typed Sigma Gamma W X B p D d (relative_projected_diagonal_tower spine).
Proof.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  induction spine as [a b h k|spine IH x y].
  - intro raw_t.
    change (derivable Sigma (j_ty Gamma (cell Eq 1 (eqm W X a b) h k))) in raw_t.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ raw_t) as [maps_t [ht [kt _]]].
    change (derivable Sigma (j_ty Gamma (cell Eq 1 (mapT W X) a b))) in maps_t.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ maps_t) as [_ [at' [bt _]]].
    destruct (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as [e0t r0t].
    exact (relative_projected_square_level_typed W X B p a b h k _ _ Sigma Gamma
      checked Wt Xt Bt pt at' bt ht kt e0t r0t raw_t).
  - intro formed.
    destruct (relative_spine_snoc_inversion Sigma Gamma W X spine x y formed) as [prev [xt yt]].
    rewrite <- relative_projected_diagonal_tower_raw in xt,yt.
    exact (relative_projected_successor_typed Sigma Gamma W X B p D d x y
      (relative_projected_diagonal_tower spine) checked (IH prev) Wt Xt Bt pt Dt dt xt yt).
Qed.
Theorem relative_projected_diagonal_tower_reflects spine :
  derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) 1 (relative_spine_faces spine)))) ->
  relative_projected_level_reflection Sigma Gamma W X B p D d (relative_projected_diagonal_tower spine).
Proof.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  induction spine as [a b h k|spine IH x y].
  - intro raw_t.
    pose proof (relative_projected_diagonal_tower_typed (relative_square_spine a b h k) raw_t) as typed.
    change (derivable Sigma (j_ty Gamma (cell Eq 1 (eqm W X a b) h k))) in raw_t.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ raw_t) as [maps_t [ht [kt _]]].
    change (derivable Sigma (j_ty Gamma (cell Eq 1 (mapT W X) a b))) in maps_t.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ maps_t) as [_ [at' [bt _]]].
    destruct (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as [e0t r0t].
    exact (relative_projected_square_level_reflection W X B p a b h k _ _ Sigma Gamma
      checked Wt Xt Bt pt at' bt ht kt e0t r0t typed).
  - intro formed.
    destruct (relative_spine_snoc_inversion Sigma Gamma W X spine x y formed) as [prev [xt yt]].
    rewrite <- relative_projected_diagonal_tower_raw in xt,yt.
    exact (relative_projected_successor_reflection Sigma Gamma W X B p D d x y
      (relative_projected_diagonal_tower spine) checked (relative_projected_diagonal_tower_typed spine prev)
      (IH prev) Wt Xt Bt pt Dt dt xt yt).
Qed.
End Typing.
End Tower.
