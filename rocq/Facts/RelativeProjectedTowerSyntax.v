(* Syntax carried by one step of the original-projection hierarchy. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPointPair DiagonalComparedFields EqualityPointElimination
  ProjectedComparisonPairAction ProjectedNativePairCenter ProjectedPairReflexiveCenter ProjectedSuccessorFields
  RelativeTruncationComparisonStep UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Record relative_projected_level := {
  relative_raw_hom : hom;
  relative_open_faces : list (kind * tm * tm);
  relative_open_source : tm;
  relative_open_target : tm;
  relative_open_base : tm;
  relative_posted_first : tm;
  relative_posted_over : tm
}.

Definition relative_open_hom W X level :=
  with_face (Hom (Some ([wk 1 W],wk 1 X)) 1 (relative_open_faces level))
    Eq (relative_open_source level) (relative_open_target level).

Section Successor.
Context (W X B p D d : tm).
Context (level : relative_projected_level).
Local Definition H := relative_raw_hom level.
Local Definition S := ty_of H.
Local Definition A := ty_of (unary_post_result_hom D d H).
Local Definition C := ty_of (relative_open_hom W X level).
Local Definition R := diagonal_compared_over (wk 2 B) (wk 2 p)
  (sub_hom (fun i => var (1+i)) (relative_open_hom W X level)) (wk 1 (relative_open_base level)) (var 0).
Local Definition native t := term (postc (Cel H t) D d).
Local Definition first t := (relative_posted_first level)[! [t]].
Local Definition over t := (relative_posted_over level)[! [t]].
Local Definition lower_hom t := sub_hom (at_ [native t]) (relative_open_hom W X level).
Local Definition lower_base t := (relative_open_base level)[! [native t]].

Definition relative_projected_successor_first x y q :=
  fst (dependent_point_pair 1 A C R (native x) (first x) (over x) (native y) q).
Definition relative_projected_successor_hom x y q :=
  relative_comparison_hom (lower_hom y) (relative_projected_successor_first x y q) (first y).
Definition relative_projected_successor_base x y q :=
  projected_successor_base B p A C R (native x) (native y) (first x) (over x) (first y) (over y) q
    (lower_hom y) (lower_base y).

Definition relative_projected_successor_native x y q :=
  term (postc (Cel (with_face H Eq x y) q) D d).

Definition relative_projected_level_substitution rho :=
  {| relative_raw_hom := sub_hom rho H;
     relative_open_faces := map (fun '(k,l,r) => (k,sub (up_sub 1 rho) l,sub (up_sub 1 rho) r)) (relative_open_faces level);
     relative_open_source := sub (up_sub 1 rho) (relative_open_source level);
     relative_open_target := sub (up_sub 1 rho) (relative_open_target level);
     relative_open_base := sub (up_sub 1 rho) (relative_open_base level);
     relative_posted_first := sub (up_sub 1 rho) (relative_posted_first level);
     relative_posted_over := sub (up_sub 1 rho) (relative_posted_over level) |}.
End Successor.

Section Open.
Context (W X B p D d x y : tm) (level : relative_projected_level).
Local Definition shift i := var (1+i).
Local Definition open_level := relative_projected_level_substitution level shift.
Definition relative_projected_successor_open_hom :=
  relative_projected_successor_hom (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d) open_level (wk 1 x) (wk 1 y) (var 0).
Definition relative_projected_successor_open_base :=
  relative_projected_successor_base (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d) open_level (wk 1 x) (wk 1 y) (var 0).

End Open.

Section Level.
Context (W X B p D d x y : tm) (level : relative_projected_level).
Local Definition shift1 i := var (1+i).
Local Definition shift2 i := var (2+i).
Local Definition native_frame :=
  relative_projected_level_substitution level shift2.
Local Definition frame_native := relative_projected_successor_native (wk 2 D) (wk 2 d) native_frame (wk 2 x) (var 1) (var 0).
Local Definition frame_hom :=
  relative_projected_successor_hom (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) native_frame (wk 2 x) (var 1) frame_native.
Local Definition frame_base :=
  relative_projected_successor_base (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) native_frame (wk 2 x) (var 1) frame_native.
Local Definition center_base := lower_base D d level x.
Local Definition center_faces := map (fun '(k,l,r) => (k,sub (at_ [native D d level x]) l,sub (at_ [native D d level x]) r))
  (relative_open_faces level).
Local Definition center :=
  projected_pair_reflexive_center W X B p center_faces
    (sub (at_ [native D d level x]) (relative_open_source level))
    (sub (at_ [native D d level x]) (relative_open_target level))
    center_base (A D d level) (C W X level) (R W X B p level)
    (native D d level x) (first level x) (over level x).
Local Definition C2 := ty_of (relative_projected_successor_open_hom W X B p D d x x level).
Local Definition R2 := diagonal_compared_over (wk 2 B) (wk 2 p)
  (sub_hom shift1 (relative_projected_successor_open_hom W X B p D d x x level))
  (wk 1 (relative_projected_successor_open_base W X B p D d x x level)) (var 0).
Local Definition native_center :=
  projected_native_pair_center W X D d (faces (relative_raw_hom level)) x C2 R2 (fst center) (snd center).
Local Definition pair_at_native q :=
  projected_comparison_pair_action true (S level) x
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (faces frame_hom) frame_base
    (fst native_center) (snd native_center) y q.

Definition relative_projected_posted_pair (q : tm) := pair_at_native q.
End Level.

Section NextLevel.
Context (W X B p D d x y : tm) (level : relative_projected_level).
Local Definition next_level := relative_projected_level_substitution level shift.
Local Definition open_pair :=
  relative_projected_posted_pair (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d)
    (wk 1 x) (wk 1 y) next_level (var 0).

Definition relative_projected_successor_level :=
  {| relative_raw_hom := with_face (relative_raw_hom level) Eq x y;
     relative_open_faces := faces
       (lower_hom (wk 1 W) (wk 1 X) (wk 1 D) (wk 1 d) next_level (wk 1 y));
     relative_open_source := relative_projected_successor_first (wk 1 W) (wk 1 X)
       (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d) next_level (wk 1 x) (wk 1 y) (var 0);
     relative_open_target := first next_level (wk 1 y);
     relative_open_base := relative_projected_successor_open_base W X B p D d x y level;
     relative_posted_first := fst open_pair;
     relative_posted_over := snd open_pair |}.
End NextLevel.

(* A spine records the ordered pairs of unary equality faces. *)
Inductive relative_equality_spine :=
| relative_square_spine (a b h k : tm)
| relative_spine_snoc (prefix : relative_equality_spine) (source target : tm).

Fixpoint relative_spine_faces spine : list (kind * tm * tm) :=
  match spine with
  | relative_square_spine a b h k => [(Eq,a,b);(Eq,h,k)]
  | relative_spine_snoc prefix source target => relative_spine_faces prefix ++ [(Eq,source,target)]
  end.

Section Recursive.
Context (W X B p D d : tm).
Context (square_level : tm -> tm -> tm -> tm -> relative_projected_level).

Fixpoint relative_projected_tower spine : relative_projected_level :=
  match spine with
  | relative_square_spine a b h k => square_level a b h k
  | relative_spine_snoc prefix source target =>
      relative_projected_successor_level W X B p D d source target (relative_projected_tower prefix)
  end.

Theorem relative_projected_tower_raw_hom
    (square_raw : forall a b h k, relative_raw_hom (square_level a b h k) =
      Hom (Some ([W],X)) 1 [(Eq,a,b);(Eq,h,k)]) spine :
  relative_raw_hom (relative_projected_tower spine) =
  Hom (Some ([W],X)) 1 (relative_spine_faces spine).
Proof.
  induction spine as [a b h k|prefix IH source target]; cbn [relative_projected_tower relative_spine_faces].
  - apply square_raw.
  - change (with_face (relative_raw_hom (relative_projected_tower prefix)) Eq source target =
      Hom (Some ([W],X)) 1 (relative_spine_faces prefix ++ [(Eq,source,target)])).
    rewrite IH. reflexivity.
Qed.
End Recursive.
