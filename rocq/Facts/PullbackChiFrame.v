(* The generated and restricted comparison signatures for an actual pulled-back family. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering FamilyPullbackDirectedLift FamilyPullbackLifts.
Import ListNotations.

Section Frame.
Context (variance : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition o := part_of G 3.
Local Definition ell := part_of G 4.
Local Definition c := part_of G 5.
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition q := gen P 2.
Local Definition V := comma variance s U S q 0.
Local Definition u := comma variance s U S q 1.
Local Definition target := pullback_lift_target variance s E S X p t a o.
Local Definition lift := family_pullback_directed_lift variance s E S X p t a o ell c.
Local Definition T := comma variance s E X p 0.
Local Definition source := comma variance s E X p 1.
Local Definition h := pullback_comma_map variance s E S X p t.
Local Definition source_E := thenm V T E h source.
Local Definition target_E := thenm V T E h a.
Local Definition lift_E := pre_lift_cell variance s V T E h source a ell.

Definition pulled_chi_left := Lsg variance s V U target.
Definition pulled_chi_right := Rsg variance s U S q V u target lift.
Definition pulled_chi_forward := chi variance s U S q V u target lift.
Definition pulled_chi_restricted_left := Lsg variance s V E target_E.
Definition pulled_chi_restricted_right := Rsg variance s E X p V source_E target_E lift_E.

End Frame.
