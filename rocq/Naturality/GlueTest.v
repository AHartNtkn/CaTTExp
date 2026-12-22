From Stdlib Require Import Lists.List.
From CaTTExp Require Import TypingWith CheckWith GraySupport CattSide Pure Naturality.Glue Naturality.Cylinder.
Import ListNotations.
Definition K := Empty_set.
Definition nofill : filler (K:=K) := fun _ _ _ => junk.
Definition ok side (G : Ctx K) := check_ctx pure side G.
(* Q↑Y for the 1-disc and the 2-disc under every up-closed selection. *)
Definition sels1 : list Sel := [[true;true;true]; [false;true;true]; [true;false;true]; [false;false;true]].
Compute map (fun Y => (ok catt_side (cyl_ctx nofill (disc 1) Y), ok gray_side (cyl_ctx nofill (disc 1) Y))) sels1.
Definition sels2 : list Sel := [[true;true;true;true;true]; [false;false;false;false;true];
  [false;false;true;true;true]; [false;true;false;true;true]].
Compute map (fun Y => (ok catt_side (cyl_ctx nofill (disc 2) Y), ok gray_side (cyl_ctx nofill (disc 2) Y))) sels2.
Compute cyl_ctx nofill (disc 1) [false;true;true].
Compute cyl_ctx nofill (disc 2) [false;false;false;false;true].
