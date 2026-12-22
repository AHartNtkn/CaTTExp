From Stdlib Require Import Lists.List Bool.Bool.
Local Open Scope bool_scope.
From CaTTExp Require Import TypingWith CheckWith GraySupport CattSide Pure Naturality.Glue Naturality.Cylinder.
Import ListNotations.

(* Evaluated checks, not theorems: the build fails if any of them changes. *)
Definition K := Empty_set.
Definition idc p q k : Tm K := coh (glue (K:=K) p q k) (glue_ty p q k) (ids (len (glue (K:=K) p q k))).
Definition typed side p q k := match infer pure side (glue (K:=K) p q k) (idc p q k) with Some _ => true | None => false end.
Definition shapes := [(1,1,0);(2,1,0);(1,2,0);(2,2,1);(2,2,0);(3,1,0);(3,2,1);(3,3,2);(3,3,0);(2,3,1)].

(* Every composite and whisker is a CaTT coherence. Under the Gray side condition all
   pass except the horizontal composites of two cells of equal dimension at cut 0. *)
Example composites_catt : map (fun '(p,q,k) => typed catt_side p q k) shapes = repeat true 10.
Proof. vm_compute. reflexivity. Qed.
Example composites_gray : map (fun '(p,q,k) => typed gray_side p q k) shapes =
  [true; true; true; true; false; true; true; true; false; true].
Proof. vm_compute. reflexivity. Qed.

(* Q↑Y is a well-formed context for the 1-disc and the 2-disc, under up-closed selections. *)
Definition nofill : filler (K:=K) := fun _ _ _ => junk.
Definition ok side (G : Ctx K) := check_ctx pure side G.
Definition sels1 : list Sel := [[true;true;true]; [false;true;true]; [true;false;true]; [false;false;true]].
Definition sels2 : list Sel := [[true;true;true;true;true]; [false;false;false;false;true];
  [false;false;true;true;true]; [false;true;true;true;true]; [true;false;true;true;true]].
Example cyl_ctx_disc1 : forallb (fun Y => ok catt_side (cyl_ctx nofill (disc 1) Y) && ok gray_side (cyl_ctx nofill (disc 1) Y)) sels1 = true.
Proof. vm_compute. reflexivity. Qed.
Example cyl_ctx_disc2 : forallb (fun Y => ok catt_side (cyl_ctx nofill (disc 2) Y) && ok gray_side (cyl_ctx nofill (disc 2) Y)) sels2 = true.
Proof. vm_compute. reflexivity. Qed.
(* Not up-closed (y and g without f): rejected. *)
Example cyl_ctx_not_upclosed : ok catt_side (cyl_ctx nofill (disc 2) [false;true;false;true;true]) = false.
Proof. vm_compute. reflexivity. Qed.
