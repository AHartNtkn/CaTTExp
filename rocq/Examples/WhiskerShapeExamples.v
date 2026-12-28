(* Examples of Core/WhiskerShape.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.ContractRun Core.Multimap Core.Structures Core.MultimapStructures Core.Kernel Core.PlanarTree Core.PlanarWhiskerExamples.
From CaTTExp Require Core.Side Core.ContractInduction Core.ContractInverse Core.CellsTyped Core.WhiskerReading WhiskerSide DesArity Core.Variables PasteOrder Core.CarrierData Core.CarrierDataRows Core.Pure GraySupport.
Import ListNotations.
From CaTTExp Require Import Core.WhiskerShape.
Local Abbreviation K := mhead.
Local Abbreviation sh := (same_head (fun (e : Empty_set) _ => match e with end)).
Local Abbreviation es := (Generic.es (K := K)).
Local Abbreviation node_io := (Generic.node_io as_multimap).
Local Abbreviation G := (cx pbase).
Local Abbreviation out_of := (Generic.out_of as_multimap).
Local Abbreviation vout := (Generic.vout as_multimap G).
Local Abbreviation producer := (Generic.producer as_multimap G [Z + 2]).
Local Abbreviation value := (Generic.value rule sh as_multimap).
Local Abbreviation wty := (Generic.wty rule sh as_multimap).
Local Abbreviation wtm := (Generic.wtm rule sh as_multimap).
Local Abbreviation wty := (Generic.wty rule sh as_multimap).
Local Abbreviation wtm := (Generic.wtm rule sh as_multimap).
Local Abbreviation Z := (length cs + length (car cs)).
Local Abbreviation Z := (length cs + length (car cs)).
Local Abbreviation Z := (length cs + length (car cs)).

Example patk_two : forall cs, In cs [[true; false]; [false; true]; [true; true]; [true; false; true]] -> forall g, g <= 3 -> patk cs g 1 = pat2 cs g.
Proof. intros cs i g lg. destruct i as [<-|[<-|[<-|[<-|[]]]]]; (destruct g as [|[|[|[|g]]]]; [| | | |lia]); vm_compute; reflexivity. Qed.
(* Height 1 is the pattern of PlanarWhiskerExamples.v; height 2 is its pat2 on the lists checked in [patk_two] *)
Example patk_one cs g : patk cs g 0 = pat cs g.
Proof. reflexivity. Qed.
Example heights_three_to_five : map (fun k => all_ok_k k 3) [2; 3] = [true; true] /\ all_ok_k 4 2 = true.
Proof. split; vm_compute; reflexivity. Qed.
