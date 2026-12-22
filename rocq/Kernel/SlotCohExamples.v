From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax Kernel.Multimap Kernel.SlotCoh Kernel.Names.
Import ListNotations.

Local Notation K := kernel_name.
Fixpoint terms (ts : list (Tm K)) : Sub K :=
  match ts with [] => sub_empty | t :: r => sub_extend (terms r) t end.
Definition sub_list ts := terms (rev ts).
Definition lst vs : Tm K := objlist multimap vs.
Definition hom vs z : Ty K := arr star (lst vs) (var z).
Definition psub a b c ts : Tm K := former (multimap (mm_psub a b c)) d_nil (sub_list ts).
Definition slot (P : Ctx K) (A : Ty K) : Tm K :=
  former slot_coh (d_ctx P [] (d_ty A d_nil)) (id_sub_n K (len P)).

(* Interchange of disjoint slots. X Y Z A B = 0 … 4, f : ⟪X, Y⟫ → Z,
   g : A → X, h : B → Y. Substituting g then h, or h then g, gives two maps
   ⟪A, B⟫ → Z, and (SLOT-coh) gives the cell between them. *)
Definition P : Ctx K := extend (extend (extend (stars 5) (hom [0; 1] 2)) (hom [3] 0)) (hom [4] 1).
Definition g_first := psub 1 0 0 [var 3; var 1; var 4; var 2; psub 0 0 1 [var 0; var 1; var 3; var 2; var 5; var 6]; var 7].
Definition h_first := psub 0 0 1 [var 0; var 4; var 3; var 2; psub 1 0 0 [var 0; var 1; var 4; var 2; var 5; var 7]; var 6].
Definition interchange : Ty K := arr (hom [3; 4] 2) g_first h_first.

Example interchange_typed : infer_term 2 no_definitions [] P (slot P interchange) = Some interchange.
Proof. vm_compute. reflexivity. Qed.

(* Its context and type are well formed on their own, so the rejections below
   are rejections of the side condition. *)
Example faces_typed : infer_term 2 no_definitions [] P g_first = Some (hom [3; 4] 2).
Proof. vm_compute. reflexivity. Qed.

(* Two different nodes are not joined: f, g : X → Z, type f ⇒ g. *)
Definition Q : Ctx K := extend (extend (stars 2) (hom [0] 1)) (hom [0] 1).
Definition distinct : Ty K := arr (hom [0] 1) (var 2) (var 3).
Example distinct_well_formed : infer_term 2 no_definitions [] Q (var 3) = Some (hom [0] 1).
Proof. vm_compute. reflexivity. Qed.
Example distinct_refuted : refuted_term 2 no_definitions [] Q (slot Q distinct) distinct = true.
Proof. vm_compute. reflexivity. Qed.

(* A type of maps between objects is not a cell type. Over Π = (X), the
   reversal X → X (the bare form of the X₁ → X₀ reading of (SLOT-coh⊗))
   is refused: the type must be s ⇒ t between multimaps. *)
Definition R : Ctx K := stars 1.
Definition reversal : Ty K := arr star (var 0) (var 0).
Example reversal_refuted : refuted_term 2 no_definitions [] R (slot R reversal) reversal = true.
Proof. vm_compute. reflexivity. Qed.

(* Fullness: a node that occurs in neither face is refused. *)
Definition S : Ctx K := extend P (hom [3] 0).
Example unused_refuted : refuted_term 2 no_definitions [] S (slot S interchange) interchange = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions interchange_typed.
