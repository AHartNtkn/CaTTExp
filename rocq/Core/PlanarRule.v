(* The planar case as an instance of the one coherence rule of Core/Contract.v
   (spec ch. 8, §8.1; notes/one-pasting-rule.md), at the dimension that
   Core/Multimap.v's [slot_side] decides.

   The table has the coherence rule (plain, via, eqv) and the multimap heads
   of Core/Multimap.v (the list former and planar substitution), but not
   Multimap.v's separate (SLOT-coh) row: a planar coherence is a plain_name
   coherence like any other. The rule's heads check lets the list former and
   planar substitution through ([extra]), and its acceptance test is
   [globular_half] (globular_accept on patterns with no further heads) or [planar_side], which runs [slot_side] on (Γ₀, A₀). So
   contraction, the second form, (coh-β) and refl come from Contract.v as
   they are. With one input, globular_accept is the ordinary rule.

   Not here yet: planar substitution as a coherence of a two-vertex tree (it
   is still a head), the input word with cells in gaps, and dimension above
   2. The reading inside slot_side does not know plain_name coherences of
   chains, so a planar pattern that contains one is refused (sound). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap.
Import ListNotations.

Inductive pname := rule (c : coh_name) | mmh (m : mm_name).
Definition pname_eqb a b := match a, b with rule a, rule b => coh_name_eqb a b | mmh a, mmh b => mm_eqb a b | _, _ => false end.
Lemma pname_eqb_sound a b : pname_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; [now apply coh_name_eqb_sound|now apply mm_eqb_sound]. Qed.
Definition view (k : pname) : option mm_name := match k with mmh m => Some m | _ => None end.

(* The heads a planar pattern may contain besides coherences *)
Definition extra (k : pname) : bool := match k with mmh (mm_list _) | mmh (mm_psub _ _ _) => true | _ => false end.
(* The planar side condition on the contracted pattern: equal planar trees *)
Definition planar_side (G0 : Ctx pname) (A0 : Ty pname) : bool := match A0 with
  | arr B s t | eqv B s t => slot_side view G0 (arr B s t)
  | _ => false end.
(* The globular half reads (Γ₀, A₀) as a CaTT pattern, where a head it cannot
   read would be taken for a variable; so it runs only when (Γ₀, A₀) has no
   heads besides coherences. [planar_side] refuses what [denote] cannot read. *)
Definition globular_half (G0 : Ctx pname) (A0 : Ty pname) : bool :=
  andb (mixed_ctx rule pname_eqb G0) (andb (mixed_ty rule pname_eqb A0) (globular_accept G0 A0)).
Definition accept (G0 : Ctx pname) (A0 : Ty pname) : bool :=
  globular_half G0 A0 || planar_side G0 A0.

Definition planar_rows (k : pname) (ix : Data pname) : option (row pname) := match k with
  | rule c => coh_rows_with rule pname_eqb extra accept c ix
  | mmh slot_coh => None
  | mmh m => mm_rows mmh view m ix end.

Definition planar_table : table pname := {|
  term_rows := planar_rows; type_rows := fun _ _ => None;
  same_name := pname_eqb; same_name_sound := pname_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.

(* The multimap rows are the same as in every table with Multimap.v's rows *)
Lemma planar_has_mm m ix : m <> slot_coh -> term_rows pname planar_table (mmh m) ix = mm_rows mmh view m ix.
Proof. intros ne. cbn. destruct m; [reflexivity|reflexivity|contradiction]. Qed.
