(* The kernel's coherence rule accepts the pattern of the levels of → at a list source
   ([wpat] of Core/Structures.v) at every set of names, every list of parts with a place
   that carries, every gap and every height: Core/WhiskerLevels.v proves it at the heads with
   no names, and acceptance is kept by renaming names (S86 (a), S141). *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Multimap Core.Structures Core.Kernel Core.RenameHeads Core.Relabel Core.MultimapStructures Core.WhiskerLevels.
From CaTTExp Require Core.RenameActions Core.RenamePlanar.
Import ListNotations.

Section Names.
Context {N : Type} (eq_name : N -> N -> bool).
Local Definition none (e : Empty_set) : N := match e with end.
Local Instance none_respects : respects Empty_set N (fun (e : Empty_set) _ => match e with end) eq_name none.
Proof. intros []. Qed.
Theorem kernel_accepts_wpat ps g k : wcar ps <> [] -> g <= length ps ->
  Kernel.accept eq_name (fst (wpat (@rule N) (@multimap N) ps g k)) (snd (wpat (@rule N) (@multimap N) ps g k)) = true.
Proof.
  intros nz le. destruct (RenameActions.wpat_relabel (rho := none) ps g k) as [eD eA].
  rewrite <- eD, <- eA, (RenamePlanar.kernel_accept_relabel (rho := none)). exact (accept_wpat_any ps g k nz le).
Qed.
End Names.
