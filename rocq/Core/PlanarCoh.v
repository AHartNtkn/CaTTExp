(* The planar case of the one coherence rule (spec ch. 8, §8.1, as drafted
   in PR 2843; notes/invertible-cells-by-coherence.md §2, "In a slot of a
   multimap"), at the dimension Core/Multimap.v covers.

   A planar context may now have ≡-entries between multimaps. The rule
   contracts them by step (E) with Core/Contract.v's [contract], at the labels the term displays,, and decides
   the bare planar side condition [slot_side] of Core/Multimap.v on the
   contracted context Γ₀ and the moved type A[κ].
   - Before contraction D and A must be built from the heads of §8.1 only,
     so that arguments contraction drops are checked too; the row has the
     premise is_sub Γ₀ κ D.
   - (P4) An ≡-entry between objects is refused before contraction.
   - An ≡-entry c : u ≡ y with y a node and u a composite contracts, so a
     node equal to a composite is handled (more than the label inv gave).
     An ≡-entry with both ends composites does not contract; it stays in Γ₀,
     and [slot_side] refuses Γ₀ (sound: the rewriting form is not here).
   - The type may be s ⇒ t, or s ≡ t, between parallel multimaps. Both are
     decided by equality of planar trees, the coherence case.
   - The contracted ≡-cell becomes [prefl]: a term of this same row at the
     generic multimap. At dimension 2 a type never mentions an ≡-cell of
     dimension 2, so (P1), identity values for ≡-terms and |c|, has no case
     yet; it is needed with dimension 3.

   Not here yet: the general form through a pattern (Θ, A₀, ρ) and its
   comparison (coh-β), which wait on Core/Contract.v taking the acceptance
   function as a parameter; directed cells and the condition (P3), held until
   notes/rules-from-wanted-results.md §4.3 is checked; dimension
   above 2; the inner-gap shape, which needs gaps. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.Multimap.
Import ListNotations.

Section Planar.
Context {K : Type} (mm : mm_name -> K) (view : K -> option mm_name).

(* The rule's own head, at a context, a type and a substitution *)
Definition pcoh (D : Ctx K) (ls : labels) (A : Ty K) (s : Sub K) : Tm K := former (mm slot_coh) (d_ctx D ls (d_ty A d_nil)) s.
(* refl_u at a multimap type B: the planar coherence u ≡ u over the generic
   cell of B, whose context has no ≡-entry *)
Definition prefl (B : Ty K) (u : Tm K) : Tm K := let n := len (poles B) in
  pcoh (extend (poles B) (generic B)) [] (eqv (generic B) (var n) (var n)) (sub_extend (boundary B) u).
Definition pcontract := contract prefl.

(* (P4): no ≡ between objects *)
Definition no_object_eqv (D : Ctx K) : bool :=
  forallb (fun '(_, B) => match B with eqv star _ _ => false | _ => true end) (Multimap.entries D).

(* A planar pattern is built only from the heads of §8.1, checked before
   contraction, so that arguments that contraction drops are checked too *)
Definition pc_tm (t : Tm K) : bool := mm_tm view t.
Definition pc_ty (A : Ty K) : bool := match A with
  | eqv B t u => mm_ty view B && (mm_tm view t && mm_tm view u) | _ => mm_ty view A end.
Fixpoint pc_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => pc_ctx G && pc_ty A end.

Definition planar_accept (D : Ctx K) (ls : labels) (A : Ty K) : bool :=
  pc_ctx D && pc_ty A && no_object_eqv D &&
  match pcontract D ls with
  | Some (D0, kappa, _) =>
      match subst_ty A kappa with
      | arr B s t => slot_side view D0 (arr B s t)
      | eqv B s t => slot_side view D0 (arr B s t)
      | _ => false end
  | None => false end.

Definition planar_rows (p : mm_name) (ix : Data K) : option (row K) := match p, ix with
  | slot_coh, d_ctx D ls (d_ty A d_nil) =>
      match pcontract D ls with
      | Some (D0, kappa, _) =>
          if planar_accept D ls A then Some {| premises := [is_ty D A; is_sub D0 kappa D]; arity := D; result := A |} else None
      | None => None end
  | _, _ => mm_rows mm view p ix end.
End Planar.

(* ---- In every table with these rows, an accepted instance is well typed ---- *)
Section Typed.
Context {K : Type} (T : table K) (mm : mm_name -> K) (view : K -> option mm_name).
Hypothesis has_planar : forall p ix, term_rows K T (mm p) ix = planar_rows mm view p ix.

Theorem planar_ok G D ls A D0 kappa keep (s : Sub K) : planar_accept mm view D ls A = true ->
  pcontract mm D ls = Some (D0, kappa, keep) -> ok_ctx K T D -> ok_ty K T D A ->
  ok_ctx K T D0 -> ok_sub K T D0 kappa D -> ok_sub K T G s D ->
  ok_tm K T G (pcoh mm D ls A s) (subst_ty A s).
Proof.
  intros side contracted wf ty wf0 kap args. unfold pcoh.
  eapply (by_row T G _ _ {| premises := [is_ty D A; is_sub D0 kappa D]; arity := D; result := A |});
    [rewrite has_planar; cbn [planar_rows]; rewrite contracted; now rewrite side
    |exact ty|exact wf|repeat constructor; assumption|exact args|reflexivity].
Qed.
End Typed.
