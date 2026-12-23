(* The coherence rule over contexts with invertible cells
   (notes/invertible-cells-by-coherence.md §2, third version), as rows of a
   table: (coh) over a context that contracts (Core/Contract.v), its general
   form through a pattern (Θ, A₀) and ρ with its comparison (coh-β), and the
   operation (eqv).
   refl and |c| are coherences of the rule.

   Acceptance reads the contracted type into the pure syntax of Syntax.v and
   asks the Gray side condition of GraySupport.v over the contracted context,
   which must be a pasting context. In the reading a coherence over a context
   with invertible cells has the value of its contraction. For a type t ≡ u
   only the coherence case counts, and between objects that case is: the
   context is one point, and t and u are that point (the rule needs it for
   refl at an object; GraySupport has no coherence case at ⋆).

   Every premise is a judgment about the index, so substitution is admissible
   with nothing to prove (Core/Subst.v), and the rows are functions, so the
   rule is decidable. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax PastingCheck GraySupport.
Module Old := CaTTExp.Syntax.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Side Core.Contract.
Import ListNotations.

(* [via_name false] is the general form of (coh), [via_name true] its comparison (coh-β) *)
Inductive coh_name := mcoh_name | via_name (beta : bool) | eqv_name (co : bool).
Definition coh_name_eqb a b := match a, b with
  | mcoh_name, mcoh_name => true
  | via_name a, via_name b | eqv_name a, eqv_name b => Bool.eqb a b | _, _ => false end.
Lemma coh_name_eqb_sound a b : coh_name_eqb a b = true -> a = b.
Proof. destruct a as [|[]|[]], b as [|[]|[]]; cbn; intros e; congruence. Qed.

Section Rule.
Context {K : Type} (name : coh_name -> K) (which : K -> option coh_name).

Definition mcoh (D : Ctx K) (A : Ty K) (s : Sub K) : Tm K := former (name mcoh_name) (d_ctx D [] (d_ty A d_nil)) s.
Definition via_ix (D : Ctx K) (A : Ty K) (Th : Ctx K) (A0 : Ty K) (rho : Sub K) : Data K :=
  d_ctx D [] (d_ty A (d_ctx Th [] (d_ty A0 (d_sub rho d_nil)))).
Definition via D A Th A0 rho (s : Sub K) : Tm K := former (name (via_name false)) (via_ix D A Th A0 rho) s.
Definition via_beta D A Th A0 rho (s : Sub K) : Tm K := former (name (via_name true)) (via_ix D A Th A0 rho) s.
Definition refl_m := refl_at mcoh.
Local Notation contract := (contract mcoh).
(* |c| : x → y for c : x ≡_B y *)
Definition bar_m (B : Ty K) (x y c : Tm K) : Tm K := let n := len (poles B) in let G := generic B in
  mcoh (extend (extend (extend (poles B) G) G) (eqv G (var n) (var (S n)))) (arr G (var n) (var (S n)))
    (sub_extend (sub_extend (sub_extend (boundary B) x) y) c).

(* The kept entries of a substitution, in order *)
Definition select (keep : list nat) (s : Sub K) : Sub K :=
  fold_left (fun r j => sub_extend r (sub_lookup s j)) keep sub_empty.

Definition obind {A B} (o : option A) (f : A -> option B) : option B := match o with Some a => f a | None => None end.

(* Values in the pure syntax. A context of the value has no entries of type ≡. *)
Fixpoint read_tm (fuel : nat) (t : Tm K) {struct fuel} : option (Old.Tm Empty_set) :=
  match fuel with 0 => None | S f =>
  let value D A s := obind (contract D) (fun '(D0, kappa, keep) =>
    obind (read_ctx f D0) (fun G => obind (read_ty f (subst_ty A kappa)) (fun B =>
    obind (read_sub f (select keep s)) (fun r => Some (Old.coh G B r))))) in
  match t with
  | var i => Some (Old.var i)
  | coh D A s => obind (read_ctx f D) (fun G => obind (read_ty f A) (fun B =>
      obind (read_sub f s) (fun r => Some (Old.coh G B r))))
  | former k ix s => match which k, ix with
      | Some mcoh_name, d_ctx D [] (d_ty A d_nil) => value D A s
      | Some (via_name false), d_ctx D [] (d_ty _ (d_ctx Th [] (d_ty A0 (d_sub rho d_nil)))) =>
          obind (contract D) (fun '(_, _, keep) => value Th A0 (compose rho (select keep s)))
      | _, _ => None end end end
with read_ty (fuel : nat) (A : Ty K) {struct fuel} : option (Old.Ty Empty_set) :=
  match fuel with 0 => None | S f => match A with
  | star => Some Old.star
  | arr B t u | eqv B t u => obind (read_ty f B) (fun B => obind (read_tm f t) (fun t =>
      obind (read_tm f u) (fun u => Some (Old.arr B t u))))
  | tformer _ _ _ => None end end
with read_ctx (fuel : nat) (G : Ctx K) {struct fuel} : option (Old.Ctx Empty_set) :=
  match fuel with 0 => None | S f => match G with
  | empty => Some Old.empty
  | extend G (eqv _ _ _) => None
  | extend G A => obind (read_ctx f G) (fun G => obind (read_ty f A) (fun A => Some (Old.extend G A))) end end
with read_sub (fuel : nat) (s : Sub K) {struct fuel} : option (Old.Sub Empty_set) :=
  match fuel with 0 => None | S f => match s with
  | sub_empty => Some Old.sub_empty
  | sub_extend s t => obind (read_sub f s) (fun s => obind (read_tm f t) (fun t => Some (Old.sub_extend s t))) end end.

(* The condition after contraction. For →, CaTT's two cases in Gray form; for
   ≡, the coherence case, and between objects the one-point case. *)
Definition is_var0 (t : Old.Tm Empty_set) := match t with Old.var 0 => true | _ => false end.
Definition side_after (equiv : bool) (G : Old.Ctx Empty_set) (B : Old.Ty Empty_set) (t u : Old.Tm Empty_set) : bool :=
  if equiv then match B with
    | Old.star => Nat.eqb (Old.len G) 1 && is_var0 t && is_var0 u
    | _ => GraySupport.gray_coherence G B t u end
  else GraySupport.gray_side G B t u.
Definition is_cell (A : Ty K) : option bool := match A with arr _ _ _ => Some false | eqv _ _ _ => Some true | _ => None end.

(* §2: a pattern is built from variables and coherences only. A former other
   than (coh) itself is refused here, even in an argument that contraction
   drops, and so is the general form. *)
Fixpoint pattern_tm (t : Tm K) : bool := match t with
  | var _ => true | coh _ _ s => pattern_sub s
  | former k _ s => match which k with Some mcoh_name => pattern_sub s | _ => false end end
with pattern_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => pattern_sub s && pattern_tm t end.
Fixpoint pattern_ty (A : Ty K) : bool := match A with
  | star => true | arr B t u | eqv B t u => pattern_ty B && (pattern_tm t && pattern_tm u) | tformer _ _ _ => false end.
Fixpoint pattern_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => pattern_ctx G && pattern_ty A end.

Context (fuel : nat).
Definition accept (D : Ctx K) (A : Ty K) : bool :=
  pattern_ctx D && pattern_ty A && match is_cell A, contract D with
  | Some equiv, Some (D0, kappa, _) =>
      match read_ctx fuel D0, read_ty fuel (subst_ty A kappa) with
      | Some G, Some (Old.arr B t u) => PastingCheck.check_pasting no_name G && side_after equiv G B t u
      | _, _ => false end
  | _, _ => false end.

(* (eqv) takes inverse data with two inverses, the arity of Core/Cells.v:
   x, y : B, t : x → y, s s' : y → x, l : s ; t ≡ 1_y, r : t ; s' ≡ 1_x *)
Definition eqv_ctx (G : Ty K) : Ctx K := data_ctx G.

(* The rows take the acceptance test as a parameter: [accept] for globular
   contexts, another one for planar contexts (Core/PlanarCoh.v). *)
Context (eq_name : K -> K -> bool) (acc : Ctx K -> Ty K -> bool).
Definition coh_rows (k : coh_name) (ix : Data K) : option (row K) := match k, ix with
  | mcoh_name, d_ctx D [] (d_ty A d_nil) =>
      (* κ is typed: a premise, since no theorem says it yet *)
      match contract D with
      | Some (D0, kappa, _) =>
          if acc D A then Some {| premises := [is_ctx D; is_sub D0 kappa D]; arity := D; result := A |} else None
      | None => None end
  | via_name beta, d_ctx D [] (d_ty A (d_ctx Th [] (d_ty A0 (d_sub rho d_nil)))) =>
      match is_cell A, contract D with
      | Some _, Some (D0, kappa, _) =>
          if eqb_ty K eq_name (subst_ty A kappa) (subst_ty A0 rho) && acc Th A0
          then Some (if beta then
            (* (coh-β): over Γ₀, the term at κ is the pattern at ρ *)
            {| premises := [is_ctx D; is_sub D0 kappa D; is_ty Th A0; is_sub D0 rho Th]; arity := D0;
               result := eqv (subst_ty A kappa) (via D A Th A0 rho kappa) (mcoh Th A0 rho) |}
            else {| premises := [is_ctx D; is_sub D0 kappa D; is_ty Th A0; is_sub D0 rho Th]; arity := D; result := A |}) else None
      | _, _ => None end
  | eqv_name co, d_ty G d_nil => let n := len (poles G) in let x := var n in let y := var (n + 1) in
      if eqb_ty K eq_name (generic G) G && has_arrows G then
        Some {| premises := [is_ty (poles G) G]; arity := eqv_ctx G;
          result := if co then eqv (arr G x y) (bar_m G x y (former (name (eqv_name false)) (d_ty G d_nil) (ids (n + 7)))) (var (n + 2))
                    else eqv G x y |}
      else None
  | _, _ => None end.
End Rule.

(* The table with only this rule, at the names themselves *)
Section Table.
Context (fuel : nat).
Definition coh_table : table coh_name := {|
  term_rows := coh_rows (fun c => c) coh_name_eqb (accept (fun c => c) Some fuel); type_rows := fun _ _ => None;
  same_name := coh_name_eqb; same_name_sound := coh_name_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.

(* Stability under substitution, from Core/Subst.v *)
Theorem coh_subst G D s t A : ok_sub coh_name coh_table D s G -> ctx_in G = true ->
  ok_tm coh_name coh_table G t A -> ok_tm coh_name coh_table D (subst_tm t s) (subst_ty A s).
Proof. intros good inside d. exact (tm_subst coh_name coh_table G D s good inside t A d). Qed.

Definition coh_checks := checks coh_name coh_table.
End Table.
