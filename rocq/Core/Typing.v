(* Typing in the kernel without marks (notes/kernel-without-marks.md §1.1), for
   any table of formers.

   A row of the table gives, for a name and an index, the premises, the arity
   and the result. The premises are judgments about the index, each in a context
   of its own. They do not see the arguments, since no rule reads a mark of an
   argument: what a rule asks of an argument, that it is invertible for example,
   is an entry of the arity. So substitution is admissible for every table, with
   nothing to prove about its rows (Core/Subst.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax.
Import ListNotations.

Section Table.
Context (K : Type).
Inductive premise :=
| is_ctx (D : Ctx K)
| is_ty (D : Ctx K) (A : Ty K)
| is_tm (D : Ctx K) (t : Tm K) (A : Ty K)
| is_sub (D : Ctx K) (s : Sub K) (E : Ctx K).
Record row := { premises : list premise; arity : Ctx K; result : Ty K }.
Record table := {
  term_rows : K -> Data K -> option row;
  same_name : K -> K -> bool;
  same_name_sound : forall k l, same_name k l = true -> k = l;
  (* CaTT's rule: the contexts of a coherence, and its two side conditions *)
  pasting : Ctx K -> bool;
  coherence_case : Ctx K -> Ty K -> Tm K -> Tm K -> bool;
  operation_case : Ctx K -> Ty K -> Tm K -> Tm K -> bool;
  (* The number of inputs of the source of a map (Syntax.v, arrg). It may only grow
     under substitution, when a list is put for an object variable *)
  width : Tm K -> nat;
  width_subst : forall t s, Nat.max 1 (width t) <= Nat.max 1 (width (subst_tm t s));
  (* only a former can have more than one input: its arguments are the inputs
     (Cells.v, sphere_at reads them) *)
  width_former : forall t, 2 <= width t -> match t with former _ _ _ => True | _ => False end
}.
End Table.
(* width_former of a table whose sources have one input *)
Definition one_input {K : Type} (t : Tm K) (h : 2 <= 1) : match t with former _ _ _ => True | _ => False end := False_ind _ (Nat.nle_succ_diag_l 1 h).
Arguments is_ctx {K}. Arguments is_ty {K}. Arguments is_tm {K}. Arguments is_sub {K}.
Arguments premises {K}. Arguments arity {K}. Arguments result {K}.

(* Variables and coherences only, at ⋆ and → types: the context and the type of a coherence *)
Section Pure.
Context {K : Type}.
Fixpoint pure_tm (t : Tm K) : bool := match t with var _ => true | coh _ _ s => pure_sub s | former _ _ _ => false end
with pure_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => pure_sub s && pure_tm t end.
Fixpoint pure_ty (A : Ty K) : bool := match A with
  | star => true | arr B t u => pure_ty B && (pure_tm t && pure_tm u) | arrg _ _ _ (S _) | eqv _ _ _ => false end.
Fixpoint pure_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => pure_ctx G && pure_ty A end.
(* t → u is for objects and for cells of → types. t ≡ u is for every type of cells. *)
(* Arrows in the last gap: over ⋆, and over a type of maps or cells in the last gap *)
Definition has_arrows (A : Ty K) : bool := match A with star | arr _ _ _ => true | _ => false end.
(* The gap of t →_g u over A: 0 over ⋆, a gap of the source over a type of maps, the
   gap of A above that. Gaps are written so that substitution keeps them: 0 is the
   last gap, 1 the first, and k + 2 the gap with k + 1 inputs after it, for
   0 < k + 1 < width. Putting a list for an object variable X turns the two gaps of
   X → T into the first and the last gap of the list, and keeps their numbers. With
   no input, 0 and 1 are the one gap. *)
Definition gap_ok (width : Tm K -> nat) (A : Ty K) (g : nat) : bool := match A with
  | arrg star Sr _ _ => Nat.leb g (Nat.max 1 (width Sr))
  | arrg _ _ _ g' => Nat.eqb g g'
  | _ => Nat.eqb g 0 end.
End Pure.

Section Typing.
Context (K : Type) (T : table K).

Local Notation row_of := (term_rows K T).
(* Every row also has its own arity and result as a premise. So the type of a
   typed term is a type, for every table. *)
Definition given (r : row K) : list (premise K) := is_ty (arity r) (result r) :: premises r.

Inductive ok_ctx : Ctx K -> Type :=
| ok_empty : ok_ctx empty
| ok_extend G A : ok_ctx G -> ok_ty G A -> ok_ctx (extend G A)
with ok_ty : Ctx K -> Ty K -> Type :=
| ok_star G : ok_ty G star
| ok_arr G A t u : has_arrows A = true -> ok_ty G A -> ok_tm G t A -> ok_tm G u A -> ok_ty G (arr A t u)
| ok_eqv G A t u : ok_ty G A -> ok_tm G t A -> ok_tm G u A -> ok_ty G (eqv A t u)
(* a cell in another gap than the last: between maps, or above a cell in that gap *)
| ok_gap G A t u g : gap_ok (width K T) A (S g) = true -> ok_ty G A -> ok_tm G t A -> ok_tm G u A -> ok_ty G (arrg A t u (S g))
with ok_tm : Ctx K -> Tm K -> Ty K -> Type :=
| ok_var G i A : lookup G i = Some A -> ok_tm G (var i) A
| ok_coh G D A t u s : pasting K T D = true -> pure_ctx D = true -> pure_ty (arr A t u) = true ->
    coherence_case K T D A t u || operation_case K T D A t u = true ->
    ok_ctx D -> ok_ty D (arr A t u) -> ok_sub G s D -> ok_tm G (coh D (arr A t u) s) (subst_ty (arr A t u) s)
| ok_former G k ix r s : row_of k ix = Some r -> ok_all (given r) -> ok_sub G s (arity r) ->
    ok_tm G (former k ix s) (subst_ty (result r) s)
with ok_sub : Ctx K -> Sub K -> Ctx K -> Type :=
| ok_nil G : ok_sub G sub_empty empty
| ok_snoc G s D t A : ok_sub G s D -> ok_tm G t (subst_ty A s) -> ok_sub G (sub_extend s t) (extend D A)
with ok_premise : premise K -> Type :=
| ok_is_ctx D : ok_ctx D -> ok_premise (is_ctx D)
| ok_is_ty D A : ok_ctx D -> ok_ty D A -> ok_premise (is_ty D A)
| ok_is_tm D t A : ok_ctx D -> ok_tm D t A -> ok_premise (is_tm D t A)
| ok_is_sub D s E : ok_ctx D -> ok_sub D s E -> ok_premise (is_sub D s E)
with ok_all : list (premise K) -> Type :=
| ok_none : ok_all []
| ok_and h hs : ok_premise h -> ok_all hs -> ok_all (h :: hs).

(* The type is determined by the raw term. *)
Definition candidate (G : Ctx K) (t : Tm K) : option (Ty K) := match t with
  | var i => lookup G i | coh _ A s => Some (subst_ty A s)
  | former k ix s => option_map (fun r => subst_ty (result r) s) (row_of k ix) end.
Lemma ok_candidate G t A : ok_tm G t A -> candidate G t = Some A.
Proof. intros d. destruct d; cbn [candidate]; auto. now rewrite e. Qed.
Theorem ok_unique G t A B : ok_tm G t A -> ok_tm G t B -> A = B.
Proof. intros a b. apply ok_candidate in a, b. congruence. Qed.

(* The checker. Premises are not parts of the term, so they take fuel. *)
Local Notation eq_ty := (eqb_ty K (same_name K T)).
Lemma eq_ty_sound A B : eq_ty A B = true -> A = B.
Proof. apply (eqb_sound K _ (same_name_sound K T)). Qed.
Definition is_type (found : option (Ty K)) (A : Ty K) : bool := match found with Some B => eq_ty B A | None => false end.
Lemma is_type_sound found A : is_type found A = true -> found = Some A.
Proof. destruct found as [B|]; [|discriminate]. intros e. now rewrite (eq_ty_sound _ _ e). Qed.

Section Structural.
Context (check_premises : list (premise K) -> bool).
Fixpoint check_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => check_ctx G && check_ty G A end
with check_ty (G : Ctx K) (A : Ty K) {struct A} : bool := match A with
  | star => true
  | arr B t u => has_arrows B && (check_ty G B && (is_type (infer G t) B && is_type (infer G u) B))
  | arrg B t u (S g) => gap_ok (width K T) B (S g) && (check_ty G B && (is_type (infer G t) B && is_type (infer G u) B))
  | eqv B t u => check_ty G B && (is_type (infer G t) B && is_type (infer G u) B) end
with infer (G : Ctx K) (t : Tm K) {struct t} : option (Ty K) := match t with
  | var i => lookup G i
  | coh D A s => match A with
      | arr B t u => if pasting K T D && (pure_ctx D && (pure_ty (arr B t u) && ((coherence_case K T D B t u || operation_case K T D B t u) &&
            (check_ctx D && (check_ty D A && check_sub G s D)))))
          then Some (subst_ty A s) else None
      | _ => None end
  | former k ix s => match row_of k ix with
      | Some r => if check_premises (given r) && check_sub G s (arity r) then Some (subst_ty (result r) s) else None
      | None => None end end
with check_sub (G : Ctx K) (s : Sub K) (D : Ctx K) {struct s} : bool := match s, D with
  | sub_empty, empty => true
  | sub_extend s t, extend D A => check_sub G s D && is_type (infer G t) (subst_ty A s)
  | _, _ => false end.
Definition check_premise (h : premise K) : bool := match h with
  | is_ctx D => check_ctx D
  | is_ty D A => check_ctx D && check_ty D A
  | is_tm D t A => check_ctx D && is_type (infer D t) A
  | is_sub D s E => check_ctx D && check_sub D s E end.

Context (premises_sound : forall hs, check_premises hs = true -> ok_all hs).
Fixpoint check_ctx_sound G (h : check_ctx G = true) {struct G} : ok_ctx G
with check_ty_sound G A (h : check_ty G A = true) {struct A} : ok_ty G A
with infer_sound G t A (h : infer G t = Some A) {struct t} : ok_tm G t A
with check_sub_sound G s D (h : check_sub G s D = true) {struct s} : ok_sub G s D.
Proof.
  - destruct G as [|G A]; [constructor|]. cbn [check_ctx] in h. apply andb_true_iff in h as [a b].
    exact (ok_extend G A (check_ctx_sound G a) (check_ty_sound G A b)).
  - destruct A as [|B t u [|g]|B t u]; cbn [check_ty] in h; [constructor|..].
    1,2: apply andb_true_iff in h as [a h].
    all: apply andb_true_iff in h as [b h]; apply andb_true_iff in h as [c d]; apply is_type_sound in c, d; constructor; auto.
  - destruct t as [i|D A' s|k ix s]; cbn [infer] in h; [now constructor|..].
    + pose proof (check_ty_sound D A') as tys. pose proof (check_ctx_sound D) as ctxs. pose proof (check_sub_sound G s D) as subs.
      clear check_ctx_sound check_ty_sound infer_sound check_sub_sound. destruct A' as [|B t u [|g]|]; try discriminate. match type of h with (if ?c then _ else _) = _ => destruct c eqn:all; [|discriminate] end.
      injection h as <-. repeat (apply andb_true_iff in all as [? all]). constructor; auto.
    + destruct (row_of k ix) as [r|] eqn:found; [|discriminate].
      match type of h with (if ?c then _ else _) = _ => destruct c eqn:all; [|discriminate] end.
      injection h as <-. apply andb_true_iff in all as [a b].
      exact (ok_former G k ix r s found (premises_sound _ a) (check_sub_sound G s _ b)).
  - destruct s as [|s t], D as [|D A]; cbn [check_sub] in h; try discriminate; [constructor|].
    apply andb_true_iff in h as [a b]. apply is_type_sound in b. constructor; auto.
Qed.
Lemma check_premise_sound h : check_premise h = true -> ok_premise h.
Proof.
  destruct h; cbn [check_premise]; intros all; [constructor; auto using check_ctx_sound|..];
    apply andb_true_iff in all as [a b]; constructor; auto using check_ctx_sound, check_ty_sound, infer_sound, check_sub_sound.
  apply infer_sound. now apply is_type_sound.
Qed.
End Structural.

Fixpoint check_premises (fuel : nat) (hs : list (premise K)) : bool := match fuel with
  | 0 => false | S fuel => forallb (check_premise (check_premises fuel)) hs end.
Lemma check_premises_sound fuel : forall hs, check_premises fuel hs = true -> ok_all hs.
Proof.
  induction fuel as [|fuel IH]; [discriminate|]. cbn [check_premises].
  induction hs as [|h hs IHs]; [constructor|]. cbn [forallb]. intros all. apply andb_true_iff in all as [a b].
  constructor; [exact (check_premise_sound _ IH h a)|auto].
Qed.
Definition checks fuel (G : Ctx K) (t : Tm K) (A : Ty K) : bool :=
  check_ctx (check_premises fuel) G && is_type (infer (check_premises fuel) G t) A.
Theorem checks_sound fuel G t A : checks fuel G t A = true -> ok_ctx G * ok_tm G t A.
Proof.
  unfold checks. intros all. apply andb_true_iff in all as [a b]. pose proof (check_premises_sound fuel) as sound.
  split; [exact (check_ctx_sound _ sound _ a)|]. apply (infer_sound _ sound). now apply is_type_sound.
Qed.
End Typing.
Arguments given {K}.
