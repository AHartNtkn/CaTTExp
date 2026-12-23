(* A list of definitions, checked one after another: each is typed over the
   ones before it. The whole list then is a table of definitions in the sense of
   Core/Definitions.v, so it is conservative. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Maps Core.Definitions.
Import ListNotations.

(* The name n does not occur, indexes included. *)
Section Fresh.
Context {K : Type} (same : K -> K -> bool) (n : K).
Fixpoint fresh_ty (A : Ty K) : bool := match A with
  | star => true | arr B t u | eqv B t u => fresh_ty B && (fresh_tm t && fresh_tm u)
  | tformer k ix s => fresh_data ix && fresh_sub s end
with fresh_tm (t : Tm K) : bool := match t with
  | var _ => true | coh D A s => fresh_ctx D && (fresh_ty A && fresh_sub s)
  | former k ix s => negb (same k n) && (fresh_data ix && fresh_sub s) end
with fresh_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => fresh_ctx G && fresh_ty A end
with fresh_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => fresh_sub s && fresh_tm t end
with fresh_data (d : Data K) : bool := match d with
  | d_nil => true | d_ctx G _ d => fresh_ctx G && fresh_data d | d_ty A d => fresh_ty A && fresh_data d
  | d_tm t d => fresh_tm t && fresh_data d | d_sub s d => fresh_sub s && fresh_data d end.
(* Two maps that differ at n only agree where n does not occur. *)
Lemma maps_agree {L} (m m' : @table_map K L) :
  (forall k ix0 ix, same k n = false -> tm_image m k ix0 ix = tm_image m' k ix0 ix) -> (forall k ix, ty_image m k ix = ty_image m' k ix) ->
  (forall n, reverse m n = reverse m' n) -> (forall D0 A0 D A s, coh_image m D0 A0 D A s = coh_image m' D0 A0 D A s) ->
  (forall A, fresh_ty A = true -> map_ty m A = map_ty m' A) /\ (forall t, fresh_tm t = true -> map_tm m t = map_tm m' t) /\
  (forall G, fresh_ctx G = true -> map_ctx m G = map_ctx m' G) /\ (forall s, fresh_sub s = true -> map_sub m s = map_sub m' s) /\
  (forall d, fresh_data d = true -> map_data m d = map_data m' d).
Proof.
  intros terms types same_reverse same_coh. apply syntax_data_ind; intros; cbn [fresh_ty fresh_tm fresh_ctx fresh_sub fresh_data] in *; rewrite ?andb_true_iff, ?negb_true_iff in *;
    simpl;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => rewrite (H h); clear H end;
    rewrite ?types, ?same_reverse, ?same_coh; try rewrite terms by assumption; reflexivity.
Qed.
End Fresh.

Section Registry.
Context {K : Type} (base : table K) (nat_ : natural base).
Local Notation same := (same_name K base).
Hypothesis same_refl : forall k, same k k = true.
(* The names of the rules *)
Context (reserved : K -> bool).
Hypothesis unreserved : forall k ix, reserved k = false -> term_rows K base k ix = None.

(* Latest first *)
Fixpoint registered (es : list (K * definition)) : definitions := match es with
  | [] => fun _ => None
  | (n, d) :: es => fun k => if same k n
      then Some {| def_arity := def_arity d; def_result := def_result d; def_body := map_tm (unfold base (registered es)) (def_body d) |}
      else registered es k end.
Definition fresh_entry n (d : definition) := fresh_ctx same n (def_arity d) && fresh_ty same n (def_result d).
Fixpoint fresh_all n (es : list (K * definition)) : bool := match es with
  | [] => true | (l, d) :: es => fresh_entry n d && fresh_all n es end.
Inductive ok_list : list (K * definition) -> Type :=
| ok_no_definitions : ok_list []
| ok_definition n d es : ok_list es -> reserved n = false -> is_var (def_body d) = false -> fresh_entry n d = true -> fresh_all n es = true ->
    ok_tm K (with_definitions base (registered es)) (def_arity d) (def_body d) (def_result d) -> ok_list ((n, d) :: es).

Lemma registered_apart es : ok_list es -> separate base (registered es).
Proof.
  induction 1 as [|n d es all IH free body f1 f2 typed]; [now split|]. split; cbn [registered].
  - intros k ix r found. destruct (same k n) eqn:e; [|exact (proj1 IH k ix r found)]. apply (same_name_sound K base) in e. subst. now rewrite unreserved in found.
  - intros k e. destruct (same k n); [|apply (proj2 IH)]. intros [= <-]. cbn [def_body]. now apply unfold_solid.
Qed.
Lemma more n d es e : fresh_entry n e = true ->
  entry_ok base (registered es) e -> entry_ok base (registered ((n, d) :: es)) e.
Proof.
  intros f. unfold entry_ok. unfold fresh_entry in f. apply andb_true_iff in f as [f1 f2].
  destruct (maps_agree same n (unfold base (registered es)) (unfold base (registered ((n, d) :: es)))) as [tys [_ [ctxs _]]].
  - intros k' ix0 ix other. cbn [unfold tm_image registered]. now rewrite other.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite (tys _ f2), (ctxs _ f1).
Qed.
Lemma registered_fresh n es k e : fresh_all n es = true -> registered es k = Some e -> fresh_entry n e = true.
Proof.
  induction es as [|[l d] es IH]; [discriminate|]. cbn [fresh_all registered]. intros [a b]%andb_true_iff.
  destruct (same k l); [intros [= <-]; exact a|exact (IH b)].
Qed.
Theorem registered_ok es : ok_list es -> forall k e, registered es k = Some e -> entry_ok base (registered es) e.
Proof.
  induction 1 as [|n d es all IH free body_ f1 f2 typed]; [discriminate|]. intros k e here. cbn [registered] in here.
  destruct (same k n) eqn:is_n.
  - injection here as <-. unfold entry_ok. cbn [def_arity def_result def_body].
    pose proof (unfold_tm_ok base nat_ (registered es) (registered_apart es all) IH _ _ _ typed) as body.
    pose proof f1 as f. unfold fresh_entry in f. apply andb_true_iff in f as [g1 g2].
    destruct (maps_agree same n (unfold base (registered es)) (unfold base (registered ((n, d) :: es)))) as [tys [_ [ctxs _]]].
    + intros k' ix0 ix other. cbn [unfold tm_image registered]. now rewrite other.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + now rewrite <- (tys _ g2), <- (ctxs _ g1).
  - apply more; eauto using registered_fresh.
Qed.
(* A term over a checked list, with every definition unfolded, is a term of the table without them. *)
Theorem registry_conservative es G t A : ok_list es -> ok_tm K (with_definitions base (registered es)) G t A ->
  ok_tm K base (map_ctx (unfold base (registered es)) G) (map_tm (unfold base (registered es)) t) (map_ty (unfold base (registered es)) A).
Proof. intros all. exact (unfold_tm_ok base nat_ (registered es) (registered_apart es all) (registered_ok es all) G t A). Qed.

(* The checker *)
Fixpoint check_list fuel (es : list (K * definition)) : bool := match es with
  | [] => true
  | (n, d) :: es => check_list fuel es && (negb (reserved n || is_var (def_body d)) && (fresh_entry n d && (fresh_all n es &&
      checks K (with_definitions base (registered es)) fuel (def_arity d) (def_body d) (def_result d)))) end.
Theorem check_list_sound fuel es : check_list fuel es = true -> ok_list es.
Proof.
  induction es as [|[n d] es IH]; [constructor|]. cbn [check_list]. intros all.
  apply andb_true_iff in all as [a all]. apply andb_true_iff in all as [b all]. apply andb_true_iff in all as [c all]. apply andb_true_iff in all as [e f].
  apply negb_true_iff, orb_false_iff in b as [b1 b2].
  constructor; auto. exact (snd (checks_sound _ _ _ _ _ _ f)).
Qed.
End Registry.
