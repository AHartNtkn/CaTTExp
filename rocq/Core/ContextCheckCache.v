(* Context checking with a cache of prefixes already checked. Former
   premises can reuse those derivations instead of rechecking them each
   time a later entry compares two large dependent terms. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Desc.
Import ListNotations.

Section CachedChecking.
Context {K : Type} (T : table K).

Fixpoint context_prefixes (G : Ctx K) : list (Ctx K) :=
  G :: match G with empty => [] | extend D _ => context_prefixes D end.

Inductive typed_context_cache : list (Ctx K) -> Type :=
| cache_nil : typed_context_cache []
| cache_ctx G rest :
    ok_ctx K T G -> typed_context_cache rest -> typed_context_cache (G :: rest).

Lemma context_prefixes_typed G :
  ok_ctx K T G -> typed_context_cache (context_prefixes G).
Proof.
  induction 1 as [|D A prefix IH typed]; cbn [context_prefixes].
  - apply cache_ctx; constructor.
  - apply cache_ctx; [now constructor|exact IH].
Qed.

Fixpoint cached_context (cache : list (Ctx K)) (G : Ctx K) : bool :=
  match cache with
  | [] => false
  | D :: rest =>
      if Nat.eqb (len G) (len D) then
        if eqb_ctx K (same_name K T) G D then true else cached_context rest G
      else cached_context rest G
  end.

Lemma cached_context_ok cache G :
  typed_context_cache cache -> cached_context cache G = true -> ok_ctx K T G.
Proof.
  induction 1 as [|D rest typed _ IH]; cbn [cached_context]; [discriminate|].
  destruct (Nat.eqb (len G) (len D)); [|exact IH].
  destruct (eqb_ctx K (same_name K T) G D) eqn:found; [|exact IH].
  intros _. apply (proj1 (proj2 (proj2 (eqb_sound K _ (same_name_sound K T)))))
    in found as ->.
  exact typed.
Qed.

Fixpoint cached_premises (cache : list (Ctx K)) (fuel : nat) (ps : list (premise K)) :=
  match fuel with
  | 0 => false
  | S smaller =>
      let recur := cached_premises cache smaller in
      let ctx G := if cached_context cache G then true else check_ctx K T recur G in
      forallb (fun p => match p with
        | is_ctx G => ctx G
        | is_ty G A => ctx G && check_ty K T recur G A
        | is_tm G t A => ctx G && is_type K T (infer K T recur G t) A
        | is_sub G s D => ctx G && check_sub K T recur G s D
        end) ps
  end.

Lemma cached_premises_ok cache fuel :
  typed_context_cache cache ->
  forall ps, cached_premises cache fuel ps = true -> ok_all K T ps.
Proof.
  intros certified. induction fuel as [|fuel IH]; [discriminate|].
  assert (context_ok : forall G,
    (if cached_context cache G then true else check_ctx K T (cached_premises cache fuel) G) =
      true -> ok_ctx K T G).
  { intros G. destruct (cached_context cache G) eqn:found.
    - intros _. exact (cached_context_ok _ _ certified found).
    - exact (check_ctx_sound K T _ IH G). }
  induction ps as [|p ps rest]; [intros; constructor|].
  cbn [cached_premises forallb]. intros checked.
  apply andb_true_iff in checked as [here later].
  constructor; [|exact (rest later)].
  destruct p as [G|G A|G t A|G s D].
  - exact (ok_is_ctx K T G (context_ok G here)).
  - apply andb_true_iff in here as [ctx part].
    exact (ok_is_ty K T G A (context_ok G ctx) (check_ty_sound K T _ IH _ _ part)).
  - apply andb_true_iff in here as [ctx part].
    exact (ok_is_tm K T G t A (context_ok G ctx)
      (infer_sound K T _ IH _ _ _ (is_type_sound K T _ _ part))).
  - apply andb_true_iff in here as [ctx part].
    exact (ok_is_sub K T G s D (context_ok G ctx) (check_sub_sound K T _ IH _ _ _ part)).
Qed.

(* Check an entry of a telescope once the preceding entries have been typed. *)
Definition check_ctx_entry fuel (G : Ctx K) j : bool :=
  let D := take j G in
  match lookup G j with
  | Some A => check_ty K T (cached_premises (context_prefixes D) fuel) D A
  | None => false
  end.

Theorem check_ctx_entry_sound fuel G j :
  ok_ctx K T (take j G) ->
  check_ctx_entry fuel G j = true ->
  ok_ctx K T (take (S j) G).
Proof.
  intros prefix. unfold check_ctx_entry.
  destruct (lookup G j) as [A|] eqn:found; [|discriminate].
  intros entry. rewrite (Desc.take_next _ _ _ found).
  apply ok_extend; [exact prefix|].
  exact (check_ty_sound K T _
    (cached_premises_ok _ _ (context_prefixes_typed _ prefix)) _ _ entry).
Qed.
End CachedChecking.

Print Assumptions check_ctx_entry_sound.
