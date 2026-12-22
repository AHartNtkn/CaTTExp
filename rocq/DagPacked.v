From Stdlib Require Import Uint63 PrimString PArray ZArith Lists.List Bool.Bool.
From CaTTExp Require Import DagTable DagSchedule.
Import ListNotations.
Open Scope uint63_scope.

(* Each block ends at a record boundary. A record contains base-32 numbers
   followed by '!'. Codes 93..124 continue a number, and 48..79 end it. *)
Definition packed_nat n := Z.to_nat (Uint63.to_Z n).
Fixpoint packed_positive (fuel : nat) (n : int) : positive :=
  match fuel with
  | O => xH
  | S remaining =>
      if n <? 2 then xH else
      let prefix := packed_positive remaining (n >> 1) in
      if (n land 1) =? 0 then xO prefix else xI prefix
  end.

Definition packed_ref_uncached n : reference :=
  if n =? 0 then xH else Pos.succ (packed_positive 63 n).

Fixpoint fill_packed_references fuel i id (table : PArray.array reference) :=
  match fuel with
  | O => table
  | S rest => fill_packed_references rest (i + 1) (Pos.succ id) (PArray.set table i id)
  end.

Definition packed_references count :=
  let table := PArray.make count xH in
  fill_packed_references (packed_nat (PArray.length table)) 0 xH table.

Definition packed_ref (refs : PArray.array reference) n :=
  if n <? PArray.length refs then PArray.get refs n else packed_ref_uncached n.

Fixpoint packed_type refs (words : list int) (A : rty) : option rty :=
  match words with
  | [] => Some A
  | x :: y :: rest => packed_type refs rest (rarr A (packed_ref refs x) (packed_ref refs y))
  | _ => None
  end.

Definition packed_item refs (words : list int) : option item :=
  match words with
  | tag :: fields =>
      if tag =? 0 then match fields with [i] => Some (item_var (packed_nat i)) | _ => None end
      else if tag =? 1 then
        match fields with h :: args => Some (item_coh (packed_ref refs h) (map (packed_ref refs) args))
        | [] => None end
      else if tag =? 2 then match fields with [] => Some item_empty | _ => None end
      else
        match fields with
        | c :: ty =>
            if tag =? 3 then option_map (item_extend (packed_ref refs c)) (packed_type refs ty rstar)
            else if tag =? 4 then option_map (item_head (packed_ref refs c)) (packed_type refs ty rstar)
            else None
        | [] => None
        end
  | [] => None
  end.

Definition packed_action refs (words : list int) : option action :=
  match words with
  | tag :: c :: fields =>
      if tag =? 0 then match fields with [] => Some (check_context (packed_ref refs c)) | _ => None end
      else if tag =? 1 then
        match fields with [] => Some (check_coherence_head (packed_ref refs c)) | _ => None end
      else if tag =? 2 then
        match fields with
        | t :: ty => option_map (check_term_claim (packed_ref refs c) (packed_ref refs t)) (packed_type refs ty rstar)
        | [] => None
        end
      else None
  | _ => None
  end.

Definition packed_pair refs (words : list int) : option (reference * reference) :=
  match words with
  | [q; r] => Some (packed_ref refs q, packed_ref refs r)
  | _ => None
  end.

Section Decode.
Context {A : Type} (row : list int -> option A).

Fixpoint decode_block (s : PrimString.string) (fuel : nat) (i value : int)
    (pending : bool) (words : list int) (acc : list A) : option (list A) :=
  match fuel with
  | O =>
      match pending, words with false, [] => Some acc | _, _ => None end
  | S remaining =>
      let code := PrimString.get s i in
      if code =? 33 then
        if pending then None else
        match row (rev words) with
        | Some item => decode_block s remaining (i + 1) 0 false [] (item :: acc)
        | None => None
        end
      else if value <=? 288230376151711743 then
        if (48 <=? code) && (code <? 80) then
          decode_block s remaining (i + 1) 0 false ((value * 32 + code - 48) :: words) acc
        else if (93 <=? code) && (code <? 125) then
          decode_block s remaining (i + 1) (value * 32 + code - 93) true words acc
        else None
      else None
  end.

Fixpoint decode_blocks blocks acc :=
  match blocks with
  | [] => Some (rev' acc)
  | s :: rest =>
      match decode_block s (packed_nat (PrimString.length s)) 0 0 false [] acc with
      | Some decoded => decode_blocks rest decoded
      | None => None
      end
  end.

Definition decode_packed blocks := decode_blocks blocks [].
End Decode.

From CaTTExp Require Import Syntax TypingWith DagIndexed DagQueryEq.

Definition packed_external_check sig side hint items actions root expected :=
  match items, actions, expected with
  | Some sample, Some schedule, Some target =>
      check_external_with sig side hint sample schedule root target
  | _, _, _ => false
  end.

Definition packed_external_answer sig side expected : Prop :=
  exists target Q G t A,
    expected = Some target /\
    @read_indexed (constants sig) (external_items target) = Some Q /\
    ctx_at (decoded Q) (external_ctx target) = Some G /\
    eval_rty (decoded Q) (external_ty target) = Some A /\
    inhabited (wf_tm sig side G t A).

Theorem packed_external_sound sig side hint items actions root expected :
  (forall count index c A D B t u,
    indexed_sound index -> ctx_at (decoded index) c = Some D ->
    eval_rty (decoded index) A = Some (arr B t u) ->
    hint count index c A = true -> side D B t u = true) ->
  packed_external_check sig side hint items actions root expected = true ->
  packed_external_answer sig side expected.
Proof.
  intros valid. destruct items as [sample|], actions as [schedule|], expected as [target|];
    try discriminate.
  cbn [packed_external_check]. intros accepted.
  destruct (check_external_with_sound sig side hint valid sample schedule root target accepted)
    as (Q & R & G & t & A & [[[[[decode_q decode_r] context] term] ty] typed]).
  exists target, Q, G, t, A. repeat split; assumption.
Qed.
