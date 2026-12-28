(* Order candidates so a producer of an input face precedes its consumer. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import GeneratorEquality.

Definition candidate := (gcell * list gcell * list gcell)%type.
Definition candidate_generator (c : candidate) : gcell := fst (fst c).
Definition candidate_negative (c : candidate) : list gcell := snd (fst c).
Definition candidate_positive (c : candidate) : list gcell := snd c.

Definition candidate_of (D : look) (G : gcell) : candidate :=
  (G, part D true [G], part D false [G]).

Definition source_b (positives : list gcell) (c : candidate) : bool :=
  negb (existsb (fun H => existsb (eqg H) positives) (candidate_negative c)).

(* Find the first source and remove just that occurrence. *)
Fixpoint take_source (positives : list gcell) (cs : list candidate)
    : option (candidate * list candidate) :=
  match cs with
  | [] => None
  | c :: cs =>
      if source_b positives c then Some (c, cs)
      else option_map (fun '(first, rest) => (first, c :: rest)) (take_source positives cs)
  end.

Fixpoint peel_candidates (remaining : nat) (cs : list candidate) : option (list candidate) :=
  match cs with
  | [] => Some []
  | _ :: _ =>
      match remaining with
      | 0 => None
      | S remaining =>
          match take_source (flat_map candidate_positive cs) cs with
          | Some (first, rest) => option_map (cons first) (peel_candidates remaining rest)
          | None => None
          end
      end
  end.

Definition order_candidates (cs : list candidate) : option (list candidate) :=
  peel_candidates (length cs) cs.
