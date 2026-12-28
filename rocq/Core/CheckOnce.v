(* The checker of Core/Typing.v with a table of what it has checked. [checks] checks the premises
   of a former and the context and type of a coherence again at every use. In a large closed term
   the same few heads occur thousands of times. [checks_once] keeps each head, with its row, in a
   list the first time and looks it up afterwards. It accepts only typed terms
   ([checks_once_sound]). Proofs that run the checker on a closed term use it; the theorems on
   completeness (Core/CheckerComplete.v) are about [checks]. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing.
Import ListNotations.

Section Once.
Context (K : Type) (T : table K).
Local Abbreviation row_of := (term_rows K T).
Local Abbreviation eq_ty := (eqb_ty K (same_name K T)).
Local Abbreviation eq_ctx := (eqb_ctx K (same_name K T)).
Local Abbreviation eq_data := (eqb_data K (same_name K T)).
Local Abbreviation ok_ctx := (ok_ctx K T).
Local Abbreviation ok_ty := (ok_ty K T).
Local Abbreviation ok_tm := (ok_tm K T).
Local Abbreviation ok_sub := (ok_sub K T).
Local Abbreviation ok_premise := (ok_premise K T).
Local Abbreviation ok_all := (ok_all K T).

(* A head that has been checked, and what that says. *)
Inductive head := coherence (D : Ctx K) (A : Ty K) | formed (k : K) (ix : Data K) (r : row K).
Definition ok_head (h : head) : Type := match h with
  | coherence D A => forall G s, ok_sub G s D -> ok_tm G (coh D A s) (subst_ty A s)
  | formed k ix r => forall G s, ok_sub G s (arity r) -> ok_tm G (former k ix s) (subst_ty (result r) s) end.
Fixpoint ok_heads (c : list head) : Type := match c with [] => unit | h :: c => ok_head h * ok_heads c end.
Fixpoint find_coherence (D : Ctx K) (A : Ty K) (c : list head) : bool := match c with
  | [] => false
  | coherence E B :: c => if eq_ty A B && eq_ctx D E then true else find_coherence D A c
  | _ :: c => find_coherence D A c end.
Fixpoint find_row (k : K) (ix : Data K) (c : list head) : option (row K) := match c with
  | [] => None
  | formed l j r :: c => if same_name K T k l && eq_data ix j then Some r else find_row k ix c
  | _ :: c => find_row k ix c end.
Lemma find_coherence_sound D A c : ok_heads c -> find_coherence D A c = true -> ok_head (coherence D A).
Proof.
  induction c as [|[E B|l j r] c IH]; cbn [find_coherence ok_heads]; [discriminate| |intros [_ o]; auto].
  intros [h o]. destruct (eq_ty A B) eqn:a; [|auto]. destruct (eq_ctx D E) eqn:d; [|auto]. intros _.
  apply (eqb_sound K _ (same_name_sound K T)) in a, d. now subst.
Qed.
Lemma find_row_sound k ix c r : ok_heads c -> find_row k ix c = Some r -> ok_head (formed k ix r).
Proof.
  induction c as [|[E B|l j r'] c IH]; cbn [find_row ok_heads]; [discriminate|intros [_ o]; auto|].
  intros [h o]. destruct (same_name K T k l) eqn:a; [|auto]. destruct (eq_data ix j) eqn:d; [|auto]. intros e. injection e as <-.
  apply (same_name_sound K T) in a. apply (eqb_sound K _ (same_name_sound K T)) in d. now subst.
Qed.

Local Notation "'try' p <- x ; y" := (match x with Some p => y | None => None end) (at level 200, p pattern, x at level 100, y at level 200).
Local Notation "'need' b ; y" := (if b then y else None) (at level 200, b at level 100, y at level 200).
Section Structural.
Context (check_premises : list head -> list (premise K) -> option (list head)).
Fixpoint once_ctx (c : list head) (G : Ctx K) : option (list head) := match G with
  | empty => Some c
  | extend G A => try c <- once_ctx c G; once_ty c G A end
with once_ty (c : list head) (G : Ctx K) (A : Ty K) {struct A} : option (list head) := match A with
  | star => Some c
  | arr B t u => need has_arrows B;
      (try c <- once_ty c G B; try (B1, c) <- once_tm c G t; need eq_ty B1 B; (try (B2, c) <- once_tm c G u; need eq_ty B2 B; (Some c)))
  | arrg B t u (S g) => need gap_ok (width K T) B (S g);
      (try c <- once_ty c G B; try (B1, c) <- once_tm c G t; need eq_ty B1 B; (try (B2, c) <- once_tm c G u; need eq_ty B2 B; (Some c)))
  | eqv B t u => try c <- once_ty c G B; try (B1, c) <- once_tm c G t; need eq_ty B1 B; (try (B2, c) <- once_tm c G u; need eq_ty B2 B; (Some c)) end
with once_tm (c : list head) (G : Ctx K) (t : Tm K) {struct t} : option (Ty K * list head) := match t with
  | var i => try A <- lookup G i; Some (A, c)
  | coh D A s => match A with
      | arr B t u =>
          try c <- (if find_coherence D A c then Some c else
            need pasting K T D && (pure_ctx D && (pure_ty A && (coherence_case K T D B t u || operation_case K T D B t u)));
            (try c <- once_ctx c D; try c <- once_ty c D A; Some (coherence D A :: c)));
          try c <- once_sub c G s D; Some (subst_ty A s, c)
      | _ => None end
  | former k ix s =>
      try (r, c) <- (match find_row k ix c with Some r => Some (r, c) | None =>
        try r <- row_of k ix; try c <- check_premises c (given r); Some (r, formed k ix r :: c) end);
      try c <- once_sub c G s (arity r); Some (subst_ty (result r) s, c) end
with once_sub (c : list head) (G : Ctx K) (s : Sub K) (D : Ctx K) {struct s} : option (list head) := match s, D with
  | sub_empty, empty => Some c
  | sub_extend s t, extend D A => try c <- once_sub c G s D; try (B, c) <- once_tm c G t; need eq_ty B (subst_ty A s); (Some c)
  | _, _ => None end.
Definition once_premise (c : list head) (h : premise K) : option (list head) := match h with
  | is_ctx D => once_ctx c D
  | is_ty D A => try c <- once_ctx c D; once_ty c D A
  | is_tm D t A => try c <- once_ctx c D; try (B, c) <- once_tm c D t; need eq_ty B A; Some c
  | is_sub D s E => try c <- once_ctx c D; once_sub c D s E end.
Fixpoint once_each (c : list head) (hs : list (premise K)) : option (list head) := match hs with
  | [] => Some c | h :: hs => try c <- once_premise c h; once_each c hs end.

Context (premises_sound : forall hs c c', ok_heads c -> check_premises c hs = Some c' -> ok_all hs * ok_heads c').
Local Ltac step h := match type of h with
  | (match ?x with Some _ => _ | None => None end) = _ => let e := fresh "e" in destruct x as [?|] eqn:e; [|discriminate h]
  | (let '(_, _) := ?p in _) = _ => destruct p as [? ?]
  | (if ?b then _ else None) = _ => let e := fresh "e" in destruct b eqn:e; [|discriminate h]
  | Some _ = Some _ => injection h as <- <- || injection h as <- end.
Local Ltac steps h := repeat step h.
Local Ltac same := repeat match goal with e : eq_ty _ _ = true |- _ => apply (eqb_sound K _ (same_name_sound K T)) in e; subst end.
Fixpoint once_ctx_sound c G c' (o : ok_heads c) (h : once_ctx c G = Some c') {struct G} : ok_ctx G * ok_heads c'
with once_ty_sound c G A c' (o : ok_heads c) (h : once_ty c G A = Some c') {struct A} : ok_ty G A * ok_heads c'
with once_tm_sound c G t A c' (o : ok_heads c) (h : once_tm c G t = Some (A, c')) {struct t} : ok_tm G t A * ok_heads c'
with once_sub_sound c G s D c' (o : ok_heads c) (h : once_sub c G s D = Some c') {struct s} : ok_sub G s D * ok_heads c'.
Proof.
  - destruct G as [|G A]; cbn [once_ctx] in h; [injection h as <-; split; [constructor|exact o]|].
    step h. destruct (once_ctx_sound _ _ _ o e) as [g o1]. destruct (once_ty_sound _ _ _ _ o1 h) as [a o2]. split; [now constructor|exact o2].
  - destruct A as [|B t u [|g]|B t u]; cbn [once_ty] in h; [injection h as <-; split; [constructor|exact o]|steps h; same..].
    all: match goal with
      b : once_ty _ _ _ = Some ?c1, x : once_tm ?c1 _ _ = Some (_, ?c2), y : once_tm ?c2 _ _ = Some _ |- _ =>
        destruct (once_ty_sound _ _ _ _ o b) as [w o1]; destruct (once_tm_sound _ _ _ _ _ o1 x) as [dt o2]; destruct (once_tm_sound _ _ _ _ _ o2 y) as [du o3] end.
    all: split; [now constructor|exact o3].
  - destruct t as [i|D A' s|k ix s]; cbn [once_tm] in h.
    + steps h. split; [now apply ok_var|exact o].
    + pose proof (fun c => once_ty_sound c D A') as tys. pose proof (fun c => once_ctx_sound c D) as ctxs. pose proof (fun c => once_sub_sound c G s D) as subs.
      clear once_ctx_sound once_ty_sound once_tm_sound once_sub_sound.
      destruct A' as [|B t u [|g]|]; try discriminate.
      match type of h with (match ?x with Some _ => _ | None => None end) = _ => destruct x as [c1|] eqn:found; [|discriminate h] end.
      assert (known : ok_head (coherence D (arr B t u)) * ok_heads c1).
      { destruct (find_coherence D (arr B t u) c) eqn:f; [injection found as <-; split; [exact (find_coherence_sound _ _ _ o f)|exact o]|].
        steps found. destruct (ctxs _ _ o e0) as [w o1]. destruct (tys _ _ o1 e1) as [a o2].
        repeat (apply andb_true_iff in e as [? e]). split; [|split; [|exact o2]]; intros G' s' d; constructor; auto. }
      destruct known as [k o1]. steps h. destruct (subs _ _ o1 e) as [d o2]. split; [exact (k _ _ d)|exact o2].
    + match type of h with (match ?x with Some _ => _ | None => None end) = _ => destruct x as [[r c1]|] eqn:found; [|discriminate h] end.
      assert (known : ok_head (formed k ix r) * ok_heads c1).
      { destruct (find_row k ix c) as [r'|] eqn:f; [injection found as -> <-; split; [exact (find_row_sound _ _ _ _ o f)|exact o]|].
        destruct (row_of k ix) as [r'|] eqn:row; [|discriminate found]. steps found.
        destruct (premises_sound _ _ _ o e) as [a o1]. split; [|split; [|exact o1]]; intros G' s' d; exact (ok_former _ _ G' k ix _ s' row a d). }
      destruct known as [w o1]. steps h. destruct (once_sub_sound _ _ _ _ _ o1 e) as [d o2]. split; [exact (w _ _ d)|exact o2].
  - destruct s as [|s t], D as [|D A]; cbn [once_sub] in h; try discriminate; [injection h as <-; split; [constructor|exact o]|].
    steps h. same. destruct (once_sub_sound _ _ _ _ _ o e) as [d o1]. destruct (once_tm_sound _ _ _ _ _ o1 e0) as [a o2].
    split; [now constructor|exact o2].
Qed.
Lemma once_each_sound hs : forall c c', ok_heads c -> once_each c hs = Some c' -> ok_all hs * ok_heads c'.
Proof.
  induction hs as [|h hs IH]; intros c c' o; cbn [once_each]; intros e; [injection e as <-; split; [constructor|exact o]|].
  step e. assert (p : ok_premise h * ok_heads l).
  { destruct h; cbn [once_premise] in e0; steps e0; same.
    - destruct (once_ctx_sound _ _ _ o e0). split; [now constructor|assumption].
    - destruct (once_ctx_sound _ _ _ o e1) as [w o1]. destruct (once_ty_sound _ _ _ _ o1 e0). split; [now constructor|assumption].
    - destruct (once_ctx_sound _ _ _ o e1) as [w o1]. destruct (once_tm_sound _ _ _ _ _ o1 e2). split; [now constructor|assumption].
    - destruct (once_ctx_sound _ _ _ o e1) as [w o1]. destruct (once_sub_sound _ _ _ _ _ o1 e0). split; [now constructor|assumption]. }
  destruct p as [p o1]. destruct (IH _ _ o1 e) as [q o2]. split; [now constructor|exact o2].
Qed.
End Structural.

(* Premises are not parts of the term, so they take fuel, as in Core/Typing.v. *)
Fixpoint once_premises (fuel : nat) (c : list head) (hs : list (premise K)) : option (list head) := match fuel with
  | 0 => None | S fuel => once_each (once_premises fuel) c hs end.
Lemma once_premises_sound fuel : forall hs c c', ok_heads c -> once_premises fuel c hs = Some c' -> ok_all hs * ok_heads c'.
Proof.
  induction fuel as [|fuel IH]; [discriminate|]. intros hs c c' o e. exact (once_each_sound _ IH hs c c' o e).
Qed.
Definition checks_once (fuel : nat) (G : Ctx K) (t : Tm K) (A : Ty K) : bool :=
  match once_ctx (once_premises fuel) [] G with
  | Some c => match once_tm (once_premises fuel) c G t with Some (B, _) => eq_ty B A | None => false end
  | None => false end.
Theorem checks_once_sound fuel G t A : checks_once fuel G t A = true -> ok_ctx G * ok_tm G t A.
Proof.
  unfold checks_once. destruct (once_ctx _ [] G) as [c|] eqn:g; [|discriminate]. destruct (once_tm _ c G t) as [[B c']|] eqn:a; [|discriminate].
  intros e. apply (eqb_sound K _ (same_name_sound K T)) in e. subst B. pose proof (once_premises_sound fuel) as sound.
  destruct (once_ctx_sound _ sound [] G c tt g) as [w o]. destruct (once_tm_sound _ sound c G t A c' o a) as [d _]. now split.
Qed.
(* The same in a context that is known to be well formed. *)
Definition has_type_once (fuel : nat) (G : Ctx K) (t : Tm K) (A : Ty K) : bool :=
  match once_tm (once_premises fuel) [] G t with Some (B, _) => eq_ty B A | None => false end.
Lemma has_type_once_sound fuel G t A : has_type_once fuel G t A = true -> ok_tm G t A.
Proof.
  unfold has_type_once. destruct (once_tm _ [] G t) as [[B c]|] eqn:a; [|discriminate]. intros e. apply (eqb_sound K _ (same_name_sound K T)) in e. subst B.
  exact (fst (once_tm_sound _ (once_premises_sound fuel) [] G t A c tt a)).
Qed.
(* A list of judgments, with one table of heads for all of them. *)
Definition all_once (hs : list (premise K)) : bool := match once_premises 60 [] hs with Some _ => true | None => false end.
Theorem all_once_sound hs : all_once hs = true -> ok_all hs.
Proof. unfold all_once. destruct (once_premises 60 [] hs) as [c|] eqn:e; [|discriminate]. intros _. exact (fst (once_premises_sound 60 hs [] c tt e)). Qed.
End Once.
Arguments all_once {K}. Arguments all_once_sound {K}.
