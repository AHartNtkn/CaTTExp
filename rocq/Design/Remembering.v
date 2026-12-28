(* A checker that remembers the rows whose premises it has checked.

   The checker of Core/Typing.v checks the premises of a head again wherever the head occurs. In the terms of
   Design/OverSortExamples.v the same few rows, each over a long signature, occur hundreds of times. Here the
   rows found so far are passed along: a head (k, ix) with its row is kept once the premises of the row are
   checked. [remembers_sound]: what this checker accepts is well typed, in any table. *)
From Stdlib Require Import Arith.PeanoNat NArith Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing.
Import ListNotations.

Section Remembering.
Context {K : Type} (T : table K).
(* the size of an index, a first test that is quick to compare *)
Fixpoint z_ty (A : Ty K) : N := match A with star => 1 | arrg B t u _ | eqv B t u => 1 + z_ty B + z_tm t + z_tm u end
with z_tm (t : Tm K) : N := match t with var i => 1 + N.of_nat i | coh D A s => 2 + z_ctx D + z_ty A + z_sub s | former _ d s => 3 + z_data d + z_sub s end
with z_ctx (G : Ctx K) : N := match G with empty => 1 | extend G A => 1 + z_ctx G + z_ty A end
with z_sub (s : Sub K) : N := match s with sub_empty => 1 | sub_extend s t => 1 + z_sub s + z_tm t end
with z_data (d : Data K) : N := match d with d_nil => 1 | d_ctx G _ d => 1 + z_ctx G + z_data d | d_ty A d => 1 + z_ty A + z_data d
  | d_tm t d => 1 + z_tm t + z_data d | d_sub s d => 1 + z_sub s + z_data d end.
Record entry := { e_key : K; e_size : N; e_ix : Data K; e_row : row K }.
Definition memory := list entry.
Fixpoint recall (m : memory) k n (ix : Data K) : option (row K) := match m with
  | [] => None
  | e :: m => if same_name K T (e_key e) k && (N.eqb (e_size e) n && eqb_data K (same_name K T) (e_ix e) ix) then Some (e_row e) else recall m k n ix end.
Definition kept (e : entry) : Type := ((term_rows K T (e_key e) (e_ix e) = Some (e_row e)) * ok_all K T (given (e_row e)))%type.
Fixpoint all_kept (m : memory) : Type := match m with [] => unit | e :: m => (kept e * all_kept m)%type end.
Lemma recall_sound m k n ix r : all_kept m -> recall m k n ix = Some r -> (term_rows K T k ix = Some r) * ok_all K T (given r).
Proof.
  induction m as [|e m IH]; [discriminate|]. cbn [recall all_kept]. intros [a b].
  destruct (same_name K T (e_key e) k && _) eqn:c; [|now apply IH]. intros [= <-].
  apply andb_true_iff in c as [c d]. apply andb_true_iff in d as [_ d].
  apply (same_name_sound K T) in c. apply (proj2 (proj2 (proj2 (proj2 (eqb_sound K _ (same_name_sound K T)))))) in d. subst. exact a.
Qed.

Section Structural.
Context (check_premises : memory -> list (premise K) -> memory * bool).
Local Notation is_type := (is_type K T).
Fixpoint m_ctx (m : memory) (G : Ctx K) : memory * bool := match G with
  | empty => (m, true)
  | extend G A => let '(m, a) := m_ctx m G in if a then m_ty m G A else (m, false) end
with m_ty (m : memory) (G : Ctx K) (A : Ty K) {struct A} : memory * bool :=
  let ends B t u := let '(m, a) := m_ty m G B in if a then let '(m, x) := m_tm m G t in if is_type x B then let '(m, y) := m_tm m G u in (m, is_type y B) else (m, false) else (m, false) in
  match A with
  | star => (m, true)
  | arr B t u => if has_arrows B then ends B t u else (m, false)
  | arrg B t u (S g) => if gap_ok (width K T) B (S g) then ends B t u else (m, false)
  | eqv B t u => ends B t u end
with m_tm (m : memory) (G : Ctx K) (t : Tm K) {struct t} : memory * option (Ty K) := match t with
  | var i => (m, lookup G i)
  | coh D A s => match A with
      | arr B t u => if pasting K T D && (pure_ctx D && (pure_ty (arr B t u) && (coherence_case K T D B t u || operation_case K T D B t u))) then
          let '(m, a) := m_ctx m D in if a then let '(m, a) := m_ty m D A in if a then let '(m, a) := m_sub m G s D in (m, if a then Some (subst_ty A s) else None)
          else (m, None) else (m, None) else (m, None)
      | _ => (m, None) end
  | former k ix s =>
      let n := z_data ix in
      let row := match recall m k n ix with
        | Some r => (m, Some r)
        | None => match term_rows K T k ix with
            | Some r => let '(m, a) := check_premises m (given r) in if a then (({| e_key := k; e_size := n; e_ix := ix; e_row := r |} : entry) :: m, Some r) else (m, None)
            | None => (m, None) end end in
      match row with
      | (m, Some r) => let '(m, a) := m_sub m G s (arity r) in (m, if a then Some (subst_ty (result r) s) else None)
      | (m, None) => (m, None) end end
with m_sub (m : memory) (G : Ctx K) (s : Sub K) (D : Ctx K) {struct s} : memory * bool := match s, D with
  | sub_empty, empty => (m, true)
  | sub_extend s t, extend D A => let '(m, a) := m_sub m G s D in if a then let '(m, x) := m_tm m G t in (m, is_type x (subst_ty A s)) else (m, false)
  | _, _ => (m, false) end.
Definition m_premise (m : memory) (h : premise K) : memory * bool := match h with
  | is_ctx D => m_ctx m D
  | is_ty D A => let '(m, a) := m_ctx m D in if a then m_ty m D A else (m, false)
  | is_tm D t A => let '(m, a) := m_ctx m D in if a then let '(m, x) := m_tm m D t in (m, is_type x A) else (m, false)
  | is_sub D s E => let '(m, a) := m_ctx m D in if a then m_sub m D s E else (m, false) end.

Context (premises_sound : forall m hs, all_kept m -> all_kept (fst (check_premises m hs)) * (snd (check_premises m hs) = true -> ok_all K T hs)).
Local Ltac go := match goal with
  | |- context [let '(_, _) := ?x in _] => let m := fresh "m" in let a := fresh "a" in let e := fresh "e" in destruct x as [m a] eqn:e
  | |- context [if ?x then _ else _] => let e := fresh "c" in destruct x eqn:e end; cbn [fst snd] in *.
Fixpoint m_ctx_sound m G (g : all_kept m) {struct G} : all_kept (fst (m_ctx m G)) * (snd (m_ctx m G) = true -> ok_ctx K T G)
with m_ty_sound m G A (g : all_kept m) {struct A} : all_kept (fst (m_ty m G A)) * (snd (m_ty m G A) = true -> ok_ty K T G A)
with m_tm_sound m G t (g : all_kept m) {struct t} : all_kept (fst (m_tm m G t)) * (forall A, snd (m_tm m G t) = Some A -> ok_tm K T G t A)
with m_sub_sound m G s D (g : all_kept m) {struct s} : all_kept (fst (m_sub m G s D)) * (snd (m_sub m G s D) = true -> ok_sub K T G s D).
Proof.
  - destruct G as [|G A]; [split; [exact g|constructor]|]. cbn [m_ctx].
    pose proof (m_ctx_sound m G g) as [k1 o1]. destruct (m_ctx m G) as [m1 [|]]; cbn [fst snd] in *; [|split; [exact k1|discriminate]].
    pose proof (m_ty_sound m1 G A k1) as [k2 o2]. split; [exact k2|]. intros h. constructor; auto.
  - assert (ends : forall B t u, (forall m, all_kept m -> all_kept (fst (m_ty m G B)) * (snd (m_ty m G B) = true -> ok_ty K T G B)) ->
      (forall m, all_kept m -> all_kept (fst (m_tm m G t)) * (forall A, snd (m_tm m G t) = Some A -> ok_tm K T G t A)) ->
      (forall m, all_kept m -> all_kept (fst (m_tm m G u)) * (forall A, snd (m_tm m G u) = Some A -> ok_tm K T G u A)) ->
      let r := let '(m, a) := m_ty m G B in if a then let '(m, x) := m_tm m G t in if is_type x B then let '(m, y) := m_tm m G u in (m, is_type y B) else (m, false) else (m, false) in
      all_kept (fst r) * (snd r = true -> ok_ty K T G B * ok_tm K T G t B * ok_tm K T G u B)).
    { clear m_ctx_sound m_ty_sound m_tm_sound m_sub_sound. intros B t u hB ht hu. cbn zeta. pose proof (hB m g) as [k1 o1]. destruct (m_ty m G B) as [m1 [|]]; cbn [fst snd] in *; [|split; [exact k1|discriminate]].
      pose proof (ht m1 k1) as [k2 o2]. destruct (m_tm m1 G t) as [m2 x]; cbn [fst snd] in *. destruct (is_type x B) eqn:e; [|split; [exact k2|discriminate]].
      pose proof (hu m2 k2) as [k3 o3]. destruct (m_tm m2 G u) as [m3 y]; cbn [fst snd] in *. split; [exact k3|]. intros e'. apply is_type_sound in e, e'. auto. }
    destruct A as [|B t u [|w]|B t u]; cbn [m_ty]; [split; [exact g|constructor]|..].
    + destruct (has_arrows B) eqn:h; [|split; [exact g|discriminate]].
      pose proof (ends B t u (fun m => m_ty_sound m G B) (fun m => m_tm_sound m G t) (fun m => m_tm_sound m G u)) as [a b]. split; [exact a|]. intros e. destruct (b e) as [[? ?] ?]. now constructor.
    + destruct (gap_ok (width K T) B (S w)) eqn:h; [|split; [exact g|discriminate]].
      pose proof (ends B t u (fun m => m_ty_sound m G B) (fun m => m_tm_sound m G t) (fun m => m_tm_sound m G u)) as [a b]. split; [exact a|]. intros e. destruct (b e) as [[? ?] ?]. now constructor.
    + pose proof (ends B t u (fun m => m_ty_sound m G B) (fun m => m_tm_sound m G t) (fun m => m_tm_sound m G u)) as [a b]. split; [exact a|]. intros e. destruct (b e) as [[? ?] ?]. now constructor.
  - destruct t as [i|D A' s|k ix s]; cbn [m_tm]; [split; [exact g|]; cbn [snd]; now constructor|..].
    + pose proof (fun m => m_ty_sound m D A') as tys. pose proof (fun m => m_ctx_sound m D) as ctxs. pose proof (fun m => m_sub_sound m G s D) as subs.
      clear m_ctx_sound m_ty_sound m_tm_sound m_sub_sound. destruct A' as [|B t u [|w]|]; try (split; [exact g|discriminate]).
      destruct (pasting K T D && _) eqn:all; [|split; [exact g|discriminate]].
      destruct (ctxs m g) as [k1 o1]. destruct (m_ctx m D) as [m1 [|]]; cbn [fst snd] in *; [|split; [exact k1|discriminate]].
      destruct (tys m1 k1) as [k2 o2]. destruct (m_ty m1 D (arr B t u)) as [m2 [|]]; cbn [fst snd] in *; [|split; [exact k2|discriminate]].
      destruct (subs m2 k2) as [k3 o3]. destruct (m_sub m2 G s D) as [m3 [|]]; cbn [fst snd] in *; [|split; [exact k3|discriminate]].
      split; [exact k3|]. intros A [= <-]. repeat (apply andb_true_iff in all as [? all]). constructor; auto.
    + pose proof (fun m => m_sub_sound m G s) as subs. clear m_ctx_sound m_ty_sound m_tm_sound m_sub_sound.
      set (row := match recall m k (z_data ix) ix with Some r => _ | None => _ end).
      assert (rs : all_kept (fst row) * (forall r, snd row = Some r -> (term_rows K T k ix = Some r) * ok_all K T (given r))).
      { unfold row. destruct (recall m k (z_data ix) ix) as [r|] eqn:rc; [split; [exact g|intros r' [= <-]; now apply (recall_sound _ _ _ _ _ g rc)]|].
        destruct (term_rows K T k ix) as [r|] eqn:found; [|split; [exact g|discriminate]].
        destruct (premises_sound m (given r) g) as [k1 o1]. destruct (check_premises m (given r)) as [m1 [|]]; cbn [fst snd] in *; [|split; [exact k1|discriminate]].
        split; [split; [split; [exact found|now apply o1]|exact k1]|]. intros r' [= <-]. split; [reflexivity|now apply o1]. }
      destruct row as [m1 [r|]]; cbn [fst snd] in rs; destruct rs as [k1 o1]; [|split; [exact k1|discriminate]].
      destruct (o1 r eq_refl) as [found all]. destruct (subs m1 (arity r) k1) as [k2 o2]. destruct (m_sub m1 G s (arity r)) as [m2 [|]]; cbn [fst snd] in *; [|split; [exact k2|discriminate]].
      split; [exact k2|]. intros A [= <-]. exact (ok_former K T G k ix r s found all (o2 eq_refl)).
  - destruct s as [|s t], D as [|D A]; cbn [m_sub]; try (split; [exact g|discriminate]); [split; [exact g|constructor]|].
    destruct (m_sub_sound m G s D g) as [k1 o1]. destruct (m_sub m G s D) as [m1 [|]]; cbn [fst snd] in *; [|split; [exact k1|discriminate]].
    destruct (m_tm_sound m1 G t k1) as [k2 o2]. destruct (m_tm m1 G t) as [m2 x]; cbn [fst snd] in *. split; [exact k2|]. intros e. apply is_type_sound in e. constructor; auto.
Qed.
Lemma m_premise_sound m h (g : all_kept m) : all_kept (fst (m_premise m h)) * (snd (m_premise m h) = true -> ok_premise K T h).
Proof.
  destruct h as [D|D A|D t A|D s E]; cbn [m_premise]; destruct (m_ctx_sound m D g) as [k1 o1].
  { split; [exact k1|]. intros e. constructor; auto. }
  all: destruct (m_ctx m D) as [m1 [|]]; cbn [fst snd] in *; [|split; [exact k1|discriminate]].
  - destruct (m_ty_sound m1 D A k1) as [k2 o2]. split; [exact k2|]. intros e. constructor; auto.
  - destruct (m_tm_sound m1 D t k1) as [k2 o2]. destruct (m_tm m1 D t) as [m2 x]; cbn [fst snd] in *. split; [exact k2|]. intros e. apply is_type_sound in e. constructor; auto.
  - destruct (m_sub_sound m1 D s E k1) as [k2 o2]. split; [exact k2|]. intros e. constructor; auto.
Qed.
End Structural.

Fixpoint m_premises (fuel : nat) (m : memory) (hs : list (premise K)) : memory * bool := match fuel with
  | 0 => (m, false)
  | S fuel => fold_left (fun '(m, a) h => if a : bool then m_premise (m_premises fuel) m h else (m, false)) hs (m, true) end.
Lemma m_premises_sound fuel : forall m hs, all_kept m -> all_kept (fst (m_premises fuel m hs)) * (snd (m_premises fuel m hs) = true -> ok_all K T hs).
Proof.
  induction fuel as [|fuel IH]; [intros m hs g; split; [exact g|discriminate]|]. cbn [m_premises].
  assert (off : forall hs m, fold_left (fun '(m, a) h => if a : bool then m_premise (m_premises fuel) m h else (m, false)) hs (m, false) = (m, false)).
  { induction hs as [|h hs IHs]; intros m; [reflexivity|]. exact (IHs m). }
  intros m hs. revert m. induction hs as [|h hs IHs]; intros m g; [split; [exact g|constructor]|]. cbn [fold_left].
  destruct (m_premise_sound _ IH m h g) as [k1 o1]. destruct (m_premise (m_premises fuel) m h) as [m1 [|]]; cbn [fst snd] in *.
  - destruct (IHs m1 k1) as [k2 o2]. split; [exact k2|]. intros e. constructor; auto.
  - rewrite off. split; [exact k1|discriminate].
Qed.
(* premises one after the other, with one memory *)
Definition remembers (hs : list (premise K)) : bool := snd (m_premises 60 [] hs).
Theorem remembers_sound hs : remembers hs = true -> ok_all K T hs.
Proof. exact (snd (m_premises_sound 60 [] hs tt)). Qed.
End Remembering.
