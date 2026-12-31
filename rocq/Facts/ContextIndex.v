(* Intern context declarations against their already identified suffix. *)
From Stdlib Require Import FMapPositive PArith.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality.

Definition context_key (codes : list positive) := hd xH codes.
Definition context_position key := Nat.pred (Pos.to_nat key).
Definition context_code codes := context_position (context_key codes).

Record context_entry := ContextEntry {
  entry_type : ty;
  entry_code : positive
}.

Record context_index := ContextIndex {
  context_entries : PositiveMap.t (list context_entry);
  next_code : positive
}.

Definition empty_context_index := ContextIndex (PositiveMap.empty _) (Pos.succ xH).

Definition lookup_bucket {A} key (entries : PositiveMap.t (list A)) :=
  match PositiveMap.find key entries with
  | Some bucket => bucket
  | None => []
  end.

Definition intern_context_entry suffix A (index : context_index) : positive * context_index :=
  let bucket := lookup_bucket suffix (context_entries index) in
  match find (fun e => eqty A (entry_type e)) bucket with
  | Some e => (entry_code e, index)
  | None =>
      let fresh := next_code index in
      (fresh, ContextIndex
        (PositiveMap.add suffix (ContextEntry A fresh :: bucket) (context_entries index))
        (Pos.succ fresh))
  end.

Fixpoint intern_context_prefix prefix codes (index : context_index) : list positive * context_index :=
  match prefix with
  | [] => (codes, index)
  | A :: prefix =>
      let '(codes, index) := intern_context_prefix prefix codes index in
      let '(code, index) := intern_context_entry (context_key codes) A index in
      (code :: codes, index)
  end.

Definition context_book := list (list ty).
Definition context_book_extends (book next : context_book) :=
  exists added, next = book ++ added.

Lemma context_book_extends_refl book : context_book_extends book book.
Proof. exists []; now rewrite app_nil_r. Qed.

Lemma context_book_extends_trans book middle next :
  context_book_extends book middle -> context_book_extends middle next ->
  context_book_extends book next.
Proof. intros (added & ->) (again & ->). exists (added ++ again); symmetry; apply app_assoc. Qed.

Lemma context_book_lookup book next code Γ :
  context_book_extends book next -> nth_error book code = Some Γ ->
  nth_error next code = Some Γ.
Proof.
  intros (added & ->) found. rewrite nth_error_app1; [exact found|].
  apply nth_error_Some. now rewrite found.
Qed.

Local Definition context_entry_valid (book : context_book) key (e : context_entry) :=
  exists Γ, nth_error book (context_position key) = Some Γ /\
    nth_error book (context_position (entry_code e)) = Some (entry_type e :: Γ).

Definition context_index_valid book index :=
  nth_error book 0 = Some [] /\ length book = context_position (next_code index) /\
  forall key, Forall (context_entry_valid book key) (lookup_bucket key (context_entries index)).

Lemma empty_context_index_valid : context_index_valid [[]] empty_context_index.
Proof. repeat split. intro key. unfold lookup_bucket. now rewrite PositiveMap.gempty. Qed.

Local Lemma context_entry_valid_extends book next key e :
  context_book_extends book next -> context_entry_valid book key e -> context_entry_valid next key e.
Proof.
  intros extends (Γ & suffix & entry). exists Γ. split; now apply (context_book_lookup _ _ _ _ extends).
Qed.

Fixpoint context_codes_valid (book : context_book) (Γ : list ty) (codes : list positive) : Prop :=
  match Γ, codes with
  | [], [] => True
  | A :: Γ, code :: codes =>
      nth_error book (context_position code) = Some (A :: Γ) /\ context_codes_valid book Γ codes
  | _, _ => False
  end.

Lemma context_codes_valid_extends book next Γ codes :
  context_book_extends book next -> context_codes_valid book Γ codes ->
  context_codes_valid next Γ codes.
Proof.
  intros extends. revert codes.
  induction Γ as [|A Γ IH]; intros [|code codes]; cbn [context_codes_valid]; trivial.
  intros [first rest]. split; [now apply (context_book_lookup _ _ _ _ extends)|now apply IH].
Qed.

Lemma context_code_valid book Γ codes :
  nth_error book 0 = Some [] -> context_codes_valid book Γ codes ->
  nth_error book (context_code codes) = Some Γ.
Proof. destruct Γ, codes; cbn [context_code context_key hd context_position context_codes_valid]; intuition. Qed.

Lemma context_codes_valid_tail book A Γ codes :
  context_codes_valid book (A :: Γ) codes -> context_codes_valid book Γ (tl codes).
Proof. destruct codes; cbn; tauto. Qed.

Lemma context_codes_valid_length book Γ codes :
  context_codes_valid book Γ codes -> length codes = length Γ.
Proof.
  revert codes. induction Γ as [|A Γ IH]; intros [|code codes]; cbn; try tauto.
  intros [_ tail]. now rewrite IH.
Qed.

Local Lemma intern_context_entry_valid book index Γ suffix A :
  context_index_valid book index ->
  nth_error book (context_position suffix) = Some Γ ->
  let '(fresh, index') := intern_context_entry suffix A index in
  exists book', context_book_extends book book' /\ context_index_valid book' index' /\
    nth_error book' (context_position fresh) = Some (A :: Γ).
Proof.
  intros [empty [size valid]] prior.
  unfold intern_context_entry.
  destruct find as [entry|] eqn:found.
  - apply find_some in found as [listed equal%eqty_eq].
    apply (Logic.proj1 (Forall_forall _ _) (valid _)) in listed as ground.
    destruct ground as [Δ [suffix_found entry_found]].
    rewrite prior in suffix_found. injection suffix_found as <-.
    exists book. repeat split; try assumption.
    + apply context_book_extends_refl.
    + now rewrite equal.
  - exists (book ++ [A :: Γ]).
    assert (extends : context_book_extends book (book ++ [A :: Γ])) by now exists [A :: Γ].
    assert (fresh : nth_error (book ++ [A :: Γ]) (context_position (next_code index)) = Some (A :: Γ)).
    { rewrite <- size, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    split; [exact extends|]. split; [|exact fresh].
    unfold context_index_valid; cbn [context_entries next_code].
    repeat split.
    + now apply (context_book_lookup _ _ _ _ extends).
    + rewrite length_app. unfold context_position in *. rewrite Pos2Nat.inj_succ.
      pose proof (Pos2Nat.is_pos (next_code index)). cbn. lia.
    + intro key.
      destruct (Pos.eq_dec key suffix) as [->|distinct].
      * unfold lookup_bucket at 1. rewrite PositiveMap.gss. constructor.
        -- exists Γ. cbn [entry_code entry_type].
           split; [now apply (context_book_lookup _ _ _ _ extends)|exact fresh].
        -- eapply Forall_impl; [|apply valid].
           intro e. exact (context_entry_valid_extends _ _ _ e extends).
      * unfold lookup_bucket at 1. rewrite PositiveMap.gso by exact distinct.
        eapply Forall_impl; [|apply valid].
        intro e. exact (context_entry_valid_extends _ _ _ e extends).
Qed.

Lemma intern_context_prefix_valid book index prefix Γ codes :
  context_index_valid book index -> context_codes_valid book Γ codes ->
  let '(codes', index') := intern_context_prefix prefix codes index in
  exists book', context_book_extends book book' /\ context_index_valid book' index' /\
    context_codes_valid book' (prefix ++ Γ) codes'.
Proof.
  revert book index codes.
  induction prefix as [|A prefix IH]; intros book index codes valid scope; cbn [intern_context_prefix app].
  - exists book. split; [apply context_book_extends_refl|]. tauto.
  - pose proof (IH book index codes valid scope) as prior.
    destruct (intern_context_prefix prefix codes index) as [codes' index'].
    destruct prior as (middle & earlier & indexed & matched).
    pose proof (intern_context_entry_valid middle index' (prefix ++ Γ) (context_key codes') A indexed
      (context_code_valid middle _ _ (Logic.proj1 indexed) matched)) as added.
    destruct (intern_context_entry (context_key codes') A index') as [fresh final].
    destruct added as (book' & later & indexed' & located).
    exists book'. split; [exact (context_book_extends_trans _ _ _ earlier later)|].
    split; [exact indexed'|]. cbn [context_codes_valid]. split; [exact located|].
    now apply (context_codes_valid_extends _ _ _ _ later).
Qed.
