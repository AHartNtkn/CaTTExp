(* Intern context declarations against their already identified suffix. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality.

Definition context_code (codes : list nat) := hd 0 codes.

Record context_entry := ContextEntry {
  entry_suffix : nat;
  entry_type : ty;
  entry_code : nat
}.

Record context_index := ContextIndex {
  context_entries : list context_entry;
  next_code : nat
}.

Definition empty_context_index := ContextIndex [] 1.

Definition find_context_entry suffix A (index : context_index) :=
  find (fun e => (suffix =? entry_suffix e) && eqty A (entry_type e))
    (context_entries index).

Definition intern_context_entry suffix A (index : context_index) : nat * context_index :=
  match find_context_entry suffix A index with
  | Some e => (entry_code e, index)
  | None =>
      let fresh := next_code index in
      (fresh, ContextIndex (ContextEntry suffix A fresh :: context_entries index) (S fresh))
  end.

Fixpoint intern_context_prefix prefix codes (index : context_index) : list nat * context_index :=
  match prefix with
  | [] => (codes, index)
  | A :: prefix =>
      let '(codes, index) := intern_context_prefix prefix codes index in
      let '(code, index) := intern_context_entry (context_code codes) A index in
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

Definition context_entry_valid (book : context_book) (e : context_entry) :=
  exists Γ, nth_error book (entry_suffix e) = Some Γ /\
    nth_error book (entry_code e) = Some (entry_type e :: Γ).

Definition context_index_valid book index :=
  nth_error book 0 = Some [] /\ length book = next_code index /\
  Forall (context_entry_valid book) (context_entries index).

Lemma empty_context_index_valid : context_index_valid [[]] empty_context_index.
Proof. repeat constructor. Qed.

Lemma context_entry_valid_extends book next e :
  context_book_extends book next -> context_entry_valid book e -> context_entry_valid next e.
Proof.
  intros extends (Γ & suffix & entry). exists Γ. split; now apply (context_book_lookup _ _ _ _ extends).
Qed.

Fixpoint context_codes_valid (book : context_book) (Γ : list ty) (codes : list nat) : Prop :=
  match Γ, codes with
  | [], [] => True
  | A :: Γ, code :: codes =>
      nth_error book code = Some (A :: Γ) /\ context_codes_valid book Γ codes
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
Proof. destruct Γ, codes; cbn; intuition. Qed.

Lemma context_codes_valid_tail book A Γ codes :
  context_codes_valid book (A :: Γ) codes -> context_codes_valid book Γ (tl codes).
Proof. destruct codes; cbn; tauto. Qed.

Lemma context_codes_valid_length book Γ codes :
  context_codes_valid book Γ codes -> length codes = length Γ.
Proof.
  revert codes. induction Γ as [|A Γ IH]; intros [|code codes]; cbn; try tauto.
  intros [_ tail]. now rewrite IH.
Qed.

Local Lemma intern_context_entry_valid book index code suffix A :
  context_index_valid book index ->
  nth_error book suffix = Some code ->
  let '(fresh, index') := intern_context_entry suffix A index in
  exists book', context_book_extends book book' /\ context_index_valid book' index' /\
    nth_error book' fresh = Some (A :: code).
Proof.
  intros [empty [size valid]] prior.
  unfold intern_context_entry, find_context_entry.
  destruct find as [entry|] eqn:found.
  - apply find_some in found as [listed equal].
    apply andb_true_iff in equal as [same_suffix%Nat.eqb_eq same_type%eqty_eq].
    apply (Logic.proj1 (Forall_forall _ _) valid) in listed as ground.
    destruct ground as [Γ [suffix_found entry_found]].
    rewrite <- same_suffix, prior in suffix_found. injection suffix_found as <-.
    exists book. repeat split; try assumption.
    + apply context_book_extends_refl.
    + now rewrite same_type.
  - exists (book ++ [A :: code]).
    assert (extends : context_book_extends book (book ++ [A :: code])) by now exists [A :: code].
    assert (fresh : nth_error (book ++ [A :: code]) (next_code index) = Some (A :: code)).
    { rewrite <- size, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    split; [exact extends|]. split; [|exact fresh].
    unfold context_index_valid; cbn [context_entries next_code].
    repeat split.
    + now apply (context_book_lookup _ _ _ _ extends).
    + rewrite length_app. cbn. lia.
    + constructor.
      * exists code. cbn [entry_suffix entry_code entry_type]. split; [now apply (context_book_lookup _ _ _ _ extends)|exact fresh].
      * eapply Forall_impl; [|exact valid]. intro e. exact (context_entry_valid_extends _ _ e extends).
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
    pose proof (intern_context_entry_valid middle index' (prefix ++ Γ) (context_code codes') A indexed
      (context_code_valid middle _ _ (Logic.proj1 indexed) matched)) as added.
    destruct (intern_context_entry (context_code codes') A index') as [fresh final].
    destruct added as (book' & later & indexed' & located).
    exists book'. split; [exact (context_book_extends_trans _ _ _ earlier later)|].
    split; [exact indexed'|]. cbn [context_codes_valid]. split; [exact located|].
    now apply (context_codes_valid_extends _ _ _ _ later).
Qed.
