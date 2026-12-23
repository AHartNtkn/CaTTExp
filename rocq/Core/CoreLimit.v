(* The core as a limit (notes/core-and-points-operations.md §2C), on rocq/Core.

   Core(Y) := ∀(). (e : |W| → Y), where the source of the entry is an initial
   model over the apex W:
     |W| := μ( X;  η : W → X;  c;  r ),
   and (c, r) are the groupoid entries over the generic arrow f : x → y of X:
     c_f : x ≡ y,   r_f : |c_f| ≡ f.
   An entry of a cone may have such a source S(W) = μ(X; Δ) when every entry of
   Δ has the target X and is
     1. linear: its source is built from exactly one occurrence of W or X by
        A ⊗ –, – ⊗ A, A × – and – ×_G A over a groupoid G; or
     2. an inversion: for a globular pasting context Θ over X and a cell t of Θ
        of positive dimension, the pair c : u ≡ v, r : |c| ≡ t.
   This file has
   - the signatures Δ(W) as data (`sig`), with the sources of their entries;
   - the condition as a decidable test (`sig_ok`), with its meaning stated as
     an inductive predicate (`sig_allowed`) and proved equivalent to the test;
   - |W| and the k-core's |W|_k as signatures, and the cones over them
     (`cone`, `core_cone`), with the test on every entry;
   - for an inversion, the telescope Θ, c, r that it adds over X (`inv_tele`),
     which the examples check with Core's own checker.

   What is not here, and why:
   - Core has no former for initial models μ, nor one for limits whose entries
     have such sources. So the cone is data that the test reads. It is not yet
     the premise of a former, and nothing here types e : |W| → Y. The former is
     for "Move the formalization to Rocq" to place in the table.
   - The test is the syntactic condition only. That a signature that passes has
     an S(W) that preserves colimits is the Claim of §2C, proved at argument
     level in notes/reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md.
     It is not proved here.
   - "G is a groupoid" in – ×_G A is a judgment of the kernel, not a syntactic
     fact. The test takes it as a decidable predicate `grpd` from the caller.
   - sig_ok does not type-check Θ or the parameters A, G. The `pasting`
     predicate must refuse contexts with ≡ or formers: Core's is_pasting reads
     ≡ as →, so the examples pass pure_ctx && is_pasting (as globular_accept
     of Core/Contract.v does).
   - The cells between two maps L → X (clause 2 of the linear signatures) are
     recorded by their source only. Their ends are terms over the earlier
     entries, and the test does not read them.

   The counterexamples of §2C that the test must refuse are in
   CoreLimitExamples.v: the reversed arrow b_f : y → x with no law, whose
   source [I, X] is not linear, and the inverted loops, over a context that is
   not a pasting context. That file also checks, for free categories on
   graphs, the fact that each of them rests on: a glued object has a cell that
   is not a cell of either piece. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cones.
Import ListNotations.

Section CoreLimit.
Context {K : Type}.

(* Sources of an entry of Δ(W). A, G are terms over the parameters, so they
   mention neither W nor X: W and X are not terms, but constructors here.
   s_const A, s_pair and s_cot are the sources that are not linear: a source
   without W or X (A ⊔ W has one), a binary source (X × X → X), and the
   cotensor [⟦Θ⟧, X] (the reversed arrow b_f has [I, X]). *)
Inductive src :=
| s_W | s_X
| s_tl (A : Tm K) (L : src)          (* A ⊗ L *)
| s_tr (L : src) (A : Tm K)          (* L ⊗ A *)
| s_pr (A : Tm K) (L : src)          (* A × L *)
| s_pb (L : src) (G A : Tm K)        (* L ×_G A *)
| s_const (A : Tm K)
| s_pair (L M : src)                 (* L × M *)
| s_cot (Θ : Ctx K).                 (* [⟦Θ⟧, X] *)

(* Entries of Δ(W). Every entry has the target X. *)
Inductive entry :=
| e_op (L : src)                      (* d : L → X *)
| e_cell (L : src) (is_eqv : bool)    (* r : u → v or u ≡ v, between maps L → X *)
| e_inv (Θ : Ctx K) (t : nat).        (* c : u ≡ v, r : |c| ≡ t, for t a cell of Θ *)
Definition sig := list entry.

(* Occurrences of W or X in a source *)
Fixpoint occ (L : src) : nat := match L with
  | s_W | s_X => 1
  | s_tl _ L | s_tr L _ | s_pr _ L | s_pb L _ _ => occ L
  | s_const _ => 0 | s_pair L M => occ L + occ M | s_cot _ => 1 end.

Section Test.
Variable grpd : Tm K -> bool.
Variable pasting : Ctx K -> bool.

Fixpoint linear (L : src) : bool := match L with
  | s_W | s_X => true
  | s_tl _ L | s_tr L _ | s_pr _ L => linear L
  | s_pb L G _ => grpd G && linear L
  | s_const _ | s_pair _ _ | s_cot _ => false end.

Definition pos_cell (Θ : Ctx K) (t : nat) : bool :=
  match lookup Θ t with Some A => Nat.ltb 0 (dim A) | None => false end.

Definition entry_ok (e : entry) : bool := match e with
  | e_op L | e_cell L _ => linear L
  | e_inv Θ t => pasting Θ && pos_cell Θ t end.
Definition sig_ok (D : sig) : bool := forallb entry_ok D.

(* What the test means *)
Inductive lin : src -> Prop :=
| lin_W : lin s_W | lin_X : lin s_X
| lin_tl A L : lin L -> lin (s_tl A L)
| lin_tr L A : lin L -> lin (s_tr L A)
| lin_pr A L : lin L -> lin (s_pr A L)
| lin_pb L G A : grpd G = true -> lin L -> lin (s_pb L G A).
Inductive allowed : entry -> Prop :=
| al_op L : lin L -> allowed (e_op L)
| al_cell L b : lin L -> allowed (e_cell L b)
| al_inv Θ t A : pasting Θ = true -> lookup Θ t = Some A -> 0 < dim A -> allowed (e_inv Θ t).
Definition sig_allowed (D : sig) : Prop := Forall allowed D.

Lemma linear_iff L : linear L = true <-> lin L.
Proof.
  induction L; cbn; split; intros h.
  all: try discriminate; try (inversion h; fail); try constructor.
  all: try (apply IHL; inversion h; subst; assumption); try (apply IHL; assumption).
  - apply andb_true_iff in h as [g l]. exact g.
  - apply andb_true_iff in h as [g l]. now apply IHL.
  - inversion h; subst. apply andb_true_iff. split; [assumption|now apply IHL].
Qed.

Lemma entry_ok_iff e : entry_ok e = true <-> allowed e.
Proof.
  destruct e as [L|L b|Θ t]; cbn.
  - rewrite linear_iff. split; [constructor; auto|now inversion 1].
  - rewrite linear_iff. split; [constructor; auto|now inversion 1].
  - unfold pos_cell. rewrite andb_true_iff. split.
    + intros [p q]. destruct (lookup Θ t) as [A|] eqn:l; [|discriminate].
      apply Nat.ltb_lt in q. now apply (al_inv _ _ A).
    + inversion 1; subst. rewrite H3. split; auto. now apply Nat.ltb_lt.
Qed.

Theorem sig_ok_iff D : sig_ok D = true <-> sig_allowed D.
Proof.
  unfold sig_ok, sig_allowed. rewrite forallb_forall, Forall_forall.
  split; intros h e i; apply entry_ok_iff; auto.
Qed.

(* Clause 1 implies that W or X occurs exactly once. The converse fails:
   s_cot has one occurrence and is refused. *)
Lemma linear_once L : linear L = true -> occ L = 1.
Proof. induction L; cbn; try discriminate; auto. rewrite andb_true_iff. tauto. Qed.
End Test.

(* |W| and |W|_k: η : W → X, and the inversion of the generic k-cell, the top
   cell of the disk Dᵏ (level 2k). *)
(* disk k and disk_ty k are those of Core/Cones.v. *)
Definition free_grpd_k (k : nat) : sig := [e_op s_W; e_inv (disk k) (k + k)].
Definition free_grpd : sig := free_grpd_k 1.

(* A cone: its entries, each with its source signature and its target term.
   An entry e : W → Y or e : A ⊗ W → Y is the signature with one operation. *)
Definition cone := list (sig * Tm K).
Definition cone_ok grpd pasting (c : cone) : bool := forallb (fun p => sig_ok grpd pasting (fst p)) c.
Definition core_cone (k : nat) (Y : Tm K) : cone := [(free_grpd_k k, Y)].

(* The telescope that an inversion adds over X: Θ, c : u ≡ v, r : |c| ≡ t,
   for t : u → v at level t of Θ. |c| is given by the caller: in Core it is a
   coherence over (poles, a, b, c : a ≡ b) (CoreLimitExamples.v). *)
Variable (abs : Ty K -> Tm K -> Tm K -> Tm K -> Tm K).
Definition inv_tele (Θ : Ctx K) (t : nat) : option (Ctx K) :=
  match lookup Θ t with
  | Some (arr A u v) => let n := len Θ in
      Some (extend (extend Θ (eqv A u v)) (eqv (arr A u v) (abs A u v (var n)) (var t)))
  | _ => None end.
End CoreLimit.
Arguments s_W {K}. Arguments s_X {K}.
