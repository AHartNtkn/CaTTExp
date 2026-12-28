(* Every head in a premise of a row has a smaller rank than the head of the row, also a head in the
   type A of a premise [is_tm D t A] or in the context E of [is_sub D s E]. [high_premise]
   (CheckerComplete.v) does not read those two, since the checker computes them. They are bounded by the
   rest of the premise when it is typed ([type_low], [target_low]). The two theorems are by "Review the
   Rocq port". So [kernel_falls] gives the order that notes/comparing-translations.md §3 uses. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CheckerComplete Core.RuleDecidable Core.Definitions Core.Registry Core.DefinitionsDecidable Core.Kernel Core.KernelDecidable.
Import ListNotations.
Section Falls.
Context {K : Type} (T : table K) (b : K -> nat) (cap : nat) (w : K -> Data K -> nat -> nat -> nat).
Hypothesis falls : forall k ix r, term_rows K T k ix = Some r -> ok_all K T (given r) -> falls_at b cap w k ix r.
Local Notation ty := (h_ty b cap w). Local Notation tm := (h_tm b cap w). Local Notation cx := (h_ctx b cap w). Local Notation sb := (h_sub b cap w).
Lemma e1 B t u g : ty (arrg B t u g) = Nat.max (ty B) (Nat.max (tm t) (tm u)). Proof. reflexivity. Qed.
Lemma e2 B t u : ty (eqv B t u) = Nat.max (ty B) (Nat.max (tm t) (tm u)). Proof. reflexivity. Qed.
Lemma e3 D A s : tm (coh D A s) = Nat.max (cx D) (Nat.max (ty A) (sb s)). Proof. reflexivity. Qed.
Lemma e4 k ix s : tm (former k ix s) = Nat.max (rank b cap w k ix) (sb s). Proof. reflexivity. Qed.
Lemma e5 s t : sb (sub_extend s t) = Nat.max (sb s) (tm t). Proof. reflexivity. Qed.
Lemma keeps : (forall A s, ty A <= ty (subst_ty A s)) /\ (forall t s, tm t <= tm (subst_tm t s)) /\ (forall r s, sb r <= sb (compose r s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose]; rewrite ?e1, ?e2, ?e3, ?e4, ?e5;
    repeat match goal with H : forall s : Sub K, _ <= _ |- context [subst_ty _ ?s] => specialize (H s) | H : forall s : Sub K, _ <= _ |- context [subst_tm _ ?s] => specialize (H s)
      | H : forall s : Sub K, _ <= _ |- context [compose _ ?s] => specialize (H s) end; try (cbn; lia); try lia.
Qed.
Lemma e6 G A : cx (extend G A) = Nat.max (cx G) (ty A). Proof. reflexivity. Qed.
Lemma look G i A : lookup G i = Some A -> ty A <= cx G.
Proof. induction G as [|G IH B]; cbn [lookup]; [discriminate|]. rewrite e6. destruct (Nat.eqb i (len G)); [intros [= ->]; lia|intros e; specialize (IH e); lia]. Qed.
Theorem type_low G t A : ok_tm K T G t A -> ty A <= Nat.max (cx G) (tm t).
Proof.
  intros d. destruct d as [G i A e|G D A t u s p c y sides ctx_ ty_ sub_|G k ix r s row_ all sub_].
  - pose proof (look _ _ _ e). lia.
  - pose proof (proj1 (h_subst b cap w) (arr A t u) s) as h. rewrite e3. lia.
  - destruct (falls _ _ _ row_ all) as (_ & f & _). destruct (high_is b cap w) as (h1 & _). rewrite h1 in f.
    pose proof (proj1 (h_subst b cap w) (result r) s) as h. rewrite e4. lia.
Qed.
Theorem target_low G s E : ok_sub K T G s E -> cx E <= Nat.max (cx G) (sb s).
Proof. induction 1 as [|G s D t A d IH x]; [cbn; lia|]. rewrite e5, e6. pose proof (type_low _ _ _ x). pose proof (proj1 keeps A s). lia. Qed.
Definition whole_premise (h : premise K) : nat := match h with
  | is_ctx D => cx D | is_ty D A => Nat.max (cx D) (ty A)
  | is_tm D t A => Nat.max (cx D) (Nat.max (tm t) (ty A)) | is_sub D s E => Nat.max (cx D) (Nat.max (sb s) (cx E)) end.
Theorem premises_low k ix r : term_rows K T k ix = Some r -> ok_all K T (given r) -> Forall (fun h => whole_premise h < rank b cap w k ix) (premises r).
Proof.
  intros row all. destruct (falls _ _ _ row all) as (_ & _ & low). inversion all as [|? ? _ rest]; subst. clear all row.
  revert low. induction rest as [|h hs one rest IH]; intros low; [constructor|]. inversion low as [|? ? l ls]; subst. constructor; [|exact (IH ls)].
  destruct (high_is b cap w) as (h1 & h2 & h3 & h4 & _). destruct one as [D _|D A _ _|D t A _ d|D s E _ d]; cbn [high_premise whole_premise] in *; rewrite ?h1, ?h2, ?h3, ?h4 in l.
  - exact l.
  - exact l.
  - pose proof (type_low _ _ _ d). lia.
  - pose proof (target_low _ _ _ d). lia.
Qed.
End Falls.

(* In the kernel's table over any checked list of definitions. The rank of a declared constant is above its arity
   and its type; its body is not a part of the row, so the order says nothing about the heads of the body. *)
Section Kernel_premises.
Context {name : Type} (eq_name : name -> name -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b).
Local Notation KT := (kernel eq_name eq_sound).
Theorem kernel_premises_low es : ok_list KT own_name es -> let T := with_definitions KT (registered KT es) in let b := bonus_of KT kernel_bonus 1 kernel_weight es in
  forall k ix r, term_rows _ T k ix = Some r -> ok_all _ T (given r) -> Forall (fun h => whole_premise b 1 kernel_weight h < rank b 1 kernel_weight k ix) (premises r).
Proof. intros all T b k ix r. apply premises_low. eapply defined_falls; [exact (kernel_falls eq_name eq_sound)|exact all]. Qed.
End Kernel_premises.
Print Assumptions kernel_premises_low.
