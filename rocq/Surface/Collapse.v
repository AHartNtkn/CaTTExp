From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Pasting Weakening Subst Kernel.Rules Kernel.Worlds Kernel.Marks
  Kernel.Typing Kernel.Substitution Surface.Words Surface.Equivalence.
Import ListNotations.

(* The collapse lemma of notes/surface-faithfulness.md §3.1.

   A substitution σ : P → Γ of T is a pure substitution σ₀ : P → G followed by a
   substitution ρ : G → Γ that puts the atoms back. Here the atoms are terms that
   are not pure coherences: formers, variables of Γ, and coherences with a former
   in their context or type. If two pure words agree after σ, they agree after σ₀.
   So a cell between them that has the value of an identity can be contracted
   over G, where every term is pure, and the contraction is carried to Γ by ρ.

   Hypotheses of the theorem: the contraction over G, which is the input (P); that
   a pure substitution acts on V_∞; that the type of a term is a type, which is
   proved for the kernel in Kernel/Presupposition.v; and that the side condition
   of T accepts no well typed coherence whose context has cells above its own dimension.
   V_∞ is not formalized. "The same value" is a parameter. *)
Section Collapse.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Hypothesis eqb_const_refl : forall k, eqb_const sig k k = true.
Context (kit : formers K).
Local Abbreviation alone D := (top sig [] (len D)).
Local Abbreviation okctx := (ok_ctx sig kit).
Local Abbreviation okty := (ok_ty sig kit).
Local Abbreviation oktm := (ok_tm sig kit).
Local Abbreviation oksub := (ok_sub sig kit).
Local Abbreviation pure_ty := (pure_ty sig).
Local Abbreviation pure_tm := (pure_tm sig).
Local Abbreviation pure_ctx := (pure_ctx sig).
Local Abbreviation pure_sub := (pure_sub sig).
Local Abbreviation eqb := (eqb_tm K (eqb_const sig)).

Lemma eqb_spec t u : eqb t u = true <-> t = u.
Proof.
  split; [apply (proj1 (proj2 (syntax_eqb_sound K _ (eqb_const_sound sig))))|intros <-].
  apply (proj1 (proj2 (CheckWith.syntax_eqb_refl sig eqb_const_refl))).
Qed.

(* ** The atoms are the entries of ρ, and an atom becomes its position there *)
Fixpoint find (r : Sub K) t : option nat :=
  match r with
  | sub_empty => None
  | sub_extend r a => match find r t with
      | Some i => Some i | None => if eqb a t then Some (sub_len K r) else None end
  end.

Fixpoint abs_tm r t : Tm K :=
  match find r t with
  | Some i => var i
  | None => match t with coh D A s => coh D A (abs_sub r s) | _ => t end
  end
with abs_sub r s : Sub K :=
  match s with sub_empty => sub_empty | sub_extend s t => sub_extend (abs_sub r s) (abs_tm r t) end.
Fixpoint abs_ty r A : Ty K :=
  match A with star => star | arr A t u => arr (abs_ty r A) (abs_tm r t) (abs_tm r u) end.

Definition atomic t := match t with coh D A _ => ~ (pure_ctx D /\ pure_ty A) | _ => True end.

(* All atoms of t are entries of ρ *)
Fixpoint covered_tm r t : Prop :=
  match find r t with
  | Some _ => True
  | None => match t with coh D A s => pure_ctx D /\ pure_ty A /\ covered_sub r s | _ => False end
  end
with covered_sub r s : Prop :=
  match s with sub_empty => True | sub_extend s t => covered_sub r s /\ covered_tm r t end.
Fixpoint covered_ty r A : Prop :=
  match A with star => True | arr A t u => covered_ty r A /\ covered_tm r t /\ covered_tm r u end.

(* The atoms with their types, in the order of formation: the atoms in the type
   of an atom come before it. G is the computad of the note. *)
Inductive atoms w Gamma : Sub K -> Ctx K -> Type :=
| no_atom : atoms w Gamma sub_empty empty
| next_atom r G a A : atoms w Gamma r G -> atomic a -> find r a = None ->
    oktm w Gamma a A -> okty w Gamma A -> covered_ty r A ->
    atoms w Gamma (sub_extend r a) (extend G (abs_ty r A)).

(* ** Finding *)
Lemma find_below r t i : find r t = Some i -> i < sub_len K r /\ sub_lookup K r i = t.
Proof.
  induction r as [|r IH a]; cbn [find sub_len sub_lookup]; [discriminate|].
  destruct (find r t) as [j|].
  - intros [= <-]. destruct (IH eq_refl) as [below here]. split; [lia|].
    destruct (Nat.eqb_spec j (sub_len K r)); [lia|exact here].
  - destruct (eqb a t) eqn:same; [|discriminate]. intros [= <-]. apply eqb_spec in same.
    rewrite Nat.eqb_refl. split; [lia|exact same].
Qed.

Lemma atoms_len w Gamma r G : atoms w Gamma r G -> sub_len K r = len G.
Proof. induction 1; cbn; congruence. Qed.

Lemma find_coh w Gamma r G D A s : atoms w Gamma r G -> pure_ctx D -> pure_ty A -> find r (coh D A s) = None.
Proof.
  intros listed pD pA. induction listed as [|r G a B listed IH atom new typed ty cov]; [reflexivity|].
  cbn [find]. rewrite IH. destruct (eqb a (coh D A s)) eqn:same; [|reflexivity].
  apply eqb_spec in same. subst a. exfalso. now apply atom.
Qed.

(* One more atom changes nothing for a term that is covered already *)
Lemma abs_more r a : atomic a ->
  (forall A, covered_ty r A -> abs_ty (sub_extend r a) A = abs_ty r A) /\
  (forall t, covered_tm r t -> abs_tm (sub_extend r a) t = abs_tm r t) /\
  (forall G : Ctx K, True) /\
  (forall s, covered_sub r s -> abs_sub (sub_extend r a) s = abs_sub r s).
Proof.
  intros atom. apply syntax_ind; cbn [covered_ty covered_sub abs_ty abs_sub]; try easy.
  - intros A IA t It u Iu (ca & ct & cu). now rewrite IA, It, Iu.
  - intros i. cbn [covered_tm abs_tm find]. now destruct (find r (var i)).
  - intros D _ A _ s IH. cbn [covered_tm abs_tm find]. destruct (find r (coh D A s)); [reflexivity|].
    intros (pD & pA & cs). destruct (eqb a (coh D A s)) eqn:same; [|now rewrite IH].
    apply eqb_spec in same. subst a. exfalso. now apply atom.
  - intros k. cbn [covered_tm abs_tm find]. now destruct (find r (cst k)).
  - intros k ix s _. cbn [covered_tm abs_tm find]. now destruct (find r (former k ix s)).
  - intros s Is t It (cs & ct). now rewrite Is, It.
Qed.

Lemma covered_more r a :
  (forall A, covered_ty r A -> covered_ty (sub_extend r a) A) /\
  (forall t, covered_tm r t -> covered_tm (sub_extend r a) t) /\
  (forall G : Ctx K, True) /\
  (forall s, covered_sub r s -> covered_sub (sub_extend r a) s).
Proof.
  apply syntax_ind; cbn [covered_ty covered_sub]; try tauto.
  - intros i. cbn [covered_tm find]. now destruct (find r (var i)).
  - intros D _ A _ s IH. cbn [covered_tm find]. destruct (find r (coh D A s)); [easy|].
    destruct (eqb a (coh D A s)); tauto.
  - intros k. cbn [covered_tm find]. now destruct (find r (cst k)).
  - intros k ix s _. cbn [covered_tm find]. now destruct (find r (former k ix s)).
Qed.

(* ** Putting the atoms back *)
Lemma put_back r :
  (forall A, covered_ty r A -> subst_ty (abs_ty r A) r = A) /\
  (forall t, covered_tm r t -> subst_tm K (abs_tm r t) r = t) /\
  (forall G : Ctx K, True) /\
  (forall s, covered_sub r s -> compose K (abs_sub r s) r = s).
Proof.
  apply syntax_ind; cbn [covered_ty covered_sub abs_ty abs_sub subst_ty compose]; try easy.
  - intros A IA t It u Iu (ca & ct & cu). now rewrite IA, It, Iu.
  - intros i. cbn [covered_tm abs_tm]. destruct (find r (var i)) eqn:here; [|easy]. intros _. now apply find_below.
  - intros D _ A _ s IH. cbn [covered_tm abs_tm]. destruct (find r (coh D A s)) eqn:here.
    + intros _. now apply find_below.
    + intros (_ & _ & cs). cbn [subst_tm]. now rewrite IH.
  - intros k. cbn [covered_tm abs_tm]. destruct (find r (cst k)) eqn:here; [|easy]. intros _. now apply find_below.
  - intros k ix s _. cbn [covered_tm abs_tm]. destruct (find r (former k ix s)) eqn:here; [|easy].
    intros _. now apply find_below.
  - intros s Is t It (cs & ct). now rewrite Is, It.
Qed.

Section Atoms.
Context (w : world K) (Gamma : Ctx K) (r : Sub K) (G : Ctx K) (listed : atoms w Gamma r G).

(* ** Abstraction commutes with a pure substitution *)
Lemma abs_lookup s i : i < sub_len K s -> abs_tm r (sub_lookup K s i) = sub_lookup K (abs_sub r s) i.
Proof.
  assert (size : forall s, sub_len K (abs_sub r s) = sub_len K s) by (induction s0; cbn; congruence).
  induction s as [|s IH t]; cbn [sub_len sub_lookup abs_sub]; [lia|]. rewrite size. intros below.
  destruct (Nat.eqb_spec i (sub_len K s)); [reflexivity|]. apply IH. lia.
Qed.
Lemma abs_subst s :
  (forall A, pure_ty A -> scoped_ty (sub_len K s) A -> abs_ty r (subst_ty A s) = subst_ty A (abs_sub r s)) /\
  (forall t, pure_tm t -> scoped_tm (sub_len K s) t -> abs_tm r (subst_tm K t s) = subst_tm K t (abs_sub r s)) /\
  (forall G : Ctx K, True) /\
  (forall q, pure_sub q -> scoped_sub (sub_len K s) q -> abs_sub r (compose K q s) = compose K q (abs_sub r s)).
Proof.
  apply syntax_ind; cbn [Equivalence.pure_ty Equivalence.pure_tm Equivalence.pure_sub scoped_ty scoped_tm
    scoped_sub subst_ty subst_tm compose abs_ty abs_sub]; try easy.
  - intros A IA t It u Iu (? & ? & ?) (? & ? & ?). now rewrite IA, It, Iu.
  - intros i _ below. now apply abs_lookup.
  - intros D _ A _ q IH (pD & pA & pq) below. cbn [abs_tm].
    rewrite (find_coh w Gamma r G) by assumption. now rewrite IH.
  - intros q IH t It (? & ?) (? & ?). now rewrite IH, It.
Qed.

(* ** The abstraction of a typed term is typed over G, and pure *)
Lemma atom_typed a i : find r a = Some i ->
  exists A, inhabited (oktm w Gamma a A) /\ covered_ty r A /\ lookup G i = Some (abs_ty r A).
Proof.
  revert i. induction listed as [|q H b B rest IH atom new typed ty cov]; intros i; cbn [find]; [discriminate|].
  pose proof (atoms_len _ _ _ _ rest) as size. pose proof (proj1 (abs_more q b atom)) as more.
  destruct (find q a) as [j|] eqn:here.
  - intros [= <-]. destruct (IH rest j eq_refl) as (A & typed' & cA & found).
    exists A. split; [exact typed'|]. split; [now apply covered_more|].
    rewrite (more A cA). now apply lookup_extend.
  - destruct (eqb b a) eqn:same; [|discriminate]. intros [= <-]. apply eqb_spec in same. subst b.
    exists B. split; [now constructor|]. split; [now apply covered_more|].
    cbn [lookup]. now rewrite size, Nat.eqb_refl, more.
Qed.

End Atoms.

Fixpoint abs_tm_typed w Gamma r G (listed : atoms w Gamma r G) v (okG : okctx v G) t A (d : oktm w Gamma t A) {struct d} : covered_tm r t -> inhabited (oktm v G (abs_tm r t) (abs_ty r A))
with abs_sub_typed w Gamma r G (listed : atoms w Gamma r G) v (okG : okctx v G) s D ns (d : oksub w Gamma s D ns) {struct d} : pure_ctx D -> closed_context D ->
  covered_sub r s -> inhabited (oksub v G (abs_sub r s) D []).
Proof.
  - destruct (find r t) as [i|] eqn:here.
    + intros _. destruct (atom_typed w Gamma r G listed t i here) as (B & [typed] & _ & found).
      rewrite <- (ok_unique sig kit w w Gamma t B A typed d).
      replace (abs_tm r t) with (@var K i) by (destruct t; cbn [abs_tm]; now rewrite here).
      constructor. now constructor.
    + destruct d as [G' i A wf found|G' D A t u s p wf ty side ds|G' k ix q s found ds ps].
      * cbn [covered_tm]. now rewrite here.
      * cbn [covered_tm]. rewrite here. intros (pD & pA & cs).
        pose proof (ok_ctx_closed sig kit _ _ wf) as closed.
        destruct (abs_sub_typed w _ r G listed v okG s D _ ds pD closed cs) as [ds'].
        destruct (ok_sub_scope sig kit _ _ _ _ _ ds) as [_ size].
        rewrite (proj1 (abs_subst w _ r G listed s) (arr A t u) pA) by (rewrite size; exact (ok_ty_scope sig kit _ _ _ ty)).
        cbn [abs_tm]. rewrite here. constructor. now constructor.
      * cbn [covered_tm]. now rewrite here.
  - destruct d as [G' ns wf marks|G' s D t A ns ds dt marks].
    + intros _ _ _. constructor. now constructor.
    + intros [pD pA] closed [cs ct].
      destruct (abs_sub_typed w _ r G listed v okG s D _ ds pD (closed_context_prefix D A closed) cs) as [ds'].
      destruct (abs_tm_typed w _ r G listed v okG t _ dt ct) as [dt'].
      destruct (ok_sub_scope sig kit _ _ _ _ _ ds) as [_ size].
      rewrite (proj1 (abs_subst w _ r G listed s) A pA) in dt' by (rewrite size; exact (closed_context_last D A closed)).
      constructor. now constructor.
Qed.

Lemma abs_ty_typed w Gamma r G v A : atoms w Gamma r G -> okctx v G -> okty w Gamma A -> covered_ty r A ->
  inhabited (okty v G (abs_ty r A)).
Proof.
  intros listed okG ty. destruct ty as [Gamma wf|Gamma A t u dt du]; intros cov; [constructor; now constructor|].
  destruct cov as (_ & ct & cu).
  destruct (abs_tm_typed w Gamma r G listed v okG t A dt ct) as [dt'].
  destruct (abs_tm_typed w Gamma r G listed v okG u A du cu) as [du']. constructor. now constructor.
Qed.

Lemma abs_pure r :
  (forall A, covered_ty r A -> pure_ty (abs_ty r A)) /\ (forall t, covered_tm r t -> pure_tm (abs_tm r t)) /\
  (forall G : Ctx K, True) /\ (forall s, covered_sub r s -> pure_sub (abs_sub r s)).
Proof.
  apply syntax_ind; cbn [covered_ty covered_sub abs_ty abs_sub Equivalence.pure_ty Equivalence.pure_sub]; try tauto.
  - intros i. cbn [covered_tm abs_tm]. now destruct (find r (var i)).
  - intros D _ A _ s IH. cbn [covered_tm abs_tm]. destruct (find r (coh D A s)); [easy|].
    cbn [Equivalence.pure_tm]. tauto.
  - intros k. cbn [covered_tm abs_tm]. now destruct (find r (cst k)).
  - intros k ix s _. cbn [covered_tm abs_tm]. now destruct (find r (former k ix s)).
Qed.

(* G is a pure context of T, in any world *)
Theorem computad_ok w Gamma r G v : atoms w Gamma r G -> inhabited (okctx v G) /\ pure_ctx G.
Proof.
  intros listed. induction listed as [|r G a A listed [[IH] pG] atom new typed ty cov]; [split; [constructor; constructor|exact I]|].
  destruct (abs_ty_typed w Gamma r G v A listed IH ty cov) as [ty'].
  split; [constructor; now constructor|]. split; [exact pG|now apply abs_pure].
Qed.

(* ρ is a substitution of T *)
Theorem atoms_ok w Gamma r G : okctx w Gamma -> atoms w Gamma r G -> inhabited (oksub w Gamma r G []).
Proof.
  intros wf listed. induction listed as [|r G a A listed [IH] atom new typed ty cov]; [constructor; now constructor|].
  constructor. constructor; [exact IH| |reflexivity]. now rewrite (proj1 (put_back r)).
Qed.

(* ** The list of atoms exists, and is finite

   The atoms in σ, those in their types, and so on: this stops because a term in
   the type of an atom has a lower dimension than the atom, and an argument of a
   coherence has no higher dimension than the coherence. *)
Section Finite.
(* Proved for the kernel's tables in Kernel/Presupposition.v ([ok_type]) *)
Hypothesis presupposed : forall w G t A, fitting sig w G -> oktm w G t A -> okty w G A.
(* The side condition of T accepts a well typed coherence only if its context has
   no cells above its own dimension.

   This is proved in CoherenceDim.v for tables without shapes, so without (DES),
   and argued on paper for the kernel's tables with (DES). It is false
   for some tables [kit]: a table can give a head a [shape] of higher dimension
   than the head has. So the lemma is about tables where it holds. *)
Hypothesis coherence_dim : forall D A t u i B, pasting D -> okty (alone D) D (arr A t u) ->
  kernel_side (rule_of kit) D A t u = true -> lookup D i = Some B -> dim K B <= S (dim K A).

(* One list extends another *)
Inductive longer : Sub K -> Sub K -> Prop :=
| longer_refl r : longer r r
| longer_next r r' a : longer r r' -> longer r (sub_extend r' a).
Lemma longer_trans r r' r'' : longer r r' -> longer r' r'' -> longer r r''.
Proof. intros one two. induction two; auto using longer. Qed.
Lemma longer_covers r r' : longer r r' ->
  (forall A, covered_ty r A -> covered_ty r' A) /\ (forall t, covered_tm r t -> covered_tm r' t) /\
  (forall G : Ctx K, True) /\ (forall s, covered_sub r s -> covered_sub r' s).
Proof.
  induction 1 as [r|r r' a more (IA & It & _ & Is)]; [tauto|].
  destruct (covered_more r' a) as (cA & ct & _ & cs). repeat split; auto.
Qed.

Definition listable w Gamma (covers : Sub K -> Prop) := forall r G, atoms w Gamma r G ->
  exists r' G', inhabited (atoms w Gamma r' G') /\ longer r r' /\ covers r'.

Lemma pure_dec : (forall A, pure_ty A \/ ~ pure_ty A) /\ (forall t, pure_tm t \/ ~ pure_tm t) /\
  (forall G, pure_ctx G \/ ~ pure_ctx G) /\ (forall s, pure_sub s \/ ~ pure_sub s).
Proof.
  apply syntax_ind; cbn [Equivalence.pure_ty Equivalence.pure_tm Equivalence.pure_ctx Equivalence.pure_sub];
    tauto.
Qed.

Context (w : world K) (Gamma : Ctx K) (fits : fitting sig w Gamma).
Lemma type_of t A : oktm w Gamma t A -> okty w Gamma A.
Proof. exact (presupposed w Gamma t A fits). Qed.

(* An atom can be listed when the atoms in its type can *)
Lemma list_atom a A : atomic a -> oktm w Gamma a A -> listable w Gamma (fun r => covered_ty r A) ->
  listable w Gamma (fun r => covered_tm r a).
Proof.
  intros atom typed types r G listed. destruct (types r G listed) as (r' & G' & [listed'] & more & cov).
  destruct (find r' a) as [i|] eqn:here.
  - exists r', G'. split; [now constructor|]. split; [exact more|].
    destruct a; cbn [covered_tm]; now rewrite here.
  - exists (sub_extend r' a), (extend G' (abs_ty r' A)). split.
    + constructor. constructor; auto. eapply type_of; exact typed.
    + split; [now constructor|].
      assert (found : find (sub_extend r' a) a = Some (sub_len K r')).
      { cbn [find]. rewrite here. now rewrite (proj2 (eqb_spec a a) eq_refl). }
      destruct a; cbn [covered_tm]; now rewrite found.
Qed.

Lemma list_terms n : (forall A, okty w Gamma A -> dim K A <= n -> listable w Gamma (fun r => covered_ty r A)) ->
  (forall A : Ty K, True) /\
  (forall t A, oktm w Gamma t A -> dim K A <= n -> listable w Gamma (fun r => covered_tm r t)) /\
  (forall G : Ctx K, True) /\
  (forall s D ns, oksub w Gamma s D ns -> (forall i B, lookup D i = Some B -> dim K B <= n) ->
    listable w Gamma (fun r => covered_sub r s)).
Proof.
  intros types. apply syntax_ind; try (intros; exact I).
  - intros i A typed below. apply (list_atom _ A); [exact I|exact typed|]. apply types; [|exact below].
    eapply type_of; exact typed.
  - intros D _ B _ s IH A typed below.
    destruct (proj1 (proj2 (proj2 pure_dec)) D) as [pD|no], (proj1 pure_dec B) as [pB|no'].
    2, 3, 4: apply (list_atom _ A); [cbn [atomic]; tauto|exact typed|];
      apply types; [eapply type_of; exact typed|exact below].
    assert (parts : exists C t u, B = arr C t u /\ A = subst_ty B s /\ inhabited (pasting D) /\
      inhabited (okty (alone D) D (arr C t u)) /\ kernel_side (rule_of kit) D C t u = true /\ inhabited (oksub w Gamma s D [])).
    { inversion typed; subst. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
      split; [now constructor|]. split; [now constructor|]. split; [assumption|now constructor]. }
    destruct parts as (C & t & u & -> & -> & [p] & [ty] & side & [ds]).
    rewrite dim_subst in below. cbn [dim] in below.
    assert (bound : forall i B, lookup D i = Some B -> dim K B <= n).
    { intros i B found. pose proof (coherence_dim D C t u i B p ty side found). lia. }
    intros r G listed. destruct (IH D [] ds bound r G listed) as (r' & G' & ok & more & cov).
    exists r', G'. split; [exact ok|]. split; [exact more|]. cbn [covered_tm].
    destruct (find r' (coh D (arr C t u) s)); [exact I|]. auto.
  - intros k A typed. inversion typed.
  - intros k ix s _ A typed below. apply (list_atom _ A); [exact I|exact typed|].
    apply types; [eapply type_of; exact typed|exact below].
  - intros D ns _ _ r G listed. exists r, G. split; [now constructor|]. split; [constructor|exact I].
  - intros s Is t It D ns typed bound.
    assert (parts : exists E B, D = extend E B /\ inhabited (oksub w Gamma s E []) /\
      inhabited (oktm w Gamma t (subst_ty B s))) by (inversion typed; subst; do 2 eexists; split; [reflexivity|split; now constructor]).
    destruct parts as (E & B & -> & [ds] & [dt]). intros r G listed.
    assert (low : dim K (subst_ty B s) <= n).
    { rewrite dim_subst. apply (bound (len E)). cbn [lookup]. now rewrite Nat.eqb_refl. }
    destruct (Is E [] ds (fun i C found => bound i C (lookup_extend E i C B found)) r G listed)
      as (r1 & G1 & [ok1] & more1 & cov1).
    destruct (It _ dt low r1 G1 ok1) as (r2 & G2 & ok2 & more2 & cov2).
    exists r2, G2. split; [exact ok2|]. split; [exact (longer_trans _ _ _ more1 more2)|].
    split; [now apply (longer_covers r1)|exact cov2].
Qed.

Lemma list_types n A : okty w Gamma A -> dim K A <= n -> listable w Gamma (fun r => covered_ty r A).
Proof.
  revert A. induction n as [|n IH]; intros A typed below r G listed;
    (destruct A as [|A t u]; [exists r, G; split; [now constructor|split; [constructor|exact I]]|]);
    cbn [dim] in below; [lia|].
  assert (parts : inhabited (oktm w Gamma t A) /\ inhabited (oktm w Gamma u A)) by (inversion typed; subst; split; now constructor).
  destruct parts as [[dt] [du]]. assert (le : dim K A <= n) by lia.
  destruct (IH A (type_of _ _ dt) le r G listed) as (r1 & G1 & [ok1] & more1 & cov1).
  destruct (list_terms n IH) as (_ & terms & _).
  destruct (terms t A dt le r1 G1 ok1) as (r2 & G2 & [ok2] & more2 & cov2).
  destruct (terms u A du le r2 G2 ok2) as (r3 & G3 & ok3 & more3 & cov3).
  exists r3, G3. split; [exact ok3|]. split; [eauto using longer_trans|]. cbn [covered_ty].
  split; [apply (longer_covers r1); eauto using longer_trans|]. split; [now apply (longer_covers r2)|exact cov3].
Qed.

Theorem list_exists s P ns : oksub w Gamma s P ns ->
  exists r G, inhabited (atoms w Gamma r G) /\ covered_sub r s.
Proof.
  intros ds. set (n := dim_ctx K P).
  assert (bound : forall i B, lookup P i = Some B -> dim K B <= n).
  { subst n. clear. induction P as [|P IH C]; cbn [lookup dim_ctx]; [discriminate|]. intros i B.
    destruct (Nat.eqb i (len P)); [intros [= ->]; lia|]. intros found. specialize (IH i B found). lia. }
  destruct (list_terms n (list_types n)) as (_ & _ & _ & subs).
  destruct (subs s P ns ds bound sub_empty empty ltac:(constructor)) as (r & G & ok & _ & cov). eauto.
Qed.
End Finite.

(* ** Pure terms can be substituted, without any condition on marks *)
Lemma pure_lookup G i A : pure_ctx G -> lookup G i = Some A -> pure_ty A.
Proof.
  induction G as [|G IH B]; cbn [lookup]; [discriminate|]. intros [pG pB].
  destruct (Nat.eqb i (len G)); [now intros [= <-]|now apply IH].
Qed.

Fixpoint pure_tm_subst v G t A (d : oktm v G t A) {struct d} : pure_tm t ->
  forall w Gamma s, oksub w Gamma s G [] -> inhabited (oktm w Gamma (subst_tm K t s) (subst_ty A s))
with pure_sub_compose v G q D ns (d : oksub v G q D ns) {struct d} : pure_sub q -> closed_context D ->
  forall w Gamma s, oksub w Gamma s G [] -> inhabited (oksub w Gamma (compose K q s) D []).
Proof.
  - destruct d as [G i A wf found|G D A t u q p wf ty side dq|G k ix q r found dq ps]; intros pt w Gamma s ds.
    + constructor. exact (ok_lookup_sub sig kit w Gamma s G [] ds (ok_ctx_closed sig kit v G wf) i A found).
    + destruct pt as (pD & pA & pq).
      destruct (pure_sub_compose _ _ _ _ _ dq pq (ok_ctx_closed sig kit _ _ wf) w Gamma s ds) as [dqs].
      destruct (ok_sub_scope sig kit _ _ _ _ _ dq) as [_ size].
      rewrite subst_ty_assoc by (rewrite size; exact (ok_ty_scope sig kit _ _ _ ty)).
      constructor. cbn [subst_tm]. now constructor.
    + destruct pt.
  - destruct d as [G ns wf marks|G q D t A ns dq dt marks]; intros pq closed w Gamma s ds.
    + constructor. constructor; [exact (ok_sub_ambient sig kit _ _ _ _ _ ds)|reflexivity].
    + destruct pq as [pq pt].
      destruct (pure_sub_compose _ _ _ _ _ dq pq (closed_context_prefix D A closed) w Gamma s ds) as [dqs].
      destruct (pure_tm_subst _ _ _ _ dt pt w Gamma s ds) as [dts].
      destruct (ok_sub_scope sig kit _ _ _ _ _ dq) as [_ size].
      rewrite subst_ty_assoc in dts by (rewrite size; exact (closed_context_last D A closed)).
      constructor. now constructor.
Qed.

(* ** The lemma *)
Definition identity (c : @cell K) : Tm K := snd (one c).

Lemma pure_subst s : pure_sub s ->
  (forall A, pure_ty A -> pure_ty (subst_ty A s)) /\ (forall t, pure_tm t -> pure_tm (subst_tm K t s)) /\
  (forall G : Ctx K, True) /\ (forall q, pure_sub q -> pure_sub (compose K q s)).
Proof.
  intros ps. apply syntax_ind; cbn [Equivalence.pure_ty Equivalence.pure_tm Equivalence.pure_sub
    subst_ty subst_tm compose]; try tauto.
  intros i _. induction s as [|s IH t]; cbn [sub_lookup]; [exact I|]. destruct ps as [ps pt].
  destruct (Nat.eqb i (sub_len K s)); [exact pt|now apply IH].
Qed.

Section Statement.
Context (same_value : Ctx K -> Tm K -> Tm K -> Prop).
(* A pure substitution acts on V_∞ *)
Hypothesis value_subst : forall P G s t u, pure_sub s -> inhabited (oksub (alone G) G s P []) ->
  same_value P t u -> same_value G (subst_tm K t s) (subst_tm K u s).

(* What it means that data contract a cell k : l → l to the identity of l = (A, l),
   over a pure context by pure terms, and over any context. The two examples below
   are one cell k → 1, and all the data of a shape J, such as an invertible cylinder. *)
Context (pure_contracts : Ctx K -> @cell K -> Tm K -> Prop).
Context (contracts : world K -> Ctx K -> @cell K -> Tm K -> Prop).
Hypothesis contracts_subst : forall G A l k w Gamma r, pure_ctx G ->
  pure_contracts G (A, l) k -> oksub w Gamma r G [] ->
  contracts w Gamma (subst_cell (A, l) r) (subst_tm K k r).
(* (P), at the data in question: over a finite pure computad, a cell l → l with
   the value of the identity is contracted. *)
Hypothesis P_input : forall G A l k, okctx (alone G) G -> pure_ctx G ->
  oktm (alone G) G k (arr A l l) -> pure_ty A -> pure_tm l -> pure_tm k ->
  same_value G k (identity (A, l)) -> pure_contracts G (A, l) k.

(* κ : l → l′ is a pure cell over P with the value of an identity, such as a
   composite of whiskered coherences between equal words, and σ is a
   substitution of T with l[σ] = l′[σ].

   [atoms w Gamma r G] and [covered_sub r s] list the atoms that occur in σ and
   in the types of these atoms. *)
Theorem collapse_listed P A l l' k : okctx (alone P) P ->
  oktm (alone P) P k (arr A l l') -> pure_ty A -> pure_tm l -> pure_tm l' -> pure_tm k ->
  same_value P k (identity (A, l)) -> pure_ctx P ->
  forall w Gamma s r G, okctx w Gamma -> oksub w Gamma s P [] ->
    atoms w Gamma r G -> covered_sub r s ->
    subst_tm K l s = subst_tm K l' s ->
    contracts w Gamma (subst_cell (A, l) s) (subst_tm K k s).
Proof.
  intros okP dk pA pl pl' pk trivial pP w Gamma s r G wf ds listed cov meet.
  destruct (computad_ok w Gamma r G (alone G) listed) as [[okG] pG].
  destruct (atoms_ok w Gamma r G wf listed) as [dr].
  pose proof (ok_ctx_closed sig kit _ _ okP) as closed.
  destruct (abs_sub_typed w Gamma r G listed (alone G) okG s P [] ds pP closed cov) as [ds0].
  pose proof (proj2 (proj2 (proj2 (abs_pure r))) s cov) as ps0.
  pose proof (proj2 (proj2 (proj2 (put_back r))) s cov) as back.
  destruct (ok_sub_scope sig kit _ _ _ _ _ ds) as [_ size].
  destruct (ok_sub_scope sig kit _ _ _ _ _ ds0) as [_ size0].
  destruct (ok_tm_scope sig kit _ _ _ _ dk) as [sk (sA & sl & sl')].
  set (s0 := abs_sub r s) in *.
  assert (meet0 : subst_tm K l s0 = subst_tm K l' s0).
  { unfold s0. destruct (abs_subst w Gamma r G listed s) as (_ & at_tm & _). rewrite size in at_tm.
    rewrite <- !at_tm by assumption. now rewrite meet. }
  destruct (pure_tm_subst _ _ _ _ dk pk (alone G) G s0 ds0) as [dk0].
  cbn [subst_ty] in dk0. rewrite <- meet0 in dk0.
  assert (pure0 : pure_ty (subst_ty A s0) /\ pure_tm (subst_tm K l s0) /\ pure_tm (subst_tm K k s0)).
  { destruct (pure_subst s0 ps0) as (on_ty & on_tm & _). auto. }
  destruct pure0 as (pA0 & pl0 & pk0).
  assert (value0 : same_value G (subst_tm K k s0) (identity (subst_cell (A, l) s0))).
  { unfold identity. rewrite <- one_subst. apply (value_subst P); [exact ps0|now constructor|exact trivial]. }
  pose proof (P_input G _ _ _ okG pG dk0 pA0 pl0 pk0 value0) as filled.
  pose proof (contracts_subst G _ _ _ w Gamma r pG filled dr) as moved.
  unfold subst_cell in moved |- *. cbn [fst snd] in moved |- *.
  rewrite subst_ty_assoc, !subst_tm_assoc, back in moved by (rewrite size0; assumption). exact moved.
Qed.

(* The same, with the list from [list_exists] *)
Hypothesis presupposed : forall w G t A, fitting sig w G -> oktm w G t A -> okty w G A.
Hypothesis coherence_dim : forall D A t u i B, pasting D -> okty (alone D) D (arr A t u) ->
  kernel_side (rule_of kit) D A t u = true -> lookup D i = Some B -> dim K B <= S (dim K A).
Theorem collapse P A l l' k : okctx (alone P) P ->
  oktm (alone P) P k (arr A l l') -> pure_ty A -> pure_tm l -> pure_tm l' -> pure_tm k ->
  same_value P k (identity (A, l)) -> pure_ctx P ->
  forall w Gamma s, fitting sig w Gamma -> okctx w Gamma -> oksub w Gamma s P [] ->
    subst_tm K l s = subst_tm K l' s ->
    contracts w Gamma (subst_cell (A, l) s) (subst_tm K k s).
Proof.
  intros okP dk pA pl pl' pk trivial pP w Gamma s fits wf ds meet.
  destruct (list_exists presupposed coherence_dim w Gamma fits s P [] ds) as (r & G & [listed] & cov).
  now apply (collapse_listed P A l l' k okP dk pA pl pl' pk trivial pP w Gamma s r G).
Qed.
End Statement.

(* ** Two kinds of data

   (1) One cell m : k → 1 *)
Definition contracting (c : @cell K) k : Ty K := arr (arr (fst c) (snd c) (snd c)) k (identity c).
Definition pure_cell G c k := exists m, pure_tm m /\ inhabited (oktm (alone G) G m (contracting c k)).
Definition some_cell w G c k := exists m, inhabited (oktm w G m (contracting c k)).

Lemma cell_subst G A l k w Gamma r : pure_ctx G -> pure_cell G (A, l) k -> oksub w Gamma r G [] ->
  some_cell w Gamma (subst_cell (A, l) r) (subst_tm K k r).
Proof.
  intros _ (m & pm & [dm]) dr. exists (subst_tm K m r).
  pose proof (pure_tm_subst _ _ _ _ dm pm w Gamma r dr) as moved. revert moved.
  unfold contracting, identity. now rewrite <- one_subst.
Qed.

(* (2) A substitution into a context J that starts with the two cells k and 1,
   with their common boundary. J can be the context of an invertible cylinder
   together with its inverses and the cells of their evidence, up to some
   dimension. J is one finite context, so this gives each finite stage of an
   invertible cylinder. It does not give the mark inv of the kernel, nor one
   choice for all stages. *)
Definition two_cells (c : @cell K) k : Sub K :=
  sub_extend (of_list (tower (arr (fst c) (snd c) (snd c), k)) sub_empty) (identity c).
Fixpoint starts (m b : Sub K) : Prop :=
  m = b \/ match m with sub_empty => False | sub_extend m _ => starts m b end.
Definition pure_shape J G c k :=
  exists m, pure_sub m /\ starts m (two_cells c k) /\ inhabited (oksub (alone G) G m J []).
Definition some_shape J w G c k := exists m, starts m (two_cells c k) /\ inhabited (oksub w G m J []).

Lemma two_cells_subst A l k s :
  compose K (two_cells (A, l) k) s = two_cells (subst_cell (A, l) s) (subst_tm K k s).
Proof.
  unfold two_cells, identity. cbn [compose]. rewrite of_list_compose, <- tower_subst. cbn [compose].
  now rewrite <- one_subst.
Qed.
Lemma starts_subst m b s : starts m b -> starts (compose K m s) (compose K b s).
Proof.
  induction m as [|m IH t]; cbn [starts compose]; intros [<-|rest]; [now left|easy|now left|right; now apply IH].
Qed.

Lemma shape_subst J : closed_context J -> forall G A l k w Gamma r, pure_ctx G ->
  pure_shape J G (A, l) k -> oksub w Gamma r G [] ->
  some_shape J w Gamma (subst_cell (A, l) r) (subst_tm K k r).
Proof.
  intros closed G A l k w Gamma r _ (m & pm & first & [dm]) dr. exists (compose K m r). split.
  - rewrite <- two_cells_subst. now apply starts_subst.
  - exact (pure_sub_compose _ _ _ _ _ dm pm closed w Gamma r dr).
Qed.

Definition collapse_cell same_value value_subst :=
  collapse same_value value_subst pure_cell some_cell cell_subst.
Definition collapse_shape same_value value_subst J closed :=
  collapse same_value value_subst (pure_shape J) (some_shape J) (shape_subst J closed).
End Collapse.

Print Assumptions collapse_cell.
Print Assumptions collapse_shape.
