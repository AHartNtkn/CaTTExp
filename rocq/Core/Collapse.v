(* The collapse lemma of notes/surface-faithfulness.md §3.1.3, over the kernel without
   marks.

   A substitution σ : P → Γ of a pure context P is a pure substitution σ₀ : P → G
   followed by a substitution ρ : G → Γ that puts the atoms back. The atoms are the
   formers and the variables of Γ that occur in σ outside of formers. If two pure words
   agree after σ, they agree after σ₀. So a cell between them with the value of an
   identity is joined to the identity over G, where every term is pure, and ρ carries
   the join to Γ.

   Proved without hypotheses on V_∞: G and ρ exist ([list_exists]), G is a pure context
   ([computad_ok]), σ₀ is pure and typed ([abs_sub_typed], [abs_pure]), ρ is typed
   ([atoms_ok]) and σ₀ followed by ρ is σ ([put_back]).

   The theorem [collapse] has two hypotheses. V_∞ is not formalized: "the same value" is a parameter.
   - [value_subst]: a pure substitution acts on values.
   - [joined]: over a pure context, a pure cell l → l with the value of the identity is
     joined to the identity by a cell of type ≡. This is (P) together with Lemma 3′ of
     the note. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Words.
Import ListNotations.

Section Identity.
Context {K : Type}.
Lemma dim_subst (A : Ty K) s : dim (subst_ty A s) = dim A. Proof. induction A; cbn; auto. Qed.
Lemma boundary_subst (A : Ty K) s : boundary (subst_ty A s) = map (fun t => subst_tm t s) (boundary A).
Proof. induction A as [|B IH t u|B IH t u]; cbn; auto; now rewrite IH, map_app. Qed.
Lemma of_list_compose ts r (s : Sub K) : compose (of_list ts r) s = of_list (map (fun t => subst_tm t s) ts) (compose r s).
Proof. revert r. induction ts as [|t ts IH]; intros r; [reflexivity|]. exact (IH (sub_extend r t)). Qed.
Lemma one_subst (A : Ty K) t s : subst_tm (snd (one (A, t))) s = snd (one (subst_ty A s, subst_tm t s)).
Proof.
  unfold one, cdim, tower. cbv zeta. cbn [fst snd subst_tm]. rewrite dim_subst, of_list_compose, map_app, <- boundary_subst. reflexivity.
Qed.
End Identity.

Section Collapse.
Context (K : Type) (T : table K) (same_refl : forall k, same_name K T k k = true).
Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T).
Local Abbreviation ok_tm := (ok_tm K T). Local Abbreviation ok_sub := (ok_sub K T).
Local Abbreviation eqb := (eqb_tm K (same_name K T)).
Lemma eqb_spec t u : eqb t u = true <-> t = u.
Proof. split; [apply (eqb_sound K _ (same_name_sound K T))|intros <-; apply (eqb_refl K _ same_refl)]. Qed.

(* ** The atoms are the entries of ρ, and an atom becomes its position there *)
Fixpoint find (r : Sub K) t : option nat := match r with
  | sub_empty => None
  | sub_extend r a => match find r t with Some i => Some i | None => if eqb a t then Some (sub_len r) else None end end.
Definition name_of r t : Tm K := match find r t with Some i => var i | None => t end.
Fixpoint abs_tm r t : Tm K := match t with coh D A s => coh D A (abs_sub r s) | _ => name_of r t end
with abs_sub r s : Sub K := match s with sub_empty => sub_empty | sub_extend s t => sub_extend (abs_sub r s) (abs_tm r t) end.
Fixpoint abs_ty r A : Ty K := match A with arr A t u => arr (abs_ty r A) (abs_tm r t) (abs_tm r u) | _ => A end.
Definition atomic (t : Tm K) := match t with coh _ _ _ => False | _ => True end.
(* All atoms of t are entries of ρ *)
Definition found r t := match find r t with Some _ => True | None => False end.
Fixpoint covered_tm r t : Prop := match t with coh D A s => covered_sub r s | _ => found r t end
with covered_sub r s : Prop := match s with sub_empty => True | sub_extend s t => covered_sub r s /\ covered_tm r t end.
Fixpoint covered_ty r A : Prop := match A with
  | star => True | arr A t u => covered_ty r A /\ covered_tm r t /\ covered_tm r u | _ => False end.

(* The atoms with their types, in the order of formation: the atoms in the type of an
   atom come before it. G is the computad of the note. *)
Inductive atoms Gamma : Sub K -> Ctx K -> Type :=
| no_atom : atoms Gamma sub_empty empty
| next_atom r G a A : atoms Gamma r G -> atomic a -> find r a = None -> ok_tm Gamma a A -> ok_ty Gamma A -> covered_ty r A ->
    atoms Gamma (sub_extend r a) (extend G (abs_ty r A)).

Lemma find_below r t i : find r t = Some i -> i < sub_len r /\ sub_lookup r i = t.
Proof.
  induction r as [|r IH a]; cbn [find sub_len sub_lookup]; [discriminate|]. destruct (find r t) as [j|].
  - intros [= <-]. destruct (IH eq_refl) as [below here]. split; [lia|]. destruct (Nat.eqb_spec j (sub_len r)); [lia|exact here].
  - destruct (eqb a t) eqn:same; [|discriminate]. intros [= <-]. apply eqb_spec in same. rewrite Nat.eqb_refl. split; [lia|exact same].
Qed.
Lemma atoms_len Gamma r G : atoms Gamma r G -> sub_len r = len G.
Proof. induction 1; cbn; congruence. Qed.
Lemma abs_more r a : (forall A, covered_ty r A -> abs_ty (sub_extend r a) A = abs_ty r A) /\ (forall t, covered_tm r t -> abs_tm (sub_extend r a) t = abs_tm r t) /\
  (forall s, covered_sub r s -> abs_sub (sub_extend r a) s = abs_sub r s).
Proof.
  apply syntax_ind; cbn [covered_ty covered_tm covered_sub abs_ty abs_tm abs_sub]; try easy.
  - intros A IA t It u Iu [|g]; [|easy]. intros (ca & ct & cu). now rewrite IA, It, Iu.
  - intros i. unfold found, name_of. cbn [find]. now destruct (find r (var i)).
  - intros D A s IH c. now rewrite IH.
  - intros k ix s _. unfold found, name_of. cbn [find]. now destruct (find r (former k ix s)).
  - intros s Is t It (cs & ct). now rewrite Is, It.
Qed.
Lemma covered_more r a : (forall A, covered_ty r A -> covered_ty (sub_extend r a) A) /\ (forall t, covered_tm r t -> covered_tm (sub_extend r a) t) /\
  (forall s, covered_sub r s -> covered_sub (sub_extend r a) s).
Proof.
  apply syntax_ind; cbn [covered_ty covered_tm covered_sub]; try tauto.
  - intros A IA t It u Iu [|g]; cbn [covered_ty]; tauto.
  - intros i. unfold found. cbn [find]. now destruct (find r (var i)).
  - intros k ix s _. unfold found. cbn [find]. now destruct (find r (former k ix s)).
Qed.

(* ** Putting the atoms back *)
Lemma name_back r t : found r t -> subst_tm (name_of r t) r = t.
Proof. unfold found, name_of. destruct (find r t) eqn:here; [|easy]. intros _. now apply find_below. Qed.
Lemma put_back r : (forall A, covered_ty r A -> subst_ty (abs_ty r A) r = A) /\ (forall t, covered_tm r t -> subst_tm (abs_tm r t) r = t) /\
  (forall s, covered_sub r s -> compose (abs_sub r s) r = s).
Proof.
  apply syntax_ind; cbn [covered_ty covered_tm covered_sub abs_ty abs_tm abs_sub]; try easy; try (intros; now apply name_back).
  - intros A IA t It u Iu [|g]; [|easy]. intros (ca & ct & cu). cbn [subst_ty]. now rewrite IA, It, Iu.
  - intros D A s IH c. cbn [subst_tm]. now rewrite IH.
  - intros s Is t It (cs & ct). cbn [compose]. now rewrite Is, It.
Qed.

(* ** Abstraction commutes with a pure substitution *)
Lemma abs_len r s : sub_len (abs_sub r s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma abs_lookup r s i : i < sub_len s -> abs_tm r (sub_lookup s i) = sub_lookup (abs_sub r s) i.
Proof.
  induction s as [|s IH t]; cbn [sub_len sub_lookup abs_sub]; [lia|]. rewrite abs_len. intros below.
  destruct (Nat.eqb_spec i (sub_len s)); [reflexivity|]. apply IH. lia.
Qed.
Lemma abs_subst r s : (forall A, pure_ty A = true -> ty_in (sub_len s) A = true -> abs_ty r (subst_ty A s) = subst_ty A (abs_sub r s)) /\
  (forall t, pure_tm t = true -> tm_in (sub_len s) t = true -> abs_tm r (subst_tm t s) = subst_tm t (abs_sub r s)) /\
  (forall q, pure_sub q = true -> sub_in (sub_len s) q = true -> abs_sub r (compose q s) = compose q (abs_sub r s)).
Proof.
  apply syntax_ind; cbn [pure_ty pure_tm pure_sub ty_in tm_in sub_in subst_ty subst_tm compose abs_ty abs_sub]; try easy.
  - intros A IA t It u Iu [|g]; [|easy]. intros p q. parts. now rewrite IA, It, Iu.
  - intros i _ below. apply Nat.ltb_lt in below. now apply abs_lookup.
  - intros D A q IH p below. cbn [abs_tm]. now rewrite IH.
  - intros q IH t It p b. parts. now rewrite IH, It.
Qed.

(* ** The abstraction of a typed term is typed over G, and pure *)
Lemma atom_typed Gamma r G (listed : atoms Gamma r G) a i : find r a = Some i ->
  { A & (ok_tm Gamma a A * covered_ty r A * (lookup G i = Some (abs_ty r A)))%type }.
Proof.
  revert i. induction listed as [|q H b B rest IH atom new typed ty cov]; intros i; cbn [find]; [discriminate|].
  pose proof (atoms_len _ _ _ rest) as size. pose proof (proj1 (abs_more q b)) as more. destruct (find q a) as [j|] eqn:here.
  - intros [= <-]. destruct (IH j eq_refl) as [A [[typed' cA] at_j]]. exists A. repeat split; [exact typed'|now apply covered_more|].
    rewrite (more A cA). now apply lookup_wk.
  - destruct (eqb b a) eqn:same; [|discriminate]. intros [= <-]. apply eqb_spec in same. subst b.
    exists B. repeat split; [exact typed|now apply covered_more|]. cbn [lookup]. now rewrite size, Nat.eqb_refl, more.
Qed.
Lemma name_typed Gamma r G a A : atoms Gamma r G -> ok_tm Gamma a A -> found r a -> ok_tm G (name_of r a) (abs_ty r A).
Proof.
  intros listed d. unfold found, name_of. destruct (find r a) as [i|] eqn:here; [|easy]. intros _.
  destruct (atom_typed Gamma r G listed a i here) as [B [[typed _] at_i]]. rewrite <- (ok_unique K T Gamma a B A typed d). now constructor.
Qed.
Fixpoint abs_tm_typed Gamma r G (listed : atoms Gamma r G) t A (d : ok_tm Gamma t A) {struct d} : covered_tm r t -> ok_tm G (abs_tm r t) (abs_ty r A)
with abs_sub_typed Gamma r G (listed : atoms Gamma r G) s D (d : ok_sub Gamma s D) {struct d} : pure_ctx D = true -> ctx_in D = true ->
  covered_sub r s -> ok_sub G (abs_sub r s) D.
Proof.
  - destruct d as [Gamma i A at_i|Gamma D A t u s p1 p2 p3 p4 wd ty ds|Gamma k ix q s row all ds]; cbn [covered_tm abs_tm]; intros cov.
    + exact (name_typed Gamma r G (var i) A listed (ok_var K T _ _ _ at_i) cov).
    + rewrite (proj1 (abs_subst r s) (arr A t u) p3) by (rewrite (proj2 (sub_scope K T _ _ _ ds)); exact (ty_scope K T _ _ ty)).
      constructor; auto. apply (abs_sub_typed Gamma); auto. exact (ctx_scope K T D wd).
    + exact (name_typed Gamma r G _ _ listed (ok_former K T _ _ _ _ _ row all ds) cov).
  - destruct d as [Gamma|Gamma s D t A ds dt]; cbn [pure_ctx ctx_in covered_sub abs_sub]; intros pD closed cov; [constructor|].
    parts. destruct cov as [cs ct]. constructor; [now apply (abs_sub_typed Gamma)|].
    rewrite <- (proj1 (abs_subst r s)); [now apply (abs_tm_typed Gamma)|assumption|now rewrite (proj2 (sub_scope K T _ _ _ ds))].
Qed.
Lemma abs_ty_typed Gamma r G A : atoms Gamma r G -> ok_ty Gamma A -> covered_ty r A -> ok_ty G (abs_ty r A).
Proof.
  intros listed. induction A as [|B IH t u [|g]|]; cbn [covered_ty]; try contradiction; [constructor|]. intros d (cb & ct & cu).
  inversion d; subst. cbn [abs_ty]. constructor; auto; [now destruct B as [|? ? ? []|]|now apply (abs_tm_typed Gamma)..].
Qed.
Lemma abs_pure r : (forall A, covered_ty r A -> pure_ty (abs_ty r A) = true) /\ (forall t, covered_tm r t -> pure_tm (abs_tm r t) = true) /\
  (forall s, covered_sub r s -> pure_sub (abs_sub r s) = true).
Proof.
  apply syntax_ind; cbn [covered_ty covered_tm covered_sub abs_ty abs_tm abs_sub pure_ty pure_tm pure_sub]; try easy.
  - intros A IA t It u Iu [|g]; [|easy]. cbn [covered_ty abs_ty pure_ty]. intros (ca & ct & cu). now rewrite IA, It, Iu.
  - intros i. unfold found, name_of. now destruct (find r (var i)).
  - intros k ix s _. unfold found, name_of. now destruct (find r (former k ix s)).
  - intros s Is t It (cs & ct). now rewrite Is, It.
Qed.
Theorem computad_ok Gamma r G : atoms Gamma r G -> ok_ctx G * (pure_ctx G = true).
Proof.
  intros listed. induction listed as [|r G a A listed [IH pG] atom new typed ty cov]; [split; [constructor|reflexivity]|].
  split; [constructor; [exact IH|now apply (abs_ty_typed Gamma)]|]. cbn [pure_ctx]. rewrite pG. now apply abs_pure.
Qed.
Theorem atoms_ok Gamma r G : atoms Gamma r G -> ok_sub Gamma r G.
Proof.
  intros listed. induction listed as [|r G a A listed IH atom new typed ty cov]; constructor; [exact IH|]. now rewrite (proj1 (put_back r)).
Qed.

(* ** The list of atoms exists, and is finite

   By recursion on σ : P → Γ. The type of an entry of σ is a pure type of P after the
   entries before it. So the atoms in this type are listed already, and only the atoms
   in the entry itself are new. The same holds for the arguments of a coherence. No
   bound on dimensions is needed. *)
Inductive longer : Sub K -> Sub K -> Prop :=
| longer_refl r : longer r r
| longer_next r r' a : longer r r' -> longer r (sub_extend r' a).
Lemma longer_trans r r' r'' : longer r r' -> longer r' r'' -> longer r r''.
Proof. intros one two. induction two; auto using longer. Qed.
Lemma longer_covers r r' : longer r r' -> (forall t, covered_tm r t -> covered_tm r' t) /\ (forall s, covered_sub r s -> covered_sub r' s).
Proof. induction 1 as [r|r r' a more [It Is]]; [tauto|]. destruct (covered_more r' a) as (_ & ct & cs). split; auto. Qed.
(* A pure expression has no other atoms after s than those of s *)
Lemma covered_subst r s : covered_sub r s ->
  (forall A, pure_ty A = true -> ty_in (sub_len s) A = true -> covered_ty r (subst_ty A s)) /\
  (forall t, pure_tm t = true -> tm_in (sub_len s) t = true -> covered_tm r (subst_tm t s)) /\
  (forall q, pure_sub q = true -> sub_in (sub_len s) q = true -> covered_sub r (compose q s)).
Proof.
  intros cov. apply syntax_ind; cbn [pure_ty pure_tm pure_sub ty_in tm_in sub_in subst_ty subst_tm compose covered_ty covered_tm covered_sub]; try easy.
  - intros A IA t It u Iu [|g]; [|easy]. intros p q. parts. auto.
  - intros i _ below. apply Nat.ltb_lt in below. induction s as [|s IH t]; cbn [sub_len sub_lookup] in *; [lia|].
    destruct cov as [cs ct]. destruct (Nat.eqb_spec i (sub_len s)); [exact ct|apply IH; [exact cs|lia]].
  - intros q IH t It p b. parts. auto.
Qed.
Section Finite.
Context (Gamma : Ctx K) (wf : ok_ctx Gamma).
(* A list that extends r and covers *)
Definition extends r (covers : Sub K -> Prop) := { r' & { G' & (atoms Gamma r' G' * longer r r' * covers r')%type } }.
Lemma list_atom a A r G : atomic a -> ok_tm Gamma a A -> atoms Gamma r G -> covered_ty r A -> extends r (fun r => found r a).
Proof.
  intros atom typed listed cov. destruct (find r a) as [i|] eqn:here.
  - exists r, G. repeat split; [exact listed|constructor|]. unfold found. now rewrite here.
  - exists (sub_extend r a), (extend G (abs_ty r A)). repeat split; [|now do 2 constructor|].
    + constructor; auto. exact (typed_type K T Gamma a A wf typed).
    + unfold found. cbn [find]. now rewrite here, (proj2 (eqb_spec a a) eq_refl).
Qed.
Fixpoint list_tm t A (d : ok_tm Gamma t A) r G (listed : atoms Gamma r G) {struct t} : covered_ty r A -> extends r (fun r => covered_tm r t)
with list_sub s D (d : ok_sub Gamma s D) r G (listed : atoms Gamma r G) {struct s} : pure_ctx D = true -> ctx_in D = true -> extends r (fun r => covered_sub r s).
Proof.
  - destruct t as [i|D B s|k ix s]; intros cov.
    + exact (list_atom (var i) A r G I d listed cov).
    + assert (parts : (ok_ctx D * (pure_ctx D = true) * ok_sub Gamma s D)%type) by (inversion d; subst; auto).
      destruct parts as [[wd pD] ds]. exact (list_sub s D ds r G listed pD (ctx_scope K T D wd)).
    + exact (list_atom (former k ix s) A r G I d listed cov).
  - destruct s as [|s t]; intros pD closed.
    + exists r, G. repeat split; [exact listed|constructor].
    + assert (parts : { E & { B & ((D = extend E B) * ok_sub Gamma s E * ok_tm Gamma t (subst_ty B s))%type } })
        by (inversion d; subst; eexists _, _; repeat split; eassumption).
      destruct parts as [E [B [[-> ds] dt]]]. cbn [pure_ctx ctx_in] in pD, closed. parts.
      destruct (list_sub s E ds r G listed) as [r1 [G1 [[ok1 more1] cov1]]]; auto.
      assert (known : covered_ty r1 (subst_ty B s))
        by (apply (covered_subst r1 s cov1); [assumption|now rewrite (proj2 (sub_scope K T _ _ _ ds))]).
      destruct (list_tm t _ dt r1 G1 ok1 known) as [r2 [G2 [[ok2 more2] cov2]]].
      exists r2, G2. repeat split; [exact ok2|exact (longer_trans _ _ _ more1 more2)|now apply (longer_covers r1)|exact cov2].
Qed.
Theorem list_exists s P : pure_ctx P = true -> ctx_in P = true -> ok_sub Gamma s P -> { r & { G & (atoms Gamma r G * covered_sub r s)%type } }.
Proof.
  intros pP closed ds. destruct (list_sub s P ds sub_empty empty (no_atom Gamma) pP closed) as [r [G [[ok _] cov]]]. now exists r, G.
Qed.
End Finite.

(* ** The lemma *)
Lemma pure_subst s : pure_sub s = true -> (forall A : Ty K, pure_ty A = true -> pure_ty (subst_ty A s) = true) /\
  (forall t, pure_tm t = true -> pure_tm (subst_tm t s) = true) /\ (forall q, pure_sub q = true -> pure_sub (compose q s) = true).
Proof.
  intros ps. apply syntax_ind; cbn [pure_ty pure_tm pure_sub subst_ty subst_tm compose]; try easy;
    try (intros A IA t It u Iu [|g]; cbn [pure_ty subst_ty]; [|easy]; intros; parts; rewrite ?andb_true_iff; auto; fail); try (intros; parts; rewrite ?andb_true_iff; auto; fail).
  intros i _. induction s as [|s IH t]; cbn [sub_lookup pure_sub] in *; [reflexivity|]. parts. destruct (Nat.eqb i (sub_len s)); auto.
Qed.
Section Statement.
Context (same_value : Ctx K -> Tm K -> Tm K -> Prop).
Hypothesis value_subst : forall P G s t u, pure_sub s = true -> ok_sub G s P -> same_value P t u -> same_value G (subst_tm t s) (subst_tm u s).
(* k : l → l is joined to the identity of l *)
Definition contracted G A l k : Type := { m & ok_tm G m (eqv (arr A l l) k (snd (one (A, l)))) }.
Hypothesis joined : forall G A l k, ok_ctx G -> pure_ctx G = true -> ok_tm G k (arr A l l) -> pure_ty A = true -> pure_tm l = true -> pure_tm k = true ->
  same_value G k (snd (one (A, l))) -> contracted G A l k.

(* κ : l → l′ is a pure cell over P with the value of an identity, such as a composite of
   whiskered coherences between equal words, and σ is a substitution with l[σ] = l′[σ]. *)
Theorem collapse P A l l' k : ok_ctx P -> pure_ctx P = true -> ok_tm P k (arr A l l') ->
  pure_ty A = true -> pure_tm l = true -> pure_tm l' = true -> pure_tm k = true -> same_value P k (snd (one (A, l))) ->
  forall Gamma s, ok_ctx Gamma -> ok_sub Gamma s P -> subst_tm l s = subst_tm l' s -> contracted Gamma (subst_ty A s) (subst_tm l s) (subst_tm k s).
Proof.
  intros okP pP dk pA pl pl' pk trivial Gamma s wf ds meet. pose proof (ctx_scope K T P okP) as closed.
  destruct (list_exists Gamma wf s P pP closed ds) as [r [G [listed cov]]].
  destruct (computad_ok Gamma r G listed) as [okG pG]. pose proof (atoms_ok Gamma r G listed) as dr.
  pose proof (abs_sub_typed Gamma r G listed s P ds pP closed cov) as ds0. pose proof (proj2 (proj2 (abs_pure r)) s cov) as ps0.
  pose proof (proj2 (proj2 (put_back r)) s cov) as back.
  pose proof (proj2 (sub_scope K T _ _ _ ds)) as size. pose proof (proj2 (sub_scope K T _ _ _ ds0)) as size0.
  pose proof (typed_type K T P k _ okP dk) as ty. pose proof (ty_scope K T _ _ ty) as sc. cbn [ty_in] in sc. parts.
  pose proof (tm_scope K T _ _ _ dk) as sk. destruct (abs_subst r s) as (_ & at_tm & _). rewrite size in at_tm.
  set (s0 := abs_sub r s) in *.
  assert (meet0 : subst_tm l s0 = subst_tm l' s0) by (rewrite <- !at_tm by assumption; now rewrite meet).
  pose proof (tm_subst K T P G s0 ds0 closed k _ dk) as dk0. cbn [subst_ty] in dk0. rewrite <- meet0 in dk0.
  destruct (pure_subst s0 ps0) as (on_ty & on_tm & _).
  pose proof (value_subst P G s0 _ _ ps0 ds0 trivial) as value0. rewrite one_subst in value0.
  destruct (joined G _ _ _ okG pG dk0 (on_ty A pA) (on_tm l pl) (on_tm k pk) value0) as [m dm].
  exists (subst_tm m r). pose proof (tm_subst K T G Gamma r dr (ctx_scope K T G okG) m _ dm) as moved.
  cbn [subst_ty] in moved. rewrite one_subst, (proj1 assoc), !(proj1 (proj2 assoc)), back in moved by now rewrite size0. exact moved.
Qed.
End Statement.
End Collapse.
