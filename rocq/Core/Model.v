(* Models of a table, and soundness: every typed term has its type in every model.

   The kernel is an algebraic theory. Its types are ⋆, → and ≡, a context is a finite
   list of generators, and a former is a closed head applied to a substitution. So a
   model in sets is
   - a set V of cells of all dimensions, a set D of types, and the relation [has v A],
     "v is a cell of type A";
   - the types ⋆, t →_g u and t ≡ u as operations on them;
   - for each coherence and each head an operation, from the points of its arity to
     the cells of its result.
   For the intended model C (notes/kernel-soundness.md S.1), V has the objects of C, the
   functors, and the lax cells, and a point of a context is a diagram in C.

   A head's index is closed syntax, and what a head means may depend on what its index
   means: the first structure of Δ depends on the structures of Δ. So [head_] is given the
   index together with its reading ([sdata]). The reading [r_tm], [r_ctx], … is then
   defined by recursion on raw syntax, for all raw terms, typed or not.

   - `reading_subst`: reading commutes with substitution, literally. Nothing is asked of
     the model for this, since substitution never enters an index.
   - `sound`: if each coherence and each row has its type in the model ([is_model]),
     then every typed term has. In [is_model] a row may use that its premises hold in
     the model, and nothing about how they were derived.
   - `no_term`: so a closed type with no cell in some model has no term.

   What this file does not do. It builds no model: [is_model] is the whole content of
   soundness, one obligation for each rule. And it reads terms at points only. For (nat)
   that is not enough: its obligation needs that open terms are natural, so terms have to
   be read at diagrams of every shape (Theorem R, notes/theorem-r-proof.md). So this is the
   first case of the theorem that is wanted, and not that theorem.

   Not in _RocqProject. Work on it stopped on 2026-12-28. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst.
Import ListNotations.

Section Model.
Context {K : Type}.

(* Points: the last entry of the context is the head of the list. *)
Fixpoint at_level {V : Type} (d : V) (p : list V) (i : nat) : V :=
  match p with [] => d | v :: p => if Nat.eqb i (length p) then v else at_level d p i end.

(* The reading of an index *)
Inductive sdata {V D : Type} : Type :=
| s_nil
| s_ctx (points : list V -> Prop) (rest : sdata)
| s_ty (A : list V -> D) (rest : sdata)
| s_tm (t : list V -> V) (rest : sdata)
| s_sub (s : list V -> list V) (rest : sdata).
Arguments sdata : clear implicits.

Record structure := {
  V : Type;
  D : Type;
  star_ : D;
  arrg_ : D -> V -> V -> nat -> D;
  eqv_ : D -> V -> V -> D;
  has : V -> D -> Prop;
  default : V;                                   (* the value of a variable out of scope *)
  coh_ : Ctx K -> Ty K -> (list V -> Prop) -> (list V -> D) -> list V -> V;
  head_ : K -> Data K -> sdata V D -> list V -> V
}.

Section Reading.
Context (M : structure).
Local Abbreviation point := (list (V M)).
Fixpoint r_ty (A : Ty K) (p : point) : D M := match A with
  | star => star_ M
  | arrg B t u g => arrg_ M (r_ty B p) (r_tm t p) (r_tm u p) g
  | eqv B t u => eqv_ M (r_ty B p) (r_tm t p) (r_tm u p) end
with r_tm (t : Tm K) (p : point) : V M := match t with
  | var i => at_level (default M) p i
  | coh E A s => coh_ M E A (r_ctx E) (r_ty A) (r_sub s p)
  | former k ix s => head_ M k ix (r_data ix) (r_sub s p) end
with r_ctx (G : Ctx K) (p : point) : Prop := match G, p with
  | empty, [] => True
  | extend G A, v :: p => r_ctx G p /\ has M v (r_ty A p)
  | _, _ => False end
with r_sub (s : Sub K) (p : point) : point := match s with
  | sub_empty => []
  | sub_extend s t => r_tm t p :: r_sub s p end
with r_data (d : Data K) : sdata (V M) (D M) := match d with
  | d_nil => s_nil
  | d_ctx G _ d => s_ctx (r_ctx G) (r_data d)
  | d_ty A d => s_ty (r_ty A) (r_data d)
  | d_tm t d => s_tm (r_tm t) (r_data d)
  | d_sub s d => s_sub (r_sub s) (r_data d) end.

(* The ends of a type have the type below, at every level. *)
Fixpoint is_type_at (A : Ty K) (p : point) : Prop := match A with
  | star => True
  | arrg B t u _ | eqv B t u => is_type_at B p /\ has M (r_tm t p) (r_ty B p) /\ has M (r_tm u p) (r_ty B p) end.
Fixpoint is_ctx_at (G : Ctx K) : Prop := match G with
  | empty => True | extend G A => is_ctx_at G /\ forall p, r_ctx G p -> is_type_at A p end.
Definition holds (h : premise K) : Prop := match h with
  | is_ctx E => ctx_in E = true /\ is_ctx_at E
  | is_ty E A => (ctx_in E = true /\ is_ctx_at E) /\ ty_in (len E) A = true /\ forall p, r_ctx E p -> is_type_at A p
  | is_tm E t A => (ctx_in E = true /\ is_ctx_at E) /\ tm_in (len E) t = true /\ forall p, r_ctx E p -> has M (r_tm t p) (r_ty A p)
  (* that F is a context is not a premise of [is_sub] in Core/Typing.v; the rows ask for it on its own *)
  | is_sub E s F => (ctx_in E = true /\ is_ctx_at E) /\ (sub_in (len E) s = true /\ sub_len s = len F) /\
      (ctx_in F = true -> forall p, r_ctx E p -> r_ctx F (r_sub s p)) end.

Lemma r_sub_length s p : length (r_sub s p) = sub_len s.
Proof. induction s; cbn; auto. Qed.
Lemma point_length G p : r_ctx G p -> length p = len G.
Proof. revert p. induction G as [|G IH A]; intros [|v p]; cbn; try tauto. intros [h _]. f_equal. auto. Qed.

(* Reading commutes with substitution. *)
Lemma reading_subst :
  (forall A s p, ty_in (sub_len s) A = true -> r_ty (subst_ty A s) p = r_ty A (r_sub s p)) /\
  (forall t s p, tm_in (sub_len s) t = true -> r_tm (subst_tm t s) p = r_tm t (r_sub s p)) /\
  (forall r s p, sub_in (sub_len s) r = true -> r_sub (compose r s) p = r_sub r (r_sub s p)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose ty_in tm_in sub_in r_ty r_tm r_sub] in *; parts; try (f_equal; now auto).
  apply Nat.ltb_lt in H. revert H. induction s as [|s IH t]; cbn [sub_len sub_lookup r_sub at_level]; [lia|].
  intros below. rewrite r_sub_length. destruct (Nat.eqb_spec i (sub_len s)); [reflexivity|]. apply IH. lia.
Qed.
(* An entry that is not used can be dropped. *)
Lemma reading_unused :
  (forall A v p, ty_in (length p) A = true -> r_ty A (v :: p) = r_ty A p) /\
  (forall t v p, tm_in (length p) t = true -> r_tm t (v :: p) = r_tm t p) /\
  (forall r v p, sub_in (length p) r = true -> r_sub r (v :: p) = r_sub r p).
Proof.
  apply syntax_ind; intros; cbn [ty_in tm_in sub_in r_ty r_tm r_sub] in *; parts; try (f_equal; now auto).
  apply Nat.ltb_lt in H. cbn [at_level]. destruct (Nat.eqb_spec i (length p)); [lia|reflexivity].
Qed.
Lemma r_ids p : forall n, n <= length p -> r_sub (ids n) p = skipn (length p - n) p.
Proof.
  induction p as [|v p IH]; intros [|n] le; cbn [length] in *; try lia; [reflexivity|cbn [ids r_sub length]; symmetry; rewrite Nat.sub_0_r; exact (skipn_all (v :: p))|].
  destruct (Nat.eq_dec n (length p)) as [->|other].
  - cbn [ids r_sub r_tm at_level]. rewrite Nat.eqb_refl, Nat.sub_diag. cbn [skipn]. f_equal.
    rewrite (proj2 (proj2 reading_unused)) by now apply ids_in. rewrite IH by lia. now rewrite Nat.sub_diag.
  - rewrite (proj2 (proj2 reading_unused)) by (apply ids_in; lia). rewrite IH by lia. now replace (S (length p) - S n) with (S (length p - S n)) by lia.
Qed.
Lemma r_ids_all p : r_sub (ids (length p)) p = p.
Proof. now rewrite r_ids, Nat.sub_diag by lia. Qed.
Lemma var_sound G : ctx_in G = true -> forall i A p, lookup G i = Some A -> r_ctx G p -> has M (at_level (default M) p i) (r_ty A p).
Proof.
  induction G as [|G IH B]; intros closed i A p; [discriminate|]. destruct p as [|v p]; [contradiction|].
  cbn [ctx_in lookup r_ctx at_level] in *. apply andb_true_iff in closed as [closed b]. intros found [q hv].
  pose proof (point_length G p q) as l. rewrite l. destruct (Nat.eqb_spec i (len G)) as [->|other].
  - injection found as <-. rewrite (proj1 reading_unused) by now rewrite l. exact hv.
  - rewrite (proj1 reading_unused); [exact (IH closed i A p found q)|]. rewrite l.
    apply (proj1 (in_more i (len G) (Nat.lt_le_incl _ _ (lookup_below G i A found)))). exact (lookup_in G i A closed found).
Qed.

Context (T : table K).
(* One obligation for each rule *)
Record is_model : Prop := {
  coh_sound : forall E A t u, pasting K T E = true -> pure_ctx E = true -> pure_ty (arr A t u) = true ->
    coherence_case K T E A t u || operation_case K T E A t u = true ->
    holds (is_ty E (arr A t u)) ->
    forall p, r_ctx E p -> has M (coh_ M E (arr A t u) (r_ctx E) (r_ty (arr A t u)) p) (r_ty (arr A t u) p);
  row_sound : forall k ix r, term_rows K T k ix = Some r -> Forall holds (given r) ->
    forall p, r_ctx (arity r) p -> has M (head_ M k ix (r_data ix) p) (r_ty (result r) p)
}.

Section Sound.
Context (model : is_model).
Fixpoint sound_ctx G (d : ok_ctx K T G) {struct d} : is_ctx_at G
with sound_ty G A (d : ok_ty K T G A) (c : ctx_in G = true) p (q : r_ctx G p) {struct d} : is_type_at A p
with sound_tm G t A (d : ok_tm K T G t A) (c : ctx_in G = true) p (q : r_ctx G p) {struct d} : has M (r_tm t p) (r_ty A p)
with sound_sub G s E (d : ok_sub K T G s E) (c : ctx_in G = true) (e : ctx_in E = true) p (q : r_ctx G p) {struct d} : r_ctx E (r_sub s p)
with sound_premise h (d : ok_premise K T h) {struct d} : holds h
with sound_all hs (d : ok_all K T hs) {struct d} : Forall holds hs.
Proof.
  - destruct d as [|G A wf ty]; [exact I|]. split; [exact (sound_ctx _ wf)|]. exact (sound_ty _ _ ty (ctx_scope K T G wf)).
  - destruct d; [exact I|..]; (split; [eapply sound_ty|split; eapply sound_tm]); eassumption.
  - destruct d as [G i A found|G E A t u s p1 p2 p3 p4 wd ty args|G k ix r s found all args].
    + exact (var_sound G c i A p found q).
    + pose proof (proj2 (sub_scope K T _ _ _ args)) as length. pose proof (ctx_scope K T E wd) as ce.
      rewrite (proj1 reading_subst) by (rewrite length; exact (ty_scope K T _ _ ty)).
      apply (coh_sound model); auto; [|exact (sound_sub _ _ _ args c ce p q)].
      exact (conj (conj ce (sound_ctx _ wd)) (conj (ty_scope K T _ _ ty) (sound_ty _ _ ty ce))).
    + pose proof (proj2 (sub_scope K T _ _ _ args)) as length. destruct (row_scope K T r all) as [wd ty]. pose proof (ctx_scope K T _ wd) as ce.
      rewrite (proj1 reading_subst) by (rewrite length; exact (ty_scope K T _ _ ty)).
      exact (row_sound model k ix r found (sound_all _ all) _ (sound_sub _ _ _ args c ce p q)).
  - destruct d as [|G s E t A pre last]; [exact I|]. cbn [ctx_in] in e. apply andb_true_iff in e as [e a].
    split; [exact (sound_sub _ _ _ pre c e p q)|].
    rewrite <- (proj1 reading_subst); [exact (sound_tm _ _ _ last c p q)|]. now rewrite (proj2 (sub_scope K T _ _ _ pre)).
  - destruct d as [E wf|E A wf ty|E t A wf tm|E s F wf sub]; pose proof (ctx_scope K T _ wf) as c.
    + exact (conj c (sound_ctx _ wf)).
    + exact (conj (conj c (sound_ctx _ wf)) (conj (ty_scope K T _ _ ty) (sound_ty _ _ ty c))).
    + exact (conj (conj c (sound_ctx _ wf)) (conj (tm_scope K T _ _ _ tm) (sound_tm _ _ _ tm c))).
    + exact (conj (conj c (sound_ctx _ wf)) (conj (sub_scope K T _ _ _ sub) (sound_sub _ _ _ sub c))).
  - destruct d as [|h hs one rest]; constructor; [exact (sound_premise _ one)|exact (sound_all _ rest)].
Qed.
(* A closed term has its type, at the empty point. *)
Theorem sound t A (d : ok_tm K T empty t A) : has M (r_tm t []) (r_ty A []).
Proof. exact (sound_tm empty t A d eq_refl [] I). Qed.
Corollary no_term A : (forall v, ~ has M v (r_ty A [])) -> forall t, ok_tm K T empty t A -> False.
Proof. intros none t d. exact (none _ (sound t A d)). Qed.
End Sound.
End Reading.
End Model.
