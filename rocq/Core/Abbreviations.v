(* What a judgment about terms with names means after the names are written out. This is
   a statement about expansion. It is not how the kernel treats definitions.

   In the kernel a definition is opaque (Core/Definitions.v, spec/kernel-summary.md §10):
   its type is checked once, no rule sees its body, and a new body of the same type leaves
   every use valid. That is what lets a large definition be checked once and then used by
   name. Here every judgment is about the expanded terms, so its cost grows with the
   expansion, and a new body can break a use.

   The statements hold for every table, with nothing asked of its rows, of the names or of
   the bodies. Some terms are accepted here that opaque definitions refuse: a name may occur
   inside a coherence, and may stand for a variable (AbbreviationsExamples.v). That every
   term accepted with opaque definitions is accepted here is not proved.

   That opaque definitions add no power is [registry_conservative] in Core/Registry.v: a
   term accepted with them is accepted with every definition unfolded. It needs that the
   rows do not see definitions ([natural]). It unfolds with [unfold], which sends a head
   without a row to a closed junk term; [expand] below keeps such a head. That the two
   agree on accepted terms is not proved. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Maps Core.Definitions.
Import ListNotations.

Section Expand.
Context {K : Type} (defs : @definitions K).
(* The name n of an entry is written [former n d_nil s]. Anything else with that head stands for no term. *)
Definition written (k : K) (ix : Data K) (d : definition) : option (nat * Tm K) := match ix with d_nil => Some (len (def_arity d), def_body d) | _ => None end.
Fixpoint expand_ty (A : Ty K) : Ty K := match A with
  | star => star | arr B t u => arr (expand_ty B) (expand t) (expand u) | eqv B t u => eqv (expand_ty B) (expand t) (expand u)
  | tformer k ix s => tformer k (expand_data ix) (expand_sub s) end
with expand (t : Tm K) : Tm K := match t with
  | var i => var i | coh D A s => coh (expand_ctx D) (expand_ty A) (expand_sub s)
  | former k ix s => match defs k with Some d => put_tm (written k ix d) (expand_sub s) | None => former k (expand_data ix) (expand_sub s) end end
with expand_ctx (G : Ctx K) : Ctx K := match G with empty => empty | extend G A => extend (expand_ctx G) (expand_ty A) end
with expand_sub (s : Sub K) : Sub K := match s with sub_empty => sub_empty | sub_extend s t => sub_extend (expand_sub s) (expand t) end
with expand_data (d : Data K) : Data K := match d with
  | d_nil => d_nil | d_ctx G ms d => d_ctx (expand_ctx G) ms (expand_data d) | d_ty A d => d_ty (expand_ty A) (expand_data d)
  | d_tm t d => d_tm (expand t) (expand_data d) | d_sub s d => d_sub (expand_sub s) (expand_data d) end.

Lemma expand_len G : len (expand_ctx G) = len G. Proof. induction G; cbn; auto. Qed.
Lemma expand_sub_len s : sub_len (expand_sub s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma expand_at s i : expand (sub_lookup s i) = sub_lookup (expand_sub s) i.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. rewrite expand_sub_len. now destruct (Nat.eqb i (sub_len s)). Qed.
Lemma expand_lookup G i A : lookup G i = Some A -> lookup (expand_ctx G) i = Some (expand_ty A).
Proof. induction G as [|G IH B]; cbn; [discriminate|]. rewrite expand_len. destruct (Nat.eqb i (len G)); [now intros [= <-]|exact IH]. Qed.
Lemma expand_subst : (forall A s, expand_ty (subst_ty A s) = subst_ty (expand_ty A) (expand_sub s)) /\ (forall t s, expand (subst_tm t s) = subst_tm (expand t) (expand_sub s)) /\
  (forall r s, expand_sub (compose r s) = compose (expand_sub r) (expand_sub s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose expand_ty expand expand_sub]; try congruence; [apply expand_at|].
  destruct (defs k); [now rewrite put_tm_subst, H|]. cbn [subst_tm]. now rewrite H.
Qed.

(* No name of a definition occurs. *)
Definition no_name (k : K) : bool := match defs k with Some _ => false | None => true end.
Fixpoint free_ty (A : Ty K) : bool := match A with
  | star => true | arr B t u | eqv B t u => free_ty B && (free_tm t && free_tm u) | tformer _ ix s => free_data ix && free_sub s end
with free_tm (t : Tm K) : bool := match t with
  | var _ => true | coh D A s => free_ctx D && (free_ty A && free_sub s) | former k ix s => no_name k && (free_data ix && free_sub s) end
with free_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => free_ctx G && free_ty A end
with free_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => free_sub s && free_tm t end
with free_data (d : Data K) : bool := match d with
  | d_nil => true | d_ctx G _ d => free_ctx G && free_data d | d_ty A d => free_ty A && free_data d
  | d_tm t d => free_tm t && free_data d | d_sub s d => free_sub s && free_data d end.
Lemma expand_free : (forall A, free_ty A = true -> expand_ty A = A) /\ (forall t, free_tm t = true -> expand t = t) /\ (forall G, free_ctx G = true -> expand_ctx G = G) /\
  (forall s, free_sub s = true -> expand_sub s = s) /\ (forall d, free_data d = true -> expand_data d = d).
Proof.
  apply syntax_data_ind; intros; cbn [free_ty free_tm free_ctx free_sub free_data expand_ty expand expand_ctx expand_sub expand_data] in *; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try reflexivity;
    try (match goal with H : no_name ?k = true |- _ => unfold no_name in H; destruct (defs k); [discriminate|] end);
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => rewrite (H h); clear H end; reflexivity.
Qed.

Section Judgment.
Context (T : table K).
Definition abbr_ctx G : Type := ok_ctx K T (expand_ctx G).
Definition abbr_ty G A : Type := ok_ty K T (expand_ctx G) (expand_ty A).
Definition abbr_tm G t A : Type := ok_tm K T (expand_ctx G) (expand t) (expand_ty A).
Definition abbr_sub G s D : Type := ok_sub K T (expand_ctx G) (expand_sub s) (expand_ctx D).

(* Terms without names are typed as before: definitions add nothing. *)
Theorem abbr_free G t A : free_ctx G = true -> free_tm t = true -> free_ty A = true -> abbr_tm G t A = ok_tm K T G t A.
Proof. intros g h a. destruct expand_free as (ty & tm & cx & _). unfold abbr_tm. now rewrite (cx G g), (tm t h), (ty A a). Qed.
(* The rule for a name *)
Theorem abbr_defined G k d s : defs k = Some d -> ok_ctx K T (def_arity d) -> ok_tm K T (def_arity d) (def_body d) (def_result d) ->
  ok_sub K T (expand_ctx G) (expand_sub s) (def_arity d) -> ok_tm K T (expand_ctx G) (expand (former k d_nil s)) (subst_ty (def_result d) (expand_sub s)).
Proof.
  intros here wd typed args. cbn [expand]. rewrite here. cbn [written put_tm]. rewrite (proj2 (sub_scope K T _ _ _ args)), Nat.eqb_refl, (tm_scope K T _ _ _ typed). cbn [andb].
  exact (tm_subst K T _ _ _ args (ctx_scope K T _ wd) _ _ typed).
Qed.
(* Substitution *)
Theorem abbr_subst G D s t A : abbr_ctx G -> abbr_sub D s G -> abbr_tm G t A -> abbr_tm D (subst_tm t s) (subst_ty A s).
Proof.
  unfold abbr_ctx, abbr_sub, abbr_tm. intros wG ds d. destruct expand_subst as (ty & tm & _). rewrite tm, ty.
  exact (tm_subst K T _ _ _ ds (ctx_scope K T _ wG) _ _ d).
Qed.
(* A term has one type, up to writing out the names. *)
Theorem abbr_unique G t A B : abbr_tm G t A -> abbr_tm G t B -> expand_ty A = expand_ty B.
Proof. apply ok_unique. Qed.
End Judgment.
End Expand.

(* A list of definitions, latest first. Each body, arity and type may use the names of the
   entries before it, and is stored written out. *)
Section Library.
Context {K : Type} (T : table K).
Local Notation same := (same_name K T).
Definition written_out (defs : @definitions K) (d : definition) : definition :=
  {| def_arity := expand_ctx defs (def_arity d); def_result := expand_ty defs (def_result d); def_body := expand defs (def_body d) |}.
Fixpoint library (es : list (K * @definition K)) : @definitions K := match es with
  | [] => fun _ => None | (n, d) :: es => fun k => if same k n then Some (written_out (library es) d) else library es k end.
Definition typed_definition (d : definition) : Type := ok_ctx K T (def_arity d) * ok_tm K T (def_arity d) (def_body d) (def_result d).
Fixpoint library_checks fuel (es : list (K * definition)) : bool := match es with
  | [] => true | (n, d) :: es => let e := written_out (library es) d in
      library_checks fuel es && checks K T fuel (def_arity e) (def_body e) (def_result e) end.
Theorem library_ok fuel es : library_checks fuel es = true -> forall k d, library es k = Some d -> typed_definition d.
Proof.
  induction es as [|[n e] es IH]; [discriminate|]. cbn [library_checks library]. cbn zeta. intros all k d here.
  apply andb_true_iff in all as [a b]. destruct (same k n); [|exact (IH a k d here)].
  injection here as <-. exact (checks_sound K T _ _ _ _ b).
Qed.
(* So a name of a checked list is a term over its arity. *)
Corollary library_term fuel es k d G s : library_checks fuel es = true -> library es k = Some d -> ok_sub K T (expand_ctx (library es) G) (expand_sub (library es) s) (def_arity d) ->
  ok_tm K T (expand_ctx (library es) G) (expand (library es) (former k d_nil s)) (subst_ty (def_result d) (expand_sub (library es) s)).
Proof. intros all here args. destruct (library_ok _ _ all k d here) as [wd typed]. now apply (abbr_defined _ T G k d s here wd typed). Qed.
End Library.
