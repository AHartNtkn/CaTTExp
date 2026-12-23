(* Typing rules of the kernel without marks (notes/kernel-without-marks.md
   §1.1 as adopted from notes/ind-without-marks.md §§3.1–3.2), with the
   conditions of PR 2566 that concern single rules:
     P7   (refl) at every type;
     P9   the motive of (ind) is a cell type, not ⋆;
     P10  the base a and its type B are scoped in Θ, before b and c;
     P11  a coherence's context and type mention only variables and
          coherences, at ⋆ and → types. This follows the revised §1.1 ("no
          exception in (coh)"), which drops P11's exception for |κ|;
     P12  the inverse data l, r of (path) are ≡-cells.
   The fibration motive (P2) and the labels (P1, P3, P4) are signature-level
   and stay out.

   Two points are easy to swap, since they were checked by reading only:
     - eqv_coh: whether (coh) also concludes ≡-types, in the coherence case.
       The adopted basis has eqv_coh = false.
     - the coercion |c| is defined by (ind), as in the adopted basis
       (bar below). The first version had it as a primitive.

   The side conditions of CaTT on free variables are parameters
   (coh_case, op_case), so that globular CaTT and the kernel's Gray side
   condition can both be plugged in. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Equiv.Syntax.
Import ListNotations.

(* Variables and coherences only, at ⋆ and → types (P11). *)
Fixpoint pure_tm (t : Tm) : bool :=
  match t with
  | var _ => true
  | coh _ _ s => pure_sub s
  | _ => false
  end
with pure_sub (s : Sub) : bool :=
  match s with sub_empty => true | sub_extend s t => pure_sub s && pure_tm t end.
Fixpoint pure_ty (A : Ty) : bool :=
  match A with
  | star => true
  | arr B t u => pure_ty B && (pure_tm t && pure_tm u)
  | eqv _ _ _ => false
  end.

Fixpoint pure_ctx (G : Ctx) : bool :=
  match G with empty => true | extend G A => pure_ctx G && pure_ty A end.

(* A cell type whose cells may be composed: ⋆ or →, not ≡. *)
Definition arrow_base (A : Ty) : bool :=
  match A with eqv _ _ _ => false | _ => true end.
Definition is_star (A : Ty) : bool := match A with star => true | _ => false end.

(* The generic sphere of a cell type: S(A) with its generic type G(A), and
   the substitution σ_A : S(A) → Γ that reads A's boundary. It is used at ⋆
   and → only (the rules guard every use by arrow_base). At an ≡-type it
   returns the sphere of the → type with the same ends. *)
Fixpoint sphere (A : Ty) : Ctx * Ty * Sub :=
  match A with
  | star => (empty, star, sub_empty)
  | arr B t u | eqv B t u =>
      let '(Sp, G, s) := sphere B in
      let n := len Sp in
      (extend (extend Sp G) G, arr G (var n) (var (S n)), sub_extend (sub_extend s t) u)
  end.

(* Composition x → y → z and the unit at x, over A, as coherences. *)
Definition comp_ctx (A : Ty) : Ctx * Ty :=
  let '(Sp, G, _) := sphere A in
  let n := len Sp in
  (extend (extend (extend (extend (extend Sp G) G) (arr G (var n) (var (S n)))) G)
          (arr G (var (S n)) (var (S (S (S n))))),
   arr G (var n) (var (S (S (S n))))).
Definition comp (A : Ty) (x y z p q : Tm) : Tm :=
  let '(_, _, s) := sphere A in
  let '(D, T) := comp_ctx A in
  coh D T (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend s x) y) p) z) q).
Definition unit_ctx (A : Ty) : Ctx * Ty :=
  let '(Sp, G, _) := sphere A in
  let n := len Sp in
  (extend Sp G, arr G (var n) (var n)).
Definition unit (A : Ty) (x : Tm) : Tm :=
  let '(_, _, s) := sphere A in
  let '(D, T) := unit_ctx A in
  coh D T (sub_extend s x).

(* The motive context Θ, b : B, c : a ≡_B b. With levels, B is unchanged
   in Θ, b : B. *)
Definition motive_ctx (T : Ctx) (B : Ty) (a : Tm) : Ctx :=
  extend (extend T B) (eqv B a (var (len T))).

(* |c| := ind(a → b; 1_a; b, c), for c : a ≡_A b. The motive lives in the
   disk Θ = S(A), x : G(A), at b : G(A), c : x ≡ b. *)
Definition bar (A : Ty) (a b c : Tm) : Tm :=
  let '(Sp, G, s) := sphere A in
  let n := len Sp in
  ind (extend Sp G) G (var n) (arr G (var n) (var (S n))) (sub_extend s a) (unit A a) b c.

Section Rules.
Variable eqv_coh : bool.
Variable coh_case op_case : Ctx -> Ty -> Tm -> Tm -> bool.
Variable pasting : Ctx -> bool.

(* The type of the coherence rule: → in either case, ≡ in the coherence
   case if eqv_coh. *)
Definition coh_type (D : Ctx) (A : Ty) : bool :=
  match A with
  | arr B t u => pure_ty A && (coh_case D B t u || op_case D B t u)
  | eqv B t u => eqv_coh && (pure_ty B && (pure_tm t && pure_tm u)) && coh_case D B t u
  | star => false
  end.

(* A witness that a coherence is invertible: it is in the coherence case. *)
Definition coh_witness (t : Tm) : bool :=
  match t with
  | coh D (arr B u v) _ => coh_case D B u v
  | _ => false
  end.

Inductive wf_ctx : Ctx -> Prop :=
| wf_empty : wf_ctx empty
| wf_extend G A : wf_ctx G -> wf_ty G A -> wf_ctx (extend G A)
with wf_ty : Ctx -> Ty -> Prop :=
| wf_star G : wf_ty G star
| wf_arr G A t u : arrow_base A = true -> wf_ty G A -> has_ty G t A -> has_ty G u A -> wf_ty G (arr A t u)
| wf_eqv G A t u : wf_ty G A -> has_ty G t A -> has_ty G u A -> wf_ty G (eqv A t u)
with has_ty : Ctx -> Tm -> Ty -> Prop :=
| ty_var G i A : lookup G i = Some A -> has_ty G (var i) A
| ty_coh G D A s :
    pasting D = true -> pure_ctx D = true -> wf_ctx D -> wf_ty D A -> coh_type D A = true ->
    wf_sub G s D -> has_ty G (coh D A s) (subst_ty A s)
| ty_refl G t A : has_ty G t A -> has_ty G (refl t) (eqv A t t)
| ty_ind G T B a A s d b c :
    wf_ctx T -> wf_ty T B -> has_ty T a B -> wf_ty (motive_ctx T B a) A -> is_star A = false ->
    wf_sub G s T ->
    has_ty G d (subst_ty A (sub_extend (sub_extend s (subst_tm a s)) (refl (subst_tm a s)))) ->
    has_ty G b (subst_ty B s) -> has_ty G c (eqv (subst_ty B s) (subst_tm a s) b) ->
    has_ty G (ind T B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c))
| ty_ind_comp G T B a A s d :
    wf_ctx T -> wf_ty T B -> has_ty T a B -> wf_ty (motive_ctx T B a) A -> is_star A = false ->
    wf_sub G s T ->
    has_ty G d (subst_ty A (sub_extend (sub_extend s (subst_tm a s)) (refl (subst_tm a s)))) ->
    has_ty G (ind_comp T B a A s d)
      (eqv (subst_ty A (sub_extend (sub_extend s (subst_tm a s)) (refl (subst_tm a s))))
           (ind T B a A s d (subst_tm a s) (refl (subst_tm a s))) d)
| ty_path G t A a b w : has_ty G t (arr A a b) -> wit_ok G t A a b w ->
    has_ty G (path t w) (eqv A a b)
| ty_path_co G t A a b w : has_ty G t (arr A a b) -> wit_ok G t A a b w ->
    has_ty G (path_co t w) (eqv (arr A a b) (bar A a b (path t w)) t)
with wit_ok : Ctx -> Tm -> Ty -> Tm -> Tm -> Wit -> Prop :=
| wit_data G t A a b s s' l r :
    has_ty G s (arr A b a) -> has_ty G s' (arr A b a) ->
    has_ty G l (eqv (arr A b b) (comp A b a b s t) (unit A b)) ->
    has_ty G r (eqv (arr A a a) (comp A a b a t s') (unit A a)) ->
    wit_ok G t A a b (wdata s s' l r)
| wit_coh G t A a b : coh_witness t = true -> wit_ok G t A a b wcoh
with wf_sub : Ctx -> Sub -> Ctx -> Prop :=
| wf_sub_empty G : wf_sub G sub_empty empty
| wf_sub_extend G s D t A : wf_sub G s D -> has_ty G t (subst_ty A s) ->
    wf_sub G (sub_extend s t) (extend D A).

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
with wf_ty_mut := Induction for wf_ty Sort Prop
with has_ty_mut := Induction for has_ty Sort Prop
with wit_ok_mut := Induction for wit_ok Sort Prop
with wf_sub_mut := Induction for wf_sub Sort Prop.
Combined Scheme typing_ind from wf_ctx_mut, wf_ty_mut, has_ty_mut, wit_ok_mut, wf_sub_mut.

(* The checker. Every term carries enough to infer its type. *)
Definition ck (o : option Ty) (A : Ty) : bool :=
  match o with Some A' => eqb_ty A' A | None => false end.
Fixpoint check_ctx (G : Ctx) : bool :=
  match G with empty => true | extend G A => check_ctx G && check_ty G A end
with check_ty (G : Ctx) (A : Ty) {struct A} : bool :=
  match A with
  | star => true
  | arr B t u => arrow_base B && check_ty G B && (ck (infer G t) B && ck (infer G u) B)
  | eqv B t u => check_ty G B && ck (infer G t) B && ck (infer G u) B
  end
with infer (G : Ctx) (t : Tm) {struct t} : option Ty :=
  match t with
  | var i => lookup G i
  | coh D A s =>
      if pasting D && pure_ctx D && check_ctx D && check_ty D A && coh_type D A && check_sub G s D
      then Some (subst_ty A s) else None
  | refl u => match infer G u with Some A => Some (eqv A u u) | None => None end
  | ind T B a A s d b c =>
      let a' := subst_tm a s in
      if check_ctx T && check_ty T B && ck (infer T a) B && check_ty (motive_ctx T B a) A && negb (is_star A)
         && check_sub G s T
         && ck (infer G d) (subst_ty A (sub_extend (sub_extend s a') (refl a')))
         && ck (infer G b) (subst_ty B s) && ck (infer G c) (eqv (subst_ty B s) a' b)
      then Some (subst_ty A (sub_extend (sub_extend s b) c)) else None
  | ind_comp T B a A s d =>
      let a' := subst_tm a s in
      let Aa := subst_ty A (sub_extend (sub_extend s a') (refl a')) in
      if check_ctx T && check_ty T B && ck (infer T a) B && check_ty (motive_ctx T B a) A && negb (is_star A)
         && check_sub G s T && ck (infer G d) Aa
      then Some (eqv Aa (ind T B a A s d a' (refl a')) d) else None
  | path u w =>
      match infer G u with
      | Some (arr A a b) => if check_wit G u A a b w then Some (eqv A a b) else None
      | _ => None
      end
  | path_co u w =>
      match infer G u with
      | Some (arr A a b) =>
          if check_wit G u A a b w then Some (eqv (arr A a b) (bar A a b (path u w)) u) else None
      | _ => None
      end
  end
with check_wit (G : Ctx) (t : Tm) (A : Ty) (a b : Tm) (w : Wit) {struct w} : bool :=
  match w with
  | wdata s s' l r =>
      ck (infer G s) (arr A b a) && ck (infer G s') (arr A b a)
      && ck (infer G l) (eqv (arr A b b) (comp A b a b s t) (unit A b))
      && ck (infer G r) (eqv (arr A a a) (comp A a b a t s') (unit A a))
  | wcoh => coh_witness t
  end
with check_sub (G : Ctx) (s : Sub) (D : Ctx) {struct s} : bool :=
  match s, D with
  | sub_empty, empty => true
  | sub_extend s t, extend D A => check_sub G s D && ck (infer G t) (subst_ty A s)
  | _, _ => false
  end.

Definition check_tm G t A := ck (infer G t) A.

Ltac booleans :=
  repeat match goal with
  | [ h : _ && _ = true |- _ ] => apply andb_true_iff in h as [? ?]
  | [ h : negb _ = true |- _ ] => apply negb_true_iff in h
  end.

Lemma ck_some o A : ck o A = true -> o = Some A.
Proof. destruct o as [A'|]; cbn; [intros e; now rewrite (proj1 eqb_sound _ _ e)|discriminate]. Qed.

Lemma check_sound :
  (forall A G, check_ty G A = true -> wf_ty G A) /\
  (forall t G A, infer G t = Some A -> has_ty G t A) /\
  (forall w G t A a b, check_wit G t A a b w = true -> wit_ok G t A a b w) /\
  (forall D, check_ctx D = true -> wf_ctx D) /\
  (forall s G D, check_sub G s D = true -> wf_sub G s D).
Proof.
  apply syntax_ind; cbn [check_ty infer check_wit check_ctx check_sub]; intros;
    repeat match goal with
    | [ h : (if ?c then _ else _) = _ |- _ ] => destruct c eqn:?; [|discriminate]
    | [ h : match ?D with empty => _ | extend _ _ => _ end = true |- _ ] => destruct D; try discriminate
    | [ h : match infer ?G ?t with _ => _ end = Some _ |- _ ] =>
        destruct (infer G t) as [[| |]|] eqn:?; try discriminate
    | [ h : Some _ = Some _ |- _ ] => injection h as <-
    | [ h : _ && _ = true |- _ ] => apply andb_true_iff in h as [? ?]
    | [ h : negb _ = true |- _ ] => apply negb_true_iff in h
    | [ h : ck _ _ = true |- _ ] => apply ck_some in h
    end; econstructor; eauto.
Qed.

(* has_ty presupposes a well-formed context, as usual: the variable rule
   does not check it. A derivation in the full sense is [derivable]. *)
Definition derivable G t A := wf_ctx G /\ has_ty G t A.
Theorem check_derivable G t A : check_ctx G = true -> check_tm G t A = true -> derivable G t A.
Proof. intros c e. split; [now apply check_sound|]. apply ck_some in e. now apply check_sound. Qed.

Theorem check_ok G t A : check_tm G t A = true -> has_ty G t A.
Proof. intros e. apply ck_some in e. now apply check_sound. Qed.
Theorem check_ctx_ok G : check_ctx G = true -> wf_ctx G.
Proof. apply check_sound. Qed.
End Rules.
