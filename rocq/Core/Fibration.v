(* Fibration types (notes/kernel-without-marks-rules.md §3; spec ch. 9 §9.2),
   port part N12, the generic half.

   A fibration type Q(σ) is a record of clauses about its subject. It is a
   declared type: tformer (fib_ty k) ix σ. Its elements are compared only
   through their projections, so there is no ≡ over it (§3.1). The clauses
   come from a parameter [fib_spec], one entry for each kind of the fixed list
   (Cocart, Cart, Dist, DistPres, CC). The concrete clauses need the marked
   cotensor, the comma and the fibred homs, which are limit formers (port part
   N8). They are filled in when those exist. Everything here is generic in
   them:

   - the type rows, and the projections as term rows (§3.3: projections do
     not compute);
   - (fib), the introduction by certificate (§3.2), with the guard on cell
     clauses too;
   - the clause of (ind) for an entry that carries a fibration structure (§3.1,
     "(ind) at these types"; P2 with C2 of
     notes/reviews/kernel-without-marks-repairs-check-2026-12-23.md).

   Clauses. A spec gives the arity Δ of the subject, a list of plain clauses
   C_0, …, C_{m-1} (C_i a type over Δ, c_0, …, c_{i-1}), and ∀-clauses
   "for every δ : Π_i, D_i", each over Δ, c_0, …, c_{m-1}, Π_i. ∀-clauses
   come last, and no clause mentions them. This is the shape of all five
   (§3.1).

   Certificates. The index of fib_j(𝒞; σ) is 𝒞 itself, a list of templates.
   A term cannot contain its own index, so no fib_i(𝒞; –) can occur in a
   recipe term: "free of 𝒞" holds by construction. A literal fib_i(𝒞′; τ) in a
   recipe has 𝒞′ a strict subterm of 𝒞, which passed its own check: an
   earlier stage, as §3.2 allows. The only way a recipe
   refers to an instance of 𝒞 is a member entry "fib_i(𝒞; τ), then m", checked
   with a fresh variable x : Q_i[τ] in place of the instance. The guard is that
   nothing but a member mentions x, and inside a member x occurs only as the
   base of (ind) moves along ≡-cells that do not mention x.

   Open (not enforced here): §3.1 "In contexts" asks that a context entry of a
   fibration type be about a variable declared before it. That is a condition
   on context formation (Core/Typing.v, ok_extend), which does not have it
   yet. Without it the kernel is not unsound, but Theorem 5.1 of
   kernel-without-marks-rules.md would not commute with substitution.
   Typed lemmas so far: fib_type_ok and proj_ok (Core/FibrationTyped.v); the
   rows for projA, cert and ind_entry are checked on examples only. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells.
Import ListNotations.

Inductive fib_kind := cocart | cart | dist | distpres | cc | test_kind (n : nat).
Definition fib_kind_eqb a b := match a, b with
  | cocart, cocart | cart, cart | dist, dist | distpres, distpres | cc, cc => true
  | test_kind n, test_kind m => Nat.eqb n m
  | _, _ => false end.
Lemma fib_kind_eqb_sound a b : fib_kind_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; auto. intros e. now apply Nat.eqb_eq in e as ->. Qed.

(* fib_ty k: the type. proj k i: the i-th plain clause. projA k i: the i-th
   ∀-clause. cert j: the j-th template of a certificate. ind_entry: (ind) at
   an entry with a fibration structure. *)
Inductive fib_name := fib_ty (k : fib_kind) | proj (k : fib_kind) (i : nat) | projA (k : fib_kind) (i : nat)
  | cert (j : nat) | ind_entry.
Definition fib_name_eqb a b := match a, b with
  | fib_ty k, fib_ty l => fib_kind_eqb k l
  | proj k i, proj l j | projA k i, projA l j => fib_kind_eqb k l && Nat.eqb i j
  | cert i, cert j => Nat.eqb i j
  | ind_entry, ind_entry => true
  | _, _ => false end.
Lemma fib_name_eqb_sound a b : fib_name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate; auto; rewrite ?andb_true_iff;
    intros e; repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat match goal with
    | h : fib_kind_eqb _ _ = true |- _ => apply fib_kind_eqb_sound in h
    | h : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in h end; congruence.
Qed.

Record fib_spec (K : Type) := {
  f_arity : Ctx K;
  f_plain : list (Ty K);
  f_forall : list (list (Ty K) * Ty K) }.
Arguments f_arity {K}. Arguments f_plain {K}. Arguments f_forall {K}.

Section Fibration.
Context {K : Type} (fib : fib_name -> K) (cell : cell_name -> K).
Context (unfib : K -> option fib_name).
Context (spec : fib_kind -> Data K -> option (fib_spec K)).
Context (eq_name : K -> K -> bool).

Fixpoint app (G : Ctx K) (As : list (Ty K)) : Ctx K := match As with [] => G | A :: As => app (extend G A) As end.
(* s, var n, var (n+1), …, var (n+k-1) *)
Fixpoint shift (s : Sub K) (n k : nat) : Sub K := match k with 0 => s | S k => sub_extend (shift s n k) (var (n + k)) end.
(* the types As, each read under s extended by the variables before it, placed from level n on *)
Fixpoint tys_under (s : Sub K) (n : nat) (As : list (Ty K)) : list (Ty K) := match As with
  | [] => []
  | A :: As => subst_ty A s :: tys_under (sub_extend s (var n)) (S n) As end.

Definition fib_type (k : fib_kind) (ix : Data K) (s : Sub K) : Ty K := tformer (fib (fib_ty k)) ix s.

(* The projections of e : Q at a subject over Δ with n := len Δ: π_0(e), …, π_{i-1}(e). *)
Fixpoint projs (k : fib_kind) (ix : Data K) (s : Sub K) (e : Tm K) (i : nat) : Sub K := match i with
  | 0 => s
  | S i => sub_extend (projs k ix s e i) (former (fib (proj k i)) ix (sub_extend s e)) end.

(* Variables of a term or a substitution, outside indices. *)
Fixpoint vars_tm (t : Tm K) : list nat := match t with
  | var i => [i] | coh _ _ s | former _ _ s => vars_sub s end
with vars_sub (s : Sub K) : list nat := match s with sub_empty => [] | sub_extend s t => vars_sub s ++ vars_tm t end.
Fixpoint vars_ty (A : Ty K) : list nat := match A with
  | star => [] | arr B t u | eqv B t u => vars_ty B ++ vars_tm t ++ vars_tm u | tformer _ _ s => vars_sub s end.
Definition avoids (xs : list nat) (ys : list nat) : bool := forallb (fun y => negb (existsb (Nat.eqb y) xs)) ys.

Definition is_ind (k : K) : bool := eq_name k (cell (ind_name false)).
(* A member over x: x itself, or ind(P; B; a; A; σ; d; b; c) with d a member and σ, b, c avoiding x *)
Fixpoint member (x : nat) (m : Tm K) : bool := match m with
  | var i => Nat.eqb i x
  | former k _ (sub_extend (sub_extend (sub_extend s d) b) c) =>
      is_ind k && avoids [x] (vars_sub s ++ vars_tm b ++ vars_tm c) && member x d
  | _ => false end.

(* --- Type rows and projections ---
   A row's own arity and result are always checked (Core/Typing.v, given).
   The clause telescope is not a premise: a clause may be a fibration type of
   the same kind (the hom clause of Cocart), so checking the telescope inside
   the type's own row would never end. That the telescope of each spec is
   well formed is a property of the table, like the side conditions, and is
   proved once per spec. *)
Definition fib_type_row (k : fib_kind) (ix : Data K) : option (type_row K) :=
  match spec k ix with
  | Some f => Some {| type_premises := []; type_arity := f_arity f |}
  | None => None end.

Definition proj_row (k : fib_kind) (ix : Data K) (i : nat) : option (row K) :=
  match spec k ix with
  | Some f => let n := len (f_arity f) in
      match nth_error (f_plain f) i with
      | Some C => Some {| premises := [];
          arity := extend (f_arity f) (fib_type k ix (ids n));
          result := subst_ty C (projs k ix (ids n) (var n) i) |}
      | None => None end
  | None => None end.

(* π^∀_i(e, δ): the arity is Δ, e, Π_i read with the plain clauses replaced by the projections of e *)
Definition projA_row (k : fib_kind) (ix : Data K) (i : nat) : option (row K) :=
  match spec k ix with
  | Some f => let n := len (f_arity f) in let m := length (f_plain f) in
      match nth_error (f_forall f) i with
      | Some (Ps, D) =>
          let s := projs k ix (ids n) (var n) m in
          Some {| premises := [];
            arity := app (extend (f_arity f) (fib_type k ix (ids n))) (tys_under s (S n) Ps);
            result := subst_ty D (shift s (S n) (length Ps)) |}
      | None => None end
  | None => None end.

(* --- Certificates --- *)
Inductive entry := plain_entry (t : Tm K) | member_entry (i : nat) (tau : Sub K) (m : Tm K).
Record template := { t_ctx : Ctx K; t_kind : fib_kind; t_ix : Data K; t_subj : Sub K; t_entries : list entry }.

(* Encoding in the index: a template is d_ctx Θ [] (d_ty Q entries); an entry is
   d_tm t (plain) or d_ctx empty [(i, inv)] (d_sub τ (d_tm m)) (a member). The
   number of entries is the number of clauses of Q's spec. *)
Fixpoint encode_entries (es : list entry) (rest : Data K) : Data K := match es with
  | [] => rest
  | plain_entry t :: es => d_tm t (encode_entries es rest)
  | member_entry i tau m :: es => d_ctx empty [(i, inv)] (d_sub tau (d_tm m (encode_entries es rest))) end.
Fixpoint encode (ts : list template) : Data K := match ts with
  | [] => d_nil
  | T :: ts => d_ctx (t_ctx T) [] (d_ty (fib_type (t_kind T) (t_ix T) (t_subj T)) (encode_entries (t_entries T) (encode ts))) end.

Fixpoint decode_entries (count : nat) (x : Data K) : option (list entry * Data K) := match count with
  | 0 => Some ([], x)
  | S count => match x with
      | d_tm t x => match decode_entries count x with Some (es, r) => Some (plain_entry t :: es, r) | None => None end
      | d_ctx empty [(i, inv)] (d_sub tau (d_tm m x)) =>
          match decode_entries count x with Some (es, r) => Some (member_entry i tau m :: es, r) | None => None end
      | _ => None end end.
Definition count (k : fib_kind) (ix : Data K) : option nat :=
  match spec k ix with Some f => Some (length (f_plain f) + length (f_forall f)) | None => None end.
Fixpoint decode (fuel : nat) (x : Data K) : option (list template) := match fuel, x with
  | _, d_nil => Some []
  | S fuel, d_ctx P [] (d_ty (tformer h ix s) x) =>
      match unfib h with
      | Some (fib_ty k) => match count k ix with
          | Some c => match decode_entries c x with
              | Some (es, x) => match decode fuel x with
                  | Some ts => Some ({| t_ctx := P; t_kind := k; t_ix := ix; t_subj := s; t_entries := es |} :: ts)
                  | None => None end
              | None => None end
          | None => None end
      | _ => None end
  | _, _ => None end.
Fixpoint data_size (x : Data K) : nat := match x with
  | d_nil => 1 | d_ctx _ _ x | d_ty _ x | d_tm _ x | d_sub _ x => S (data_size x) end.

(* The checks of one template, given all of them (for the types of members).
   [ctx] is the current context, [xs] the levels of member variables so far,
   [s] the substitution of the plain clauses so far. *)
Definition entry_premises (ts : list template) (ctx : Ctx K) (xs : list nat) (C : Ty K) (e : entry)
  : option (list (premise K) * Ctx K * list nat * Tm K) :=
  match e with
  | plain_entry t => if avoids xs (vars_tm t) then Some ([is_tm ctx t C], ctx, xs, t) else None
  | member_entry i tau m => match nth_error ts i with
      | Some U => let x := len ctx in
          if avoids xs (vars_sub tau) && avoids xs (vars_tm m) && member x m then
            let ctx' := extend ctx (fib_type (t_kind U) (t_ix U) (compose (t_subj U) tau)) in
            Some ([is_sub ctx tau (t_ctx U); is_tm ctx' m C], ctx', x :: xs, m)
          else None
      | None => None end end.

Fixpoint plain_premises (ts : list template) (ctx : Ctx K) (xs : list nat) (s : Sub K) (Cs : list (Ty K)) (es : list entry)
  : option (list (premise K) * Ctx K * list nat * Sub K * list entry) :=
  match Cs, es with
  | [], es => Some ([], ctx, xs, s, es)
  | C :: Cs, e :: es => match entry_premises ts ctx xs (subst_ty C s) e with
      | Some (hs, ctx, xs, t) => match plain_premises ts ctx xs (sub_extend s t) Cs es with
          | Some (hs', ctx', xs', s', es') => Some (hs ++ hs', ctx', xs', s', es') | None => None end
      | None => None end
  | _, _ => None end.

Fixpoint forall_premises (ts : list template) (ctx : Ctx K) (xs : list nat) (s : Sub K) (Ds : list (list (Ty K) * Ty K)) (es : list entry)
  : option (list (premise K)) :=
  match Ds, es with
  | [], [] => Some []
  | (Ps, D) :: Ds, e :: es =>
      let n := len ctx in
      let ctx' := app ctx (tys_under s n Ps) in
      match entry_premises ts ctx' xs (subst_ty D (shift s n (length Ps))) e with
      | Some (hs, _, _, _) => match forall_premises ts ctx xs s Ds es with
          | Some hs' => Some (is_ctx ctx' :: hs ++ hs') | None => None end
      | None => None end
  | _, _ => None end.

Definition template_premises (ts : list template) (T : template) : option (list (premise K)) :=
  match spec (t_kind T) (t_ix T) with
  | Some f =>
      let Q := fib_type (t_kind T) (t_ix T) (t_subj T) in
      match plain_premises ts (t_ctx T) [] (t_subj T) (f_plain f) (t_entries T) with
      | Some (hs, ctx, xs, s, es) => match forall_premises ts ctx xs s (f_forall f) es with
          | Some hs' => Some (is_ty (t_ctx T) Q :: hs ++ hs') | None => None end
      | None => None end
  | None => None end.

Fixpoint all_premises (ts : list template) (us : list template) : option (list (premise K)) := match us with
  | [] => Some []
  | U :: us => match template_premises ts U, all_premises ts us with
      | Some hs, Some hs' => Some (hs ++ hs') | _, _ => None end end.

(* fib_j(𝒞; σ) : Q_j[σ], for σ : Θ_j, if every template of 𝒞 checks *)
Definition cert_row (j : nat) (ix : Data K) : option (row K) :=
  match decode (data_size ix) ix with
  | Some ts => match nth_error ts j, all_premises ts ts with
      | Some T, Some hs => Some {| premises := hs; arity := t_ctx T;
          result := fib_type (t_kind T) (t_ix T) (t_subj T) |}
      | _, _ => None end
  | None => None end.

(* --- (ind) at an entry b : B that carries e : Q(b) ---
   Index: P, B, a, Q (a fibration type over P, b : B), ea : Q[a], A (over
   P, b, c, e). Arity: P, d : A[a, refl_a, ea], b₀ : B, c₀ : a ≡ b₀,
   e₀ : Q[b₀]. Result A[b₀, c₀, e₀]. The spec gives no computation cell for
   this clause, so none is encoded (conservative). *)
Definition ind_entry_ix P B a Q ea A : Data K := d_ctx P [] (d_ty B (d_tm a (d_ty Q (d_tm ea (d_ty A d_nil))))).
Definition entry_motive_ctx P B a Q : Ctx K := extend (motive_ctx P B a) Q.
Definition fib_head (Q : Ty K) : bool := match Q with
  | tformer h _ _ => match unfib h with Some (fib_ty _) => true | _ => false end
  | _ => false end.
Definition ind_entry_row (ix : Data K) : option (row K) := match ix with
  | d_ctx P [] (d_ty B (d_tm a (d_ty Q (d_tm ea (d_ty A d_nil))))) =>
      let p := len P in
      if is_star A || negb (of_cells B) || negb (fib_head Q) then None else
      let base := subst_ty A (sub_extend (sub_extend (sub_extend (ids p) a) (refl cell B a)) ea) in
      Some {| premises := [is_ty P B; is_tm P a B; is_ty (extend P B) Q;
                           is_tm P ea (subst_ty Q (sub_extend (ids p) a));
                           is_ty (entry_motive_ctx P B a Q) A];
              arity := extend (extend (extend (extend P base) B) (eqv B a (var (p + 1))))
                         (subst_ty Q (sub_extend (ids p) (var (p + 1))));
              result := subst_ty A (sub_extend (sub_extend (sub_extend (ids p) (var (p + 1))) (var (p + 2))) (var (p + 3))) |}
  | _ => None end.
Definition ind_entry_tm P B a Q ea A (s : Sub K) (d b c e : Tm K) : Tm K :=
  former (fib ind_entry) (ind_entry_ix P B a Q ea A) (sub_extend (sub_extend (sub_extend (sub_extend s d) b) c) e).

(* The rows of this family *)
Definition fib_term_rows (k : fib_name) (ix : Data K) : option (row K) := match k with
  | proj k i => proj_row k ix i
  | projA k i => projA_row k ix i
  | cert j => cert_row j ix
  | ind_entry => ind_entry_row ix
  | fib_ty _ => None end.
Definition fib_type_rows (k : fib_name) (ix : Data K) : option (type_row K) := match k with
  | fib_ty k => fib_type_row k ix
  | _ => None end.
End Fibration.
