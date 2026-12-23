From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Pure Core.Maps.
Import ListNotations.

(* Cones over a diagram context Θ (spec 05 §5.4), computed on closed contexts
   and checked where they are used (notes/rocq-kernel-design.md §5).

   cone_ctx fs Θ is Cone(Θ; c): Θ, then the apex c : ⋆ at level len Θ, then
   one variable p_t per entry t of Θ, at level len Θ + 1 + t, with Mikhail's
   formula (spec §5.4.1)
     p_x : c → x                                       (dim x = 0)
     p_t : P(τt) → p_{σt} ∗_{m−1} ( … (p_{σᵐt} ∗₀ t))  (dim t = m ≥ 1).
   The composites are iterated whiskers, one coherence each (whisker below).
   Boundaries may be composite (spec §5.4.2): P(coh_{Q,B}[γ]) is the filler
   Π(Q, B) substituted along Cone(γ). The fillers are data from the index
   (fillers), so no search enters the kernel. The table of fillers has exactly
   the heads that occur (exact_keys below), so none is missing where a rule
   uses it.

   No typing theorem is claimed here. No head of Core uses a cone yet.
   One that does has to have the cone in an is_ctx premise, so that the kernel
   checks every cone it uses. That every cone over a well-formed Θ passes is the
   completeness statement, which is open in general (ledger S86).

   Moved from Kernel/Cones.v, with the same definitions. The diagram has to be
   pure ([pure_ctx], variables and coherences at → types), and so do the fillers;
   a head that uses a cone checks this. Entries at ≡, and labels, are not here. *)

Section Cones.
Context {K : Type}.

(* The disk of dimension n, and the type of its top cell *)
Fixpoint disk_ty (n : nat) : Ty K := match n with 0 => star | S m => arr (disk_ty m) (var (m + m)) (var (S (m + m))) end.
Fixpoint disk (n : nat) : Ctx K := match n with 0 => extend empty star | S m => extend (extend (disk m) (disk_ty m)) (disk_ty (S m)) end.

(* The k-th iterated source/target of a type tower, read off the type. *)
(* disk_sub T x : the substitution into disk (dim T) for x : T *)
Fixpoint disk_sub (T : Ty K) (x : Tm K) : Sub K :=
  match T with
  | star => sub_extend sub_empty x
  | arr T' s t | eqv T' s t => sub_extend (sub_extend (disk_sub T' s) t) x
  | tformer _ _ _ => sub_extend sub_empty x
  end.

(* The source of x at dimension j, for x of type T with dim T = m > j. *)
Fixpoint src_at (j : nat) (T : Ty K) (x : Tm K) : Tm K :=
  match T with
  | star | eqv _ _ _ | tformer _ _ _ => x
  | arr T' s _ => if Nat.eqb (dim T') j then s else src_at j T' s
  end.
Fixpoint tgt_at (j : nat) (T : Ty K) (x : Tm K) : Tm K :=
  match T with
  | star | eqv _ _ _ | tformer _ _ _ => x
  | arr T' s t => if Nat.eqb (dim T') j then t else tgt_at j T' s
  end.
Fixpoint ty_at (j : nat) (T : Ty K) : Ty K :=
  match T with
  | star | eqv _ _ _ | tformer _ _ _ => star
  | arr T' _ _ => if Nat.eqb (dim T') j then T' else ty_at j T'
  end.

(* Wh k e : the whisker context of a (k+1)-cell a followed by an
   (k+1+e)-cell X along dimension k.  It is disk (k+1) then e+1 pse steps
   from the dangling k-target of a.  Returns the context, its top
   variable (X) and X's type. *)
Fixpoint wh_ctx (k e : nat) : Ctx K * nat * Ty K :=
  match e with
  | 0 =>
      let G := disk (S k) in
      let A := disk_ty k in
      (extend (extend G A) (arr A (var (S (k + k))) (var (len G))), S (len G),
       arr A (var (S (k + k))) (var (len G)))
  | S e' =>
      match wh_ctx k e' with
      | (G, x, A) =>
          (extend (extend G A) (arr A (var x) (var (len G))), S (len G), arr A (var x) (var (len G)))
      end
  end.

(* Substituting the top variable x of a prefix by t, identity elsewhere. *)
Fixpoint replace_top (n x : nat) (t : Tm K) : Sub K :=
  match n with
  | 0 => sub_empty
  | S n' => sub_extend (replace_top n' x t) (if Nat.eqb n' x then t else var n')
  end.

(* The type of the whisker composite over wh_ctx k e, and the composite. *)
Fixpoint wh_ty (k e : nat) : Ty K :=
  match e with
  | 0 => arr (disk_ty k) (var (k + k)) (var (S (S (S (k + k)))))
  | S e' =>
      match wh_ctx k e', wh_ctx k e with
      | (G', x', _), (G, _, _) =>
          let c := coh G' (wh_ty k e') (ids (len G')) in
          arr (wh_ty k e') c (subst_tm c (replace_top (len G') x' (var (len G'))))
      end
  end.


(* The substitution into wh_ctx k e for a and X. *)
Fixpoint wh_pairs (k e : nat) (TX : Ty K) (X : Tm K) (acc : Sub K) : Sub K :=
  match e with
  | 0 => sub_extend (sub_extend acc (tgt_at k TX X))
           (if Nat.eqb (S k) (dim TX) then X else src_at (S k) TX X)
  | S e' =>
      let acc' := wh_pairs k e' TX X acc in
      let j := S (k + e') in
      sub_extend (sub_extend acc' (tgt_at j TX X))
        (if Nat.eqb (S j) (dim TX) then X else src_at (S j) TX X)
  end.

Definition wh_ctx_of k e := match wh_ctx k e with (G, _, _) => G end.

Definition whisker (k e : nat) (Ta : Ty K) (a : Tm K) (TX : Ty K) (X : Tm K) : Tm K :=
  coh (wh_ctx_of k e) (wh_ty k e) (wh_pairs k e TX X (disk_sub Ta a)).

Definition ty_of (G : Ctx K) (t : Tm K) : Ty K :=
  match t with
  | var i => match lookup G i with Some A => A | None => star end
  | coh _ A s => subst_ty A s
  | _ => star
  end.

(* Fillers Π(Q, B) for the coherences in Θ's boundaries: a term over
   Cone(Q; c) of type P(τ c₀) → T_{c₀}, for c₀ = coh Q B [id] (spec §5.4.2).
   They are data, checked by the kernel where the cone is used. *)
Definition fillers := list (Ctx K * Ty K * Tm K).

(* The coherence heads that occur in a type, a term, a context or a
   substitution. A head's own Q and B are not entered: they are read when the
   head's entry is. *)
Definition key := (Ctx K * Ty K)%type.
Fixpoint heads_tm (t : Tm K) : list key :=
  match t with coh Q B γ => (Q, B) :: heads_sub γ | _ => [] end
with heads_sub (s : Sub K) : list key :=
  match s with sub_empty => [] | sub_extend s t => heads_sub s ++ heads_tm t end.
Fixpoint heads_ty (A : Ty K) : list key :=
  match A with star | tformer _ _ _ => [] | arr B s t | eqv B s t => heads_ty B ++ heads_tm s ++ heads_tm t end.
Fixpoint heads_ctx (G : Ctx K) : list key :=
  match G with empty => [] | extend G A => heads_ctx G ++ heads_ty A end.

(* Clauses 3 and 4 of (FIL). The type of the entry at (Q, B) is the cone's type
   at coh Q B [id], so the heads in it are those of Q and B. The keys of the
   table are exactly the heads of Θ and of the keys themselves, each once. The
   heads in B have smaller dimension than coh Q B, so no key is there only on
   its own account. A context Q is a pasting context with levels for variables,
   so equality of keys does not depend on names. *)
Definition key_eqb (eqbK : K -> K -> bool) (a b : key) : bool :=
  eqb_ctx K eqbK (fst a) (fst b) && eqb_ty K eqbK (snd a) (snd b).
Definition needed_keys (Θ : Ctx K) (fs : fillers) : list key :=
  heads_ctx Θ ++ flat_map (fun '(Q, B, _) => heads_ctx Q ++ heads_ty B) fs.
Fixpoint distinct_keys (eqbK : K -> K -> bool) (ks : list key) : bool :=
  match ks with [] => true | k :: rest => negb (existsb (key_eqb eqbK k) rest) && distinct_keys eqbK rest end.
Definition exact_keys (eqbK : K -> K -> bool) (Θ : Ctx K) (fs : fillers) : bool :=
  let keys := map fst fs in
  let needed := needed_keys Θ fs in
  distinct_keys eqbK keys &&
  forallb (fun k => existsb (key_eqb eqbK k) keys) needed &&
  forallb (fun k => existsb (key_eqb eqbK k) needed) keys.

Section Lift.
Context (eqbK : K -> K -> bool) (fs : fillers) (n : nat).

Fixpoint find_filler (Q : Ctx K) (B : Ty K) (l : fillers) : option (Tm K) :=
  match l with
  | [] => None
  | (Q', B', Π) :: rest =>
      if eqb_ctx K eqbK Q Q' && eqb_ty K eqbK B B' then Some Π else find_filler Q B rest
  end.

(* P on terms of Θ, over Cone(Θ; c) with c at level n. *)
Fixpoint lift (t : Tm K) : Tm K :=
  match t with
  | var x => var (S (n + x))
  | coh Q B γ =>
      match find_filler Q B fs with
      | Some Π => subst_tm Π (cone_sub (len Q) γ (sub_extend γ (var n)))
      | None => var n          (* no filler: junk; the has_ctx premise of the head that uses the cone decides *)
      end
  | _ => var n
  end
(* Cone(γ) : Cone(Q; c) → Cone(Θ; c), q ↦ γ q, c ↦ c, p_q ↦ P(γ q). *)
with cone_sub (q : nat) (γ : Sub K) (acc : Sub K) : Sub K :=
  match γ with
  | sub_empty => acc
  | sub_extend γ' t => sub_extend (cone_sub q γ' acc) (lift t)
  end.
End Lift.
Section ConeOf.
Context (eqbK : K -> K -> bool) (fs : fillers).

(* The right side of p_t, over the cone context C built so far, for the
   m-cell t of type T, with c at level n. *)
Fixpoint rhs (C : Ctx K) (n : nat) (T : Ty K) (t : Tm K) (m j : nat) (R : Tm K) : Tm K :=
  match j with
  | 0 => R
  | S j' =>
      let a := lift eqbK fs n (src_at (m - j) T t) in
      let R' := whisker (m - j) j' (ty_of C a) a (ty_of C R) R in
      rhs C n T t m j' R'
  end.

Definition p_ty (C : Ctx K) (n i : nat) (T : Ty K) : Ty K :=
  match T with
  | star | eqv _ _ _ | tformer _ _ _ => arr star (var n) (var i)
  | arr A s u =>
      let pu := lift eqbK fs n u in
      arr (ty_of C pu) pu (rhs C n T (var i) (dim T) (dim T) (var i))
  end.

Fixpoint ctx_list (G : Ctx K) : list (Ty K) :=
  match G with empty => [] | extend G' A => ctx_list G' ++ [A] end.

Definition cone_ctx (Θ : Ctx K) : Ctx K :=
  let n := len Θ in
  let base := extend Θ star in
  fst (fold_left (fun '(C, i) T => (extend C (p_ty C n i T), S i)) (ctx_list Θ) (base, 0)).

(* The table of fillers (premise (FIL) of spec §5.4.2). The entry at the
   coherence head (Q, B) is a term over Cone(Q; c) of type P(τc₀) → T_{c₀},
   for c₀ = coh Q B [id]: that is filler_ty. *)
Definition filler_ty (Q : Ctx K) (B : Ty K) : Ty K :=
  let n := len Q in
  let C := cone_ctx Q in
  let c0 := coh Q B (ids n) in
  match B with
  | star | eqv _ _ _ | tformer _ _ _ => star
  | arr _ _ u =>
      let pu := lift eqbK fs n u in
      arr (ty_of C pu) pu (rhs C n B c0 (dim B) (dim B) c0)
  end.

(* Precomposition of a cone with a map (spec 09 §9.3, π_σ ∘ Λc). Over
   PC(Θ) := Cone(Θ; c), c′ : ⋆, f : c′ → c, the generic precomposite is a
   cone with apex c′: q_x := f ∗₀ p_x at objects, and at an entry t of
   dimension ≥ 1 a term q_t : Q(τt) → RHS_t(q), which is (f ∗₀ p_t) with
   boundary corrections. Those corrections are coherences over the join,
   found by relative coherence (spec §5.4.2), so the q_t of positive
   dimension are data from the index, in the order of Θ's entries. A head
   that precomposes checks, as a premise, that precomp_sub is a substitution
   from PC(Θ) into Cone(Θ; c); a precomposite at a cone (θ′, W, c) and a
   map g : W′ → W is then precomp_sub substituted along (θ′, W, c, W′, g). *)
Definition precomp_ctx (Θ : Ctx K) : Ctx K :=
  let C := cone_ctx Θ in
  extend (extend C star) (arr star (var (len C)) (var (len Θ))).

Fixpoint precomp_terms (C : Ctx K) (n f : nat) (Ts : list (Ty K)) (i : nat) (qs : list (Tm K))
  : list (Tm K) :=
  match Ts with
  | [] => []
  | T :: rest =>
      match T with
      | star =>
          let p := var (S (n + i)) in
          whisker 0 0 (ty_of C (var f)) (var f) (ty_of C p) p
            :: precomp_terms C n f rest (S i) qs
      | _ => match qs with
             | q :: qs' => q :: precomp_terms C n f rest (S i) qs'
             | [] => var f :: precomp_terms C n f rest (S i) []
             end
      end
  end.

Definition precomp_sub (Θ : Ctx K) (qs : list (Tm K)) : Sub K :=
  let C := precomp_ctx Θ in
  let n := len Θ in
  let ts := precomp_terms C n (S (S (n + n))) (ctx_list Θ) 0 qs in
  fold_left (@sub_extend K) ts (sub_extend (ids n) (var (S (n + n)))).

End ConeOf.
End Cones.

(* Unfolding definitions, and every map that keeps coherences, fixes pure data.
   So a row computed from pure data does not see definitions. *)
Lemma straight_deep {K} (m : @table_map K K) (kept : forall n, reverse m n = false) (to_coh : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s) :
  (forall A, deep_ty A = true -> map_ty m A = A) /\ (forall t, deep_tm t = true -> map_tm m t = t) /\
  (forall G, deep_ctx G = true -> map_ctx m G = G) /\ (forall s, deep_sub s = true -> map_sub m s = s) /\ (forall d : Data K, True).
Proof.
  apply syntax_data_ind; intros; cbn [deep_ty deep_tm deep_ctx deep_sub] in *; try discriminate; try exact I; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; simpl; rewrite ?kept, ?to_coh; simpl;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => rewrite (H h); clear H end; reflexivity.
Qed.
