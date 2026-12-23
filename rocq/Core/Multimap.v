(* Chapter 8's multimaps and (SLOT-coh) for unlabelled planar contexts, as
   rows of a table of the kernel without marks (port part N9, first step;
   from Kernel/Multimap.v and Kernel/SlotCoh.v).

   A multimap (S₁ … Sₙ ▸ Z) is a term of type ⟪S₁ … Sₙ⟫ → Z, so no second
   judgment is needed (notes/rocq-kernel-design.md, "Chapter 8").
   - [mm_list n] is the list former ⟪S₁ … S_{n+2}⟫. A list of one object is
     that object, so a singleton list is never formed. [mm_nil] is the empty
     list ⟪⟫, so a nullary multimap ( ▸ Z) is a term of type ⟪⟫ → Z. The list
     objects are an encoding of the multimap judgment: they occur as sources
     of multimap types only.
   - [mm_psub a b c] is planar substitution at a slot: from f : ⟪L₁, X, L₂⟫ → Z
     and g : ⟪Φ⟫ → X, with |L₁| = a, |Φ| = b + 1 and |L₂| = c, it gives
     ⟪L₁, Φ, L₂⟫ → Z. It is a head and not a judgmental operation (spec ch. 8,
     §8.1).
   - [slot_coh] is (SLOT-coh) over a planar context with object entries and
     node entries only, at a cell type s ⇒ t between two multimaps
     (dimension 2). Its side condition decides equality in the free planar
     multicategory on the context: a face denotes a planar tree, written as
     its preorder list of tokens. Both faces must use every node, and every
     object must occur in a node's type or in the type.

   Not here yet, and refused by the rows (sound): labelled cell variables of
   the planar context (the `inv` clause, which needs the entries of Inv),
   directed cells on the spine, dimensions above 2, (SLOT-coh) heads inside
   faces, gaps and |c| at a gap, mix(P|Q) = Inv(□_t). Multimap types as
   the motive of induction are not in Core/ContractInduction.v either. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped.
Import ListNotations.

Inductive mm_name := mm_list (n : nat) | mm_nil | mm_psub (a b c : nat) | slot_coh.
Definition mm_eqb x y := match x, y with
  | mm_list n, mm_list m => Nat.eqb n m
  | mm_nil, mm_nil => true
  | mm_psub a b c, mm_psub a' b' c' => Nat.eqb a a' && (Nat.eqb b b' && Nat.eqb c c')
  | slot_coh, slot_coh => true
  | _, _ => false end.
Lemma mm_eqb_sound x y : mm_eqb x y = true -> x = y.
Proof.
  destruct x, y; cbn [mm_eqb]; try discriminate; rewrite ?andb_true_iff, ?Nat.eqb_eq;
    [intros ->| |intros (-> & -> & ->)|]; reflexivity.
Qed.
Lemma mm_eqb_refl x : mm_eqb x x = true.
Proof. destruct x; cbn [mm_eqb]; now rewrite ?Nat.eqb_refl. Qed.

Section Multimap.
Context {K : Type} (mm : mm_name -> K) (view : K -> option mm_name).

Fixpoint stars (n : nat) : Ctx K := match n with 0 => empty | S m => extend (stars m) star end.
Lemma stars_len n : len (stars n) = n.
Proof. induction n; cbn [stars len]; congruence. Qed.
Lemma lookup_stars n i : i < n -> lookup (stars n) i = Some star.
Proof.
  induction n as [|n IH]; intros below; [lia|]. cbn [stars lookup]. rewrite stars_len.
  destruct (Nat.eqb_spec i n); [reflexivity|]. apply IH. lia.
Qed.

(* The arguments of a list, read from the right *)
Fixpoint sub_rev (rvs : list nat) : Sub K := match rvs with [] => sub_empty | v :: r => sub_extend (sub_rev r) (var v) end.
Definition sub_of vs := sub_rev (rev vs).

(* ⟪vs⟫ for a nonempty list of object variables *)
Definition objlist (vs : list nat) : Tm K := match vs with
  | [] => former (mm mm_nil) d_nil sub_empty
  | [v] => var v
  | _ => former (mm (mm_list (length vs - 2))) d_nil (sub_of vs) end.
Definition mm_hom (vs : list nat) (z : nat) : Ty K := arr star (objlist vs) (var z).

(* The arity of planar substitution: L₁, X, L₂, Φ, Z, f, g *)
Definition psub_objects a b c := a + c + b + 3.
Definition psub_L1 a := seq 0 a.
Definition psub_L2 a c := seq (S a) c.
Definition psub_Phi a b c := seq (S (a + c)) (S b).
Definition psub_Z a b c := a + c + b + 2.
Definition psub_f_ty a b c := mm_hom (psub_L1 a ++ [a] ++ psub_L2 a c) (psub_Z a b c).
Definition psub_g_ty a b c := mm_hom (psub_Phi a b c) a.
Definition psub_arity a b c : Ctx K := extend (extend (stars (psub_objects a b c)) (psub_f_ty a b c)) (psub_g_ty a b c).
Definition psub_result a b c := mm_hom (psub_L1 a ++ psub_Phi a b c ++ psub_L2 a c) (psub_Z a b c).

(* ---- The side condition of (SLOT-coh) ---- *)

(* L's composite of a chain x₀ → x₁ → … → xₙ: levels x₀ = 0, x_i = 2i − 1, f_i = 2i *)
Definition chain_obj (i : nat) := match i with 0 => 0 | S j => 2 * j + 1 end.
Fixpoint chain_ctx (n : nat) : Ctx K := match n with
  | 0 => extend empty star
  | S m => extend (extend (chain_ctx m) star) (arr star (var (chain_obj m)) (var (chain_obj (S m)))) end.
Definition chain_ty (n : nat) : Ty K := arr star (var 0) (var (chain_obj n)).

Definition var_eqb (t u : Tm K) : bool := match t, u with var i, var j => Nat.eqb i j | _, _ => false end.
Fixpoint vars_ty_eqb (A B : Ty K) : bool := match A, B with
  | star, star => true
  | arr A t u, arr B t' u' => vars_ty_eqb A B && (var_eqb t t' && var_eqb u u')
  | _, _ => false end.
Fixpoint vars_ctx_eqb (G D : Ctx K) : bool := match G, D with
  | empty, empty => true
  | extend G A, extend D B => vars_ctx_eqb G D && vars_ty_eqb A B
  | _, _ => false end.
Definition is_chain (D : Ctx K) (A : Ty K) : option nat :=
  let n := Nat.div2 (len D - 1) in
  if vars_ctx_eqb D (chain_ctx n) && vars_ty_eqb A (chain_ty n) then Some n else None.

(* Syntax built from variables, lists, planar substitutions and L's composites of chains *)
Definition list_or_psub (k : K) := match view k with Some (mm_list _) | Some mm_nil | Some (mm_psub _ _ _) => true | _ => false end.
Fixpoint mm_tm (t : Tm K) : bool := match t with
  | var _ => true
  | coh D A s => match is_chain D A with Some _ => mm_sub s | None => false end
  | former k d_nil s => list_or_psub k && mm_sub s
  | former _ _ _ => false end
with mm_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend r t => mm_sub r && mm_tm t end.
Fixpoint mm_ty (A : Ty K) : bool := match A with
  | star => true | arr B t u => mm_ty B && (mm_tm t && mm_tm u) | _ => false end.
Fixpoint mm_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => mm_ctx G && mm_ty A end.

Inductive token := N (n : nat) | L.
Definition token_eqb a b := match a, b with N n, N m => Nat.eqb n m | L, L => true | _, _ => false end.

(* The number of inputs of node n, read from its type *)
Definition node_inputs (G : Ctx K) (n : nat) : option nat := match lookup G n with
  | Some (arr star x (var _)) => match x with
      | var _ => Some 1
      | former k d_nil _ => match view k with Some (mm_list m) => Some (S (S m)) | _ => None end
      | _ => None end
  | _ => None end.

(* Replace the a-th leaf *)
Fixpoint graft (a : nat) (f g : list token) : option (list token) := match f with
  | [] => None
  | L :: rest => match a with 0 => Some (g ++ rest) | S a => option_map (cons L) (graft a rest g) end
  | N n :: rest => option_map (cons (N n)) (graft a rest g) end.
Definition leaves ts := List.length (List.filter (fun x => match x with L => true | _ => false end) ts).

(* A face's leaves are the entries of its typed source, or one leaf for the
   whole source; the leaf checks keep distinct maps from sharing tokens. *)
Fixpoint denote (G : Ctx K) (t : Tm K) : option (list token) := match t with
  | var n => match node_inputs G n with Some k => Some (N n :: repeat L k) | None => None end
  | coh D A s => match is_chain D A with
      | Some 0 => Some [L]
      | Some (S m) =>
          let fix go (i : nat) (acc : list token) : option (list token) := match i with
            | 0 => Some acc
            | S j => match denote_at G s (2 * S j) with
                | Some f => if Nat.eqb j 0 || Nat.eqb (leaves f) 1 then
                    match graft 0 acc f with Some acc' => go j acc' | None => None end else None
                | None => None end end in
          match denote_at G s (2 * S m) with
          | Some top => if Nat.eqb m 0 || Nat.eqb (leaves top) 1 then go m top else None
          | None => None end
      | None => None end
  | former k d_nil s => match view k with
      | Some (mm_psub a b c) =>
          if Nat.eqb (sub_len s) (a + c + b + 5) then
            match denote_at G s (a + c + b + 3), denote_at G s (a + c + b + 4) with
            | Some f, Some g => if Nat.eqb (leaves f) (a + 1 + c) && Nat.eqb (leaves g) (S b) then graft a f g else None
            | _, _ => None end
          else None
      | _ => None end
  | former _ _ _ => None end
with denote_at (G : Ctx K) (s : Sub K) (i : nat) : option (list token) := match s with
  | sub_empty => None
  | sub_extend r t => if Nat.eqb i (sub_len r) then denote G t else denote_at G r i end.

Fixpoint vars_tm (t : Tm K) : list nat := match t with var i => [i] | former _ _ s => vars_sub s | coh _ _ _ => [] end
with vars_sub (s : Sub K) : list nat := match s with sub_empty => [] | sub_extend r t => vars_sub r ++ vars_tm t end.
Fixpoint vars_ty (A : Ty K) : list nat := match A with
  | star => [] | arr B t u => vars_ty B ++ vars_tm t ++ vars_tm u | _ => [] end.
Fixpoint entries (G : Ctx K) : list (nat * Ty K) := match G with empty => [] | extend G A => entries G ++ [(len G, A)] end.
Definition is_node (A : Ty K) := match A with star => false | _ => true end.
Definition has_token n ts := existsb (token_eqb (N n)) ts.
Fixpoint tokens_eqb (xs ys : list token) : bool := match xs, ys with
  | [], [] => true | x :: xs, y :: ys => token_eqb x y && tokens_eqb xs ys | _, _ => false end.

Definition slot_side (G : Ctx K) (A : Ty K) : bool :=
  mm_ctx G && mm_ty A &&
  match A with
  | arr (arr star x z) s t =>
      match denote G s, denote G t with
      | Some ts, Some us =>
          tokens_eqb ts us &&
          forallb (fun '(i, B) =>
            if is_node B then has_token i ts && has_token i us
            else existsb (fun j => Nat.eqb i j) (flat_map (fun '(_, C) => vars_ty C) (entries G) ++ vars_ty A))
            (entries G)
      | _, _ => false end
  | _ => false end.

(* ---- The rows ---- *)
Definition mm_rows (p : mm_name) (ix : Data K) : option (row K) := match p, ix with
  | mm_list n, d_nil => Some {| premises := []; arity := stars (S (S n)); result := star |}
  | mm_nil, d_nil => Some {| premises := []; arity := empty; result := star |}
  | mm_psub a b c, d_nil => Some {| premises := []; arity := psub_arity a b c; result := psub_result a b c |}
  | slot_coh, d_ctx G [] (d_ty A d_nil) =>
      if slot_side G A then Some {| premises := [is_ty G A]; arity := G; result := A |} else None
  | _, _ => None end.
End Multimap.

(* ---- The results are well formed, in every table that has these rows ---- *)
Section Typed.
Context {K : Type} (T : table K) (mm : mm_name -> K) (view : K -> option mm_name).
Hypothesis has_mm : forall p ix, term_rows K T (mm p) ix = mm_rows mm view p ix.

Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T).
Local Abbreviation ok_tm := (ok_tm K T). Local Abbreviation ok_sub := (ok_sub K T).

Lemma stars_ctx n : ok_ctx (stars n).
Proof. induction n; cbn [stars]; constructor; [exact IHn|constructor]. Qed.

Lemma sub_rev_typed G rvs : Forall (fun v => lookup G v = Some star) rvs -> ok_sub G (sub_rev rvs) (stars (length rvs)).
Proof.
  induction rvs as [|v r IH]; intros all; cbn [sub_rev stars length]; constructor.
  - exact (IH (Forall_inv_tail all)).
  - cbn [subst_ty]. constructor. exact (Forall_inv all).
Qed.

Lemma objlist_typed G vs : vs <> [] -> Forall (fun v => lookup G v = Some star) vs -> ok_tm G (objlist mm vs) star.
Proof.
  intros nonempty all. unfold objlist.
  destruct vs as [|v [|w r]]; [contradiction|constructor; exact (Forall_inv all)|].
  set (n := length (v :: w :: r) - 2).
  eapply (by_row T G (mm (mm_list n)) d_nil {| premises := []; arity := stars (S (S n)); result := star |}).
  - rewrite has_mm. reflexivity.
  - constructor.
  - apply stars_ctx.
  - constructor.
  - cbn [arity]. unfold sub_of. replace (S (S n)) with (length (rev (v :: w :: r))) by (rewrite length_rev; unfold n; cbn [length]; lia).
    apply sub_rev_typed. now apply Forall_rev.
  - reflexivity.
Qed.

Lemma nil_typed G : ok_ctx G -> ok_tm G (objlist mm []) star.
Proof.
  intros g. eapply (by_row T G (mm mm_nil) d_nil {| premises := []; arity := empty; result := star |}).
  - rewrite has_mm. reflexivity.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
  - reflexivity.
Qed.

Lemma hom_typed G vs z : vs <> [] -> Forall (fun v => lookup G v = Some star) vs -> lookup G z = Some star ->
  ok_ty G (mm_hom mm vs z).
Proof. intros nonempty all found. constructor; [reflexivity|constructor|now apply objlist_typed|now constructor]. Qed.

Lemma lookup_extend_below (G : Ctx K) A i : i < len G -> lookup (extend G A) i = lookup G i.
Proof. intros below. cbn [lookup]. destruct (Nat.eqb_spec i (len G)); [lia|reflexivity]. Qed.

Lemma seq_below start k n : start + k <= n -> Forall (fun v => v < n) (seq start k).
Proof. intros enough. apply Forall_forall. intros v member. apply in_seq in member. lia. Qed.

Lemma stars_found n vs : Forall (fun v => v < n) vs -> Forall (fun v => lookup (stars (K:=K) n) v = Some star) vs.
Proof. intros all. eapply Forall_impl; [|exact all]. intros v below. now apply lookup_stars. Qed.

Lemma extend_found (G : Ctx K) A vs : Forall (fun v => v < len G) vs ->
  Forall (fun v => lookup G v = Some star) vs -> Forall (fun v => lookup (extend G A) v = Some star) vs.
Proof.
  intros below found. apply Forall_forall. intros v member.
  rewrite lookup_extend_below by (now apply (proj1 (Forall_forall _ _) below)).
  now apply (proj1 (Forall_forall _ _) found).
Qed.

Theorem psub_typed a b c : ok_ctx (psub_arity mm a b c) * ok_ty (psub_arity mm a b c) (psub_result mm a b c).
Proof.
  set (n := psub_objects a b c).
  assert (l1 : Forall (fun v => v < n) (psub_L1 a)) by (apply seq_below; unfold n, psub_objects; lia).
  assert (l2 : Forall (fun v => v < n) (psub_L2 a c)) by (apply seq_below; unfold n, psub_objects; lia).
  assert (ph : Forall (fun v => v < n) (psub_Phi a b c)) by (apply seq_below; unfold n, psub_objects; lia).
  assert (xa : a < n) by (unfold n, psub_objects; lia).
  assert (zz : psub_Z a b c < n) by (unfold n, psub_objects, psub_Z; lia).
  assert (fin : Forall (fun v => v < n) (psub_L1 a ++ [a] ++ psub_L2 a c))
    by (apply Forall_app; split; [exact l1|apply Forall_app; split; [constructor; [exact xa|constructor]|exact l2]]).
  assert (rin : Forall (fun v => v < n) (psub_L1 a ++ psub_Phi a b c ++ psub_L2 a c))
    by (apply Forall_app; split; [exact l1|apply Forall_app; split; [exact ph|exact l2]]).
  assert (ne_f : psub_L1 a ++ [a] ++ psub_L2 a c <> []) by (intros e; apply app_eq_nil in e as [_ e]; discriminate).
  assert (ne_r : psub_L1 a ++ psub_Phi a b c ++ psub_L2 a c <> []).
  { intros e. apply app_eq_nil in e as [_ e]. apply app_eq_nil in e as [e _]. unfold psub_Phi in e. discriminate. }
  assert (ne_g : psub_Phi a b c <> []) by (unfold psub_Phi; discriminate).
  pose proof (stars_len (K:=K) n) as len0.
  assert (f_ok : ok_ty (stars n) (psub_f_ty mm a b c))
    by (apply hom_typed; [exact ne_f|now apply stars_found|now apply lookup_stars]).
  assert (below1 : forall vs, Forall (fun v => v < n) vs ->
    Forall (fun v => lookup (extend (stars n) (psub_f_ty mm a b c)) v = Some star) vs).
  { intros vs all. apply extend_found; [rewrite len0; exact all|now apply stars_found]. }
  assert (g_ok : ok_ty (extend (stars n) (psub_f_ty mm a b c)) (psub_g_ty mm a b c)).
  { apply hom_typed; [exact ne_g|now apply below1|]. rewrite lookup_extend_below by (now rewrite len0).
    now apply lookup_stars. }
  assert (wf : ok_ctx (psub_arity mm a b c)) by (constructor; [constructor; [apply stars_ctx|exact f_ok]|exact g_ok]).
  split; [exact wf|]. unfold psub_result, psub_arity. apply hom_typed; [exact ne_r| |].
  - fold n. apply extend_found; [cbn [len]; rewrite len0; eapply Forall_impl; [|exact rin]; intros v hv; cbv beta in *; lia|].
    now apply below1.
  - fold n. rewrite lookup_extend_below by (cbn [len]; rewrite len0; lia).
    rewrite lookup_extend_below by (now rewrite len0). now apply lookup_stars.
Qed.

(* Planar substitution in any context, with the usual premises *)
Theorem psub_ok G a b c (s : Sub K) : ok_sub G s (psub_arity mm a b c) ->
  ok_tm G (former (mm (mm_psub a b c)) d_nil s) (subst_ty (psub_result mm a b c) s).
Proof.
  intros args. destruct (psub_typed a b c) as [wf ty].
  eapply (by_row T G _ d_nil {| premises := []; arity := psub_arity mm a b c; result := psub_result mm a b c |});
    [rewrite has_mm; reflexivity|exact ty|exact wf|constructor|exact args|reflexivity].
Qed.

(* (SLOT-coh) in any context: an accepted type over a well-formed planar context *)
Theorem slot_ok G P A (s : Sub K) : slot_side view P A = true -> ok_ctx P -> ok_ty P A -> ok_sub G s P ->
  ok_tm G (former (mm slot_coh) (d_ctx P [] (d_ty A d_nil)) s) (subst_ty A s).
Proof.
  intros side wf ty args.
  eapply (by_row T G _ _ {| premises := [is_ty P A]; arity := P; result := A |});
    [rewrite has_mm; cbn [mm_rows]; now rewrite side|exact ty|exact wf|repeat constructor; assumption|exact args|reflexivity].
Qed.
End Typed.
