From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst GrayMarks Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing
  Kernel.Definitions Kernel.Presupposition Kernel.Multimap.
Import ListNotations.

(* (SLOT-coh), bare form, as a head (spec ch. 8 §8.1; notes/slot-coherence.md §2.2).

   The index is d_ctx Π [] (d_ty A d_nil). Π is a planar context: object entries
   ⋆ and node entries ⟪L⟫ → Z, with Z an earlier object variable and L a list of
   earlier object terms (an entry may itself be a list object, one input). A is a
   cell type s ⇒ t between two multimaps, so dimension 2 exactly. The faces are
   built from nodes, planar substitution and L's composites of chains.

   Invariant (keep it if faces or Π are extended): a face's leaves are the
   entries of its typed source, or one leaf for the whole source. denote's leaf
   checks enforce it; without them distinct maps can share tokens and type.

   The side condition decides equality in the free planar multicategory on Π.
   A face denotes a planar tree, written as its preorder list of tokens: a node
   is N n followed by one L per input, and planar substitution at slot a
   replaces the a-th L of f by the tree of g. Two faces are equal iff their
   lists are equal. Both faces must use every node, and every object must
   occur in a node's type or in A, so the heads are in the coherence case,
   and are declared inv.

   Not covered yet: cells in Π (the inv-cell and spine forms), higher
   dimensions, heads inside faces, and (SLOT-coh⊗). The rule refuses them, which
   is sound. *)

Section Slot.
Context {K : Type} (view : K -> option mm_name).

(* L's composite of a chain of maps x₀ → x₁ → … → xₙ: the pasting context and
   the type of the full composite. Levels: x₀ = 0, x_i = 2i − 1, f_i = 2i. *)
Definition chain_obj (i : nat) := match i with 0 => 0 | S j => 2 * j + 1 end.
Fixpoint chain_ctx (n : nat) : Ctx K :=
  match n with
  | 0 => extend empty star
  | S m => extend (extend (chain_ctx m) star) (arr star (var (chain_obj m)) (var (chain_obj (S m))))
  end.
Definition chain_ty (n : nat) : Ty K := arr star (var 0) (var (chain_obj n)).

(* Syntactic equality on terms built from variables only *)
Definition pure_tm_eqb (t u : Tm K) : bool :=
  match t, u with var i, var j => Nat.eqb i j | _, _ => false end.
Fixpoint pure_ty_eqb (A B : Ty K) : bool :=
  match A, B with
  | star, star => true
  | arr A t u, arr B t' u' => pure_ty_eqb A B && (pure_tm_eqb t t' && pure_tm_eqb u u')
  | _, _ => false
  end.
Fixpoint pure_ctx_eqb (G D : Ctx K) : bool :=
  match G, D with
  | empty, empty => true
  | extend G A, extend D B => pure_ctx_eqb G D && pure_ty_eqb A B
  | _, _ => false
  end.

Definition is_chain (D : Ctx K) (A : Ty K) : option nat :=
  let n := Nat.div2 (len D - 1) in
  if pure_ctx_eqb D (chain_ctx n) && pure_ty_eqb A (chain_ty n) then Some n else None.

(* Syntax that mentions only variables, lists, planar substitutions and L's
   composites of chains *)
Fixpoint mm_tm (t : Tm K) : bool :=
  match t with
  | var _ => true
  | coh D A s => match is_chain D A with Some _ => mm_sub s | None => false end
  | former k d_nil s => match view k with Some _ => mm_sub s | None => false end
  | _ => false
  end
with mm_sub (s : Sub K) : bool :=
  match s with sub_empty => true | sub_extend r t => mm_sub r && mm_tm t end.

Fixpoint mm_ty (A : Ty K) : bool :=
  match A with star => true | arr B t u => mm_ty B && (mm_tm t && mm_tm u) end.

Fixpoint mm_ctx (G : Ctx K) : bool :=
  match G with empty => true | extend G A => mm_ctx G && mm_ty A end.

Inductive token := N (n : nat) | L.
Definition token_eqb a b := match a, b with N n, N m => Nat.eqb n m | L, L => true | _, _ => false end.

(* The number of inputs of node n, read from its type *)
Definition node_inputs (G : Ctx K) (n : nat) : option nat :=
  match lookup G n with
  | Some (arr star x (var _)) =>
      match x with
      | var _ => Some 1
      | former k d_nil s => match view k with Some (mm_list m) => Some (S (S m)) | _ => None end
      | _ => None
      end
  | _ => None
  end.

(* Replace the a-th leaf *)
Fixpoint graft (a : nat) (f g : list token) : option (list token) :=
  match f with
  | [] => None
  | L :: rest => match a with 0 => Some (g ++ rest) | S a => option_map (cons L) (graft a rest g) end
  | N n :: rest => option_map (cons (N n)) (graft a rest g)
  end.

Definition leaves ts := List.length (List.filter (fun x => match x with L => true | _ => false end) ts).

Fixpoint denote (G : Ctx K) (t : Tm K) : option (list token) :=
  match t with
  | var n => match node_inputs G n with Some k => Some (N n :: repeat L k) | None => None end
  | coh D A s =>
      (* f_n ∘ … ∘ f_1: graft each f_i into the one leaf of the composite above it.
         Every f_i with i ≥ 2 has one input, since its source is an object. *)
      match is_chain D A with
      | Some 0 => Some [L]
      | Some (S m) =>
          let fix go (i : nat) (acc : list token) : option (list token) :=
            match i with
            | 0 => Some acc
            | S j => match denote_at G s (2 * S j) with
                     | Some f => if Nat.eqb j 0 || Nat.eqb (leaves f) 1 then
                                   match graft 0 acc f with Some acc' => go j acc' | None => None end
                                 else None
                     | None => None
                     end
            end in
          match denote_at G s (2 * S m) with
          | Some top => if Nat.eqb m 0 || Nat.eqb (leaves top) 1 then go m top else None
          | None => None
          end
      | None => None
      end
  | former k d_nil s =>
      match view k with
      | Some (mm_psub a b c) =>
          if Nat.eqb (sub_len K s) (a + c + b + 5) then
            match denote_at G s (a + c + b + 3), denote_at G s (a + c + b + 4) with
            | Some f, Some g =>
                (* The trees must have as many leaves as the typed lists have entries.
                   An entry of the list may itself be a list object, which is one
                   input; a tree read from a node's type would count its entries. *)
                if Nat.eqb (leaves f) (a + 1 + c) && Nat.eqb (leaves g) (S b) then graft a f g else None
            | _, _ => None
            end
          else None
      | _ => None
      end
  | _ => None
  end
with denote_at (G : Ctx K) (s : Sub K) (i : nat) : option (list token) :=
  match s with
  | sub_empty => None
  | sub_extend r t => if Nat.eqb i (sub_len K r) then denote G t else denote_at G r i
  end.

Fixpoint vars_tm (t : Tm K) : list nat :=
  match t with
  | var i => [i]
  | former _ _ s => vars_sub s
  | _ => []
  end
with vars_sub (s : Sub K) : list nat :=
  match s with sub_empty => [] | sub_extend r t => vars_sub r ++ vars_tm t end.

Fixpoint vars_ty (A : Ty K) : list nat :=
  match A with star => [] | arr B t u => vars_ty B ++ vars_tm t ++ vars_tm u end.

Fixpoint entries (G : Ctx K) : list (nat * Ty K) :=
  match G with empty => [] | extend G A => entries G ++ [(len G, A)] end.

Definition is_node (A : Ty K) := match A with star => false | _ => true end.

Definition has_token n ts := existsb (token_eqb (N n)) ts.

Fixpoint tokens_eqb (xs ys : list token) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => token_eqb x y && tokens_eqb xs ys
  | _, _ => false
  end.

(* The side condition *)
Definition slot_side (G : Ctx K) (A : Ty K) : bool :=
  mm_ctx G && mm_ty A &&
  match A with
  | arr (arr star x z) s t =>
      match denote G s, denote G t with
      | Some ts, Some us =>
          tokens_eqb ts us &&
          forallb (fun '(i, B) =>
            if is_node B then has_token i ts && has_token i us
            else existsb (fun j => Nat.eqb i j)
                   (flat_map (fun '(_, C) => vars_ty C) (entries G) ++ vars_ty A))
            (entries G)
      | _, _ => false
      end
  | _ => false
  end.
End Slot.

Definition coherence_marks := {| jinv := true; jps := false |}.

Definition slot_rule {K} (view : K -> option mm_name) (ix : Data K) : option (rule K) :=
  match ix with
  | d_ctx G [] (d_ty A d_nil) =>
      if slot_side view G A then
        Some {| parameters := 0; premises := [has_ctx G []; has_ty G [] A]; arity := G;
                arity_marks := []; result := A; declared := coherence_marks; is_lift := false;
                shape := None |}
      else None
  | _ => None
  end.

(* Obligation 1: accepted indices mention no definition, so unfolding leaves them. *)
Section Unfold.
Context (sig : Signature) (defs : definitions sig) (view : constants sig -> option mm_name).
Hypothesis fresh : forall k p, view k = Some p -> defs k = None.

Lemma pure_tm_sound (t u : Tm (constants sig)) : pure_tm_eqb t u = true -> t = u.
Proof. destruct t, u; try discriminate. cbn. now intros ->%Nat.eqb_eq. Qed.
Lemma pure_ty_sound (A B : Ty (constants sig)) : pure_ty_eqb A B = true -> A = B.
Proof.
  revert B. induction A as [|A IH t u]; intros [|B t' u']; cbn [pure_ty_eqb]; try discriminate; [reflexivity|].
  rewrite !andb_true_iff. intros (hA & ht & hu). now rewrite (IH B hA), (pure_tm_sound _ _ ht), (pure_tm_sound _ _ hu).
Qed.
Lemma pure_ctx_sound (G D : Ctx (constants sig)) : pure_ctx_eqb G D = true -> G = D.
Proof.
  revert D. induction G as [|G IH A]; intros [|D B]; cbn [pure_ctx_eqb]; try discriminate; [reflexivity|].
  rewrite andb_true_iff. intros [hG hA]. now rewrite (IH D hG), (pure_ty_sound _ _ hA).
Qed.
Lemma is_chain_sound (D : Ctx (constants sig)) A n : is_chain D A = Some n -> D = chain_ctx n /\ A = chain_ty n.
Proof.
  unfold is_chain. destruct (pure_ctx_eqb D _ && pure_ty_eqb A _) eqn:test; [|discriminate].
  intros [= <-]. apply andb_true_iff in test as [hD hA]. split; [now apply pure_ctx_sound|now apply pure_ty_sound].
Qed.
Lemma unfold_chain n : unfold_ctx sig defs (chain_ctx n) = chain_ctx n.
Proof. induction n; cbn [chain_ctx unfold_ctx unfold_ty unfold_tm]; congruence. Qed.

Fixpoint unfold_mm_tm (t : Tm (constants sig)) : mm_tm view t = true -> unfold_tm sig defs t = t
with unfold_mm_sub (s : Sub (constants sig)) : mm_sub view s = true -> unfold_sub sig defs s = s.
Proof.
  - destruct t as [i|D A s|k|k ix s]; cbn [mm_tm unfold_tm]; try discriminate; [reflexivity| |].
    { destruct (is_chain D A) as [n|] eqn:chain; [|discriminate]. intros args.
      destruct (is_chain_sound D A n chain) as [-> ->].
      change (coh (unfold_ctx sig defs (chain_ctx n)) (unfold_ty sig defs (chain_ty n)) (unfold_sub sig defs s) =
        coh (chain_ctx n) (chain_ty n) s).
      rewrite unfold_chain, (unfold_mm_sub s args). reflexivity. }
    destruct ix; try discriminate. destruct (view k) as [p|] eqn:seen; [|discriminate].
    intros args. rewrite (fresh k p seen). cbv zeta. cbn [unfold_data]. f_equal. exact (unfold_mm_sub s args).
  - destruct s as [|r t]; cbn [mm_sub unfold_sub]; [reflexivity|].
    rewrite andb_true_iff. intros [hr ht]. f_equal; [exact (unfold_mm_sub r hr)|exact (unfold_mm_tm t ht)].
Qed.

Lemma unfold_mm_ty A : mm_ty view A = true -> unfold_ty sig defs A = A.
Proof.
  induction A as [|B IH t u]; cbn [mm_ty unfold_ty]; [reflexivity|].
  rewrite !andb_true_iff. intros (hB & ht & hu). now rewrite IH, !unfold_mm_tm.
Qed.

Lemma unfold_mm_ctx G : mm_ctx view G = true -> unfold_ctx sig defs G = G.
Proof.
  induction G as [|G IH A]; cbn [mm_ctx unfold_ctx]; [reflexivity|].
  rewrite andb_true_iff. intros [hG hA]. now rewrite IH, unfold_mm_ty.
Qed.

Lemma slot_natural ix r : slot_rule view ix = Some r ->
  slot_rule view (unfold_data sig defs ix) = Some (unfold_rule sig defs r).
Proof.
  unfold slot_rule. destruct ix as [|G ms rest| | |]; try discriminate.
  destruct ms; try discriminate. destruct rest as [| |A rest| |]; try discriminate.
  destruct rest; try discriminate. destruct (slot_side view G A) eqn:side; [|discriminate].
  intros [= <-]. pose proof side as accepted. unfold slot_side in accepted.
  rewrite !andb_true_iff in accepted. destruct accepted as [[hG hA] _].
  change (unfold_data sig defs (d_ctx G [] (d_ty A d_nil))) with
    (d_ctx (unfold_ctx sig defs G) [] (d_ty (unfold_ty sig defs A) d_nil)).
  rewrite (unfold_mm_ctx G hG), (unfold_mm_ty A hA), side.
  unfold unfold_rule. cbn [parameters premises arity arity_marks result declared is_lift shape map
    unfold_premise]. now rewrite (unfold_mm_ctx G hG), (unfold_mm_ty A hA).
Qed.
End Unfold.

Lemma slot_rule_shape {K} (view : K -> option mm_name) ix r : slot_rule view ix = Some r ->
  exists G A, premises r = [has_ctx G []; has_ty G [] A] /\ mm_ctx view G = true /\ mm_ty view A = true.
Proof.
  unfold slot_rule. destruct ix as [|G ms rest| | |]; try discriminate.
  destruct ms; try discriminate. destruct rest as [| |A rest| |]; try discriminate.
  destruct rest; try discriminate. destruct (slot_side view G A) eqn:side; [|discriminate].
  intros [= <-]. unfold slot_side in side. rewrite !andb_true_iff in side. destruct side as [[hG hA] _].
  exists G, A. now repeat split.
Qed.

(* Obligation 2: the result is the premise's type. *)
Lemma slot_result_typed sig kit view ix r : slot_rule view ix = Some r ->
  result_typed sig kit r ix.
Proof.
  unfold slot_rule. destruct ix as [|G ms rest| | |]; try discriminate.
  destruct ms; try discriminate. destruct rest as [| |A rest| |]; try discriminate.
  destruct rest; try discriminate. destruct (slot_side view G A); [|discriminate].
  intros [= <-] env _ _ _ hs. cbn [premises parameters arity arity_marks result] in *.
  inversion hs as [|p ix D ns rest wf more| | | |]; subst.
  inversion more as [| |p' ix' D' ns' A' rest' ty none| | |]; subst. exact ty.
Qed.

(* Typing stays decidable with bounded fuel: the premises of a slot head
   mention only lists and planar substitutions, which have no premises, so
   premises nest at most once. *)
Section Depth.
Context (sig : Signature) (kit : formers (constants sig)) (view : constants sig -> option mm_name).
Hypothesis mm_flat : forall k ix r p, view k = Some p -> head (rule_of kit) k ix = Some r -> premises r = [].

Lemma former_depth w G k ix r s found args hs :
  tm_depth sig kit w G _ _ (ok_former sig kit w G k ix r s found args hs) =
  Nat.max (sub_depth sig kit w G s _ _ args) (S (premises_depth sig kit _ _ _ _ hs)).
Proof. reflexivity. Qed.

Lemma coh_depth w G D A t u s past wf a test args :
  tm_depth sig kit w G _ _ (ok_coh sig kit w G D A t u s past wf a test args) =
  Nat.max (ctx_depth sig kit _ D wf) (Nat.max (ty_depth sig kit _ D _ a) (sub_depth sig kit w G s D [] args)).
Proof. reflexivity. Qed.

Lemma chain_mm n : mm_ctx view (chain_ctx (K:=constants sig) n) = true.
Proof. induction n; cbn [chain_ctx mm_ctx mm_ty mm_tm]; [reflexivity|]. now rewrite IHn. Qed.

Fixpoint ctx_mm w G (d : ok_ctx sig kit w G) {struct d} :
  mm_ctx view G = true -> ctx_depth sig kit w G d <= 1
with ty_mm w G A (d : ok_ty sig kit w G A) {struct d} :
  mm_ctx view G = true -> mm_ty view A = true -> ty_depth sig kit w G A d <= 1
with tm_mm w G t A (d : ok_tm sig kit w G t A) {struct d} :
  mm_ctx view G = true -> mm_tm view t = true -> tm_depth sig kit w G t A d <= 1
with sub_mm w G s D ns (d : ok_sub sig kit w G s D ns) {struct d} :
  mm_ctx view G = true -> mm_sub view s = true -> sub_depth sig kit w G s D ns d <= 1.
Proof.
  - destruct d as [|G A wf a]; cbn [ctx_depth mm_ctx]; [lia|]. rewrite andb_true_iff. intros [hG hA].
    apply Nat.max_lub; [now apply ctx_mm|now apply ty_mm].
  - destruct d as [G wf|G A t u a b]; cbn [ty_depth mm_ty]; intros hG; [intros _; now apply ctx_mm|].
    rewrite !andb_true_iff. intros (_ & ht & hu). apply Nat.max_lub; [now apply tm_mm|now apply tm_mm].
  - destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs];
      intros hG; [cbn [tm_depth]; intros _; now apply ctx_mm| |].
    { cbn [mm_tm]. destruct (is_chain D (arr A t u)) as [n|] eqn:chain; [|discriminate]. intros hs.
      destruct (is_chain_sound sig D (arr A t u) n chain) as [eD eA].
      rewrite coh_depth. assert (hD : mm_ctx view D = true) by (rewrite eD; apply chain_mm).
      assert (hA : mm_ty view (arr A t u) = true) by (rewrite eA; reflexivity).
      repeat apply Nat.max_lub; [now apply ctx_mm|now apply ty_mm|now apply sub_mm]. }
    cbn [mm_tm]. destruct ix; try discriminate. destruct (view k) as [p|] eqn:seen; [|discriminate]. intros hs'.
    rewrite former_depth. apply Nat.max_lub; [now apply sub_mm|].
    pose proof (no_premises_depth sig kit _ _ _ _ hs (mm_flat k d_nil r p seen found)) as zero. lia.
  - destruct d as [G ns wf marked|G s D t A ns args term marked]; cbn [sub_depth mm_sub]; intros hG;
      [intros _; now apply ctx_mm|].
    rewrite andb_true_iff. intros [hs ht]. apply Nat.max_lub; [now apply sub_mm|now apply tm_mm].
Qed.

Lemma ctx_premise_depth env p ix D ns rest a more :
  premises_depth sig kit env p ix _ (premise_ctx sig kit env p ix D ns rest a more) =
  Nat.max (ctx_depth sig kit _ _ a) (premises_depth sig kit env p ix rest more).
Proof. reflexivity. Qed.
Lemma ty_premise_depth env p ix D ns A rest a more :
  premises_depth sig kit env p ix _ (premise_ty sig kit env p ix D ns A rest a more) =
  Nat.max (ty_depth sig kit _ _ _ a) (premises_depth sig kit env p ix rest more).
Proof. reflexivity. Qed.

Lemma slot_premises_depth env p ix hs (d : ok_premises sig kit env p ix hs) G A :
  hs = [has_ctx G []; has_ty G [] A] -> mm_ctx view G = true -> mm_ty view A = true ->
  premises_depth sig kit env p ix hs d <= 1.
Proof.
  intros shape hG hA. destruct d as [| p ix D ns rest wf more | | | |]; try discriminate.
  injection shape as -> -> rest_shape. rewrite ctx_premise_depth.
  apply Nat.max_lub; [now apply ctx_mm|].
  destruct more as [| | p' ix' D' ns' A' rest' ty none | | |]; try discriminate.
  injection rest_shape as -> -> -> ->. rewrite ty_premise_depth.
  pose proof (no_premises_depth sig kit _ _ _ _ none eq_refl) as zero. pose proof (ty_mm _ _ _ ty hG hA). lia.
Qed.

Hypothesis bounded : forall k ix r, head (rule_of kit) k ix = Some r ->
  premises r = [] \/ exists G A, premises r = [has_ctx G []; has_ty G [] A] /\
    mm_ctx view G = true /\ mm_ty view A = true.

Lemma head_premises_depth env k ix r p (d : ok_premises sig kit env p ix (premises r)) :
  head (rule_of kit) k ix = Some r -> premises_depth sig kit env p ix (premises r) d <= 1.
Proof.
  intros found. destruct (bounded k ix r found) as [none|(G & A & shape & hG & hA)].
  - pose proof (no_premises_depth sig kit _ _ _ _ d none) as zero. lia.
  - exact (slot_premises_depth env p ix (premises r) d G A shape hG hA).
Qed.

Fixpoint ctx_two w G (d : ok_ctx sig kit w G) {struct d} : ctx_depth sig kit w G d <= 2
with ty_two w G A (d : ok_ty sig kit w G A) {struct d} : ty_depth sig kit w G A d <= 2
with tm_two w G t A (d : ok_tm sig kit w G t A) {struct d} : tm_depth sig kit w G t A d <= 2
with sub_two w G s D ns (d : ok_sub sig kit w G s D ns) {struct d} : sub_depth sig kit w G s D ns d <= 2.
Proof.
  - destruct d as [|G A wf a]; cbn [ctx_depth]; [lia|]. apply Nat.max_lub; [apply ctx_two|apply ty_two].
  - destruct d as [G wf|G A t u a b]; cbn [ty_depth]; [apply ctx_two|]. apply Nat.max_lub; apply tm_two.
  - destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs].
    + cbn [tm_depth]. apply ctx_two.
    + cbn [tm_depth]. repeat apply Nat.max_lub; first [apply ctx_two|apply ty_two|apply sub_two].
    + rewrite former_depth. apply Nat.max_lub; [apply sub_two|]. pose proof (head_premises_depth _ k ix r _ hs found). lia.
  - destruct d as [G ns wf marked|G s D t A ns args term marked]; cbn [sub_depth]; [apply ctx_two|].
    apply Nat.max_lub; [apply sub_two|apply tm_two].
Qed.
End Depth.
