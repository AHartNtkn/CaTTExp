(* Maps of tables. A map sends every former of one table to a term of another
   over the former's arity, and every declared type to a type. If each image
   has the type that the row announces, the map sends derivations to
   derivations.

   Three uses: unfolding definitions (the image is the body), adding rows (the
   image is the same former), and a table whose formers are derivable in a
   smaller one (Core/Definitions.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure.
Import ListNotations.

Section Maps.
Context {K L : Type}.
(* An image is a body with the number of variables it has. It is computed from
   the index and the mapped index.
   [reverse n]: the types t → u and t ≡ u of cells of dimension n change
   direction. Both do, since a cell c : t ≡ u gives |c| : t → u. [coh_image] gets a coherence's context
   and type, then the mapped context, type and arguments. *)
Record table_map := {
  tm_image : K -> Data K -> Data L -> option (nat * Tm L); ty_image : K -> Data L -> option (nat * Ty L);
  reverse : nat -> bool; coh_image : Ctx K -> Ty K -> Ctx L -> Ty L -> Sub L -> Tm L;
  coh_image_subst : forall D0 A0 D A r s, subst_tm (coh_image D0 A0 D A r) s = coh_image D0 A0 D A (compose r s) }.
Definition directed (back : bool) (A : Ty L) (t u : Tm L) : Ty L := if back then arr A u t else arr A t u.
Definition directed_eqv (back : bool) (A : Ty L) (t u : Tm L) : Ty L := if back then eqv A u t else eqv A t u.
Context (m : table_map).
(* What is not an image is sent to closed terms, so that the map respects substitution on all raw terms. *)
Definition junk : Tm L := coh empty star sub_empty.
Definition put_tm (i : option (nat * Tm L)) (s : Sub L) : Tm L := match i with
  | Some (n, t) => if Nat.eqb (sub_len s) n && tm_in n t then subst_tm t s else junk | None => junk end.
Definition put_ty (i : option (nat * Ty L)) (s : Sub L) : Ty L := match i with
  | Some (n, A) => if Nat.eqb (sub_len s) n && ty_in n A then subst_ty A s else star | None => star end.

Fixpoint map_ty (A : Ty K) : Ty L := match A with
  | star => star | arr B t u => directed (reverse m (dim B)) (map_ty B) (map_tm t) (map_tm u)
  | eqv B t u => directed_eqv (reverse m (dim B)) (map_ty B) (map_tm t) (map_tm u)
  | tformer k ix s => put_ty (ty_image m k (map_data ix)) (map_sub s) end
with map_tm (t : Tm K) : Tm L := match t with
  | var i => var i | coh D A s => coh_image m D A (map_ctx D) (map_ty A) (map_sub s)
  | former k ix s => put_tm (tm_image m k ix (map_data ix)) (map_sub s) end
with map_ctx (G : Ctx K) : Ctx L := match G with empty => empty | extend G A => extend (map_ctx G) (map_ty A) end
with map_sub (s : Sub K) : Sub L := match s with sub_empty => sub_empty | sub_extend s t => sub_extend (map_sub s) (map_tm t) end
with map_data (d : Data K) : Data L := match d with
  | d_nil => d_nil | d_ctx G ms d => d_ctx (map_ctx G) ms (map_data d) | d_ty A d => d_ty (map_ty A) (map_data d)
  | d_tm t d => d_tm (map_tm t) (map_data d) | d_sub s d => d_sub (map_sub s) (map_data d) end.
Definition map_premise (p : premise K) : premise L := match p with
  | is_ctx D => is_ctx (map_ctx D) | is_ty D A => is_ty (map_ctx D) (map_ty A)
  | is_tm D t A => is_tm (map_ctx D) (map_tm t) (map_ty A) | is_sub D s E => is_sub (map_ctx D) (map_sub s) (map_ctx E) end.
Definition map_row (r : row K) : row L :=
  {| premises := map map_premise (premises r); arity := map_ctx (arity r); result := map_ty (result r) |}.
Definition map_type_row (r : type_row K) : type_row L :=
  {| type_premises := map map_premise (type_premises r); type_arity := map_ctx (type_arity r) |}.

Lemma map_len G : len (map_ctx G) = len G. Proof. induction G; cbn; auto. Qed.
Lemma map_sub_len s : sub_len (map_sub s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma map_ids n : map_sub (ids n) = ids n. Proof. induction n; cbn; congruence. Qed.
Lemma map_lookup G i A : lookup G i = Some A -> lookup (map_ctx G) i = Some (map_ty A).
Proof. induction G as [|G IH B]; cbn; [discriminate|]. rewrite map_len. destruct (Nat.eqb i (len G)); [now intros [= <-]|exact IH]. Qed.
Lemma map_at s i : map_tm (sub_lookup s i) = sub_lookup (map_sub s) i.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. rewrite map_sub_len. now destruct (Nat.eqb i (sub_len s)). Qed.

Lemma put_tm_subst i r s : subst_tm (put_tm i r) s = put_tm i (compose r s).
Proof.
  destruct i as [[n t]|]; cbn; [|reflexivity]. rewrite compose_len. destruct (Nat.eqb_spec (sub_len r) n); cbn; [|reflexivity].
  destruct (tm_in n t) eqn:inside; [|reflexivity]. apply assoc. now subst.
Qed.
Lemma put_ty_subst i r s : subst_ty (put_ty i r) s = put_ty i (compose r s).
Proof.
  destruct i as [[n t]|]; cbn; [|reflexivity]. rewrite compose_len. destruct (Nat.eqb_spec (sub_len r) n); cbn; [|reflexivity].
  destruct (ty_in n t) eqn:inside; [|reflexivity]. apply assoc. now subst.
Qed.
Fixpoint map_subst_tm (t : Tm K) s {struct t} : map_tm (subst_tm t s) = subst_tm (map_tm t) (map_sub s)
with map_compose (r : Sub K) s {struct r} : map_sub (compose r s) = compose (map_sub r) (map_sub s).
Proof.
  - destruct t as [i|D A r|k ix r]; cbn [subst_tm map_tm]; [apply map_at|now rewrite coh_image_subst, map_compose|]. now rewrite put_tm_subst, map_compose.
  - destruct r as [|r t]; cbn; [reflexivity|]. now rewrite map_subst_tm, map_compose.
Qed.
Lemma dim_subst {M} (A : Ty M) s : dim (subst_ty A s) = dim A.
Proof. induction A; cbn; auto. Qed.
Lemma map_subst A s : map_ty (subst_ty A s) = subst_ty (map_ty A) (map_sub s).
Proof.
  induction A as [|B IH t u|B IH t u|k ix r]; cbn [map_ty subst_ty]; rewrite ?IH, ?map_subst_tm; try reflexivity.
  - rewrite dim_subst. unfold directed. now destruct (reverse m (dim B)).
  - rewrite dim_subst. unfold directed_eqv. now destruct (reverse m (dim B)).
  - now rewrite put_ty_subst, map_compose.
Qed.

Lemma map_arrows A : has_arrows A = true -> has_arrows (map_ty A) = true. Proof. destruct A; cbn; try discriminate; auto. intros _. unfold directed. now destruct (reverse m (dim A)). Qed.
Lemma map_cells A : of_cells A = true -> of_cells (map_ty A) = true.
Proof. destruct A; cbn; try discriminate; auto; intros _; unfold directed, directed_eqv; now destruct (reverse m (dim A)). Qed.

Section Typed.
Context (S : table K) (T : table L).
(* A coherence goes to a term of the mapped type, at any arguments. *)
Hypothesis coherences : forall D A t u, pasting K S D = true -> pure_ctx D = true -> pure_ty (arr A t u) = true ->
  coherence_case K S D A t u || operation_case K S D A t u = true -> ok_ctx K S D -> ok_ty K S D (arr A t u) ->
  ok_ctx L T (map_ctx D) -> ok_ty L T (map_ctx D) (map_ty (arr A t u)) -> forall G s, ok_sub L T G s (map_ctx D) ->
  ok_tm L T G (coh_image m D (arr A t u) (map_ctx D) (map_ty (arr A t u)) s) (subst_ty (map_ty (arr A t u)) s).
(* Every image has the announced type, given that the mapped premises hold. *)
Hypothesis images : forall k ix r, term_rows K S k ix = Some r -> ok_all K S (given r) -> ok_all L T (map map_premise (given r)) ->
  { t & (tm_image m k ix (map_data ix) = Some (len (arity r), t)) * ok_tm L T (map_ctx (arity r)) t (map_ty (result r)) }%type.
Hypothesis type_images : forall k ix r, type_rows K S k ix = Some r -> ok_all K S (type_given r) -> ok_all L T (map map_premise (type_given r)) ->
  { A & (ty_image m k (map_data ix) = Some (len (type_arity r), A)) * ok_ty L T (map_ctx (type_arity r)) A }%type.

Fixpoint map_ok_ctx G (d : ok_ctx K S G) {struct d} : ok_ctx L T (map_ctx G)
with map_ok_ty G A (d : ok_ty K S G A) {struct d} : ok_ty L T (map_ctx G) (map_ty A)
with map_ok_tm G t A (d : ok_tm K S G t A) {struct d} : ok_tm L T (map_ctx G) (map_tm t) (map_ty A)
with map_ok_sub G s D (d : ok_sub K S G s D) {struct d} : ok_sub L T (map_ctx G) (map_sub s) (map_ctx D)
with map_ok_premise p (d : ok_premise K S p) {struct d} : ok_premise L T (map_premise p)
with map_ok_all ps (d : ok_all K S ps) {struct d} : ok_all L T (map map_premise ps).
Proof.
  - destruct d; cbn [map_ctx]; constructor; auto.
  - destruct d as [G|G A t u shape a b c|G A t u shape a b c|G k ix r s found all args]; cbn [map_ty].
    + constructor.
    + pose proof (map_arrows A shape) as shape'. pose proof (map_ok_ty _ _ a) as a'. pose proof (map_ok_tm _ _ _ b) as b'. pose proof (map_ok_tm _ _ _ c) as c'.
      unfold directed. destruct (reverse m (dim A)); now constructor.
    + pose proof (map_cells A shape) as shape'. pose proof (map_ok_ty _ _ a) as a'. pose proof (map_ok_tm _ _ _ b) as b'. pose proof (map_ok_tm _ _ _ c) as c'.
      unfold directed_eqv. destruct (reverse m (dim A)); now constructor.
    + pose proof (map_ok_all _ all) as all'. pose proof (map_ok_sub _ _ _ args) as args'.
      destruct (type_images k ix r found all all') as [A [image typed]]. rewrite image. pose proof (sub_scope L T _ _ _ args') as [_ length].
      cbn [put_ty]. rewrite length, map_len, Nat.eqb_refl. pose proof (ty_scope L T _ _ typed) as inside. rewrite map_len in inside. rewrite inside.
      cbn [andb]. inversion all' as [|? ? here]; subst. inversion here; subst. refine (ty_subst L T _ _ _ args' _ _ typed); apply (ctx_scope L T); assumption.
  - destruct d as [G i A found|G D A t u s ps pc pt side wd ty args|G k ix r s found all args].
    + constructor. now apply map_lookup.
    + rewrite map_subst. exact (coherences D A t u ps pc pt side wd ty (map_ok_ctx _ wd) (map_ok_ty _ _ ty) _ _ (map_ok_sub _ _ _ args)).
    + pose proof (map_ok_all _ all) as all'. pose proof (map_ok_sub _ _ _ args) as args'.
      destruct (images k ix r found all all') as [t [image typed]]. rewrite map_subst. cbn [map_tm]. rewrite image. pose proof (sub_scope L T _ _ _ args') as [_ length].
      cbn [put_tm]. rewrite length, map_len, Nat.eqb_refl. pose proof (tm_scope L T _ _ _ typed) as inside. rewrite map_len in inside. rewrite inside.
      cbn [andb]. inversion all' as [|? ? here]; subst. inversion here; subst. refine (tm_subst L T _ _ _ args' _ _ _ typed); apply (ctx_scope L T); assumption.
  - destruct d as [|G s D t A a b]; cbn [map_sub map_ctx]; constructor; [auto|]. rewrite <- map_subst. auto.
  - destruct d; cbn [map_premise]; constructor; auto.
  - destruct d; cbn [map]; constructor; auto.
Defined.
End Typed.

(* The usual case: directions are kept, and a coherence goes to a coherence *)
Section Straight.
Hypothesis kept : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Lemma map_pure_tm t : pure_tm t = true -> pure_tm (map_tm t) = true.
Proof.
  revert t. fix one 1. intros [i|D A s|k ix s]; cbn [pure_tm map_tm]; try discriminate; [reflexivity|]. rewrite to_coherence. cbn [pure_tm]. revert s. fix many 1.
  intros [|s t]; cbn; [reflexivity|]. intros [a b]%andb_true_iff. now rewrite (many s a), (one t b).
Qed.
Lemma map_pure_ty A : pure_ty A = true -> pure_ty (map_ty A) = true.
Proof. induction A; cbn [pure_ty map_ty]; try discriminate; [reflexivity|]. intros h. parts. rewrite kept. cbn. rewrite IHA, !map_pure_tm; auto. Qed.
Lemma map_pure_ctx G : pure_ctx G = true -> pure_ctx (map_ctx G) = true.
Proof. induction G; cbn; [reflexivity|]. intros h. parts. now rewrite IHG, map_pure_ty. Qed.
Context (S : table K) (T : table L).
Hypothesis same_pasting : forall D, deep_ctx D = true -> pasting K S D = true -> pasting L T (map_ctx D) = true.
Hypothesis same_side : forall D A t u, deep_ctx D = true -> deep_ty (arr A t u) = true ->
  coherence_case K S D A t u || operation_case K S D A t u = true ->
  coherence_case L T (map_ctx D) (map_ty A) (map_tm t) (map_tm u) || operation_case L T (map_ctx D) (map_ty A) (map_tm t) (map_tm u) = true.
Lemma straight_coherences D A t u : pasting K S D = true -> pure_ctx D = true -> pure_ty (arr A t u) = true ->
  coherence_case K S D A t u || operation_case K S D A t u = true -> ok_ctx K S D -> ok_ty K S D (arr A t u) ->
  ok_ctx L T (map_ctx D) -> ok_ty L T (map_ctx D) (map_ty (arr A t u)) -> forall G s, ok_sub L T G s (map_ctx D) ->
  ok_tm L T G (coh_image m D (arr A t u) (map_ctx D) (map_ty (arr A t u)) s) (subst_ty (map_ty (arr A t u)) s).
Proof.
  intros ps pc pt side wd ty wd' ty' G s args. pose proof (deep_ok_ctx S D wd pc) as dc. pose proof (deep_ok_ty S D _ ty pt) as dt.
  rewrite to_coherence. pose proof (map_pure_ty _ pt) as pt'. cbn [map_ty] in *. rewrite kept in *. cbn [directed] in *.
  apply ok_coh; auto. now apply map_pure_ctx.
Qed.
End Straight.
End Maps.

(* The usual image: the former itself, at the variables of its arity *)
Definition itself {L : Type} (T : table L) (k : L) (ix : Data L) : option (nat * Tm L) :=
  option_map (fun r => (len (arity r), former k ix (ids (len (arity r))))) (term_rows L T k ix).
Definition itself_type {L : Type} (T : table L) (k : L) (ix : Data L) : option (nat * Ty L) :=
  option_map (fun r => (len (type_arity r), tformer k ix (ids (len (type_arity r))))) (type_rows L T k ix).
Lemma itself_ok {L} (T : table L) k ix r : term_rows L T k ix = Some r -> ok_all L T (given r) ->
  { t & (itself T k ix = Some (len (arity r), t)) * ok_tm L T (arity r) t (result r) }%type.
Proof.
  intros found all. unfold itself. rewrite found. exists (former k ix (ids (len (arity r)))). split; [reflexivity|].
  rewrite <- (proj1 (subst_ids (len (arity r))) (result r)). apply (ok_former L T _ _ _ _ _ found all).
  apply ids_into; [auto|]. exact (fst (row_scope L T r all)).
Qed.
Lemma itself_type_ok {L} (T : table L) k ix r : type_rows L T k ix = Some r -> ok_all L T (type_given r) ->
  { A & (itself_type T k ix = Some (len (type_arity r), A)) * ok_ty L T (type_arity r) A }%type.
Proof.
  intros found all. unfold itself_type. rewrite found. exists (tformer k ix (ids (len (type_arity r)))). split; [reflexivity|].
  apply (ok_tformer L T _ _ _ _ _ found all). apply ids_into; [auto|]. exact (type_row_scope L T r all).
Qed.
Lemma map_given {K L} (m : @table_map K L) r : map (map_premise m) (given r) = given (map_row m r).
Proof. reflexivity. Qed.
Lemma map_type_given {K L} (m : @table_map K L) r : map (map_premise m) (type_given r) = type_given (map_type_row m r).
Proof. reflexivity. Qed.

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
