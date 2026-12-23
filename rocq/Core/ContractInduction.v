(* Induction on t ≡ u from the coherence rule of Core/Contract.v
   (spec chapter 3, Proposition 3.3.1).

   Θ is any context, a : B in it, and A a type of cells over Θ, y : B, c : a ≡ y,
   with any formers in it. From d : A[a, refl] the second form of the rule gives
   ind : A at any y, c. The entry c is contracted, and A becomes the type of d.
   The type of a generic cell, over that cell and its poles, is a pattern. Its
   comparison cell says that ind at a, refl is the pattern at d, which is the
   composite of the one cell d. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract.
Import ListNotations.

Section Contraction.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).

Lemma arguments_snoc (ts : list (Tm K)) t : arguments (ts ++ [t]) = sub_extend (arguments ts) t.
Proof. unfold arguments. now rewrite fold_left_app. Qed.
Lemma arguments_ids n (f : nat -> Tm K) : (forall i, i < n -> f i = var i) -> arguments (map f (seq 0 n)) = ids n.
Proof.
  induction n as [|n IH]; intros h; [reflexivity|]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc, IH by (intros; apply h; lia).
  now rewrite h by lia.
Qed.
Fixpoint numbered (G : Ctx K) : list (nat * Ty K) := match G with empty => [] | extend G A => numbered G ++ [(len G, A)] end.
Lemma numbered_length G : length (numbered G) = len G.
Proof. induction G; cbn [numbered len]; [reflexivity|]. rewrite length_app, IHG. cbn. lia. Qed.
Lemma context_numbered G : context (map snd (numbered G)) = G.
Proof. unfold context. induction G as [|G IH A]; [reflexivity|]. cbn [numbered]. rewrite map_app, fold_left_app, IH. reflexivity. Qed.
Lemma numbered_map f G : (forall i A, i < len G -> ty_in i A = true -> f A = A) -> ctx_in G = true ->
  map (fun e => (fst e, f (snd e))) (numbered G) = numbered G.
Proof.
  induction G as [|G IH A]; intros h inside; [reflexivity|]. cbn [ctx_in] in inside. parts. cbn [numbered len] in *. rewrite map_app, IH by (auto; intros; apply (h i); auto; lia).
  cbn. now rewrite (h (len G) A) by (auto; lia).
Qed.
Lemma numbered_below G : Forall (fun e => fst e < len G) (numbered G).
Proof.
  induction G as [|G IH A]; [constructor|]. cbn [numbered len]. apply Forall_app. split; [|repeat constructor; cbn; lia].
  eapply Forall_impl; [|exact IH]. cbn. lia.
Qed.
Lemma filter_below n es : Forall (fun e : nat * Ty K => fst e < n) es -> filter (fun e => negb (Nat.eqb n (fst e))) es = es.
Proof. induction 1 as [|e es below _ IH]; [reflexivity|]. cbn [filter]. destruct (Nat.eqb_spec n (fst e)); [lia|]. cbn. now rewrite IH. Qed.
Lemma place_app y es es' : place y (es ++ es') = if existsb (fun e : nat * Ty K => Nat.eqb y (fst e)) es then place y es else length es + place y es'.
Proof.
  induction es as [|[x A] es IH]; [reflexivity|]. cbn [app place existsb fst length]. rewrite (Nat.eqb_sym y x). destruct (Nat.eqb x y); [reflexivity|]. cbn [orb]. rewrite IH.
  now destruct (existsb _ es).
Qed.
Lemma numbered_not G i : len G <= i -> existsb (fun e => Nat.eqb i (fst e)) (numbered G) = false.
Proof.
  intros le. induction (numbered_below G) as [|e es b _ IH]; [reflexivity|]. cbn [existsb]. destruct (Nat.eqb_spec i (fst e)); [lia|exact IH].
Qed.
Lemma numbered_has G i : i < len G -> existsb (fun e => Nat.eqb i (fst e)) (numbered G) = true /\ place i (numbered G) = i.
Proof.
  induction G as [|G IH A]; cbn [len]; [lia|]. intros below. cbn [numbered]. rewrite existsb_app, place_app. cbn [existsb fst place].
  destruct (Nat.eq_dec i (len G)) as [->|other].
  - rewrite Nat.eqb_refl, numbered_length, numbered_not by lia. cbn. split; [reflexivity|lia].
  - destruct IH as [h p]; [lia|]. now rewrite h, p.
Qed.
Lemma numbered_lacks G i es : len G <= i -> place i (numbered G ++ es) = len G + place i es.
Proof. intros le. now rewrite place_app, numbered_length, numbered_not. Qed.
Lemma numbered_keeps G i es : i < len G -> place i (numbered G ++ es) = i.
Proof. intros below. rewrite place_app. destruct (numbered_has G i below) as [-> ->]. reflexivity. Qed.
Lemma names G : arguments (map (fun e => var (K := K) (fst e)) (numbered G)) = ids (len G).
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [numbered len ids]. rewrite map_app. cbn [map fst]. now rewrite arguments_snoc, IH. Qed.
Lemma run_leaves G ls : (forall i, i < len G -> label_at ls i = None) -> run refl_ G ls = Some {| kept := numbered G; image := ids (len G) |}.
Proof.
  induction G as [|G IH A]; intros none; [reflexivity|]. cbn [run len] in *. rewrite IH by (intros; apply none; lia). rewrite none by lia.
  cbn [take_entry leave kept image numbered ids]. now rewrite (proj1 (subst_ids (len G))).
Qed.
Lemma vars_in : (forall A n, ty_in n A = true -> is_in n (@ty_vars K A) = false) /\ (forall t n, tm_in n t = true -> is_in n (@tm_vars K t) = false) /\
  (forall s n, sub_in n s = true -> is_in n (@sub_vars K s) = false).
Proof.
  unfold is_in. apply syntax_ind; intros; cbn [ty_in tm_in sub_in ty_vars tm_vars sub_vars] in *; parts; rewrite ?existsb_app; try reflexivity;
    repeat match goal with H : forall n, _ -> _ = false |- _ => rewrite H by eassumption; clear H end; try reflexivity.
  cbn. apply Nat.ltb_lt in H. destruct (Nat.eqb_spec n i); [lia|reflexivity].
Qed.

(* In the order of Δ, the row has the contraction as it is computed. *)
Lemma vars_arguments xs : sub_vars (arguments (map var xs) : Sub K) = xs.
Proof. induction xs as [|x xs IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. cbn [sub_vars tm_vars]. now rewrite IH. Qed.
Lemma arguments_length (ts : list (Tm K)) : sub_len (arguments ts) = length ts.
Proof. induction ts as [|t ts IH] using rev_ind; [reflexivity|]. rewrite arguments_snoc, length_app. cbn. rewrite IH. lia. Qed.
Lemma run_names D ls : forall st, run refl_ D ls = Some st -> NoDup (map fst (kept st)) /\ Forall (fun e => fst e < len D) (kept st).
Proof.
  induction D as [|D IH A]; cbn [run len]; [intros st [= <-]; split; constructor|]. intros st h. destruct (run refl_ D ls) as [s0|]; [|discriminate]. destruct (IH s0 eq_refl) as [nd below].
  assert (more : Forall (fun e => fst e < S (len D)) (kept s0)) by (eapply Forall_impl; [|exact below]; cbn; lia).
  assert (leaves : forall T, leave s0 (len D) T = st -> NoDup (map fst (kept st)) /\ Forall (fun e => fst e < S (len D)) (kept st)).
  { intros T <-. cbn [leave kept]. rewrite map_app. split; [|apply Forall_app; split; [exact more|constructor; [cbn; lia|constructor]]].
    cbn [map fst]. apply NoDup_app; [exact nd|repeat constructor; intros []|]. intros y iny [<-|[]]. apply in_map_iff in iny as [e [e1 ine]]. rewrite Forall_forall in below. specialize (below e ine). lia. }
  assert (removes : forall y u B, (if is_kept s0 y && negb (is_in y (tm_vars u)) then Some (remove refl_ s0 (len D) y u B) else None) = Some st ->
    NoDup (map fst (kept st)) /\ Forall (fun e => fst e < S (len D)) (kept st)).
  { intros y u B. destruct (_ && _); [|discriminate]. intros [= <-]. cbn [remove kept]. rewrite map_map. cbn [fst]. split.
    - clear -nd. induction (kept s0) as [|e es IH]; [constructor|]. cbn [map] in nd. inversion nd as [|? ? no nd']; subst. cbn [filter]. destruct (negb _); [|auto]. cbn [map]. constructor; [|auto].
      intros i. apply no. apply in_map_iff in i as [e' [<- i]]. apply filter_In in i as [i _]. now apply in_map.
    - apply Forall_map. cbn [fst]. exact (incl_Forall (incl_filter _ _) more). }
  unfold take_entry in h. set (T := subst_ty A (image s0)) in h. clearbody T.
  destruct (label_at ls (len D)) as [[| | |[|]]|]; try discriminate; destruct T as [|B t u|B t u|]; try discriminate; try (injection h as h; exact (leaves _ h)).
  - destruct u as [y| |]; try discriminate. exact (removes _ _ _ h).
  - destruct t as [y| |]; try discriminate. exact (removes _ _ _ h).
Qed.
Lemma contraction_names D ls G k l : contraction cell D ls = Some (G, k, l) -> exists xs, l = arguments (map (var (K := K)) xs) /\ NoDup xs /\ len G = length xs.
Proof.
  unfold contraction, contract. destruct (run refl_ D ls) as [st|] eqn:e; [|discriminate]. intros [= <- <- <-]. exists (map fst (kept st)). destruct (run_names D ls st e) as [nd _].
  split; [now rewrite map_map|]. split; [exact nd|]. rewrite length_map. generalize (kept st) as es. intros es.
  assert (all : forall As : list (Ty K), len (context As) = length As).
  { induction As as [|A As IH] using rev_ind; [reflexivity|]. unfold context in *. rewrite fold_left_app, length_app. cbn. rewrite IH. lia. }
  now rewrite all, length_map.
Qed.
Lemma index_in_seq xs : NoDup xs -> map (fun y => index_in y xs) xs = seq 0 (length xs).
Proof.
  induction 1 as [|x xs no nd IH]; [reflexivity|]. cbn [map length seq index_in]. rewrite Nat.eqb_refl. f_equal. rewrite <- seq_shift, <- IH, map_map. apply map_ext_in.
  intros y here. destruct (Nat.eqb_spec x y) as [->|_]; [contradiction|reflexivity].
Qed.
Lemma same_order same (name_refl : forall k, same k k = true) D ls G k l : contraction cell D ls = Some (G, k, l) ->
  reordered same l l = true /\ compose k (reordering l l) = k /\ len G = sub_len l.
Proof.
  intros c. destruct (contraction_names _ _ _ _ _ c) as [xs [-> [nd e]]]. unfold reordered, reordering. rewrite vars_arguments, (proj1 (proj2 (proj2 (proj2 (eqb_refl K same name_refl))))), Nat.eqb_refl. split; [|split].
  - cbn [andb]. apply forallb_forall. intros y here. unfold is_in. apply existsb_exists. exists y. split; [exact here|apply Nat.eqb_refl].
  - rewrite <- (map_map (fun y => index_in y xs) var), index_in_seq by exact nd. rewrite arguments_ids by reflexivity. apply (subst_ids (length xs)).
  - now rewrite e, arguments_length, length_map.
Qed.
Lemma plain_row_with same (name_refl : forall k, same k k = true) extra accept D ls A G k l : contraction cell D ls = Some (G, k, l) ->
  coh_rows_with cell same extra accept plain_name (index D ls A G (subst_ty A k) l) =
  if mixed_ctx_with cell same extra D && (mixed_ctx_with cell same extra G && (mixed_ty_with cell same extra A && accept G (subst_ty A k))) then Some {| premises := [is_sub G k D]; arity := D; result := A |} else None.
Proof.
  intros c. destruct (same_order same name_refl _ _ _ _ _ c) as [e1 [e2 e3]]. unfold index. cbn [coh_rows_with]. rewrite c, e1, e2, e3, Nat.eqb_refl, (proj1 (eqb_refl K same name_refl)). reflexivity.
Qed.
Lemma plain_row same (name_refl : forall k, same k k = true) accept D ls A G k l : contraction cell D ls = Some (G, k, l) ->
  coh_rows_with cell same (fun _ => false) accept plain_name (index D ls A G (subst_ty A k) l) =
  if mixed_ctx cell same D && (mixed_ctx cell same G && (mixed_ty cell same A && accept G (subst_ty A k))) then Some {| premises := [is_sub G k D]; arity := D; result := A |} else None.
Proof. intros c. rewrite (plain_row_with same name_refl _ _ _ _ _ _ _ _ c), !mixed_none_ctx, mixed_none_ty. reflexivity. Qed.

(* Θ, y : B, c : a ≡ y, d : A[a, refl] *)
Definition start (P : Ctx K) (B : Ty K) (a : Tm K) : Sub K := sub_extend (sub_extend (ids (len P)) a) (refl_ B a).
Definition ind_ctx P B a A : Ctx K := extend (motive_ctx P B a) (subst_ty A (start P B a)).
Definition ind_labels (P : Ctx K) : labels := [(S (len P), gone true)].
Context (P : Ctx K) (B : Ty K) (a : Tm K) (A : Ty K) (inP : ctx_in P = true) (inB : ty_in (len P) B = true) (ina : tm_in (len P) a = true)
  (inr : tm_in (len P) (refl_ B a) = true) (inA : ty_in (S (S (len P))) A = true).
Local Notation n := (len P).
Lemma fixed s : (forall A : Ty K, ty_in n A = true -> subst_ty A (sub_extend (ids n) s) = A) /\ (forall t : Tm K, tm_in n t = true -> subst_tm t (sub_extend (ids n) s) = t).
Proof.
  split; intros x inside; [rewrite (proj1 unused)|rewrite (proj1 (proj2 unused))]; rewrite ?ids_len; auto; apply (subst_ids n).
Qed.
Theorem contraction_ind : contraction cell (ind_ctx P B a A) (ind_labels P) =
  Some (extend P (subst_ty A (start P B a)), sub_extend (start P B a) (var n), sub_extend (ids n) (var (S (S n)))).
Proof.
  assert (inA0 : ty_in n (subst_ty A (start P B a)) = true).
  { apply (subst_in n); unfold start; cbn [sub_len sub_in]; [now rewrite ids_len|]. now rewrite ids_in, ina, inr. }
  unfold contraction, contract, ind_ctx, motive_ctx. cbn [run len].
  assert (none : forall i, i <> S n -> label_at (ind_labels P) i = None) by (intros i other; unfold label_at, ind_labels; cbn; destruct (Nat.eqb_spec i (S n)); [lia|reflexivity]).
  rewrite run_leaves by (intros; apply none; lia). cbn [take_entry]. rewrite (none n) by lia. cbn [take_entry leave kept image].
  replace (label_at (ind_labels P) (S n)) with (Some (gone true)) by (unfold label_at, ind_labels; cbn; now rewrite Nat.eqb_refl).
  rewrite !(proj1 (subst_ids n)). change (sub_extend (ids n) (var n)) with (@ids K (S n)). rewrite (proj1 (subst_ids (S n))). cbn [take_entry].
  assert (has : forall im, is_kept {| kept := numbered P ++ [(n, B)]; image := im |} n = true).
  { intros im. unfold is_kept. cbn [kept]. rewrite existsb_app. cbn. rewrite Nat.eqb_refl. apply orb_true_r. }
  unfold leave at 1 2. cbn [kept image].
  rewrite has, (proj1 (proj2 vars_in) a n ina). cbn [negb andb].
  assert (one : set_var (S n) n a = sub_extend (ids n) a).
  { unfold set_var. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc, Nat.eqb_refl, arguments_ids; [reflexivity|]. intros i below. destruct (Nat.eqb_spec i n); [lia|reflexivity]. }
  unfold remove. rewrite one. cbn [kept image]. rewrite (proj1 (fixed a) B inB), filter_app, (filter_below n) by apply numbered_below.
  cbn [filter fst]. rewrite Nat.eqb_refl. cbn [negb]. rewrite app_nil_r, (numbered_map (fun T => subst_ty T (sub_extend (ids n) a))).
  2: { intros i A' below inside. apply (fixed a). apply (proj1 (in_more i n ltac:(lia))). exact inside. }
  2: exact inP.
  cbn [ids compose subst_tm]. rewrite (proj2 (proj2 unused)) by (rewrite ids_len; now apply ids_in). rewrite (proj2 (proj2 (subst_ids n))).
  replace (sub_lookup (sub_extend (ids n) a) n) with a by (cbn [sub_lookup]; now rewrite ids_len, Nat.eqb_refl).
  cbn [take_entry]. rewrite (none (S (S n))) by lia. cbn [take_entry leave kept image].
  change (sub_extend (sub_extend (ids n) a) (refl_ B a)) with (start P B a). set (A0 := subst_ty A (start P B a)) in *.
  replace (subst_ty A0 (start P B a)) with A0.
  2: { symmetry. unfold start. rewrite (proj1 unused); [now apply (fixed a)|]. cbn [sub_len]. rewrite ids_len. exact (proj1 (in_more n (S n) ltac:(lia)) _ inA0). }
  assert (new : forall x y, arguments (map (fun i => var (place i (numbered P ++ [(S (S n), A0)]))) (seq 0 n) ++ [x; y; var (place (S (S n)) (numbered P ++ [(S (S n), A0)]))])
     = sub_extend (sub_extend (sub_extend (ids n) x) y) (var (K := K) n)).
  { intros x y. change [x; y; ?z] with ([x] ++ [y] ++ [z]). rewrite !app_assoc, !arguments_snoc, arguments_ids by (intros; now rewrite numbered_keeps).
    rewrite numbered_lacks by lia. cbn [place]. rewrite Nat.eqb_refl. now rewrite Nat.add_0_r. }
  rewrite !seq_S, !map_app. cbn [map plus]. rewrite <- !app_assoc. cbn [app]. rewrite new. set (x := var (place n _)). set (y := var (place (S n) _)).
  assert (keeps : forall A, ty_in n A = true -> subst_ty A (sub_extend (sub_extend (sub_extend (ids n) x) y) (var n)) = A).
  { intros A' inside. rewrite !(proj1 unused); [apply (subst_ids n)|..]; cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more n _ _) _ inside); lia. }
  set (new_ := sub_extend (sub_extend (sub_extend (ids n) x) y) (var n)) in *.
  assert (same : map (fun e => subst_ty (snd e) new_) (numbered P) = map snd (numbered P)).
  { rewrite <- (numbered_map (fun T => subst_ty T new_) P) at 2; [now rewrite map_map| |exact inP].
    intros i A' below inside. apply keeps. apply (proj1 (in_more i n ltac:(lia))). exact inside. }
  rewrite same. cbn [snd fst]. rewrite (keeps A0 inA0). unfold context at 1. rewrite fold_left_app. fold (context (map snd (numbered P))). rewrite context_numbered.
  cbn [fold_left]. unfold start. cbn [compose subst_tm].
  assert (keep_tm : forall t : Tm K, tm_in n t = true -> subst_tm t new_ = t).
  { intros t inside. unfold new_. rewrite !(proj1 (proj2 unused)); [apply (subst_ids n)|..]; cbn [sub_len]; rewrite ids_len; refine (proj1 (proj2 (in_more n _ _)) _ inside); lia. }
  rewrite (keep_tm a ina), (keep_tm _ inr). unfold new_ at 1. rewrite !ids_past by (cbn [sub_len]; rewrite ids_len; lia). rewrite (proj2 (proj2 (subst_ids n))).
  replace (sub_lookup new_ (S (S n))) with (var (K := K) n) by (unfold new_; cbn [sub_lookup sub_len]; now rewrite ids_len, Nat.eqb_refl).
  rewrite arguments_snoc, names. reflexivity.
Qed.
End Contraction.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Local Notation via := (via cell).

(* The generic cell of the shape of A, with its poles *)
Definition disk (A : Ty K) : Ctx K := extend (poles A) (generic A).
Definition top (A : Ty K) : Tm K := var (len (poles A)).
Definition pattern (A : Ty K) : Tm K := coh_ cell (disk A) (generic A) (ids (len (disk A))).
(* What is asked of a shape: refl at the generic cell, and the pattern "a cell of
   the type of the generic cell". Both are closed facts, decided by the checker. *)
Definition refl_good (A : Ty K) : Type := ok_tm (disk A) (refl_ (generic A) (top A)) (eqv (generic A) (top A) (top A)).
Definition pattern_good (A : Ty K) : Type := (is_pattern cell (same_name K T) (disk A) (pattern A) = true) * ok_tm (disk A) (pattern A) (generic A).

Lemma generic_dim A : dim (generic A) = @dim K A.
Proof. unfold generic. induction A as [|B IH t u|B IH t u|]; cbn; [reflexivity| | |reflexivity]; destruct (sphere B) as [[P G] s]; cbn in *; now rewrite IH. Qed.
Lemma coherence_subst r D A (s q : Sub K) : subst_tm (coherence cell r D A s) q = coherence cell r D A (compose s q).
Proof. unfold coherence. now destruct (contract r D (labels_for r D)) as [[[? ?] ?]|]. Qed.
Lemma refl_generic A a : compose (ids (len (poles A))) (boundary A) = boundary A -> subst_tm (refl_ (generic A) (top A)) (sub_extend (boundary A) a) = refl_ A a.
Proof.
  intros b. unfold Contract.refl_. cbn [refl_at]. rewrite coherence_subst, generic_dim. destruct (generic_shape A) as [-> [-> ->]].
  cbn [compose subst_tm]. f_equal. f_equal; [|unfold top; apply sub_last; rewrite <- b, compose_len; apply ids_len].
  rewrite ids_past, b; [reflexivity|]. rewrite <- b, compose_len, ids_len. lia.
Qed.
Lemma refl_typed G A a : of_cells A = true -> refl_good A -> ok_ctx G -> ok_ty G A -> ok_tm G a A -> ok_tm G (refl_ A a) (eqv A a a).
Proof.
  intros cells good wf ty da. destruct (sphere_ok T G A cells ty) as [[[wP tP] bP] back]. pose proof (sub_length T _ _ _ bP) as L.
  assert (into : ok_sub G (sub_extend (boundary A) a) (disk A)) by (constructor; [exact bP|now rewrite back]).
  assert (wD : ok_ctx (disk A)) by now constructor.
  pose proof (tm_subst K T _ _ _ into (ctx_scope K T _ wD) _ _ good) as moved. rewrite refl_generic in moved by (rewrite <- L; apply compose_ids).
  cbn [subst_ty] in moved. unfold top in moved. cbn [subst_tm] in moved. rewrite (sub_last _ _ _ L) in moved.
  rewrite (proj1 unused) in moved by (rewrite L; exact (ty_scope K T _ _ tP)). now rewrite back in moved.
Qed.
Lemma sphere_subst A s : poles (subst_ty A s) = @poles K A /\ generic (subst_ty A s) = @generic K A.
Proof.
  unfold poles, generic. induction A as [|B IH t u|B IH t u|]; cbn [subst_ty sphere]; auto; destruct (sphere B) as [[P G] r], (sphere (subst_ty B s)) as [[P' G'] r']; cbn in *;
    destruct IH as [-> ->]; now split.
Qed.

Context (P : Ctx K) (B : Ty K) (a : Tm K) (A : Ty K).
Hypothesis wP : ok_ctx P. Hypothesis cB : of_cells B = true. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Hypothesis cA : of_cells A = true. Hypothesis sA : is_star A = false. Hypothesis dA : ok_ty (motive_ctx P B a) A.
Hypothesis goodB : refl_good B. Hypothesis goodA : pattern_good A.
Local Notation n := (len P).
Local Notation D := (ind_ctx cell P B a A).
Definition base_ty : Ty K := subst_ty A (start cell P B a).
Definition ind (co : bool) (s : Sub K) : Tm K := via co D (ind_labels P) A (disk A) (generic A) (sub_extend (boundary base_ty) (var n)) s.

Lemma start_ok : ok_sub P (start cell P B a) (motive_ctx P B a).
Proof.
  apply motive_sub; rewrite ?(proj1 (subst_ids n)), ?(proj1 (proj2 (subst_ids n))); auto; [now apply ids_into|]. now apply refl_typed.
Qed.
Lemma wM : ok_ctx (motive_ctx P B a). Proof. now apply motive_ok. Qed.
Lemma base_ok : ok_ty P base_ty. Proof. exact (ty_subst K T _ _ _ start_ok (ctx_scope K T _ wM) _ dA). Qed.
Lemma wD0 : ok_ctx (extend P base_ty). Proof. constructor; [exact wP|exact base_ok]. Qed.
Lemma contracted : contraction cell D (ind_labels P) = Some (extend P base_ty, sub_extend (start cell P B a) (var n), sub_extend (ids n) (var (S (S n)))).
Proof.
  apply contraction_ind; [exact (ctx_scope K T _ wP)|exact (ty_scope K T _ _ dB)|exact (tm_scope K T _ _ _ da)| |exact (ty_scope K T _ _ dA)].
  exact (tm_scope K T _ _ _ (refl_typed _ _ _ cB goodB wP dB da)).
Qed.
Lemma start_length : sub_len (start cell P B a) = S (S n).
Proof. unfold start. cbn [sub_len]. now rewrite ids_len. Qed.
Lemma kappa_ok : ok_sub (extend P base_ty) (sub_extend (start cell P B a) (var n)) D.
Proof.
  unfold ind_ctx. fold base_ty. constructor; [exact (wk_sub_any T P base_ty _ _ wP wM start_ok)|].
  replace (subst_ty base_ty (start cell P B a)) with base_ty; [apply last_ok|].
  pose proof (ty_scope K T _ _ base_ok) as inside. unfold start. rewrite !(proj1 unused); [symmetry; apply (subst_ids n)|..]; cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more n _ _) _ inside); lia.
Qed.
Lemma ind_ctx_ok : ok_ctx D.
Proof.
  constructor; [exact wM|]. fold base_ty. unfold motive_ctx.
  assert (w1 : ok_ctx (extend P B)) by now constructor. apply wk_ty; [exact w1|]. apply wk_ty; [exact wP|exact base_ok].
Qed.
Lemma kappa_type : subst_ty A (sub_extend (start cell P B a) (var n)) = base_ty.
Proof. rewrite (proj1 unused); [reflexivity|]. rewrite start_length. exact (ty_scope K T _ _ dA). Qed.
Lemma rho_ok : ok_sub (extend P base_ty) (sub_extend (boundary base_ty) (var n)) (disk A) * (subst_ty (generic A) (sub_extend (boundary base_ty) (var n)) = base_ty).
Proof.
  assert (cells : of_cells base_ty = true) by (unfold base_ty; now rewrite of_cells_subst).
  destruct (sphere_ok T P base_ty cells base_ok) as [[[w t] b] back]. destruct (sphere_subst A (start cell P B a)) as [e1 e2]. fold base_ty in e1, e2.
  rewrite e1 in w, t, b. rewrite e2 in t, back. pose proof (sub_length T _ _ _ b) as L. split.
  - unfold disk. constructor; [now apply wk_sub_any|]. rewrite back. apply last_ok.
  - rewrite (proj1 unused); [exact back|]. rewrite L. exact (ty_scope K T _ _ t).
Qed.
Lemma ind_row co : term_rows K T (cell (via_name co)) (via_ix D (ind_labels P) A (extend P base_ty) (disk A) (generic A) (pattern A) (sub_extend (boundary base_ty) (var n))) =
  Some (let k := sub_extend (start cell P B a) (var n) in let r := sub_extend (boundary base_ty) (var n) in
    let given := [is_ty D A; is_sub (extend P base_ty) k D; is_sub (extend P base_ty) r (disk A); is_tm (disk A) (pattern A) (generic A)] in
    if co then {| premises := given; arity := extend P base_ty; result := eqv base_ty (ind false k) (subst_tm (pattern A) r) |}
    else {| premises := given; arity := D; result := A |}).
Proof.
  assert (not_star : eqb_ty K (same_name K T) A star = false) by (now destruct A).
  rewrite rows. unfold via_ix. cbn [coh_rows coh_rows_with]. rewrite contracted, (proj1 (proj2 (proj2 (eqb_refl K (same_name K T) name_refl)))), kappa_type, (snd rho_ok),
    (proj1 (eqb_refl K (same_name K T) name_refl)), cA, not_star, (fst goodA). cbn [andb negb]. unfold ind, Contract.via. rewrite contracted. reflexivity.
Qed.
Lemma given_ok : ok_all K T [is_ty D A; is_sub (extend P base_ty) (sub_extend (start cell P B a) (var n)) D;
  is_sub (extend P base_ty) (sub_extend (boundary base_ty) (var n)) (disk A); is_tm (disk A) (pattern A) (generic A)].
Proof.
  destruct (sphere_ok T _ A cA dA) as [[[w t] _] _]. assert (wd : ok_ctx (disk A)) by now constructor.
  apply ok_and; [constructor; [exact ind_ctx_ok|unfold ind_ctx; apply wk_ty; [exact wM|exact dA]]|].
  apply ok_and; [constructor; [exact wD0|exact kappa_ok]|].
  apply ok_and; [constructor; [exact wD0|exact (fst rho_ok)]|].
  apply ok_and; [constructor; [exact wd|exact (snd goodA)]|constructor].
Qed.
(* Induction: from d : A[a, refl] a term of A, at any arguments for Θ, y, c *)
Theorem ind_ok G s : ok_sub G s D -> ok_tm G (ind false s) (subst_ty A s).
Proof.
  intros args. unfold ind, Contract.via. rewrite contracted. eapply (by_row T); [exact (ind_row false)|..]; cbn [arity result premises]; [|exact ind_ctx_ok|exact given_ok|exact args|reflexivity].
  unfold ind_ctx. apply wk_ty; [exact wM|exact dA].
Qed.
(* At y := a, c := refl it is joined to the pattern at d *)
Theorem ind_at_base G s : ok_sub G s (extend P base_ty) ->
  ok_tm G (ind true s) (subst_ty (eqv base_ty (ind false (sub_extend (start cell P B a) (var n))) (subst_tm (pattern A) (sub_extend (boundary base_ty) (var n)))) s).
Proof.
  intros args. unfold ind at 1, Contract.via. rewrite contracted. eapply (by_row T); [exact (ind_row true)|..]; cbn [arity result premises]; [|exact wD0|exact given_ok|exact args|reflexivity].
  constructor.
  - unfold base_ty. now rewrite of_cells_subst.
  - apply wk_ty; [exact wP|exact base_ok].
  - rewrite <- kappa_type at 2. apply ind_ok. exact kappa_ok.
  - destruct (sphere_ok T _ A cA dA) as [[[w t] _] _]. assert (wd : ok_ctx (disk A)) by now constructor.
    pose proof (tm_subst K T _ _ _ (fst rho_ok) (ctx_scope K T _ wd) _ _ (snd goodA)) as moved. now rewrite (snd rho_ok) in moved.
Qed.
End Typed.

(* The shapes of types of cells: m levels of →, then k levels of ≡. The two
   closed facts above are about the shape only. *)
Section Shapes.
Context {K : Type}.
Fixpoint arrows (m : nat) : Ty K := match m with 0 => star | S m => arr (arrows m) (var (m + m)) (var (S (m + m))) end.
Fixpoint shape (m k : nat) : Ty K := match k with 0 => arrows m | S k => eqv (shape m k) (var ((m + k) + (m + k))) (var (S ((m + k) + (m + k)))) end.
Lemma arrows_shape (A : Ty K) : all_arrows A = true -> exists m, generic A = arrows m /\ dim A = m /\ len (poles A) = m + m.
Proof.
  unfold generic, poles. induction A as [|B IH t u|B IH t u|]; cbn [all_arrows]; try discriminate; intros all; [now exists 0|].
  destruct (IH all) as (m & g & d & l). exists (S m). cbn [sphere dim]. destruct (sphere B) as [[P G] s]. cbn [fst snd] in *. cbn [arrows len]. rewrite g, d, l. repeat split. lia.
Qed.
Lemma has_shape (T : table K) G (A : Ty K) : of_cells A = true -> ok_ty K T G A -> exists m k, generic A = shape m k /\ dim A = m + k /\ len (poles A) = (m + k) + (m + k).
Proof.
  induction A as [|B IH t u|B IH t u|]; cbn [of_cells]; try discriminate; intros cells d.
  - now exists 0, 0.
  - destruct (arrows_shape (arr B t u)) as (m & g & e & l); [inversion d; subst; exact (arrows_below T G B ltac:(assumption) ltac:(assumption))|]. exists m, 0. rewrite !Nat.add_0_r. auto.
  - inversion d; subst. destruct IH as (m & k & g & e & l); [now destruct B|assumption|]. exists m, (S k). revert g e l. unfold generic, poles. cbn [sphere dim]. destruct (sphere B) as [[P H] s]. cbn [fst snd].
    intros -> -> l. cbn [shape len]. rewrite l. repeat split; lia.
Qed.
Lemma shape_facts (cell : coh_name -> K) (T : table K) (A : Ty K) : (refl_good cell T (generic A) -> refl_good cell T A) * (pattern_good cell T (generic A) -> pattern_good cell T A).
Proof.
  unfold refl_good, pattern_good, pattern, disk, top. destruct (generic_shape A) as [-> [-> _]]. now split.
Qed.
End Shapes.
