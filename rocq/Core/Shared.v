(* The checker for shared terms: a certificate lists each context, type, term and
   head once, by reference to earlier rows, and then the order in which to check
   them. A term that occurs many times is checked once in each context where it
   is used, and the premises of a former once for each index.

   The certificate is not trusted. Whatever it says, an accepted claim is a
   derivation of Core/Typing.v (run_sound), in any table. With definitions,
   each body is a claim over the definitions before it, and the accepted list is
   one of Core/Registry.v (check_certificate_sound). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.Definitions Core.Registry.
Import ListNotations.
Local Notation "'do' x <- e ; f" := (match e with Datatypes.Some x => f | Datatypes.None => Datatypes.None end) (at level 200, x name, f at level 200).

(* Rows are numbered from 1. Lists of arguments are written last first, as substitutions are. *)
Definition ref := positive.
Section Rows.
Context {K : Type}.
Inductive part := p_ctx (c : ref) (ls : labels) | p_ty (a : ref) | p_tm (t : ref) | p_sub (ts : list ref).
Inductive row_ :=
| r_empty | r_extend (c a : ref)
| r_star | r_arr (a t u : ref) | r_eqv (a t u : ref)
| r_var (i : nat)
| r_coh (c a : ref)                       (* the head of a coherence: context and type *)
| r_former (k : K) (pts : list part)       (* the head of a former: name and index *)
| r_tformer (k : K) (pts : list part)      (* the head of a declared type *)
| r_app (h : ref) (args : list ref).      (* a head at arguments: a term, or a declared type *)
Inductive entry :=
| e_ctx (G : Ctx K) | e_ty (A : Ty K) | e_tm (t : Tm K)
| e_coh (D : Ctx K) (A : Ty K) | e_former (k : K) (d : Data K) | e_tformer (k : K) (d : Data K).
Definition store := PositiveMap.t (row_ * entry).
Definition at_ (st : store) (n : ref) : option entry := option_map snd (PositiveMap.find n st).
Definition ctx_at st n := match at_ st n with Some (e_ctx G) => Some G | _ => None end.
Definition ty_at st n := match at_ st n with Some (e_ty A) => Some A | _ => None end.
Definition tm_at st n := match at_ st n with Some (e_tm t) => Some t | _ => None end.
Fixpoint args_at st (ts : list ref) : option (Sub K) := match ts with
  | [] => Some sub_empty | t :: ts => do s <- args_at st ts; do t <- tm_at st t; Some (sub_extend s t) end.
Fixpoint data_at st (pts : list part) : option (Data K) := match pts with
  | [] => Some d_nil
  | p :: pts => do d <- data_at st pts; match p with
      | p_ctx c ls => do G <- ctx_at st c; Some (d_ctx G ls d)
      | p_ty a => do A <- ty_at st a; Some (d_ty A d)
      | p_tm t => do t <- tm_at st t; Some (d_tm t d)
      | p_sub ts => do s <- args_at st ts; Some (d_sub s d) end end.
Definition eval st (r : row_) : option entry := match r with
  | r_empty => Some (e_ctx empty)
  | r_extend c a => do G <- ctx_at st c; do A <- ty_at st a; Some (e_ctx (extend G A))
  | r_star => Some (e_ty star)
  | r_arr a t u => do A <- ty_at st a; do t <- tm_at st t; do u <- tm_at st u; Some (e_ty (arr A t u))
  | r_eqv a t u => do A <- ty_at st a; do t <- tm_at st t; do u <- tm_at st u; Some (e_ty (eqv A t u))
  | r_var i => Some (e_tm (var i))
  | r_coh c a => do D <- ctx_at st c; do A <- ty_at st a; Some (e_coh D A)
  | r_former k pts => do d <- data_at st pts; Some (e_former k d)
  | r_tformer k pts => do d <- data_at st pts; Some (e_tformer k d)
  | r_app h ts => do s <- args_at st ts; match at_ st h with
      | Some (e_coh D A) => Some (e_tm (coh D A s))
      | Some (e_former k d) => Some (e_tm (former k d s))
      | Some (e_tformer k d) => Some (e_ty (tformer k d s))
      | _ => None end end.
Fixpoint read_from (n : ref) st (rs : list row_) : option store := match rs with
  | [] => Some st
  | r :: rs => match PositiveMap.find n st with Some _ => None | None =>
      do e <- eval st r; read_from (Pos.succ n) (PositiveMap.add n (r, e) st) rs end end.
Definition read := read_from 1%positive (PositiveMap.empty _).

(* Every entry is the value of its row. *)
Definition consistent (st : store) := forall n r e, PositiveMap.find n st = Some (r, e) -> eval st r = Some e.
Definition more (old new : store) := forall n v, PositiveMap.find n old = Some v -> PositiveMap.find n new = Some v.
Section More.
Context (old new : store) (grows : more old new).
Lemma at_more n e : at_ old n = Some e -> at_ new n = Some e.
Proof. unfold at_. destruct (PositiveMap.find n old) as [v|] eqn:here; [|discriminate]. now rewrite (grows n v here). Qed.
Ltac by_at := intros n v; unfold ctx_at, ty_at, tm_at; destruct (at_ old n) as [e|] eqn:here; [|discriminate]; now rewrite (at_more n e here).
Lemma ctx_more : forall n G, ctx_at old n = Some G -> ctx_at new n = Some G. Proof. by_at. Qed.
Lemma ty_more : forall n A, ty_at old n = Some A -> ty_at new n = Some A. Proof. by_at. Qed.
Lemma tm_more : forall n t, tm_at old n = Some t -> tm_at new n = Some t. Proof. by_at. Qed.
Ltac follow := repeat match goal with
  | |- context [ctx_at old ?n] => let e := fresh in destruct (ctx_at old n) eqn:e; [rewrite (ctx_more _ _ e)|discriminate]
  | |- context [ty_at old ?n] => let e := fresh in destruct (ty_at old n) eqn:e; [rewrite (ty_more _ _ e)|discriminate]
  | |- context [tm_at old ?n] => let e := fresh in destruct (tm_at old n) eqn:e; [rewrite (tm_more _ _ e)|discriminate] end.
Lemma args_more ts : forall s, args_at old ts = Some s -> args_at new ts = Some s.
Proof.
  induction ts as [|t ts IH]; intros s; cbn [args_at]; [auto|]. destruct (args_at old ts) as [r|]; [|discriminate].
  rewrite (IH r eq_refl). follow. auto.
Qed.
Lemma data_more pts : forall d, data_at old pts = Some d -> data_at new pts = Some d.
Proof.
  induction pts as [|p pts IH]; intros s; cbn [data_at]; [auto|]. destruct (data_at old pts) as [r|]; [|discriminate].
  rewrite (IH r eq_refl). destruct p; follow; auto. destruct (args_at old ts) as [q|] eqn:e; [|discriminate]. now rewrite (args_more _ _ e).
Qed.
Lemma eval_more r e : eval old r = Some e -> eval new r = Some e.
Proof.
  destruct r; cbn [eval]; follow; auto.
  1,2: destruct (data_at old pts) as [d|] eqn:here; [|discriminate]; now rewrite (data_more _ _ here).
  destruct (args_at old args) as [s|] eqn:here; [|discriminate]. rewrite (args_more _ _ here).
  destruct (at_ old h) as [v|] eqn:head; [|discriminate]. now rewrite (at_more _ _ head).
Qed.
End More.
Lemma read_from_consistent rs : forall n st st', read_from n st rs = Some st' -> consistent st -> consistent st'.
Proof.
  induction rs as [|r rs IH]; intros n st st'; cbn [read_from]; [intros [= <-]; auto|].
  destruct (PositiveMap.find n st) eqn:free; [discriminate|]. destruct (eval st r) as [e|] eqn:value; [|discriminate].
  intros rest old. apply (IH _ _ _ rest).
  assert (grows : more st (PositiveMap.add n (r, e) st)).
  { intros m v here. destruct (Pos.eq_dec n m) as [<-|other]; [congruence|]. now rewrite PositiveMap.gso by congruence. }
  intros m r' e' here. destruct (Pos.eq_dec n m) as [<-|other].
  - rewrite PositiveMap.gss in here. injection here as <- <-. exact (eval_more _ _ grows _ _ value).
  - rewrite PositiveMap.gso in here by congruence. exact (eval_more _ _ grows _ _ (old m r' e' here)).
Qed.
Lemma read_consistent rs st : read rs = Some st -> consistent st.
Proof. intros all. apply (read_from_consistent _ _ _ _ all). intros n r e here. rewrite PositiveMap.gempty in here. discriminate. Qed.
End Rows.
Arguments row_ : clear implicits. Arguments entry : clear implicits. Arguments store : clear implicits.

(* What has been checked: contexts, heads, types in a context, and terms in a
   context with their type. *)
Record checked := {
  ctxs : PositiveMap.t unit; heads : PositiveMap.t unit;
  tys : PositiveMap.t (PositiveMap.t unit); tms : PositiveMap.t (PositiveMap.t ref) }.
Definition nothing := {| ctxs := PositiveMap.empty _; heads := PositiveMap.empty _; tys := PositiveMap.empty _; tms := PositiveMap.empty _ |}.
Section Two.
Context {V : Type}.
Definition get2 (m : PositiveMap.t (PositiveMap.t V)) c n := match PositiveMap.find c m with Some l => PositiveMap.find n l | None => None end.
Definition put2 (m : PositiveMap.t (PositiveMap.t V)) c n v :=
  PositiveMap.add c (PositiveMap.add n v (match PositiveMap.find c m with Some l => l | None => PositiveMap.empty V end)) m.
Lemma get_put2 m c n v c' n' v' : get2 (put2 m c n v) c' n' = Some v' -> {c = c' /\ n = n' /\ v = v'} + {get2 m c' n' = Some v'}.
Proof.
  unfold get2, put2. destruct (Pos.eq_dec c c') as [<-|other].
  - rewrite PositiveMap.gss. destruct (Pos.eq_dec n n') as [<-|other].
    + rewrite PositiveMap.gss. intros [= <-]. auto.
    + rewrite PositiveMap.gso by congruence. destruct (PositiveMap.find c m); [auto|]. rewrite PositiveMap.gempty. discriminate.
  - rewrite PositiveMap.gso by congruence. auto.
Qed.
Lemma get_put (m : PositiveMap.t V) n v n' v' : PositiveMap.find n' (PositiveMap.add n v m) = Some v' -> {n = n' /\ v = v'} + {PositiveMap.find n' m = Some v'}.
Proof. destruct (Pos.eq_dec n n') as [<-|other]; [rewrite PositiveMap.gss; intros [= <-]; auto|rewrite PositiveMap.gso by congruence; auto]. Qed.
End Two.
Definition yes (o : option unit) : bool := match o with Some _ => true | None => false end.
Lemma yes_some o : yes o = true -> o = Some tt. Proof. now destruct o as [[]|]. Qed.

(* A premise is shown by what has been checked: a context, a type or a term in a
   context, or arguments in a context. *)
Inductive evidence := v_ctx (c : ref) | v_ty (c a : ref) | v_tm (c t : ref) | v_sub (c : ref) (ts : list ref).
Inductive step := s_ctx (c : ref) | s_ty (c a : ref) | s_tm (c t a : ref) | s_head (h : ref) (evs : list evidence).

Section Run.
Context {K : Type} (T : table K) (st : store K).
Local Notation eq_ty := (eqb_ty K (same_name K T)).
Local Notation eq_tm := (eqb_tm K (same_name K T)).
Local Notation eq_ctx := (eqb_ctx K (same_name K T)).
Local Notation eq_sub := (eqb_sub K (same_name K T)).
Definition is_known_ctx cs c := yes (PositiveMap.find c (ctxs cs)).
Definition is_known_head cs h := yes (PositiveMap.find h (heads cs)).
Definition is_known_ty cs c a := yes (get2 (tys cs) c a).
(* t was given the type A in c *)
Definition has cs c t (A : Ty K) : bool := match get2 (tms cs) c t with
  | Some a => match ty_at st a with Some B => eq_ty B A | None => false end | None => false end.
(* the same, when A is row a: often the same row *)
Definition has_ref cs c t a (A : Ty K) : bool := match get2 (tms cs) c t with Some b => Pos.eqb b a | None => false end || has cs c t A.
Fixpoint args_for cs c (ts : list ref) (D : Ctx K) : option (Sub K) := match ts, D with
  | [], empty => Some sub_empty
  | t :: ts, extend D A => do s <- args_for cs c ts D; if has cs c t (subst_ty A s) then do t <- tm_at st t; Some (sub_extend s t) else None
  | _, _ => None end.
Definition shows cs (v : evidence) (h : premise K) : bool := match v, h with
  | v_ctx c, is_ctx D => is_known_ctx cs c && match ctx_at st c with Some G => eq_ctx G D | None => false end
  | v_ty c a, is_ty D A => is_known_ctx cs c && (is_known_ty cs c a && match ctx_at st c, ty_at st a with
      | Some G, Some B => eq_ctx G D && eq_ty B A | _, _ => false end)
  | v_tm c t, is_tm D u A => is_known_ctx cs c && (has cs c t A && match ctx_at st c, tm_at st t with
      | Some G, Some t => eq_ctx G D && eq_tm t u | _, _ => false end)
  | v_sub c ts, is_sub D s E => is_known_ctx cs c && match ctx_at st c, args_for cs c ts E with
      | Some G, Some r => eq_ctx G D && eq_sub r s | _, _ => false end
  | _, _ => false end.
Fixpoint show_all cs (vs : list evidence) (hs : list (premise K)) : bool := match vs, hs with
  | [], [] => true | v :: vs, h :: hs => shows cs v h && show_all cs vs hs | _, _ => false end.

Definition row_at (n : ref) : option (row_ K) := option_map fst (PositiveMap.find n st).
Definition ctx_step cs c : bool := match row_at c with
  | Some r_empty => true | Some (r_extend c' a) => is_known_ctx cs c' && is_known_ty cs c' a | _ => false end.
Definition ends cs c a t u (good : Ty K -> bool) : bool := is_known_ty cs c a &&
  match ty_at st a with Some A => good A && (has_ref cs c t a A && has_ref cs c u a A) | None => false end.
Definition ty_step cs c a : bool := match row_at a with
  | Some r_star => true
  | Some (r_arr b t u) => ends cs c b t u has_arrows
  | Some (r_eqv b t u) => ends cs c b t u of_cells
  | Some (r_app h ts) => is_known_head cs h && match at_ st h with
      | Some (e_tformer k d) => match type_rows K T k d with
          | Some r => match args_for cs c ts (type_arity r) with Some _ => true | None => false end | None => false end
      | _ => false end
  | _ => false end.
Definition tm_step cs c t (A : Ty K) : bool := match row_at t with
  | Some (r_var i) => match ctx_at st c with Some G => is_type K T (lookup G i) A | None => false end
  | Some (r_app h ts) => is_known_head cs h && match at_ st h with
      | Some (e_coh D B) => match args_for cs c ts D with Some s => eq_ty (subst_ty B s) A | None => false end
      | Some (e_former k d) => match term_rows K T k d with
          | Some r => match args_for cs c ts (arity r) with Some s => eq_ty (subst_ty (result r) s) A | None => false end | None => false end
      | _ => false end
  | _ => false end.
Definition head_step cs h vs : bool := match row_at h, at_ st h with
  | Some (r_coh c a), Some (e_coh D (arr B t u)) => is_known_ctx cs c && (is_known_ty cs c a &&
      (pasting K T D && (pure_ctx D && (pure_ty (arr B t u) && (coherence_case K T D B t u || operation_case K T D B t u)))))
  | _, Some (e_former k d) => match term_rows K T k d with Some r => show_all cs vs (given r) | None => false end
  | _, Some (e_tformer k d) => match type_rows K T k d with Some r => show_all cs vs (type_given r) | None => false end
  | _, _ => false end.
Definition take cs (s : step) : option checked := match s with
  | s_ctx c => if ctx_step cs c then Some {| ctxs := PositiveMap.add c tt (ctxs cs); heads := heads cs; tys := tys cs; tms := tms cs |} else None
  | s_ty c a => if ty_step cs c a then Some {| ctxs := ctxs cs; heads := heads cs; tys := put2 (tys cs) c a tt; tms := tms cs |} else None
  | s_tm c t a => do A <- ty_at st a;
      if tm_step cs c t A then Some {| ctxs := ctxs cs; heads := heads cs; tys := tys cs; tms := put2 (tms cs) c t a |} else None
  | s_head h vs => if head_step cs h vs then Some {| ctxs := ctxs cs; heads := PositiveMap.add h tt (heads cs); tys := tys cs; tms := tms cs |} else None end.
Fixpoint run cs (ss : list step) : option checked := match ss with [] => Some cs | s :: ss => do cs <- take cs s; run cs ss end.

Context (values : consistent st).
Definition good_head (e : entry K) : Type := match e with
  | e_coh D (arr B t u) => ok_ctx K T D * ok_ty K T D (arr B t u) * (pasting K T D = true) * (pure_ctx D = true) *
      (pure_ty (arr B t u) = true) * (coherence_case K T D B t u || operation_case K T D B t u = true)
  | e_former k d => { r & (term_rows K T k d = Some r) * ok_all K T (given r) }
  | e_tformer k d => { r & (type_rows K T k d = Some r) * ok_all K T (type_given r) }
  | _ => Empty_set end.
Record sound (cs : checked) : Type := {
  sound_ctx : forall c G, is_known_ctx cs c = true -> ctx_at st c = Some G -> ok_ctx K T G;
  sound_head : forall h e, is_known_head cs h = true -> at_ st h = Some e -> good_head e;
  sound_ty : forall c a G A, is_known_ty cs c a = true -> ctx_at st c = Some G -> ty_at st a = Some A -> ok_ty K T G A;
  sound_tm : forall c t a G u A, get2 (tms cs) c t = Some a -> ctx_at st c = Some G -> tm_at st t = Some u -> ty_at st a = Some A -> ok_tm K T G u A }.
Lemma eq_sound : (forall A B, eq_ty A B = true -> A = B) /\ (forall t u, eq_tm t u = true -> t = u) /\
  (forall G D, eq_ctx G D = true -> G = D) /\ (forall s r, eq_sub s r = true -> s = r).
Proof. destruct (eqb_sound K _ (same_name_sound K T)) as (a & b & c & d & _). auto. Qed.
Section Sound.
Context (cs : checked) (S : sound cs).
Lemma has_sound c t A G u : has cs c t A = true -> ctx_at st c = Some G -> tm_at st t = Some u -> ok_tm K T G u A.
Proof.
  unfold has. destruct (get2 (tms cs) c t) as [a|] eqn:claim; [|discriminate]. destruct (ty_at st a) as [B|] eqn:ty; [|discriminate].
  intros e cx tm. apply eq_sound in e as <-. exact (sound_tm cs S _ _ _ _ _ _ claim cx tm ty).
Qed.
Lemma has_ref_sound c t a A G u : has_ref cs c t a A = true -> ty_at st a = Some A -> ctx_at st c = Some G -> tm_at st t = Some u -> ok_tm K T G u A.
Proof.
  unfold has_ref. intros e ty cx tm. destruct (match get2 (tms cs) c t with Some b => Pos.eqb b a | None => false end) eqn:same; [|exact (has_sound _ _ _ _ _ e cx tm)].
  destruct (get2 (tms cs) c t) as [b|] eqn:claim; [|discriminate]. apply Pos.eqb_eq in same as ->. exact (sound_tm cs S _ _ _ _ _ _ claim cx tm ty).
Qed.
Lemma args_value c ts : forall D s, args_for cs c ts D = Some s -> args_at st ts = Some s.
Proof.
  induction ts as [|t ts IH]; intros [|D A] s; cbn [args_for args_at]; try discriminate; auto.
  destruct (args_for cs c ts D) as [r|] eqn:rest; [|discriminate]. destruct (has cs c t (subst_ty A r)); [|discriminate].
  rewrite (IH D r rest). auto.
Qed.
Lemma args_sound c G ts : ctx_at st c = Some G -> forall D s, args_for cs c ts D = Some s -> ok_sub K T G s D.
Proof.
  intros cx. induction ts as [|t ts IH]; intros [|D A] s; cbn [args_for]; try discriminate; [intros [= <-]; constructor|].
  destruct (args_for cs c ts D) as [r|] eqn:rest; [|discriminate]. destruct (has cs c t (subst_ty A r)) eqn:typed; [|discriminate].
  destruct (tm_at st t) as [u|] eqn:tm; [|discriminate]. intros [= <-]. constructor; [now apply IH|exact (has_sound _ _ _ _ _ typed cx tm)].
Qed.
Lemma shows_sound v h : shows cs v h = true -> ok_premise K T h.
Proof.
  destruct eq_sound as (tye & tme & cxe & sbe).
  destruct v, h; cbn [shows]; try discriminate; intros all; apply andb_true_iff in all as [known all].
  - destruct (ctx_at st c) as [G|] eqn:cx; [|discriminate]. apply cxe in all as ->. constructor. exact (sound_ctx cs S _ _ known cx).
  - apply andb_true_iff in all as [ty all]. destruct (ctx_at st c) as [G|] eqn:cx; [|discriminate]. destruct (ty_at st a) as [B|] eqn:e; [|discriminate].
    apply andb_true_iff in all as [x y]. apply cxe in x as ->. apply tye in y as ->. constructor; [exact (sound_ctx cs S _ _ known cx)|exact (sound_ty cs S _ _ _ _ ty cx e)].
  - apply andb_true_iff in all as [ty all]. destruct (ctx_at st c) as [G|] eqn:cx; [|discriminate]. destruct (tm_at st t) as [B|] eqn:e; [|discriminate].
    apply andb_true_iff in all as [x y]. apply cxe in x as ->. apply tme in y as ->. constructor; [exact (sound_ctx cs S _ _ known cx)|exact (has_sound _ _ _ _ _ ty cx e)].
  - destruct (ctx_at st c) as [G|] eqn:cx; [|discriminate]. destruct (args_for cs c ts E) as [r|] eqn:e; [|discriminate].
    apply andb_true_iff in all as [x y]. apply cxe in x as ->. apply sbe in y as ->. constructor; [exact (sound_ctx cs S _ _ known cx)|exact (args_sound _ _ _ cx _ _ e)].
Qed.
Lemma show_all_sound vs : forall hs, show_all cs vs hs = true -> ok_all K T hs.
Proof.
  induction vs as [|v vs IH]; intros [|h hs]; cbn [show_all]; try discriminate; [constructor|].
  intros all. apply andb_true_iff in all as [a b]. constructor; [exact (shows_sound v h a)|auto].
Qed.
Lemma row_value n r e : row_at n = Some r -> at_ st n = Some e -> eval st r = Some e.
Proof. unfold row_at, at_. destruct (PositiveMap.find n st) as [[r' e']|] eqn:here; [|discriminate]. cbn. intros [= <-] [= <-]. exact (values n r' e' here). Qed.
Lemma ctx_entry c G : ctx_at st c = Some G -> at_ st c = Some (e_ctx G).
Proof. unfold ctx_at. destruct (at_ st c) as [[]|]; try discriminate. now intros [= <-]. Qed.
Lemma ty_entry a A : ty_at st a = Some A -> at_ st a = Some (e_ty A).
Proof. unfold ty_at. destruct (at_ st a) as [[]|]; try discriminate. now intros [= <-]. Qed.
Lemma tm_entry t u : tm_at st t = Some u -> at_ st t = Some (e_tm u).
Proof. unfold tm_at. destruct (at_ st t) as [[]|]; try discriminate. now intros [= <-]. Qed.
Lemma ctx_step_sound c G : ctx_step cs c = true -> ctx_at st c = Some G -> ok_ctx K T G.
Proof.
  unfold ctx_step. destruct (row_at c) as [r|] eqn:row; [|discriminate]. intros all cx. pose proof (row_value _ _ _ row (ctx_entry _ _ cx)) as value.
  destruct r; try discriminate; cbn [eval] in value; [injection value as <-; constructor|].
  apply andb_true_iff in all as [a' b]. destruct (ctx_at st c0) as [H|] eqn:e; [|discriminate]. destruct (ty_at st a) as [A|] eqn:e'; [|discriminate].
  injection value as <-. constructor; [exact (sound_ctx cs S _ _ a' e)|exact (sound_ty cs S _ _ _ _ b e e')].
Qed.
Lemma ends_sound c a t u good G : ends cs c a t u good = true -> ctx_at st c = Some G -> forall A x y, ty_at st a = Some A -> tm_at st t = Some x -> tm_at st u = Some y ->
  (good A = true) * ok_ty K T G A * ok_tm K T G x A * ok_tm K T G y A.
Proof.
  unfold ends. intros all cx A x y ty tx ty'. rewrite ty in all. apply andb_true_iff in all as [k all]. apply andb_true_iff in all as [g all]. apply andb_true_iff in all as [p q].
  repeat split; [exact g|exact (sound_ty cs S _ _ _ _ k cx ty)|exact (has_ref_sound _ _ _ _ _ _ p ty cx tx)|exact (has_ref_sound _ _ _ _ _ _ q ty cx ty')].
Qed.
Lemma ty_step_sound c a G A : ty_step cs c a = true -> ctx_at st c = Some G -> ty_at st a = Some A -> ok_ty K T G A.
Proof.
  unfold ty_step. destruct (row_at a) as [r|] eqn:row; [|discriminate]. intros all cx ty. pose proof (row_value _ _ _ row (ty_entry _ _ ty)) as value.
  destruct r as [| | |b t u|b t u| | | | |h ts]; try discriminate; cbn [eval] in value; [injection value as <-; constructor|..].
  1,2: destruct (ty_at st b) as [B|] eqn:e1; [|discriminate]; destruct (tm_at st t) as [x|] eqn:e2; [|discriminate]; destruct (tm_at st u) as [y|] eqn:e3; [|discriminate];
    injection value as <-; destruct (ends_sound _ _ _ _ _ _ all cx _ _ _ e1 e2 e3) as [[[? ?] ?] ?]; constructor; auto.
  apply andb_true_iff in all as [k all]. destruct (at_ st h) as [e|] eqn:head; [|discriminate]. destruct e as [| | | | |k' d]; try discriminate.
  destruct (type_rows K T k' d) as [r|] eqn:found; [|discriminate]. destruct (args_for cs c ts (type_arity r)) as [s|] eqn:args; [|discriminate].
  rewrite (args_value _ _ _ _ args) in value. injection value as <-. destruct (sound_head cs S _ _ k head) as [r' [found' given_]].
  rewrite found in found'. injection found' as <-. exact (ok_tformer K T _ _ _ _ _ found given_ (args_sound _ _ _ cx _ _ args)).
Qed.
Lemma tm_step_sound c t A G u : tm_step cs c t A = true -> ctx_at st c = Some G -> tm_at st t = Some u -> ok_tm K T G u A.
Proof.
  unfold tm_step. destruct (row_at t) as [r|] eqn:row; [|discriminate]. intros all cx tm. pose proof (row_value _ _ _ row (tm_entry _ _ tm)) as value.
  destruct r as [| | | | |i| | | |h ts]; try discriminate; cbn [eval] in value.
  - rewrite cx in all. injection value as <-. constructor. exact (is_type_sound K T _ _ all).
  - apply andb_true_iff in all as [k all]. destruct (at_ st h) as [e|] eqn:head; [|discriminate]. pose proof (sound_head cs S _ _ k head) as good.
    destruct e as [| | |D B|k' d|]; try discriminate.
    + destruct (args_for cs c ts D) as [s|] eqn:args; [|discriminate]. rewrite (args_value _ _ _ _ args) in value. injection value as <-.
      apply eq_sound in all as <-. destruct B; try destruct good. repeat match goal with p : (_ * _)%type |- _ => destruct p end.
      constructor; auto. exact (args_sound _ _ _ cx _ _ args).
    + destruct (term_rows K T k' d) as [r|] eqn:found; [|discriminate]. destruct (args_for cs c ts (arity r)) as [s|] eqn:args; [|discriminate].
      rewrite (args_value _ _ _ _ args) in value. injection value as <-. apply eq_sound in all as <-. destruct good as [r' [found' given_]].
      rewrite found in found'. injection found' as <-. exact (ok_former K T _ _ _ _ _ found given_ (args_sound _ _ _ cx _ _ args)).
Qed.
Lemma head_step_sound h vs e : head_step cs h vs = true -> at_ st h = Some e -> good_head e.
Proof.
  unfold head_step. destruct (row_at h) as [r|] eqn:row; intros all head; rewrite head in all; [pose proof (row_value _ _ _ row head) as value|unfold row_at, at_ in *; destruct (PositiveMap.find h st); discriminate].
  destruct e as [| | |D B|k d|k d]; try (destruct r; discriminate); cbn [good_head].
  - destruct r; try discriminate. destruct B as [|B t u| |]; try discriminate. cbn [eval] in value.
    destruct (ctx_at st c) as [H|] eqn:cx; [|discriminate]. destruct (ty_at st a) as [A|] eqn:ty; [|discriminate]. injection value as -> ->.
    repeat (apply andb_true_iff in all as [? all]). repeat split; auto; [exact (sound_ctx cs S _ _ H cx)|exact (sound_ty cs S _ _ _ _ H0 cx ty)].
  - assert (all' : match term_rows K T k d with Some r => show_all cs vs (given r) | None => false end = true) by (destruct r; exact all).
    destruct (term_rows K T k d) as [w|]; [|discriminate]. exists w. split; [reflexivity|exact (show_all_sound _ _ all')].
  - assert (all' : match type_rows K T k d with Some r => show_all cs vs (type_given r) | None => false end = true) by (destruct r; exact all).
    destruct (type_rows K T k d) as [w|]; [|discriminate]. exists w. split; [reflexivity|exact (show_all_sound _ _ all')].
Qed.
Lemma take_sound s cs' : take cs s = Some cs' -> sound cs'.
Proof.
  destruct S as [S1 S2 S3 S4]. destruct s as [c|c a|c t a|h vs]; cbn [take].
  - destruct (ctx_step cs c) eqn:ok; [|discriminate]. intros [= <-]. constructor; auto. intros c' G known cx.
    apply yes_some, get_put in known as [[<- _]|old]; [exact (ctx_step_sound _ _ ok cx)|apply (S1 c' G); auto]. unfold is_known_ctx. now rewrite old.
  - destruct (ty_step cs c a) eqn:ok; [|discriminate]. intros [= <-]. constructor; auto. intros c' a' G A known cx ty.
    apply yes_some, get_put2 in known as [[<- [<- _]]|old]; [exact (ty_step_sound _ _ _ _ ok cx ty)|apply (S3 c' a' G A); auto]. unfold is_known_ty. now rewrite old.
  - destruct (ty_at st a) as [B|] eqn:here; [|discriminate]. destruct (tm_step cs c t B) eqn:ok; [|discriminate]. intros [= <-]. constructor; auto. intros c' t' a' G u A known cx tm ty.
    apply get_put2 in known as [[<- [<- <-]]|old]; [|exact (S4 _ _ _ _ _ _ old cx tm ty)]. rewrite here in ty. injection ty as <-. exact (tm_step_sound _ _ _ _ _ ok cx tm).
  - destruct (head_step cs h vs) eqn:ok; [|discriminate]. intros [= <-]. constructor; auto. intros h' e known head.
    apply yes_some, get_put in known as [[<- _]|old]; [exact (head_step_sound _ _ _ ok head)|apply (S2 h' e); auto]. unfold is_known_head. now rewrite old.
Qed.
End Sound.
Theorem run_sound ss : forall cs cs', run cs ss = Some cs' -> sound cs -> sound cs'.
Proof.
  induction ss as [|s ss IH]; intros cs cs'; cbn [run]; [intros [= <-]; auto|]. destruct (take cs s) as [mid|] eqn:one; [|discriminate].
  intros rest S. exact (IH mid cs' rest (take_sound cs S s mid one)).
Qed.
Lemma nothing_sound : sound nothing.
Proof. constructor; unfold is_known_ctx, is_known_head, is_known_ty, get2; cbn; intros *; rewrite ?PositiveMap.gempty; discriminate. Qed.

(* One claim, with the steps that lead to it *)
Record claim := { steps : list step; claim_ctx : ref; claim_tm : ref; claim_ty : ref }.
Definition accept (q : claim) : option (Ctx K * Tm K * Ty K) :=
  do cs <- run nothing (steps q);
  if is_known_ctx cs (claim_ctx q) then
    do G <- ctx_at st (claim_ctx q); do t <- tm_at st (claim_tm q); do A <- ty_at st (claim_ty q);
    if has_ref cs (claim_ctx q) (claim_tm q) (claim_ty q) A then Some (G, t, A) else None
  else None.
Theorem accept_sound q G t A : accept q = Some (G, t, A) -> ok_ctx K T G * ok_tm K T G t A.
Proof.
  unfold accept. destruct (run nothing (steps q)) as [cs|] eqn:all; [|discriminate]. pose proof (run_sound _ _ _ all nothing_sound) as S.
  destruct (is_known_ctx cs (claim_ctx q)) eqn:known; [|discriminate]. destruct (ctx_at st (claim_ctx q)) as [H|] eqn:cx; [|discriminate].
  destruct (tm_at st (claim_tm q)) as [u|] eqn:tm; [|discriminate]. destruct (ty_at st (claim_ty q)) as [B|] eqn:ty; [|discriminate].
  destruct (has_ref _ _ _ _ _) eqn:e; [|discriminate]. intros [= <- <- <-]. split; [exact (sound_ctx cs S _ _ known cx)|exact (has_ref_sound cs S _ _ _ _ _ _ e ty cx tm)].
Qed.
End Run.

(* Tables with the same rows and side conditions have the same derivations. *)
Section Same.
Context {K : Type} (T T' : table K) (terms : forall k ix, term_rows K T k ix = term_rows K T' k ix) (types : forall k ix, type_rows K T k ix = type_rows K T' k ix)
  (past : forall D, pasting K T D = pasting K T' D)
  (side : forall D A t u, coherence_case K T D A t u || operation_case K T D A t u = coherence_case K T' D A t u || operation_case K T' D A t u).
Fixpoint same_ctx G (d : ok_ctx K T G) {struct d} : ok_ctx K T' G
with same_ty G A (d : ok_ty K T G A) {struct d} : ok_ty K T' G A
with same_tm G t A (d : ok_tm K T G t A) {struct d} : ok_tm K T' G t A
with same_sub G s D (d : ok_sub K T G s D) {struct d} : ok_sub K T' G s D
with same_premise h (d : ok_premise K T h) {struct d} : ok_premise K T' h
with same_all hs (d : ok_all K T hs) {struct d} : ok_all K T' hs.
Proof.
  - destruct d; constructor; auto.
  - destruct d; [constructor|constructor; auto|constructor; auto|]. rewrite types in e. apply (ok_tformer K T' _ _ _ _ _ e); auto.
  - destruct d; [now constructor|..]. + rewrite past in e. rewrite side in e2. constructor; auto. + rewrite terms in e. apply (ok_former K T' _ _ _ _ _ e); auto.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
Qed.
End Same.

(* Certificates with definitions. Each definition comes with the claim that types
   its body over the definitions before it. *)
Section Certificate.
Context {K : Type} (base : table K) (reserved : K -> bool).
Local Notation same := (same_name K base).
(* The definitions by their arity and result. Typing does not read the bodies, so
   the checker does not unfold them. *)
Fixpoint stated (es : list (K * definition)) : @definitions K := match es with
  | [] => fun _ => None | (n, d) :: es => fun k => if same k n then Some d else stated es k end.
Lemma stated_rows es k ix : term_rows K (with_definitions base (stated es)) k ix = term_rows K (with_definitions base (registered base es)) k ix.
Proof.
  cbn [term_rows with_definitions]. induction es as [|[n d] es IH]; [reflexivity|]. cbn [stated registered]. destruct (same k n); [now destruct ix|exact IH].
Qed.
Definition over es := with_definitions base (stated es).
Definition over_registered es G t A (d : ok_tm K (over es) G t A) : ok_tm K (with_definitions base (registered base es)) G t A :=
  same_tm (over es) _ (stated_rows es) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) G t A d.
Definition over_registered_ctx es G (d : ok_ctx K (over es) G) : ok_ctx K (with_definitions base (registered base es)) G :=
  same_ctx (over es) _ (stated_rows es) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) G d.

Record certificate := { rows : list (row_ K); defines : list (K * claim); root : claim }.
Fixpoint define st (es : list (K * definition)) (qs : list (K * claim)) : option (list (K * definition)) := match qs with
  | [] => Some es
  | (n, q) :: qs => match accept (over es) st q with
      | Some (G, t, A) => let d := {| def_arity := G; def_result := A; def_body := t |} in
          if negb (reserved n || is_var t) && (fresh_entry base n d && fresh_all base n es) then define st ((n, d) :: es) qs else None
      | None => None end end.
Definition check_certificate (c : certificate) : option (list (K * definition) * (Ctx K * Tm K * Ty K)) :=
  do st <- read (rows c); do es <- define st [] (defines c); do j <- accept (over es) st (root c); Some (es, j).
Lemma define_sound st qs : consistent st -> forall es es', define st es qs = Some es' -> ok_list base reserved es -> ok_list base reserved es'.
Proof.
  intros values. induction qs as [|[n q] qs IH]; intros es es'; cbn [define]; [intros [= <-]; auto|].
  destruct (accept (over es) st q) as [[[G t] A]|] eqn:typed; [|discriminate].
  destruct (_ && _) eqn:all; [|discriminate]. intros rest ok. apply (IH _ _ rest).
  apply andb_true_iff in all as [a all]. apply andb_true_iff in all as [b c]. apply negb_true_iff in a. apply orb_false_iff in a as [a v].
  constructor; auto. apply over_registered. exact (snd (accept_sound (over es) st values _ _ _ _ typed)).
Qed.
Theorem check_certificate_sound c es G t A : check_certificate c = Some (es, (G, t, A)) ->
  ok_list base reserved es * ok_ctx K (with_definitions base (registered base es)) G * ok_tm K (with_definitions base (registered base es)) G t A.
Proof.
  unfold check_certificate. destruct (read (rows c)) as [st|] eqn:reads; [|discriminate]. pose proof (read_consistent _ _ reads) as values.
  destruct (define st [] (defines c)) as [es'|] eqn:defs; [|discriminate]. destruct (accept (over es') st (root c)) as [j|] eqn:typed; [|discriminate].
  intros [= <- ->]. destruct (accept_sound (over es') st values _ _ _ _ typed) as [ctx tm].
  split; [split|]; [exact (define_sound st _ values _ _ defs (ok_no_definitions base reserved))|exact (over_registered_ctx _ _ ctx)|exact (over_registered _ _ _ _ tm)].
Qed.
End Certificate.
