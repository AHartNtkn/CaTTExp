From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith PastingCheck DerivedWithBase Subst
  GraySupport GrayMarks DesArity.
Import ListNotations.

Inductive des_kind := left_inverse | right_inverse | left_cancel | right_cancel.

Record des_name := { des_operation : des_kind; des_dimension : nat }.

Definition kind_code k :=
  match k with left_inverse => 0 | right_inverse => 1 | left_cancel => 2 | right_cancel => 3 end.

Definition des_eqb p q :=
  Nat.eqb (kind_code (des_operation p)) (kind_code (des_operation q)) &&
  Nat.eqb (des_dimension p) (des_dimension q).

Lemma des_eqb_sound p q : des_eqb p q = true -> p = q.
Proof.
  destruct p as [p n], q as [q m]; unfold des_eqb; simpl.
  rewrite andb_true_iff, !Nat.eqb_eq.
  destruct p, q; intros [kind dims]; try discriminate; congruence.
Qed.

Definition des_eqb_refl p : des_eqb p p = true.
Proof. unfold des_eqb. now rewrite !Nat.eqb_refl. Qed.

Definition des_tags : Signature :=
  {| constants := des_name; eqb_const := des_eqb; eqb_const_sound := des_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Definition composition_context n : Ctx des_name :=
  extend (extend (disk (S n)) (disk_ty n))
    (arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n)))).

Definition composition n bd f g alpha h beta : Tm des_name :=
  coh (composition_context n) (arr (disk_ty n) (var (n + n)) (var (3 + (n + n))))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend bd f) g) alpha) h) beta).

Definition identity n bd f : Tm des_name :=
  coh (disk n) (arr (disk_ty n) (var (n + n)) (var (n + n))) (sub_extend bd f).

Definition des_arity (p : des_name) : Ctx des_name := disk (S (des_dimension p)).
Definition des_top p := 2 + (des_dimension p + des_dimension p).
Definition des_parameters p : marks := [(des_top p, inv)].

Definition des_inverse_application (kind : des_kind) n args :=
  let name := Build_des_name kind n in
  operation name (des_arity name) (des_parameters name) (inverse_result n) args.

Definition des_result (p : des_name) : Ty des_name :=
  let n := des_dimension p in
  let bd := id_sub_n des_name (n + n) in
  let all_args := id_sub_n des_name (3 + (n + n)) in
  let f := var (n + n) in
  let g := var (S (n + n)) in
  let alpha := var (des_top p) in
  match des_operation p with
  | left_inverse | right_inverse => inverse_result n
  | left_cancel =>
      let inverse := des_inverse_application left_inverse n all_args in
      arr (arr (disk_ty n) g g) (composition n bd g f inverse g alpha) (identity n bd g)
  | right_cancel =>
      let inverse := des_inverse_application right_inverse n all_args in
      arr (arr (disk_ty n) f f) (composition n bd f g alpha f inverse) (identity n bd f)
  end.

Definition apply_des (name : des_name) (args : Sub des_name) : Tm des_name :=
  operation name (des_arity name) (des_parameters name) (des_result name) args.

Lemma apply_des_injective name args name' args' :
  apply_des name args = apply_des name' args' -> name = name' /\ args = args'.
Proof. unfold apply_des. intros equal. now injection equal. Qed.

Lemma apply_des_substitution name args s :
  subst_tm des_name (apply_des name args) s = apply_des name (compose des_name args s).
Proof. reflexivity. Qed.

Definition des_verdict p :=
  {| jinv := true;
     jps := match des_operation p with
       | left_cancel | right_cancel => true
       | _ => Nat.ltb 0 (des_dimension p)
       end |}.

Lemma composition_pasting n : pasting (composition_context n).
Proof.
  pose proof (psd _ _ (disk_ty n) (n + n) (S (n + n))
    (disk_dangling (K:=des_name) (S n))) as target.
  change (dangling (disk (K:=des_name) (S n)) (S (n + n)) (disk_ty n)) in target.
  pose proof (pse _ _ _ target) as added.
  rewrite disk_len in added.
  replace (S (S n + S n)) with (3 + (n + n)) in added by lia.
  cbn [len] in added.
  change (dangling (composition_context n) (4 + (n + n))
    (arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n))))) in added.
  pose proof (psd _ _ _ _ _ added) as descend.
  clear -descend.
  assert (finish : forall (D : Ctx des_name) k i, dangling D i (disk_ty k) -> pasting D).
  { intros D k. induction k as [|k IH]; intros i d; [exact (ps D i d)|].
    exact (IH (S (k + k)) (psd D i (disk_ty k) _ _ d)). }
  exact (finish (composition_context n) n _ descend).
Qed.

Fixpoint erase_des_ty (A : Ty des_name) : option (Ty des_name) :=
  match A with
  | star => Some star
  | arr B t u =>
      match erase_des_ty B, erase_des_tm t, erase_des_tm u with
      | Some B', Some t', Some u' => Some (arr B' t' u')
      | _, _, _ => None
      end
  end
with erase_des_tm (t : Tm des_name) : option (Tm des_name) :=
  match t with
  | var i => Some (var i)
  | cst _ => None
  | operation p _ _ _ s => erase_des_arg (des_top p) s
  | coh D B s =>
      match erase_des_ctx D, erase_des_ty B, erase_des_sub s with
      | Some D', Some B', Some s' => Some (coh D' B' s')
      | _, _, _ => None
      end
  end
with erase_des_ctx (D : Ctx des_name) : option (Ctx des_name) :=
  match D with
  | empty => Some empty
  | extend D B =>
      match erase_des_ctx D, erase_des_ty B with
      | Some D', Some B' => Some (extend D' B')
      | _, _ => None
      end
  end
with erase_des_sub (s : Sub des_name) : option (Sub des_name) :=
  match s with
  | sub_empty => Some sub_empty
  | sub_extend r t =>
      match erase_des_sub r, erase_des_tm t with
      | Some r', Some t' => Some (sub_extend r' t')
      | _, _ => None
      end
  end
with erase_des_arg i (s : Sub des_name) {struct s} : option (Tm des_name) :=
  match s with
  | sub_empty => None
  | sub_extend r t =>
      if Nat.eqb i (sub_len des_name r) then erase_des_tm t else erase_des_arg i r
  end.

Definition des_side D B t u :=
  match erase_des_ctx D, erase_des_ty B, erase_des_tm t, erase_des_tm u with
  | Some D', Some B', Some t', Some u' => gray_side D' B' t' u'
  | _, _, _, _ => false
  end.

Definition des_coherence_verdict ms D A judgments (s : Sub des_name) :=
  match A with
  | star => no_marks
  | arr B t u =>
    let ty := Some (subst_ty A s) in
    let '(identity, inv_factors, ps_factors) :=
      match erase_des_ctx D, erase_des_ty B, erase_des_tm t, erase_des_tm u with
      | Some D', Some B', Some t', Some u' =>
          let top := top_chain (homs D') in
          let fs := factors des_tags ms (cells D') judgments (sub_terms des_tags s) (tl (objects D')) in
          let op := gray_operation D' B' t' u' in
          (gray_coherence D' B' t' u', op && forallb (fun g => gray_inv (fs g)) top,
           op && forallb (fun g => gray_ps (fs g)) top)
      | _, _, _, _ => (false, false, false)
      end in
    let i := identity || (inv_factors || obj_rule des_tags ms ty) in
    {| jinv := i; jps := dim_at_least_two des_tags ty && (ps_factors || i) |}
  end.

Fixpoint judge_des ms (G : Ctx des_name) (t : Tm des_name) : verdict :=
  match t with
  | var i => judge des_tags ms G (var i)
  | cst _ => no_marks
  | operation p _ _ _ _ => des_verdict p
  | coh D A s => des_coherence_verdict ms D A (judge_des_sub ms G s) s
  end
with judge_des_sub ms (G : Ctx des_name) (s : Sub des_name) : list verdict :=
  match s with
  | sub_empty => []
  | sub_extend r t => judge_des_sub ms G r ++ [judge_des ms G t]
  end.

Definition mark_premise ms G p s :=
  jinv (judge_des ms G (sub_lookup des_name s (des_top p))).

Inductive des_ctx (ms : marks) : Ctx des_name -> Type :=
| des_empty : des_ctx ms empty
| des_extend : forall G A, des_ctx ms G -> des_ty ms G A -> des_ctx ms (extend G A)
with des_ty (ms : marks) : Ctx des_name -> Ty des_name -> Type :=
| des_star : forall G, des_ctx ms G -> des_ty ms G star
| des_arr : forall G A t u, des_tm ms G t A -> des_tm ms G u A -> des_ty ms G (arr A t u)
with des_tm (ms : marks) : Ctx des_name -> Tm des_name -> Ty des_name -> Type :=
| des_var : forall G i A, des_ctx ms G -> lookup G i = Some A -> des_tm ms G (var i) A
| des_coh : forall G D A t u s,
    pasting D -> des_ctx [] D -> des_ty [] D (arr A t u) ->
    des_side D A t u = true -> des_sub ms G s D ->
    des_tm ms G (coh D (arr A t u) s) (subst_ty (arr A t u) s)
| des_apply : forall G p s,
    des_sub ms G s (des_arity p) -> mark_premise ms G p s = true ->
    des_tm ms G (apply_des p s) (subst_ty (des_result p) s)
with des_sub (ms : marks) : Ctx des_name -> Sub des_name -> Ctx des_name -> Type :=
| des_nil : forall G, des_ctx ms G -> des_sub ms G sub_empty empty
| des_cons : forall G s D t A, des_sub ms G s D -> des_tm ms G t (subst_ty A s) ->
    des_sub ms G (sub_extend s t) (extend D A).

Definition des_interface_matches p D ns A :=
  eqb_ctx des_name des_eqb D (des_arity p) &&
  (marks_eqb ns (des_parameters p) && eqb_ty des_name des_eqb A (des_result p)).

Lemma des_interface_matches_sound p D ns A :
  des_interface_matches p D ns A = true ->
  D = des_arity p /\ ns = des_parameters p /\ A = des_result p.
Proof.
  unfold des_interface_matches. rewrite !andb_true_iff.
  intros [arity [marks_ok type_ok]].
  destruct (syntax_eqb_sound des_name des_eqb des_eqb_sound) as [tys [_ [ctxs _]]].
  split; [now apply ctxs|]. split; [now apply marks_eqb_sound|now apply tys].
Qed.

Lemma des_interface_matches_refl p :
  des_interface_matches p (des_arity p) (des_parameters p) (des_result p) = true.
Proof.
  unfold des_interface_matches.
  destruct (syntax_eqb_refl des_tags des_eqb_refl) as [tys [_ [ctxs _]]].
  now rewrite ctxs, marks_eqb_refl, tys.
Qed.

Fixpoint check_des_ctx ms (G : Ctx des_name) : bool :=
  match G with
  | empty => true
  | extend G A => check_des_ctx ms G && check_des_ty ms G A
  end
with check_des_ty ms (G : Ctx des_name) (A : Ty des_name) {struct A} : bool :=
  match A with
  | star => true
  | arr B t u => type_matches des_tags (infer_des_tm ms G t) B &&
                 type_matches des_tags (infer_des_tm ms G u) B
  end
with infer_des_tm ms (G : Ctx des_name) (t : Tm des_name) {struct t} : option (Ty des_name) :=
  match t with
  | var i => lookup G i
  | cst _ => None
  | operation p D ns A s =>
      if des_interface_matches p D ns A && check_des_sub ms G s D && mark_premise ms G p s
      then Some (subst_ty A s) else None
  | coh D A s =>
      if check_des_ctx [] D && check_des_ty [] D A && check_des_sub ms G s D &&
         check_pasting des_eqb D
      then match A with
           | star => None
           | arr B u v => if des_side D B u v then Some (subst_ty A s) else None
           end
      else None
  end
with check_des_sub ms (G : Ctx des_name) (s : Sub des_name) (D : Ctx des_name) {struct s} : bool :=
  match s, D with
  | sub_empty, empty => true
  | sub_extend r t, extend D A =>
      check_des_sub ms G r D && type_matches des_tags (infer_des_tm ms G t) (subst_ty A r)
  | _, _ => false
  end.

Definition infer_des ms G t := if check_des_ctx ms G then infer_des_tm ms G t else None.

Fixpoint check_des_ctx_sound ms G (ok : check_des_ctx ms G = true) {struct G} : des_ctx ms G
with check_des_ty_sound ms G A (ctx : des_ctx ms G) (ok : check_des_ty ms G A = true)
    {struct A} : des_ty ms G A
with infer_des_tm_sound ms G t A (ctx : des_ctx ms G) (ok : infer_des_tm ms G t = Some A)
    {struct t} : des_tm ms G t A
with check_des_sub_sound ms G s D (ctx : des_ctx ms G) (ok : check_des_sub ms G s D = true)
    {struct s} : des_sub ms G s D.
Proof.
  - destruct G as [|G A]; [constructor|].
    cbn [check_des_ctx] in ok. apply andb_true_iff in ok as [prefix ty].
    pose proof (check_des_ctx_sound ms G prefix) as wf.
    exact (des_extend ms G A wf (check_des_ty_sound ms G A wf ty)).
  - destruct A as [|A t u]; [now constructor|].
    cbn [check_des_ty] in ok.
    apply andb_true_iff in ok as [left right].
    apply type_matches_sound in left, right.
    exact (des_arr ms G A t u (infer_des_tm_sound ms G t A ctx left)
                            (infer_des_tm_sound ms G u A ctx right)).
  - destruct t as [i|D B s|k|p D ns B s]; try discriminate; [now constructor| |].
    + cbn [infer_des_tm] in ok.
      destruct (check_des_ctx [] D && check_des_ty [] D B &&
                check_des_sub ms G s D && check_pasting des_eqb D)
        eqn:accepted; [|discriminate].
      repeat rewrite andb_true_iff in accepted.
      destruct accepted as [[[ctx_ok ty_ok] sub_ok] pasting_ok].
      pose proof (check_des_ctx_sound [] D ctx_ok) as ctx_D.
      pose proof (check_des_ty_sound [] D B ctx_D ty_ok) as type_B.
      destruct B as [|B t u]; [discriminate|].
      destruct (des_side D B t u) eqn:side_ok; [|discriminate].
      injection ok as <-.
      exact (des_coh ms G D B t u s (check_pasting_sound des_eqb des_eqb_sound D pasting_ok)
        ctx_D type_B side_ok (check_des_sub_sound ms G s D ctx sub_ok)).
    + cbn [infer_des_tm] in ok.
      destruct (des_interface_matches p D ns B && check_des_sub ms G s D && mark_premise ms G p s)
        eqn:tested; [|discriminate].
      rewrite !andb_true_iff in tested. destruct tested as [[interface_ok args] marked].
      pose proof (check_des_sub_sound ms G s D ctx args) as typed_args.
      apply des_interface_matches_sound in interface_ok as [-> [-> ->]]. injection ok as <-.
      exact (des_apply ms G p s typed_args marked).
  - destruct s as [|s t], D as [|D A]; try discriminate; [now constructor|].
    cbn [check_des_sub] in ok. apply andb_true_iff in ok as [prefix tp].
    apply type_matches_sound in tp.
    exact (des_cons ms G s D t A (check_des_sub_sound ms G s D ctx prefix)
      (infer_des_tm_sound ms G t (subst_ty A s) ctx tp)).
Qed.

Theorem infer_des_sound ms G t A : infer_des ms G t = Some A -> des_tm ms G t A.
Proof.
  unfold infer_des. destruct (check_des_ctx ms G) eqn:ctx; [|discriminate].
  exact (infer_des_tm_sound ms G t A (check_des_ctx_sound ms G ctx)).
Qed.

Lemma des_type_matches_refl A : type_matches des_tags (Some A) A = true.
Proof.
  assert (refl_all :
    (forall A, eqb_ty des_name des_eqb A A = true) /\
    (forall t, eqb_tm des_name des_eqb t t = true) /\
    (forall G, eqb_ctx des_name des_eqb G G = true) /\
    (forall s, eqb_sub des_name des_eqb s s = true)).
  { apply syntax_ind; intros; simpl; rewrite ?Nat.eqb_refl, ?des_eqb_refl, ?marks_eqb_refl;
      repeat match goal with H : _ = true |- _ => progress rewrite H end; reflexivity. }
  exact (proj1 refl_all A).
Qed.

Fixpoint check_des_ctx_complete ms G (d : des_ctx ms G) {struct d} :
  check_des_ctx ms G = true
with check_des_ty_complete ms G A (d : des_ty ms G A) {struct d} :
  check_des_ty ms G A = true
with infer_des_tm_complete ms G t A (d : des_tm ms G t A) {struct d} :
  infer_des_tm ms G t = Some A
with check_des_sub_complete ms G s D (d : des_sub ms G s D) {struct d} :
  check_des_sub ms G s D = true.
Proof.
  - destruct d as [|G A w a]; [reflexivity|].
    cbn [check_des_ctx]. rewrite (check_des_ctx_complete ms G w).
    exact (check_des_ty_complete ms G A a).
  - destruct d as [G w|G A t u left right]; [reflexivity|].
    cbn [check_des_ty].
    rewrite (infer_des_tm_complete ms G t A left), (infer_des_tm_complete ms G u A right).
    now rewrite !des_type_matches_refl.
  - destruct d as [G i A w found|G D A t u s p w a side args|G p s args marked].
    + exact found.
    + cbn [infer_des_tm].
      rewrite (check_des_ctx_complete [] D w), (check_des_ty_complete [] D _ a),
        (check_des_sub_complete ms G s D args).
      now rewrite (check_pasting_complete des_eqb D p), side.
    + cbn [apply_des infer_des_tm].
      now rewrite des_interface_matches_refl, (check_des_sub_complete ms G s (des_arity p) args), marked.
  - destruct d as [G w|G s D t A prefix term]; [reflexivity|].
    cbn [check_des_sub].
    rewrite (check_des_sub_complete ms G s D prefix), (infer_des_tm_complete ms G t _ term).
    now rewrite des_type_matches_refl.
Qed.

Fixpoint des_sub_ambient ms G s D (d : des_sub ms G s D) : des_ctx ms G :=
  match d in des_sub _ H _ _ return des_ctx ms H with
  | des_nil _ _ w => w
  | des_cons _ _ _ _ _ _ prefix _ => des_sub_ambient _ _ _ _ prefix
  end.

Theorem infer_des_complete ms G t A : des_tm ms G t A -> infer_des ms G t = Some A.
Proof.
  intros d. unfold infer_des.
  assert (ctx : des_ctx ms G) by (destruct d; eauto using des_sub_ambient).
  rewrite (check_des_ctx_complete ms G ctx).
  exact (infer_des_tm_complete ms G t A d).
Qed.

Lemma identity_sub_scope n : scoped_sub n (id_sub_n des_name n).
Proof.
  induction n as [|n IH]; [exact I|].
  cbn [id_sub_n scoped_sub scoped_tm]. split; [|lia].
  exact (proj2 (proj2 (proj2 (scoped_mono n (S n)))) _ IH (Nat.le_succ_diag_r n)).
Qed.

Lemma disk_type_scope n bound : n + n <= bound -> scoped_ty bound (disk_ty (K:=des_name) n).
Proof.
  induction n as [|n IH]; intros enough; cbn [disk_ty scoped_ty scoped_tm]; [exact I|].
  split; [apply IH; lia|]. split; lia.
Qed.

Theorem des_result_closed p : scoped_ty (len (des_arity p)) (des_result p).
Proof.
  destruct p as [kind n].
  unfold des_arity, des_result, des_top; cbn [des_dimension des_operation].
  rewrite disk_len.
  assert (bound : n + n <= S (S n + S n)) by lia.
  assert (small : scoped_sub (S (S n + S n)) (id_sub_n des_name (n + n))).
  { exact (proj2 (proj2 (proj2 (scoped_mono (n + n) _))) _
      (identity_sub_scope (n + n)) bound). }
  assert (all : scoped_sub (S (S n + S n)) (id_sub_n des_name (3 + (n + n)))).
  { replace (S (S n + S n)) with (3 + (n + n)) by lia. apply identity_sub_scope. }
  destruct kind; cbn [inverse_result composition identity des_inverse_application scoped_ty scoped_sub scoped_tm];
    repeat split; try assumption; try (apply disk_type_scope; lia); try lia.
  all: cbn [scoped_tm]; lia.
Qed.
