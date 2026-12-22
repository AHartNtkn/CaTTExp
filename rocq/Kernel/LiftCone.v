From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Subst DerivedWithBase GrayMarks DesArity DesHeads Kernel.Rules
  Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Presupposition
  Kernel.Brep Kernel.Full Kernel.Sub Kernel.Cones Kernel.BrepPhi Kernel.Lift.
Import ListNotations.

(* Rows whose body is a tuple (ledger S88(c); notes/one-lifting-rule.md).

   Kernel/Lift.v's [row] has one target X and one restriction r : U → X. BREP
   at a general Φ (Kernel/BrepPhi.v) restricts to a cone: its body is a tuple
   over the cone context of a diagram Θ, and it has one comparison per
   component, each typed with the earlier ones in scope. A [shape] is one of:
     one X r          the body is one map W → X, stated by has_item (Lift.v's form);
     many fs Θ qs θ legs
                      the body is a substitution into the cone context Φ(W) of Θ
                      (with fillers fs and θ : Θ → above), stated by has_ctx and
                      has_sub; [legs t] is the restriction U → θ(t) at component t;
                      qs are the boundary corrections of the precomposite at the
                      entries of Θ of dimension ≥ 2 (none at dimension ≤ 1), which
                      only the comparison reads, with its premise that they make
                      a cone over PC(Θ) (pc_premise).
   The row data at [many] are the counterpart of X and r at [one]: the diagram,
   its fillers, the corrections, θ and the legs. Everything else, the cone context, the
   comparison's context and its type, is computed here from them by the cone
   and cylinder constructions of Kernel/Cones.v and Kernel/BrepPhi.v, the same
   for every row. The comparison takes, besides the lift N, the earlier
   comparisons [prev t] (t < j) as arguments, as it takes N.
   [of_row] embeds Lift.v's rows as [one], and the records built from it are
   Lift.v's records on the nose (one_* below), so the theorems of Lift.v hold
   through this file unchanged. At [many] the records are BrepPhi's g_lam and
   g_beta (phi_lift_map, phi_compare_map). Cells at [many] (g_lam_cell) and a
   telescope source (for G-abs and tr) are not here yet. *)

Section Cone.
Context {K : Type} (eqbK : K -> K -> bool).

Inductive shape :=
| one (target restrict : Tm K)
| many (fs : fillers (K:=K)) (Θ : Ctx K) (qs : list (Tm K)) (θ : Sub K) (legs : nat -> Tm K) (tm : marks).

Record grow := {
  g_over : Ctx K; g_over_marks : marks;
  g_above : Ctx K; g_above_marks : marks;
  g_apex : Tm K;
  g_first : nat;
  g_shape : shape;
  g_admits : Tm K -> Sub K -> list (premise K);
  g_inv_only : bool
}.

Definition single (h : Tm K) : Sub K := sub_extend sub_empty h.
Definition the_body (b : Sub K) : Tm K := sub_lookup K b 0.

Definition of_row (r : row (K:=K)) : grow := {|
  g_over := over r; g_over_marks := over_marks r; g_above := above r; g_above_marks := above_marks r;
  g_apex := apex r; g_first := first r; g_shape := one (target r) (restrict r);
  g_admits := fun W b => admits r W (the_body b); g_inv_only := inv_only r |}.

(* The body as a substitution into a context C over above *)
Definition into (D : Ctx K) ds (C : Ctx K) (b : Sub K) (ks : marks) : list (premise K) :=
  [has_ctx C (marks_then ds ks); has_sub D ds (sub_of_list (sub_terms b) (id_sub_n K (len D))) C ks].

Definition body_premises (r : grow) (W : Tm K) (b : Sub K) : list (premise K) :=
  match g_shape r with
  | one X _ => [has_item (g_above r) (g_above_marks r) (S (g_first r)) (arr star W X) [] false]
  | many fs Θ _ θ _ tm => into (g_above r) (g_above_marks r) (phi_ext eqbK fs Θ θ W (g_above r)) b
      (cone_marks (len (g_above r)) tm)
  end.

Definition glift_map (r : grow) (W : Tm K) (b : Sub K) : rule K :=
  plain_rule (len (g_over r)) (g_over r) (g_over_marks r) (arr star W (g_apex r))
    ([has_ctx (g_over r) (g_over_marks r); has_tm (g_over r) (g_over_marks r) (g_apex r) star [];
      has_item (g_over r) (g_over_marks r) (g_first r) star [] false] ++ body_premises r W b ++ g_admits r W b)
    no_verdict false.

(* At [many], component j: the arguments of the cylinder are θ, W, U, N, the
   legs up to j, the body, and then the earlier comparisons. *)
Definition cmp_args (r : grow) (Θ : Ctx K) (θ : Sub K) (legs : nat -> Tm K) (N W : Tm K) (b : Sub K) (j : nat) : list (Tm K) -> Sub K :=
  beta_args (sub_terms θ) W (g_apex r) N (upto (S j) legs (len Θ)) (sub_terms b).

(* The comparison at component j; a [one] row has only j = 0 and no earlier ones. *)
Definition gcompare_map (r : grow) (N : Tm K) (prev : nat -> Tm K) (W : Tm K) (b : Sub K) (j : nat) : rule K :=
  match g_shape r with
  | one X R =>
      plain_rule (len (g_over r)) (g_above r) (g_above_marks r)
        (arr (arr star W X) (comp W (g_apex r) N X R) (the_body b))
        [has_ctx (g_over r) (g_over_marks r); has_tm (g_over r) (g_over_marks r) N (arr star W (g_apex r)) []]
        inv_verdict false
  | many fs Θ qs θ legs _ =>
      let args := cmp_args r Θ θ legs N W b j in
      plain_rule (len (g_over r)) (g_above r) (g_above_marks r)
        (subst_ty (t_cell eqbK fs Θ qs j) (args (upto j prev (len Θ))))
        ([has_ctx (g_over r) (g_over_marks r); has_tm (g_over r) (g_over_marks r) N (arr star W (g_apex r)) []]
         ++ pc_premise eqbK fs Θ qs ++
         [has_ctx (beta_ext eqbK fs Θ qs args (g_above r) (S j)) (g_above_marks r)])
        inv_verdict false
  end.

(* Lift.v's rows are the case [one], literally. *)
Theorem one_lift_map (r : row (K:=K)) W h : glift_map (of_row r) W (single h) = lift_map r W h.
Proof. reflexivity. Qed.
Theorem one_compare_map (r : row (K:=K)) N prev W h :
  gcompare_map (of_row r) N prev W (single h) 0 = compare_map r N W h.
Proof. reflexivity. Qed.

(* The cone of the one-object diagram at X is above ▸ (W → X): the context
   that a [one] body lives in, read as a substitution (see One_entry). *)
Theorem point_cone fs (D : Ctx K) W X :
  phi_ext eqbK fs (extend empty star) (single X) W D = extend D (arr star W X).
Proof. reflexivity. Qed.
End Cone.

(* BREP at a general Φ as a [many] row *)
Section Phi_row.
Context {K : Type} (phi : phi_name -> K) (eqbK : K -> K -> bool).

Definition phi_U E ms Θ tms θ fsd q (v : Sub K) : Tm K :=
  former (phi (mk_phi g_all 0 q 0)) (d_ctx E ms (d_ctx Θ tms (d_sub θ fsd))) v.
Definition phi_lam_ix P ns E ms Θ tms θ v W c fsd : Data K :=
  d_ctx P ns (d_ctx E ms (d_ctx Θ tms (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))).

(* The row data: Θ, its fillers, θ' = θ ∘ model : Θ → P ▸ E[v], and the legs *)
Definition phi_grow (fs : fillers (K:=K)) (qs : list (Tm K)) P ns q E ms Θ tms θ fsd (v : Sub K) : grow := {|
  g_over := P; g_over_marks := ns;
  g_above := instantiate P q v E; g_above_marks := ns ++ shift_marks (len P) q ms;
  g_apex := phi_U E ms Θ tms θ fsd q v;
  g_first := 0;
  g_shape := many fs Θ qs (compose K θ (model P q v E)) (fun t => leg_phi phi E ms Θ tms θ fsd q t (model P q v E)) tms;
  g_admits := fun _ _ => [];
  g_inv_only := false |}.

Definition phi_ok fs q E ms Θ tms θ (v c : Sub K) :=
  phi_decl eqbK q E ms Θ θ fs && theta_ok Θ tms && Nat.eqb (sub_len K v) q && Nat.eqb (sub_len K c) (len Θ).

Theorem phi_lift_map P ns q E ms Θ tms θ fsd fs v W c j : read_fillers fsd = Some fs ->
  phi_ok fs q E ms Θ tms θ v c = true ->
  phi_rule phi eqbK (mk_phi g_lam (len P) q j) (phi_lam_ix P ns E ms Θ tms θ v W c fsd) =
  Some (glift_map eqbK (phi_grow fs [] P ns q E ms Θ tms θ fsd v) W c).
Proof.
  intros rf ok. unfold phi_ok in ok. rewrite !andb_true_iff in ok. destruct ok as [[[d th] l] n].
  cbn [phi_rule phi_lam_ix g_kind g_q g_p g_j]. rewrite rf, d, th, l, n, Nat.eqb_refl. reflexivity.
Qed.

(* The earlier comparisons are β's own heads at the same index. *)
Theorem phi_compare_map P ns q E ms Θ tms θ fsd fs qsd v W c j : read_fillers fsd = Some fs ->
  phi_ok fs q E ms Θ tms θ v c = true -> hi_ok eqbK fs Θ (sub_terms qsd) = true -> pure_sub qsd = true ->
  t_pure eqbK fs Θ (sub_terms qsd) = true -> j < len Θ ->
  let ixL := phi_lam_ix P ns E ms Θ tms θ v W c fsd in
  let ix := d_sub qsd ixL in
  phi_rule phi eqbK (mk_phi g_beta (len P) q j) ix =
  Some (gcompare_map eqbK (phi_grow fs (sub_terms qsd) P ns q E ms Θ tms θ fsd v)
          (former (phi (mk_phi g_lam (len P) q 0)) ixL (id_sub_n K (len P)))
          (fun t => former (phi (mk_phi g_beta (len P) q t)) ix (id_sub_n K (len (instantiate P q v E))))
          W c j).
Proof.
  intros rf ok hi ps tp lt ixL ix. unfold phi_ok in ok. rewrite !andb_true_iff in ok. destruct ok as [[[d th] l] n].
  cbn [phi_rule phi_lam_ix ix ixL g_kind g_q g_p g_j]. rewrite rf, d, th, hi, ps, tp, l, n, Nat.eqb_refl.
  apply Nat.ltb_lt in lt. rewrite lt. reflexivity.
Qed.
End Phi_row.

(* [one] is [many] at a one-component cone. The [many] row at the one-object
   diagram X with leg r (entry_row) has the cone above ▸ (W → X) (point_cone),
   and the comparison type that the cylinder construction computes is Lift.v's
   (entry_compare_result, by computation). Its premises hold in exactly the
   worlds where the [one] row's hold, for the body h that the index carries
   after W: entry_lift_to_one and entry_compare_to_one in every world,
   entry_lift_from_one and entry_compare_from_one in every world with scoped
   values and room for the parameters, which every world of premises at an
   application is (premises_at_room). The direction from [one] uses that a
   typed term has a well formed type (Kernel/Presupposition.v), so it assumes
   that theorem's hypotheses on the kernel. *)
Section One_entry.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (eqbK : K -> K -> bool).
Context (kit : formers K) (stable : hook_stable (hook kit)) (good_kit : evidence_good sig kit)
  (results_typed : forall k ix r, head (rule_of kit) k ix = Some r -> result_typed sig kit r ix).
Local Abbreviation grows := (good_grows _ _ good_kit).
Local Abbreviation okp := (ok_premises sig kit).
Local Abbreviation inside := (premise_world sig).

Definition entry_row (fs : fillers (K:=K)) (r : row (K:=K)) : grow :=
  let g := of_row r in {| g_over := g_over g; g_over_marks := g_over_marks g; g_above := g_above g;
    g_above_marks := g_above_marks g; g_apex := g_apex g; g_first := g_first g;
    g_shape := many fs (extend empty star) [] (single (target r)) (fun _ => restrict r) [];
    g_admits := g_admits g; g_inv_only := g_inv_only g |}.

Lemma okp_app w p ix (hs ks : list (premise K)) : okp w p ix (hs ++ ks) -> okp w p ix hs * okp w p ix ks.
Proof.
  induction hs as [|h hs IH]; intros d; [split; [constructor|exact d]|]. cbn [app] in d.
  inversion d; subst; destruct (IH ltac:(assumption)) as [l r]; split; try exact r; econstructor; eassumption.
Qed.
Lemma app_okp w p ix (hs ks : list (premise K)) : okp w p ix hs -> okp w p ix ks -> okp w p ix (hs ++ ks).
Proof. intros d e. induction d; cbn [app]; [exact e|..]; econstructor; eauto. Qed.

Lemma id_typed w (D : Ctx K) : fitting sig w D -> ok_ctx sig kit w D -> ok_sub sig kit w D (id_sub_n K (len D)) D [].
Proof.
  induction D as [|D IH A]; intros fits wf; [now constructor|].
  assert (fits' : fitting sig w D) by (destruct fits as [l g]; split; [cbn [len] in l; lia|exact g]).
  inversion wf as [|? ? wfD a]; subst. cbn [len id_sub_n]. apply ok_snoc; [|now rewrite (proj1 (subst_identity _)); apply ok_var; [|apply last_lookup]|reflexivity].
  apply (ok_sub_weaken sig kit grows stable (good_weakens _ _ good_kit)); [exact (IH fits' wfD)|exact fits'|exact wf].
Qed.

(* One more entry in a premise context only adds a variable to its world. *)
Lemma inside_extend p w ns (D : Ctx K) A : scoped_sub (size w) (values w) -> p <= room sig w ->
  world_le sig kit (inside p w ns D) (inside p w ns (extend D A)).
Proof.
  intros scoped enough. split; [apply marks_le_refl|].
  unfold premise_world, viewed, stays, Worlds.room. cbn [size values ambient given len].
  rewrite !view_len, !view_size. exists (id_sub_n K (size w + (len D - p))). split; cbn [size values ambient].
  - now rewrite ?view_size, id_sub_len.
  - rewrite ?view_size. apply id_sub_scoped. lia.
  - rewrite ?view_size. apply keeps_same.
  - rewrite ?view_size. pose proof (viewed_scoped sig (premise_marks p (given w) ns) w p (len D) ns scoped enough) as v.
    unfold viewed in v. cbn [size values] in v. now rewrite view_size in v.
  - rewrite ?view_len, ?id_sub_len. unfold Worlds.room. cbn [values]. rewrite ?view_len, ?id_sub_len. lia.
  - unfold Worlds.room. cbn [values]. rewrite ?view_len. apply id_sub_scoped. lia.
  - intros i bound. unfold Worlds.room in bound. cbn [values] in bound. rewrite view_len in bound. rewrite (proj1 (proj2 (subst_identity _))), lookup_id_sub. cbn [subst_tm].
    rewrite !view_lookup by lia. reflexivity.
Qed.

Lemma has_marks_nil w G t : forallb (satisfies_mark sig kit w G t) [] = true.
Proof. reflexivity. Qed.

Lemma inv_ctx w p ix D ns rest : okp w p ix (has_ctx D ns :: rest) -> ok_ctx sig kit (inside p w ns D) D * okp w p ix rest.
Proof. intros d. inversion d; subst. split; assumption. Qed.
Lemma inv_tm w p ix D ns t A tags rest : okp w p ix (has_tm D ns t A tags :: rest) -> okp w p ix rest.
Proof. intros d. inversion d; subst. assumption. Qed.
Lemma inv_item w p ix D ns n A tags l rest : okp w p ix (has_item D ns n A tags l :: rest) ->
  { t : Tm K & (item n ix = Some t) * ok_tm sig kit (inside p w ns D) D t A * okp w p ix rest }%type.
Proof. intros d. inversion d; subst. eexists. repeat split; eassumption. Qed.
Lemma inv_sub w p ix D ns s E ks rest : okp w p ix (has_sub D ns s E ks :: rest) ->
  ok_sub sig kit (inside p w ns D) D s E ks * okp w p ix rest.
Proof. intros d. inversion d; subst. split; assumption. Qed.

Lemma inv_ty w p ix D ns A rest : okp w p ix (has_ty D ns A :: rest) -> ok_ty sig kit (inside p w ns D) D A * okp w p ix rest.
Proof. intros d. inversion d; subst. split; assumption. Qed.

Section Same.
Context (fs : fillers (K:=K)) (r : row (K:=K)) (W h : Tm K) (ix : Data K) (at_body : item (S (first r)) ix = Some h).

Theorem entry_lift_from_one w : okp w (len (over r)) ix (premises (lift_map r W h)) ->
  scoped_sub (size w) (values w) -> len (over r) <= room sig w ->
  okp w (len (over r)) ix (premises (glift_map eqbK (entry_row fs r) W (single h))).
Proof.
  intros d scoped enough. cbn [premises lift_map glift_map plain_rule entry_row of_row body_premises into phi_ext phi_ext_from len
    g_over g_over_marks g_above g_above_marks g_first g_apex g_shape g_admits app] in *.
  destruct (inv_ctx _ _ _ _ _ _ d) as [c0 f1]. pose proof (inv_tm _ _ _ _ _ _ _ _ _ f1) as f2.
  destruct (inv_item _ _ _ _ _ _ _ _ _ _ f2) as (t2 & [i2 t2'] & f3).
  destruct (inv_item _ _ _ _ _ _ _ _ _ _ f3) as (t3 & [i3 t3'] & rest).
  rewrite at_body in i3. injection i3 as <-.
  set (w1 := inside (len (over r)) w (above_marks r) (above r)) in *.
  assert (fits : fitting sig w1 (above r)).
  { split; [apply premise_room|]. now apply viewed_scoped. }
  assert (wf : ok_ctx sig kit w1 (above r)) by exact (ok_tm_ambient sig kit _ _ _ _ t3').
  pose proof (ok_type sig kit stable good_kit results_typed w1 _ _ _ fits t3') as a.
  inversion d; subst. inversion f1; subst. inversion f2; subst.
  constructor; [assumption|]. econstructor; [eassumption|eassumption|]. econstructor; [eassumption|eassumption|eassumption|].
  constructor.
  - pose proof (inside_extend (len (over r)) w (above_marks r) (above r) (arr star W (target r)) scoped enough) as le.
    apply ok_extend.
    + exact (ok_ctx_mono sig kit kit grows stable _ _ wf _ (premise_room _ _ _ _ _) le).
    + exact (ok_ty_mono sig kit kit grows stable _ _ _ a _ (premise_room _ _ _ _ _) le).
  - cbn [sub_terms the_body single sub_of_list app sub_lookup]. constructor.
    + apply ok_snoc; [exact (id_typed w1 _ fits wf)| |reflexivity]. now rewrite (proj1 (subst_identity _)).
    + exact rest.
Qed.

Theorem entry_lift_to_one w : okp w (len (over r)) ix (premises (glift_map eqbK (entry_row fs r) W (single h))) ->
  okp w (len (over r)) ix (premises (lift_map r W h)).
Proof.
  intros d. cbn [premises lift_map glift_map plain_rule entry_row of_row body_premises into phi_ext phi_ext_from len
    g_over g_over_marks g_above g_above_marks g_first g_apex g_shape g_admits app] in *.
  cbn [sub_terms the_body single sub_of_list app sub_lookup] in d.
  destruct (inv_ctx _ _ _ _ _ _ d) as [c0 f1]. pose proof (inv_tm _ _ _ _ _ _ _ _ _ f1) as f2.
  destruct (inv_item _ _ _ _ _ _ _ _ _ _ f2) as (t2 & [i2 t2'] & f3).
  destruct (inv_ctx _ _ _ _ _ _ f3) as [_ f4]. destruct (inv_sub _ _ _ _ _ _ _ _ _ f4) as [s1 rest].
  inversion s1 as [|? ? ? ? ? ? ? th]; subst. rewrite (proj1 (subst_identity _)) in th.
  inversion d; subst. inversion f1; subst. inversion f2; subst.
  constructor; [assumption|]. econstructor; [eassumption|eassumption|]. econstructor; [eassumption|eassumption|eassumption|].
  econstructor; [exact at_body|exact th|reflexivity|exact rest].
Qed.

(* The comparison: at the point diagram the cylinder's type is Lift.v's
   comparison type, and its context is above ▸ that type, which the result
   premise (has_ty) of both forms already makes well formed. *)
Theorem entry_compare_result N prev : result (gcompare_map eqbK (entry_row fs r) N prev W (single h) 0) =
  result (compare_map r N W h).
Proof. reflexivity. Qed.

Theorem entry_compare_from_one N prev w : okp w (len (over r)) ix (premises (compare_map r N W h)) ->
  scoped_sub (size w) (values w) -> len (over r) <= room sig w ->
  okp w (len (over r)) ix (premises (gcompare_map eqbK (entry_row fs r) N prev W (single h) 0)).
Proof.
  intros d scoped enough. cbn [premises compare_map plain_rule app] in d.
  destruct (inv_ctx _ _ _ _ _ _ d) as [c0 f1]. pose proof (inv_tm _ _ _ _ _ _ _ _ _ f1) as f2.
  destruct (inv_ty _ _ _ _ _ _ _ f2) as [a _].
  pose proof (inside_extend (len (over r)) w (above_marks r) (above r)
    (result (compare_map r N W h)) scoped enough) as le.
  inversion d; subst. inversion f1; subst.
  change (okp w (len (over r)) ix
    ([has_ctx (over r) (over_marks r); has_tm (over r) (over_marks r) N (arr star W (apex r)) [];
      has_ctx (extend (above r) (result (compare_map r N W h))) (above_marks r)] ++
     [has_ty (above r) (above_marks r) (result (compare_map r N W h))])).
  constructor; [assumption|]. econstructor; [eassumption|eassumption|]. constructor; [|exact f2].
  apply ok_extend.
  - exact (ok_ctx_mono sig kit kit grows stable _ _ (ok_ty_ambient sig kit _ _ _ a) _ (premise_room _ _ _ _ _) le).
  - exact (ok_ty_mono sig kit kit grows stable _ _ _ a _ (premise_room _ _ _ _ _) le).
Qed.

Theorem entry_compare_to_one N prev w :
  okp w (len (over r)) ix (premises (gcompare_map eqbK (entry_row fs r) N prev W (single h) 0)) ->
  okp w (len (over r)) ix (premises (compare_map r N W h)).
Proof.
  intros d.
  change (okp w (len (over r)) ix
    ([has_ctx (over r) (over_marks r); has_tm (over r) (over_marks r) N (arr star W (apex r)) [];
      has_ctx (extend (above r) (result (compare_map r N W h))) (above_marks r)] ++
     [has_ty (above r) (above_marks r) (result (compare_map r N W h))])) in d.
  destruct (inv_ctx _ _ _ _ _ _ d) as [c0 f1]. pose proof (inv_tm _ _ _ _ _ _ _ _ _ f1) as f2.
  destruct (inv_ctx _ _ _ _ _ _ f2) as [_ f3].
  inversion d; subst. inversion f1; subst.
  constructor; [assumption|]. econstructor; [eassumption|eassumption|exact f3].
Qed.
End Same.
End One_entry.
