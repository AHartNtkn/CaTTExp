From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks Kernel.Rules Kernel.Worlds Kernel.Definitions
  Kernel.Brep Kernel.BrepNatural.
Import ListNotations.

(* The object hook for grpd_k marks (port-scope R7; spec 03 §3.2 and 09 §9.1).
   One recursion over object terms. Its BREP case is (O-init-g)/(T-init) in the
   positive fragment of Kernel/Brep.v: the initial algebra ∀_E at a sort is
   grpd_g, g = max(1, the grades of the parameters that are sources of
   operations), when every operation's source is a sort or a parameter
   variable and every inv mark of an operation is on some X → X. Sources
   that are compound object terms give no grade.
   The rule is (O-init-g); (T-init) concludes trunc and is cited only for the
   condition on Δ (only X → X may be inv).
   The other cases of the kernel's hook (FULL with object marks, from "Prove
   SUB's binder laws") enter as [extra], which sees the marks and the term, and
   [extra_node], which sees a former's head, index and the computed grades of
   its arguments. Their obligations are hypotheses below. *)

Section Grades.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (brep : brep_name -> K) (eqk : K -> K -> bool) (as_brep : K -> option brep_name).
Hypothesis as_brep_sound : forall k b, as_brep k = Some b -> k = brep b.
Context (extra : marks -> Tm K -> list nat) (extra_node : K -> Data K -> list (list nat) -> list nat)
  (cells : Tm K -> Ty K -> verdict).

Definition is_all (b : brep_name) := match b_kind b with b_all => true | _ => false end.

(* The parameters that are sources of operations, or None outside the fragment *)
Fixpoint srcs q (E : Ctx K) : option (list nat) :=
  match E with
  | empty => Some []
  | extend E' A =>
      if Nat.leb (len (extend E' A)) q then Some [] else
      match srcs q E', A with
      | Some js, star => Some js
      | Some js, arr star (var j) (var _) => if Nat.ltb j q then Some (j :: js) else Some js
      | _, _ => None
      end
  end.

Definition same_sort_op (E : Ctx K) d :=
  match lookup E d with Some (arr star (var j) (var k)) => Nat.eqb j k | _ => false end.
Definition inv_ok q (E : Ctx K) (es : marks) :=
  forallb (fun '(d, m) => match m with inv => Nat.ltb d q || same_sort_op E d | _ => true end) es.

Fixpoint list_min (l : list nat) : option nat :=
  match l with
  | [] => None
  | g :: l' => Some (match list_min l' with None => g | Some m => Nat.min g m end)
  end.
Fixpoint bound (os : list (option nat)) : option nat :=
  match os with
  | [] => Some 0
  | o :: os' => match o, bound os' with Some g, Some h => Some (Nat.max g h) | _, _ => None end
  end.

Definition mu_rule (b : brep_name) (ix : Data K) (args : list (list nat)) : list nat :=
  match ix with
  | d_ctx E es d_nil =>
      if is_all b && declaration eqk (b_q b) (b_i b) E es && inv_ok (b_q b) E es then
        match srcs (b_q b) E with
        | Some js =>
            match bound (map (fun j => list_min (nth j args [])) js) with
            | Some g => [Nat.max 1 g]
            | None => []
            end
        | None => []
        end
      else []
  | _ => []
  end.

Fixpoint all_grades (ms : marks) (t : Tm K) {struct t} : list nat :=
  declared_grades ms t ++ extra ms t ++
  match t with
  | former k ix s => extra_node k ix (all_args ms s) ++
      match as_brep k with Some b => mu_rule b ix (all_args ms s) | None => [] end
  | _ => []
  end
with all_args (ms : marks) (s : Sub K) {struct s} : list (list nat) :=
  match s with sub_empty => [] | sub_extend s' u => all_args ms s' ++ [all_grades ms u] end.

Definition mu_node ms (t : Tm K) : list nat :=
  match t with
  | former k ix s => match as_brep k with Some b => mu_rule b ix (all_args ms s) | None => [] end
  | _ => []
  end.
Definition xnode ms (t : Tm K) : list nat :=
  match t with former k ix s => extra_node k ix (all_args ms s) | _ => [] end.
Definition node ms (t : Tm K) : list nat := xnode ms t ++ mu_node ms t.

Definition grade_hooks : hooks K := {| cell_hook := cells; object_hook := fun ms t => extra ms t ++ node ms t |}.
Local Abbreviation h := (Some grade_hooks).

Lemma all_grades_eq ms t : all_grades ms t = object_grades h ms t.
Proof. destruct t; reflexivity. Qed.

(* Facts about grades *)
Lemma grades_app_l gs hs ks : grades_le gs ks -> grades_le hs ks -> grades_le (gs ++ hs) ks.
Proof. intros one two g here. apply in_app_iff in here as [here|here]; auto. Qed.
Lemma grades_into gs hs ks : grades_le gs hs -> (forall g, In g hs -> In g ks) -> grades_le gs ks.
Proof. intros le sub g here. apply le in here as (g' & less & here). exists g'. auto. Qed.
Lemma grades_nil hs : grades_le [] hs.
Proof. intros g []. Qed.

Lemma list_min_none l : list_min l = None -> l = [].
Proof. destruct l; [reflexivity|discriminate]. Qed.
Lemma list_min_spec l m : list_min l = Some m -> In m l /\ forall x, In x l -> m <= x.
Proof.
  revert m. induction l as [|g l IH]; intros m; [discriminate|]. cbn [list_min].
  destruct (list_min l) as [m'|] eqn:rest; intros [= <-].
  - destruct (IH m' eq_refl) as [inside least]. split.
    + destruct (Nat.min_spec g m') as [[_ ->]|[_ ->]]; [now left|now right].
    + intros x [<-|there]; [lia|]. specialize (least x there). lia.
  - apply list_min_none in rest. subst l. split; [now left|]. intros x [<-|[]]. lia.
Qed.
Lemma list_min_le gs hs m : grades_le gs hs -> list_min gs = Some m ->
  exists m', list_min hs = Some m' /\ m' <= m.
Proof.
  intros le found. apply list_min_spec in found as [inside _].
  apply le in inside as (g' & less & there).
  destruct (list_min hs) as [m'|] eqn:hmin.
  - exists m'. split; [reflexivity|]. apply list_min_spec in hmin as [_ least]. specialize (least g' there). lia.
  - apply list_min_none in hmin. subst hs. destruct there.
Qed.

Definition opt_le (a b : option nat) := forall g, a = Some g -> exists g', b = Some g' /\ g' <= g.

Lemma bound_le os ps : Forall2 opt_le os ps -> forall g, bound os = Some g -> exists g', bound ps = Some g' /\ g' <= g.
Proof.
  induction 1 as [|o p os ps here rest IH]; intros g found; cbn [bound] in *.
  - exists 0. split; [reflexivity|]. lia.
  - destruct o as [a|]; [|discriminate]. destruct (bound os) as [c|] eqn:bo; [|discriminate].
    injection found as <-. destruct (here a eq_refl) as (a' & -> & la). destruct (IH c eq_refl) as (c' & -> & lc).
    exists (Nat.max a' c'). split; [reflexivity|]. lia.
Qed.

Lemma nth_le (A B : list (list nat)) j : Forall2 grades_le A B -> grades_le (nth j A []) (nth j B []).
Proof.
  intros all. revert j. induction all as [|a b A B here rest IH]; intros j.
  - destruct j; apply grades_nil.
  - destruct j; [exact here|apply IH].
Qed.

Lemma mu_rule_le b ix ix' A B :
  (forall E es, ix = d_ctx E es d_nil -> exists E', ix' = d_ctx E' es d_nil /\
     (declaration eqk (b_q b) (b_i b) E es = true -> declaration eqk (b_q b) (b_i b) E' es = true) /\
     (inv_ok (b_q b) E es = true -> inv_ok (b_q b) E' es = true) /\
     (forall js, srcs (b_q b) E = Some js -> srcs (b_q b) E' = Some js)) ->
  Forall2 grades_le A B -> grades_le (mu_rule b ix A) (mu_rule b ix' B).
Proof.
  intros shape args. unfold mu_rule at 1.
  destruct ix as [|E es [| | | |]| | |]; try apply grades_nil.
  destruct (shape E es eq_refl) as (E' & -> & dec & iok & src).
  destruct (is_all b) eqn:all; [|apply grades_nil].
  destruct (declaration eqk (b_q b) (b_i b) E es) eqn:d; [|apply grades_nil].
  destruct (inv_ok (b_q b) E es) eqn:io; [|apply grades_nil]. cbn [andb].
  destruct (srcs (b_q b) E) as [js|] eqn:sj; [|apply grades_nil].
  destruct (bound (map (fun j => list_min (nth j A [])) js)) as [g|] eqn:bd; [|apply grades_nil].
  unfold mu_rule. rewrite all, (dec eq_refl), (iok eq_refl), (src js eq_refl). cbn [andb].
  assert (pointwise : Forall2 opt_le (map (fun j => list_min (nth j A [])) js) (map (fun j => list_min (nth j B [])) js)).
  { clear -args. induction js as [|j js IH]; cbn [map]; [constructor|].
    constructor; [|exact IH]. intros m found. exact (list_min_le _ _ m (nth_le A B j args) found). }
  destruct (bound_le _ _ pointwise g bd) as (g' & -> & less).
  intros x [<-|[]]. exists (Nat.max 1 g'). split; [lia|now left].
Qed.

Lemma node_into ms t : forall g, In g (node ms t) -> In g (object_grades h ms t).
Proof. intros g here. unfold object_grades. cbn [object_hook grade_hooks]. rewrite !in_app_iff. auto. Qed.
Lemma mu_into ms t : forall g, In g (mu_node ms t) -> In g (object_grades h ms t).
Proof. intros g here. apply node_into. unfold node. apply in_app_iff. now right. Qed.
Lemma xnode_into ms t : forall g, In g (xnode ms t) -> In g (object_grades h ms t).
Proof. intros g here. apply node_into. unfold node. apply in_app_iff. now left. Qed.
Lemma extra_into ms t : forall g, In g (extra ms t) -> In g (object_grades h ms t).
Proof. intros g here. unfold object_grades. cbn [object_hook grade_hooks]. rewrite !in_app_iff. auto. Qed.

(* Stability under substitution, given that the extra cases are stable *)
Hypothesis extra_stable : forall ms ns r t, scoped_tm (sub_len K r) t -> keeps_objects h ms ns r ->
  grades_le (extra ms t) (object_grades h ns (subst_tm K t r)).
Hypothesis extra_node_mono : forall k ix A B, Forall2 grades_le A B -> grades_le (extra_node k ix A) (extra_node k ix B).

Fixpoint grades_subst ms ns r t (scope : scoped_tm (sub_len K r) t) (kept : keeps_objects h ms ns r) {struct t} :
  grades_le (object_grades h ms t) (object_grades h ns (subst_tm K t r))
with args_subst ms ns r s (scope : scoped_sub (sub_len K r) s) (kept : keeps_objects h ms ns r) {struct s} :
  Forall2 grades_le (all_args ms s) (all_args ns (compose K s r)).
Proof.
  - unfold object_grades at 1. cbn [object_hook grade_hooks].
    apply grades_app_l; [|apply grades_app_l; [now apply extra_stable|]].
    + destruct t as [x| | |]; try apply grades_nil.
      intros g here. apply declared_at in here as (y & [= <-] & here). exact (kept x g scope here).
    + destruct t as [x|D A s|k|k ix s]; try apply grades_nil. unfold node. apply grades_app_l.
      * apply (grades_into _ (xnode ns (subst_tm K (former k ix s) r))); [|apply xnode_into].
        cbn [xnode subst_tm]. apply extra_node_mono. exact (args_subst ms ns r s scope kept).
      * cbn [mu_node]. destruct (as_brep k) as [b|] eqn:dec; [|apply grades_nil].
        apply (grades_into _ (mu_node ns (subst_tm K (former k ix s) r))); [|apply mu_into].
        cbn [subst_tm mu_node]. rewrite dec. apply mu_rule_le; [|exact (args_subst ms ns r s scope kept)].
        intros E es ->. exists E. repeat split; auto.
  - destruct s as [|s u]; cbn [all_args compose]; [constructor|].
    destruct scope as [scope_s scope_u]. apply Forall2_app; [exact (args_subst ms ns r s scope_s kept)|].
    constructor; [|constructor]. rewrite !all_grades_eq. exact (grades_subst ms ns r u scope_u kept).
Qed.

(* Unfolding opaque definitions, for a table that defines no BREP name that has a rule *)
Section Unfold.
Context (defs : definitions sig).
Hypothesis eqk_sound : forall k l, eqk k l = true -> k = l.
Hypothesis eqk_refl : forall k, eqk k k = true.
Hypothesis separate : forall b ix r, brep_rule brep eqk b ix = Some r -> defs (brep b) = None.
Hypothesis bodies : scoped_bodies sig defs.
Hypothesis extra_natural : forall ms t, grades_le (extra ms t) (object_grades h ms (unfold_tm sig defs t)).
(* The argument grades only grow under unfolding (args_unfold below), so with
   extra_node_mono only the head and the index are left to compare. *)
Hypothesis extra_node_free : forall k ix A, extra_node k ix A <> [] -> defs k = None.
Hypothesis extra_node_natural : forall k ix A,
  grades_le (extra_node k ix A) (extra_node k (unfold_data sig defs ix) A).

Lemma u_srcs q E js : srcs q E = Some js -> srcs q (unfold_ctx sig defs E) = Some js.
Proof.
  revert js. induction E as [|E IH A]; intros js; [easy|]. cbn [srcs unfold_ctx len].
  rewrite (u_len sig defs E).
  destruct (Nat.leb (S (len E)) q); [easy|].
  destruct (srcs q E) as [js'|]; [|discriminate]. rewrite (IH js' eq_refl).
  destruct A as [|[|B a c] t u]; try discriminate; try easy.
  destruct t; try discriminate. destruct u; try discriminate. easy.
Qed.

Lemma u_same_sort E d : same_sort_op E d = true -> same_sort_op (unfold_ctx sig defs E) d = true.
Proof.
  unfold same_sort_op. rewrite (u_lookup sig defs E d).
  destruct (lookup E d) as [[|[|B a c] t u]|]; try discriminate.
  destruct t; try discriminate. destruct u; try discriminate. easy.
Qed.

Lemma u_inv_ok q E es : inv_ok q E es = true -> inv_ok q (unfold_ctx sig defs E) es = true.
Proof.
  unfold inv_ok. rewrite !forallb_forall. intros all [d m] here. specialize (all (d, m) here).
  destruct m; try exact all. apply orb_true_iff in all as [low|same]; apply orb_true_iff; [now left|].
  right. now apply u_same_sort.
Qed.

Fixpoint grades_unfold ms t {struct t} :
  grades_le (object_grades h ms t) (object_grades h ms (unfold_tm sig defs t))
with args_unfold ms s {struct s} : Forall2 grades_le (all_args ms s) (all_args ms (unfold_sub sig defs s)).
Proof.
  - unfold object_grades at 1. cbn [object_hook grade_hooks].
    apply grades_app_l; [|apply grades_app_l; [apply extra_natural|]].
    + destruct t as [x| | |]; try apply grades_nil. intros g here. exists g. split; [lia|].
      unfold object_grades. apply in_app_iff. left. exact here.
    + destruct t as [x|D A s|k|k ix s]; try apply grades_nil. unfold node. apply grades_app_l.
      { cbn [xnode]. destruct (extra_node k ix (all_args ms s)) as [|g0 gs] eqn:given; [apply grades_nil|].
        assert (free : defs k = None) by (apply (extra_node_free k ix (all_args ms s)); now rewrite given).
        rewrite <- given. cbn [unfold_tm]. rewrite free.
        apply (grades_into _ (xnode ms (former k (unfold_data sig defs ix) (unfold_sub sig defs s)))); [|apply xnode_into].
        cbn [xnode]. eapply grades_trans; [apply extra_node_natural|].
        apply extra_node_mono. exact (args_unfold ms s). }
      cbn [mu_node]. destruct (as_brep k) as [b|] eqn:dec; [|apply grades_nil].
      apply (grades_into _ (mu_node ms (unfold_tm sig defs (former k ix s)))); [|apply mu_into].
      pose proof (as_brep_sound k b dec) as ->.
      intros g here. assert (free : defs (brep b) = None).
      { unfold mu_rule in here. destruct ix as [|E es [| | | |]| | |]; try destruct here.
        destruct b as [[] p q i]; cbn [is_all b_kind b_q b_i andb] in here; try destruct here.
        destruct (declaration eqk q i E es) eqn:d; [|destruct here].
        eapply (separate _ (d_ctx E es d_nil)). cbn [brep_rule b_kind b_p b_q b_i]. rewrite d. reflexivity. }
      revert g here. cbn [unfold_tm]. rewrite free. cbn [mu_node]. rewrite dec.
      apply mu_rule_le; [|exact (args_unfold ms s)].
      intros E es ->. exists (unfold_ctx sig defs E). split; [reflexivity|].
      split; [apply (u_declaration sig eqk defs eqk_sound eqk_refl bodies)|]. split; [apply u_inv_ok|apply u_srcs].
  - destruct s as [|s u]; cbn [all_args unfold_sub]; [constructor|].
    apply Forall2_app; [exact (args_unfold ms s)|]. constructor; [|constructor].
    rewrite !all_grades_eq. exact (grades_unfold ms u).
Qed.
End Unfold.
End Grades.
