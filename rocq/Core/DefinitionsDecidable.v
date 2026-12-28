(* Typing over a checked list of definitions is decidable, and so is checking a list.

   Core/RuleDecidable.v gives the rows of a table a rank that falls. A definition adds one
   row, with no premises, whose arity and result may name the definitions before it. So the
   bonus of its name is the highest rank in its arity and result ([bonus_of]). The names
   after it do not occur there ([fresh_all]), so their bonuses do not change that rank.
   This holds over every table whose own rows fall for each bonus that keeps the bonuses of
   the table's own names ([base_falls]). The coherence rule is an instance
   ([defined_typing_decided], [definitions_decided]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractTable Core.Maps Core.Definitions Core.Registry Core.CheckerComplete Core.RuleDecidable.
Import ListNotations.

(* The rank reads the bonuses of the names that occur, and no others. *)
Section Agree.
Context {K : Type} (same : K -> K -> bool) (n : K) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat) (b b' : K -> nat).
Hypothesis agree : forall k, same k n = false -> b k = b' k.
Lemma rank_agrees : (forall A, fresh_ty same n A = true -> h_ty b cap weight A = h_ty b' cap weight A) /\ (forall t, fresh_tm same n t = true -> h_tm b cap weight t = h_tm b' cap weight t) /\
  (forall G, fresh_ctx same n G = true -> h_ctx b cap weight G = h_ctx b' cap weight G) /\ (forall s, fresh_sub same n s = true -> h_sub b cap weight s = h_sub b' cap weight s) /\
  (forall d, fresh_data same n d = true -> h_data b cap weight d = h_data b' cap weight d /\ h_first b cap weight d = h_first b' cap weight d).
Proof.
  apply syntax_data_ind; intros; cbn [fresh_ty fresh_tm fresh_ctx fresh_sub fresh_data] in *; rewrite ?andb_true_iff, ?negb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H | H : ?c = true -> _, h : ?c = true |- _ => specialize (H h) end;
    unfold h_first in *; simpl;
    try rewrite agree by assumption; repeat match goal with H : _ = _ |- _ => rewrite H; clear H end; auto.
Qed.
End Agree.

Section Listed.
Context {K : Type} (base : table K) (reserved : K -> bool) (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Local Notation same := (same_name K base).
Hypothesis same_refl : forall k, same k k = true.
Hypothesis unreserved : forall k ix, reserved k = false -> term_rows K base k ix = None.
(* The rows of the table fall, over any definitions, when only names that are not the
   table's own get another bonus. *)
Hypothesis base_falls : forall defs b, (forall k, reserved k = true -> b k = bonus k) ->
  forall k ix r, term_rows K base k ix = Some r -> ok_all K (with_definitions base defs) (given r) -> falls_at b cap weight k ix r.

Fixpoint bonus_of (es : list (K * definition)) : K -> nat := match es with
  | [] => bonus
  | (n, d) :: es => fun k => if same k n then Nat.max (h_ctx (bonus_of es) cap weight (def_arity d)) (h_ty (bonus_of es) cap weight (def_result d)) else bonus_of es k end.
Lemma bonus_kept es : ok_list base reserved es -> forall k, reserved k = true -> bonus_of es k = bonus k.
Proof.
  induction 1 as [|n d es all IH free _ _ _ _ _]; intros k own; [reflexivity|]. cbn [bonus_of].
  destruct (same k n) eqn:e; [|now apply IH]. apply (same_name_sound K base) in e. subst. congruence.
Qed.
Lemma bonus_fresh n d es e : fresh_entry base n e = true ->
  h_ctx (bonus_of ((n, d) :: es)) cap weight (def_arity e) = h_ctx (bonus_of es) cap weight (def_arity e) /\
  h_ty (bonus_of ((n, d) :: es)) cap weight (def_result e) = h_ty (bonus_of es) cap weight (def_result e).
Proof.
  intros f. unfold fresh_entry in f. apply andb_true_iff in f as [f1 f2].
  destruct (rank_agrees same n cap weight (bonus_of ((n, d) :: es)) (bonus_of es)) as (tys & _ & ctxs & _); [|now rewrite tys, ctxs].
  intros k other. cbn [bonus_of]. now rewrite other.
Qed.
Lemma listed_falls es : ok_list base reserved es -> forall k d, registered base es k = Some d ->
  h_ctx (bonus_of es) cap weight (def_arity d) <= bonus_of es k /\ h_ty (bonus_of es) cap weight (def_result d) <= bonus_of es k.
Proof.
  induction 1 as [|n d es all IH _ _ own later _ _]; [discriminate|]. intros k e here. cbn [registered] in here.
  destruct (same k n) eqn:is_n.
  - injection here as <-. cbn [def_arity def_result]. destruct (bonus_fresh n d es d own) as [-> ->]. cbn [bonus_of]. rewrite is_n. lia.
  - destruct (bonus_fresh n d es e (registered_fresh base n es k e later here)) as [-> ->]. cbn [bonus_of]. rewrite is_n. exact (IH k e here).
Qed.
Lemma defined_falls es : ok_list base reserved es -> let T := with_definitions base (registered base es) in let b := bonus_of es in
  forall k ix r, term_rows K T k ix = Some r -> ok_all K T (given r) -> falls_at b cap weight k ix r.
Proof.
  intros all T b k ix r found typed. cbn [T term_rows with_definitions] in found. destruct (registered base es k) as [d|] eqn:here.
  - destruct ix; try discriminate. injection found as <-. destruct (listed_falls es all k d here) as [x y].
    destruct (high_is b cap weight) as (h1 & _ & h3 & _). unfold falls_at. rewrite h1, h3. unfold rank. cbn [def_row arity result premises h_data size].
    repeat split; [unfold b; lia..|constructor].
  - exact (base_falls (registered base es) b (bonus_kept es all) k ix r found typed).
Qed.

(* Typing over the list *)
Definition defined_dec es : Ctx K -> Tm K -> Ty K -> bool := decide K (with_definitions base (registered base es)) (rank (bonus_of es) cap weight).
Theorem defined_dec_iff es : ok_list base reserved es -> let T := with_definitions base (registered base es) in
  forall G t A, defined_dec es G t A = true <-> inhabited (ok_ctx K T G * ok_tm K T G t A).
Proof. intros all T G t A. apply (decide_iff K T same_refl). exact (defined_falls es all). Qed.

(* Checking a list: each arity and body with the fuel that its own rank gives *)
Fixpoint list_dec (es : list (K * definition)) : bool := match es with
  | [] => true
  | (n, d) :: es => list_dec es && (negb (reserved n || is_var (def_body d)) && (fresh_entry base n d && (fresh_all base n es &&
      decide K (with_definitions base (registered base es)) (rank (bonus_of es) cap weight) (def_arity d) (def_body d) (def_result d)))) end.
Theorem list_dec_iff es : list_dec es = true <-> inhabited (ok_list base reserved es).
Proof.
  induction es as [|[n d] es IH]; [split; [repeat constructor|reflexivity]|]. cbn [list_dec].
  rewrite !andb_true_iff, IH, negb_true_iff, orb_false_iff. split.
  - intros ([all] & (own & body) & f1 & f2 & run).
    apply (decide_iff K (with_definitions base (registered base es)) same_refl (rank (bonus_of es) cap weight) (defined_falls es all)) in run as [[arity_ typed]]. constructor. now constructor.
  - intros [all]. inversion all as [|n' d' es' all' own body f1 f2 arity_ typed]; subst. repeat split; auto.
    apply (decide_iff K (with_definitions base (registered base es)) same_refl (rank (bonus_of es) cap weight) (defined_falls es all')). now constructor.
Qed.
End Listed.

(* The table with the coherence rule *)
Section Rule.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation T := (kernel_table eq_name eq_sound).
Lemma rule_base_falls : forall defs b, (forall k, is_rule k = true -> b k = rule_bonus k) ->
  forall k ix r, term_rows (named N) T k ix = Some r -> ok_all (named N) (with_definitions T defs) (given r) -> falls_at b 0 no_weight k ix r.
Proof.
  intros defs b own [c|n] ix r found all; [|discriminate].
  assert (calm_ : forall G A, ok_ty (named N) (with_definitions T defs) G A -> calm b 0 no_weight A) by
    (intros G A d; apply low_calm; exact (typed_low (with_definitions T defs) (fun _ => le_n 1) G A d)).
  assert (via : b (rule (via_name true)) = S (b (rule (via_name false)))) by now rewrite !own.
  assert (con_ : b (rule (con_name true)) = S (b (rule (con_name false)))) by now rewrite !own.
  assert (eqv_ : 2 <= b (rule (eqv_name false)) /\ b (rule (eqv_name true)) = S (b (rule (eqv_name false)))) by (rewrite !own by reflexivity; split; [apply le_n|reflexivity]).
  exact (rule_falls rule b 0 no_weight (own (rule plain_name) eq_refl) (fun _ _ _ _ => eq_refl) via con_ eqv_ _ _ _ (same_name_sound _ T) (with_definitions T defs) calm_ c ix r found all).
Qed.
Definition typed_over := defined_dec T (@rule_bonus N) 0 no_weight.
Definition definitions_dec := list_dec T is_rule (@rule_bonus N) 0 no_weight.
Theorem definitions_decided es : definitions_dec es = true <-> inhabited (ok_list T is_rule es).
Proof. exact (list_dec_iff T is_rule rule_bonus 0 no_weight (same_named_refl eq_name eq_refl_) rule_base_falls es). Qed.
Theorem defined_typing_decided es : definitions_dec es = true -> let D := with_definitions T (registered T es) in
  forall G t A, typed_over es G t A = true <-> inhabited (ok_ctx (named N) D G * ok_tm (named N) D G t A).
Proof. intros all. apply definitions_decided in all as [all]. exact (defined_dec_iff T is_rule rule_bonus 0 no_weight (same_named_refl eq_name eq_refl_) rule_base_falls es all). Qed.
End Rule.

(* Runs, with computed fuel: a list of two definitions is accepted, and refused when the
   second is used before it is made. Then a term over the list, at its type and at another. *)
From CaTTExp Require Import Core.RegistryExamples.
Local Notation dec := (definitions_dec Nat.eqb same_nat_sound).
Example lists : (dec listed, dec [(defined 0, sym_def); (defined 1, twice_def)]) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* An arity that is not a context is refused where it is written, also when its body does not use the bad entry. *)
Example bad_arity_refused : dec [(defined 0, {| def_arity := extend edge (eqv star (var 7) (var 9)); def_result := def_result sym_def; def_body := def_body sym_def |})] = false.
Proof. vm_compute. reflexivity. Qed.
Example over_the_list : let t := former (defined 1) d_nil (ids 3) in let d := typed_over Nat.eqb same_nat_sound listed edge t in
  (d (eqv star (var 0) (var 1)), d (eqv star (var 1) (var 0))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
