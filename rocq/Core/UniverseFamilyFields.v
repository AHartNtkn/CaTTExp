(* The family list of a formed declaration program points to actual
   generation blocks. Their label, decoded carrier and projection keep
   the types assigned by the generation template. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.FibData
  Core.UniverseDeclarations Core.UniverseClosureChecking.
Import ListNotations.

Local Abbreviation K := (head declaration_name).

Theorem declared_family_lookup state family :
  declarations_formed state ->
  In family (universe_families state) ->
  exists seed, nth_error (declaration_fields state) family = Some (generated_fields family seed).
Proof.
  intros formed. induction formed as
    [|state seed earlier IH scope typed fields|
      fuel state chosen diagram base total earlier IH checked fields]; cbn [declaration_fields universe_families].
  - contradiction.
  - intros member. apply in_app_iff in member as [old|[eq|none]].
    + destruct (IH old) as [old_seed found].
      exists old_seed. rewrite nth_error_app1; [exact found|].
      apply nth_error_Some. congruence.
    + subst family. exists seed. rewrite nth_error_app2 by reflexivity.
      now rewrite Nat.sub_diag.
    + contradiction.
  - intros member. destruct (IH member) as [seed found].
    exists seed. rewrite nth_error_app1; [exact found|].
    apply nth_error_Some. congruence.
Qed.

Theorem declared_family_types state family :
  declarations_formed state ->
  In family (universe_families state) ->
  (field_type (declaration_fields state) family 0 = Some star /\
   field_type (declaration_fields state) family 3 = Some star /\
   field_type (declaration_fields state) family 4 = Some (hom (entry family 3) (entry family 0))).
Proof.
  intros formed member. destruct (declared_family_lookup _ _ formed member) as [seed found].
  unfold field_type. rewrite found. vm_compute. repeat split; reflexivity.
Qed.

Theorem declared_family_typed state family G :
  declarations_formed state ->
  In family (universe_families state) ->
  let T := declaration_table (declaration_fields state) in
  (ok_tm K T G (entry family 0) star *
   ok_tm K T G (entry family 3) star *
   ok_tm K T G (entry family 4) (hom (entry family 3) (entry family 0)))%type.
Proof.
  intros formed member. destruct (declared_family_types _ _ formed member) as [labels [decoded projection]].
  repeat split; now apply declaration_entry_typed.
Qed.

Print Assumptions declared_family_lookup.
Print Assumptions declared_family_types.
Print Assumptions declared_family_typed.
