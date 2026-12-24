(* Use the ordinary identity cover at an object from a checked declaration. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.RelativeImage Core.Subst Core.Cells
  Core.UniverseDeclarations Core.UniverseClosureChecking Core.UniverseClosureExamples.
From CaTTExp Require Import Core.IdentityCover.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation st := (@structure declaration_name).
Local Abbreviation cell := (@rule declaration_name).

Local Definition ordinary_name (k : head Empty_set) : K :=
  match k with
  | rule c => rule c
  | multimap m => multimap m
  | structure b => structure b
  | descent d => descent d
  | shape s => shape s
  | product p => product p
  | cone_list c => cone_list c
  | defined x => match x with end
  end.

Local Definition identity_image (A : Tm K) := relative_image st cell A A (unit_ star A).
Local Definition identity_projection (A : Tm K) := relative_image_projection st cell A A (unit_ star A).
Local Definition cover_type (A : Tm K) := eqv star (identity_image A) A.
Local Definition cover_triangle_type (A c : Tm K) :=
  eqv (hom (identity_image A) A) (arrow_of cell star (identity_image A) A c)
    (identity_projection A).

Local Definition parameters := relabel_ctx ordinary_name identity_cover_context.
Local Definition generic_cover := relabel_tm ordinary_name identity_cover.
Local Definition generic_triangle := relabel_tm ordinary_name identity_cover_arrow.

Lemma generic_declaration_cover_checked :
  checks K (declaration_table []) 60 parameters generic_cover (cover_type (var 0)) = true /\
  checks K (declaration_table []) 60 parameters generic_triangle
    (cover_triangle_type (var 0) generic_cover) = true.
Proof. vm_compute. split; reflexivity. Qed.

Definition declared_identity_cover (A : Tm K) :=
  subst_tm generic_cover (subs [A]).
Definition declared_identity_cover_triangle (A : Tm K) :=
  subst_tm generic_triangle (subs [A]).

Theorem declared_identity_cover_at es G A :
  ok_tm K (declaration_table es) G A star ->
  (ok_tm K (declaration_table es) G (declared_identity_cover A) (cover_type A) *
   ok_tm K (declaration_table es) G (declared_identity_cover_triangle A)
     (cover_triangle_type A (declared_identity_cover A)))%type.
Proof.
  intros typed.
  assert (included : includes_fields [] es).
  { intros [|k] j T; discriminate. }
  assert (args : ok_sub K (declaration_table es) G (subs [A]) parameters)
    by (constructor; [constructor|exact typed]).
  assert (scope : ctx_in parameters = true) by reflexivity.
  destruct generic_declaration_cover_checked as [first second].
  pose proof (declaration_tm_weaken _ _ _ _ _ included
    (snd (checks_sound _ _ _ _ _ _ first))) as cover.
  pose proof (declaration_tm_weaken _ _ _ _ _ included
    (snd (checks_sound _ _ _ _ _ _ second))) as triangle.
  split.
  - exact (tm_subst K (declaration_table es) _ _ _ args scope _ _ cover).
  - exact (tm_subst K (declaration_table es) _ _ _ args scope _ _ triangle).
Qed.

Local Definition seed_state :=
  {| declaration_fields := terminal_generation; universe_families := [0] |}.

Lemma seed_state_checked :
  check_universe_program 60 [Generate unit_object] = Some seed_state.
Proof.
  unfold check_universe_program.
  cbn [check_declarations admit_declaration declaration_fields universe_families empty_universe_state].
  now rewrite terminal_generation_checked.
Qed.

Theorem generated_labels_identity_cover :
  (ok_tm K (declaration_table (declaration_fields seed_state)) empty
    (declared_identity_cover (entry 0 0)) (cover_type (entry 0 0)) *
   ok_tm K (declaration_table (declaration_fields seed_state)) empty
    (declared_identity_cover_triangle (entry 0 0))
      (cover_triangle_type (entry 0 0) (declared_identity_cover (entry 0 0))))%type.
Proof.
  apply declared_identity_cover_at.
  apply (declaration_entry_typed seed_state 0 0 star empty).
  - exact (check_universe_program_sound _ _ _ seed_state_checked).
  - vm_compute. reflexivity.
Qed.

Print Assumptions declared_identity_cover_at.
Print Assumptions generated_labels_identity_cover.
