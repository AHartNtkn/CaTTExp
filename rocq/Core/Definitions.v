(* Opaque definitions in the kernel without marks. A definition is a name with
   an arity and a type. No rule reads its body. Unfolding every definition takes
   a derivation to one in the table without them, so definitions prove nothing
   new (Core/Maps.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Maps.
Import ListNotations.

Section Definitions.
Context {K : Type} (base : table K).
Record definition := { def_arity : Ctx K; def_result : Ty K; def_body : Tm K }.
Definition definitions := K -> option definition.
Definition def_row (d : definition) : row K := {| premises := []; arity := def_arity d; result := def_result d |}.
Definition with_definitions (defs : definitions) : table K := {|
  term_rows := fun k ix => match defs k with Some d => match ix with d_nil => Some (def_row d) | _ => None end | None => term_rows K base k ix end;
  same_name := same_name K base; same_name_sound := same_name_sound K base;
  pasting := pasting K base; coherence_case := coherence_case K base; operation_case := operation_case K base; width := width K base; width_subst := width_subst K base; width_former := width_former K base |}.

(* The body of a definition is stored with earlier definitions unfolded. *)
Definition unfold (defs : definitions) : table_map := {|
  tm_image := fun k _ ix => match defs k with Some d => Some (len (def_arity d), def_body d) | None => itself base k ix end;
  reverse := fun _ => false; coh_image := fun _ _ => coh; coh_image_subst := fun _ _ D A r s => eq_refl |}.

(* What the table without definitions has to satisfy. The rules must not see a
   definition: if no definition has the name of a rule, a rule's row computed
   from unfolded data is the unfolded row, and so for the side conditions on
   variables and coherences. The body of a definition is not a single variable:
   the coherence rule looks for variables at the ends of cells, and would take
   another one after such a definition is unfolded. *)
Definition separate (defs : definitions) := (forall k ix r, term_rows K base k ix = Some r -> defs k = None) /\ (forall k d, defs k = Some d -> is_var (def_body d) = false).
Lemma separate_itself defs k ix0 ix r : separate defs -> term_rows K base k ix = Some r ->
  tm_image (unfold defs) k ix0 ix = Some (len (arity r), former k ix (ids (len (arity r)))).
Proof. intros [apart _] found. cbn. now rewrite (apart k ix r found); unfold itself; rewrite found. Qed.
Lemma unfold_solid_image defs k ix0 ix n t : separate defs -> tm_image (unfold defs) k ix0 ix = Some (n, t) -> is_var t = false.
Proof.
  intros [_ body]. cbn. destruct (defs k) as [d|] eqn:e; [intros [= _ <-]; exact (body k d e)|]. unfold itself. destruct (term_rows K base k ix); [|discriminate]. now intros [= _ <-].
Qed.
Lemma unfold_solid defs t : separate defs -> is_var t = false -> is_var (map_tm (unfold defs) t) = false.
Proof.
  intros sep. destruct t as [i|D A s|k ix s]; [discriminate|reflexivity|]. intros _. change (is_var (put_tm (tm_image (unfold defs) k ix (map_data (unfold defs) ix)) (map_sub (unfold defs) s)) = false).
  unfold put_tm. destruct (tm_image (unfold defs) k ix _) as [[n t]|] eqn:e; [|reflexivity]. destruct (_ && _); [|reflexivity]. pose proof (unfold_solid_image _ _ _ _ _ _ sep e) as v. now destruct t.
Qed.
Record natural : Type := {
  rows_natural : forall defs, separate defs -> forall k ix r, term_rows K base k ix = Some r -> ok_all K (with_definitions defs) (given r) ->
    term_rows K base k (map_data (unfold defs) ix) = Some (map_row (unfold defs) r);
  pasting_natural : forall defs D, let m := unfold defs in deep_ctx D = true -> pasting K base (map_ctx m D) = pasting K base D;
  side_natural : forall defs D A t u, let m := unfold defs in deep_ctx D = true -> deep_ty (arr A t u) = true ->
    coherence_case K base (map_ctx m D) (map_ty m A) (map_tm m t) (map_tm m u) = coherence_case K base D A t u /\
    operation_case K base (map_ctx m D) (map_ty m A) (map_tm m t) (map_tm m u) = operation_case K base D A t u;
  (* an object keeps its inputs, so a cell's gap stays a gap (Typing.v, gap_ok) *)
  width_natural : forall defs, separate defs -> forall G t, ok_tm K (with_definitions defs) G t star ->
    Nat.max 1 (width K base t) <= Nat.max 1 (width K base (map_tm (unfold defs) t)) }.
Context (nat_ : natural).

Definition entry_ok (defs : definitions) (d : definition) : Type :=
  ok_tm K base (map_ctx (unfold defs) (def_arity d)) (def_body d) (map_ty (unfold defs) (def_result d)).

Section Conservative.
Context (defs : definitions) (apart : separate defs) (entries : forall k d, defs k = Some d -> entry_ok defs d).
Definition unfold_coherences :=
  straight_coherences (unfold defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (with_definitions defs) base
    (fun D pc ps => eq_trans (pasting_natural nat_ defs D pc) ps)
    (fun D A t u pc pt side => eq_trans (f_equal2 orb (proj1 (side_natural nat_ defs D A t u pc pt)) (proj2 (side_natural nat_ defs D A t u pc pt))) side).
Lemma unfold_images k ix r : term_rows K (with_definitions defs) k ix = Some r -> ok_all K (with_definitions defs) (given r) ->
  ok_all K base (map (map_premise (unfold defs)) (given r)) ->
  { t & (tm_image (unfold defs) k ix (map_data (unfold defs) ix) = Some (len (arity r), t)) *
        ok_tm K base (map_ctx (unfold defs) (arity r)) t (map_ty (unfold defs) (result r)) }%type.
Proof.
  cbn [term_rows with_definitions tm_image unfold]. destruct (defs k) as [d|] eqn:here; intros found all all'.
  - destruct ix; try discriminate. injection found as <-. exists (def_body d). split; [reflexivity|exact (entries k d here)].
  - pose proof (rows_natural nat_ defs apart k ix r found all) as found'. rewrite map_given in all'.
    destruct (itself_ok base k _ _ found' all') as [t [image typed]]. exists t. cbn [arity map_row] in image. rewrite map_len in image. now split.
Qed.

Lemma unfold_gaps G A g : ok_ty K (with_definitions defs) G A -> gap_ok (width K (with_definitions defs)) A (S g) = true ->
  gap_ok (width K base) (map_ty (unfold defs) A) (S g) = true.
Proof.
  intros d. destruct A as [|B t u [|g']|B t u]; cbn [gap_ok]; try discriminate;
    (destruct B as [|B' t' u' [|g'']|B' t' u']; [|intros e; exact e..]); cbn [width with_definitions map_ty directed directed_gap reverse unfold gap_ok];
    intros e; apply Nat.leb_le in e; apply Nat.leb_le; (eapply Nat.le_trans; [exact e|]); apply (width_natural nat_ defs apart G);
    inversion d; subst; assumption.
Qed.

(* Definitions are conservative. *)
Definition unfold_tm_ok := map_ok_tm (unfold defs) (with_definitions defs) base unfold_coherences unfold_gaps unfold_images.
Definition unfold_ty_ok := map_ok_ty (unfold defs) (with_definitions defs) base unfold_coherences unfold_gaps unfold_images.
Definition unfold_ctx_ok := map_ok_ctx (unfold defs) (with_definitions defs) base unfold_coherences unfold_gaps unfold_images.
End Conservative.
End Definitions.
