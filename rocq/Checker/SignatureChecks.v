(* Shared syntax tests and interface for signature place checking. *)
From CaTTExp.Kernel Require Export Rules.
From CaTTExp.Checker Require Export Decide.

Local Notation "a && b" := (if a then b else false).
Local Notation "a || b" := (if a then true else b).

Definition opt {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition over_b (k : nat) (t : tm) : bool := over_last k t.
Definition value_over_last (k : nat) (w : value) : bool := eqvalue (wk_value k (tr_value (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - k) w)) w.
Definition full_entry_b (e : entry) : bool := match e with
  | over_value_first _ _ | over_cell_first _ _ | star_cell_first _ _ _ _ => false
  | _ => true end.
Definition closed_b (es : list entry) : bool := match es with
  | field A _ :: es => negb (opt (proj_of es (target_of A))) && negb (opt (el_of es (target_of A)))
  | over _ :: field A _ :: es => negb (opt (el_of es (target_of A))) | _ => true end.
Definition recorded_b (es : list entry) (t : tm) (r : option nat) : bool := match r with
  | None => over_last (total entry_size es) t | Some m => (m <=? length es) && over_last (total entry_size (firstn (length es - m) es)) t end.
Fixpoint of_maps_b (A : ty) : bool := match A with maps _ _ => true | cell _ _ A _ _ => of_maps_b A | star => false end.
Fixpoint star_type_b (A : ty) : bool := match A with star => false | maps _ _ => true
  | cell To _ A _ _ => match A with maps _ _ => true | _ => false end | cell Eq _ A _ _ => star_type_b A end.
Fixpoint zipb {A B} (f : A -> B -> bool) l m := match l, m with [], [] => true | a :: l, b :: m => f a b && zipb f l m | _, _ => false end.
Definition mode_eqb (a b : mode) := match a, b with FirstOnly, FirstOnly | LastOnly, LastOnly | AnySignature, AnySignature => true | _, _ => false end.
(* the arguments N, X, P, n, x of a comma, from its entries *)
(* [N ↓ X] and, if flip, [X ↓ N]: the same signature can be read in both ways *)
Definition comma_args (flip : bool) (P : sg) : option (nat * tm * tm * tm * tm * tm) := match entries P with
  | [field (cell To g (maps _ Q) a b) _; field (maps _ L') _; field (maps _ L) _; carrier] =>
      let last t := match t with coh _ _ (g :: _) => unwk 3 g | _ => var 0 end in
      let '(n, x) := if flip then (last b, last a) else (last a, last b) in
      let '(N, X) := if flip then (unwk 2 L', unwk 1 L) else (unwk 1 L, unwk 2 L') in
      if eqsg P (comma_ob_sg flip g N X (unwk 3 Q) n x) then Some (g, N, X, unwk 3 Q, n, x) else None | _ => None end.
(* the term of ⋆ whose total object is t, over the entries hid: a pullback of El, El, or a structure over Core(Z) *)
Definition core_arg (t : tm) : option tm := match t with gen (Sg Last es) 0 => match rev es with
  | carrier :: field (maps _ Y) _ :: _ => if eqtm t (core (unwk 1 Y)) then Some (unwk 1 Y) else None | _ => None end | _ => None end.
Definition structure_over (P : sg) (B : tm) : option value :=
  option_map (fun Z => structure Z P) (core_arg (unwk 1 B)).
Definition structure_from_reversed_entries (P : sg) (reversed : list entry) : option value :=
  match reversed with
  | carrier :: field (maps _ B) _ :: _ | carrier :: proj B :: _ => structure_over P B
  | _ => None
  end.

Definition value_of_structure (P : sg) : option value :=
  structure_from_reversed_entries P (rev (entries P)).

Definition els (hid : list entry) : list (nat * family) := flat_map (fun i => match el_of hid i with Some F => [(i, F)] | None => [] end) (seq 0 (total entry_size hid)).
Definition value_of_total (hid : list entry) (t : tm) : option value := match t with
  | var _ => option_map (fun p => itself (var (fst p)) (snd p)) (find (fun p => eqtm (fam_total (snd p)) t) (els hid))
  | gen P 0 => let reversed := rev (entries P) in match reversed with
      | carrier :: field (maps _ B) _ :: field (maps _ S_) _ :: field (cell Eq _ _ _ xf) _ :: [] =>
          let f := match xf with coh _ _ (g :: _) => unwk 3 g | _ => var 0 end in let E := unwk 1 B in let S_ := unwk 2 S_ in
          option_map (fun p => pulled S_ f (var (fst p)) (snd p)) (find (fun p => eqtm t (pull E S_ (var (fst p)) (fam_map (snd p)) f)) (els hid))
      | _ => structure_from_reversed_entries P reversed end
  | _ => None end.
Definition star_comma_at (P : sg) (X : tm) (r : option nat) (flip : bool) (F G : value)
    : option (bool * tm * family * option tm * tm * family) :=
  let un := tr_fam (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - 3) in
  match F, G with
  | pulled _ (var _) N F, pulled _ x M G =>
      let x' := match x with coh _ _ (g :: _) => Some (unwk 3 g) | _ => None end in
      let N := unwk 3 N in let M := unwk 3 M in let F := un F in let G := un G in
      if eqsg P (star_comma_sg flip N X F x' M G r) then Some (flip, N, F, x', M, G) else None
  | _, _ => None end.

(* N ↓ X and X ↓ N over ⋆: the arguments flip, N, F, x, M, G, r of [star_comma_sg], for the carrier X = var i *)
Definition star_comma_args (P : sg) (X : tm) : option (bool * tm * family * option tm * tm * family) := match entries P with
  | [star_cell To F G r []; field _ _; field _ _; carrier] =>
      match star_comma_at P X r false F G with Some a => Some a | None => star_comma_at P X r true G F end
  | _ => None end.

(* signatures over Core(Z): the projection of a source, and [sliced] *)
Definition fixed_in_b (vis hid : list entry) (t : tm) : bool := over_last (total entry_size (vis ++ hid)) t.
Definition over_core_b (Z : tm) (es : list entry) : bool := match rev es with
  | carrier :: field A _ :: _ => eqty A (maps [var 0] (wk 1 (core Z))) | carrier :: proj B :: _ => eqtm B (wk 1 (core Z)) | _ => false end.
Definition not_total_b (es : list entry) (Z : tm) : bool := match Z with var i => negb (opt (comp_index es i)) || is_carrier es i | _ => true end.
(* Each check at positive fuel uses the same suite of checks at one less.
   Keep the step definitions separate so Rocq checks structural recursion on
   fuel independently of the tests for each form of signature entry. *)
Record signature_checks := SignatureChecks {
  check_cov : list entry -> list entry -> option tm -> tm -> bool;
  check_fixed : list entry -> list entry -> option tm -> tm -> bool;
  check_placed : mode -> list entry -> list entry -> option tm -> sg -> bool;
  check_entries : mode -> list entry -> list entry -> option tm -> list entry -> bool;
  check_entry : mode -> list entry -> list entry -> option tm -> list entry -> entry -> bool;
  check_from : list entry -> list entry -> option tm -> list entry -> tm -> bool;
  check_term : list entry -> list entry -> option tm -> value -> bool;
  check_family : list entry -> list entry -> option tm -> tm -> family -> bool;
  check_lies : list entry -> tm -> list entry -> tm -> option tm;
  check_sliced : list entry -> tm -> list entry -> list entry -> bool;
}.

Definition no_signature_checks : signature_checks :=
  {|
     check_cov := fun _ _ _ _ => false;
     check_fixed := fun _ _ _ _ => false;
     check_placed := fun _ _ _ _ _ => false;
     check_entries := fun _ _ _ _ _ => false;
     check_entry := fun _ _ _ _ _ _ => false;
     check_from := fun _ _ _ _ _ => false;
     check_term := fun _ _ _ _ => false;
     check_family := fun _ _ _ _ _ => false;
     check_lies := fun _ _ _ _ => None;
     check_sliced := fun _ _ _ _ => false;
  |}.

Definition structure_projection_b previous hid Z vis P :=
  over_core_b (wk (total entry_size vis) Z) (entries P) &&
  check_placed previous (mode_of P) vis hid (Some Z) P &&
  check_sliced previous hid Z vis (entries P).

Definition slice_right_test (A : ty) (C q' q w : tm) : bool :=
  match A with
  | maps _ _ => eqtm w (wk 1 q)
  | _ => match w with
      | coh _ _ (o :: _ :: w' :: _) => over_last 1 w' && over_last 1 o && eqtm w (based (hom_of (followed A C q')) w' (wk 1 q) o)
      | _ => false end
  end.
