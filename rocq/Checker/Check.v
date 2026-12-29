(* The executable checker for Rules.v uses [rule_tm] to find a term's type and
   premises. Facts/PlacesSound.v proves soundness of the place checks, and
   Facts/NaturalityPremises.v validates the returned naturality premises.
   The kernel relation [derivable] defines derivability. *)
From CaTTExp.Kernel Require Export Rules.
From CaTTExp.Checker Require Export Decide.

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
Definition els (hid : list entry) : list (nat * family) := flat_map (fun i => match el_of hid i with Some F => [(i, F)] | None => [] end) (seq 0 (total entry_size hid)).
Definition value_of_total (hid : list entry) (t : tm) : option value := match t with
  | var _ => option_map (fun p => itself (var (fst p)) (snd p)) (find (fun p => eqtm (fam_total (snd p)) t) (els hid))
  | gen P 0 => match rev (entries P) with
      | carrier :: field (maps _ B) _ :: field (maps _ S_) _ :: field (cell Eq _ _ _ xf) _ :: [] =>
          let f := match xf with coh _ _ (g :: _) => unwk 3 g | _ => var 0 end in let E := unwk 1 B in let S_ := unwk 2 S_ in
          option_map (fun p => pulled S_ f (var (fst p)) (snd p)) (find (fun p => eqtm t (pull E S_ (var (fst p)) (fam_map (snd p)) f)) (els hid))
      | carrier :: field (maps _ B) _ :: _ | carrier :: proj B :: _ => structure_over P B | _ => None end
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
Definition not_total_b (vis : list entry) (Z : tm) : bool := match Z with var i => negb (opt (comp_index vis i)) || is_carrier vis i | _ => true end.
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

Section CheckStep.
Context (previous : signature_checks).

Definition cov_step (vis hid : list entry) (bz : option tm) (t : tm) : bool :=
  check_fixed previous vis hid bz t || match t with var i => opt (comp_index vis i)
  | gen P i => (i <? sg_size P) && is_carrier (entries P) (sg_size P - 1 - i) && check_placed previous (match dir_of P with First => FirstOnly | Last => LastOnly end) vis hid bz P | _ => false end.

Definition fixed_step (vis hid : list entry) (bz : option tm) (t : tm) : bool :=
  over_last (total entry_size (vis ++ hid)) t || match bz with None => false | _ => let k := total entry_size vis in over_last k t && let t := unwk k t in
    match bz with Some Z => eqtm t (core Z) | None => false end ||
    (* Decoding a candidate is enough only after checking its actual total. *)
    match value_of_total hid t with Some w => eqtm t (val_total w) && check_term previous [] hid bz w | None => false end end.

Definition placed_step (m : mode) (vis hid : list entry) (bz : option tm) (P : sg) : bool :=
  check_entries previous m vis hid bz (entries P) && forallb full_entry_b (entries P) && closed_b (entries P).

Definition entries_step (m : mode) (vis hid : list entry) (bz : option tm) (es : list entry) : bool :=
  match es with [] => true | e :: es => check_entries previous m vis hid bz es && check_entry previous m vis hid bz es e end.

Definition value_fits_step (vis hid : list entry) (bz : option tm) (es : list entry) (w : value) (r : option nat) : bool :=
  match fst (fst (declared es)) with maps [S_] (var X) => eqtm S_ (val_source w) &&
    match el_of es X with Some (Fam v s _) => match value_sign w with None => true | Some (v', s') => sign_beq v v' && side_beq s s' end | _ => false end | _ => false end
  && check_term previous (es ++ vis) hid bz w && recorded_b es (val_total w) r.

Definition cell_fits (es : list entry) (i : option (list tm)) (r : option nat) : bool :=
  let A := fst (fst (declared es)) in match A with cell k g A' _ _ =>
    (match i with Some inverse => length inverse =? match k, A' with Eq, maps _ _ => 2 | _, _ => 0 end | None => true end) &&
    match el_of es (target_of A) with Some (Fam _ s _) => g =? gap_at s | _ => false end | _ => false end
  && forallb (fun t => recorded_b es t r) (inputs (view (pT (cell_transport es)))).

Definition star_fits_step (vis hid : list entry) (bz : option tm) (es : list entry) (F G : value) : bool :=
  closed_b es && check_term previous (es ++ vis) hid bz F && check_term previous (es ++ vis) hid bz G && eqtm (val_source F) (val_source G) &&
  match value_sign F, value_sign G with Some (a, b), Some (a', b') => sign_beq a a' && side_beq b b' | _, _ => true end.

Definition entry_step (m : mode) (vis hid : list entry) (bz : option tm) (es : list entry) (e : entry) : bool :=
  let alone := match es with field A _ :: es => negb (opt (proj_of es (target_of A))) | _ => true end in
  match e with
  | carrier => closed_b es
  | proj B => negb (mode_eqb m LastOnly) && match es with carrier :: _ => check_fixed previous (es ++ vis) hid bz B | _ => false end
  | el _ _ => negb (mode_eqb m LastOnly) && match es with carrier :: _ => true | proj _ :: _ => opt bz | _ => false end
  | field A r => closed_b es && of_maps_b A && let '(Xs, Z) := base_type A in zipb (recorded_b es) Xs r &&
      (if opt (el_of es (target_of A)) then star_type_b A && (length Xs =? 1) else true) && match m with
      | AnySignature => forallb (check_cov previous (es ++ vis) hid bz) Xs && check_cov previous (es ++ vis) hid bz Z && not_total_b (es ++ vis) Z
      | FirstOnly => forallb (check_cov previous (es ++ vis) hid bz) Xs && match Z with var i => is_carrier es i | _ => false end
      | LastOnly => check_cov previous (es ++ vis) hid bz Z && not_total_b (es ++ vis) Z && existsb (fun i => check_from previous vis hid bz es (nth i Xs (var 0)) && forallb (check_fixed previous (es ++ vis) hid bz) (firstn i Xs ++ skipn (S i) Xs)) (seq 0 (length Xs)) end
  | over w => negb (mode_eqb m LastOnly) && over_last 1 w && match es with field A _ :: es => opt (proj_of es (target_of A)) | _ => false end
  | over_value w r => negb (mode_eqb m LastOnly) && value_over_last (from_declaration es) w && alone && value_fits_step vis hid bz es w r
  | over_cell w c i r => negb (mode_eqb m LastOnly) && forallb (over_last (from_declaration es)) (w :: c :: i) && alone && cell_fits es (Some i) r
  | star_cell k F G r bs => negb (mode_eqb m FirstOnly) && star_fits_step vis hid bz es F G &&
      (if mode_eqb m LastOnly then check_from previous vis hid bz es (val_source F) else check_cov previous (es ++ vis) hid bz (val_source F)) &&
      match bs with [] => true | _ => eqk k Eq && Nat.even (length bs) end && recorded_b es (val_total (fst (star_ends F G))) r
  | over_value_first w r => mode_eqb m AnySignature && value_over_last (from_declaration es) w && alone && value_fits_step vis hid bz es w r
  | over_cell_first w r => mode_eqb m AnySignature && over_last (from_declaration es) w && alone && cell_fits es None r
  | star_cell_first F G r _ => mode_eqb m AnySignature && star_fits_step vis hid bz es F G &&
      check_cov previous (es ++ vis) hid bz (val_source F) && recorded_b es (val_total (fst (star_ends F G))) r end.

Definition from_step (vis hid : list entry) (bz : option tm) (es : list entry) (t : tm) : bool := match t with
  | var i => is_carrier es i
  | gen P 0 => existsb (fun flip => match comma_args flip P with
      | Some (g, N, var i, Q, a, x) => is_carrier es i && (g <=? 1) && check_fixed previous (es ++ vis) hid bz N && check_fixed previous (es ++ vis) hid bz Q &&
          (over_last (total entry_size (es ++ vis ++ hid)) a || match bz with None => false | _ => let k := total entry_size (es ++ vis) in
             match value_of_total hid (unwk k N) with Some w => check_term previous [] hid bz w && eqtm N (wk k (val_total w)) && eqtm Q (wk k (val_source w)) && eqtm a (wk k (val_map w)) | None => false end end)
      | _ => false end) [false; true] || existsb (fun i => is_carrier es i && match star_comma_args P (var i) with
          | Some (_, N, F, x, M, G) => check_fixed previous (es ++ vis) hid bz N && check_family previous (es ++ vis) hid bz N F && check_family previous (es ++ vis) hid bz M G && match x with None => eqtm M (var i) | _ => true end
          | None => false end) (seq 0 (total entry_size es))
  | _ => false end.

Definition term_step (vis hid : list entry) (bz : option tm) (w : value) : bool := match w with
  | pulled _ _ N F | itself N F => check_family previous vis hid bz N F
  | structure Z P => (check_cov previous vis hid bz Z || match bz with Some Z0 => eqtm Z (wk (total entry_size vis) Z0) | None => false end) && check_placed previous (match dir_of P with First => FirstOnly | Last => LastOnly end) [] (vis ++ hid) (Some Z) P &&
      over_core_b Z (entries P) && check_sliced previous (vis ++ hid) Z [] (entries P) end.

Definition family_step (vis hid : list entry) (bz : option tm) (N : tm) (F : family) : bool :=
  let all := vis ++ hid in let k := total entry_size all in match F with
  | Fam _ _ G => (over_last k N && forallb (over_last k) G && (length G =? fib_size)) || match N with var i => match el_of all i with Some F' => eqfam F F' | None => false end | _ => false end
  | Val w => match bz with None => false | _ => let j := total entry_size vis in let w' := tr_value (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - j) w in
      eqvalue w (wkv j w') && eqtm N (val_source w) && check_term previous [] hid bz w' end end.

Definition lies_leg (hid : list entry) (Z : tm) (vis : list entry) (P : sg) (S0 : tm) (flip : bool) (X : tm) : option tm :=
  option_map (thenm S0 X (core_at vis Z) (gen P (comma_leg flip)))
    (check_lies previous hid Z vis X).

Definition lies_comma_test (hid : list entry) (Z : tm) (vis : list entry) (P : sg) (S0 : tm) (flip : bool) : option tm :=
  match comma_args flip P with
  | Some (g, N, X, Q, a, x) =>
      if forallb (fixed_in_b vis hid) [N; Q; a] || (eqtm Q (core_at vis Z) &&
        match check_lies previous hid Z vis X, check_lies previous hid Z vis N with
        | Some q, Some q' => eqtm x q && eqtm a q'
        | _, _ => false end)
      then lies_leg hid Z vis P S0 flip X else None
  | None => None end.

Definition lies_star_test (hid : list entry) (Z : tm) (vis : list entry) (P : sg) (S0 : tm) (flip : bool) (X : tm) : option tm :=
  match star_comma_args P X with
  | Some (flip', N, _, _, _, _) =>
      if Bool.eqb flip flip' && fixed_in_b vis hid N then lies_leg hid Z vis P S0 flip X else None
  | None => None end.

Definition lies_disk_test (hid : list entry) (Z : tm) (vis : list entry) (S0 : tm) (flip : bool) (S_ D : tm) : option tm :=
  match D with
  | gen Q 0 => let k := (length (entries Q) - 1) / 2 in
      if eqtm S0 (with_disk flip S_ k)
      then option_map (disk_proj flip S_ k (core_at vis Z)) (check_lies previous hid Z vis S_)
      else None
  | _ => None end.

Definition lies_step (hid : list entry) (Z : tm) (vis : list entry) (S_ : tm) : option tm :=
  let C := core_at vis Z in let k := total entry_size vis in
  if eqtm S_ C then Some (id_ob C) else
  let value := if over_last k S_ then match value_of_total hid (unwk k S_) with
    | Some w => if check_term previous [] hid (Some Z) w && eqtm (val_source w) (core Z) && eqtm S_ (wk k (val_total w)) then Some (wk k (val_map w)) else None | None => None end else None in
  match value with Some q => Some q | None => match S_ with
  | var 0 => None
  | var (S i) => if is_carrier vis (S i) then match nth_error (sg_ctx vis) i with
        | Some A => if eqty (wk_ty (S i) A) (maps [S_] C) then Some (var i) else None | None => None end
      else match find (fun p => eqtm (fam_total (snd p)) S_) (els vis) with
        | Some (i, F) => option_map (thenm S_ (var i) C (fam_map F)) (check_lies previous hid Z vis (var i)) | None => None end
  | gen P 0 =>
      let comma := lies_comma_test hid Z vis P S_ in
      let star := match entries P with
        | [star_cell _ _ _ _ _; field (maps _ L') _; field (maps _ L) _; _] =>
            let try := lies_star_test hid Z vis P S_ in
            match try false (unwk 2 L') with Some q => Some q | None => try true (unwk 1 L) end
        | _ => None end in
      let disk_ := match entries P with
        | [field (maps [a; b] _) _; carrier] => let a := unwk 1 a in let b := unwk 1 b in
            let try := lies_disk_test hid Z vis S_ in
            match try false a b with Some q => Some q | None => try true b a end
        | _ => None end in
      match (match (match comma false with Some q => Some q | None => comma true end) with Some q => Some q | None => match star with Some q => Some q | None => disk_ end end) with Some q => Some q | None =>
        if over_core_b (wk k Z) (entries P) && check_placed previous (mode_of P) vis hid (Some Z) P &&
          check_sliced previous hid Z vis (entries P) then Some (gen P 1) else None end
  | _ => None end end.

Definition slice_disk_test (hid : list entry) (Z : tm) (vis : list entry) (flip : bool) (S_ D : tm) : option tm :=
  match D with
  | gen Q 0 => let k := (length (entries Q) - 1) / 2 in
      if eqtm D (disk k)
      then option_map (list_proj flip S_ k (core_at vis Z)) (check_lies previous hid Z vis S_)
      else None
  | _ => None end.

Definition slice_list_test (hid : list entry) (Z : tm) (vis : list entry) (A : ty) : option tm :=
  match fst (base_type A) with
  | [S_] => check_lies previous hid Z vis S_
  | [a; b] => let try := slice_disk_test hid Z vis in
      match try false a b with Some q => Some q | None => try true b a end
  | _ => None end.

Definition slice_right_test (A : ty) (C q' q w : tm) : bool :=
  match A with
  | maps _ _ => eqtm w (wk 1 q)
  | _ => match w with
      | coh _ _ (o :: _ :: w' :: _) => over_last 1 w' && over_last 1 o && eqtm w (based (hom_of (followed A C q')) w' (wk 1 q) o)
      | _ => false end
  end.

Definition sliced_step (hid : list entry) (Z : tm) (vis es : list entry) : bool :=
  let rec := check_sliced previous hid Z vis in let lies es := check_lies previous hid Z (es ++ vis) in let C es := core_at (es ++ vis) Z in
  let list_ es := slice_list_test hid Z (es ++ vis) in let target A := snd (base_type A) in
  let right := slice_right_test in
  match es with
  | [] => true
  | el _ _ :: es | over_value _ _ :: es | over_cell _ _ _ _ :: es => rec es
  | star_cell _ F _ _ _ :: es => check_term previous (es ++ vis) hid (Some Z) F && opt (lies es (val_source F)) && rec es
  | over w :: field A _ :: es => match target A with
      | var i => is_carrier es i && match list_ es A, lies es (target A) with Some q, Some q' => right A (C es) q' q w | _, _ => false end | _ => false end && rec es
  | proj B :: carrier :: es => eqtm B (C (carrier :: es)) && rec es
  | field A _ :: es =>
      match es with carrier :: es => eqty A (maps [var 0] (C (carrier :: es))) && rec es | _ => false end
      || fixed_in_b (es ++ vis) hid (target A) && opt (list_ es A) && rec es
      || match es, A with
         | field A' _ :: es, cell Eq _ _ _ w => match list_ es A', lies es (target A') with
             | Some q, Some q' => (let c := followed A' (C es) q' in eqty A (eqT (ty_of (hom_of c)) (term c) w)) && right A' (C es) q' q w && rec es | _, _ => false end
         | _, _ => false end
  | _ => false end.

Definition signature_step : signature_checks :=
  {|
     check_cov := cov_step;
     check_fixed := fixed_step;
     check_placed := placed_step;
     check_entries := entries_step;
     check_entry := entry_step;
     check_from := from_step;
     check_term := term_step;
     check_family := family_step;
     check_lies := lies_step;
     check_sliced := sliced_step;
  |}.
End CheckStep.

Fixpoint checks_at (n : nat) : signature_checks := match n with
  | 0 => no_signature_checks
  | S n => signature_step (checks_at n)
  end.

Definition cov_b n := check_cov (checks_at n).
Definition fixed_b n := check_fixed (checks_at n).
Definition placed_b n := check_placed (checks_at n).
Definition entries_b n := check_entries (checks_at n).
Definition entry_b n := check_entry (checks_at n).
Definition from_b n := check_from (checks_at n).
Definition term_b n := check_term (checks_at n).
Definition family_b n := check_family (checks_at n).
Definition lies_b n := check_lies (checks_at n).
Definition sliced_b n := check_sliced (checks_at n).

Definition dir_mode := mode_of.
(* The place of the carrier under an entry El with the total object j, and its variance and side. *)
Fixpoint el_place (es : list entry) (j : nat) : option (nat * (sign * side)) := match es with [] => None
  | el v s :: es' => if j =? total entry_size es' then Some (j - (match es' with proj _ :: _ => 2 | _ => 1 end), (v, s)) else el_place es' j
  | _ :: es' => el_place es' j end.

Definition generated_family (W : tm) : list (tm * family) :=
  match W with
  | gen P j => match el_place (entries P) j with
      | Some (i, (v, s)) => [(gen P i, Fam v s (map (gen P) (rev (seq j fib_size))))]
      | None => []
      end
  | _ => []
  end.

Definition pull_args (W : tm) : option (tm * tm * tm * tm * tm) :=
  match W with
  | gen Q 0 => match rev (entries Q) with
      | [carrier; field (maps _ B) _; field (maps _ S_) _;
         field (cell Eq _ (maps _ N) (coh _ _ (p :: _)) (coh _ _ (f :: _))) _] =>
          let '(B, S_, N, p, f) := (unwk 1 B, unwk 2 S_, unwk 3 N, unwk 3 p, unwk 3 f) in
          if eqtm W (pull B S_ N p f) then Some (B, S_, N, p, f) else None
      | _ => None
      end
  | _ => None
  end.

(* The type of a lift α remembers the projection in the cell of its comma. *)
Definition lift_comma (T : tm) : option (tm * tm * tm * sign * side) :=
  match T with
  | gen Q 0 => match rev (entries Q) with
      | [carrier; field (maps _ E) _; field (maps _ N) _; field (cell To g _ a b) _] =>
          let E := unwk 1 E in let N := unwk 2 N in
          let s := if g =? 0 then Before else After in
          let decode v t := match t with
            | coh _ _ (p :: _) =>
                let p := unwk 3 p in
                if eqtm T (comma v s E N p 0) then Some (E, N, p, v, s) else None
            | _ => None
            end in
          match decode Cocart a with Some data => Some data | None => decode Cart b end
      | _ => None
      end
  | _ => None
  end.

(* Reconstruct fibration data from declarations whose types match successive parts of Fib(N).
   Begin with a declared projection or the projection displayed in a lift's type. *)
Definition context_families (decls : list (nat * ty)) (W : tm) : list (tm * family) :=
  let parts N v s := fix more remaining G :=
    match remaining with
    | 0 => [G]
    | S remaining =>
        let A := fib_ty_at v s N (repeat (var 0) (S remaining) ++ G) (fib_size - S remaining) in
        flat_map (fun '(i, B) => if eqty A (wk_ty (S i) B) then more remaining (var i :: G) else []) decls
    end in
  let complete N v s remaining G := map (fun G => (N, Fam v s G)) (parts N v s remaining G) in
  flat_map (fun '(i, A) => match A with
    | maps [E] N =>
        (if eqtm W (wk (S i) E) then
           flat_map (fun '(v, s) => complete (wk (S i) N) v s (fib_size - 2) [var i; W])
             [(Cocart, After); (Cart, Before); (Cocart, Before); (Cart, After)]
         else []) ++
        (if eqtm W (wk (S i) N) then
           match lift_comma E with
           | Some (E', N', p, v, s) =>
               if eqtm E' N then
                 (* Variable projections are already recovered from their declarations. *)
                 match p with
                 | var _ => []
                 | _ => complete (wk (S i) N') v s (fib_size - 3) [var i; wk (S i) p; W]
                 end
               else []
           | None => []
           end
         else [])
    | _ => []
    end) decls.

Definition family_witnesses (vis : list entry) (Γ : list ty) (W : tm) : list (tm * family) :=
  let k := total entry_size vis in
  if over_last k W then
    generated_family W ++ context_families (combine (seq k (length Γ - k)) (skipn k Γ)) W
  else filter (fun '(_, F) => eqtm W (fam_total F)) (map (fun '(i, F) => (var i, F)) (els vis)).

Definition structure_witness (W : tm) : option value :=
  match W with
  | gen P 0 => match rev (entries P) with
      | carrier :: field (maps _ B) _ :: _ | carrier :: proj B :: _ =>
          structure_over P B
      | _ => None
      end
  | _ => None
  end.

Definition direct_values (vis : list entry) (Γ : list ty) (W : tm) : list value :=
  map (fun '(N, F) => itself N F) (family_witnesses vis Γ W) ++
  match structure_witness W with Some w => [w] | None => [] end.

Definition pulled_values (vis : list entry) (Γ : list ty) (W : tm) : list value :=
  match pull_args W with
  | Some (E, S_, N, p, f) =>
      map (fun '(X, F) => pulled S_ f X F)
        (filter (fun '(X, F) => eqtm X N && eqtm (fam_map F) p) (family_witnesses vis Γ E))
  | None => []
  end.

(* A witness for either constructor of [value_at]. *)
Inductive natural_witness := direct_value (w : value) | after_value (w : value) (S_ f : tm).
Definition witness_at (n : nat) (vis : list entry) (W : tm) (w : natural_witness)
    : option (tm * option (sign * side) * list fibration) :=
  let '(w, S_, T) := match w with
    | direct_value w => (w, val_source w, val_total w)
    | after_value w S_ f => (w, S_, pull (val_total w) S_ (val_source w) (val_map w) f)
    end in
  if eqtm W T && over_last (total entry_size vis) S_ && term_b n vis [] None w
  then Some (S_, value_sign w, value_families w)
  else None.

Definition value_witnesses (vis : list entry) (Γ : list ty) (W : tm) : list natural_witness :=
  map direct_value (direct_values vis Γ W) ++
  match pull_args W with
  | Some (E, S_, N, p, f) =>
      map (fun w => after_value w S_ f)
        (filter (fun w => eqtm (val_source w) N && eqtm (val_map w) p)
          (direct_values vis Γ E ++ pulled_values vis Γ E))
  | None => []
  end.

Definition same_sign_b (a b : option (sign * side)) : bool :=
  match a, b with Some (v, s), Some (v', s') => sign_beq v v' && side_beq s s' | _, _ => true end.
Fixpoint only_eq_b (A : ty) : bool := match A with maps _ _ => true | cell Eq _ A _ _ => only_eq_b A | _ => false end.

(* Validate candidate witnesses and compute the premises of each matching [r_natural] instance. *)
Definition natural_premises_from (n : nat) (Γ : list ty) (P : sg) (C : ty)
    (choose : list entry -> tm -> list natural_witness) : list (list judgment) :=
  let vis := dummies (sg_mor P) ++ entries P in
  let '(Xs, Z) := base_type C in
  if of_maps_b C && forallb (over_last (total entry_size vis)) Xs && cov_b n vis [] None Z then [[]] else
  let witnesses W := flat_map (fun w => match witness_at n vis W w with
    | Some data => [data] | None => [] end) (choose vis W) in
  let both l r := flat_map (fun '(S_, g, fs) =>
    flat_map (fun '(T, h, gs) =>
      if eqtm S_ T && same_sign_b g h then [families_ok Γ (fs ++ gs)] else []) r) l in
  match equality_of C with
  | Some (W, W') => both (witnesses W) (witnesses W')
  | None =>
      if only_eq_b C then match Xs with
      | [W] =>
          let l := witnesses W in
          flat_map (fun '(S_, _, fs) => if eqtm S_ Z then [families_ok Γ fs] else []) l ++
          both l (witnesses Z)
      | _ => []
      end else []
  end.
Definition depth := 60.
(* General family terms are not determined by their total objects. This search can miss witnesses. *)
Definition natural_premises Γ P C :=
  natural_premises_from depth Γ P C (fun vis => value_witnesses vis Γ).
Fixpoint directed_b (A : ty) : bool := match A with cell k _ A _ _ => eqk k To && directed_b A | _ => true end.
Definition side_b (s : side_condition) : bool := match s with
  | s_gap k g A => (eqk k Eq || directed_b A) && match A with star => eqk k Eq && (g =? 0) | maps Xs _ => g <=? length Xs | cell _ g' _ _ _ => g =? g' end
  | s_coherent Θ A => coherent_b depth Θ A | s_cells A => match A with star => false | _ => true end | s_maps A => of_maps_b A
  | s_signature P => placed_b depth (dir_mode P) [] [] None P
  | s_any P => entries_b depth AnySignature [] [] None (entries P) && match entries P with [] => true | _ :: es => forallb full_entry_b es end end.

(* What went wrong: the first judgment that fails, with the type that the table gives *)
Inductive result_ := fine | no_rule (J : judgment) | other_type (t : tm) (found wanted : ty) | side_fails (J : judgment) | out_of_fuel.
Definition ctx_eqb := leqb eqty.
Section Run.
Context (Σ : list opaque).
Fixpoint all_fine (f : judgment -> result_) (Js : list judgment) : result_ := match Js with [] => fine | J :: Js => match f J with fine => all_fine f Js | r => r end end.
Fixpoint any_fine (f : list judgment -> result_) (options : list (list judgment)) (failure : result_) : result_ :=
  match options with
  | [] => failure
  | ps :: options => match f ps, failure with
      | fine, _ => fine
      | out_of_fuel, _ | _, out_of_fuel => any_fine f options out_of_fuel
      | r, _ => any_fine f options r
      end
  end.
(* [known] is a context that has been checked *)
Fixpoint run (n : nat) (known : list ty) (J : judgment) : result_ := match n with 0 => out_of_fuel | S n => match J with
  | j_ctx Γ => if ctx_eqb Γ known then fine else (fix go Γ := match Γ with [] => fine | A :: Γ' => if ctx_eqb Γ known then fine else match go Γ' with fine => run n Γ' (j_ty Γ' A) | r => r end end) Γ
  | j_ty Γ A => match A with star => run n known (j_ctx Γ)
      | maps Xs Z => all_fine (run n known) (j_ctx Γ :: map (fun X => j_tm Γ X star) (Z :: Xs))
      | cell k g B t u => all_fine (run n known) [j_ty Γ B; j_tm Γ t B; j_tm Γ u B; j_side (s_gap k g B)] end
  | j_tm Γ t A => match rule_tm Σ Γ t with None => no_rule J
      | Some (ps, B) => if eqty A B then all_fine (fun J => match J with
          | j_ty Δ _ => match run n known (j_ctx Δ) with fine => run n Δ J | r => r end | _ => run n known J end) ps else other_type t B A end
  | j_args Γ s Δ => match subst_ok Γ s Δ with Some ps => all_fine (run n known) ps | None => no_rule J end
  | j_sub Γ s Δ => all_fine (run n known) [j_ctx Δ; j_args Γ s Δ]
  | j_side s => if side_b s then fine else side_fails J
  | j_natural Γ P C => any_fine (all_fine (run n known)) (natural_premises Γ P C) (side_fails J) end end.
Definition check (Γ : list ty) (t : tm) (A : ty) : result_ := match run 400 [] (j_ctx Γ) with fine => run 400 Γ (j_tm Γ t A) | r => r end.
Definition premise_arity (J : judgment) : bool := match J with
  | j_args _ s Δ | j_sub _ s Δ => length s =? length Δ
  | _ => true end.
Definition infer (Γ : list ty) (t : tm) : option ty := match rule_tm Σ Γ t with
  | Some (ps, A) => if forallb premise_arity ps then Some A else None
  | None => None end.
Definition check_ (Γ : list ty) (t : tm) : result_ := match infer Γ t with Some A => check Γ t A | None => no_rule (j_tm Γ t star) end.
End Run.
