(* A checker for the table of Rules.v, for the tests. It runs [rule_tm] itself, so a term is accepted with the type that the table
   gives. The side conditions are decided by Decide.v and by the functions below. None of this is proved: an accepted test says
   that the programs accept it, and the relation [derivable] is the definition. *)
From CaTTExp.Kernel Require Export Rules.
From CaTTExp.Checker Require Export Decide.

Definition opt {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition over_b (k : nat) (t : tm) : bool := over_last k t.
Definition full_entry_b (e : entry) : bool := match e with el _ _ n => n =? 8 | over_value _ _ n => n =? 4 | over_cell _ _ _ n => n =? 2
  | star_cell k _ _ _ bs n => n =? match k, bs with Eq, [] => 4 | _, _ => 2 end | _ => true end.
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
Definition comma_args (P : sg) : option (bool * nat * tm * tm * tm * tm * tm) := match entries P with
  | [field (cell To g (maps _ Q) a b) _; field (maps _ X) _; field (maps _ N) _; carrier] =>
      let last2 t := match t with coh _ _ (g :: f :: _) => (g, f) | _ => (var 0, var 0) end in
      let flip := match snd (last2 a) with var 0 => true | _ => false end in
      let '(an, bx) := if flip then (b, a) else (a, b) in
      Some (flip, g, unwk 1 N, unwk 2 X, unwk 3 Q, unwk 3 (fst (last2 an)), unwk 3 (fst (last2 bx))) | _ => None end.
(* the term of ⋆ whose total object is t, over the entries hid: a pullback of El, El, or a structure over Core(Z) *)
Definition core_arg (t : tm) : option tm := match t with gen (Sg Last es) 0 => match rev es with
  | carrier :: field (maps _ Y) _ :: _ => if eqtm t (core (unwk 1 Y)) then Some (unwk 1 Y) else None | _ => None end | _ => None end.
Definition els (hid : list entry) : list (nat * family) := flat_map (fun i => match el_of hid i with Some F => [(i, F)] | None => [] end) (seq 0 (total entry_size hid)).
Definition value_of_total (hid : list entry) (t : tm) : option value := match t with
  | var _ => option_map (fun p => itself (var (fst p)) (snd p)) (find (fun p => eqtm (fam_total (snd p)) t) (els hid))
  | gen P 0 => match rev (entries P) with
      | carrier :: field (maps _ B) _ :: field (maps _ S_) _ :: field (cell Eq _ _ _ xf) _ :: [] =>
          let f := match xf with coh _ _ (g :: _) => unwk 3 g | _ => var 0 end in let E := unwk 1 B in let S_ := unwk 2 S_ in
          option_map (fun p => pulled S_ f (var (fst p)) (snd p)) (find (fun p => eqtm t (pull E S_ (var (fst p)) (fam_map (snd p)) f)) (els hid))
      | carrier :: field (maps _ B) _ :: _ | carrier :: proj B :: _ => option_map (fun Z => structure Z P) (core_arg (unwk 1 B)) | _ => None end
  | _ => None end.
Fixpoint cov_b (n : nat) (vis hid : list entry) (bz : option tm) (t : tm) : bool := match n with 0 => false | S n =>
  fixed_b n vis hid bz t || match t with var i => opt (comp_index vis i)
  | gen P i => (i <? sg_size P) && is_carrier (entries P) (sg_size P - 1 - i) && placed_b n (match dir_of P with First => FirstOnly | Last => LastOnly end) vis hid bz P | _ => false end end
with fixed_b (n : nat) (vis hid : list entry) (bz : option tm) (t : tm) : bool := match n with 0 => false | S n =>
  over_last (total entry_size (vis ++ hid)) t || match bz with None => false | _ => let k := total entry_size vis in over_last k t && let t := unwk k t in
    match bz with Some Z => eqtm t (core Z) | None => false end || match value_of_total hid t with Some w => term_b n [] hid bz w | None => false end end end
with placed_b (n : nat) (m : mode) (vis hid : list entry) (bz : option tm) (P : sg) : bool := match n with 0 => false | S n =>
  entries_b n m vis hid bz (entries P) && forallb full_entry_b (entries P) && closed_b (entries P) end
with entries_b (n : nat) (m : mode) (vis hid : list entry) (bz : option tm) (es : list entry) : bool := match n with 0 => false | S n =>
  match es with [] => true | e :: es => entries_b n m vis hid bz es && entry_b n m vis hid bz es e end end
with entry_b (n : nat) (m : mode) (vis hid : list entry) (bz : option tm) (es : list entry) (e : entry) : bool := match n with 0 => false | S n =>
  let alone := match es with field A _ :: es => negb (opt (proj_of es (target_of A))) | _ => true end in
  match e with
  | carrier => closed_b es
  | proj B => negb (mode_eqb m LastOnly) && match es with carrier :: _ => fixed_b n (es ++ vis) hid bz B | _ => false end
  | el _ _ _ => negb (mode_eqb m LastOnly) && match es with carrier :: _ | proj _ :: _ => true | _ => false end
  | field A r => closed_b es && of_maps_b A && let '(Xs, Z) := base_type A in zipb (recorded_b es) Xs r &&
      (if opt (el_of es (target_of A)) then star_type_b A && (length Xs =? 1) else true) && match m with
      | AnySignature => forallb (cov_b n (es ++ vis) hid bz) Xs && cov_b n (es ++ vis) hid bz Z
      | FirstOnly => forallb (cov_b n (es ++ vis) hid bz) Xs && match Z with var i => is_carrier es i | _ => false end
      | LastOnly => cov_b n (es ++ vis) hid bz Z && existsb (fun i => from_b n vis hid bz es (nth i Xs (var 0)) && forallb (fixed_b n (es ++ vis) hid bz) (firstn i Xs ++ skipn (S i) Xs)) (seq 0 (length Xs)) end
  | over _ => negb (mode_eqb m LastOnly) && match es with field A _ :: es => opt (proj_of es (target_of A)) | _ => false end
  | over_value w r _ => negb (mode_eqb m LastOnly) && alone && match fst (fst (declared es)) with maps [S_] (var X) => eqtm S_ (val_source w) &&
        match el_of es X with Some (Fam v s _) => match value_sign w with None => true | Some (v', s') => sign_beq v v' && side_beq s s' end | _ => false end | _ => false end
      && term_b n (es ++ vis) hid bz w && recorded_b es (val_total w) r
  | over_cell w c r _ => negb (mode_eqb m LastOnly) && alone && let A := fst (fst (declared es)) in match A with cell _ g _ _ _ =>
        match el_of es (target_of A) with Some (Fam _ s _) => g =? gap_at s | _ => false end | _ => false end
      && forallb (fun t => recorded_b es t r) (inputs (view (pT (fst (cell_over es w c)))))
  | star_cell k F G r bs _ => negb (mode_eqb m FirstOnly) && closed_b es && term_b n (es ++ vis) hid bz F && term_b n (es ++ vis) hid bz G && eqtm (val_source F) (val_source G) &&
      match value_sign F, value_sign G with Some (a, b), Some (a', b') => sign_beq a a' && side_beq b b' | _, _ => true end &&
      (if mode_eqb m LastOnly then from_b n vis hid bz es (val_source F) else cov_b n (es ++ vis) hid bz (val_source F)) &&
      match bs with [] => true | _ => eqk k Eq && Nat.even (length bs) end && recorded_b es (val_total (fst (star_ends F G))) r end end
with from_b (n : nat) (vis hid : list entry) (bz : option tm) (es : list entry) (t : tm) : bool := match n with 0 => false | S n => match t with
  | var i => is_carrier es i
  | gen P 0 => match comma_args P with
      | Some (flip, g, N, var i, Q, a, x) => eqtm t (gen (comma_ob_sg flip g N (var i) Q a x) 0) && is_carrier es i && (g <=? 1) && fixed_b n (es ++ vis) hid bz N && fixed_b n (es ++ vis) hid bz Q &&
          (over_last (total entry_size (es ++ vis ++ hid)) a || match bz with None => false | _ => let k := total entry_size (es ++ vis) in
             match value_of_total hid (unwk k N) with Some w => term_b n [] hid bz w && eqtm N (wk k (val_total w)) && eqtm Q (wk k (val_source w)) && eqtm a (wk k (val_map w)) | None => false end end)
      | _ => match entries P with
        | [star_cell To F G r [] 2; field _ _; field _ _; carrier] =>
            let try flip F G := match F, G with
              | pulled _ (var 1) N F, pulled X x M G => let k := 3 in let un := tr_fam (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - 3) in
                  let x' := match x with coh _ _ (g :: _) => Some (unwk 3 g) | _ => None end in
                  let N := unwk 3 N in let M := unwk 3 M in let F := un F in let G := un G in
                  match es with _ => existsb (fun i => is_carrier es i && eqtm t (gen (star_comma_sg flip N (var i) F x' M G r) 0) && fixed_b n (es ++ vis) hid bz N && family_b n (es ++ vis) hid bz N F &&
                    family_b n (es ++ vis) hid bz M G && match x' with None => eqtm M (var i) | _ => true end) (seq 0 (total entry_size es)) end
              | _, _ => false end in try false F G || try true G F
        | _ => false end end
  | _ => false end end
with term_b (n : nat) (vis hid : list entry) (bz : option tm) (w : value) : bool := match n with 0 => false | S n => match w with
  | pulled _ _ N F | itself N F => family_b n vis hid bz N F
  | structure Z P => (cov_b n vis hid bz Z || match bz with Some Z0 => eqtm Z (wk (total entry_size vis) Z0) | None => false end) && placed_b n (match dir_of P with First => FirstOnly | Last => LastOnly end) [] (vis ++ hid) (Some Z) P &&
      match rev (entries P) with carrier :: field A _ :: _ => eqty A (maps [var 0] (wk 1 (core Z))) | carrier :: proj B :: _ => eqtm B (wk 1 (core Z)) | _ => false end end end
with family_b (n : nat) (vis hid : list entry) (bz : option tm) (N : tm) (F : family) : bool := match n with 0 => false | S n =>
  let all := vis ++ hid in let k := total entry_size all in match F with
  | Fam _ _ G => (over_last k N && forallb (over_last k) G) || match N with var i => match el_of all i with Some F' => eqfam F F' | None => false end | _ => false end
  | Val w => match bz with None => false | _ => let j := total entry_size vis in let w' := tr_value (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - j) w in
      eqvalue w (wkv j w') && eqtm N (val_source w) && term_b n [] hid bz w' end end end.
Definition dir_mode (P : sg) := match dir_of P with First => FirstOnly | Last => LastOnly end.
Definition natural_b (n : nat) (P : sg) (C : ty) : bool :=
  let vis := dummies (sg_mor P) ++ entries P in let k := total entry_size vis in
  match C with
  | cell Eq 0 star W W' =>
      let at_ W := match value_of_total vis W with
        | Some w => term_b n vis [] None w && over_last k (val_source w) && eqtm W (val_total w)
        | None => over_last k W || match W with gen Q 0 => match rev (entries Q) with
            | carrier :: field (maps _ B) _ :: field (maps _ S_) _ :: field (cell Eq _ (maps _ X) ep xf) _ :: [] =>
                let arg t := match t with coh _ _ (g :: _) => unwk 3 g | _ => var 0 end in let S_ := unwk 2 S_ in
                match value_of_total vis (unwk 1 B) with Some w => eqtm W (pull (val_total w) S_ (val_source w) (val_map w) (arg xf)) && term_b n vis [] None w && over_last k S_ | None => false end
            | _ => false end | _ => false end end in at_ W && at_ W'
  | _ => of_maps_b C && forallb (over_last k) (fst (base_type C)) && cov_b n vis [] None (snd (base_type C)) end.
Definition depth := 60.
Fixpoint directed_b (A : ty) : bool := match A with cell k _ A _ _ => eqk k To && directed_b A | _ => true end.
Definition side_b (s : side_condition) : bool := match s with
  | s_gap k g A => (eqk k Eq || directed_b A) && match A with star => eqk k Eq && (g =? 0) | maps Xs _ => g <=? length Xs | cell _ g' _ _ _ => g =? g' end
  | s_coherent Θ A => coherent_b depth Θ A | s_cells A => match A with star => false | _ => true end | s_maps A => of_maps_b A
  | s_signature P => placed_b depth (dir_mode P) [] [] None P
  | s_any P => entries_b depth AnySignature [] [] None (entries P) | s_natural P C => natural_b depth P C end.

(* What went wrong: the first judgment that fails, with the type that the table gives *)
Inductive result_ := fine | no_rule (J : judgment) | other_type (t : tm) (found wanted : ty) | side_fails (s : side_condition) | out_of_fuel.
Definition ctx_eqb := leqb eqty.
Section Run.
Context (Σ : list opaque).
Fixpoint all_fine (f : judgment -> result_) (Js : list judgment) : result_ := match Js with [] => fine | J :: Js => match f J with fine => all_fine f Js | r => r end end.
(* [known] is a context that has been checked *)
Fixpoint run (n : nat) (known : list ty) (J : judgment) : result_ := match n with 0 => out_of_fuel | S n => match J with
  | j_ctx Γ => if ctx_eqb Γ known then fine else (fix go Γ := match Γ with [] => fine | A :: Γ' => if ctx_eqb Γ known then fine else match go Γ' with fine => run n Γ' (j_ty Γ' A) | r => r end end) Γ
  | j_ty Γ A => match A with star => run n known (j_ctx Γ)
      | maps Xs Z => all_fine (run n known) (j_ctx Γ :: map (fun X => j_tm Γ X star) (Z :: Xs))
      | cell k g B t u => all_fine (run n known) [j_ty Γ B; j_tm Γ t B; j_tm Γ u B; j_side (s_gap k g B)] end
  | j_tm Γ t A => match rule_tm Σ Γ t with None => no_rule J
      | Some (ps, B) => if eqty A B then all_fine (fun J => match J with
          | j_ty Δ _ => match run n known (j_ctx Δ) with fine => run n Δ J | r => r end | _ => run n known J end) ps else other_type t B A end
  | j_side s => if side_b s then fine else side_fails s end end.
Definition check (Γ : list ty) (t : tm) (A : ty) : result_ := match run 400 [] (j_ctx Γ) with fine => run 400 Γ (j_tm Γ t A) | r => r end.
Definition infer (Γ : list ty) (t : tm) : option ty := option_map snd (rule_tm Σ Γ t).
Definition check_ (Γ : list ty) (t : tm) : result_ := match infer Γ t with Some A => check Γ t A | None => no_rule (j_tm Γ t star) end.
End Run.
