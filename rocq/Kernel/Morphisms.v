(* Structures and morphisms (spec/kernel-summary.md §6; notes/rules-typed-at-every-signature.md §§2, 4).

   A signature Sg d es over a context G has the context of its entries, with the parts of El and of the cells o over ⋆ as
   variables of their own. A structure σ is a list of terms for these variables, the last one first, and a morphism
   h : σ → τ is the list of its components, the last one first. The types of the components are given by one recursion on the
   length of the signature. They do not look inside the terms of the signature. *)
From CaTTExp.Kernel Require Export Limits.

(* ** Finding entries. [locate es i] gives the entry of the variable i, the entries after it with the nearest first, the
   entries before it, and the place of i in it *)
Fixpoint locate_ (later es : list entry) (i : nat) : option (list entry * entry * list entry * nat) := match es with
  | [] => None | e :: es => if i <? entry_size e then Some (later, e, es, i) else locate_ (e :: later) es (i - entry_size e) end.
Definition locate := locate_ [].
Definition is_carrier (es : list entry) (i : nat) : bool := match locate es i with Some (_, carrier, _, _) => true | _ => false end.
(* Later entries contribute all of their variables to the carrier's index. *)
Inductive carrier_at : list entry -> nat -> Prop :=
| carrier_at_prefix later earlier :
    carrier_at (later ++ carrier :: earlier) (total entry_size later).
(* p and B, and El, of the carrier X = var i *)
Definition proj_of (es : list entry) (i : nat) : option (tm * tm) := match locate es i with
  | Some (proj B :: _, carrier, _, _) => Some (var (i - 1), wk i B) | _ => None end.
Definition el_of (es : list entry) (i : nat) : option family := match locate es i with
  | Some (el v s :: _, carrier, _, _) => Some (Fam v s (vs (i - fib_size) fib_size)) | Some (proj _ :: el v s :: _, carrier, _, _) => Some (Fam v s (vs (i - 1 - fib_size) fib_size))
  | _ => None end.
(* the component of a morphism at a carrier or at a total object E of El, the only variables that are objects in a source *)
Definition comp_index (es : list entry) (i : nat) : option nat := match locate es i with
  | Some (later, carrier, _, _) => Some (total mor_size later)
  | Some (later, el v s, _, j) => if S j =? fib_size then Some (total mor_size later + (mor_size (el v s) - 1)) else None
  | _ => None end.

(* ** Terms of ⋆: the total object and its map to the source S *)
Fixpoint val_total (w : value) : tm := match w with
  | pulled X t N F => pull (fam_total F) X N (fam_map F) t | itself _ F => fam_total F | structure _ P => gen P 0 end
with val_map (w : value) : tm := match w with
  | pulled X t N F => gen (pull_sg (fam_total F) X N (fam_map F) t) 2 | itself _ F => fam_map F | structure _ P => gen P 1 end
with fam_total (F : family) : tm := match F with Fam _ _ G => part_of G 0 | Val w => val_total w end
with fam_map (F : family) : tm := match F with Fam _ _ G => part_of G 1 | Val w => val_map w end.
Definition val_source (w : value) : tm := match w with
  | pulled X _ _ _ => X | itself N _ => N
  | structure Z P => match nth_error (rev (entries P)) 1 with
      | Some (field (maps _ B) _) | Some (proj B) => unwk 1 B | _ => Z end end.
(* the variance and the side of a term of ⋆. A term U(Ψ) has every variance and side, since Core(Z) is a groupoid *)
Fixpoint value_sign (w : value) : option (sign * side) := match w with pulled _ _ _ F | itself _ F => family_sign F | structure _ _ => None end
with family_sign (F : family) : option (sign * side) := match F with Fam v s _ => Some (v, s) | Val w => value_sign w end.
(* ** The components *)
Inductive source := of_ty (t : tm) (r : option nat) | of_value (w : value) (r : option nat).
Record atom := Atom { atom_ty : ty; sources : list source }.
Definition wk_in (k n : nat) := up_ren k (Nat.add n).                            (* past n new variables, below k bound ones *)
Definition wk_atom (k n : nat) (a : atom) : atom := Atom (ren_ty (wk_in k n) (atom_ty a))
  (map (fun s => match s with of_ty t r => of_ty (ren (wk_in k n) t) r | of_value w r => of_value (tr_value (nat -> nat) (fun f n => var (f n)) up_ren (wk_in k n) w) r end) (sources a)).

Definition source_comp_index (es : list entry) (t : tm) : option nat :=
  match t with var i => comp_index es i | _ => None end.

Section Components.
(* 1_σ at the inverse data of El: E ×_X X along 1_X is E, for p : E → X. Written in SelfPull.v *)
Context (self : tm -> tm -> tm -> tm * tm).
Context (d : dir).
Definition object_source_map (es : list entry) (σ τ h : list tm) (t : tm) : list tm * tm :=
  let tσ := sub (at_ σ) t in
  let map_ := match source_comp_index es t with
    | Some j => nth j h (var 0)
    | None =>
        (* An ambient variable still uses naturality over the recorded prefix.
           Substitution for ambient variables can change the shape of the source. *)
        let n := total entry_size es in let m := total mor_size es in
        let body := sub (fun x => if x <? n then var (m + x) else var (x + m)) t in
        con (ordinary_motive (eMor (Sg d es) σ)) (maps [wk (n + m) tσ] body) (id_ob tσ) (h ++ τ)
    end in ([tσ], map_).

(* S(h) for a source S that is typed over the first m entries: h_X at a carrier, and 1⟨h⟩ otherwise. [ones] is 1_σ *)
Definition source_map (es : list entry) (σ τ h ones : list tm) (s : source) : option (list tm * tm) :=
  let at_part (m : nat) (k : nat -> nat -> list entry -> list tm -> list tm -> list tm -> list tm -> option (list tm * tm)) :=
    let later := firstn (length es - m) es in let a := total entry_size later in let b := total mor_size later in
    k a b (skipn (length es - m) es) (skipn a σ) (skipn a τ) (skipn b h) (skipn b ones) in
  match s with
  | of_ty _ None | of_value _ None => None
  | of_ty t (Some m) => at_part m (fun a _ es σ τ h _ =>
      Some (object_source_map es σ τ h (unwk a t)))
  | of_value w (Some m) => match w with
    | structure _ _ => at_part m (fun a _ es σ τ h ones =>       (* κ : w[σ] ≡ S(h) ; w[τ], by (nat), and then the projection *)
        let w := tr_value (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - a) w in
        let n := total entry_size es in let m := total mor_size es in
        let inst σ := sub_value (at_ σ) w in
        let gvar := fun x => if x <? n then var (m + x) else var (x + m) in let K := n + m in
        let W := val_total (inst σ) in let q := val_map (inst σ) in let Y := val_source (inst σ) in
        let wτ := inst τ in let wgen := sub_value gvar w in
        let wσ := wk_value K (inst σ) in let S_ := val_source wσ in
        (* S(h), and S(h) over k more variables *)
        let CS := maps [S_] (val_source wgen) in
        let Sh k (e : list tm) := con (ordinary_motive (eMor (wk_sg k (Sg d es)) (map (wk k) σ))) (ren_ty (wk_in K k) CS) (id_ob (wk k Y)) e in
        let f := Sh K (vs 0 K) in
        let C := eqT star (val_total wσ) (pull (val_total wgen) S_ (val_source wgen) (val_map wgen) f) in
        let M := family_motive (Sg d es) σ [S_] (Some (Cocart, After))
                   (motive_direct wσ) (motive_after wgen f) in
        let p := con (ordinary_motive (ePt false 1 (maps [Y] Y) (id_ob Y))) (eqT star (wk 2 W) (pull (wk 2 W) (wk 2 Y) (wk 2 Y) (wk 2 q) (var 1))) (fst (self W Y q))
                   [conb (ordinary_motive (eMor (Sg d es) σ)) CS (id_ob Y); Sh 0 (ones ++ σ)] in
        let κ := con M C p (h ++ τ) in
        let B := pull_sg (val_total wτ) Y (val_source wτ) (val_map wτ) (Sh 0 (h ++ τ)) in
        Some ([W], thenm W (gen B 0) (val_total wτ) (cong_T star W (gen B 0) κ) (gen B 1)))
    | _ => at_part m (fun a _ es σ τ h _ =>
        Some (object_source_map es σ τ h (unwk a (val_total w)))) end end.
(* S⃗(h) ◃ x, for x : A[τ] *)
Definition along (es : list entry) (a : atom) (σ τ h ones : list tm) (x : tm) : cel :=
  whisk (map (source_map es σ τ h ones) (sources a)) None (Cel (view (sub_ty (at_ τ) (atom_ty a))) x).
(* C_e over (τ, h), its point S⃗(1) ◃ σ_e, and the type (S⃗(1) ◃ σ_e)⟨h⟩ ≡ S⃗(h) ◃ τ_e *)
Definition gen_C (es : list entry) (a : atom) (σ ones : list tm) : ty :=
  let n := total entry_size es in let m := total mor_size es in let K := n + m in
  ty_of (hom_of (along (entries (wk_sg K (Sg d es))) (wk_atom n K a) (map (wk K) σ) (vs m n) (vs 0 m) (map (wk K) ones) (var 0))).
Definition point_of (es : list entry) (a : atom) (σ ones : list tm) (x : tm) : tm := term (along es a σ σ ones ones x).
Definition carried (es : list entry) (a : atom) (σ τ h ones : list tm) (x : tm) : tm :=
  con (ordinary_motive (eMor (Sg d es) σ)) (gen_C es a σ ones) (point_of es a σ ones x) (h ++ τ).
Definition comp_at (es : list entry) (a : atom) (σ τ h ones : list tm) (x y : tm) : ty :=
  let R := along es a σ τ h ones y in eqT (ty_of (hom_of R)) (carried es a σ τ h ones x) (term R).
Definition one_at (es : list entry) (a : atom) (σ ones : list tm) (x : tm) : tm :=
  conb (ordinary_motive (eMor (Sg d es) σ)) (gen_C es a σ ones) (point_of es a σ ones x).
End Components.
