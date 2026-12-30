(* The terms that the rules refer to by name (§§2, 4, 5, 6): identities, |c|, composites, whiskerings, cells at the free
   arrow, and mv. Each is one coherence, or (con) applied to one, with its context written out.

   The context of such a coherence is written with levels: var i is its i-th entry. [gencoh] turns this into indices. *)
From CaTTExp.Kernel Require Export Syntax.

Definition lower (k : nat) : tm -> tm := ren (fun n => k - 1 - n).
Definition lower_ty (k : nat) : ty -> ty := ren_ty (fun n => k - 1 - n).
Fixpoint tel_ctx_from (i : nat) (D : list ty) (acc : list ty) : list ty := match D with
  | [] => acc | A :: D => tel_ctx_from (S i) D (lower_ty i A :: acc) end.
Definition tel_ctx (D : list ty) : list ty := tel_ctx_from 0 D [].
Definition gencoh (D : list ty) (A : ty) (s : list tm) : tm := coh (tel_ctx D) (lower_ty (length D) A) (rev s).
Definition vs (i n : nat) : list tm := map var (seq i n).

(* A type of cells: the inputs and the output of its multimaps, its gap, and its faces, those of the lowest dimension
   first. [base] is None for the types X ≡ Y between objects and the cells over them. *)
Record hom := Hom { base_of : option (list tm * tm); gap_of : nat; faces : list (kind * tm * tm) }.
Record cel := Cel { hom_of : hom; term : tm }.
Definition base_ty (b : option (list tm * tm)) : ty := match b with None => star | Some (Xs, Z) => maps Xs Z end.
Definition ty_of (H : hom) : ty := fold_left (fun A '(k, s, t) => cell k (gap_of H) A s t) (faces H) (base_ty (base_of H)).
Fixpoint view (A : ty) : hom := match A with
  | star => Hom None 0 [] | maps Xs Z => Hom (Some (Xs, Z)) 0 []
  | cell k g A s t => let H := view A in Hom (base_of H) g (faces H ++ [(k, s, t)]) end.
Definition dim (H : hom) : nat := length (faces H).
Definition inputs (H : hom) : list tm := match base_of H with Some (Xs, _) => Xs | None => [] end.
Definition output (H : hom) : tm := match base_of H with Some (_, Z) => Z | None => var 0 end.
Definition upto (i : nat) (H : hom) : hom := Hom (base_of H) (gap_of H) (firstn i (faces H)).
Definition with_face (H : hom) (k : kind) (s t : tm) : hom := Hom (base_of H) (gap_of H) (faces H ++ [(k, s, t)]).
Definition set_gap (g : nat) (H : hom) : hom := Hom (base_of H) g (faces H).
Definition to_ (H : hom) (s t : tm) : ty := cell To (gap_of H) (ty_of H) s t.
Definition eq_ (H : hom) (s t : tm) : ty := cell Eq (gap_of H) (ty_of H) s t.
Definition dface : kind * tm * tm := (To, var 0, var 0).
Definition src (H : hom) (i : nat) : tm := snd (fst (nth i (faces H) dface)).
Definition tgt (H : hom) (i : nat) : tm := snd (nth i (faces H) dface).
(* the lower face i of a cell, as a cell *)
Definition face (last : bool) (i : nat) (H : hom) : cel := Cel (upto i H) (if last then tgt H i else src H i).

(* The generic type of cells with the same shape as H, over entries that start at the level o: the objects first, then the
   faces in pairs. *)
Definition shape_size (H : hom) : nat := match base_of H with Some (Xs, _) => S (length Xs) | None => 0 end + 2 * dim H.
Definition generic (o : nat) (H : hom) : hom :=
  let n := length (inputs H) in let m := match base_of H with Some _ => S n | None => 0 end in
  Hom (match base_of H with Some _ => Some (vs o n, var (o + n)) | None => None end) (gap_of H)
    (map (fun p => (fst (fst (snd p)), var (o + m + 2 * fst p), var (o + m + 2 * fst p + 1))) (combine (seq 0 (dim H)) (faces H))).
Definition generic_faces (o : nat) (H : hom) : list ty :=
  let G := generic o H in flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H)).
Definition generic_ctx (o : nat) (H : hom) : list ty :=
  match base_of H with Some (Xs, _) => repeat star (S (length Xs)) | None => [] end ++ generic_faces o H.
Definition face_args (H : hom) : list tm := flat_map (fun '(_, s, t) => [s; t]) (faces H).
Definition shape_args (H : hom) : list tm := match base_of H with Some (Xs, Z) => Xs ++ [Z] | None => [] end ++ face_args H.

(* ** Identities and arrows of invertible cells *)
Definition over_generic (H : hom) (A : hom -> tm -> ty) (x : tm) : tm :=
  let G := generic 0 H in let n := shape_size H in gencoh (generic_ctx 0 H ++ [ty_of G]) (A G (var n)) (shape_args H ++ [x]).
Definition refl (H : hom) (x : tm) : tm := over_generic H (fun G x => eq_ G x x) x.
Definition idt (H : hom) (x : tm) : tm := over_generic H (fun G x => to_ G x x) x.
Definition id_ob (X : tm) : tm := gencoh [star] (maps [var 0] (var 0)) [X].
(* |c| : x → y for c : x ≡ y in H. Between objects it is a map *)
Definition arrow_ty (H : hom) (x y : tm) : ty := match base_of H, faces H with None, [] => maps [x] y | _, _ => to_ H x y end.
Definition arrow_in (g : nat) (H : hom) (x y c : tm) : tm :=                          (* |c| in the gap g *)
  let G := generic 0 H in let n := shape_size H in
  gencoh (generic_ctx 0 H ++ [ty_of G; ty_of G; eq_ G (var n) (var (S n))]) (arrow_ty (set_gap g G) (var n) (var (S n))) (shape_args H ++ [x; y; c]).
Definition arrow_of (H : hom) := arrow_in (gap_of H) H.

(* ** Composites of cells. [cmp m t f] is t followed by f along the faces of dimension m: f has the dimension m + 1 and
   starts at the last face of t of dimension m. [pcmp m f t] has f before t. If both have the dimension m + 1 they are the
   same term. *)
Definition replace_faces (m : nat) (H : hom) (low : kind * tm * tm) (up : nat -> tm -> tm) : hom :=
  Hom (base_of H) (gap_of H) (map (fun p => let '(i, (k, s, t)) := p in
    if i <? m then (k, s, t) else if i =? m then low else (k, up i s, up i t)) (combine (seq 0 (dim H)) (faces H))).
(* At the first face above the join, precomposition becomes composition of two
   cells of the same dimension. Use the same coherence as [pcmp] at that dimension. *)
Definition cmp_face (go : bool -> nat -> cel -> cel -> cel) (after : bool) (m i : nat) (t f : cel) : cel :=
  if after then go true m t f else if i =? S m then go true m f t else go false m t f.
Fixpoint cmp_ (n : nat) (after : bool) (m : nat) (t f : cel) : cel := match n with 0 => t | S n =>
  let H := hom_of t in
  let ends (H F : hom) := let k := fst (fst (nth m (faces H) dface)) in if after then (k, src H m, tgt F m) else (k, src F m, tgt H m) in
  let whole (H : hom) (f : cel) := replace_faces m H (ends H (hom_of f)) (fun i s => term (cmp_face (cmp_ n) after m i (Cel (upto i H) s) f)) in
  let o := shape_size H in let G := generic 0 H in
  let F := with_face (upto m G) (fst (fst (nth m (faces H) dface))) (if after then tgt G m else var (S o)) (if after then var (S o) else src G m) in
  Cel (whole H f) (gencoh (generic_ctx 0 H ++ [ty_of G; ty_of (upto m G); ty_of F]) (ty_of (whole G (Cel F (var (S (S o))))))
                          (shape_args H ++ [term t; if after then tgt (hom_of f) m else src (hom_of f) m; term f])) end.
Definition cmp (m : nat) (t f : cel) : cel := cmp_ (S (dim (hom_of t))) true m t f.
Definition pcmp (m : nat) (f t : cel) : cel := if dim (hom_of t) =? S m then cmp m f t else cmp_ (S (dim (hom_of t))) false m t f.
(* the composite along the dimension just below, t ; f *)
Definition seqc (t f : cel) : cel := cmp (dim (hom_of t) - 1) t f.

(* ** Whiskering by maps, a coherence over a tree. [plug] puts multimaps into some inputs of a cell, and [after] puts the
   cell into an input of a multimap, beside other inputs. If nothing is put anywhere, the cell is unchanged. *)
Definition plugs := list (option (list tm * tm)).
Record post := Post { left_ins : list tm; right_ins : list tm; new_out : tm; post_map : tm }.
Fixpoint flat_ins (Xs : list tm) (ps : plugs) : list tm := match Xs, ps with
  | X :: Xs, Some (Ws, _) :: ps => Ws ++ flat_ins Xs ps | X :: Xs, None :: ps => X :: flat_ins Xs ps | Xs, [] => Xs | [], _ => [] end.
Definition trivial (ps : plugs) (q : option post) : bool :=
  forallb (fun p => match p with None => true | Some _ => false end) ps && match q with None => true | Some _ => false end.
(* the inputs Ws of the maps that are put in, then these maps, over the generic objects 0, …, n *)
Fixpoint plug_obs (o : nat) (ps : plugs) : list ty * plugs * nat := match ps with
  | [] => ([], [], o) | None :: ps => let '(D, qs, o) := plug_obs o ps in (D, None :: qs, o)
  | Some (Ws, _) :: ps => let '(D, qs, o') := plug_obs (o + length Ws) ps in (repeat star (length Ws) ++ D, Some (vs o (length Ws), var 0) :: qs, o') end.
Fixpoint plug_maps (o i : nat) (qs : plugs) : list ty * plugs * nat := match qs with
  | [] => ([], [], o) | None :: qs => let '(D, qs, o) := plug_maps o (S i) qs in (D, None :: qs, o)
  | Some (Ws, _) :: qs => let '(D, qs, o') := plug_maps (S o) (S i) qs in (maps Ws (var i) :: D, Some (Ws, var o) :: qs, o') end.
Definition plug_ob_args (ps : plugs) : list tm := flat_map (fun p => match p with Some (Ws, _) => Ws | None => [] end) ps.
Definition plug_map_args (ps : plugs) : list tm := flat_map (fun p => match p with Some (_, h) => [h] | None => [] end) ps.
Definition whisk_hom (up : nat -> tm -> tm) (ps : plugs) (q : option post) (H : hom) : hom :=
  let ins := flat_ins (inputs H) ps in let g := length (flat_ins (firstn (gap_of H) (inputs H)) (firstn (gap_of H) ps)) in
  Hom (Some match q with None => (ins, output H) | Some q => (left_ins q ++ ins ++ right_ins q, new_out q) end)
    (match faces H, q with [], _ => 0 | _, None => g | _, Some q => length (left_ins q) + g end)
    (map (fun p => let '(i, (k, s, t)) := p in (k, up i s, up i t)) (combine (seq 0 (dim H)) (faces H))).
Fixpoint whisk_ (n : nat) (ps : plugs) (q : option post) (t : cel) : cel :=
  if trivial ps q then t else match n with 0 => t | S n =>
  let H := hom_of t in
  (* a map before a multimap is put into its slot, so that f ; g has one form *)
  match (if trivial ps None then faces H else [dface]), q with
  | [], Some r => whisk_ n (repeat None (length (left_ins r)) ++ [Some (inputs H, term t)] ++ repeat None (length (right_ins r))) None
                    (Cel (Hom (Some (left_ins r ++ [output H] ++ right_ins r, new_out r)) 0 []) (post_map r))
  | _, _ =>
  let whole ps q H := whisk_hom (fun i s => term (whisk_ n ps q (Cel (upto i H) s))) ps q H in
  let k := length (inputs H) in
  let '(D1, qs, o1) := plug_obs (S k) ps in
  let '(D2, q', o2) := match q with None => ([], None, o1)
    | Some r => let a := length (left_ins r) in let b := length (right_ins r) in
                (repeat star (a + b + 1), Some (Post (vs o1 a) (vs (o1 + a) b) (var (o1 + a + b)) (var 0)), o1 + a + b + 1) end in
  let '(D3, qs, o3) := plug_maps o2 0 qs in
  let '(D4, q', o4) := match q' with None => ([], None, o3)
    | Some r => ([maps (left_ins r ++ [var k] ++ right_ins r) (new_out r)], Some (Post (left_ins r) (right_ins r) (new_out r) (var o3)), S o3) end in
  let G0 := generic 0 H in
  let G := Hom (base_of G0) (gap_of G0) (map (fun p => (fst (fst (snd p)), var (o4 + 2 * fst p), var (o4 + 2 * fst p + 1))) (combine (seq 0 (dim H)) (faces H))) in
  let D5 := flat_map (fun i => [ty_of (upto i G); ty_of (upto i G)]) (seq 0 (dim H)) in
  let D := repeat star (S k) ++ D1 ++ D2 ++ D3 ++ D4 ++ D5 ++ [ty_of G] in
  Cel (whole ps q H) (gencoh D (ty_of (whole qs q' G))
    (inputs H ++ [output H] ++ plug_ob_args ps ++ match q with None => [] | Some r => left_ins r ++ right_ins r ++ [new_out r] end
     ++ plug_map_args ps ++ match q with None => [] | Some r => [post_map r] end ++ face_args H ++ [term t])) end end.
Definition whisk (ps : plugs) (q : option post) (t : cel) : cel := whisk_ (2 + dim (hom_of t)) ps q t.
Definition map_cel (Xs : list tm) (Z f : tm) : cel := Cel (Hom (Some (Xs, Z)) 0 []) f.
(* h ◃ t and t ▹ p for cells between maps with one source, and f ; g *)
Definition pre (W h : tm) (t : cel) : cel := whisk [Some ([W], h)] None t.
Definition postc (t : cel) (Z' p : tm) : cel := whisk [] (Some (Post [] [] Z' p)) t.
Definition thenm (X Y Z f g : tm) : tm := term (pre X f (map_cel [Y] Z g)).

(* ** Cells at the free arrow I = ⟦D¹⟧ (§6 and ch. 5 §5.3.1). The slot of I is the input after Xs, and the cell stands in
   the gap before it. *)
Definition arrow_sg : sg := Sg First [ field (cell To 0 (maps [] (var 2)) (var 1) (var 0)) [];
  field (maps [] (var 1)) []; field (maps [] (var 0)) []; carrier ].
Definition I_ : tm := gen arrow_sg 0.
Definition Iend (b : bool) : tm := gen arrow_sg (if b then 2 else 1).
Definition Iarr : tm := gen arrow_sg 3.
Record arrow_slot := Slot { I_ob : tm; I_0 : tm; I_1 : tm; I_i : tm; I_at : nat }.   (* I_at is the place of I *)
Definition the_I (n : nat) : arrow_slot := Slot I_ (Iend false) (Iend true) Iarr n.
(* c[0] and c[1] *)
Definition at_end (I : arrow_slot) (b : bool) (c : cel) : cel :=
  whisk (repeat None (I_at I) ++ [Some ([], if b then I_1 I else I_0 I)] ++ repeat None (length (inputs (hom_of c)) - S (I_at I))) None c.
Definition end_hom (I : arrow_slot) (b : bool) (H : hom) : hom := hom_of (at_end I b (Cel H (var 0))).
(* ∂ᵢ for a cell c of type H with the given c[0] = p and c[1] = q, and c[i] *)
Fixpoint tens_ (n : nat) (I : arrow_slot) (H : hom) (p q : tm) : hom := match n with 0 => H | S n =>
  let at_i (c : cel) : cel := tens_cel n I c in
  let P := Cel (set_gap (I_at I) (end_hom I false H)) p in let Q := Cel (set_gap (I_at I) (end_hom I true H)) q in
  match dim H with 0 => with_face (hom_of P) To p q | S m' =>
    (* L_m and R_m, by recursion on m = S m' *)
    let fix LR (l : bool) (m' : nat) (c : cel) : cel := match m' with 0 => c | S m'' =>
      if l then cmp m'' (LR false m'' c) (at_i (face true m'' H)) else pcmp m'' (at_i (face false m'' H)) (LR true m'' c) end in
    let '(e, e') := if Nat.even m' then (Q, P) else (P, Q) in      (* m odd: (b, a) *)
    let s := cmp m' (at_i (face false m' H)) (LR true m' e) in
    let t := cmp m' (LR false m' e') (at_i (face true m' H)) in
    with_face (hom_of s) To (term s) (term t) end end
with tens_cel (n : nat) (I : arrow_slot) (c : cel) : cel := match n with 0 => c | S n =>
  let H := hom_of c in let k := length (inputs H) in
  let whole (I : arrow_slot) (c : cel) := tens_ n I (hom_of c) (term (at_end I false c)) (term (at_end I true c)) in
  let G := generic 0 H in let o := shape_size H in
  let J := Slot (var (I_at I)) (var (S o)) (var (S (S o))) (var (S (S (S o)))) (I_at I) in
  Cel (whole I c) (gencoh (generic_ctx 0 H ++ [ty_of G; maps [] (I_ob J); maps [] (I_ob J); cell To 0 (maps [] (I_ob J)) (I_0 J) (I_1 J)])
    (ty_of (whole J (Cel G (var o)))) (shape_args H ++ [term c; I_0 I; I_1 I; I_i I])) end.
Definition tens (I : arrow_slot) (H : hom) (p q : tm) : hom := tens_ (3 * S (dim H)) I H p q.
Definition at_arrow (I : arrow_slot) (c : cel) : cel := tens_cel (3 * S (dim (hom_of c))) I c.

(* The moved cylinder at j ≥ 1. Its head extends the cylinder context by the
   two new ends and their equalities to c[a] and c[b]. *)
Definition arrow_move_slot (H : hom) : arrow_slot :=
  let o := shape_size H in
  Slot (var (gap_of H)) (var (S o)) (var (S (S o))) (var (S (S (S o)))) (gap_of H).
Definition arrow_move_telescope (H : hom) : list ty :=
  let G := generic 0 H in let o := shape_size H in let I := arrow_move_slot H in
  let A := end_hom I false G in let B := end_hom I true G in
  let C := Cel G (var o) in
  generic_ctx 0 H ++
  [ty_of G; maps [] (I_ob I); maps [] (I_ob I);
   cell To 0 (maps [] (I_ob I)) (I_0 I) (I_1 I);
   ty_of A; cell Eq (gap_of H) (ty_of A) (term (at_end I false C)) (var (4 + o));
   ty_of B; cell Eq (gap_of H) (ty_of B) (term (at_end I true C)) (var (6 + o))].
Definition arrow_move_type (H : hom) : ty :=
  let o := shape_size H in
  ty_of (tens (arrow_move_slot H) (generic 0 H) (var (4 + o)) (var (6 + o))).
Definition mv_higher (I : arrow_slot) (c : cel) (p k0 q k1 : tm) : tm :=
  let H := hom_of c in
  gencoh (arrow_move_telescope H) (arrow_move_type H)
    (shape_args H ++ [term c; I_0 I; I_1 I; I_i I; p; k0; q; k1]).

(* Moving an arbitrary filler m : ∂ᵢ(a, b) along k : a ≡ a' and l : b ≡ b'
   to ∂ᵢ(a', b'). This uses one coherence for maps and two (con) applications
   for higher cells. The higher (arrow) row uses [mv_higher] instead. *)
Definition con_eq (H : hom) (left : bool) (u : tm) (C : tm -> ty) (p y c : tm) : tm := con (ordinary_motive (ePt left (gap_of H) (ty_of H) u)) (C (var 1)) p [c; y].
Definition mv (n : nat) (H : hom) (a b a' b' m k l : tm) : tm :=
  let I := the_I n in
  match faces H with
  | [] => let A := hom_of (at_end I false (Cel H (var 0))) in let G := set_gap n (generic 0 A) in
          let L := set_gap (length (inputs A)) G in let o := shape_size A in      (* k and l stand in the last gap, as every cell ≡ between maps *)
          gencoh (generic_ctx 0 A ++ [ty_of G; ty_of G; eq_ L (var o) (var (o + 1)); ty_of G; ty_of G; eq_ L (var (o + 3)) (var (o + 4)); to_ G (var o) (var (o + 3))])
                 (to_ G (var (o + 1)) (var (o + 4))) (shape_args A ++ [a; a'; k; b; b'; l; m])
  | _ => let w := wk_ty 2 in let H2 := view (w (ty_of H)) in
         let A := set_gap n (end_hom I false H) in let B := set_gap n (end_hom I true H) in
         con_eq B true b (fun y => ty_of (tens I H2 (wk 2 a') y))
           (con_eq A true a (fun y => ty_of (tens I H2 y (wk 2 b))) m a' k) b' l end.

Definition arrow_move (I : arrow_slot) (c : cel) (p k0 q k1 : tm) : tm :=
  let H := hom_of c in
  match faces H with
  | [] => mv (I_at I) H (term (at_end I false c)) (term (at_end I true c))
      p q (term (at_arrow I c)) k0 k1
  | _ => mv_higher I c p k0 q k1
  end.
