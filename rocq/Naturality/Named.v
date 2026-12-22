From Stdlib Require Import Lists.List Bool.Bool PArith.BinPos.
From CaTTExp Require Import Syntax TypingWith GrayMarks DesHeads Kernel.Rules Kernel.Names Kernel.Marks
  Kernel.Definitions Kernel.Registry Kernel.Library Naturality.Glue Naturality.Cylinder Naturality.Lid
  Naturality.TopFiller.
Import ListNotations.

(* Cells made with opaque definitions, for the long constructions of LidThree.v.

   The type of a large composite is much larger than what the checker needs to
   see. So the constructions are cut into definitions over small contexts of
   variables, and each is checked once (Kernel/Library.v). [use] applies a
   definition. Its type is the instance of the declared type, so the body never
   shows. A cell whose body has to show in a type is instantiated instead
   ([inst]).

   First use: the action of a long composite of 3-cells on a cell
   ([action]). Each step gives a square, and [row] pastes n squares over
   variables. *)
Local Notation K := kernel_name.
Definition V i A : cell := (var i, A).
Definition nothing : cell := V 0 star.
Definition between (s t : cell) : Ty K := arr (snd s) (fst s) (fst t).
Definition ctx_of (cells : list cell) : Ctx K := fold_left (fun G c => extend G (snd c)) cells empty.
Definition inv_only : verdict := {| jinv := true; jps := false |}.
Definition marked (vars : list nat) : marks := map (fun i => (i, inv)) vars.

(* The entry that defines c over the variables G; it has to be inv. *)
Definition defines (key : BinNums.positive) (G : list cell) (ms : marks) (c : cell) : entry :=
  (key, Build_request kernel_names (ctx_of G) ms (snd c) inv_only (fst c)).
Definition use (key : BinNums.positive) (c : cell) (args : list (Tm K)) : cell :=
  let s := of_list sub_empty args in (former (opaque key) d_nil s, subst_ty (snd c) s).
Definition inst (c : cell) (args : list (Tm K)) : cell :=
  let s := of_list sub_empty args in (subst_tm K (fst c) s, subst_ty (snd c) s).

(* The action on the variables that Y selects *)
Definition Kf : filler (K:=K) := kernel_filler 6.
Definition only n chosen : Sel := map (fun i => existsb (Nat.eqb i) chosen) (seq 0 n).
Definition act Y (c : cell) : cell := (cyl Kf (gen Y) (fst c), cyl_ty Kf (gen Y) (fst c) (snd c)).

(* A square of 3-cells: [below; right] ⇛ [left; above], where below is the step
   at the source and above the step at the target of the cell acted on. *)
Record sq := { below : cell; above : cell; left : cell; right : cell; body : cell }.
Definition no_square := {| below := nothing; above := nothing; left := nothing; right := nothing; body := nothing |}.

(* Pasting two squares: the filler of a vertical composite *)
Definition key_paste : BinNums.positive := 3.
Definition pair_sel := only 9 [4; 5; 6; 7; 8].
Definition pair_ctx : Ctx K := cyl_ctx Kf (glue 3 3 2) pair_sel.
Definition pair_body : cell := act pair_sel (coh_id (glue 3 3 2) (glue_ty 3 3 2), glue_ty 3 3 2).
Definition paste (p q : sq) : sq :=
  {| below := cc 2 (below p) (below q); above := cc 2 (above p) (above q); left := left p; right := right q;
     body := use key_paste pair_body
       (bd (base (below p)) ++
        [from (below p); from (above p); fst (left p); to (below p); to (above p); fst (right p);
         fst (below p); fst (above p); fst (body p);
         to (below q); to (above q); fst (right q); fst (below q); fst (above q); fst (body q)]) |}.

(* n squares in a row, over variables *)
Definition disc2 : list cell := [V 0 star; V 1 star; V 2 (arr star (var 0) (var 1)); V 3 (arr star (var 0) (var 1))].
Definition two i : cell := V i (arr (arr star (var 0) (var 1)) (var 2) (var 3)).
Fixpoint more_squares (G : list cell) (a a' l : cell) (n : nat) : list cell * list sq :=
  match n with
  | 0 => (G, [])
  | S m =>
      let e := length G in
      let b := two e in let b' := two (e + 1) in let r := V (e + 2) (between b b') in
      let s := V (e + 3) (between a b) in let s' := V (e + 4) (between a' b') in
      let q := V (e + 5) (between (cc 2 s r) (cc 2 l s')) in
      let '(D, qs) := more_squares (G ++ [b; b'; r; s; s'; q]) b b' r m in
      (D, {| below := s; above := s'; left := l; right := r; body := q |} :: qs)
  end.
Definition row n : list cell * list sq :=
  let a := two 4 in let a' := two 5 in let l := V 6 (between a a') in
  more_squares (disc2 ++ [a; a'; l]) a a' l n.
Definition row_body n : cell :=
  match snd (row n) with [] => nothing | q :: qs => body (fold_left paste qs q) end.
Definition key_row n : BinNums.positive := Pos.of_nat (1000 + n).
Definition row_entry n : entry :=
  defines (key_row n) (fst (row n)) (marked (map (fun i => 6 * i + 12) (seq 0 n))) (row_body n).
Definition in_row (qs : list sq) : sq :=
  let p := hd no_square qs in
  {| below := along 2 (map below qs); above := along 2 (map above qs); left := left p; right := right (last qs p);
     body := use (key_row (length qs)) (row_body (length qs))
       (bd (base (below p)) ++ [from (below p); from (above p); fst (left p)] ++
        flat_map (fun q => [to (below q); to (above q); fst (right q); fst (below q); fst (above q); fst (body q)]) qs) |}.

(* Long composites are bracketed in groups of six. Checking a row takes time
   about n⁵. *)
Fixpoint groups {X} (fuel : nat) (cs : list X) : list (list X) :=
  match fuel, cs with S f, _ :: _ => firstn 6 cs :: groups f (skipn 6 cs) | _, _ => [] end.
Definition by_sixes {X} (f : list X -> X) (cs : list X) : X := f (map f (groups (length cs) cs)).
Definition composite3 (cs : list cell) : cell := by_sixes (along 2) cs.
(* The action of a composite of 3-cells. The steps are given at the source and
   at the target of the selected cell. *)
Definition action Y (steps steps' : list cell) : cell :=
  body (by_sixes in_row (map (fun '(c, c') =>
    {| below := c; above := c'; left := act Y (from c, base c); right := act Y (to c, base c); body := act Y c |})
    (combine steps steps'))).

Definition row_entries : list entry :=
  map row_entry [7; 6; 5; 4; 3; 2] ++
  [(key_paste, Build_request kernel_names pair_ctx (marked [12; 18]) (snd pair_body) inv_only (fst pair_body))].
Lemma rows_checked : check_library row_entries = true.
Proof. vm_compute. reflexivity. Qed.

(* Suspension, for the kernel's names. A suspended term lives in the hom
   between the first two variables. The copy of definition k is k + 100. *)
Definition susp_name (k : K) : K :=
  match k with
  | primitive p => primitive (Build_des_name (des_operation p) (S (des_dimension p)))
  | opaque p => opaque (p + 100)%positive
  | k => k     (* not used at the other names *)
  end.
Fixpoint susp_ty (A : Ty K) : Ty K :=
  match A with
  | star => arr star (var 0) (var 1)
  | arr B t u => arr (susp_ty B) (susp_tm t) (susp_tm u)
  end
with susp_tm (t : Tm K) : Tm K :=
  match t with
  | var i => var (S (S i))
  | coh D A s => coh (susp_ctx D) (susp_ty A) (susp_sub s)
  | cst k => cst k
  | former k ix s => former (susp_name k) ix (susp_sub s)
  end
with susp_ctx (G : Ctx K) : Ctx K :=
  match G with
  | empty => extend (extend empty star) star
  | extend G A => extend (susp_ctx G) (susp_ty A)
  end
with susp_sub (s : Sub K) : Sub K :=
  match s with
  | sub_empty => sub_extend (sub_extend sub_empty (var 0)) (var 1)
  | sub_extend s t => sub_extend (susp_sub s) (susp_tm t)
  end.
Definition susp (c : cell) : cell := (susp_tm (fst c), susp_ty (snd c)).
Definition susp_entry (e : entry) : entry :=
  let '(key, q) := e in
  ((key + 100)%positive,
   Build_request kernel_names (susp_ctx (asked_arity _ q)) (map (fun '(i, m) => (S (S i), m)) (asked_marks _ q))
     (susp_ty (asked_result _ q)) (asked_declared _ q) (susp_tm (asked_body _ q))).
