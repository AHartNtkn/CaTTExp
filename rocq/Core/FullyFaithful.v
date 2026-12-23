(* A map s : A → B with l ; s ≡ 1 and s ; r ≡ 1 is fully faithful on equations: a cell
   K : s ; a ≡ s ; b between maps a, b : B → X gives ur : a ≡ b ([full]), with s ◃ ur ≡ K
   ([full_at]). l and r are the inverses of the structure ℤ of Core/CircleExamples.v; that
   they agree is not part of the data and is not used as such: s ; l ≡ 1 is computed ([sl0]).
   Sections 1 and 2 have the tools: chains of cells, and the case s ≡ 1. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. Chains of cells *)
(* equality of cells between cells *)
Definition eq2 (e e' : eq_ (K := name)) := eqv (eq_ty e) (pf e) (pf e').
Definition lp := mpv. Definition E_ := eqvv.
(* a chain as a list of atoms with directions; its composite *)
Definition dir (d : bool * eq_ (K := name)) := if fst d then snd d else turn (snd d).
Definition comp_ (l : list (bool * eq_ (K := name))) : eq_ := match map dir l with [] => rfl (v 0) (v 0) (v 0) | e :: es => path e es end.
Definition rebrk (es : list (bool * eq_ (K := name))) (F G : list (eq_ (K := name)) -> eq_ (K := name)) : Tm name :=
  let ds := map fst es in let gs := map (fun '(i, d) => che i d) (combine (seq 0 (length ds)) ds) in
  let e0 := match es with (d, e) :: _ => (from e, to e, if d then lhs e else rhs e) | _ => (v 0, v 0, v 0) end in
  under (chD ds) (eq_ty (F gs)) (pf (F gs)) (pf (G gs)) ([fst (fst e0); snd (fst e0); snd e0] ++ flat_map (fun de : bool * eq_ (K := name) => let (d, e) := de in [if d then rhs e else lhs e; pf e]) es).
(* replace the segment A of a chain by B: pre · A · post ≡ pre · B · post for t : A ≡ B *)
Definition seg (P A B Q : eq_ (K := name)) t := let x n := v n in
  let p := eqvv 0 1 (x 2) (x 3) 4 in let a := eqvv 0 1 (x 3) (x 5) 6 in let b := eqvv 0 1 (x 3) (x 5) 7 in let q := eqvv 0 1 (x 5) (x 9) 10 in
  under [star; star; ob 0 1; ob 0 1; eq_ty p; ob 0 1; eq_ty a; eq_ty b; eqv (eq_ty a) (pf a) (pf b); ob 0 1; eq_ty q] (eqv (ob 0 1) (x 2) (x 9)) (pf (path p [a; q])) (pf (path p [b; q]))
    [from A; to A; lhs P; lhs A; pf P; rhs A; pf A; pf B; t; rhs Q; pf Q].
(* nb: φ ≡ 1 and K : a ≡ b give φ ; K moved to a ≡ b, which is K *)
Definition nbl (eps : eq_ (K := name)) (k : eq_ (K := name)) := let a := lhs_m k in let b := rhs_m k in
  path (turn (one_l a)) [turn (post_ eps a); pre_ (lhs_m eps) k; post_ eps b; one_l b].
Definition nbD : list (Ty name) := [star; star; ob 0 0; eqv (ob 0 0) (v 2) (unit_ star (v 0)); ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5)].
Definition nbe := eqvv 0 0 (v 2) (unit_ star (v 0)) 3. Definition nbk := eqvv 0 1 (v 4) (v 5) 6.
Definition nbt := under nbD (eq_ty nbk) (pf (nbl nbe nbk)) (v 6) (Row 0 7).
Definition nb_ (eps k : eq_ (K := name)) := sub_ nbt [from k; to k; lhs eps; pf eps; lhs k; rhs k; pf k].
(* 2. s ; l ≡ 1, and φ ≡ 1 *)
(* a map s : A → B with l ; s ≡ 1 and s ; r ≡ 1 *)
Definition HD : list (Ty name) := [star; star; ob 0 1; ob 1 0; ob 1 0; eqv (ob 1 1) (comp (v 1) (v 0) (v 3) (v 1) (v 2)) (unit_ star (v 1)); eqv (ob 0 0) (comp (v 0) (v 1) (v 2) (v 0) (v 4)) (unit_ star (v 0))].
Definition hs := lp 0 1 2. Definition hl := lp 1 0 3. Definition hr := lp 1 0 4. Definition hsl := cmp hs hl.
Definition hls := eqvv 1 1 (tm (cmp hl hs)) (unit_ star (v 1)) 5. Definition hsr := eqvv 0 0 (tm (cmp hs hr)) (unit_ star (v 0)) 6.
Definition sl0 := path (turn (one_r hsl)) [turn (pre_ hsl hsr); assoc hs hl (cmp hs hr); pre_ hs (turn (assoc hl hs hr)); pre_ hs (post_ hls hr); pre_ hs (one_l hr); hsr].
(* φ ≡ 1 and M : φ ; a ≡ φ ; b. The cell fl : a ≡ b has φ ◃ fl ≡ M *)
Definition fl (eps M : eq_ (K := name)) a b := path (turn (one_l a)) [turn (post_ eps a); M; post_ eps b; one_l b].
Definition flD : list (Ty name) := [star; star; ob 0 0; eqv (ob 0 0) (v 2) (unit_ star (v 0)); ob 0 1; ob 0 1; eqv (ob 0 1) (comp (v 0) (v 0) (v 2) (v 1) (v 4)) (comp (v 0) (v 0) (v 2) (v 1) (v 5))].
Definition fa := lp 0 1 4. Definition fb := lp 0 1 5. Definition fph := lp 0 0 2.
Definition fM := eqvv 0 1 (tm (cmp fph fa)) (tm (cmp fph fb)) 6.
Definition fK := fl nbe fM fa fb.
Definition xa := path (post_ nbe fa) [one_l fa]. Definition xb := path (post_ nbe fb) [one_l fb].
(* z ≡ x·(x⁻¹ z y)·y⁻¹ ≡ x·(x⁻¹ M y)·y⁻¹ ≡ M, by the lemma cgr on conjugation *)
Definition cj (x y k : eq_ (K := name)) := path x [k; turn y].
Definition cjk (x y k k' : eq_ (K := name)) t := let X := eqvv 0 1 (v 2) (v 3) 4 in let Y := eqvv 0 1 (v 5) (v 6) 7 in let k_ i := eqvv 0 1 (v 3) (v 6) i in
  under [star; star; ob 0 1; ob 0 1; eq_ty X; ob 0 1; ob 0 1; eq_ty Y; eq_ty (k_ 0); eq_ty (k_ 0); eqv (eq_ty (k_ 0)) (v 8) (v 9)] (eqv (ob 0 1) (v 2) (v 5)) (pf (cj X Y (k_ 8))) (pf (cj X Y (k_ 9)))
   [from x; to x; lhs x; rhs x; pf x; lhs y; rhs y; pf y; pf k; pf k'; t].
Definition cj1 (x y z : eq_ (K := name)) := let X := eqvv 0 1 (v 2) (v 3) 4 in let Y := eqvv 0 1 (v 5) (v 6) 7 in let Z := eqvv 0 1 (v 2) (v 5) 8 in
  under [star; star; ob 0 1; ob 0 1; eq_ty X; ob 0 1; ob 0 1; eq_ty Y; eq_ty Z] (eq_ty Z) (pf (cj X Y (path (turn X) [Z; Y]))) (v 8) [from x; to x; lhs x; rhs x; pf x; lhs y; rhs y; pf y; pf z].
(* z ≡ M from t : x⁻¹ z y ≡ x⁻¹ M y *)
Definition cancel_ (x y z M : eq_ (K := name)) t := let a := cj x y (path (turn x) [z; y]) in let b := cj x y (path (turn x) [M; y]) in
  ctr (csy a z (cj1 x y z)) (ctr (cjk x y (path (turn x) [z; y]) (path (turn x) [M; y]) t) (cj1 x y M) a b M) z a M.
(* x⁻¹ · (φ ◃ K) · y ≡ nb K ≡ K ≡ x⁻¹ · M · y *)
Definition ful := let ph := pre_ fph fK in 
  let D := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5); ob 0 1; eqv (ob 0 1) (v 2) (v 7); ob 0 1; eqv (ob 0 1) (v 7) (v 9); ob 0 1; eqv (ob 0 1) (v 9) (v 11)] in
  let e a b c := eqvv 0 1 (v a) (v b) c in let F := path (turn (path (e 2 3 4) [e 3 5 6])) [e 2 7 8; path (e 7 9 10) [e 9 11 12]] in let G_ := path (turn (e 3 5 6)) [turn (e 2 3 4); e 2 7 8; e 7 9 10; e 9 11 12] in
  let br F G_ z := under D (eq_ty F) (pf F) (pf G_) [v 0; v 1; lhs z; rhs (post_ nbe fa); pf (post_ nbe fa); tm fa; pf (one_l fa); rhs z; pf z; rhs (post_ nbe fb); pf (post_ nbe fb); tm fb; pf (one_l fb)] in
  let nk := nbl nbe fK in let l := path (turn xa) [ph; xb] in let r := path (turn xa) [fM; xb] in
  cancel_ xa xb ph fM (ctr (br F G_ ph) (ctr (nb_ nbe fK) (br G_ F fM) nk fK r) l nk r).
Definition ful_ (eps M : eq_ (K := name)) a b := sub_ ful [from M; to M; lhs eps; pf eps; tm a; tm b; pf M].
(* 3. The general case *)
Definition UD : list (Ty name) := HD ++ [star; ob 1 7; ob 1 7; eqv (ob 0 7) (comp (v 0) (v 1) (v 2) (v 7) (v 8)) (comp (v 0) (v 1) (v 2) (v 7) (v 9))].
Definition ga := lp 1 7 8. Definition gb := lp 1 7 9. Definition gK := eqn (v 0) (v 7) (tm (cmp hs ga)) (tm (cmp hs gb)) (v 10).
Definition ua_ a := path (turn (assoc hl hs a)) [post_ hls a; one_l a].
Definition gM := path (assoc hs hl (cmp hs ga)) [pre_ hs (ua_ ga); gK; turn (pre_ hs (ua_ gb)); turn (assoc hs hl (cmp hs gb))].
Definition gK' := fl sl0 gM (cmp hs ga) (cmp hs gb).
Definition ur_ := path (turn (ua_ ga)) [pre_ hl gK'; ua_ gb].
(* s ◃ (p⁻¹ · k · q) *)
Definition c1D : list (Ty name) := let e a b c := eqvv 1 3 (v a) (v b) c in [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5); ob 1 3; eqv (ob 1 3) (v 4) (v 7); ob 1 3; eqv (ob 1 3) (v 7) (v 9)].
Definition pre3 (h : map_ (K := name)) (p k q : eq_ (K := name)) := let e a b c := eqvv 1 3 (v a) (v b) c in let h' := lp 0 1 2 in
  let l := pre_ h' (path (turn (e 4 5 6)) [e 4 7 8; e 7 9 10]) in let r := path (turn (pre_ h' (e 4 5 6))) [pre_ h' (e 4 7 8); pre_ h' (e 7 9 10)] in
  under c1D (eq_ty l) (pf l) (pf r) [dom h; cod_ h; tm h; to p; lhs p; rhs p; pf p; rhs k; pf k; rhs q; pf q].
Definition pre2 (f g : map_ (K := name)) (k : eq_ (K := name)) := let f' := lp 0 1 2 in let g' := lp 1 3 4 in let k' := eqvv 3 5 (v 6) (v 7) 8 in
  let l := pre_ f' (pre_ g' k') in let r := path (turn (assoc f' g' (lhs_m k'))) [pre_ (cmp f' g') k'; assoc f' g' (rhs_m k')] in
  under [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 3 5; eqv (ob 3 5) (v 6) (v 7)] (eq_ty l) (pf l) (pf r) [dom f; cod_ f; tm f; cod_ g; tm g; to k; lhs k; rhs k; pf k].
(* z ≡ z′ inside p⁻¹ · z · q *)
Definition mid (p q z z' : eq_ (K := name)) t := let e a b c := eqvv 0 1 (v a) (v b) c in let w i := path (turn (e 2 3 4)) [e 2 5 i; e 5 9 10] in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); eqv (ob 0 1) (v 2) (v 5); eqv (eqv (ob 0 1) (v 2) (v 5)) (v 6) (v 7); ob 0 1; eqv (ob 0 1) (v 5) (v 9)]
    (eqv (ob 0 1) (v 3) (v 9)) (pf (w 6)) (pf (w 7)) [from p; to p; lhs p; rhs p; pf p; rhs z; pf z; pf z'; t; rhs q; pf q].
Definition urt := let sa := cmp hs ga in let sb := cmp hs gb in let p := pre_ hs (ua_ ga) in let q := pre_ hs (ua_ gb) in let as_ := assoc hs hl sa in let bs := assoc hs hl sb in
  let z0 := pre_ hs (pre_ hl gK') in let z1 := path (turn as_) [pre_ hsl gK'; bs] in let z2 := path (turn as_) [gM; bs] in let w z := path (turn p) [z; q] in
  let fin := rebrk [(true, as_); (true, p); (true, gK); (false, q); (false, bs)] (fun g => path (turn (ne g 1)) [path (turn (ne g 0)) [path (ne g 0) [ne g 1; ne g 2; turn (ne g 3); turn (ne g 4)]; ne g 4]; ne g 3]) (fun g => ne g 2) in
  ctr (pre3 hs (ua_ ga) (pre_ hl gK') (ua_ gb)) (ctr (mid p q z0 z1 (pre2 hs hl gK')) (ctr (mid p q z1 z2 (mid as_ bs (pre_ hsl gK') gM (ful_ sl0 gM sa sb))) fin (w z1) (w z2) gK) (w z0) (w z1) gK) (pre_ hs ur_) (w z0) gK.
Theorem nb_ok : (ok_ctx name T (ctx_of nbD) * ok_tm name T (ctx_of nbD) nbt (eq2 (nbl nbe nbk) nbk))%type.
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Theorem full_one : (ok_ctx name T (ctx_of flD) * ok_tm name T (ctx_of flD) ful (eqv (eq_ty (pre_ fph fK)) (pf (pre_ fph fK)) (v 6)))%type.
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Theorem full_ok : ok_ctx name T (ctx_of UD). Proof. apply closed_sound. vmc. Qed.
Theorem full : ok_tm name T (ctx_of UD) (pf ur_) (eqv (ob 1 7) (v 8) (v 9)). Proof. apply ctm_sound. vmc. Qed.
Theorem full_at : ok_tm name T (ctx_of UD) urt (eqv (eq_ty gK) (pf (pre_ hs ur_)) (v 10)). Proof. apply ctm_sound. vmc. Qed.
Print Assumptions nb_ok. Print Assumptions full_one. Print Assumptions full. Print Assumptions full_at.
