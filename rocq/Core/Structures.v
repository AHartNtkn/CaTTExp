(* The first or last structure of a signature, with naturality
   (notes/ad-hoc-primitives.md §2.3; notes/rules-from-wanted-results.md §6.2),
   as rows of a table in the kernel without marks. One family of rows for both
   directions: the signature, the structures and the type of a morphism are
   shared, and the direction is a parameter of the name.

     (form)     U_i : ⋆ for each sort i,   υ : Σ[U]
     (lift)     σ : Σ[A]   ⟹   [σ] : υ → σ (first)   or   [σ] : σ → υ (last), a morphism
     (unit)     [υ] ≡ 1
     (nat)      c over the signature, h : σ → τ   ⟹   nat_c(h) : c[σ] ; T(h) ≡ S(h) ; c[τ]
     (nat-β)    nat_c(1_σ) ≡ the unit cell

   The rule text is spec/kernel-summary.md §6 (from
   notes/reviews/sheet-section-6-draft-check-2026-12-23.md §4 and
   notes/reviews/opaque-unfolding-check-2026-12-23.md P1).
   A signature is an index context `d_ctx E []` whose first q entries are
   parameters (Γ), as in Core/Brep.v. The fragment encoded here: the entries
   after q are
     - carriers X : ⋆,
     - operations d : S → T with one source,
     - cells r : u → v and r : u ≡ v between maps S → T, whose ends u and v
       are each an operation entry, a term over Γ, or a binary composite
       f ; g (Brep's comp) of such ends through an object that is a carrier or
       over Γ,
   where each of S and T is a carrier or an object over Γ. This is the
   grammar of covariant expressions cut down to X | K; nothing else is
   accepted, so covariance is a grammar here, not a property that is checked.
     - first: every target is a carrier, or the index displays a base
       t : E over Γ, `d_ctx E [] (d_sub t d_nil)`, and then targets may also be
       over Γ. With a base the rows read E followed by the entries of
       ! : σ → t (`based`), so structures come with ! and morphisms are over t.
       The base of a cell entry gives an entry of dimension 3, which is not in
       yet, so a based signature with cell entries is refused.
       A base is also accepted when no target is over Γ; that is sound (the
       first structure over t is then 0 → t) but not needed, since t is ⊤ there.
     - last: the one source is a carrier, the linear case with one input.
   (nat) and (nat-β) are for every signature of the fragment, whatever the
   direction and with no universal structure, at maps c : S → T and at cells
   c : u → v or u ≡ v between maps (with ends as for cell entries), with the
   type of a morphism's component there: mv(c[σ] ▹ T(h); h_u, h_v) ≡
   S(h) ◃ c[τ]. h is always a morphism, never a cell between morphisms (F1 of
   notes/kernel-combination-attack.md). The two direction flags of their names
   are one name: the row asks for `first`.

   The type of a morphism follows the program of the sheet: an entry d is moved
   by h_d, a term over Γ by the identity (refl), and a composite f ; g by the
   pasting of the moves of f and g, one coherence for each position from the
   last, each contracting along the move of that factor, then an associativity
   (reviews/section-6-and-last-structures-check-2026-12-23.md §1). The
   whiskerings ▹, ◃ and the move mv are single coherences of Core/Contract.v.
   The clause at other coherences (one coherence per position over their
   arguments) and the clause nat_u(h) are not implemented, so cell entries and
   cells c with an end that is another coherence or a former are refused.

   The unit cell at a cell c : u ⇒ v (for nat-β, and the identity morphism's
   component at a cell entry) is one coherence over x, y, u, v, c when u and v
   are not composites. When one is, the move of that end along the identity is
   a pasting of unit cells, and the unit cell is that coherence moved along
   e_u : K_u ≡ I_u, one coherence over the chain of factors of u, and a
   congruence for mv.

   Every row's result is checked as a type (Typing.v, `given`), so the
   examples also check that the coherences ▹, ◃, mv and the unit cell are
   accepted.

   Cells between cells: an entry G : r → r′ (or ≡) whose ends r, r′ are cell
   entries u → v between maps S → T, with u, v as above. Its component along
   h is mcell3: mv3(G[σ] ▹ T(h); h_u, h_v, h_r, h_r′) ≡ S(h) ◃ G[τ], with the
   whiskerings ▹, ◃ of G and the move mv3 single coherences, and (nat-β)
   compares with unit_cell3, one coherence, when u and v are not composites
   (with composite ends the unit cell is not yet built, and the row's result
   then fails its check).

   Not yet here: cell ends that are other coherences (the clause at
   coherences) or formers (nat_u(h)), cells between cells whose ends are
   not entries, cells of dimension 4 and more,
   multimap entries (several sources, exactly one linear for last), sources
   and targets other than X and K (μΔ′, ∀Δ′, so limits and cotensors; the
   linear N ×_P X), bases of first signatures with cell entries, the grpd_k datum on a
   carrier of a last signature, opaque definitions and other formers inside a
   signature, (unit) with f ≠ 1 and at the lift cells, structures in
   multimaps and (shape), operations with no source, stability under
   substitution in Γ, and the derived results (nat_d(h) ≡ h_d, composites,
   uniqueness).

   (nat-β) compares with the unit cell: at an operation the coherence
   f ; 1 ≡ 1 ; f (or a half of it, or refl), at a cell the component at c of
   the identity morphism (unit_cell_at, below). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep.
Import ListNotations.

Inductive st_kind :=
| s_form       (* U_i, at a sort i *)
| s_gen        (* υ_d, the universal structure at an operation d *)
| s_lift       (* [σ]_i, the map of the lift at a sort i *)
| s_lift_cell  (* [σ]_d, the cell of the lift at an operation d *)
| s_unit       (* [υ]_i ≡ 1 *)
| s_nat        (* nat_c(h) *)
| s_nat_beta.  (* nat_c(1_σ) ≡ the coherence cell *)

(* s_first: true for the first structure, false for the last *)
Record st_name := mk_st { s_kind : st_kind; s_first : bool; s_q : nat; s_i : nat }.

Definition st_kind_number k :=
  match k with s_form => 0 | s_gen => 1 | s_lift => 2 | s_lift_cell => 3 | s_unit => 4 | s_nat => 5 | s_nat_beta => 6 end.
Definition st_eqb a b :=
  Nat.eqb (st_kind_number (s_kind a)) (st_kind_number (s_kind b)) &&
  (Bool.eqb (s_first a) (s_first b) && (Nat.eqb (s_q a) (s_q b) && Nat.eqb (s_i a) (s_i b))).
Lemma st_eqb_sound a b : st_eqb a b = true -> a = b.
Proof.
  destruct a as [k f q i], b as [l g r j]; unfold st_eqb; cbn [s_kind s_first s_q s_i].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (same & e & -> & ->). apply Bool.eqb_prop in e. subst g.
  destruct k, l; try discriminate; reflexivity.
Qed.

Section Structures.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).

(* A source or target of an operation: a sort, or an object over the parameters *)
Inductive part := p_sort (k : nat) | p_const.
Definition classify q (E : Ctx K) (t : Tm K) : option part :=
  match t with
  | var j => if sort_at q E j then Some (p_sort j) else if Nat.ltb j q then Some p_const else None
  | _ => if uses_from q t then None else Some p_const
  end.

(* An end of a cell entry: an operation entry, a term over Γ, or a binary composite of these.
   Its type is the cell's S → T by the premise that E is a context. *)
(* A binary composite f ; g, as Core/Brep.v writes it: comp a b f c g *)
Definition no_formers (k l : K) := false.
Definition is_comp_shape (D : Ctx K) (A : Ty K) : bool :=
  eqb_ctx K no_formers D (composition_context 0) &&
  eqb_ty K no_formers A (arr (disk_ty 0) (var 0) (var 3)).
Fixpoint simple_end q (E : Ctx K) (u : Tm K) : bool :=
  match u with
  | var d => Nat.ltb d q || (Nat.leb q d && match lookup E d with Some (arr star _ _) => true | _ => false end)
  | coh D A (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty a) b) f) c) g) =>
      negb (uses_from q u) ||
      (is_comp_shape D A && (simple_end q E f && simple_end q E g) &&
       match classify q E b with Some _ => true | None => false end)
  | _ => negb (uses_from q u)
  end.
(* The shape of an entry: a carrier, an operation S → T, or a cell u → v (dir = true) or
   u ≡ v (dir = false) between maps S → T *)
(* sh_cell3 d1 d2 Sr Tg u v r r′: a cell r → r′ (d2) between two cell entries
   r, r′ : u → v (d1) between maps S → T *)
Inductive shape := sh_sort | sh_op (Sr Tg : Tm K) | sh_cell (dir : bool) (Sr Tg u v : Tm K)
  | sh_cell3 (d1 d2 : bool) (Sr Tg u v r r' : Tm K).
(* A cell entry of E, as an end of a cell between cells *)
Definition cell_var q (E : Ctx K) (t : Tm K) : bool :=
  match t with
  | var d => Nat.leb q d && match lookup E d with Some (arr (arr star _ _) _ _) | Some (eqv (arr star _ _) _ _) => true | _ => false end
  | _ => false
  end.
Definition cell_shape q (E : Ctx K) (d2 : bool) (B : Ty K) (a b : Tm K) : option shape :=
  match B with
  | arr star Sr Tg => if simple_end q E a && simple_end q E b then Some (sh_cell d2 Sr Tg a b) else None
  | arr (arr star Sr Tg) u v =>
      if simple_end q E u && simple_end q E v && cell_var q E a && cell_var q E b then Some (sh_cell3 true d2 Sr Tg u v a b) else None
  | eqv (arr star Sr Tg) u v =>
      if simple_end q E u && simple_end q E v && cell_var q E a && cell_var q E b then Some (sh_cell3 false d2 Sr Tg u v a b) else None
  | _ => None
  end.
Definition shape_of q (E : Ctx K) (A : Ty K) : option shape :=
  match A with
  | star => Some sh_sort
  | arr star Sr Tg => Some (sh_op Sr Tg)
  | arr B a b => cell_shape q E true B a b
  | eqv B a b => cell_shape q E false B a b
  | _ => None
  end.
Definition ends_ok (first : bool) q (E : Ctx K) (Sr Tg : Tm K) : bool :=
  match classify q E Sr, classify q E Tg with
  | Some cs, Some ct => match (if first then ct else cs) with p_sort _ => true | p_const => false end
  | _, _ => false
  end.
Definition entry_ok (first : bool) q (E : Ctx K) (A : Ty K) : bool :=
  match shape_of q E A with
  | Some sh_sort => true
  | Some (sh_op Sr Tg) | Some (sh_cell _ Sr Tg _ _) | Some (sh_cell3 _ _ Sr Tg _ _ _ _) => ends_ok first q E Sr Tg
  | None => false
  end.
Definition signature (first : bool) q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => entry_ok first q E A | None => false end)
                                (seq q (len E - q)).
(* (nat) is for every signature of the fragment *)
Definition covariant_ends q (E : Ctx K) (Sr Tg : Tm K) : bool :=
  match classify q E Sr, classify q E Tg with Some _, Some _ => true | _, _ => false end.
Definition covariant_entry q (E : Ctx K) (A : Ty K) : bool :=
  match shape_of q E A with
  | Some sh_sort => true
  | Some (sh_op Sr Tg) | Some (sh_cell _ Sr Tg _ _) | Some (sh_cell3 _ _ Sr Tg _ _ _ _) => covariant_ends q E Sr Tg
  | None => false
  end.
Definition any_signature q (E : Ctx K) :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => covariant_entry q E A | None => false end)
                                (seq q (len E - q)).

Definition sort_entry q (E : Ctx K) i := Nat.leb q i && match lookup E i with Some star => true | _ => false end.
Definition op_entry q (E : Ctx K) d :=
  Nat.leb q d && match lookup E d with Some star | None => false | Some _ => true end.

(* The universal structure, over the parameters *)
Definition sig_ix (E : Ctx K) : Data K := d_ctx E [] d_nil.
(* A head at the signature given by the index ix: d_ctx E [] d_nil, or a first
   signature with its base, d_ctx E [] (d_sub t d_nil) *)
Definition at_head k first q i (ix : Data K) (s : Sub K) : Tm K := former (st (mk_st k first q i)) ix s.
Definition gen_term first q (ix : Data K) (E : Ctx K) j : Tm K :=
  match lookup E j with
  | Some star => at_head s_form first q j ix (ids q)
  | _ => at_head s_gen first q j ix (ids q)
  end.
Definition gen_sub first q (ix : Data K) (E : Ctx K) : Sub K :=
  fold_left (fun s j => sub_extend s (gen_term first q ix E j)) (seq q (len E - q)) (ids q).

(* The cell of a morphism at an operation f : Sr → Tg (source side) and g (target side):
     f ; T(h)  ≡  S(h) ; g
   src and tgt read the signature at the two structures, and hmap k is the map at the sort k. *)
Definition pre (Sa Sb : Tm K) (hS : option (Tm K)) (Tb g : Tm K) : Tm K :=
  match hS with Some h => comp Sa Sb h Tb g | None => g end.
Definition post (Sa Ta f Tb : Tm K) (hT : option (Tm K)) : Tm K :=
  match hT with Some h => comp Sa Ta f Tb h | None => f end.
Definition hat q E (hmap : nat -> Tm K) (t : Tm K) : option (Tm K) :=
  match classify q E t with Some (p_sort k) => Some (hmap k) | _ => None end.
Definition mcell q E (Sr Tg : Tm K) (src tgt : Sub K) (hmap : nat -> Tm K) (f g : Tm K) : Ty K :=
  let Sa := subst_tm Sr src in let Ta := subst_tm Tg src in
  let Sb := subst_tm Sr tgt in let Tb := subst_tm Tg tgt in
  eqv (arr star Sa Tb) (post Sa Ta f Tb (hat q E hmap Tg)) (pre Sa Sb (hat q E hmap Sr) Tb g).

(* The cell of a morphism at a cell entry r : u → v (or u ≡ v) between maps S → T:
     mv(r[σ] ▹ T(h); h_u, h_v)  ≡  S(h) ◃ r[τ]
   with the whiskerings and the move mv as coherences (Core/Contract.v). *)
Definition rel (dir : bool) (B : Ty K) (a b : Tm K) : Ty K := if dir then arr B a b else eqv B a b.
Definition obs2 (x y : nat) : Ty K := arr star (var x) (var y).
Definition cx (As : list (Ty K)) : Ctx K := fold_left extend As empty.
Definition sb (ts : list (Tm K)) : Sub K := fold_left sub_extend ts sub_empty.
(* x y : ⋆, f g : x → y, al : f ⇒ g, z : ⋆, h : y → z  ⊢  f ; h ⇒ g ; h *)
Definition whiskR dir a b f g al c h : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; rel dir (obs2 0 1) (var 2) (var 3); star; obs2 1 5])
    (rel dir (obs2 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 6)) (comp (var 0) (var 1) (var 3) (var 5) (var 6)))
    (sb [a; b; f; g; al; c; h]).
(* w x : ⋆, h : w → x, y : ⋆, f g : x → y, al : f ⇒ g  ⊢  h ; f ⇒ h ; g *)
Definition whiskL dir w x h y f g al : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; obs2 1 3; rel dir (obs2 1 3) (var 4) (var 5)])
    (rel dir (obs2 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5)))
    (sb [w; x; h; y; f; g; al]).
(* x y : ⋆, a a' : x → y, ka : a ≡ a', b b' : x → y, kb : b ≡ b', m : a ⇒ b  ⊢  a' ⇒ b' *)
Definition mv dir x y a a' ka b b' kb m : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; eqv (obs2 0 1) (var 2) (var 3); obs2 0 1; obs2 0 1;
                 eqv (obs2 0 1) (var 5) (var 6); rel dir (obs2 0 1) (var 2) (var 5)])
    (rel dir (obs2 0 1) (var 3) (var 6)) (sb [x; y; a; a'; ka; b; b'; kb; m]).
Definition mcell2 dir (Sa Sb Ta Tb : Tm K) (hS hT : option (Tm K)) (ua va ub vb ku kv rs rt : Tm K) : Ty K :=
  let L := match hT with Some h => whiskR dir Sa Ta ua va rs Tb h | None => rs end in
  let M := mv dir Sa Tb (post Sa Ta ua Tb hT) (pre Sa Sb hS Tb ub) ku (post Sa Ta va Tb hT) (pre Sa Sb hS Tb vb) kv L in
  let R := match hS with Some h => whiskL dir Sa Sb h Tb ub vb rt | None => rt end in
  eqv (rel dir (arr star Sa Tb) (pre Sa Sb hS Tb ub) (pre Sa Sb hS Tb vb)) M R.
(* At a cell G : al → al′ (d2) between al al′ : f → g (d1): the whiskerings of G, and the
   move of G along ka, kb and the moves km : mv(m; ka, kb) ≡ n, km′ of its ends *)
Definition rel2 d1 d2 (x y : nat) (f g al al' : Tm K) : Ty K := rel d2 (rel d1 (obs2 x y) f g) al al'.
(* x y : ⋆, f g : x → y, al al' : f ⇒ g, G : al ⇛ al', z : ⋆, h : y → z  ⊢  al ▹ h ⇛ al' ▹ h *)
Definition whiskR3 d1 d2 a b f g al al' G c h : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; rel d1 (obs2 0 1) (var 2) (var 3); rel d1 (obs2 0 1) (var 2) (var 3);
                 rel2 d1 d2 0 1 (var 2) (var 3) (var 4) (var 5); star; obs2 1 7])
    (rel2 d1 d2 0 7 (comp (var 0) (var 1) (var 2) (var 7) (var 8)) (comp (var 0) (var 1) (var 3) (var 7) (var 8))
       (whiskR d1 (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8)) (whiskR d1 (var 0) (var 1) (var 2) (var 3) (var 5) (var 7) (var 8)))
    (sb [a; b; f; g; al; al'; G; c; h]).
(* w x : ⋆, h : w → x, y : ⋆, f g : x → y, al al' : f ⇒ g, G : al ⇛ al'  ⊢  h ◃ al ⇛ h ◃ al' *)
Definition whiskL3 d1 d2 w x h y f g al al' G : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; obs2 1 3; rel d1 (obs2 1 3) (var 4) (var 5); rel d1 (obs2 1 3) (var 4) (var 5);
                 rel2 d1 d2 1 3 (var 4) (var 5) (var 6) (var 7)])
    (rel2 d1 d2 0 3 (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5))
       (whiskL d1 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) (whiskL d1 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 7)))
    (sb [w; x; h; y; f; g; al; al'; G]).
(* x y, a a' ka, b b' kb, m n km : mv(m; ka, kb) ≡ n, m' n' km', G : m ⇛ m'  ⊢  n ⇛ n' *)
Definition mv3 d1 d2 x y a a' ka b b' kb m n km m' n' km' G : Tm K :=
  let mvv (k : nat) := mv d1 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var k) in
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; eqv (obs2 0 1) (var 2) (var 3); obs2 0 1; obs2 0 1;
                 eqv (obs2 0 1) (var 5) (var 6);
                 rel d1 (obs2 0 1) (var 2) (var 5); rel d1 (obs2 0 1) (var 3) (var 6); eqv (rel d1 (obs2 0 1) (var 3) (var 6)) (mvv 8) (var 9);
                 rel d1 (obs2 0 1) (var 2) (var 5); rel d1 (obs2 0 1) (var 3) (var 6); eqv (rel d1 (obs2 0 1) (var 3) (var 6)) (mvv 11) (var 12);
                 rel2 d1 d2 0 1 (var 2) (var 5) (var 8) (var 11)])
    (rel2 d1 d2 0 1 (var 3) (var 6) (var 9) (var 12)) (sb [x; y; a; a'; ka; b; b'; kb; m; n; km; m'; n'; km'; G]).
(* The component at G : r ⇛ r′ between cell entries, from the components kr, kr′ at r, r′:
     mv(G[σ] ▹ T(h); h_u, h_v, kr, kr′)  ≡  S(h) ◃ G[τ] *)
Definition mcell3 d1 d2 (Sa Sb Ta Tb : Tm K) (hS hT : option (Tm K)) (ua va ub vb ku kv rs rs' Gs rt rt' Gt kr kr' : Tm K) : Ty K :=
  let L r := match hT with Some h => whiskR d1 Sa Ta ua va r Tb h | None => r end in
  let R r := match hS with Some h => whiskL d1 Sa Sb h Tb ub vb r | None => r end in
  let L3 := match hT with Some h => whiskR3 d1 d2 Sa Ta ua va rs rs' Gs Tb h | None => Gs end in
  let R3 := match hS with Some h => whiskL3 d1 d2 Sa Sb h Tb ub vb rt rt' Gt | None => Gt end in
  let pu := post Sa Ta ua Tb hT in let qu := pre Sa Sb hS Tb ub in
  let pv := post Sa Ta va Tb hT in let qv := pre Sa Sb hS Tb vb in
  eqv (rel d2 (rel d1 (arr star Sa Tb) qu qv) (R rt) (R rt'))
    (mv3 d1 d2 Sa Tb pu qu ku pv qv kv (L rs) (R rt) kr (L rs') (R rt') kr' L3) R3.
Definition ent (hent : nat -> Tm K) (t : Tm K) : Tm K := match t with var d => hent d | _ => t end.
(* The pasting at a composite f ; g, one coherence for each position, from the last
   (reviews/section-6-and-last-structures-check-2026-12-23.md §1). The σ side is
   Sa → Ma → Ta, the τ side Sb → Mb → Tb; kf : f ; M(h) ≡ S(h) ; f', kg : g ; T(h) ≡ M(h) ; g'. *)
Definition ceqv (x y : nat) (a b : Tm K) : Ty K := eqv (obs2 x y) a b.
Definition c3 (x y : Tm K) (a b c d k1 k2 k3 : Tm K) : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; obs2 0 1; obs2 0 1;
                 ceqv 0 1 (var 2) (var 3); ceqv 0 1 (var 3) (var 4); ceqv 0 1 (var 4) (var 5)])
    (ceqv 0 1 (var 2) (var 5)) (sb [x; y; a; b; c; d; k1; k2; k3]).
Definition cm := @comp K.
(* The contexts below are pasting contexts once κ and q are contracted. *)
(* position g: (f ; g) ; T(h) ≡ f ; (M(h) ; g') *)
Definition step_g Sa Ma Ta Tb (hT : option (Tm K)) fa ga (qg kg : Tm K) : Tm K :=
  match hT with
  | Some h => coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; star; obs2 3 5; obs2 1 5;
                             ceqv 1 5 (cm (var 1) (var 3) (var 4) (var 5) (var 6)) (var 7)])
                (ceqv 0 5 (cm (var 0) (var 3) (cm (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6))
                          (cm (var 0) (var 1) (var 2) (var 5) (var 7)))
                (sb [Sa; Ma; fa; Ta; ga; Tb; h; qg; kg])
  | None => coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; obs2 1 3; ceqv 1 3 (var 4) (var 5)])
                (ceqv 0 3 (cm (var 0) (var 1) (var 2) (var 3) (var 4)) (cm (var 0) (var 1) (var 2) (var 3) (var 5)))
                (sb [Sa; Ma; fa; Ta; ga; qg; kg])
  end.
(* position f: f ; (M(h) ; g') ≡ (S(h) ; f') ; g' *)
Definition step_f Sa Ma Mb Tb (hM : option (Tm K)) fa gb (qf kf : Tm K) : Tm K :=
  match hM with
  | Some h => coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; star; obs2 3 5; obs2 0 3;
                             ceqv 0 3 (cm (var 0) (var 1) (var 2) (var 3) (var 4)) (var 7)])
                (ceqv 0 5 (cm (var 0) (var 1) (var 2) (var 5) (cm (var 1) (var 3) (var 4) (var 5) (var 6)))
                          (cm (var 0) (var 3) (var 7) (var 5) (var 6)))
                (sb [Sa; Ma; fa; Mb; h; Tb; gb; qf; kf])
  | None => coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; obs2 0 1; ceqv 0 1 (var 2) (var 5)])
                (ceqv 0 3 (cm (var 0) (var 1) (var 2) (var 3) (var 4)) (cm (var 0) (var 1) (var 5) (var 3) (var 4)))
                (sb [Sa; Ma; fa; Tb; gb; qf; kf])
  end.
(* (S(h) ; f') ; g' ≡ S(h) ; (f' ; g') *)
Definition step_a Sa Sb Mb Tb (hS : option (Tm K)) fb gb : Tm K :=
  match hS with
  | Some h => coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; star; obs2 3 5])
                (ceqv 0 5 (cm (var 0) (var 3) (cm (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 6))
                          (cm (var 0) (var 1) (var 2) (var 5) (cm (var 1) (var 3) (var 4) (var 5) (var 6))))
                (sb [Sa; Sb; h; Mb; fb; Tb; gb])
  | None => refl_ cell (arr star Sa Tb) (cm Sa Mb fb Tb gb)
  end.
Definition paste Sa Sb Ma Mb Ta Tb (hS hM hT : option (Tm K)) fa ga fb gb (kf kg : Tm K) : Tm K :=
  let qg := pre Ma Mb hM Tb gb in let qf := pre Sa Sb hS Mb fb in
  c3 Sa Tb (post Sa Ta (cm Sa Ma fa Ta ga) Tb hT) (cm Sa Ma fa Tb qg) (cm Sa Mb qf Tb gb) (pre Sa Sb hS Tb (cm Sb Mb fb Tb gb))
    (step_g Sa Ma Ta Tb hT fa ga qg kg) (step_f Sa Ma Mb Tb hM fa gb qf kf) (step_a Sa Sb Mb Tb hS fb gb).
(* The move h_u of an end u : Sr → Tg along a morphism: the component at an entry, the identity
   over Γ, the pasting at a composite. *)
Fixpoint move q E (hmap hent : nat -> Tm K) (src tgt : Sub K) (Sr Tg u : Tm K) : Tm K :=
  if negb (uses_from q u) then refl_ cell (arr star (subst_tm Sr src) (subst_tm Tg src)) (subst_tm u src) else
  match u with
  | var d => hent d
  | coh D A (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty a) b) f) c) g) =>
      if negb (is_comp_shape D A) then refl_ cell (arr star (subst_tm Sr src) (subst_tm Tg src)) (subst_tm u src) else
      paste (subst_tm a src) (subst_tm a tgt) (subst_tm b src) (subst_tm b tgt) (subst_tm c src) (subst_tm c tgt)
        (hat q E hmap a) (hat q E hmap b) (hat q E hmap c)
        (subst_tm f src) (subst_tm g src) (subst_tm f tgt) (subst_tm g tgt)
        (move q E hmap hent src tgt a b f) (move q E hmap hent src tgt b c g)
  | _ => refl_ cell (arr star (subst_tm Sr src) (subst_tm Tg src)) (subst_tm u src)
  end.
(* The type of a morphism's component at an entry of shape A, between rs at src and rt at tgt *)
Definition mtype q E (A : Ty K) (src tgt : Sub K) (hmap hent : nat -> Tm K) (rs rt : Tm K) : Ty K :=
  match shape_of q E A with
  | Some (sh_op Sr Tg) => mcell q E Sr Tg src tgt hmap rs rt
  | Some (sh_cell dir Sr Tg u v) =>
      let Sa := subst_tm Sr src in let Ta := subst_tm Tg src in
      let Sb := subst_tm Sr tgt in let Tb := subst_tm Tg tgt in
      mcell2 dir Sa Sb Ta Tb (hat q E hmap Sr) (hat q E hmap Tg) (subst_tm u src) (subst_tm v src)
        (subst_tm u tgt) (subst_tm v tgt) (move q E hmap hent src tgt Sr Tg u) (move q E hmap hent src tgt Sr Tg v) rs rt
  | Some (sh_cell3 d1 d2 Sr Tg u v r r') =>
      let Sa := subst_tm Sr src in let Ta := subst_tm Tg src in
      let Sb := subst_tm Sr tgt in let Tb := subst_tm Tg tgt in
      mcell3 d1 d2 Sa Sb Ta Tb (hat q E hmap Sr) (hat q E hmap Tg) (subst_tm u src) (subst_tm v src)
        (subst_tm u tgt) (subst_tm v tgt) (move q E hmap hent src tgt Sr Tg u) (move q E hmap hent src tgt Sr Tg v)
        (subst_tm r src) (subst_tm r' src) rs (subst_tm r tgt) (subst_tm r' tgt) rt (ent hent r) (ent hent r')
  | _ => arr star rs rt
  end.

(* The context of (nat): the parameters, a structure σ, a structure τ, and a
   morphism h : σ → τ. With n := len E and m := n − q, σ's entry j is at level
   j, τ's at n + (j − q), and h's at n + m + (j − q). *)
Definition tau_sub q (E : Ctx K) : Sub K := extend_sub (ids q) (len E) (len E - q).
Definition h_at q (E : Ctx K) j : Tm K := var (len E + (len E - q) + (j - q)).
Definition mor_entry q (E : Ctx K) j : Ty K :=
  match lookup E j with
  | Some A => mtype q E A (ids (len E)) (tau_sub q E) (h_at q E) (h_at q E) (var j) (var (len E + (j - q)))
  | None => arr star (var j) (var (len E + (j - q)))
  end.
Definition nat_ctx q (E : Ctx K) : Ctx K :=
  fold_left (fun G j => extend G (mor_entry q E j)) (seq q (len E - q)) (instantiate E q (ids q) E).

(* The identity morphism at the structure in E's own entries: τ := σ, h_k := 1, and at an
   operation the coherence cell f ; 1 ≡ 1 ; f (or its halves at a constant end) *)
Definition one (a : Tm K) : Tm K := unit_ star a.
Definition xyf : Ctx K := extend (extend (extend empty star) star) (obs2 0 1).
Definition cohs_at (A : Ty K) (a b f : Tm K) : Tm K :=
  coh_ cell xyf A (sub_extend (sub_extend (sub_extend sub_empty a) b) f).
Definition id_cell (Sa Ta f : Tm K) (sS sT : bool) : Tm K :=
  match sS, sT with
  | true, true => cohs_at (eqv (obs2 0 1) (comp (var 0) (var 1) (var 2) (var 1) (one (var 1)))
                                          (comp (var 0) (var 0) (one (var 0)) (var 1) (var 2))) Sa Ta f
  | false, true => cohs_at (eqv (obs2 0 1) (comp (var 0) (var 1) (var 2) (var 1) (one (var 1))) (var 2)) Sa Ta f
  | true, false => cohs_at (eqv (obs2 0 1) (var 2) (comp (var 0) (var 0) (one (var 0)) (var 1) (var 2))) Sa Ta f
  | false, false => refl_ cell (arr star Sa Ta) f
  end.
Definition is_sort q E t := match classify q E t with Some (p_sort _) => true | _ => false end.
(* The unit cell at a cell c : u ⇒ v between maps Sa → Ta, one coherence over x, y, u, v, c.
   It has the type of the identity morphism's component at c when neither end is a
   composite; otherwise see unit_cell_at. *)
Definition unit_cell2 dir (sS sT : bool) (Sa Ta u v c : Tm K) : Tm K :=
  let one_if (b : bool) (k : nat) : option (Tm K) := if b then Some (one (var k)) else None in
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; rel dir (obs2 0 1) (var 2) (var 3)])
    (mcell2 dir (var 0) (var 0) (var 1) (var 1) (one_if sS 0) (one_if sT 1) (var 2) (var 3) (var 2) (var 3)
       (id_cell (var 0) (var 1) (var 2) sS sT) (id_cell (var 0) (var 1) (var 3) sS sT) (var 4) (var 4))
    (sb [Sa; Ta; u; v; c]).
(* At a cell whose ends are composites, the move of an end along the identity is the
   pasting of unit cells, not the unit cell of the end. The unit cell there is unit_cell2
   moved along e_u : K_u ≡ I_u and e_v, each one coherence over the chain of the end's
   factors (a pasting context), and along a congruence for mv. *)
Definition objl (i : nat) : nat := match i with 0 => 0 | S j => S (j + j) end.
Definition mapl (i : nat) : nat := i + i.
Definition one_if q E (t : Tm K) (o : Tm K) : option (Tm K) := if is_sort q E t then Some (one o) else None.
(* The end u : Sr → Tg as a template over its chain x0, x1, f1, x2, f2, …, with the move
   along the identity over that chain; also the factors and their targets *)
Fixpoint abs q E (u Sr Tg : Tm K) (k : nat) : Tm K * Tm K * nat * list (Tm K) * list (Tm K) :=
  let x := var (objl k) in let y := var (objl (S k)) in let f := var (mapl (S k)) in
  let leaf := (f, if negb (uses_from q u) then refl_ cell (arr star x y) f
                  else id_cell x y f (is_sort q E Sr) (is_sort q E Tg), S k, [u], [Tg]) in
  if negb (uses_from q u) then leaf else
  match u with
  | coh D A (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty a) b) fu) c) gu) =>
      if negb (is_comp_shape D A) then leaf else
      let '(tf, kf, k1, lf, ofs) := abs q E fu a b k in
      let '(tg, kg, k2, lg, ogs) := abs q E gu b c k1 in
      let x := var (objl k) in let m := var (objl k1) in let y := var (objl k2) in
      (cm x m tf y tg, paste x x m m y y (one_if q E a x) (one_if q E b m) (one_if q E c y) tf tg tf tg kf kg,
       k2, lf ++ lg, ofs ++ ogs)
  | _ => leaf
  end.
Fixpoint chain_ctx (n : nat) : list (Ty K) :=
  match n with 0 => [star] | S m => chain_ctx m ++ [star; obs2 (objl m) (objl (S m))] end.
Fixpoint interleave (os ls : list (Tm K)) : list (Tm K) :=
  match os, ls with o :: os, l :: ls => o :: l :: interleave os ls | _, _ => [] end.
Definition is_composite q (u : Tm K) : bool :=
  match u with
  | coh D A (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty _) _) _) _) _) =>
      uses_from q u && is_comp_shape D A
  | _ => false
  end.
(* e_u : K_u ≡ I_u at an end u : Sr → Tg, along the identity *)
Definition end_fix q E (Sr Tg u : Tm K) : Tm K :=
  let sS := is_sort q E Sr in let sT := is_sort q E Tg in
  let '(t, Kg, n, ls, os) := abs q E u Sr Tg 0 in
  let x := var 0 in let y := var (objl n) in
  let hS := one_if q E Sr x in let hT := one_if q E Tg y in
  if is_composite q u then
    coh_ cell (cx (chain_ctx n))
      (eqv (eqv (arr star x y) (post x y t y hT) (pre x x hS y t)) Kg (id_cell x y t sS sT))
      (sb (Sr :: interleave os ls))
  else refl_ cell (eqv (arr star Sr Tg) (post Sr Tg u Tg (one_if q E Tg Tg)) (pre Sr Sr (one_if q E Sr Sr) Tg u))
         (id_cell Sr Tg u sS sT).
(* mv(m; ka, kb) ≡ mv(m; ka2, kb2) from e1 : ka ≡ ka2, e2 : kb ≡ kb2 *)
Definition congr_mv dir x y a a' ka ka2 e1 b b' kb kb2 e2 m : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; ceqv 0 1 (var 2) (var 3); ceqv 0 1 (var 2) (var 3);
                 eqv (ceqv 0 1 (var 2) (var 3)) (var 4) (var 5);
                 obs2 0 1; obs2 0 1; ceqv 0 1 (var 7) (var 8); ceqv 0 1 (var 7) (var 8);
                 eqv (ceqv 0 1 (var 7) (var 8)) (var 9) (var 10); rel dir (obs2 0 1) (var 2) (var 7)])
    (eqv (rel dir (obs2 0 1) (var 3) (var 8))
       (mv dir (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8) (var 9) (var 12))
       (mv dir (var 0) (var 1) (var 2) (var 3) (var 5) (var 7) (var 8) (var 10) (var 12)))
    (sb [x; y; a; a'; ka; ka2; e1; b; b'; kb; kb2; e2; m]).
(* the composite of two cells of type ≡ between parallel cells m1, m2, m3 : u ⇒ v *)
Definition comp2eq dir x y u v m1 m2 m3 k1 k2 : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; rel dir (obs2 0 1) (var 2) (var 3); rel dir (obs2 0 1) (var 2) (var 3);
                 rel dir (obs2 0 1) (var 2) (var 3); eqv (rel dir (obs2 0 1) (var 2) (var 3)) (var 4) (var 5);
                 eqv (rel dir (obs2 0 1) (var 2) (var 3)) (var 5) (var 6)])
    (eqv (rel dir (obs2 0 1) (var 2) (var 3)) (var 4) (var 6)) (sb [x; y; u; v; m1; m2; m3; k1; k2]).
Definition op_id q (E : Ctx K) d : Tm K :=
  match lookup E d with
  | Some (arr star Sr Tg) => id_cell Sr Tg (var d) (is_sort q E Sr) (is_sort q E Tg)
  | _ => one (var d)
  end.
Definition unit_cell_at q E dir (Sr Tg u v c : Tm K) : Tm K :=
  let sS := is_sort q E Sr in let sT := is_sort q E Tg in
  if is_composite q u || is_composite q v then
    let hS := one_if q E Sr Sr in let hT := one_if q E Tg Tg in
    let pu := post Sr Tg u Tg hT in let pv := post Sr Tg v Tg hT in
    let qu := pre Sr Sr hS Tg u in let qv := pre Sr Sr hS Tg v in
    let L := match hT with Some h => whiskR dir Sr Tg u v c Tg h | None => c end in
    let R := match hS with Some h => whiskL dir Sr Sr h Tg u v c | None => c end in
    let Ku := move q E (fun k => one (var k)) (op_id q E) (ids (len E)) (ids (len E)) Sr Tg u in
    let Kv := move q E (fun k => one (var k)) (op_id q E) (ids (len E)) (ids (len E)) Sr Tg v in
    let Iu := id_cell Sr Tg u sS sT in let Iv := id_cell Sr Tg v sS sT in
    comp2eq dir Sr Tg qu qv (mv dir Sr Tg pu qu Ku pv qv Kv L) (mv dir Sr Tg pu qu Iu pv qv Iv L) R
      (congr_mv dir Sr Tg pu qu Ku Iu (end_fix q E Sr Tg u) pv qv Kv Iv (end_fix q E Sr Tg v) L)
      (unit_cell2 dir sS sT Sr Tg u v c)
  else unit_cell2 dir sS sT Sr Tg u v c.
(* The unit cell at G : r ⇛ r′ between cell entries with ends that are not composites,
   one coherence over x, y, u, v, r, r′, G *)
Definition unit_cell3 d1 d2 (sS sT : bool) (Sa Ta u v r r' c : Tm K) : Tm K :=
  let one_b (b : bool) (k : nat) : option (Tm K) := if b then Some (one (var k)) else None in
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; rel d1 (obs2 0 1) (var 2) (var 3); rel d1 (obs2 0 1) (var 2) (var 3);
                 rel2 d1 d2 0 1 (var 2) (var 3) (var 4) (var 5)])
    (mcell3 d1 d2 (var 0) (var 0) (var 1) (var 1) (one_b sS 0) (one_b sT 1) (var 2) (var 3) (var 2) (var 3)
       (id_cell (var 0) (var 1) (var 2) sS sT) (id_cell (var 0) (var 1) (var 3) sS sT)
       (var 4) (var 5) (var 6) (var 4) (var 5) (var 6)
       (unit_cell2 d1 sS sT (var 0) (var 1) (var 2) (var 3) (var 4)) (unit_cell2 d1 sS sT (var 0) (var 1) (var 2) (var 3) (var 5)))
    (sb [Sa; Ta; u; v; r; r'; c]).
Definition unit_at q (E : Ctx K) (A : Ty K) (c : Tm K) : Tm K :=
  match shape_of q E A with
  | Some (sh_op Sr Tg) => id_cell Sr Tg c (is_sort q E Sr) (is_sort q E Tg)
  | Some (sh_cell dir Sr Tg u v) => unit_cell_at q E dir Sr Tg u v c
  | Some (sh_cell3 d1 d2 Sr Tg u v r r') => unit_cell3 d1 d2 (is_sort q E Sr) (is_sort q E Tg) Sr Tg u v r r' c
  | _ => one c
  end.
Definition id_entry q (E : Ctx K) j : Tm K :=
  match lookup E j with Some A => unit_at q E A (var j) | None => one (var j) end.
Definition id_args q (E : Ctx K) : Sub K :=
  fold_left (fun s j => sub_extend s (id_entry q E j)) (seq q (len E - q))
    (fold_left (fun s j => sub_extend s (var j)) (seq q (len E - q)) (ids (len E))).

Definition nat_ix (E : Ctx K) Sr Tg c : Data K := d_ctx E [] (d_tm Sr (d_tm Tg (d_tm c d_nil))).

Definition mk_row ps ar res : row K := {| premises := ps; arity := ar; result := res |}.

(* A first signature with its base t : E over Γ (spec/kernel-summary.md §6). A
   structure comes with a morphism ! : σ → t, and morphisms are over t; the
   entries of ! count as entries. So the signature that the rows read is E
   followed by the entries of ! : E → t: for a carrier X its map !_X : X → t_X,
   and for an operation or cell e its cell, as for the type of a morphism. Its
   targets may then be over Γ. *)
Definition bang q (E : Ctx K) k : Tm K := var (len E + (k - q)).
Definition bang_entry q (E : Ctx K) (t : Sub K) j : Ty K :=
  match lookup E j with
  | Some A => mtype q E A (ids (len E)) t (bang q E) (bang q E) (var j) (sub_lookup t j)
  | None => star
  end.
Definition based q (E : Ctx K) (t : Sub K) : Ctx K :=
  fold_left (fun G j => extend G (bang_entry q E t j)) (seq q (len E - q)) E.
Definition base_ok q (E : Ctx K) (t : Sub K) : bool :=
  Nat.eqb (sub_len t) (len E) &&
  (forallb (fun j => match sub_lookup t j with var k => Nat.eqb j k | _ => false end) (seq 0 q) &&
   forallb (fun j => negb (uses_from q (sub_lookup t j))) (seq q (len E - q))).
(* The signature that the rows of a first or last structure read, if the index is one *)
Definition structure_sig first q (ix : Data K) : option (Ctx K) :=
  match ix with
  | d_ctx E [] d_nil => if signature first q E then Some E else None
  | d_ctx E [] (d_sub t d_nil) =>
      if first && (base_ok q E t && any_signature q (based q E t)) then Some (based q E t) else None
  | _ => None
  end.

Definition st_rows (b : st_name) (ix : Data K) : option (row K) :=
  let first := s_first b in let q := s_q b in let i := s_i b in
  match s_kind b, ix with
  | s_form, _ =>
      match structure_sig first q ix with
      | Some E => if sort_entry q E i then Some (mk_row [is_ctx E] (Brep.take q E) star) else None
      | None => None
      end
  | s_gen, _ =>
      match structure_sig first q ix with
      | Some E =>
          match lookup E i with
          | Some A => if op_entry q E i then
                        Some (mk_row [is_ctx E] (Brep.take q E) (subst_ty A (gen_sub first q ix E))) else None
          | None => None
          end
      | None => None
      end
  | s_lift, _ =>
      match structure_sig first q ix with
      | Some E =>
          let U := at_head s_form first q i ix (ids q) in
          if sort_entry q E i then
            Some (mk_row [is_ctx E] E (if first then arr star U (var i) else arr star (var i) U)) else None
      | None => None
      end
  | s_lift_cell, _ =>
      match structure_sig first q ix with
      | Some E =>
          match lookup E i with
          | Some A =>
              let lift k := at_head s_lift first q k ix (ids (len E)) in
              let lcell d := at_head s_lift_cell first q d ix (ids (len E)) in
              let gs := gen_sub first q ix E in
              if op_entry q E i then
                Some (mk_row [is_ctx E] E
                        (if first then mtype q E A gs (ids (len E)) lift lcell (subst_tm (var i) gs) (var i)
                         else mtype q E A (ids (len E)) gs lift lcell (var i) (subst_tm (var i) gs)))
              else None
          | None => None
          end
      | None => None
      end
  | s_unit, _ =>
      match structure_sig first q ix with
      | Some E =>
          let U := at_head s_form first q i ix (ids q) in
          if sort_entry q E i then
            Some (mk_row [is_ctx E] (Brep.take q E)
                    (eqv (arr star U U) (at_head s_lift first q i ix (gen_sub first q ix E)) (one U)))
          else None
      | None => None
      end
  | s_nat, d_ctx E [] (d_tm Sr (d_tm Tg (d_tm c d_nil))) =>
      match classify q E Sr, classify q E Tg with
      | Some _, Some _ =>
          if any_signature q E && (Nat.eqb i 0 && first) then
            Some (mk_row [is_ctx E; is_tm E c (arr star Sr Tg)] (nat_ctx q E)
                    (mcell q E Sr Tg (ids (len E)) (tau_sub q E) (h_at q E) c (subst_tm c (tau_sub q E))))
          else None
      | _, _ => None
      end
  | s_nat, d_ctx E [] (d_ty A (d_tm c d_nil)) =>
      match shape_of q E A with
      | Some (sh_cell _ Sr Tg _ _) | Some (sh_cell3 _ _ Sr Tg _ _ _ _) =>
          if any_signature q E && (covariant_ends q E Sr Tg && (Nat.eqb i 0 && first)) then
            Some (mk_row [is_ctx E; is_tm E c A] (nat_ctx q E)
                    (mtype q E A (ids (len E)) (tau_sub q E) (h_at q E) (h_at q E) c (subst_tm c (tau_sub q E))))
          else None
      | _ => None
      end
  | s_nat_beta, d_ctx E [] (d_ty A (d_tm c d_nil)) =>
      match shape_of q E A with
      | Some (sh_cell _ Sr Tg _ _) | Some (sh_cell3 _ _ Sr Tg _ _ _ _) =>
          let N := former (st (mk_st s_nat first q 0)) ix (id_args q E) in
          let At1 := mtype q E A (ids (len E)) (ids (len E)) (fun k => one (var k)) (id_entry q E) c c in
          if any_signature q E && (covariant_ends q E Sr Tg && (Nat.eqb i 0 && first)) then
            Some (mk_row [is_ctx E; is_tm E c A; is_tm E N At1] E (eqv At1 N (unit_at q E A c)))
          else None
      | _ => None
      end
  | s_nat_beta, d_ctx E [] (d_tm Sr (d_tm Tg (d_tm c d_nil))) =>
      match classify q E Sr, classify q E Tg with
      | Some _, Some _ =>
          let N := former (st (mk_st s_nat first q 0)) ix (id_args q E) in
          if any_signature q E && (Nat.eqb i 0 && first) then
            Some (mk_row [is_ctx E; is_tm E N (mcell q E Sr Tg (ids (len E)) (ids (len E)) (fun k => one (var k)) c c)] E
                    (eqv (mcell q E Sr Tg (ids (len E)) (ids (len E)) (fun k => one (var k)) c c) N
                         (id_cell Sr Tg c (is_sort q E Sr) (is_sort q E Tg))))
          else None
      | _, _ => None
      end
  | _, _ => None
  end.
End Structures.
