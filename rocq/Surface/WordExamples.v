From Stdlib Require Import Lists.List.
From CaTTExp Require Import TypingWith CheckWith GraySupport Pure Surface.Words Surface.NormalForm Surface.NormalFormSound Surface.TrivialCoherences Surface.WordTerms.
Import ListNotations.

(* ** The composites of Words.v are typed terms, for the small cases below

   The checker is that of the pure theory. Each test takes the generic p-cell and
   q-cell glued along a k-cell, and checks that their composite has the type that
   [comp] gives it. *)
Definition top_cell p : @cell Empty_set := (globe (fun i => i) p, var (2 * p)).
Definition second k p q : @cell Empty_set :=
  (globe (right_variable k p) q, var (right_variable k p (2 * q))).
Definition typed G (c : @cell Empty_set) :=
  match infer_pure G (snd c) with
  | Some A => eqb_ty Empty_set (fun k _ => match k with end) A (fst c)
  | None => false
  end.
Definition composite_typed '(k, p, q) := typed (glued k p q) (comp k (top_cell p) (second k p q)).

Example composites : map composite_typed
  [(0,1,1); (0,1,2); (0,2,1); (0,1,3); (0,3,1); (0,1,4); (1,2,2); (1,2,3); (1,3,2); (1,2,4); (2,3,3); (2,3,4); (2,4,3)]
  = repeat true 13.
Proof. vm_compute. reflexivity. Qed.
(* T has no horizontal composite of two 2-cells *)
Example no_horizontal : composite_typed (0, 2, 2) = false.
Proof. vm_compute. reflexivity. Qed.
Example identities : map (fun n => typed (disk n) (one (top_cell n))) [0; 1; 2; 3] = repeat true 4.
Proof. vm_compute. reflexivity. Qed.

(* ** Normal forms: what is identified, and what is not

   Atoms are numbered cells with their dimension. *)
Definition atom (d i : nat) := Leaf (d, i).
Notation "a * b" := (Comp a b).
Local Abbreviation nf := (nf fst).

(* 1-cells f f' g g', 2-cells α : f → f', β : g → g', along a point *)
Definition f := atom 1 0. Definition f' := atom 1 1. Definition g := atom 1 2. Definition g' := atom 1 3.
Definition α := atom 2 0. Definition β := atom 2 1. Definition γ := atom 2 2.
Definition Φ := atom 3 0. Definition Ψ := atom 3 1.

Example distributes : nf (f * (β * γ)) = nf ((f * β) * (f * γ)). Proof. reflexivity. Qed.
Example two_sides : nf ((f * β) * g) = nf (f * (β * g)). Proof. reflexivity. Qed.
Example unit_whisker : nf (f * One g) = nf (One (f * g)). Proof. reflexivity. Qed.
(* A 2-cell whisker on the left and one on the right: this is why a block of the
   normal form has two sides *)
Example two_sided_whisker : nf ((α * Φ) * β) = nf (α * (Φ * β)). Proof. reflexivity. Qed.
(* A 1-cell goes through a 2-cell whisker *)
Example through_whisker : nf (f * (α * Φ)) = nf ((f * α) * (f * Φ)). Proof. reflexivity. Qed.
(* Interchange is not identified *)
Example interchange : nf ((α * g) * (f' * β)) <> nf ((f * β) * (α * g')). Proof. discriminate. Qed.
(* A 2-cell whisker does not distribute *)
Example no_distribution_2 : nf (α * (Φ * Ψ)) <> nf ((α * Φ) * (α * Ψ)). Proof. discriminate. Qed.

(* ** The hypotheses of NormalFormSound.v hold for a signature

   Points i, 1-cells i → i + 1, and one cell from each cell of dimension ≥ 1 to itself. *)
Definition chain_face (last : bool) (x : nat * nat) := match x with
  | (1, i) => atom 0 (if last then S i else i)
  | (d, i) => atom (pred d) i
  end.
Lemma chain_dim l x : edim fst (chain_face l x) = pred (fst x).
Proof. now destruct x as [[|[|d]] i]. Qed.
Lemma chain_typed l x : 1 <= fst x -> NormalFormSound.typed fst chain_face (chain_face l x).
Proof. now destruct x as [[|[|d]] i]. Qed.
Lemma chain_globular l x : 2 <= fst x ->
  nf (face fst chain_face l (chain_face true x)) = nf (face fst chain_face l (chain_face false x)).
Proof. destruct x as [[|[|d]] i]; [easy|cbn; intros big|reflexivity]. now apply PeanoNat.Nat.nle_succ_diag_l in big. Qed.

Definition chain_equal a b := equal_iff_nf fst chain_face chain_dim chain_typed chain_globular a b.
Example chain_distributes :
  NormalFormSound.equal fst chain_face (atom 1 0 * (atom 2 1 * atom 2 1)) ((atom 1 0 * atom 2 1) * (atom 1 0 * atom 2 1)).
Proof. apply chain_equal; [cbn; repeat split; auto|cbn; repeat split; auto|reflexivity]. Qed.
(* 1-cells that do not meet *)
Example chain_untyped : ~ NormalFormSound.typed fst chain_face (atom 1 0 * atom 1 2).
Proof. cbn. now intros (_ & _ & _ & _ & meet). Qed.

(* A signature with composite faces. One point, 1-cells F G H, 2-cells
   A : 1 ∗ (F ∗ G) → H and A′ : F ∗ (G ∗ 1) → H, and a 3-cell M : A → A′. The sources
   of A and A′ are different words with one normal form, so M is globular only up
   to normal form. *)
Inductive named := P | F | G | H | A | A' | M.
Definition named_dim x := match x with P => 0 | F | G | H => 1 | A | A' => 2 | M => 3 end.
Definition named_face (last : bool) x := match x, last with
  | A, false => One (Leaf P) * (Leaf F * Leaf G)
  | A', false => Leaf F * (Leaf G * One (Leaf P))
  | A, true | A', true => Leaf H
  | M, false => Leaf A | M, true => Leaf A'
  | _, _ => Leaf P
  end.
Lemma named_faces_dim l x : edim named_dim (named_face l x) = pred (named_dim x).
Proof. now destruct x, l. Qed.
Lemma named_typed l x : 1 <= named_dim x -> NormalFormSound.typed named_dim named_face (named_face l x).
Proof. intros _. destruct x, l; cbn; repeat split; auto. Qed.
Lemma named_globular l x : 2 <= named_dim x ->
  NormalForm.nf named_dim (face named_dim named_face l (named_face true x)) =
  NormalForm.nf named_dim (face named_dim named_face l (named_face false x)).
Proof. destruct x, l; cbn; intros big; try reflexivity; now apply le_S_n in big. Qed.
Example named_sources : NormalFormSound.equal named_dim named_face (named_face false A) (named_face false A').
Proof. apply (equal_iff_nf _ _ named_faces_dim named_typed named_globular); try apply named_typed; cbn; auto. Qed.

(* Trivial coherences: R : K ∗ 1 → K goes between equal words, and T : R → 1 goes
   between words that are equal only once R is known to be an identity. L : K → K is
   a loop that is not a coherence, so it is not trivial. *)
Inductive unitor := O | K | R | T | L.
Definition unitor_dim x := match x with O => 0 | K => 1 | R | L => 2 | T => 3 end.
Definition unitor_face (last : bool) x := match x, last with
  | R, false => Leaf K * One (Leaf O)
  | R, true | L, _ => Leaf K
  | T, false => Leaf R
  | T, true => One (Leaf K)
  | _, _ => Leaf O
  end.
Definition unitor_trivial x := match x with R | T => true | _ => false end.
Definition unitor_equal a b := equal_iff_clean unitor_dim unitor_face unitor_trivial
  ltac:(now intros [] []) ltac:(intros []; cbn; auto; discriminate)
  ltac:(intros [] []; cbn; repeat split; auto)
  ltac:(intros [] []; cbn; intros big; try reflexivity; now apply le_S_n in big)
  ltac:(now intros []) a b.
Example trivial_twice : TrivialCoherences.equal unitor_dim unitor_face unitor_trivial (Leaf T) (One (One (Leaf K))).
Proof. now apply unitor_equal. Qed.
Example whiskered_trivial : TrivialCoherences.equal unitor_dim unitor_face unitor_trivial (Leaf R * Leaf L) (Leaf L).
Proof. apply unitor_equal; [cbn; repeat split; auto|exact I|reflexivity]. Qed.
Example loop_stays : ~ TrivialCoherences.equal unitor_dim unitor_face unitor_trivial (Leaf L) (One (Leaf K)).
Proof. rewrite unitor_equal; [discriminate|exact I|exact I]. Qed.

(* ** A context whose types are words

   x, y, f : x → y, z, g : y → z, h : x → z, a : f ; g → h. Its variables are the atoms,
   and the source of a is a composite. *)
Inductive tri := Tx | Ty | Tf | Tz | Tg | Th | Ta.
Definition tri_face (last : bool) t := match t, last with
  | Tf, false | Th, false => Leaf Tx | Tf, true | Tg, false => Leaf Ty | Tg, true | Th, true => Leaf Tz
  | Ta, false => Comp (Leaf Tf) (Leaf Tg) | Ta, true => Leaf Th | t, _ => Leaf t end.
Definition tri_cell t : @cell Empty_set := match t with
  | Tx => (star, var 0) | Ty => (star, var 1) | Tz => (star, var 3)
  | Tf => (arr star (var 0) (var 1), var 2) | Tg => (arr star (var 1) (var 3), var 4) | Th => (arr star (var 0) (var 3), var 5)
  | Ta => (arr (arr star (var 0) (var 3)) (snd (comp 0 (arr star (var 0) (var 1), var 2) (arr star (var 1) (var 3), var 4))) (var 5), var 6) end.
Definition tri_ctx : Ctx Empty_set := fold_left extend (map (fun t => fst (tri_cell t)) [Tx; Ty; Tf; Tz; Tg; Th; Ta]%list) empty.
Lemma tri_words : word_context tri_ctx tri_cell tri_face.
Proof.
  split.
  - intros []; eexists; split; reflexivity.
  - intros i A found. do 7 (destruct i as [|i]; [injection found as <-; first [now exists Tx|now exists Ty|now exists Tf|now exists Tz|now exists Tg|now exists Th|now exists Ta]|]). discriminate.
  - intros [] []; cbn; congruence.
  - intros [] []; cbn; repeat split; auto.
Qed.
Lemma tri_wf : wf_ctx pure gray_side tri_ctx.
Proof. apply check_ctx_sound. vm_compute. reflexivity. Qed.
(* 1_x ; f = f holds in T, and the two words have one normal form. *)
Example tri_unit : word_eq (variable tri_ctx) (in_sig pure tri_ctx) (raw tri_cell (One (Leaf Tx) * Leaf Tf)) (raw tri_cell (Leaf Tf)).
Proof.
  assert (typed : forall e, NormalFormSound.composites (adim tri_cell) e -> exact tri_cell e -> in_sig pure tri_ctx (raw tri_cell e)).
  { intros e c. apply (words_wf pure ltac:(intros []) ltac:(intros []) tri_cell tri_face tri_ctx tri_wf); auto; [apply tri_words|]. intros []; (apply wf_var; [apply tri_wf|reflexivity]). }
  apply word_law.
  - apply word_comp; [unfold composable; cbn; auto|apply word_one|]; apply word_atom; eexists; split; reflexivity.
  - apply word_atom; eexists; split; reflexivity.
  - apply typed; cbn; auto.
  - apply typed; cbn; auto.
  - apply (law_unit_left 0 (tri_cell Tf)). unfold composable. cbn. auto.
Qed.
(* f ; g and h are different: no law joins them. *)
Example tri_apart : ~ word_eq (variable tri_ctx) (in_sig pure tri_ctx) (raw tri_cell (Leaf Tf * Leaf Tg)) (raw tri_cell (Leaf Th)).
Proof.
  intros e. apply (equal_words_context pure ltac:(intros []) ltac:(intros []) tri_cell tri_face tri_ctx tri_wf tri_words) in e; [discriminate e|cbn; auto|exact I].
Qed.
