(* The value of a raw term (notes/drafts/surface-normal-form-converse.md §1–§3).

   A term is evaluated in an environment, a list of cells of Surface/Values.v, and at a
   sphere, the boundary that its type gives. A former has as value the filler of the
   sphere. A term of the coherence rule has the value of its two ends when they agree
   generically, the composite of its arguments when its context is a linear pasting context, read
   off the dimensions of its entries (PastingTree.v), and the boundary is right, and the filler
   otherwise. The values are
   defined on raw syntax, and typing plays no part. The gap of a cell between maps
   (Syntax.v, arrg) is not seen: a value is that of the cell in the last gap.

   A term is [at_home] at a sphere when its arguments are, and the sphere is the value of
   its type. Then evaluation commutes with substitution ([subst_value]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax.
From CaTTExp Require Export Core.PastingTree.
From CaTTExp Require Import Surface.Values.
From CaTTExp Require Surface.NormalForm.
Import ListNotations.
Module NF := CaTTExp.Surface.NormalForm.

(* ** The atoms: generic cells and fillers, each with its dimension. The sphere of a filler
   is not part of the atom, since a cell carries its boundary. *)
Inductive atom := generic (i n : nat) | filler (n : nat).
Local Abbreviation value := (@NF.value atom).
Local Abbreviation sphere := (@sphere atom).
Local Abbreviation cell := (@cell atom).
Definition adim (x : atom) := match x with generic _ n | filler n => n end.
Definition eq_atom (x y : atom) : {x = y} + {x <> y}. Proof. decide equality; apply Nat.eq_dec. Defined.
Fixpoint eq_seq (s t : @NF.seq atom) {struct s} : {s = t} + {s <> t} with eq_block (b c : @NF.block atom) {struct b} : {b = c} + {b <> c}.
Proof. all: decide equality; first [apply eq_atom|apply Nat.eq_dec]. Defined.
Definition eq_value (v w : value) : {v = w} + {v <> w}. Proof. decide equality; first [apply eq_atom|apply eq_seq|apply Nat.eq_dec]. Defined.
Definition eq_sphere (p q : sphere) : {p = q} + {p <> q}. Proof. apply list_eq_dec. intros x y. decide equality; apply eq_value. Defined.
Definition same_value v w : bool := if eq_value v w then true else false.
Definition same_sphere p q : bool := if eq_sphere p q then true else false.
Lemma same_value_iff v w : same_value v w = true <-> v = w.
Proof. unfold same_value. destruct (eq_value v w); split; easy. Qed.
Lemma same_sphere_iff p q : same_sphere p q = true <-> p = q.
Proof. unfold same_sphere. destruct (eq_sphere p q); split; easy. Qed.

(* ** Fillers *)
Definition leaf (x : atom) : value := NF.leaf adim x.
(* The two ends of a sphere *)
Definition ends (p : sphere) : option (value * value) := match rev p with x :: _ => Some x | [] => None end.
Definition agree (p : sphere) : bool := match ends p with Some (l, r) => same_value l r | None => false end.
Definition fill (p : sphere) : value := match ends p with
  | Some (l, r) => if same_value l r then NF.Unit l else leaf (filler (length p)) | None => leaf (filler (length p)) end.
Lemma ends_snoc p x : ends (p ++ [x]) = Some x.
Proof. unfold ends. now rewrite rev_app_distr. Qed.
(* A cell at a sphere: itself if the sphere is its boundary, and the filler otherwise *)
Definition fit (p : sphere) (c : cell) : value := if same_sphere (fst c) p then snd c else fill p.
Lemma fit_same c : fit (fst c) c = snd c.
Proof. unfold fit. now rewrite (proj2 (same_sphere_iff _ _) eq_refl). Qed.

(* ** Shapes, read off the dimensions of the entries of a context

   Along a disk the dimensions do not descend. Along two disks of dimensions a and b glued
   along k they descend once, from a to k. *)
Fixpoint descent (i a : nat) (l : list nat) : option (nat * nat) := match l with [] => None | k :: l => if k <? a then Some (i, k) else descent (S i) k l end.
Definition shape (l : list nat) := match l with [] => None | a :: l => descent 0 a l end.
Definition env := list cell.
(* The last entry comes first *)
Fixpoint entry (r : env) i : option cell := match r with [] => None | c :: r => if Nat.eqb i (length r) then Some c else entry r i end.
Definition meetb k (c d : cell) : bool := forallb (fun j => same_value (at_ c false j) (at_ d false j) && same_value (at_ c true j) (at_ d true j)) (seq 0 k) &&
  same_value (at_ c true k) (at_ d false k).
Definition composableb k (c d : cell) : bool := (k <? cdim c) && ((k <? cdim d) && ((cdim c =? S k) || (cdim d =? S k))).
Lemma meetb_iff k c d : meetb k c d = true <-> meet k c d.
Proof.
  unfold meetb, meet. rewrite andb_true_iff, forallb_forall, same_value_iff. split; intros [low top]; (split; [|exact top]).
  - intros l j lt. specialize (low j (proj2 (in_seq k 0 j) (conj (Nat.le_0_l _) lt))). rewrite andb_true_iff, !same_value_iff in low. destruct l; apply low.
  - intros j h. apply in_seq in h. rewrite andb_true_iff, !same_value_iff. split; apply low; lia.
Qed.
Lemma composableb_iff k c d : composableb k c d = true <-> composable k c d.
Proof. unfold composableb, composable. rewrite !andb_true_iff, orb_true_iff, !Nat.ltb_lt, !Nat.eqb_eq. tauto. Qed.
(* The composite of the entries at the leaves, if they meet *)
Fixpoint eval (t : tree) (r : env) : option cell := match t with
  | Leaf i => entry r i
  | Join k a b => match eval a r, eval b r with Some c, Some d => if composableb k c d && meetb k c d then Some (join k c d) else None | _, _ => None end end.
Definition composite (l : list nat) (r : env) : option cell := eval (tree_of l) r.
(* The value of a coherence, from the dimensions of its context, its type in the generic environment and at the arguments, and the arguments *)
Definition coherence_value (l : list nat) (generic_type p : sphere) (r : env) : value :=
  if agree generic_type then fill p else match composite l r with Some c => fit p c | None => fill p end.

(* ** Good spheres and fillers *)
Definition good_sphere (p : sphere) : Prop := good (p, fill p).
Lemma vdim_leaf x : NF.vdim (leaf x) = adim x.
Proof. unfold leaf, NF.leaf. now destruct (adim x). Qed.
Lemma leaf_no_unit x v : leaf x <> NF.Unit v.
Proof. unfold leaf, NF.leaf. now destruct (adim x). Qed.
Lemma at_below (p : sphere) (v w : value) l j : j < length p -> at_ (p, v) l j = at_ (p, w) l j.
Proof. intros lt. unfold at_. cbn [fst snd]. destruct (nth_error p j) eqn:e; [reflexivity|]. apply nth_error_None in e. lia. Qed.
(* What a good cell says about its top value *)
Lemma good_with (p : sphere) (v w : value) : good (p, v) -> NF.vdim w = length p -> (forall x, w = NF.Unit x -> forall l j, S j = length p -> at_ (p, v) l j = x) -> good (p, w).
Proof.
  intros [d u] dw top. unfold cdim in *. cbn [fst] in *. split; unfold cdim; cbn [fst].
  - intros l j le. destruct (Nat.eq_dec j (length p)) as [->|ne]; [now rewrite at_top by (cbn; lia)|]. rewrite (at_below p w v) by lia. now apply d.
  - intros l j x le e l'. rewrite (at_below p w v) by lia. destruct (Nat.eq_dec (S j) (length p)) as [eq|ne].
    + rewrite at_top in e by (unfold cdim; cbn; lia). now apply top.
    + rewrite (at_below p w v) in e by lia. now apply (u l).
Qed.
Lemma ends_at (p : sphere) x (v : value) : ends p = Some x -> forall l j, S j = length p -> at_ (p, v) l j = side l x.
Proof.
  unfold ends. destruct p as [|y q] using rev_ind; [discriminate|]. rewrite rev_app_distr. intros [= ->] l j. rewrite length_app. cbn. intros eq.
  unfold at_. cbn [fst]. rewrite nth_error_app2 by lia. now replace (j - length q) with 0 by lia.
Qed.
Lemma good_nil : good_sphere [].
Proof. split; [intros l j le; cbn in le; now replace j with 0 by lia|]. intros l j w le. cbn in le. lia. Qed.
Lemma good_leaf p x : good_sphere p -> adim x = length p -> good (p, leaf x).
Proof. intros g d. apply (good_with p _ _ g); [now rewrite vdim_leaf|]. intros y h. now apply leaf_no_unit in h. Qed.
Lemma good_fit p (c : cell) : good_sphere p -> good c -> good (p, fit p c).
Proof. intros gp gc. unfold fit. destruct (same_sphere (fst c) p) eqn:e; [|exact gp]. apply same_sphere_iff in e as <-. now destruct c. Qed.
Lemma top_dim (p : sphere) v : good (p, v) -> NF.vdim v = length p.
Proof. intros g. pose proof (proj1 g false (length p) (le_n _)) as h. rewrite at_top in h by (cbn; lia). exact h. Qed.
Lemma good_snoc p v w : good (p, v) -> good (p, w) -> good_sphere (p ++ [(v, w)]).
Proof.
  intros gv gw. pose proof (top_dim p v gv) as vv. pose proof (top_dim p w gw) as vw.
  assert (low : forall l j x, j < length p -> at_ (p ++ [(v, w)], x) l j = at_ (p, v) l j).
  { intros l j x lt. unfold at_. cbn [fst snd]. rewrite nth_error_app1 by exact lt. destruct (nth_error p j) eqn:e; [reflexivity|]. apply nth_error_None in e. lia. }
  assert (here : forall l x, at_ (p ++ [(v, w)], x) l (length p) = if l then w else v).
  { intros l x. unfold at_. cbn [fst snd]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (df : NF.vdim (fill (p ++ [(v, w)])) = S (length p)).
  { unfold fill. rewrite ends_snoc. destruct (same_value v w); [cbn; now rewrite vv|]. rewrite vdim_leaf. cbn. rewrite length_app. cbn. lia. }
  split; unfold cdim; cbn [fst]; rewrite length_app; cbn [length].
  - intros l j le. destruct (Nat.lt_trichotomy j (length p)) as [lt|[->|gt]].
    + rewrite low by exact lt. apply (proj1 gv). cbn. lia.
    + rewrite here. now destruct l.
    + rewrite at_top by (unfold cdim; cbn; rewrite length_app; cbn; lia). cbn [snd]. lia.
  - intros l j x le e l'. destruct (Nat.lt_trichotomy (S j) (length p)) as [lt|[eq|gt]].
    + rewrite low in e by lia. rewrite low by lia. apply (proj2 gv l); [cbn; lia|exact e].
    + rewrite low by lia. rewrite eq, here in e. destruct l.
      * rewrite (at_below p v w) by lia. apply (proj2 gw true); [cbn; lia|]. now rewrite at_top by (cbn; lia).
      * apply (proj2 gv false); [cbn; lia|]. now rewrite at_top by (cbn; lia).
    + assert (j = length p) as -> by lia. rewrite here. rewrite at_top in e by (unfold cdim; cbn; rewrite length_app; cbn; lia). cbn [snd] in e.
      unfold fill in e. rewrite ends_snoc in e. destruct (same_value v w) eqn:h; [|now apply leaf_no_unit in e]. apply same_value_iff in h as <-. injection e as <-. now destruct l'.
Qed.
Lemma entry_in (r : env) i c : entry r i = Some c -> In c r.
Proof. induction r as [|d r IH]; cbn; [discriminate|]. destruct (Nat.eqb i (length r)); [intros [= ->]; now left|auto]. Qed.
Lemma eval_good t r c : Forall good r -> eval t r = Some c -> good c.
Proof.
  intros all. revert c. induction t as [i|k a IHa b IHb]; intros c; cbn [eval].
  - intros e. rewrite Forall_forall in all. now apply all, (entry_in r i).
  - destruct (eval a r) as [x|]; [|discriminate]. destruct (eval b r) as [y|]; [|discriminate]. destruct (composableb k x y) eqn:on; [|discriminate]. destruct (meetb k x y) eqn:me; [|discriminate]. cbn [andb]. intros [= <-].
    apply join_good; auto; [now apply composableb_iff|now apply meetb_iff].
Qed.
Lemma coherence_good l g p r : Forall good r -> good_sphere p -> good (p, coherence_value l g p r).
Proof.
  intros all gp. unfold coherence_value. destruct (agree g); [exact gp|]. destruct (composite l r) as [c|] eqn:e; [|exact gp].
  apply good_fit; [exact gp|]. now apply eval_good in e.
Qed.

(* ** Evaluation *)
Section Evaluation.
(* The names of the coherence rule: [Some true] for (coh). [Some false] would be a second rule of the same form; no table has one now *)
Context {K : Type} (rule_name : K -> option bool).
Definition closure := sphere -> value.
Fixpoint ty_value (A : Ty K) (r : env) : sphere := match A with
  | star => []
  | arrg B t u _ | eqv B t u => let p := ty_value B r in p ++ [(tm_value t r p, tm_value u r p)] end
with tm_value (t : Tm K) (r : env) (p : sphere) : value := match t with
  | var i => match entry r i with Some c => fit p c | None => fill p end
  | coh D A s => let a := bind D (sub_value s r) in let q := ty_value A a in fit p (q, coherence_value (dims D) (ty_value A (generic_env D)) q a)
  | former k ix s => match rule_name k, ix with
      | Some true, d_ctx D _ (d_ty A _) => let a := bind D (sub_value s r) in let q := ty_value A a in fit p (q, coherence_value (dims D) (ty_value A (generic_env D)) q a)
      | _, _ => fill p end end
(* The arguments, each still waiting for its sphere. The last one comes first. *)
with sub_value (s : Sub K) (r : env) : list closure := match s with sub_empty => [] | sub_extend s t => tm_value t r :: sub_value s r end
with bind (D : Ctx K) (l : list closure) : env := match D, l with
  | extend D A, f :: l => let a := bind D l in let p := ty_value A a in (p, f p) :: a | _, _ => [] end
with generic_env (D : Ctx K) : env := match D with empty => [] | extend D A => let a := generic_env D in let p := ty_value A a in (p, leaf (generic (length a) (length p))) :: a end.

(* An environment fits a context *)
Fixpoint fits (D : Ctx K) (r : env) : Prop := match D, r with
  | empty, [] => True | extend D A, c :: r => fits D r /\ (fst c = ty_value A r /\ good c) | _, _ => False end.

(* ** Terms at home *)
Definition is_arrow (A : Ty K) : Prop := match A with arrg _ _ _ _ | eqv _ _ _ => True | _ => False end.
Fixpoint args_home (D : Ctx K) (l : list closure) (h : list (sphere -> Prop)) : Prop := match D, l, h with
  | empty, [], [] => True
  | extend D A, _ :: l, f :: h => args_home D l h /\ f (ty_value A (bind D l)) | _, _, _ => False end.
Fixpoint ty_home (A : Ty K) (r : env) : Prop := match A with
  | star => True
  | arrg B t u _ | eqv B t u => ty_home B r /\ (tm_home t r (ty_value B r) /\ tm_home u r (ty_value B r)) end
with tm_home (t : Tm K) (r : env) (p : sphere) : Prop := match t with
  | var i => exists c, entry r i = Some c /\ fst c = p
  | coh D A s => ctx_home D /\ (forall a, fits D a -> ty_home A a) /\ is_arrow A /\
      args_home D (sub_value s r) (sub_home s r) /\ ty_value A (bind D (sub_value s r)) = p
  | former k ix s => match rule_name k, ix with
      | Some _, d_ctx D _ (d_ty A _) => ctx_home D /\ (forall a, fits D a -> ty_home A a) /\ is_arrow A /\
          args_home D (sub_value s r) (sub_home s r) /\ ty_value A (bind D (sub_value s r)) = p
      | _, _ => True end end
with sub_home (s : Sub K) (r : env) : list (sphere -> Prop) := match s with sub_empty => [] | sub_extend s t => tm_home t r :: sub_home s r end
with ctx_home (D : Ctx K) : Prop := match D with empty => True | extend D A => ctx_home D /\ (forall a, fits D a -> ty_home A a) end.

(* ** All values are good *)
Local Abbreviation goods := (Forall good).
Definition good_closure (f : closure) : Prop := forall p, good_sphere p -> good (p, f p).
Definition index_all (PC : Ctx K -> Prop) (PT : Ty K -> Prop) (d : Data K) : Prop := match d with
  | d_ctx D _ d => PC D /\ match d with d_ty A _ => PT A | _ => True end | d_ty A _ => PT A | _ => True end.
Theorem all_good : (forall A r, goods r -> good_sphere (ty_value A r)) /\ (forall t r, goods r -> good_closure (tm_value t r)) /\
  (forall D, (forall l, Forall good_closure l -> goods (bind D l)) /\ goods (generic_env D)) /\ (forall s r, goods r -> Forall good_closure (sub_value s r)) /\
  (forall d, index_all (fun D => (forall l, Forall good_closure l -> goods (bind D l)) /\ goods (generic_env D)) (fun A => forall r, goods r -> good_sphere (ty_value A r)) d).
Proof.
  apply syntax_data_ind; cbn [index_all]; auto.
  - intros r _. apply good_nil.
  - intros A IA t It u Iu ? r g. cbn. apply good_snoc; [apply It|apply Iu]; auto.
  - intros A IA t It u Iu r g. cbn. apply good_snoc; [apply It|apply Iu]; auto.
  - intros i r g p gp. cbn. destruct (entry r i) as [c|] eqn:e; [|exact gp]. apply good_fit; [exact gp|]. rewrite Forall_forall in g. now apply g, (entry_in r i).
  - intros D [ID _] A IA s Is r g p gp. cbn. apply good_fit; [exact gp|]. pose proof (ID _ (Is r g)) as ga. apply coherence_good; auto.
  - intros k ix Ix s Is r g p gp. cbn. destruct (rule_name k) as [[|]|]; try exact gp. destruct ix as [|D ms d|A d|v d|v d]; try exact gp. destruct d as [|D' ms' d|A d|v d|v d]; try exact gp.
    destruct Ix as [[ID _] IA]. apply good_fit; [exact gp|]. pose proof (ID _ (Is r g)) as ga. apply coherence_good; auto.
  - intros D [ID IG] A IA. split.
    + intros [|f l] all; cbn; [constructor|]. inversion_clear all as [|? ? hf hl]. pose proof (ID l hl) as ga. constructor; [apply hf; auto|exact ga].
    + cbn. constructor; [|exact IG]. apply good_leaf; auto.
  - intros s Is t It r g. cbn. constructor; [now apply It|auto].
  - intros D ID ms d Id. split; [exact ID|]. destruct d; auto.
Qed.
Lemma good_ty A r : goods r -> good_sphere (ty_value A r). Proof. apply all_good. Qed.
Lemma good_tm t r p : goods r -> good_sphere p -> good (p, tm_value t r p). Proof. intros g. now apply all_good. Qed.
Lemma good_sub s r : goods r -> Forall good_closure (sub_value s r). Proof. apply all_good. Qed.
Lemma good_bind D l : Forall good_closure l -> goods (bind D l). Proof. apply all_good. Qed.
Lemma fits_good D r : fits D r -> goods r.
Proof. revert r. induction D as [|D IH A]; intros [|c r]; cbn; try easy. intros (f & _ & g). constructor; auto. Qed.
Lemma fits_len D r : fits D r -> length r = len D.
Proof. revert r. induction D as [|D IH A]; intros [|c r]; cbn; try easy. intros (f & _). now rewrite (IH r f). Qed.
Lemma bind_fits D l : Forall good_closure l -> length l = len D -> fits D (bind D l).
Proof.
  revert l. induction D as [|D IH A]; intros [|f l] all; cbn; try easy. inversion_clear all as [|? ? hf hl]. intros [= size]. split; [now apply IH|]. split; [reflexivity|].
  apply hf, good_ty, good_bind, hl.
Qed.
Lemma sub_value_len s r : length (sub_value s r) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma sub_fits D s r : goods r -> sub_len s = len D -> fits D (bind D (sub_value s r)).
Proof. intros g size. apply bind_fits; [now apply good_sub|now rewrite sub_value_len]. Qed.
Lemma generic_fits D : fits D (generic_env D).
Proof. induction D as [|D IH A]; cbn; [exact I|]. split; [exact IH|]. split; [reflexivity|]. apply good_leaf; [apply good_ty; now apply fits_good in IH|reflexivity]. Qed.
(* An environment that fits an initial part extends to one that fits the whole *)

(* ** Lemma 1: a term of the coherence rule, and a variable, has one home *)
(* The head of a term of the coherence rule: its context, its type and its arguments *)
Definition head (t : Tm K) : option (bool * Ctx K * Ty K * Sub K) := match t with
  | var _ => None | coh D A s => Some (true, D, A, s)
  | former k ix s => match rule_name k, ix with Some b, d_ctx D _ (d_ty A _) => Some (b, D, A, s) | _, _ => None end end.
Definition head_value (b : bool) D A (a : env) p : value :=
  if b then fit p (ty_value A a, coherence_value (dims D) (ty_value A (generic_env D)) (ty_value A a) a) else fill p.
Lemma value_head t b D A s r p : head t = Some (b, D, A, s) -> tm_value t r p = head_value b D A (bind D (sub_value s r)) p.
Proof.
  destruct t as [i|E B q|k ix q]; cbn; [discriminate|now intros [= <- <- <- <-]|]. destruct (rule_name k) as [[|]|]; [| |discriminate];
    destruct ix as [|E ms d|B d|v d|v d]; try discriminate; destruct d as [|E' ms' d|B d|v d|v d]; try discriminate; now intros [= <- <- <- <-].
Qed.
Definition head_home D A s r p : Prop := ctx_home D /\ (forall a, fits D a -> ty_home A a) /\ is_arrow A /\
  args_home D (sub_value s r) (sub_home s r) /\ ty_value A (bind D (sub_value s r)) = p.
Lemma home_head t b D A s r p : head t = Some (b, D, A, s) -> tm_home t r p <-> head_home D A s r p.
Proof.
  destruct t as [i|E B q|k ix q]; cbn; [discriminate|now intros [= <- <- <- <-]|]. destruct (rule_name k) as [x|]; [|discriminate];
    destruct ix as [|E ms d|B d|v d|v d]; try discriminate; destruct d as [|E' ms' d|B d|v d|v d]; try discriminate; now intros [= <- <- <- <-].
Qed.
Lemma one_home t b D A s r p q : head t = Some (b, D, A, s) -> tm_home t r p -> tm_home t r q -> p = q.
Proof. intros h. rewrite !(home_head t b D A s) by exact h. intros (_ & _ & _ & _ & <-) (_ & _ & _ & _ & <-). reflexivity. Qed.
Lemma one_home_var i r p q : tm_home (var i) r p -> tm_home (var i) r q -> p = q.
Proof. intros (c & e & <-) (d & e' & <-). congruence. Qed.

(* ** Lemma 2: evaluation commutes with substitution *)
Section Substitution.
Context (G : Ctx K) (s : Sub K) (r : env).
Let a := bind G (sub_value s r).
Let homes := args_home G (sub_value s r) (sub_home s r).
Lemma bind_len D l : length l = len D -> length (bind D l) = len D.
Proof. revert l. induction D as [|D IH A]; intros [|f l]; cbn; try easy. intros [= e]. now rewrite IH. Qed.
Lemma entry_value D q i c : sub_len q = len D -> entry (bind D (sub_value q r)) i = Some c -> tm_value (sub_lookup q i) r (fst c) = snd c /\
  (args_home D (sub_value q r) (sub_home q r) -> tm_home (sub_lookup q i) r (fst c)).
Proof.
  revert q. induction D as [|D IH A]; intros [|q t]; cbn; try easy. intros [= size]. rewrite bind_len by now rewrite sub_value_len. rewrite <- size.
  destruct (Nat.eqb i (sub_len q)); [now intros [= <-]|]. intros e. destruct (IH q size e) as [x y]. split; [exact x|]. intros [h _]. auto.
Qed.
Context (size : sub_len s = len G).
Theorem subst_value :
  (forall A, ty_home A a -> ty_value (subst_ty A s) r = ty_value A a /\ (homes -> ty_home (subst_ty A s) r)) /\
  (forall t p, tm_home t a p -> tm_value (subst_tm t s) r p = tm_value t a p /\ (homes -> tm_home (subst_tm t s) r p)) /\
  (forall q D, args_home D (sub_value q a) (sub_home q a) -> bind D (sub_value (compose q s) r) = bind D (sub_value q a) /\
    (homes -> args_home D (sub_value (compose q s) r) (sub_home (compose q s) r))).
Proof.
  apply syntax_ind.
  - easy.
  - intros A IA t It u Iu ? (hA & ht & hu). cbn [subst_ty]. cbn. destruct (IA hA) as [eA oA]. destruct (It _ ht) as [et ot]. destruct (Iu _ hu) as [eu ou].
    rewrite eA, et, eu. auto.
  - intros A IA t It u Iu (hA & ht & hu). cbn [subst_ty]. cbn. destruct (IA hA) as [eA oA]. destruct (It _ ht) as [et ot]. destruct (Iu _ hu) as [eu ou].
    rewrite eA, et, eu. auto.
  - intros i p (c & e & <-). cbn [subst_tm]. destruct (entry_value G s i c size e) as [x y]. split; [|exact y]. rewrite x. cbn. now rewrite e, fit_same.
  - intros D A q Iq p (hD & hA & ar & hq & eq). destruct (Iq D hq) as [e o]. cbn [subst_tm]. cbn. rewrite e. split; [reflexivity|]. intros h. repeat split; auto.
  - intros k ix q Iq p h. cbn [subst_tm]. cbn in h |- *. destruct (rule_name k) as [b|]; [|now split].
    destruct ix as [|D ms d|A d|v d|v d]; try (now destruct b). destruct d as [|D' ms' d|A d|v d|v d]; try (now destruct b).
    destruct h as (hD & hA & ar & hq & eq). destruct (Iq D hq) as [e o]. rewrite e. split; [reflexivity|]. intros h. repeat split; auto.
  - intros [|D A]; cbn; easy.
  - intros q Iq t It [|D A]; cbn; [easy|]. intros [hq ht]. destruct (Iq D hq) as [e o]. destruct (It _ ht) as [et ot]. rewrite e, et. split; [reflexivity|]. intros h. split; auto.
Qed.
(* A term of the coherence rule that is at home somewhere has the same arguments after substitution, so the same value at every sphere *)
Corollary subst_head t b D A q p : head t = Some (b, D, A, q) -> tm_home t a p -> bind D (sub_value (compose q s) r) = bind D (sub_value q a) /\
  forall p', tm_value (subst_tm t s) r p' = tm_value t a p'.
Proof.
  intros h home. apply (home_head t b D A q) in home; [|exact h]. destruct home as (_ & _ & _ & hq & _). destruct (proj2 (proj2 subst_value) q D hq) as [e _]. split; [exact e|].
  intros p'. rewrite (value_head t b D A q) by exact h. rewrite <- e. apply value_head.
  destruct t as [i|E B q'|k ix q']; cbn in *; [discriminate|now injection h as <- <- <- <-|]. destruct (rule_name k); [|discriminate].
  destruct ix as [|E ms d|B d|v d|v d]; try discriminate; destruct d as [|E' ms' d|B d|v d|v d]; try discriminate. now injection h as <- <- <- <-.
Qed.
End Substitution.
End Evaluation.
