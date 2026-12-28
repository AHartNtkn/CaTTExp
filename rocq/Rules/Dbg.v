From CaTTExp Require Export Check.
Inductive tok := TT (n : tm) | AA (t : ty).
Fixpoint cutm (k : nat) (t : tm) : tm := match k with 0 => var 999 | S k => match t with
 | coh D A s => coh [] (cutt k A) (map (cutm k) s) | gen P i => gen (Sg (dir_of P) []) i | lft P s i => lft (Sg (dir_of P) []) (map (cutm k) s) i
 | con E C p e => con (match E with ePt b g A u => ePt b g (cutt k A) (cutm k u) | eLift P s => eLift (Sg (dir_of P) []) (map (cutm k) s) | eMor P s => eMor (Sg (dir_of P) []) (map (cutm k) s) | E => E end) (cutt k C) (cutm k p) (map (cutm k) e)
 | conb E C p => conb (match E with ePt b g A u => ePt b g (cutt k A) (cutm k u) | eLift P s => eLift (Sg (dir_of P) []) (map (cutm k) s) | eMor P s => eMor (Sg (dir_of P) []) (map (cutm k) s) | E => E end) (cutt k C) (cutm k p)
 | inv b g A x y t s s' l r => inv b g (cutt k A) (cutm k x) (cutm k y) (cutm k t) (cutm k s) (cutm k s') (cutm k l) (cutm k r)
 | res b A C W t i => res b (cutm k A) (cutm k C) (map (cutm k) W) (cutm k t) i
 | op h s => op h (map (cutm k) s) | t => t end end
with cutt (k : nat) (t : ty) : ty := match k with 0 => star | S k => match t with star => star | maps X Z => maps (map (cutm k) X) (cutm k Z)
 | cell kk g A t u => cell kk g (cutt k A) (cutm k t) (cutm k u) end end.
Definition cute (e : entry) := match e with field A r => field (cutt 3 A) r | proj B => proj (cutm 3 B) | over w => over (cutm 3 w) | e => e end.
Definition cuts (s : side_condition) := match s with s_signature P => s_signature (Sg (dir_of P) (map cute (entries P))) | s_any P => s_any (Sg (dir_of P) (map cute (entries P)))
 | s_natural P C => s_natural (Sg (dir_of P) (map cute (entries P))) (cutt 4 C) | s_coherent D A => s_coherent (map (cutt 4) D) (cutt 4 A) | s_gap k g A => s_gap k g (cutt 3 A) | s => s end.
(* first difference *)
Fixpoint firstd {A} (f : A -> A -> option (list nat * tok * tok)) (i : nat) (l m : list A) : option (list nat * tok * tok) := match l, m with
 | a :: l, b :: m => match f a b with Some (p, x, y) => Some (i :: p, x, y) | None => firstd f (S i) l m end | [], [] => None | _, _ => Some ([i; 777], TT (var 0), TT (var 0)) end.
Definition orr {A} (a b : option A) := match a with Some _ => a | None => b end.
Fixpoint dtm (K : nat) (t u : tm) {struct t} : option (list nat * tok * tok) := if eqtm t u then None else
 let here := Some ([], TT (cutm K t), TT (cutm K u)) in
 match t, u with
 | coh D A s, coh D' A' s' => if leqb eqty D D' && eqty A A' then orr (firstd (dtm K) 0 s s') here else here
 | gen (Sg d es) i, gen (Sg d' es') i' => if (i =? i') then orr (firstd (dentry K) 0 es es') here else here
 | lft (Sg d es) s i, lft (Sg d' es') s' i' => if (i =? i') then orr (orr (firstd (dentry K) 100 es es') (firstd (dtm K) 0 s s')) here else here
 | con _ C p s, con _ C' p' s' => orr (orr (orr (dtm K p p') (dty K C C')) (firstd (dtm K) 0 s s')) here
 | conb _ C p, conb _ C' p' => orr (orr (dtm K p p') (dty K C C')) here
 | _, _ => here end
with dty (K : nat) (t u : ty) {struct t} : option (list nat * tok * tok) := if eqty t u then None else
 let here := Some ([], AA (cutt K t), AA (cutt K u)) in
 match t, u with
 | maps X Z, maps X' Z' => orr (firstd (dtm K) 0 (Z :: X) (Z' :: X')) here
 | cell k g A a b, cell k' g' A' a' b' => if eqk k k' && (g =? g') then
    orr (match dty K A A' with Some (p, x, y) => Some (50 :: p, x, y) | None => None end) (orr (match dtm K a a' with Some (p, x, y) => Some (51 :: p, x, y) | None => None end) (match dtm K b b' with Some (p, x, y) => Some (52 :: p, x, y) | None => None end)) else here
 | _, _ => here end
with dentry (K : nat) (e f : entry) {struct e} : option (list nat * tok * tok) := match e, f with field A r, field A' r' => orr (dty K A A') (if leqb (oeqb Nat.eqb) r r' then None else Some ([888], TT (var 0), TT (var 0))) | _, _ => if eqentry e f then None else Some ([889], TT (var 0), TT (var 0)) end.
Inductive rr := Ok | NoRule (k : nat) (t : tm) (A : ty) | Diff (t : tm) (d : option (list nat * tok * tok)) | Side (s : side_condition) | Fuel.
Definition sh (K : nat) (r : result_) : rr := match r with fine => Ok | no_rule (j_tm Γ t A) => NoRule (length Γ) (cutm K t) (cutt K A) | no_rule _ => Fuel
 | other_type t f w => Diff (cutm K t) (dty K f w) | side_fails s => Side (cuts s) | out_of_fuel => Fuel end.

Definition T (J : list ty * tm) : unit -> judgment + (list ty * tm) := fun _ => inr J.
Definition J (J : judgment) : unit -> judgment + (list ty * tm) := fun _ => inl J.
