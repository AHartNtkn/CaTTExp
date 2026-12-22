import CaTT.Dag
/-! Certificates as lists of numerals. Untrusted for the certificate, defines the query.
Each numeral packs 32 numbers of 24 bits, lowest first. -/
namespace CaTT
/-- Evaluate a number before passing it on (for reduction in the kernel). -/
@[inline] def force {α} (n : Nat) (f : Nat → α) : α := match n with | 0 => f 0 | k+1 => f (k+1)
def unpack : Nat → Nat → List Nat → List Nat
  | 0, _, r => r
  | f+1, n, r => force (n % 16777216) fun x => x :: unpack f (n / 16777216) r
def nums : List Nat → List Nat | [] => [] | n :: l => unpack 32 n (nums l)
def takeN : Nat → List Nat → List Nat → List Nat × List Nat
  | n+1, x :: l, acc => takeN n l (x :: acc) | _, l, acc => (acc.reverse, l)
def takeT : Nat → RTy → List Nat → RTy × List Nat
  | d+1, A, s :: t :: l => takeT d (.arr A s t) l | _, A, l => (A, l)
def pTy : List Nat → RTy × List Nat | d :: l => takeT d .star l | [] => (.star, [])
def pItem : List Nat → Option Item × List Nat
  | 0 :: i :: l => (some (.V i), l)
  | 1 :: h :: n :: l => match takeN n l [] with | (a, l) => (some (.C h a), l)
  | 2 :: l => (some .E, l)
  | 3 :: c :: l => match pTy l with | (A, l) => (some (.X c A), l)
  | _ :: c :: l => match pTy l with | (A, l) => (some (.H c A), l)
  | l => (none, l)
def pClaims' : Nat → List Nat → List (Nat × RTy) → List (Nat × RTy) × List Nat
  | n+1, c :: l, acc => match pTy l with | (A, l) => pClaims' n l ((c, A) :: acc)
  | _, l, acc => (acc, l)
def pClaims : List Nat → List (Nat × RTy) × List Nat | n :: l => pClaims' n l [] | [] => ([], [])
def pFv : List Nat → Option (List Nat) × List Nat
  | [] => (none, []) | 0 :: l => (none, l)
  | (n+1) :: l => match takeN n l [] with | (x, l) => (some x, l)

/-- Tries, for the kernel. -/
def fillT {α} (p : List Nat → α × List Nat) : Nat → Nat → List Nat → Trie α → Trie α
  | 0, _, _, t => t
  | f+1, i, l, t => match p l with | (x, l) => match t.set i x i with
    | .lf => .lf | .nd k v a b => force (i+1) fun j => fillT p f j l (.nd k v a b)
def tab (size : Nat) (I : Trie (Option Item)) (J : Trie (List (Nat × RTy))) (F : Trie (Option (List Nat))) : Table :=
  ⟨size, fun k => (I.get k k).getD none, fun k => (J.get k k).getD [], fun k => (F.get k k).getD none⟩
def qtab (size : Nat) (I : Trie (Option Item)) : Table := ⟨size, fun k => (I.get k k).getD none, fun _ => [], fun _ => none⟩
def runK (N : Nat) (i j f : List Nat) (QN : Nat) (q : List Nat) (g n : Nat) (A : RTy) (qg : Nat) (qA : RTy) : Bool :=
  certOK (tab N (fillT pItem N 0 (nums i) .lf) (fillT pClaims N 0 (nums j) .lf) (fillT pFv N 0 (nums f) .lf))
    (qtab QN (fillT pItem QN 0 (nums q) .lf)) g n A qg qA

/-- Arrays, for compiled code. -/
def fillA {α} (p : List Nat → α × List Nat) : Nat → List Nat → Array α → Array α
  | 0, _, a => a | f+1, l, a => match p l with | (x, l) => fillA p f l (a.push x)
def tabA (size : Nat) (I : Array (Option Item)) (J : Array (List (Nat × RTy))) (F : Array (Option (List Nat))) : Table :=
  ⟨size, fun k => I.getD k none, fun k => J.getD k [], fun k => F.getD k none⟩
def runL (N : Nat) (i j f : List Nat) (QN : Nat) (q : List Nat) (g n : Nat) (A : RTy) (qg : Nat) (qA : RTy) : Bool :=
  let I := fillA pItem N i #[]; let J := fillA pClaims N j #[]; let F := fillA pFv N f #[]; let Q := fillA pItem QN q #[]
  certOK (tabA N I J F) (tabA QN Q #[] #[]) g n A qg qA
def numsA (l : List Nat) : List Nat := (l.reverse.foldl (fun r n => unpack 32 n r) [])
end CaTT
