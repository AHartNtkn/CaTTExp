(* ** Sharing. Every value is a tree of blocks; [share] gives its number and the shared copy. A shared block has three more fields, its
   number, the round and a mark, which the extracted functions do not read. So [share] stops at the parts that are shared already.
   [forget] frees the memory and starts a new round. A block of an earlier round is copied as if it were not shared *)
module K = Hashtbl.Make (struct type t = int * int array let equal (a : t) b = a = b
  let hash (t, a) = Array.fold_left (fun h x -> (h * 1000003) lxor x) t a land max_int end)
let nodes : (int * Obj.t) K.t = K.create 1000000
let count = ref 0
let round = ref 0
let mark = Obj.repr (ref 0)
let results : (string * int, Obj.t) Hashtbl.t = Hashtbl.create 1000                                   (* see [recall] *)
let forget () = K.reset nodes; Hashtbl.reset results; incr round
let rec share (x : Obj.t) : int * Obj.t =
  if Obj.is_int x then (2 * (Obj.obj x : int) + 1, x) else begin
    let n = Obj.size x in let marked = n > 3 && Obj.field x (n - 1) == mark in
    if marked && (Obj.obj (Obj.field x (n - 2)) : int) = !round then ((Obj.obj (Obj.field x (n - 3)) : int), x) else begin
    let n = if marked then n - 3 else n in let ids = Array.make n 0 in let y = Obj.new_block (Obj.tag x) (n + 3) in
    for i = 0 to n - 1 do let (k, c) = share (Obj.field x i) in ids.(i) <- k; Obj.set_field y i c done;
    let key = (Obj.tag x, ids) in
    match K.find_opt nodes key with Some r -> r | None -> incr count; let k = 2 * !count in
      Obj.set_field y n (Obj.repr k); Obj.set_field y (n + 1) (Obj.repr !round); Obj.set_field y (n + 2) mark; K.add nodes key (k, y); (k, y) end end
let shared (x : 'a) : int * 'a = let (k, y) = share (Obj.repr x) in (k, Obj.obj y)


let equal x y = x == y || fst (shared x) = fst (shared y)
(* the equality of types and of terms. replay.ml puts the coherences in them in a chosen order first *)
let order_ty : (Obj.t -> Obj.t) ref = ref Fun.id and order_tm : (Obj.t -> Obj.t) ref = ref Fun.id
let equal_in order x y = equal x y || equal (!order (Obj.repr x)) (!order (Obj.repr y))

(* A traversal of terms with a memory: the result for a part of a term is computed once for each number of binders above it *)
let traversal at_var up go f x =
  go (Hashtbl.create 64) (fun (_, f) n -> at_var f n) (fun k (m, f) -> (m + k, up k f)) (0, f) x
let memo table kind ((m, _) as f) x go = let (k, x) = shared x in
  match Hashtbl.find_opt table (kind, m, k) with Some y -> Obj.obj y
  | None -> let (_, y) = shared (go f x) in Hashtbl.add table (kind, m, k) (Obj.repr y); y
(* the result of a function of the kernel, computed once for the same arguments *)
let recall name x f = let (k, _) = shared x in
  match Hashtbl.find_opt results (name, k) with Some y -> Obj.obj y
  | None -> let (_, y) = shared (f ()) in Hashtbl.replace results (name, k) (Obj.repr y); y
