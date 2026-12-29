(* ** Sharing. Every value is a tree of blocks; [share] gives its number and the shared copy. A shared block has three more fields, its
   number, the round and a mark, which the extracted functions do not read. So [share] stops at the parts that are shared already.
   [forget] frees the memory and starts a new round. A block of an earlier round is copied as if it were not shared *)
let rec same_from (a : int array) b i = i < 0 || (Array.unsafe_get a i = Array.unsafe_get b i && same_from a b (i - 1))
module K = Hashtbl.Make (struct type t = int * int array let equal ((t, a) : t) ((u, b) : t) = t = u && Array.length a = Array.length b && same_from a b (Array.length a - 1)
  let hash ((t, a) : t) = let h = ref (t + Array.length a) in for i = 0 to Array.length a - 1 do let x = (!h lxor Array.unsafe_get a i) * 0x2545F4914F6CDD1D in h := x lxor (x lsr 32) done; !h land max_int end)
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

(* A traversal of terms with a memory: the result for a part of a term is computed once for each number of binders above it. All the
   traversals of the kernel are renamings and substitutions, which leave a variable that is bound inside the term alone. So a part
   without a free variable of the whole term is not changed, and is not entered. [free] has the free variables of a part, seen from
   it. [seen] collects those of the part that is being traversed, seen from the top: the variable n below m binders is n - m *)
module I = Set.Make (Int)
(* tables with one number as the key: the part, the number of binders and the kind of the part *)
module N = Hashtbl.Make (struct type t = int let equal (a : int) b = a = b let hash a = (let h = a * 0x9E3779B97F4A7C1 in h lxor (h lsr 31)) land max_int end)
let code = function "ty" -> 0 | "tm" -> 1 | "tel" -> 2 | "sg" -> 3 | "entry" -> 4 | "value" -> 5 | "fam" -> 6 | "motive" -> 7 | "motive_value" -> 8 | _ -> failwith "kind"
let key kind m k = if m > 1023 then failwith "more than 1023 binders" else ((k lsl 10) lor m) lsl 4 lor code kind
let free : I.t N.t = N.create 100000
let seen = ref I.empty
let looking = ref false      (* in [free_of]: only the free variables are asked for *)
let forget () = forget (); N.reset free
let add m s = if m = 0 then (if I.is_empty !seen then seen := s else seen := I.union s !seen) else seen := I.union (I.map (fun n -> n - m) s) !seen
(* the memory that the next traversal uses, if it is a function that is applied often *)
let table_for : Obj.t N.t option ref = ref None
(* after an exception that can come at any time, such as the end of the time for a test *)
let reset () = seen := I.empty; looking := false; table_for := None
let traversal at_var up go f x =
  let outer = !seen in seen := I.empty;
  let y = go (match !table_for with Some t -> table_for := None; t | None -> N.create 64) (fun (m, f) n -> seen := I.add (n - m) !seen; at_var f n) (fun k (m, f) -> (m + k, up k f)) (0, f) x in
  seen := outer; y
let memo table kind ((m, _) as f) x go = let (k, x) = shared x in
  match N.find_opt free (key kind 0 k) with
  | Some s when !looking || I.is_empty s || I.max_elt s < m -> add m s; Obj.obj (Obj.repr x)
  | known -> match N.find_opt table (key kind m k) with
    | Some y -> Option.iter (add m) known; Obj.obj y
    | None -> let outer = !seen in seen := I.empty;
        let (_, y) = (try shared (go f x) with e -> seen := outer; raise e) in
        let s = match known with Some s -> s | None -> let s = I.filter (fun n -> n >= 0) (I.map (fun n -> n + m) !seen) in N.replace free (key kind 0 k) s; s in
        seen := outer; add m s; N.add table (key kind m k) (Obj.repr y); y
(* the memories of the renamings that lower or raise the variables by n *)
let shifts : (int, Obj.t N.t) Hashtbl.t = Hashtbl.create 100
let forget () = forget (); Hashtbl.reset shifts
let shift n = table_for := Some (match Hashtbl.find_opt shifts n with Some t -> t | None -> let t = N.create 1000 in Hashtbl.replace shifts n t; t)
(* the free variables of x *)
let free_of kind traverse x = let (k, x) = shared x in
  match N.find_opt free (key kind 0 k) with Some s -> s
  | None -> looking := true; (try ignore (traverse x) with e -> looking := false; raise e); looking := false; N.find free (key kind 0 k)
(* the result of a function of the kernel, computed once for the same arguments *)
let recall name x f = let (k, _) = shared x in
  match Hashtbl.find_opt results (name, k) with Some y -> Obj.obj y
  | None -> let (_, y) = shared (f ()) in Hashtbl.replace results (name, k) (Obj.repr y); y
