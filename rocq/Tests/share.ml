(* ** Sharing. Every value is a tree of blocks; [share] gives its number and the shared copy. A shared block has three more fields, its
   number, the round and a mark, which the extracted functions do not read. So [share] stops at the parts that are shared already.
   [forget] frees the memory and starts a new round. A block of an earlier round is copied once *)
let rec same_from (a : int array) b i = i < 0 || (Array.unsafe_get a i = Array.unsafe_get b i && same_from a b (i - 1))
module K = Hashtbl.Make (struct type t = int * int array let equal ((t, a) : t) ((u, b) : t) = t = u && Array.length a = Array.length b && same_from a b (Array.length a - 1)
  let hash ((t, a) : t) = let h = ref (t + Array.length a) in for i = 0 to Array.length a - 1 do let x = (!h lxor Array.unsafe_get a i) * 0x2545F4914F6CDD1D in h := x lxor (x lsr 32) done; !h land max_int end)
let nodes : (int * Obj.t) K.t = K.create 1000000
let count = ref 0
let round = ref 0
let mark = Obj.repr (ref 0)
let results : (string * int, Obj.t) Hashtbl.t = Hashtbl.create 1000                                   (* see [recall] *)
let forget () = K.reset nodes; Hashtbl.reset results; incr round
(* the copies of the blocks of earlier rounds *)
let moved : (int, int * Obj.t) Hashtbl.t = Hashtbl.create 1000
let forget () = forget (); Hashtbl.reset moved
let rec share (x : Obj.t) : int * Obj.t =
  if Obj.is_int x then (2 * (Obj.obj x : int) + 1, x) else begin
    let n = Obj.size x in let marked = n > 3 && Obj.field x (n - 1) == mark in
    if marked && (Obj.obj (Obj.field x (n - 2)) : int) = !round then ((Obj.obj (Obj.field x (n - 3)) : int), x) else
    if marked then let old = (Obj.obj (Obj.field x (n - 3)) : int) in
      match Hashtbl.find_opt moved old with Some r -> r | None -> let r = block x (n - 3) in Hashtbl.replace moved old r; r
    else block x n end
and block x n = let ids = Array.make n 0 in let y = Obj.new_block (Obj.tag x) (n + 3) in
    for i = 0 to n - 1 do let (k, c) = share (Obj.field x i) in ids.(i) <- k; Obj.set_field y i c done;
    let key = (Obj.tag x, ids) in
    match K.find_opt nodes key with Some r -> r | None -> incr count; let k = 2 * !count in
      Obj.set_field y n (Obj.repr k); Obj.set_field y (n + 1) (Obj.repr !round); Obj.set_field y (n + 2) mark; K.add nodes key (k, y); (k, y)
(* The end of the time or of the memory for a test comes at any point, also while a table grows, and a table that is left in that
   state loses entries. So the handlers only set [stop], and the exception is raised here, where no table is being changed *)
let stop : exn option ref = ref None
let shared (x : 'a) : int * 'a = (match !stop with Some e -> stop := None; raise e | None -> ()); let (k, y) = share (Obj.repr x) in (k, Obj.obj y)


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
(* the free variables of a part, as a set, the highest one, or -1, and as an array *)
type vars = { set : I.t; top : int; all : int array }
let vars s = { set = s; top = (if I.is_empty s then -1 else I.max_elt s); all = Array.of_seq (I.to_seq s) }
let free : vars N.t = N.create 100000
let seen = ref I.empty
let looking = ref false      (* in [free_of]: only the free variables are asked for *)
let known = ref false        (* in a part whose free variables are known: [seen] is not needed *)
let forget () = forget (); N.reset free
let add m s = if !known then () else if m = 0 then (if I.is_empty !seen then seen := s else seen := I.union s !seen) else seen := I.union (I.map (fun n -> n - m) s) !seen
(* the memory that the next traversal uses, if it is a function that is applied often *)
let table_for : (int * Obj.t N.t) option ref = ref None
(* Weakenings. Below m binders only the variables from m on are changed. So the result is the same for each m with the same variables
   from m on, and it is kept for the highest such m. If all free variables are changed, then the result is the same part in another
   place, and all places of a part are known together: [family] has the number of the family of a part, and [places] the part of a
   family whose lowest free variable is n *)
let weakening : int option ref = ref None
let cut m v = let n = Array.length v.all in let rec go i = if i = n then m else if v.all.(i) >= m then v.all.(i) else go (i + 1) in go 0
let family : int N.t = N.create 100000
let places : Obj.t N.t = N.create 100000
let place f n = if n < -1024 || n >= 15360 then failwith "more than 15359 variables" else (f lsl 14) lor (n + 1024)
(* Substitutions and the other renamings. The result for a part depends only on the terms for its free variables. So it is kept in
   [subs] under the key of the part and the numbers of these terms, also for other substitutions and below other binders. [image]
   has the number of the term for the variable n below m binders, in the traversal that is running *)
let subs : Obj.t K.t = K.create 100000
let image : (int -> int -> int) ref = ref (fun _ -> failwith "image")
let sub_key kind m k v = (key kind 0 k, Array.map (!image m) v.all)
let forget () = forget (); K.reset subs; N.reset family; N.reset places
(* after an exception, such as the end of the time for a test *)
let reset () = stop := None; seen := I.empty; looking := false; known := false; table_for := None; weakening := None
let traversal at_var up go f x =
  let outer = !seen and outer_known = !known and outer_image = !image and outer_weakening = !weakening in
  let numbers : int N.t = N.create 16 and below : (int, 'f) Hashtbl.t = Hashtbl.create 8 in
  let at m n = let i = (n lsl 10) lor m in
    match N.find_opt numbers i with Some k -> k
    | None -> let k = fst (shared (at_var (Hashtbl.find below m) n)) in N.add numbers i k; k in
  let up' k (m, f) = let m = m + k in (m, match Hashtbl.find_opt below m with Some f -> f | None -> let f = up k f in Hashtbl.add below m f; f) in
  Hashtbl.add below 0 f;
  let table = (match !table_for with Some (n, t) -> weakening := Some n; t | None -> weakening := None; N.create 64) in
  seen := I.empty; known := false; image := at; table_for := None;
  let back () = seen := outer; known := outer_known; image := outer_image; weakening := outer_weakening in
  let y = (try go table (fun (m, f) n -> add 0 (I.singleton (n - m)); at_var f n) up' (0, f) x with e -> back (); raise e) in
  back (); y
let memo table kind ((m, _) as f) x go = let (k, x) = shared x in
  match N.find_opt free (key kind 0 k) with
  | Some v when !looking || v.top < m -> add m v.set; Obj.obj (Obj.repr x)
  | Some v -> add m v.set;
    let work () = let outer = !known in known := true; let r = (try shared (go f x) with e -> known := outer; raise e) in known := outer; r in
    (match !weakening with
    | Some n when m <= v.all.(0) ->
      let id = key kind 0 k and low = v.all.(0) in
      let c = (match N.find_opt family id with Some c -> c | None -> N.add family id id; N.add places (place id low) (Obj.repr x); id) in
      (match N.find_opt places (place c (low + n)) with Some y -> Obj.obj y
      | None -> let (l, y) = work () in N.add places (place c (low + n)) (Obj.repr y);
          let l = key kind 0 l in
          (match N.find_opt family l with Some d -> N.replace family id d; N.replace places (place d low) (Obj.repr x) | None -> N.add family l c); y)
    | _ -> let i = key kind (if !weakening <> None then cut m v else m) k in
      match N.find_opt table i with Some y -> Obj.obj y
      | None ->
        let y = (if !weakening <> None then snd (work ()) else let j = sub_key kind m k v in
          match K.find_opt subs j with Some y -> Obj.obj y | None -> let (_, y) = work () in K.replace subs j (Obj.repr y); y) in
        N.add table i (Obj.repr y); y)
  | None ->      (* the first time: its free variables are found as well *)
    let outer = !seen and outer_known = !known in seen := I.empty; known := false;
    let back () = seen := outer; known := outer_known in
    let (_, y) = (try shared (go f x) with e -> back (); raise e) in
    let v = vars (I.filter (fun n -> n >= 0) (I.map (fun n -> n + m) !seen)) in N.replace free (key kind 0 k) v;
    back (); add m v.set; N.replace table (key kind (if !weakening <> None then cut m v else m) k) (Obj.repr y); y
(* the memories of the renamings that lower or raise the variables by n *)
let shifts : (int, Obj.t N.t) Hashtbl.t = Hashtbl.create 100
let forget () = forget (); Hashtbl.reset shifts
let shift n = table_for := Some (n, match Hashtbl.find_opt shifts n with Some t -> t | None -> let t = N.create 1000 in Hashtbl.replace shifts n t; t)
(* the free variables of x *)
let free_of kind traverse x = let (k, x) = shared x in
  match N.find_opt free (key kind 0 k) with Some v -> v.set
  | None -> looking := true; (try ignore (traverse x) with e -> looking := false; raise e); looking := false; (N.find free (key kind 0 k)).set
(* the result of a function of the kernel, computed once for the same arguments *)
let recall name x f = let (k, _) = shared x in
  match Hashtbl.find_opt results (name, k) with Some y -> Obj.obj y
  | None -> let (_, y) = shared (f ()) in Hashtbl.replace results (name, k) (Obj.repr y); y
