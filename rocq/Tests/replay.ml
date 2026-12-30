(* Runs the Rocq table on the items that kcheck exports (checker/src/rexport.rs has the format).

     replay FILE…      one line for each file, and one for each item with another verdict than that of kcheck

   LIMIT is the time for one item in seconds, MEM the memory in GB, ONLY a list of names, with commas, of the items to run, KNOWN a file with the items where the two kernels are known to differ, and SHOW and
   DEPTH print more of a difference. SIDE_FUEL sets the budget for the extracted side checks *)
open Kernel
open Share
open Run

(* ** The order of the entries in a coherence. The checker and the table name the same composite by coherences that can differ in the
   order of their context, and the table itself uses two orders for some composites. So two types are the same here if they are the
   same after the context of every coherence in them is put into a chosen order. [normal] does this: the chosen order is the first
   one that is met *)
let id x = fst (shared x)
let permute p s = let s = Array.of_list (List.rev s) in let r = Array.make (Array.length s) (Var 0) in
  Array.iteri (fun i t -> r.(p.(i)) <- t) s; List.rev (Array.to_list r)
let rec tm_eq m t u = match t, u with
  | Var a, Var b -> m a = b
  | Coh (d, a, s), Coh (d', a', s') -> id d = id d' && id a = id a' && List.length s = List.length s' && List.for_all2 (tm_eq m) s s'
  | _ -> false
and ty_eq m a b = match a, b with
  | Star, Star -> true | Maps (x, z), Maps (x', z') -> List.length x = List.length x' && List.for_all2 (tm_eq m) x x' && tm_eq m z z'
  | Cell (k, g, a, t, u), Cell (k', g', a', t', u') -> k = k' && g = g' && ty_eq m a a' && tm_eq m t t' && tm_eq m u u' | _ -> false
(* a bijection of the entries that takes (d, a) to (d', a'), with levels *)
let bijection d a d' a' =
  let n = List.length d in if n <> List.length d' then None else begin
    let e = Array.of_list (List.rev d) and e' = Array.of_list (List.rev d') in
    let to_ = Array.make n (-1) and used = Array.make n false in
    (* the entry i of d, at the place j: its type has indices relative to i, and to j *)
    let rec go i = if i = n then ty_eq (fun x -> n - 1 - to_.(n - 1 - x)) a a' else
      let rec at j = j < n && ((not used.(j) && (let ok = ty_eq (fun x -> let l = to_.(i - 1 - x) in if l < j then j - 1 - l else -1) e.(i) e'.(j) in
        ok && begin to_.(i) <- j; used.(j) <- true; go (i + 1) || (used.(j) <- false; to_.(i) <- -1; false) end)) || at (j + 1)) in at 0 in
    if go 0 then Some to_ else None end
(* what does not depend on the order *)
let rec shape = function Star -> [] | Maps (xs, _) -> [List.length xs] | Cell (k, g, a, _, _) -> (if k = To then 1 else 2) :: g :: shape a
let chosen : (int list list, (ty list * ty) list) Hashtbl.t = Hashtbl.create 1000
let orders : (int, ty list * ty * int array) Hashtbl.t = Hashtbl.create 1000      (* the chosen context and type, and where each argument goes *)
let order d a = let k = id (d, a) in match Hashtbl.find_opt orders k with Some r -> r | None ->
  let key = shape a :: List.sort compare (List.map shape d) in
  let l = Option.value (Hashtbl.find_opt chosen key) ~default:[] in
  let r = match List.find_map (fun (d', a') -> Option.map (fun p -> (d', a', p)) (bijection d a d' a')) l with Some r -> r
    | None -> Hashtbl.replace chosen key ((d, a) :: l); (d, a, Array.init (List.length d) Fun.id) in
  Hashtbl.replace orders k r; r
let memo f = let h = Hashtbl.create 10000 in fun x -> let (k, x) = shared x in
  match Hashtbl.find_opt h k with Some y -> y | None -> let y = snd (shared (f x)) in Hashtbl.replace h k y; y
let tms : (tm -> tm) ref = ref Fun.id and tys : (ty -> ty) ref = ref Fun.id
let tm t = !tms t and ty a = !tys a
let list = List.map tm and pairs = List.map (fun (x, y) -> (tm x, tm y))
let rec tel = function
  | EPt (b, g, a, u) -> EPt (b, g, ty a, tm u) | ELift (p, s) -> ELift (sg p, list s) | EMor (p, s) -> EMor (sg p, list s)
  | EArr (x, y, a, b, p, q, r) -> EArr (list x, list y, tm a, pairs b, tm p, tm q, tm r) | ERes (b, a, c, w, t) -> ERes (b, tm a, tm c, list w, tm t)
and motive = function
  | Ordinary_motive e -> Ordinary_motive (tel e)
  | Family_motive (p, s, sources, d, f, g) ->
      Family_motive (sg p, list s, list sources, d, motive_value f, motive_value g)
and motive_value = function
  | Motive_direct w -> Motive_direct (value w)
  | Motive_after (w, f) -> Motive_after (value w, tm f)
and sg (Sg (d, es)) = Sg (d, List.map entry es)
and entry = function
  | Proj t -> Proj (tm t) | Field (a, r) -> Field (ty a, r) | Over t -> Over (tm t)
  | Carrier | El _ as e -> e
  | Over_value (w, r) -> Over_value (value w, r) | Over_value_first (w, r) -> Over_value_first (value w, r)
  | Over_cell (w, c, i, r) -> Over_cell (tm w, tm c, list i, r) | Over_cell_first (w, r) -> Over_cell_first (tm w, r)
  | Star_cell (k, f, g, r, bs) -> Star_cell (k, value f, value g, r, pairs bs) | Star_cell_first (f, g, r, bs) -> Star_cell_first (value f, value g, r, pairs bs)
and value = function
  | Pulled (s, t, n, f) -> Pulled (tm s, tm t, tm n, family f) | Itself (n, f) -> Itself (tm n, family f) | Structure (z, p) -> Structure (tm z, sg p)
and family = function Fam (v, s, g) -> Fam (v, s, list g) | Val w -> Val (value w)
let normal_tm = function
  | Var n -> Var n
  | Coh (d, a, s) -> let (d, a, p) = order (snd (shared (List.map ty d))) (ty a) in Coh (d, a, permute p (list s))
  | Op (h, s) -> Op (h, list s)
  | Con (e, c, p, s) -> Con (motive e, ty c, tm p, list s) | Conb (e, c, p) -> Conb (motive e, ty c, tm p)
  | Inv (b, g, a, x, y, t, s, s', l, r) -> Inv (b, g, ty a, tm x, tm y, tm t, tm s, tm s', tm l, tm r)
  | Gen (p, i) -> Gen (sg p, i) | Lft (p, s, i) -> Lft (sg p, list s, i)
  | Arr (x, y, a, b, p, q, r, i) -> Arr (list x, list y, tm a, pairs b, tm p, tm q, tm r, i)
  | Res (b, a, c, w, t, i) -> Res (b, tm a, tm c, list w, tm t, i)
let normal_ty = function
  | Star -> Star | Maps (xs, z) -> Maps (list xs, tm z) | Cell (k, g, a, t, u) -> Cell (k, g, ty a, tm t, tm u)
let () = tms := memo normal_tm; tys := memo normal_ty;
  same := (fun a b -> id a = id b || id (ty a) = id (ty b));
  (* the program also compares terms to find a family in the context: these equalities are the same up to that order *)
  order_ty := (fun x -> Obj.repr (ty (Obj.obj x))); order_tm := (fun x -> Obj.repr (tm (Obj.obj x)))
(* the composite of two maps is in the arguments of X.N, which the table compares with what it writes *)
let composite = match thenm (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) with Coh (d, a, _) -> snd (shared (d, a)) | _ -> failwith "thenm"
let coh d a s = let (d', a') = composite in
  if id (d, a) = id (d', a') then Coh (d, a, s) else match bijection d a d' a' with Some p -> Coh (d', a', permute p s) | None -> Coh (d, a, s)

(* ** Reading *)
type node = T of tm | Y of ty | S of sg | F of family | W of value
(* a definition is an opaque one, and the later items name it by its symbol *)
type item = Accepted of string * ty list * tm * ty | Refused of string * ty list * tm * ty | Definition of string * ty list * tm * ty
let read file : item list =
  let nodes = ref (Array.make 1024 (Y Star)) and count = ref 0 in
  let add x = if !count = Array.length !nodes then nodes := Array.append !nodes !nodes; !nodes.(!count) <- x; incr count in
  let int = int_of_string in
  let tm s = match !nodes.(int s) with T t -> t | _ -> failwith "a term is expected" in
  let ty s = match !nodes.(int s) with Y a -> a | _ -> failwith "a type is expected" in
  let sg s = match !nodes.(int s) with S p -> p | _ -> failwith "a signature is expected" in
  let fam s = match !nodes.(int s) with F f -> f | _ -> failwith "a family is expected" in
  let value s = match !nodes.(int s) with W w -> w | _ -> failwith "a term of ⋆ is expected" in
  let tms l = List.rev_map tm l in      (* the last one first *)
  let put_tm t = add (T (snd (shared t))) and put_ty a = add (Y (snd (shared a))) in
  let rec split n l = if n = 0 then ([], l) else match l with x :: l -> let (a, b) = split (n - 1) l in (x :: a, b) | [] -> failwith "too short" in
  let pair s = match String.split_on_char '/' s with [a; b] -> (a, b) | _ -> failwith "a pair is expected" in
  let motive_endpoint s = match pair s with
    | w, "-" -> Motive_direct (value w)
    | w, f -> Motive_after (value w, tm f) in
  let inputs a = match a with Maps (xs, z) -> (xs, z) | _ -> failwith "a multimap is expected" in
  (* the arguments of (arrow): its telescope has the same ones *)
  let arrow t g p q r = let h = view (ty t) in let (xs, a) = match h.base_of with Some b -> b | None -> failwith "(arrow) at an object" in
    let (l, rest) = split (int g) xs in (l, List.tl rest, a, List.map (fun ((_, s), t) -> (s, t)) h.faces, tm p, tm q, tm r) in
  let residual lf t = let (xs, c) = inputs (ty t) in
    if lf = "l" then (true, List.hd xs, c, List.tl xs) else let (w, a) = split (List.length xs - 1) xs in (false, List.hd a, c, w) in
  let con e c p s = put_tm (Con (Ordinary_motive e, ty c, tm p, tms s)) and conb e c p = put_tm (Conb (Ordinary_motive e, ty c, tm p)) in
  let items = ref [] in
  let line s = match String.split_on_char ' ' s with
    | ["file"] -> ()
    | "v" :: [n] -> put_tm (Var (int n))
    | "c" :: k :: l -> let (d, l) = split (int k) l in put_tm (coh (List.rev_map ty d) (ty (List.hd l)) (tms (List.tl l)))
    | ["i"; b; g; a; x; y; t; s; l; s'; r] -> put_tm (Inv (b = "1", int g, ty a, tm x, tm y, tm t, tm s, tm s', tm l, tm r))
    | "o" :: h :: l -> put_tm (Op (int h, tms l))
    | ["g"; p; i] -> put_tm (Gen (sg p, int i))
    | "l" :: p :: i :: l -> put_tm (Lft (sg p, tms l, int i))
    | ("n" | "u" as k) :: p :: c :: n :: l -> let (s, l) = split (int n) l in
        con (if k = "n" then EMor (sg p, tms s) else ELift (sg p, tms s)) c (List.hd l) (List.tl l)
    | ("N" | "U" as k) :: p :: c :: n :: l -> let (s, l) = split (int n) l in
        conb (if k = "N" then EMor (sg p, tms s) else ELift (sg p, tms s)) c (List.hd l)
    | ("nv" | "Nv" as k) :: p :: c :: source :: left :: right :: n :: l ->
        let (s, l) = split (int n) l in
        let left = motive_endpoint left and right = motive_endpoint right in
        (* kcheck does not write the orientation. Two structures over a core allow any, and the table writes this one *)
        let structure = function Motive_direct (Structure _) | Motive_after (Structure _, _) -> true | _ -> false in
        let d = if structure left && structure right then Some (Cocart, After) else None in
        let motive = Family_motive (sg p, tms s, [tm source], d, left, right) in
        (match k, l with
         | "nv", pt :: args -> put_tm (Con (motive, ty c, tm pt, tms args))
         | "Nv", [pt] -> put_tm (Conb (motive, ty c, tm pt))
         | _ -> failwith "incorrect family contraction arguments")
    | ["a"; i; t; g; p; q; r] -> let (xs, ys, a, bs, p, q, r) = arrow t g p q r in put_tm (Arr (xs, ys, a, bs, p, q, r, int i))
    | ("q" | "Q" as k) :: t :: g :: p :: q :: r :: c :: x :: l -> let (xs, ys, a, bs, p, q, r) = arrow t g p q r in
        let e = EArr (xs, ys, a, bs, p, q, r) in if k = "q" then con e c x l else conb e c x
    | ["r"; lf; i; t; x] -> let (b, a, c, w) = residual lf t in put_tm (Res (b, a, c, w, tm x, int i))
    | ("z" | "Z" as k) :: lf :: t :: x :: c :: p :: l -> let (b, a, c0, w) = residual lf t in
        let e = ERes (b, a, c0, w, tm x) in if k = "z" then con e c p l else conb e c p
    | "d" :: l :: g :: t :: u :: c :: p :: s -> con (EPt (l = "1", int g, ty t, tm u)) c p s
    | ["D"; l; g; t; u; c; p] -> conb (EPt (l = "1", int g, ty t, tm u)) c p
    | "f" :: v :: s :: l -> add (F (Fam ((if v = "cart" then Cart else Cocart), (if s = "before" then Before else After), tms l)))
    | ["p"; s; t; n; f] -> add (W (Pulled (tm s, tm t, tm n, fam f))) | ["h"; n; f] -> add (W (Itself (tm n, fam f)))
    | ["st"; z; p] -> add (W (Structure (tm z, sg p))) | ["fw"; w] -> add (F (Val (value w)))
    | [("tensor" | "pair" as k); x; y] -> put_tm (Gen (tensor_sg (tm x) (tm y), if k = "tensor" then 0 else 1))
    | [("lres" | "rres" | "evl" | "evr" as k); a; c] ->
        put_tm (Gen (res_sg (k = "lres" || k = "evl") (tm a) (tm c), if k = "lres" || k = "rres" then 0 else 1))
    | "w" :: a :: f :: l ->         put_tm (whisk (List.map (fun s -> if s = "-" then None else let (b, g) = pair s in Some (fst (inputs (ty b)), tm g)) l) None { hom_of = view (ty a); term = tm f }).term
    | ["x"; n; a; f; b; c] -> let (xs, z) = inputs (ty a) in let (l, r) = split (int n) xs in
        put_tm (whisk [] (Some { left_ins = l; right_ins = List.tl r; new_out = z; post_map = tm f }) { hom_of = view (ty b); term = tm c }).term
    | ["y"; a; c; k; j; x; y; e] ->
        put_tm (at_arrow { i_ob = tm j; i_0 = tm x; i_1 = tm y; i_i = tm e; i_at = int k } { hom_of = view (ty a); term = tm c }).term
    | ["*"] -> put_ty Star
    | "m" :: z :: l -> put_ty (Maps (List.map tm l, tm z))
    | [("t" | "e" as k); g; a; x; y] -> put_ty (Cell ((if k = "t" then To else Eq), int g, ty a, tm x, tm y))
    | "S" :: d :: l ->
        let part n = if n = "-" then None else Some (int n) and commas f s = if s = "" then [] else List.map f (String.split_on_char ',' s) in
        let cells = commas (fun s -> match String.split_on_char ':' s with [x; y] -> (tm x, tm y) | _ -> failwith "a pair is expected") in
        let entry es s = match String.split_on_char '/' s with
          | ["E"; v; s] -> El ((if v = "cart" then Cart else Cocart), (if s = "before" then Before else After)) :: es
          | ["W"; w; r] -> Over_value (value w, part r) :: es | ["W1"; w; r] -> Over_value_first (value w, part r) :: es
          | ["C"; w; c; i; r] -> Over_cell (tm w, tm c, List.rev (commas tm i), part r) :: es | ["C1"; w; r] -> Over_cell_first (tm w, part r) :: es
          | ["T"; k; f; g; r; bs] -> Star_cell ((if k = "e" then Eq else To), value f, value g, part r, cells bs) :: es
          | ["T1"; f; g; r; bs] -> Star_cell_first (value f, value g, part r, cells bs) :: es
          (* a field with the parts recorded with its sources, kept from the elaboration *)
          | ["F"; x; r] -> Field (ty x, commas part r) :: es
          | _ -> record es (if s = "X" then Carrier else let (k, x) = pair s in
          match k with "P" -> Proj (tm x) | "V" -> Over (tm x) | _ -> Field (ty x, [])) :: es in
        add (S (snd (shared (Sg ((if d = "first" then First else Last), List.fold_left entry [] l)))))
    | "K" :: name :: t :: a :: g -> items := Accepted (name, List.rev_map ty g, tm t, ty a) :: !items
    | "O" :: name :: t :: a :: g -> items := Definition (name, List.rev_map ty g, tm t, ty a) :: !items
    | "R" :: name :: t :: a :: g -> items := Refused (name, List.rev_map ty g, tm t, ty a) :: !items
    | _ -> failwith ("not a line of an export: " ^ s) in
  let ic = open_in file in
  (try while true do line (input_line ic) done with End_of_file -> close_in ic); List.rev !items

(* ** Verdicts *)
let limit = try int_of_string (Sys.getenv "LIMIT") with Not_found -> 20
let max_words = (try int_of_string (Sys.getenv "MEM") with Not_found -> 3) * 134_000_000      (* MEM is the limit in GB: some items need more for the types that the table writes *)
type nonacceptance = Refusal of Run.error | No_answer | Side_budget_exhausted
let side_fuel = configured_side_fuel ()
exception Full
(* the words that the file itself needs, once it is read. The limit is for the memory above them, and it does not hold while a file is read *)
let file_words : int option ref = ref None
(* frees the memory. It is also needed after an exception of the system, which can leave a table without some of its entries *)
let clear () = Hashtbl.reset known; reset (); forget (); Gc.compact ()
(* an item for which the memory is full is tried once more, without the results of the items before it *)
let rec verdict ?(again = false) g t a =
  reset ();
  ignore (Unix.alarm limit);
  let run = run ~side_fuel in
  let r = (try run (J_ctx g); run (J_ty (g, a)); run (J_tm (g, t, a)); Some (Ok ()) with
    Bad e -> Some (Error (Refusal e))
    | Exhausted -> Some (Error Side_budget_exhausted)
    | Full when not again -> None
    | Slow | Full -> Some (Error No_answer)
    | Stack_overflow | Out_of_memory -> clear (); Some (Error No_answer)) in
  ignore (Unix.alarm 0);
  match r with Some r -> r | None -> clear (); verdict ~again:true g t a
let only = Option.map (String.split_on_char ',') (Sys.getenv_opt "ONLY")
let chosen_items = match only with None -> Fun.id | Some l -> List.filter (function Accepted (n, _, _, _) | Refused (n, _, _, _) -> List.mem n l | Definition _ -> true)
let first_line s = List.hd (String.split_on_char '\n' s)
(* the items where the two kernels are known to differ: a name and the reason on each line of the file KNOWN *)
let differs : (string * string) list = match Sys.getenv_opt "KNOWN" with None -> [] | Some f ->
  let ic = open_in f in let rec go l = match input_line ic with
    | "" -> go l | s when s.[0] = '#' -> go l
    | s -> let i = String.index s ' ' in go ((String.sub s 0 i, String.trim (String.sub s i (String.length s - i))) :: l)
    | exception End_of_file -> close_in ic; l in go []
let run_file file =
  Hashtbl.reset known;
  let t0 = Unix.gettimeofday () in
  let good = ref 0 and controls = ref 0 and listed = ref 0 and bad = ref [] and undecided = ref [] and exhausted = ref [] in
  let agrees count name = if List.mem_assoc name differs then bad := (name, "agrees, and is listed as an item where the kernels differ") :: !bad else incr count in
  let fail name e = if List.mem_assoc name differs then incr listed else bad := (name, e) :: !bad in
  definitions := [];
  let rec check = function
    | Definition (name, g, t, a) ->      (* its body is not a variable (§10) *)
        (match t with Var _ -> fail name "the body of a definition is a variable" | _ -> check (Accepted (name, g, t, a)));
        definitions := !definitions @ [{ arity = g; result = a; body = t }]
    | Accepted (name, g, t, a) -> (match verdict g t a with
        | Ok () -> agrees good name
        | Error No_answer -> undecided := name :: !undecided
        | Error Side_budget_exhausted -> exhausted := name :: !exhausted
        | Error (Refusal e) -> fail name (show e));
        if only <> None then Printf.printf "  %s: %.1fs, %d MB\n%!" name (Unix.gettimeofday () -. t0) ((Gc.quick_stat ()).Gc.heap_words / 131072)
    | Refused (name, g, t, a) -> (match verdict g t a with
        | Ok () -> fail name "accepted, and kcheck refuses it"
        | Error No_answer -> undecided := name :: !undecided
        | Error Side_budget_exhausted -> exhausted := name :: !exhausted
        | Error (Refusal e) -> agrees controls name; if Sys.getenv_opt "SHOW" <> None then Printf.printf "  refused, as by kcheck, %s: %s\n" name (show e)) in
  file_words := None;
  let items = chosen_items (read file) in
  file_words := Some (if (Gc.quick_stat ()).Gc.heap_words < max_words / 2 then 0 else (Gc.compact (); (Gc.quick_stat ()).Gc.heap_words));
  List.iter check items;
  List.iter (fun (name, e) -> Printf.printf "  %s: %s\n" name (if Sys.getenv_opt "SHOW" <> None then e else first_line e)) (List.rev !bad);
  if !exhausted <> [] then
    Printf.printf "  signature side check ran out of fuel at %d: %s\n" side_fuel (String.concat " " (List.rev !exhausted));
  if !undecided <> [] then Printf.printf "  no answer within %d s: %s\n" limit (String.concat " " (List.rev !undecided));
  Printf.printf "%s: %d items accepted by both, %d refused by both, %d known differences, %d without an answer, %d with another verdict (%.1fs)\n%!"
    (Filename.basename file) !good !controls !listed (List.length !undecided + List.length !exhausted) (List.length !bad) (Unix.gettimeofday () -. t0);
  !bad = []
let () =
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> Share.stop := Some Slow));
  ignore (Gc.create_alarm (fun () -> match !file_words with
    | Some base when (Gc.quick_stat ()).Gc.heap_words > base + max_words -> stop := Some Full
    | _ -> ()));
  (match Sys.getenv_opt "DEPTH" with Some d -> pd := int_of_string d | None -> ());
  let ok = List.map run_file (List.tl (Array.to_list Sys.argv)) in
  if not (List.for_all Fun.id ok) then exit 1
