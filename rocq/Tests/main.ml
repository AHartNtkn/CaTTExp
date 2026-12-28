(* The checker of Checker/Check.v over the extracted table, with a memory: a judgment is checked once. Terms are stored with maximal
   sharing, so that a judgment is known by the number of its term.

     main            the groups of tests, with the total time of each group. Exits with 1 if a verdict is wrong
     main slow       the slow groups
     main one G I    the test I of the group G, with the first difference of the types if it fails. "slow" may stand before "one" *)
open Kernel

(* ** Sharing. Every value is a tree of blocks; [share] gives its number and the shared copy. A shared block has two more fields, its
   number and a mark, which the extracted functions do not read. So [share] stops at the parts that are shared already *)
module K = Hashtbl.Make (struct type t = int * int array let equal (a : t) b = a = b
  let hash (t, a) = Array.fold_left (fun h x -> (h * 1000003) lxor x) t a land max_int end)
let nodes : (int * Obj.t) K.t = K.create 1000000
let count = ref 0
let mark = Obj.repr (ref 0)
let rec share (x : Obj.t) : int * Obj.t =
  if Obj.is_int x then (2 * (Obj.obj x : int) + 1, x) else begin
    let n = Obj.size x in if n > 2 && Obj.field x (n - 1) == mark then ((Obj.obj (Obj.field x (n - 2)) : int), x) else begin
    let ids = Array.make n 0 in let y = Obj.new_block (Obj.tag x) (n + 2) in
    for i = 0 to n - 1 do let (k, c) = share (Obj.field x i) in ids.(i) <- k; Obj.set_field y i c done;
    let key = (Obj.tag x, ids) in
    match K.find_opt nodes key with Some r -> r | None -> incr count; let k = 2 * !count in
      Obj.set_field y n (Obj.repr k); Obj.set_field y (n + 1) mark; K.add nodes key (k, y); (k, y) end end
let shared (x : 'a) : int * 'a = let (k, y) = share (Obj.repr x) in (k, Obj.obj y)

(* ** The checker *)
type error = No_rule of judgment | Other_type of tm * ty * ty | Side_fails of judgment
exception Bad of error
exception Slow
let known : (int, unit) Hashtbl.t = Hashtbl.create 100000
let rec run (j : judgment) : unit =
  let (k, j) = shared j in
  if not (Hashtbl.mem known k) then begin
    (match j with
    | J_ctx [] -> () | J_ctx (a :: g) -> run (J_ty (g, a))
    | J_ty (g, Star) -> run (J_ctx g)
    | J_ty (g, Maps (xs, z)) -> run (J_ctx g); List.iter (fun x -> run (J_tm (g, x, Star))) (z :: xs)
    | J_ty (g, Cell (k, n, b, t, u)) -> List.iter run [J_ty (g, b); J_tm (g, t, b); J_tm (g, u, b); J_side (S_gap (k, n, b))]
    | J_tm (g, t, a) -> (match rule_tm [] g t with None -> raise (Bad (No_rule j))
       | Some (ps, b) -> if fst (shared a) <> fst (shared b) then raise (Bad (Other_type (t, b, a))); List.iter run ps)
    | J_side s -> if not (side_b s) then raise (Bad (Side_fails j))
    | J_natural (_, p, c) -> if not (natural_ok p c) then raise (Bad (Side_fails j)));
    Hashtbl.replace known k () end
let run_test t = match t () with Inl j -> run j
  | Inr (g, t) -> run (J_ctx g); (match rule_tm [] g t with None -> raise (Bad (No_rule (J_tm (g, t, Star)))) | Some (_, a) -> run (J_tm (g, t, a)))

(* ** Printing, to a given depth *)
let rec pt k t = if k = 0 then "_" else let p = pt (k-1) in let l s = String.concat "," (List.map p s) in match t with
  | Var n -> string_of_int n | Coh (d, a, s) -> Printf.sprintf "coh{%d|%s}[%s]" (List.length d) (py (k-1) a) (l s) | Op (h, s) -> Printf.sprintf "op%d[%s]" h (l s)
  | Con (e, c, q, s) -> Printf.sprintf "con{%s;%s}(%s)[%s]" (pe (k-1) e) (py (k-1) c) (p q) (l s)
  | Conb (e, c, q) -> Printf.sprintf "conb{%s;%s}(%s)" (pe (k-1) e) (py (k-1) c) (p q)
  | Inv (b, _, _, _, _, t, _, _, _, _) -> "inv" ^ (if b then "°" else "") ^ "(" ^ p t ^ ")"
  | Gen (s, i) -> "gen<" ^ ps (k-1) s ^ ">." ^ string_of_int i | Lft (s, a, i) -> "lft<" ^ ps (min (k-1) 1) s ^ ">[" ^ l a ^ "]." ^ string_of_int i
  | Arr (_, _, _, _, a, b, c, i) -> Printf.sprintf "arr[%s,%s,%s].%d" (p a) (p b) (p c) i | Res (_, _, _, _, t, i) -> Printf.sprintf "res[%s].%d" (p t) i
and py k t = if k = 0 then "_" else match t with Star -> "*" | Maps (xs, z) -> "(" ^ String.concat "," (List.map (pt (k-1)) xs) ^ ">" ^ pt (k-1) z ^ ")"
  | Cell (kk, g, a, t, u) -> pt (k-1) t ^ (match kk with To -> " ->" | Eq -> " =") ^ string_of_int g ^ " " ^ pt (k-1) u ^ " :" ^ py (k-1) a
and pe k = function EPt (b, _, _, u) -> (if b then "pt" else "tp") ^ pt k u | ELift (s, _) -> "lift" ^ ps (min k 1) s | EMor (s, _) -> "mor" ^ ps (min k 1) s | EArr _ -> "arr" | ERes _ -> "res"
and ps k (Sg (d, es)) = if k = 0 then "_" else (match d with First -> "mu " | Last -> "all ") ^ String.concat "; " (List.rev_map (pen k) es)
and pen k = function Carrier -> "X" | Proj b -> "p:" ^ pt (k-1) b | El (_, _, n) -> "El" ^ string_of_int n | Field (a, r) -> py k a ^ "{" ^ String.concat "," (List.map (function None -> "-" | Some n -> string_of_int n) r) ^ "}" | Over w -> "over " ^ pt (k-1) w | Over_value _ -> "overval" | Over_cell _ -> "overcell" | Star_cell _ -> "starcell"
(* first differing subterms *)
let rec dt t u = if eqtm t u then [] else let here = [ `T (t, u) ] in match t, u with
  | Coh (d, a, s), Coh (d', a', s') when d = d' && a = a' && List.length s = List.length s' -> List.concat (List.map2 dt s s')
  | Con (e, c, p, s), Con (e', c', p', s') when List.length s = List.length s' -> (if e = e' then [] else [`S "E differs"]) @ dy c c' @ dt p p' @ List.concat (List.map2 dt s s')
  | Conb (_, c, p), Conb (_, c', p') -> dy c c' @ dt p p'
  | Gen (Sg (_, es), i), Gen (Sg (_, es'), i') when i = i' && List.length es = List.length es' -> List.concat (List.map2 de es es')
  | Lft (Sg (_, es), s, i), Lft (Sg (_, es'), s', i') when i = i' && List.length es = List.length es' && List.length s = List.length s' -> List.concat (List.map2 de es es') @ List.concat (List.map2 dt s s')
  | _ -> here
and dy a b = if eqty a b then [] else match a, b with
  | Maps (x, z), Maps (x', z') when List.length x = List.length x' -> dt z z' @ List.concat (List.map2 dt x x')
  | Cell (k, g, a, t, u), Cell (k', g', a', t', u') when k = k' && g = g' -> dy a a' @ dt t t' @ dt u u' | _ -> [ `Y (a, b) ]
and de e f = match e, f with Field (a, r), Field (a', r') -> dy a a' @ (if r = r' then [] else [`S "records"]) | Proj a, Proj b | Over a, Over b -> dt a b | _ -> if eqentry e f then [] else [ `S "entry" ]
let pd = ref 6
let show = function
  | No_rule (J_tm (g, t, a)) -> Printf.sprintf "NO RULE (%d) %s" (List.length g) (pt !pd t) | No_rule _ -> "no rule"
  | Other_type (t, f, w) -> Printf.sprintf "TYPE of %s\n   found  %s\n   wanted %s\n%s" (pt 3 t) (py !pd f) (py !pd w)
     (String.concat "\n" (List.filteri (fun i _ -> i < 4) (List.map (function `T (a, b) -> "   · " ^ pt !pd a ^ "\n   ≠ " ^ pt !pd b | `Y (a, b) -> "   · " ^ py !pd a ^ "\n   ≠ " ^ py !pd b | `S s -> "   " ^ s) (dy f w))))
  | Side_fails (J_natural (_, p, c)) -> "SIDE natural " ^ ps 3 p ^ " |- " ^ py !pd c
  | Side_fails (J_side s) -> "SIDE " ^ (match s with S_gap (_, g, a) -> Printf.sprintf "gap %d %s" g (py !pd a) | S_coherent (d, a) -> Printf.sprintf "coherent [%s] |- %s" (String.concat "; " (List.rev_map (py !pd) d)) (py !pd a)
     | S_cells _ -> "cells" | S_maps _ -> "maps" | S_signature p -> "signature " ^ ps !pd p | S_any p -> "any " ^ ps !pd p)
  | _ -> "no answer"

let names = ["identities, composites, whiskerings and cells at the free arrow"; "(arrow), and (con) along it"; "residuals"; "(eqv)"; "objects named by the rules, and (prod)";
  "signatures over objects"; "entries over the sort"; "cones of families"; "a small universe"; "morphisms over the sort"; "notions that no rule mentions"; "side conditions that hold"; "side conditions that fail"]
let slow_names = ["(img) and (fill)"; "more morphisms over the sort"; "morphisms with an arrow over the sort"; "morphisms of the small universe"]
let verdict limit t =
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Slow)); ignore (Unix.alarm limit);
  let r = (try run_test t; Ok () with Bad e -> Error (show e) | Slow -> Error "stopped at the time limit") in ignore (Unix.alarm 0); r
let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let (slow, args) = match args with "slow" :: r -> (true, r) | r -> (false, r) in
  let limit = try int_of_string (Sys.getenv "LIMIT") with Not_found -> if slow then 1500 else 60 in
  let groups = List.combine (if slow then slow_names else names) ((if slow then slow_groups else groups) ()) in
  match args with
  | "one" :: g :: i :: r -> (match r with d :: _ -> pd := int_of_string d | [] -> ());
      print_endline (match verdict limit (List.nth (snd (snd (List.nth groups (int_of_string g))) ()) (int_of_string i)) with Ok () -> "ok" | Error e -> e)
  | _ -> let wrong = ref 0 in
      List.iteri (fun k (name, (expected, tests)) -> let t0 = Unix.gettimeofday () in let tests = tests () in let bad = ref 0 in
        List.iteri (fun i t -> let r = verdict limit t in if (r = Ok ()) <> expected then begin incr bad;
          Printf.printf "  %d, test %d: %s\n%!" k i (match r with Ok () -> "accepted, and it must be refused" | Error e -> String.sub e 0 (min 300 (String.length e))) end) tests;
        wrong := !wrong + !bad;
        Printf.printf "%2d %-66s %3d tests, %d wrong (%.1fs)\n%!" k name (List.length tests) !bad (Unix.gettimeofday () -. t0)) groups;
      if !wrong > 0 then exit 1
