(* memoised copy of Check.run over the extracted table *)
open K
let raw x = Marshal.to_string x [Marshal.No_sharing]
let recent = ref []
let gkey (g : ty list) = match List.find_opt (fun (h, _) -> h == g) !recent with Some (_, d) -> d | None ->
  let d = Digest.string (raw g) in recent := (g, d) :: (List.filteri (fun i _ -> i < 30) !recent); d
let key (j : judgment) = match j with
  | J_ctx g -> "c" ^ gkey g | J_ty (g, a) -> Digest.string ("y" ^ gkey g ^ raw a) | J_tm (g, t, a) -> Digest.string ("t" ^ gkey g ^ raw t ^ "," ^ raw a)
  | J_side s -> Digest.string ("s" ^ raw s)
let tbl : (string, bool) Hashtbl.t = Hashtbl.create 100000
exception Bad of result_
exception Slow
let lim = try int_of_string (Sys.getenv "LIM") with Not_found -> 15
let rec run (j : judgment) : unit =
  let k = key j in
  if Hashtbl.mem tbl k then () else begin
  (match j with
  | J_ctx [] -> () | J_ctx (a :: g) -> run (J_ty (g, a))
  | J_ty (g, a) -> (match a with
     | Star -> run (J_ctx g)
     | Maps (xs, z) -> run (J_ctx g); List.iter (fun x -> run (J_tm (g, x, Star))) (z :: xs)
     | Cell (k, gg, b, t, u) -> run (J_ty (g, b)); run (J_tm (g, t, b)); run (J_tm (g, u, b)); run (J_side (S_gap (k, gg, b))))
  | J_tm (g, t, a) -> (match rule_tm [] g t with None -> raise (Bad (No_rule j))
     | Some (ps, b) -> if not (eqty a b) then raise (Bad (Other_type (t, b, a))); List.iter run ps)
  | J_side s -> let t0 = Unix.gettimeofday () in let r = side_b s in let dt = Unix.gettimeofday () -. t0 in if dt > 1. then Printf.printf "  slow side %.1f\n%!" dt; if not r then raise (Bad (Side_fails s)));
  Hashtbl.replace tbl k true end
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
  | Fine -> "ok" | No_rule (J_tm (g, t, a)) -> Printf.sprintf "NO RULE (%d) %s" (List.length g) (pt !pd t) | No_rule _ -> "no rule"
  | Other_type (t, f, w) -> Printf.sprintf "TYPE of %s\n   found  %s\n   wanted %s\n%s" (pt 3 t) (py !pd f) (py !pd w)
     (String.concat "\n" (List.filteri (fun i _ -> i < 4) (List.map (function `T (a, b) -> "   · " ^ pt !pd a ^ "\n   ≠ " ^ pt !pd b | `Y (a, b) -> "   · " ^ py !pd a ^ "\n   ≠ " ^ py !pd b | `S s -> "   " ^ s) (dy f w))))
  | Side_fails s -> "SIDE " ^ (match s with S_gap (_, g, a) -> Printf.sprintf "gap %d %s" g (py !pd a) | S_coherent (d, a) -> Printf.sprintf "coherent [%s] |- %s" (String.concat "; " (List.rev_map (py !pd) d)) (py !pd a)
     | S_cells _ -> "cells" | S_maps _ -> "maps" | S_signature p -> "signature " ^ ps !pd p | S_any p -> "any " ^ ps !pd p | S_natural (p, c) -> "natural " ^ ps 3 p ^ " |- " ^ py !pd c)
  | Out_of_fuel -> "fuel"
let () =
  let only = if Array.length Sys.argv > 1 then Some (int_of_string Sys.argv.(1)) else None in
  if Array.length Sys.argv > 2 then pd := int_of_string Sys.argv.(2);
  List.iteri (fun i j -> if only = None || only = Some i then begin
    let t0 = Unix.gettimeofday () in
    let r = (try Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Slow)); ignore (Unix.alarm lim); let j = j () in (match j with Inl j -> run j | Inr (g, t) -> run (J_ctx g); (match rule_tm [] g t with None -> raise (Bad (No_rule (J_tm (g, t, Star)))) | Some (_, a) -> run (J_tm (g, t, a)))); "ok" with Bad r -> show r | Slow -> "SLOW") in ignore (Unix.alarm 0);
    Printf.printf "%d: %s (%.2fs)\n%!" i r (Unix.gettimeofday () -. t0) end) tests
