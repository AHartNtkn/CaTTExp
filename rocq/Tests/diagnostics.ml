(* Report the outcomes of the extracted checker. *)
open Kernel

exception Timeout

let with_time_limit seconds check =
  let stop = Sys.signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Timeout)) in
  Fun.protect
    ~finally:(fun () -> ignore (Unix.alarm 0); Sys.set_signal Sys.sigalrm stop)
    (fun () -> ignore (Unix.alarm seconds); check ())

let nonnegative name value =
  match int_of_string_opt value with
  | Some n when n >= 0 -> n
  | _ -> invalid_arg (name ^ " must be a nonnegative integer")

let setting name default =
  match Sys.getenv_opt name with
  | Some value -> nonnegative name value
  | None -> default

(* ** Printing, to a given depth *)
let rec pt k t = if k = 0 then "_" else let p = pt (k-1) in let l s = String.concat "," (List.map p s) in match t with
  | Var n -> string_of_int n | Coh (d, a, s) -> Printf.sprintf "coh{%d|%s}[%s]" (List.length d) (py (k-1) a) (l s) | Op (h, s) -> Printf.sprintf "op%d[%s]" h (l s)
  | Con (e, c, q, s) -> Printf.sprintf "con{%s;%s}(%s)[%s]" (pm (k-1) e) (py (k-1) c) (p q) (l s)
  | Conb (e, c, q) -> Printf.sprintf "conb{%s;%s}(%s)" (pm (k-1) e) (py (k-1) c) (p q)
  | Inv (b, _, _, _, _, t, _, _, _, _) -> "inv" ^ (if b then "°" else "") ^ "(" ^ p t ^ ")"
  | Gen (s, i) -> "gen<" ^ ps (k-1) s ^ ">." ^ string_of_int i | Lft (s, a, i) -> "lft<" ^ ps (min (k-1) 1) s ^ ">[" ^ l a ^ "]." ^ string_of_int i
  | Arr (_, _, _, _, a, b, c, i) -> Printf.sprintf "arr[%s,%s,%s].%d" (p a) (p b) (p c) i | Res (_, _, _, _, t, i) -> Printf.sprintf "res[%s].%d" (p t) i
and py k t = if k = 0 then "_" else match t with Star -> "*" | Maps (xs, z) -> "(" ^ String.concat "," (List.map (pt (k-1)) xs) ^ ">" ^ pt (k-1) z ^ ")"
  | Cell (kk, g, a, t, u) -> pt (k-1) t ^ (match kk with To -> " ->" | Eq -> " =") ^ string_of_int g ^ " " ^ pt (k-1) u ^ " :" ^ py (k-1) a
and pm k = function
  | Ordinary_motive e -> pe k e
  | Family_motive (s, _, _, _, _, _) -> "mor with families " ^ ps (min k 1) s
and pe k = function EPt (b, _, _, u) -> (if b then "pt" else "tp") ^ pt k u | ELift (s, _) -> "lift" ^ ps (min k 1) s | EMor (s, _) -> "mor" ^ ps (min k 1) s | EArr _ -> "arr" | ERes _ -> "res"
and ps k (Sg (d, es)) = if k = 0 then "_" else (match d with First -> "mu " | Last -> "all ") ^ String.concat "; " (List.rev_map (pen k) es)
and pen k = function Carrier -> "X" | Proj b -> "p:" ^ pt (k-1) b | El _ -> "El" | Field (a, r) -> py k a ^ "{" ^ String.concat "," (List.map (function None -> "-" | Some n -> string_of_int n) r) ^ "}" | Over w -> "over " ^ pt (k-1) w | Over_value _ -> "overval" | Over_cell _ -> "overcell" | Star_cell _ -> "starcell" | Over_value_first _ -> "overval-first" | Over_cell_first _ -> "overcell-first" | Star_cell_first _ -> "starcell-first"
(* first differing subterms *)
let rec dt t u = if eqtm t u then [] else let here = [ `T (t, u) ] in match t, u with
  | Coh (d, a, s), Coh (d', a', s') when d = d' && a = a' && List.length s = List.length s' -> List.concat (List.map2 dt s s')
  | Con (e, c, p, s), Con (e', c', p', s') when List.length s = List.length s' -> (if e = e' then [] else [`S "motive differs"]) @ dy c c' @ dt p p' @ List.concat (List.map2 dt s s')
  | Conb (_, c, p), Conb (_, c', p') -> dy c c' @ dt p p'
  | Gen (Sg (_, es), i), Gen (Sg (_, es'), i') when i = i' && List.length es = List.length es' -> List.concat (List.map2 de es es')
  | Lft (Sg (_, es), s, i), Lft (Sg (_, es'), s', i') when i = i' && List.length es = List.length es' && List.length s = List.length s' -> List.concat (List.map2 de es es') @ List.concat (List.map2 dt s s')
  | _ -> here
and dy a b = if eqty a b then [] else match a, b with
  | Maps (x, z), Maps (x', z') when List.length x = List.length x' -> dt z z' @ List.concat (List.map2 dt x x')
  | Cell (k, g, a, t, u), Cell (k', g', a', t', u') when k = k' && g = g' -> dy a a' @ dt t t' @ dt u u' | _ -> [ `Y (a, b) ]
and de e f = match e, f with Field (a, r), Field (a', r') -> dy a a' @ (if r = r' then [] else [`S "records"]) | Proj a, Proj b | Over a, Over b -> dt a b | _ -> if eqentry e f then [] else [ `S "entry" ]
let pd = ref 6
let show ?(details = true) = function
  | No_rule (J_tm (g, t, a)) -> Printf.sprintf "NO RULE (%d) %s" (List.length g) (pt !pd t) | No_rule _ -> "no rule"
  | Other_type (t, f, w) ->
      let heading = Printf.sprintf "TYPE of %s" (pt 3 t) in
      if not details then heading
      else Printf.sprintf "%s\n   found  %s\n   wanted %s\n%s" heading (py !pd f) (py !pd w)
        (String.concat "\n" (List.filteri (fun i _ -> i < 4) (List.map (function `T (a, b) -> "   · " ^ pt !pd a ^ "\n   ≠ " ^ pt !pd b | `Y (a, b) -> "   · " ^ py !pd a ^ "\n   ≠ " ^ py !pd b | `S s -> "   " ^ s) (dy f w))))
  | Side_fails (J_natural (_, p, c, _)) -> "SIDE natural " ^ ps 3 p ^ " |- " ^ py !pd c
  | Side_fails (J_side s) -> "SIDE " ^ (match s with S_gap (_, g, a) -> Printf.sprintf "gap %d %s" g (py !pd a) | S_coherent (d, a) -> Printf.sprintf "coherent [%s] |- %s" (String.concat "; " (List.rev_map (py !pd) d)) (py !pd a)
     | S_cells _ -> "cells" | S_maps _ -> "maps" | S_signature p -> "signature " ^ ps !pd p | S_any p -> "any " ^ ps !pd p)
  | Fine -> "ok"
  | Out_of_fuel -> "verified checker ran out of fuel"
  | Rank_blocked _ -> "verified checker blocked by its rank"
  | Side_fails _ -> "side condition failed"

