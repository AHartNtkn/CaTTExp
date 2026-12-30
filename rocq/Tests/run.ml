(* The checker of Checker/Check.v over the extracted table, with a memory: a judgment is checked once. Terms are stored with maximal
   sharing, so that a judgment is known by the number of its term. For main.ml, the tests, and replay.ml, the items of kcheck *)
open Kernel

open Share
(* ** The checker *)
type error = No_rule of judgment | Other_type of tm * ty * ty | Side_fails of judgment
exception Bad of error
exception Exhausted
exception Slow
let configured_side_fuel () = match Sys.getenv_opt "SIDE_FUEL" with
  | None -> default_fuel
  | Some value ->
      match int_of_string_opt value with
      | Some fuel when fuel >= 0 -> fuel
      | _ -> invalid_arg "SIDE_FUEL must be a nonnegative integer"
(* the equality of the type that is found and the type that is asked for. replay.ml sets a wider one *)
let same : (ty -> ty -> bool) ref = ref (fun a b -> fst (shared a) = fst (shared b))
let known : (int, unit) Hashtbl.t = Hashtbl.create 100000
let known_budget = ref None
(* the opaque definitions (§10), the earliest one first. replay.ml adds one when it has been checked over those before it. What holds over
   some definitions holds over more of them, so the memory stays *)
let definitions : opaque list ref = ref []
(* Weakening. If t and A do not use the last m entries of Γ, then Γ ⊢ t : A is checked in the shorter context, and Γ itself is checked
   as a context. So a term is checked once and not again in every context where it is used. That a judgment holds in a longer context
   is taken for granted here *)
let unused n kind traverse x = match Share.I.min_elt_opt (Share.free_of kind (traverse (fun d k -> Var k) (fun k d -> d + k) 0) x) with Some k -> min n k | None -> n
let lower m traverse x = Share.shift (- m); traverse (fun f k -> Var (f k)) up_ren (fun k -> k - m) x
let strengthen j = match j with
  | J_tm (g, t, a) -> let n = List.length g in let m = min (unused n "tm" tr_tm t) (unused n "ty" tr_ty a) in
      if m = 0 then None else Some (g, J_tm (skipn m g, lower m tr_tm t, lower m tr_ty a))
  | J_ty (_, Star) -> None
  | J_ty (g, a) -> let m = unused (List.length g) "ty" tr_ty a in if m = 0 then None else Some (g, J_ty (skipn m g, lower m tr_ty a))
  | _ -> None
(* frees the memory between two tests, if it is large *)
let tidy () = if K.length nodes > 3000000 then begin Hashtbl.reset known; forget () end
let run ~side_fuel (j : judgment) : unit =
  if !known_budget <> Some side_fuel then begin
    Hashtbl.reset known;
    known_budget := Some side_fuel
  end;
  let rec run j =
    let (k, j) = shared j in
    if not (Hashtbl.mem known k) then begin
      (match strengthen j with Some (g, j) -> run (J_ctx g); run j | None -> match j with
      | J_ctx [] -> () | J_ctx (a :: g) -> run (J_ty (g, a))
      | J_ty (g, Star) -> run (J_ctx g)
      | J_ty (g, Maps (xs, z)) -> run (J_ctx g); List.iter (fun x -> run (J_tm (g, x, Star))) (z :: xs)
      | J_ty (g, Cell (k, n, b, t, u)) -> List.iter run [J_ty (g, b); J_tm (g, t, b); J_tm (g, u, b); J_side (S_gap (k, n, b))]
      | J_tm (g, t, a) -> (match rule_tm !definitions g t with None -> raise (Bad (No_rule j))
         | Some (ps, b) -> if not (!same a b) then raise (Bad (Other_type (t, b, a))); List.iter run ps)
      | J_args (g, s, d) -> (match subst_ok g s d with None -> raise (Bad (No_rule j))
          | Some ps -> List.iter run ps)
      | J_sub (g, s, d) -> run (J_ctx d); run (J_args (g, s, d))
      | J_side s ->
          if side_budget_short side_fuel s then raise Exhausted;
          if not (side_b_at side_fuel s) then raise (Bad (Side_fails j))
      | J_natural (g, p, c, d) ->
          (match natural_premises_at side_fuel g p c d with
           | Some ps -> List.iter run ps
           | None -> raise (Bad (Side_fails j))));
      Hashtbl.replace known k () end
  in run j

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
let show = function
  | No_rule (J_tm (g, t, a)) -> Printf.sprintf "NO RULE (%d) %s" (List.length g) (pt !pd t) | No_rule _ -> "no rule"
  | Other_type (t, f, w) -> Printf.sprintf "TYPE of %s\n   found  %s\n   wanted %s\n%s" (pt 3 t) (py !pd f) (py !pd w)
     (String.concat "\n" (List.filteri (fun i _ -> i < 4) (List.map (function `T (a, b) -> "   · " ^ pt !pd a ^ "\n   ≠ " ^ pt !pd b | `Y (a, b) -> "   · " ^ py !pd a ^ "\n   ≠ " ^ py !pd b | `S s -> "   " ^ s) (dy f w))))
  | Side_fails (J_natural (_, p, c, _)) -> "SIDE natural " ^ ps 3 p ^ " |- " ^ py !pd c
  | Side_fails (J_side s) -> "SIDE " ^ (match s with S_gap (_, g, a) -> Printf.sprintf "gap %d %s" g (py !pd a) | S_coherent (d, a) -> Printf.sprintf "coherent [%s] |- %s" (String.concat "; " (List.rev_map (py !pd) d)) (py !pd a)
     | S_cells _ -> "cells" | S_maps _ -> "maps" | S_signature p -> "signature " ^ ps !pd p | S_any p -> "any " ^ ps !pd p)
  | _ -> "no answer"

