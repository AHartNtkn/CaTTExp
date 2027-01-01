(* Replay the judgments exported by kcheck with the verified Rocq evaluator.
   LIMIT sets seconds per item. ONLY selects item names, separated by commas.
   SHOW and DEPTH expand diagnostics. *)
open Kernel
open Diagnostics

(* ** Reading *)
type node = T of tm | Y of ty | S of sg | F of family | W of value
(* a definition is an opaque one, and the later items name it by its symbol *)
type item = Accepted of string * ty list * tm * ty | Refused of string * ty list * tm * ty | Definition of string * ty list * tm * ty
let read file : item list =
  let nodes = ref (Array.make 1024 (Y Star)) and count = ref 0 in
  let add x = if !count = Array.length !nodes then nodes := Array.append !nodes !nodes; !nodes.(!count) <- x; incr count in
  let int = nonnegative "export integer" in
  let node s =
    let index = int s in
    if index >= !count then failwith ("unknown export node " ^ s);
    !nodes.(index) in
  let tm s = match node s with T t -> t | _ -> failwith "a term is expected" in
  let ty s = match node s with Y a -> a | _ -> failwith "a type is expected" in
  let sg s = match node s with S p -> p | _ -> failwith "a signature is expected" in
  let fam s = match node s with F f -> f | _ -> failwith "a family is expected" in
  let value s = match node s with W w -> w | _ -> failwith "a term of ⋆ is expected" in
  let tms l = List.rev_map tm l in      (* the last one first *)
  let put_tm t = add (T t) and put_ty a = add (Y a) in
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
    | "c" :: k :: l -> let (d, l) = split (int k) l in put_tm (Coh (List.rev_map ty d, ty (List.hd l), tms (List.tl l)))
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
    | ["based"; a; w; q; o] -> put_tm (based (view (ty a)) (tm w) (tm q) (tm o))
    | ["post"; a; w; z; f] -> put_tm (postc { hom_of = view (ty a); term = tm w } (tm z) (tm f)).term
    | ["core-sg"; z] -> add (S (core_sg (tm z)))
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
          | ["X"] -> Carrier :: es
          | ["P"; x] -> Proj (tm x) :: es
          | ["V"; x] -> Over (tm x) :: es
          | _ -> failwith ("not a signature entry of an export: " ^ s) in
        add (S (Sg ((if d = "first" then First else Last), List.fold_left entry [] l)))
    | "K" :: name :: t :: a :: g -> items := Accepted (name, List.rev_map ty g, tm t, ty a) :: !items
    | "O" :: name :: t :: a :: g -> items := Definition (name, List.rev_map ty g, tm t, ty a) :: !items
    | "R" :: name :: t :: a :: g -> items := Refused (name, List.rev_map ty g, tm t, ty a) :: !items
    | _ -> failwith ("not a line of an export: " ^ s) in
  let ic = open_in file in
  Fun.protect ~finally:(fun () -> close_in_noerr ic) (fun () ->
    (try while true do line (input_line ic) done with End_of_file -> ());
    List.rev !items)

(* ** Verdicts *)
let limit = setting "LIMIT" 20
module Names = Set.Make (String)

let only =
  Option.map (fun value ->
    let names = String.split_on_char ',' value in
    if List.mem "" names then invalid_arg "ONLY must contain comma-separated judgment names";
    Names.of_list names) (Sys.getenv_opt "ONLY")

let remaining = ref (Option.value ~default:Names.empty only)

let selected name =
  match only with
  | None -> true
  | Some names -> Names.mem name names
let verbose = Sys.getenv_opt "SHOW" <> None
let first_line s = List.hd (String.split_on_char '\n' s)

let evaluate check =
  try Ok (with_time_limit limit check) with
  | Timeout -> Error "time limit"
  | Stack_overflow -> Error "stack exhausted"
  | Out_of_memory -> Error "memory exhausted"

let run_file file =
  let started = Unix.gettimeofday () in
  let items = read file in
  let has_judgments = List.exists (function Accepted _ | Refused _ -> true | Definition _ -> false) items in
  let good = ref 0 and controls = ref 0 and admitted = ref 0 in
  let bad = ref [] and undecided = ref [] and registry_problem = ref None in
  let different name reason = bad := (name, reason) :: !bad in
  let report_timing name =
    if only <> None then
      Printf.printf "  %s: %.1fs, %d MB\n%!" name (Unix.gettimeofday () -. started)
        ((Gc.quick_stat ()).Gc.heap_words / 131072) in
  let check definitions expected name g t a =
    remaining := Names.remove name !remaining;
    match evaluate (fun () -> check_kernel definitions (J_tm (g, t, a))) with
    | Ok Fine ->
        if expected then incr good else different name "accepted, and kcheck refuses it"
    | Ok (Out_of_fuel | Rank_blocked _ as failure) -> undecided := (name, show failure) :: !undecided
    | Ok failure ->
        if expected then different name (show ~details:verbose failure)
        else begin
          incr controls;
          if verbose then Printf.printf "  refused, as by kcheck, %s: %s\n" name (show failure)
        end
    | Error reason -> undecided := (name, reason) :: !undecided in
  let stop_definition name reason =
    registry_problem := Some (name, reason) in
  let rec replay definitions = function
    | [] -> ()
    | Definition (name, g, t, a) :: rest ->
        let entry = { arity = g; result = a; body = t } in
        (match evaluate (fun () -> check_kernel_definition definitions entry) with
         | Ok Registry_ok ->
             incr admitted;
             replay (definitions @ [entry]) rest
         | Ok (Variable_body _) ->
             stop_definition name "variable definition body"
         | Ok (Registry_check_failed (_, (Out_of_fuel | Rank_blocked _ as failure))) ->
             stop_definition name ("unresolved: " ^ show failure)
         | Ok (Registry_check_failed (_, failure)) ->
             stop_definition name ("refused: " ^ show failure)
         | Error reason -> stop_definition name ("unresolved: " ^ reason))
    | Accepted (name, g, t, a) :: rest ->
        if selected name then (check definitions true name g t a; report_timing name);
        replay definitions rest
    | Refused (name, g, t, a) :: rest ->
        if selected name then check definitions false name g t a;
        replay definitions rest in
  if has_judgments then replay [] items
  else Printf.eprintf "%s: no exported judgments\n%!" file;
  if !admitted > 0 then
    Printf.printf "%s: %d opaque definitions admitted\n%!" (Filename.basename file) !admitted;
  Option.iter (fun (name, reason) ->
    Printf.printf "  %s: definition admission stopped replay (%s)\n" name (first_line reason)) !registry_problem;
  List.iter (fun (name, reason) -> Printf.printf "  %s: %s\n" name (if verbose then reason else first_line reason)) (List.rev !bad);
  List.iter (fun (name, reason) -> Printf.printf "  %s: no answer (%s)\n" name reason) (List.rev !undecided);
  Printf.printf "%s: %d items accepted by both, %d refused by both, %d without an answer, %d with another verdict (%.1fs)\n%!"
    (Filename.basename file) !good !controls (List.length !undecided)
    (List.length !bad) (Unix.gettimeofday () -. started);
  has_judgments && !bad = [] && Option.is_none !registry_problem

let () =
  pd := setting "DEPTH" !pd;
  let files = List.tl (Array.to_list Sys.argv) in
  if files = [] then (prerr_endline "usage: replay FILE.rx ..."; exit 2);
  let ok = List.for_all Fun.id (List.map run_file files) in
  Names.iter (Printf.eprintf "Requested judgment was not replayed: %s\n%!") !remaining;
  if not ok || not (Names.is_empty !remaining) then exit 1
