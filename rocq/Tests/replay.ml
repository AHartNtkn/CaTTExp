(* Runs the Rocq table on the items that kcheck exports (checker/src/rexport.rs has the format).

     replay FILE…      one line for each file, and one for each item with a wrong verdict. LIMIT is the time for one item, in seconds *)
open Kernel
open Run

(* ** The order of the entries in a coherence. The checker and the table name the same composite by coherences that can differ in the
   order of their context. If a type that the table finds differs from the given one at such a coherence, the order that does not come
   from the file is noted for the one that does, and the file is read again. Nothing depends on this but the terms that are given to
   the table *)
let from_file : (int, unit) Hashtbl.t = Hashtbl.create 100
let orders : (int, ty list * ty * int array) Hashtbl.t = Hashtbl.create 100      (* the new context, type, and where each argument goes *)
let head_id (d : ty list) (a : ty) = fst (shared (d, a))
exception Learned
let rec tm_eq m t u = match t, u with
  | Var a, Var b -> m a = b
  | Coh (d, a, s), Coh (d', a', s') -> d = d' && a = a' && List.length s = List.length s' && List.for_all2 (tm_eq m) s s'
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
(* the first places where the types differ by the order of a context *)
let learn found wanted =
  let new_ = ref false in
  let rec dt t u = if fst (shared t) <> fst (shared u) then match t, u with
    | Coh (d, a, s), Coh (d', a', s') when d = d' && a = a' && List.length s = List.length s' -> List.iter2 dt s s'
    | Coh (d, a, s), Coh (d', a', s') -> let note d a d' a' = let k = head_id d a in
          Hashtbl.mem from_file k && not (Hashtbl.mem orders k) && (match bijection d a d' a' with Some p -> Hashtbl.replace orders k (d', a', p); new_ := true; true | None -> false) in
        let mine d a = Hashtbl.mem from_file (head_id d a) in
        if mine d a && not (mine d' a') then ignore (note d a d' a') else ignore (note d' a' d a)
    | Con (_, c, p, s), Con (_, c', p', s') when List.length s = List.length s' -> dy c c'; dt p p'; List.iter2 dt s s'
    | Conb (_, c, p), Conb (_, c', p') -> dy c c'; dt p p'
    | Lft (_, s, _), Lft (_, s', _) when List.length s = List.length s' -> List.iter2 dt s s'
    | _ -> ()
  and dy a b = if fst (shared a) <> fst (shared b) then match a, b with
    | Maps (x, z), Maps (x', z') when List.length x = List.length x' -> dt z z'; List.iter2 dt x x'
    | Cell (_, _, a, t, u), Cell (_, _, a', t', u') -> dy a a'; dt t t'; dt u u' | _ -> () in
  dy found wanted; !new_
(* the composite of two maps is in the arguments of X.N, where no type shows the order *)
let composite = match thenm (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) with Coh (d, a, _) -> snd (shared (d, a)) | _ -> failwith "thenm"
let coh d a s =
  let (_, (d, a)) = shared (d, a) in
  let k = head_id d a in
  if not (Hashtbl.mem from_file k) then begin Hashtbl.replace from_file k ();
    let (d', a') = composite in if k <> head_id d' a' then match bijection d a d' a' with Some p -> Hashtbl.replace orders k (d', a', p) | None -> () end;
  match Hashtbl.find_opt orders k with None -> Coh (d, a, s)
  | Some (d', a', p) -> let n = List.length s in let s = Array.of_list (List.rev s) in let r = Array.make n (Var 0) in
      Array.iteri (fun i t -> r.(p.(i)) <- t) s; Coh (d', a', List.rev (Array.to_list r))

(* ** Reading *)
type node = T of tm | Y of ty | S of sg
type item = Accepted of string * ty list * tm * ty | Refused of string * ty list * tm * ty
let read file : item list =
  let nodes = ref (Array.make 1024 (Y Star)) and count = ref 0 in
  let add x = if !count = Array.length !nodes then nodes := Array.append !nodes !nodes; !nodes.(!count) <- x; incr count in
  let int = int_of_string in
  let tm s = match !nodes.(int s) with T t -> t | _ -> failwith "a term is expected" in
  let ty s = match !nodes.(int s) with Y a -> a | _ -> failwith "a type is expected" in
  let sg s = match !nodes.(int s) with S p -> p | _ -> failwith "a signature is expected" in
  let tms l = List.rev_map tm l in      (* the last one first *)
  let put_tm t = add (T (snd (shared t))) and put_ty a = add (Y (snd (shared a))) in
  let rec split n l = if n = 0 then ([], l) else match l with x :: l -> let (a, b) = split (n - 1) l in (x :: a, b) | [] -> failwith "too short" in
  let pair s = match String.split_on_char '/' s with [a; b] -> (a, b) | _ -> failwith "a pair is expected" in
  let inputs a = match a with Maps (xs, z) -> (xs, z) | _ -> failwith "a multimap is expected" in
  (* the arguments of (arrow): its telescope has the same ones *)
  let arrow t g p q r = let h = view (ty t) in let (xs, a) = match h.base_of with Some b -> b | None -> failwith "(arrow) at an object" in
    let (l, rest) = split (int g) xs in (l, List.tl rest, a, List.map (fun ((_, s), t) -> (s, t)) h.faces, tm p, tm q, tm r) in
  let residual lf t = let (xs, c) = inputs (ty t) in
    if lf = "l" then (true, List.hd xs, c, List.tl xs) else let (w, a) = split (List.length xs - 1) xs in (false, List.hd a, c, w) in
  let con e c p s = put_tm (Con (e, ty c, tm p, tms s)) and conb e c p = put_tm (Conb (e, ty c, tm p)) in
  let items = ref [] in
  let line s = match String.split_on_char ' ' s with
    | ["file"] -> ()
    | "v" :: [n] -> put_tm (Var (int n))
    | "c" :: k :: l -> let (d, l) = split (int k) l in put_tm (coh (List.rev_map ty d) (ty (List.hd l)) (tms (List.tl l)))
    | ["i"; b; g; a; x; y; t; s; l; s'; r] -> put_tm (Inv (b = "1", int g, ty a, tm x, tm y, tm t, tm s, tm s', tm l, tm r))
    | ["g"; p; i] -> put_tm (Gen (sg p, int i))
    | "l" :: p :: i :: l -> put_tm (Lft (sg p, tms l, int i))
    | ("n" | "u" as k) :: p :: c :: n :: l -> let (s, l) = split (int n) l in
        con (if k = "n" then EMor (sg p, tms s) else ELift (sg p, tms s)) c (List.hd l) (List.tl l)
    | ("N" | "U" as k) :: p :: c :: n :: l -> let (s, l) = split (int n) l in
        conb (if k = "N" then EMor (sg p, tms s) else ELift (sg p, tms s)) c (List.hd l)
    | ["a"; i; t; g; p; q; r] -> let (xs, ys, a, bs, p, q, r) = arrow t g p q r in put_tm (Arr (xs, ys, a, bs, p, q, r, int i))
    | ("q" | "Q" as k) :: t :: g :: p :: q :: r :: c :: x :: l -> let (xs, ys, a, bs, p, q, r) = arrow t g p q r in
        let e = EArr (xs, ys, a, bs, p, q, r) in if k = "q" then con e c x l else conb e c x
    | ["r"; lf; i; t; x] -> let (b, a, c, w) = residual lf t in put_tm (Res (b, a, c, w, tm x, int i))
    | ("z" | "Z" as k) :: lf :: t :: x :: c :: p :: l -> let (b, a, c0, w) = residual lf t in
        let e = ERes (b, a, c0, w, tm x) in if k = "z" then con e c p l else conb e c p
    | [("tensor" | "pair" as k); x; y] -> put_tm (Gen (tensor_sg (tm x) (tm y), if k = "tensor" then 0 else 1))
    | [("lres" | "rres" | "evl" | "evr" as k); a; c] ->
        put_tm (Gen (res_sg (k = "lres" || k = "evl") (tm a) (tm c), if k = "lres" || k = "rres" then 0 else 1))
    | "w" :: a :: f :: l ->         put_tm (whisk (List.map (fun s -> if s = "-" then None else let (b, g) = pair s in Some (fst (inputs (ty b)), tm g)) l) None { hom_of = view (ty a); term = tm f }).term
    | ["x"; n; a; f; b; c] -> let (xs, z) = inputs (ty a) in let (l, r) = split (int n) xs in
        put_tm (whisk [] (Some { left_ins = l; right_ins = List.tl r; new_out = z; post_map = tm f }) { hom_of = view (ty b); term = tm c }).term
    | ["y"; a; c; k; j; x; y; e] ->
        put_tm (at_arrow { i_ob = tm j; i_0 = tm x; i_1 = tm y; i_i = tm e; i_at = int k } { hom_of = view (ty a); term = tm c }).term
    | ["M"; t; c; k; p; k0; q; k1] -> let (xs, ys, a, bs, p, q, _) = arrow t k p q p in
        (match arr_part xs ys a bs p q p 3 (tm c) (tm k0) (tm k1) with Cell (_, _, _, m, _) -> put_tm m | _ -> failwith "mv")
    | ["*"] -> put_ty Star
    | "m" :: z :: l -> put_ty (Maps (List.map tm l, tm z))
    | [("t" | "e" as k); g; a; x; y] -> put_ty (Cell ((if k = "t" then To else Eq), int g, ty a, tm x, tm y))
    | "S" :: d :: l -> let entry es s = record es (if s = "X" then Carrier else let (k, x) = pair s in
          match k with "P" -> Proj (tm x) | "V" -> Over (tm x) | _ -> Field (ty x, [])) :: es in
        add (S (snd (shared (Sg ((if d = "first" then First else Last), List.fold_left entry [] l)))))
    | "K" :: name :: t :: a :: g -> items := Accepted (name, List.rev_map ty g, tm t, ty a) :: !items
    | "R" :: name :: t :: a :: g -> items := Refused (name, List.rev_map ty g, tm t, ty a) :: !items
    | _ -> failwith ("not a line of an export: " ^ s) in
  let ic = open_in file in
  (try while true do line (input_line ic) done with End_of_file -> close_in ic); List.rev !items

(* ** Verdicts *)
let limit = try int_of_string (Sys.getenv "LIMIT") with Not_found -> 20
let verdict g t a =
  ignore (Unix.alarm limit);
  let r = (try run (J_ctx g); run (J_ty (g, a)); run (J_tm (g, t, a)); Ok () with Bad e -> Error (Some e) | Slow | Stack_overflow | Out_of_memory -> Error None) in ignore (Unix.alarm 0); r
let first_line s = List.hd (String.split_on_char '\n' s)
let run_file file =
  let rec attempt n =
    Hashtbl.reset known;
    let good = ref 0 and controls = ref 0 and bad = ref [] and slow = ref 0 and again = ref false and refused = ref [] in
    let fail name e = bad := (name, e) :: !bad in
    let check name g t a = match verdict g t a with
      | Ok () -> incr good
      | Error None -> incr slow; fail name "stopped at the time limit"
      | Error (Some (Other_type (_, f, w) as e)) -> if learn f w then again := true; fail name (show e)
      | Error (Some e) -> fail name (show e) in
    List.iter (function
      | Accepted (name, g, t, a) -> check name g t a
      | Refused (name, g, t, a) -> (match verdict g t a with
          | Ok () -> fail name "accepted, and kcheck refuses it" | Error None -> incr slow; fail name "stopped at the time limit"
          | Error (Some e) -> incr controls; refused := (name, show e) :: !refused)) (read file);
    if !again && n > 0 then attempt (n - 1) else (!good, !controls, List.rev !bad, !slow, List.rev !refused) in
  let t0 = Unix.gettimeofday () in
  let (good, controls, bad, slow, refused) = attempt 40 in
  let shown = Sys.getenv_opt "SHOW" <> None in
  List.iter (fun (name, e) -> Printf.printf "  %s: %s\n" name (if shown then e else first_line e)) bad;
  if shown then List.iter (fun (name, e) -> Printf.printf "  refused, as by kcheck, %s: %s\n" name e) refused;
  Printf.printf "%s: %d items accepted, %d refused as by kcheck, %d with another verdict, %d of these at the time limit (%.1fs)\n%!"
    (Filename.basename file) good controls (List.length bad) slow (Unix.gettimeofday () -. t0);
  bad = []
let () =
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Slow));
  (match Sys.getenv_opt "DEPTH" with Some d -> pd := int_of_string d | None -> ());
  let ok = List.map run_file (List.tl (Array.to_list Sys.argv)) in
  if not (List.for_all Fun.id ok) then exit 1
