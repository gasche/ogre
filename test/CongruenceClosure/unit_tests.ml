type 'a structure =
  | Num of int
  | Add of 'a * 'a
  | Null

module Structure = struct
  type 'a t = 'a structure

let null =
  Null

let nonnull s =
  match s with
  | Null ->
      false
  | _ ->
      true

let equal equal s1 s2 =
  match s1, s2 with
  | Null, Null ->
      true
  | Num n1, Num n2 ->
      Int.equal n1 n2
  | Add (a1, b1), Add (a2, b2) ->
      equal a1 a2 && equal b1 b2
  | (Null | Num _ | Add _), _ ->
      false

let iter iter s =
  match s with
  | Null | Num _ ->
      ()
  | Add (a, b) ->
      iter a; iter b

let map map = function
  | (Null | Num _) as s ->
      s
  | Add (a, b) ->
      Add (map a, map b)

let hash hash s =
  Hashtbl.hash (map hash s)

let show show s =
  let open Printf in
  match s with
  | Null ->
      sprintf "Null"
  | Num d ->
      sprintf "%d" d
  | Add (a, b) ->
      sprintf "(%s + %s)" (show a) (show b)

end

module Discr = struct
  type 'a structure = 'a Structure.t

  type t =
    | Num of int
    | Add

  let equal d1 d2 =
    match d1, d2 with
    | Num n1, Num n2 -> Int.equal n1 n2
    | Add, Add -> true
    | (Num _ | Add), _ -> false

  let compare d1 d2 =
    match d1, d2 with
    | Num n1, Num n2 -> Int.compare n1 n2
    | Add, Add -> 0
    | Num _, Add -> -1
    | Add, Num _ -> 1

  let hash = Hashtbl.hash

  let show = function
    | Add -> "+"
    | Num n -> string_of_int n

  let discriminate : 'a Structure.t -> t = function
    | Null -> invalid_arg "discriminate"
    | Num n -> Num n
    | Add _ -> Add

  let iter2 (f : 'a -> 'b -> unit) (s1 : 'a structure) (s2 : 'b structure) =
    match s1, s2 with
    | Num _, Num _ -> ()
    | Add (a1, b1), Add (a2, b2) -> f a1 a2; f b1 b2
    | (Null | Add _ | Num _), _ -> invalid_arg "Discr.iter2"
end

module Congruence = Ogre.CongruenceClosure.Make(Structure)()
module Match = Congruence.Match(Discr)

module Term = struct
  let num n = Congruence.construct (Num n)
  let add s1 s2 = Congruence.construct (Add (s1, s2))
end

module Pat = struct
  let var x = Match.Var x
  let _num n = Match.S (Num n)
  let add p1 p2 = Match.S (Add (p1, p2))
end

let rec left_leaning size =
  if size = 1 then Term.num size
  else Term.add (left_leaning (size - 1)) (Term.num size)

let rec right_leaning size =
  if size = 1 then Term.num size
  else Term.add (Term.num size) (right_leaning (size - 1))

let () =
  let n = 9 in
  let left = left_leaning n in
  let right = right_leaning n in
  Match.rewrite Pat.[
    add (var 0) (var 1), add (var 1) (var 0);
    add (var 0) (add (var 1) (var 2)), add (add (var 0) (var 1)) (var 2);
    add (add (var 0) (var 1)) (var 2), add (var 0) (add (var 1) (var 2));
  ];
  assert (Congruence.equiv left right)
