module Vector = Hector.Poly

open Verbose

(* This module offers an implementation of Downey, Sethi and Tarjan's
   congruence closure algorithm (1980), hereafter referred to as DST. *)

(* -------------------------------------------------------------------------- *)

(* To understand this algorithm, it is necessary to understand up front that
   we work with three equivalence relations on points:

   + Two points are EQUAL when they are the same point. This notion of
     equality does not change over time.

   + Two points are (currently) EQUIVALENT when they are (currently) in the
     same equivalence class of the union-find data structure. This notion
     of equivalence evolves over time: two points that are not equivalent
     can become equivalent. Two points that are currently equivalent remain
     equivalent forever.

   + Two points (with nonnull structure) are (currently) CONGRUENT when their
     (current) structures are equal. The structure of a point can change over
     time, so the congruence relation changes over time as well. *)

(* The hash set uses congruence as its built-in notion of "equivalence". So,
   when one asks "is [x] in the hash set?" or "please remove [x] from the hash
   set", the element that is found or removed is not necessarily [x], but can
   be a point [x'] that is (currently) congruent with [x]. In fact, the "hash
   set" should perhaps be referred to as a "setoid"; the "set" intuition is
   misleading. *)

(* The algorithm maintains a "congruence invariant" which guarantees that two
   congruent points must in fact be equal. So (unless the invariant has been
   temporarily broken), congruence and equality are in fact the same relation.
   This is not a priori obvious, though, so it is preferable to think of these
   relations as distinct relations. *)

(* -------------------------------------------------------------------------- *)

(* Although this code is based on Downey, Sethi and Tarjan's paper,
   we deviate from the paper's algorithm, and possibly improve it,
   in several ways: *)

(* + The description of the "signature table" in the paper is not entirely
     clear. E.g., "delete(v)" is supposed to "delete v from the signature
     table if it is present"; but is v recognized based on its identity,
     or based on its signature? does the signature of a point implicitly
     change when a union operation takes place? in other words, when the
     authors refer to "the signature of v", does this refer to a signature
     that has been computed in the past and is now stored in memory, or does
     this refer to a signature that is recomputed on the fly when needed?

     In contrast, we distinguish a hash set [H] and a structure table [S].
     As long as a point is in the hash set, its structure does not change.
     When a point is not in the hash set, its structure can change on two
     occasions: 1- its structure can be canonicalized; 2- its structure
     can be destroyed (RSE).

  + Within an equivalence class, we perform Redundant Structure Elimination
    (RSE). We guarantee that two distinct points (with nonnull structure)
    cannot have the same structure. When the algorithm is idle, we guarantee a
    stronger property: two distinct points (with nonnull structure) cannot
    have equivalent structure. When the algorithm detects that two points have
    redundant structures, one of these structures is destroyed. This leads to
    reduced space occupation (fewer structures; fewer parent edges), reduced
    work, and stronger invariants. The algorithm in the paper does not seem to
    have this feature; there, the "graph" is immutable.

   + The algorithm in the paper alternates between processing equations and
     processing points; we explore other strategies. In particular, we favor
     processing equations over processing points, and we attempt to process
     points in a bottom-up manner, insofar as possible. These strategies are
     expected to reduce the total work performed by the algorithm.

  + When two equivalence classes are merged, the algorithm in the paper
    decides which class is the survivor and which class is the victim: the
    class that has fewer parents is the vicim. In contrast, we let the
    union-find data structure decide which class disappears. This seems more
    modular, and offers the same worst-case time complexity guarantee.

  + The algorithm in the paper imposes a restriction to structures of
    arity 2. It is somewhat unclear why this is necessary or useful.
    We impose no such restriction, and parameterize the algorithm over
    the structure of terms.

  + The presentation in the paper seems to assume that all points and
    equations are given first and that the congruence closure is computed
    next. We offer a more incremental API that allows constructing new points,
    declaring new equations, and querying the equivalence relation, in an
    arbitrary order. The congruence closure is computed only when the user
    queries the equivalence relation.

  + The paper does not explicitly state the algorithm's key invariants;
    we do, and we perform random testing to ensure that our invariants
    hold, with high likelihood. *)

(* -------------------------------------------------------------------------- *)

(* The flag [debug] is automatically set to [true] in development builds (so,
   debugging code is present while testing) and to [false] in release builds. *)

(* Most uses of [assert] are protected by [if debug], so they are erased in
   release builds. *)

let debug =
  not Profile.release

(* A call [debug_only()] is used to mark a piece of code that will not be
   executed (and should disappear) in release builds. *)

let[@inline] debug_only () =
  assert debug

(* Register invariants to be checked regularly. *)

let registered_checks = Vector.create ()
let register_check check_fn =
  Vector.push registered_checks check_fn

let check () =
  debug_only ();
  Vector.iter (fun check_fn -> check_fn ()) registered_checks

let[@inline] check () =
  if debug then check()

(* -------------------------------------------------------------------------- *)

(* The algorithm is parameterized over the structure of terms. *)

module type STRUCTURE = sig
  type 'a t
  val null    : 'a t
  val nonnull : 'a t -> bool
  val equal   : ('a -> 'a -> bool) -> ('a t -> 'a t -> bool)
  val hash    : ('a -> int) -> ('a t -> int)
  val iter    : ('a -> unit) -> 'a t -> unit
  val map     : ('a -> 'b) -> 'a t -> 'b t
  val show    : ('a -> string) -> 'a t -> string
end

module type STRUCTURE_DISCR = sig
  (** For pattern-matching we need to recognize the 'head constructor'
      of a structure, and be able to efficiently group structures by
      this head constructor. We call this head constructor
      a 'discriminant', and we expect that two structures with the
      same discriminant have the same arity. (In particular, if you
      have n-ary constructors in your structure, then the
      corresponding discriminant should carry the arity.) ) *)

  (** The type of structures being discriminated. *)
  type 'a structure
  
  (** The type of discriminants *)
  type t
  val equal : t -> t -> bool
  val compare : t -> t -> int
  val hash : t -> int
  val show : t -> string

  val discriminate : 'a structure -> t

  (** We guarantee that we will only call [iter2] on pairs of
      structures with the same discriminant, and expect that it will
      correctly iterate on their children pairwise. *)
  val iter2 : ('a -> 'b -> unit) -> 'a structure -> 'b structure -> unit
end

module Make (GStructure : STRUCTURE) () = struct

(* -------------------------------------------------------------------------- *)

(* We create one instance of the union-find data structure. *)

module U =
  FlatUnionFind.Make()

(* A point is a union-find point. An index is the underlying integer value. *)

type point =
  U.point

type index =
  int

let[@inline] index (x : point) : index =
  (x : point :> index)

let show p =
  "?" ^ U.show p

(* [equal] determines whether two points are the same point. *)

let equal =
  U.equal

(* [equiv] determines whether two points (currently) lie in the same
   equivalence class. *)

let equiv =
  U.equiv

(* A point is (currently) "canonical" if it is (currently) the representative
   element of its equivalence class. *)

let is_canonical =
  U.is_representative

let is_noncanonical x =
  not (is_canonical x)

module Repr = struct
  type t = point
  let of_point = U.find
  let[@warning "-unused-value-declaration"] equal = U.equiv 
end

(* -------------------------------------------------------------------------- *)

(* We manipulate structures whose leaves are points. We refer to them simply
   as "structures". *)

(* In the DST paper, they are referred to as "signatures". The paper assumes
   that there is just one function symbol of arity 1 and one function symbol
   of arity 2, so "each signature is either a single integer or an ordered
   pair of integers" (page 760). *)

type structure =
  point GStructure.t

(* We specialize the module [Structure] to the case where leaves are points. *)

(* We refer to the leaves also as children. *)

(* This new module shadows the functor parameter by the same name. *)

module Structure = struct

  type t = structure

  let null : structure =
    GStructure.null

 let nonnull : structure -> bool =
   GStructure.nonnull

  let[@inline] equal (s1 : structure) (s2 : structure) =
    GStructure.equal U.equal s1 s2

  let[@inline] hash (s : structure) =
    GStructure.hash U.hash s

  let iter : (point -> unit) -> structure -> unit =
    GStructure.iter

  let map : (point -> point) -> structure -> structure =
    GStructure.map

  let show (s : structure) =
    GStructure.show show s

  (* [forall] can be defined in terms of [iter]. This is a little clumsy,
     but removes the need for the user to provide [forall]. This function
     is used only while debugging. *)

  let forall p s =
    debug_only();
    let exception Violation in
    try
      iter (fun x -> if not (p x) then raise Violation) s;
      true
    with Violation ->
      false

  (* Same comment about [exists] and [mem]. *)

  let exists p s =
    debug_only();
    let notp x = not (p x) in
    not (forall notp s)

  let mem x s =
    debug_only();
    exists (U.equal x) s

  (**[is_canonical s] determines whether the structure [s] is currently
     canonical, that is, whether every child is currently canonical. The
     structure [s] must be nonnull. This function is used only while
     debugging. *)
  let is_canonical (s : structure) : bool =
    debug_only();
    assert (nonnull s);
    forall is_canonical s

  (**[canonicalize s] returns a canonical form of the structure [s]. This
     canonical form is obtained by applying the function [U.find] to every
     child. *)
  let[@inline] canonicalize (s : structure) : structure =
    map U.find s

end

(* -------------------------------------------------------------------------- *)

(* Declaring and invoking observers. *)

module Watch = struct

  type new_point =
    point -> unit

  type new_point_with_structure =
    point -> structure -> unit

  type fusion =
    victim:point -> survivor:point -> unit

  (* TODO: no need for the structure after all, we can always get it
     by asking for the structure of the new representative. *)
  type point_loses_structure =
    victim:point -> survivor:point -> unit

  type observers = {
    mutable new_point : new_point list;
    mutable new_point_with_structure : new_point_with_structure list;
    mutable fusion : fusion list;
    mutable point_loses_structure : point_loses_structure list;
  }

  let observers = {
    new_point = [];
    new_point_with_structure = [];
    fusion = [];
    point_loses_structure = [];
  }

  let new_point (o : new_point) =
    observers.new_point <- o :: observers.new_point

  let new_point_with_structure (o : new_point_with_structure) =
    observers.new_point_with_structure <- o :: observers.new_point_with_structure

  let fusion (o : fusion) =
    observers.fusion <- o :: observers.fusion

  let point_loses_structure (o : point_loses_structure) =
    observers.point_loses_structure <- o :: observers.point_loses_structure

end

module Trigger = struct

  open Watch

  let new_point (p : point) =
    List.iter (fun o -> o p) observers.new_point

  let new_point_with_structure (p : point) (s : structure) =
    List.iter (fun o -> o p s) observers.new_point_with_structure

  let fusion ~(victim : point) ~(survivor : point) =
    List.iter (fun o -> o ~victim ~survivor) observers.fusion

  let point_loses_structure ~(victim : point) ~(survivor : point) =
    List.iter (fun o -> o ~victim ~survivor) observers.point_loses_structure

end

(* -------------------------------------------------------------------------- *)

(* We set up a "structure table", that is, a mapping of points to structures. *)

(* A point receives an initial structure (which may be null) when it is
   created. Later on, the structure of this point can be updated in two
   circumstances. First, when a pending point is processed, its structure is
   canonicalized. Second, when the algorithm discovers that two points in the
   same equivalence class carry the same structure, one of the two structures
   is destroyed (RSE). *)

(* Two distinct points in an equivalence class may carry distinct structures.
   This lets us record that a single equivalence class is associated with
   several different structures. Thus, the structure table really is a mapping
   of points to structures -- not of equivalence classes to structures. *)

module S = struct

  (**This is the structure table. *)
  let structure : structure Vector.vector =
    Vector.create()

  (**[push s] declares the existence of a new point with structure [s]. *)
  let[@inline] push (s : structure) =
    Vector.push structure s

  (**[drop()] undoes the effect of the most recent call to [push]. *)
  let[@inline] drop () =
    Vector.drop structure

  (**[get x] returns the current structure of the point [x]. *)
  let[@inline] get (x : point) : structure =
    U.validate x;
    Vector.unsafe_get structure (index x)

  (**[has_structure x] determines whether the point [x] currently has
     nonnull structure. *)
  let[@inline] has_structure (x : point) : bool =
    Structure.nonnull (get x)

  (**[set x s] sets the structure of the point [x] to [s]. This function is
     used only in [canonicalize] and [destroy] below. *)
  let[@inline] set (x : point) (s : structure) =
    U.validate x;
    Vector.unsafe_set structure (index x) s

  (**[canonicalize x] replaces the structure of the point [x] with its
     canonical form. (When this function is called, the structure of
     the point [x] is not canonical.) *)
  let[@inline] canonicalize (x : point) =
    set x (Structure.canonicalize (get x))

  (**[destroy x] overwrites the structure of the point [x] with a null
     structure. (When this function is called, it has been determined
     that the structure of [x] is redundant.) *)
  let[@inline] destroy (x : point) =
    set x Structure.null

  (**[length()] returns the current length of the structure table. This
     function is used only while debugging. *)
  let length () =
    debug_only();
    Vector.length structure

  (**[has_canonical_structure x] determines whether the current structure of
     the point [x] is nonnull and canonical. This function is used only while
     debugging. *)
  let has_canonical_structure (x : point) : bool =
    debug_only();
    let s = get x in
    Structure.nonnull s && Structure.is_canonical s

  (**[has_noncanonical_structure x] determines whether the current structure
     of the point [x] is nonnull and noncanonical. This function is used only
     while debugging. *)
  let has_noncanonical_structure (x : point) : bool =
    debug_only();
    let s = get x in
    Structure.nonnull s && not (Structure.is_canonical s)

  let show (x : point) =
    Structure.show (get x)

end

(* -------------------------------------------------------------------------- *)

(* The module [V] defines the equivalence test and the hashing function that
   are used by the hash set [H]. *)

(* The functions [V.equal] and [V.hash] work in the same way: first, each
   point is mapped to its structure by [S.get]; then, the structures are
   tested for equality or hashed. *)

(* Thus, the function [V.equal] determines whether two points (currently) have
   the same structure. In other words, it determines whether two points
   (currently) are congruent. The hashing function [V.hash] is compatible with
   this equivalence relation. *)

(* The functions [V.equal] and [V.hash] do not use [U.find], so the notion
   of equivalence and the hashing function offered by the module [V] are
   not affected by unions. This implies that [U.union] does not break the
   hash set (a good property!). *)

module V = struct

  type t =
    point

  (**[equal x1 x2] determines whether the points [x1] and [x2] are (currently)
     congruent, that is, whether they (currently) have the same structure. *)
  let[@inline] equal (x1 : point) (x2 : point) =
    Structure.equal (S.get x1) (S.get x2)

  (**[hash x] computes a hash code for the point [x], based on its (current)
     structure. *)
  let[@inline] hash (x : point) =
    Structure.hash (S.get x)

end

(* -------------------------------------------------------------------------- *)

(* We set up a hash set. This is a set of points, up to CONGRUENCE. Perhaps it
   should be more accurately referred to as a "setoid", as the "set" intuition
   is misleading. When asked whether a point [x] is a member, the hash set
   replies "yes" if some point [x'] that is congruent to [x] is a member. *)

(* The hash set is NOT a set of equivalence classes. Several points that lie
   in the same equivalence class can be members of the hash set. *)

(* The hash set is NOT a set of canonical points. The hash set contains both
   canonical and noncanonical points. *)

(* Every point that appears in the hash set carries some structure (that is,
   nonnull structure). Conversely, when the algorithm is idle, every point
   that carries some structure is in the hash set. *)

module H = struct

  (**The hash set works up to congruence. *)
  module HashSet =
    U.HashSet(V)

  (**This is the hash set. *)
  let h : HashSet.set =
    HashSet.create()

  (**[find_else_add x] determines whether some point [x'] that is congruent to
     [x] is currently a member of the hash set. If so, [x'] is returned.
     Otherwise, [x] is inserted into the hash set and [Not_found] is raised. *)
  let[@inline] find_else_add (x : point) : point =
    HashSet.find_else_add h x

  (**[find_and_remove x] determines whether some point [x'] that is congruent
     to [x] is currently a member of the hash set. If so, [x'] is removed from
     the hash set, and [x'] is returned. Otherwise, [Not_found] is raised.*)
  let[@inline] find_and_remove (x : point) : point =
    HashSet.find_and_remove h x

  let show () =
    HashSet.show U.show h

  let iter f =
    debug_only();
    HashSet.iter f h

  let mem (x : point) : bool =
    debug_only();
    HashSet.mem h x

end

(* -------------------------------------------------------------------------- *)

(* The module [P] implements the data structure "list of parents". This is an
   unordered list, i.e., a multiset. Its elements are points (not equivalence
   classes). *)

(* At the moment, a simple immutable data structure is used, namely: a plain
   linked list. However, one could also use a mutable data structure, such as
   a vector. *)

(* If one wanted to eagerly eliminate duplicate points in parent lists, then
   one could use a "set" data structure (either an immutable one, or a mutable
   one). *)

(* List concatenation, or multiset union, is not needed. When two equivalence
   classes are merged, the parent list of the victim is scanned; each parent
   is either discarded or moved to the parent list of the survivor. *)

(* Because of RSE, a parent list can contain points whose structure is null.
   These points are skipped (therefore dropped) when a parent list is scanned
   and copied. *)

(* Duplicate points in parent lists are permitted. (They appear when two
   equivalence classes are merged; the two parent lists are then combined.)
   Duplicate points in parent lists are lazily eliminated: when a parent list
   is scanned and copied, duplicate points are detected and skipped. The act
   of sorting a parent list may degrade the algorithm's worst-case complexity,
   but this seems acceptable in practice.

   Please note that we are talking about detecting duplicate POINTS, that is,
   two copies of the same point in a parent list. We are NOT talking about two
   distinct points that are members of the same equivalence class. *)

module P = struct

  type parents =
    point list

  (**The [dummy] parent list is used to fill empty slots in the parent
     vector. It is never read, so it can be an arbitrary value of type
     [parents]. *)
  let dummy : parents =
    []

  (**[empty] is an empty parent list. *)
  let empty : parents =
    []

  (**[insert x parents] inserts the point [x] into the parent list
     [parents]. It returns a new parent list. *)
  let[@inline] insert (x : point) (parents : parents) : parents =
    x :: parents

  (**[filtered_iter parents f] applies the function [f] once to each unique
     point in the list [parents] that has nonnull structure. In other words,
     points that have null structure and duplicate points are skipped. *)
  let[@inline] filtered_iter (parents : parents) (f : point -> unit) =
    parents
      |> List.filter S.has_structure
      |> Array.of_list
      |> ArrayExtra.sort_and_iter_unique U.compare f

  let mem (p : point) (parents : parents) =
    List.exists (equal p) parents

end

(* -------------------------------------------------------------------------- *)

(* The parent list of the point [x], where [x] is a canonical point, contains
   all points whose structure has a child [x'] that lies in the equivalence
   class of [x]. *)

(* Because of RSE, the parent list of a point [x] can also contain points
   whose structure is [null]. These points are skipped (therefore dropped)
   when a parent list is scanned and copied. *)

(* As indicated above, duplicate points in parent lists are permitted. *)

module Parent = struct

  open P

  (**This is a vector of parent lists. It is understood as a mapping of
     canonical points to parent lists. At noncanonical points, it stores
     the value [dummy]. *)
  let parent : parents Vector.vector =
    Vector.create()

  (* Internal; can be applied to a noncanonical point. *)
  let[@inline] get (x : point) : parents =
    U.validate x;
    Vector.unsafe_get parent (index x)

  (* Internal; can be applied to a noncanonical point. *)
  let[@inline] set (x : point) (parents : parents) =
    U.validate x;
    Vector.unsafe_set parent (index x) parents

  (**[push s] declares the existence of a new point
     and associates an empty parent list with this point. *)
  let[@inline] push () =
    Vector.push parent empty

  (**[add x parent] adds the point [parent] to the parent list of the point
     [x]. This operation has constant time complexity. No attempt to detect
     duplicate parents is made. *)
  let[@inline] add (x : point) (parent : point) =
    if debug then assert (is_canonical x);
    set x (insert parent (get x))

  (**[filtered_iter x f] applies the function [f] once to each unique parent
     of the point [x] that has nonnull structure. Thus, former parents that
     now have null structure are skipped; duplicate parents are skipped. *)
  let[@inline] filtered_iter (x : point) (f : point -> unit) =
    filtered_iter (get x) f

  (**[kill x] destroys the parent list of the point [x]. This is achieved by
     overwriting the parent list of the point [x] with a dummy value. *)
  let[@inline] kill (x : point) =
    U.validate x;
    if debug then assert (is_noncanonical x);
    Vector.unsafe_set parent (index x) dummy

  let length () =
    debug_only();
    Vector.length parent

  (**[mem p x] determines whether [p] appears in [x]'s parent list.
     This function is used only while debugging. *)
  let mem (p : point) (x : point) =
    debug_only();
    mem p (get x)

end

(* -------------------------------------------------------------------------- *)

(* The pending set contains points (NOT equivalence classes).

   No point is ever inserted twice in the pending set. The pending set
   itself does not detect or eliminate duplicates. *)

(* The pending set is named [pending] in DST. *)

(* The order in which points are extracted out of the pending set does not
   affect the correctness of the algorithm, but can affect its performance.

   If [y] is an ancestor of [x] in the graph structure, then processing [x]
   eventually causes [y] to become dirty (that is, to be inserted into the
   pending set). So, when both [x] and [y] are dirty, ideally [x] should be
   processed first; otherwise, [y] would be processed twice. In summary, we
   wish to process points in a bottom-up manner, because this can reduce the
   total amount of work that we perform.

   Of course, because the graph can be cyclic, it is not always possible to
   work in a bottom-up manner. As a heuristic, we process older points
   first, because they are likely to appear "lower" in the graph structure.
   The age of a point is given by its integer index: older points have
   smaller indices. *)

module Pending = struct

  (* This priority queue relies on the ordering function [U.compare],
     which orders points based on their absolute index. Thus, older
     points, which have a smaller index, are prioritized. *)
  module Q =
    PriorityQueue.Make(U)(U.Vector)

  (**The pending set is implemented as a priority queue. *)
  let pending : Q.queue =
    Q.create()

  (**[insert x] inserts the point [x] into the pending set. This point must
     not already be a member of the pending set. *)
  let[@inline] insert (x : point) =
    Q.add pending x

  exception Empty = Q.Empty

  let[@inline] extract () : point =
    Q.extract pending

  (**[iter_and_clear f] first applies the function [f] to every point in the
     pending set, then empties the pending set. *)
  let[@inline] iter_and_clear f =
    Q.iter f pending;
    Q.clear pending

  let show () =
    Q.show U.show pending

  let length () =
    debug_only();
    Q.length pending

  let is_empty () =
    debug_only();
    Q.is_empty pending

  let mem (x : point) : bool =
    debug_only();
    Q.exists (equal x) pending

  let iter f =
    debug_only();
    Q.iter f pending

end

(* -------------------------------------------------------------------------- *)

(* The waiting queue contains equations, that is, pairs of points. *)

(* The waiting queue is named [combine] in the DST paper. *)

module Waiting = struct

  type equation =
    point * point

  (**The waiting queue is implemented as a vector. The order in which
     equations appear in the vector is irrelevant.*)
  let waiting : equation Vector.vector =
    Vector.create()

  (**[insert x y] inserts the equation [x = y] into the waiting queue. *)
  let[@inline] insert (x : point) (y : point) =
    (* If [x] and [y] lie in the same equivalence class already, then there
       is no need to insert this equation into the waiting queue. *)
    if not (equiv x y) then
      Vector.push waiting (x, y)

  (**[iter_and_clear f] first applies the function [f] to every equation in
     the waiting queue, then empties the waiting queue. *)
  let[@inline] iter_and_clear f =
    Vector.iter f waiting;
    Vector.clear waiting

  let[@inline] length () =
    debug_only();
    Vector.length waiting

  let[@inline] is_empty () =
    debug_only();
    Vector.is_empty waiting

end

(* -------------------------------------------------------------------------- *)

(* The parent lists satisfy the parent invariant:

   + For every canonical point [x],
     for every point [p] in [x]'s parent list,
     either [p] has null structure
     or [p] has nonnull structure [s]
     such that [x] is a child of [canonicalize s].

   + For every noncanonical point [x],
     [x]'s parent list is undefined (it is a [dummy] value).

   + For every point [p] with structure [s],
     [p] appears in the parent list
     of every child [x] of [canonicalize s]. *)


let parent_invariant_direct () =
  debug_only();
  U.iter @@ fun x ->
  if is_canonical x then
    Parent.filtered_iter x @@ fun p ->
    let s = Structure.canonicalize (S.get p) in
    assert (Structure.mem x s)
  else
    assert (Parent.get x == P.dummy)

let parent_invariant_reverse () =
  debug_only();
  U.iter @@ fun p ->
  let s = Structure.canonicalize (S.get p) in
  assert (Structure.forall (fun x -> Parent.mem p x) s)

let parent_invariant () =
  debug_only();
  parent_invariant_direct();
  parent_invariant_reverse()

let () = register_check parent_invariant

(* -------------------------------------------------------------------------- *)

(* The hash set and pending set satisfy the main invariant:

   + For every point [x] with nonnull structure,
     either [x] is in the hash set
       (by which we mean that [H.find x] succeeds and returns [x])
     or [x] is in the pending set.

   + Furthermore, these two disjuncts are mutually exclusive,
     and the choice between them is decided by the structure of [x]:
     if this structure is canonical then [x] is in the hash set;
     otherwise [x] is in the pending set.

   + Conversely, every point in the hash set or pending set
     has nonnull structure. *)

(* Under the assumption that the pending set is empty, this invariant has the
   following consequences:

   + Every point [x] with nonnull structure must be in the hash set
     and must have canonical structure.

   + Because the hash set cannot contain two distinct yet congruent points,
     two distinct points cannot have the same (nonnull) structure. This shows
     that redundant structure elimination (RSE) is correctly performed. *)

let main_invariant n =
  debug_only();
  (* Prepare to mark every point in the hash set and pending set. *)
  let marked = Array.make n false in
  (* If a point is marked twice, fail. Indeed, no point must appear twice in
     the pending set, in the hash set, or both in the hash set and in the
     pending set. (Of course, by construction of the hash set, no point can
     appear twice in the hash set.) *)
  let mark x =
    assert (not marked.(index x));
    marked.(index x) <- true
  in
  (* Check that every point in the hash set has nonnull canonical structure
     and mark this point. *)
  let () =
    H.iter @@ fun x ->
    assert (S.has_canonical_structure x);
    mark x
  in
  (* Check that every point in the pending set has nonnull noncanonical
     structure and mark this point. *)
  let () =
    Pending.iter @@ fun x ->
    assert (S.has_noncanonical_structure x);
    mark x
  in
  (* Check that every point with nonnull structure is marked. This ensures
     that every such point is in the hash set or in the pending set. *)
  U.iter @@ fun x ->
  if S.has_structure x then
    assert marked.(index x)

let () = register_check (fun () ->
  let n = U.population() in
  assert (S.length() = n);
  assert (Parent.length() = n);
  main_invariant n;
)

(* -------------------------------------------------------------------------- *)

(* The algorithm maintains a congruence invariant: two distinct points cannot
   have the same (nonnull) structure. In other words, two congruent points
   must be equal. *)

(* Two distinct points CAN have equivalent (nonnull) structures,
   but cannot have equal (nonnull) structures. *)

(* Because this invariant can be temporarily broken, one should not hastily
   conclude that congruence and equality are synonymous. They can be distinct
   relations. Furthermore, the congruence relation changes when the structure
   a point is updated, whereas equality is a persistent (immutable) relation. *)

(* Under the assumption that the pending set is empty, if two points have
   equivalent (nonnull) structure, then (because their structure must be
   canonical) they must have equal structure, that is, they must be congruent.
   Then, the congruence invariant implies that these points must be equal. *)

let congruence_invariant () =
  debug_only();
  (* Construct a mapping of structures to points -- the inverse of the
     structure table. Check that no structure appears twice. *)
  let module T = Hashtbl.Make(Structure) in
  let table = T.create 128 in
  U.iter @@ fun x ->
  let s = S.get x in
  if Structure.nonnull s then begin
    assert (not (T.mem table s));
    T.add table s x
  end

let () = register_check congruence_invariant

(* -------------------------------------------------------------------------- *)

(* Creating a new point without structure. *)

let fresh () : point =
  (* Create a new point, *)
  let x = U.fresh() in
  (* with null structure, *)
  S.push Structure.null;
  (* and an empty parent list. *)
  Parent.push();
  (* Invoke the observer. *)
  Trigger.new_point x;
  if verbose then
    say "Created new point %s (without structure).\n%!" (show x);
  x

(* -------------------------------------------------------------------------- *)

(* Creating a point with some structure. *)

(* Invoking [construct s] is permitted only if the pending set is empty. Then,
   the main invariant guarantees that the hash set is complete: that is, every
   point with nonnull structure must be in the hash set and must have
   canonical structure. Thus, if a point with the desired structure already
   exists, then it can be found by querying the hash set. *)

(* Because [construct] is a public function, we must ensure that, whenever the
   user has control, the pending set is empty. In other words, every public
   function can assume and must ensure that the pending set is empty. *)

(* An alternative implementation of [construct] would systematically create a
   new point with the desired structure, without querying the hash set, insert
   this point into the pending set, and stabilize the algorithm. This approach
   would be slightly simpler, but less efficient. Furthermore, it apparently
   would require relaxing the main invariant by allowing points with canonical
   structure to appear in the pending set. This approach is (implicitly)
   adopted in the DST paper. *)

let construct (s : structure) : point =

  if debug then assert (Structure.nonnull s);
  if debug then assert (Pending.is_empty());
  if verbose then
    say "Considering point creation request (with structure).\n%!";
  if verbose then
    say "  requested structure is %s.\n%!" (Structure.show s);

  (* First, canonicalize the requested structure [s]. *)
  let s = Structure.canonicalize s in
  if verbose then
    say "  canonical structure is %s.\n%!" (Structure.show s);

  (* There is no way of querying the hash set with the structure [s]. Instead,
     we must first create a point [x] with structure [s]. Then, we can query
     the hash set with [x]. *)
  let x = U.fresh() in
  S.push s;
  (* At this point, [x] does not (yet) have a parent list. *)

  (* Query the hash set to determine whether a point with structure [s]
     already exists. If not, insert [x] into the hash set. *)
  match H.find_else_add x with

  | x' ->
      (* A point [x'] with structure [s] already exists. *)
      if debug then assert (Structure.equal (S.get x') s);
      (* Undo the creation of [x] and return [x']. *)
      U.drop x;
      S.drop();
      if verbose then
        say "  existing point %s has this structure.\n%!" (show x');
      x'

  | exception Not_found ->
      (* No point with structure [s] existed in the hash set,
         so [x] has been inserted into the hash set. *)
      if verbose then say "  no existing point has this structure.\n%!";
      if verbose then say "  created new point %s.\n%!" (show x);
      if verbose then say "  hash set: %s\n%!" (H.show());
      (* create an entry for [x] in the parent vector. *)
      (* [x]'s parent list is empty. *)
      Parent.push();
      (* There remains to record that [x] is a parent of every point that
         appears in [s]. *)
      (* If a child appears several times in [s], then the point [x] will
         appear several times in this child's parent list. This is permitted.
         Duplicate entries will be detected and eliminated if and when this
         parent list is scanned. *)
      Structure.iter (fun child -> Parent.add child x) s;
      (* Invoke the observer. *)
      Trigger.new_point_with_structure x s;
      x

(* -------------------------------------------------------------------------- *)

(* When two equivalence classes are merged, DST stipulates that the victim
   must be the equivalence class that has fewer predecessors (parents). We
   adopt a different strategy and let the union-find algorithm decide which
   of the two classes is the victim and which is the survivor. *)

(* The worst-case runtime complexity remains correct. Regardless of which
   strategy the union-find algorithm uses (e.g., union-by-rank or
   union-by-size), for every point [x], the value of [U.find x] changes at
   most O(log n) times. So, assuming that the maximum arity of a structure is
   [k], for every point [x], the canonical structure of this point changes at
   most O(klog n) times. This is the number of times where [x] must be taken
   out of the hash set and re-inserted into the pending set. *)

(* In DST, the identity of the victim is decided ahead of time, so the parents
   of the victim can be taken out of the hash set before [union] is called. In
   our approach, [union] must be called first; then, the victim is identified,
   and its parents can be taken out of the hash set. This is safe, because
   [union] does not break the hash set (see module [V] above). *)

(* -------------------------------------------------------------------------- *)

(* [process_point x] processes the point [x] after this point has been
   extracted out of the pending set. It canonicalizes [x]'s structure. Then,
   it either inserts the point [x] into the hash set or schedules an equation
   [x = x'], where [x'] is an existing point with the same structure. *)

(* This function does not consult or update the pending set. *)

(* This function exhibits some analogies with [construct]. *)

(* Depending on certains details (is [x] extracted out of the pending set
   before or after calling [process_point x]? are several points at a time
   extracted out of the pending set?), the main invariant may or may not
   hold at the beginning and end of [process_point]. So, we do not call
   [check()]. *)

let[@inline] process_point x =

  if debug then parent_invariant();
  if verbose then say "Processing point %s.\n%!" (show x);
  if verbose then say "        current structure is %s.\n%!" (S.show x);

  (* [x] has been extracted out of the pending set, so its structure is not
     canonical. Therefore [x] cannot be in the hash set, and no point that is
     congruent to [x] can be in the hash set, either. *)
  if debug then assert (not (H.mem x));
  if debug then assert (S.has_noncanonical_structure x);

  (* [x] has just been extracted out of the pending set, so [x] cannot be in
     the hash set. Thus, it is safe to change [x]'s structure; this will not
     break the hash set. *)
  (* Canonicalize [x]'s structure. *)
  S.canonicalize x;
  if verbose then say "  canonicalized structure is %s.\n%!" (S.show x);

  (* Query the hash set to determine whether a point with structure [s]
     already exists. If not, insert [x] into the hash set. *)
  match H.find_else_add x with

  | exception Not_found ->
      (* No point with the same structure as [x] existed in the hash set,
         so [x] has been inserted into the hash set. *)
      if verbose then say "  no existing point has this structure.\n%!";
      if verbose then say "  inserted point %s into the hash set.\n%!" (show x);
      if verbose then say "  hash set: %s\n%!" (H.show());

  | x' ->
      (* A point [x'] with the same structure as [x] already exists in the
         hash set. (Here, the congruence invariant is broken.) *)
      if debug then assert (Structure.equal (S.get x') (S.get x));
      if verbose then say "  found point %s in the hash set.\n%!" (show x');
      (* Because [x] is not in the hash set, [x] and [x'] must be distinct points. *)
      if debug then assert (not (equal x x'));
      (* [x] and [x'] may or may not lie in the same equivalence class. *)
      (* Schedule the equation [x = x'] for later processing. *)
      if verbose then
        say "  scheduling equation %s = %s.\n%!" (show x) (show x');
      Waiting.insert x x';
      (* Redundant structure elimination (RSE). The structure of [x] is now
         redundant, because [x'] carries the same structure as [x], and the
         equation [x = x'] has been scheduled. We cannot allow two points in
         the same equivalence class to have the same structure. To eliminate
         this redundancy, we destroy the structure of [x]. Thus, the main
         invariant is preserved, even though [x] is now neither in the hash
         set nor in the pending set. And, the congruence invariant is
         repaired. *)
      S.destroy x;
      (* Any occurrence of [x] in a parent list is now garbage, as [x] has
         no structure. Parent lists are cleaned up when they are scanned. *)
      (* Invoke the observer. *)
      Trigger.point_loses_structure ~victim:x ~survivor:x'

(* -------------------------------------------------------------------------- *)

(* [process_parent survivor p] is invoked after two equivalence classes have
   been merged. [survivor] is the survivor. [p] is a parent of the victim with
   nonnull structure. *)

(* When this function is invoked, the main invariant does not hold; it has
   been broken by the [union] operation. The point of this function is to
   help repair it. *)

(* The congruence invariant does hold. It is not broken by [union]. *)

(* In short, [process_parent survivor p] records that [p] is now a parent of
   [survivor] and moves [p] from the hash set to the pending set, unless [p]
   is in the pending set already. *)

let[@inline] process_parent (survivor : point) (p : point) =
  if verbose then say "    processing parent %s.\n%!" (show p);
  if debug then assert (S.has_structure p);
  (* Because [p] is a parent of the victim, and because the victim is no
     longer canonical (the union has taken place already), [p] must have
     noncanonical structure. *)
  if debug then assert (not (Structure.is_canonical (S.get p)));
  (* [p]'s structure must NOT be canonicalized here, because [p] may be
     in the hash set, and one must not update the structure of a point
     in the hash set. *)
  (* [p] is now a parent of the survivor. *)
  Parent.add survivor p;
  (* If [p] is in the hash set, then it must be moved out of it
     and into the pending set. *)
  match H.find_and_remove p with

  | exception Not_found ->
      (* [p] is not in the hash set, therefore must be in the pending set
         already. There is nothing to do. *)
      if debug then assert (Pending.mem p);
      if verbose then say "      point %s is not in the hash set.\n%!" (show p)

  | p' ->
      (* Some point [p'] that is congruent with [p] was in the hash set, and
         has just been extracted out of it. The congruence invariant implies
         that [p] and [p'] must in fact be the same point. *)
      if debug then assert (equal p p');
      (* [p] was in the hash set, so cannot be in the pending set. *)
      if debug then assert (not (Pending.mem p));
      (* Insert it. *)
      Pending.insert p;
      (* This is the only place in the code where a point is inserted into the
         pending set. This point is in fact moved from the hash set to the
         pending set. Therefore, a point cannot appear twice in the pending
         set. *)
      if verbose then
        say "      point %s moved from hash set to pending set.\n%!" (show p);
      if verbose then say "      hash set: %s\n%!" (H.show());
      if verbose then say "      pending set: %s\n%!" (Pending.show())

(* -------------------------------------------------------------------------- *)

(* [process_equation (x, y)] processes the equation [x = y] after this
   equation has been extracted out of the waiting queue. It merges the
   equivalence classes of [x] and [y] and processes the parents of the
   victim, so that they become parents of the survivor, and are moved
   from the hash set to the pending set. *)

let process_equation (x, y) =
  check();
  if verbose then say "Processing equation %s = %s.\n%!" (show x) (show y);
  (* Canonicalize [x] and [y]. *)
  let x, y = U.find x, U.find y in
  if verbose then say "  canonical equation is %s = %s.\n%!" (show x) (show y);
  if equal x y then begin
    (* [x] and [y] are equal. There is nothing to do. *)
    if verbose then say "  equation is satisfied already.\n%!"
  end
  else begin
    (* The points [x] and [y] lie in two distinct equivalence classes,
       which we must now merge. One of [x] and [y] will be the victim;
       the other will be the survivor. *)
    let survivor = U.union x y in
    let victim = if is_canonical x then y else x in
    if debug then assert (is_noncanonical victim);
    if verbose then say "  survivor is %s, victim is %s.\n%!"
        (show survivor) (show victim);
    (* Process the parents of the victim. *)
    (* Thanks to [filtered_iter], duplicate parents are skipped, and former
       parents whose structure has been destroyed are skipped as well. *)
    if verbose then say "  processing parents of victim %s...\n%!"
        (show victim);
    Parent.filtered_iter victim (process_parent survivor);
    (* The victim no longer has a parent list. *)
    Parent.kill victim;
    (* Invoke the observer. *)
    Trigger.fusion ~victim ~survivor;
  end

(* -------------------------------------------------------------------------- *)

(* [process_equations()] processes every equation in the waiting queue. After
   this loop, the waiting queue is empty. *)

(* This corresponds to the second inner loop in the DST paper. *)

let[@inline] process_equations () =
  if verbose then
    say "About to process %d waiting equations.\n%!" (Waiting.length());
  Waiting.iter_and_clear process_equation;
  if debug then assert (Waiting.is_empty())

(* -------------------------------------------------------------------------- *)

(* If there are both waiting equations and pending points, then we want to
   process equations first.

   Processing an equation makes some points dirty (i.e., moves them to the
   pending set). Processing a dirty point requires work, as its structure must
   be updated. If we are able to mark a point dirty several times, without
   processing this point in between, then we win: we save some work.

   Furthermore, the more dirty points we have, the better chance we have of
   being able to process these points in a (rough) bottom-up manner, which
   also should save some work. *)

let rec process () =
  (* Process all equations first. *)
  process_equations();
  if debug then assert (Waiting.is_empty());
  (* Test whether the pending set is nonempty. *)
  match Pending.extract() with
  | x ->
      (* It is nonempty. Process one point and continue. *)
      process_point x;
      process()
  | exception Pending.Empty ->
      (* It is empty. We are done. *)
      if debug then assert (Waiting.is_empty());
      if debug then assert (Pending.is_empty())

(* -------------------------------------------------------------------------- *)

(* [process_points()] processes every point in the pending set, thereby
   ensuring that the pending set is empty. It inserts new equations in
   the waiting queue. *)

(* This corresponds to the first inner loop in the DST paper. *)

let[@inline] process_points () =
  if verbose then
    say "About to process %d pending points.\n%!" (Pending.length());
  (* Process every point [x] in the pending set. *)
  Pending.iter_and_clear process_point;
  if debug then assert (Pending.is_empty())

(* -------------------------------------------------------------------------- *)

(* This alternative definition of [process()] is the one of the DST paper. *)

(* It corresponds to the main loop in the DST paper. *)

(* It does not favor processing equations over processing points. Instead,
   it alternates between processing equations and processing points. *)

let[@inline] _alt_process () =
  if debug then assert (Pending.is_empty());
  while not (Waiting.is_empty()) do
    process_equations();
    process_points();
  done

(* -------------------------------------------------------------------------- *)

(* The public functions. *)

(* In debugging mode, calls to [check] are built into the public functions. *)

(* [equate] inserts an equation into the waiting queue, and [waiting] does not
   influence [check], so there is no need to build [check] into [equate]. *)

(* A question is, when should [process()] be invoked? In other words, when do
   we wish to ensure that we have a stable state, where the waiting queue and
   pending set are empty? *)

(* [fresh] does not require stability. *)

(* [construct] does not require stability. However, if we do not have a stable
   state, then [construct] might create a fresh point, whereas if a stable
   state had been obtained first, then [construct] would have re-used an
   existing point. *)

(* [equate] does not require stability. On the contrary, since we wish to favor
   processing equations over processing points, it is desirable to allow the
   user to invoke [equate] outside of a stable state. *)

(* [equiv] requires stability. *)

(* At the moment, we allow [construct] outside of a stable state. Thus, we
   invoke [process()] only at the beginning of [equiv]. *)

let[@inline] fresh () =
  let x = fresh() in
  check();
  x

let[@inline] construct s =
  assert (Structure.nonnull s);
  let x = construct s in
  check();
  x

let[@inline] equate (x : point) (y : point) =
  Waiting.insert x y

let[@inline] equiv x y =
  process();
  check();
  equiv x y

module Match (Discr : STRUCTURE_DISCR with type 'a structure = 'a GStructure.t) = struct
  type 'v pattern =
    | Var of 'v
    | S of 'v pattern Discr.structure

  type 'v subst = ('v * point) list

  let instantiate p env =
    let rec inst = function
      | Var v ->
        List.assoc v env
      | S s -> construct (GStructure.map inst s)
    in inst p

  (** For each equivalence class of points, we maintain a partition of
      the set of points per discriminant.
      We do not remove points from this set when they lose their structure
      (because our point-set data structure is just a vector, without an
      efficient [remove] operation), only on the next traversal,
      so points with null structure may remain in the set.
  *)
  module PointSet = U.Vector
  module ByDiscr = Hashtbl.Make(Discr)
  type class_partition = PointSet.t ByDiscr.t
  module Partitions = U.HashMap(U)(struct type t = class_partition end)
  type partitions = Partitions.t

  (* First we define the partitions from the current state, then
     we install watchers to maintain them. *)
  let partitions : partitions =
    (* First restore the congruence invariants, *)
    process (); check ();

    let partitions = Partitions.create () in
    (* then iterate over all points with structure and add them
       to the right point-set. *)
    H.iter (fun x ->
      let repr = U.find x in
      let partition =
        try Partitions.find partitions repr
        with Not_found ->
          let partition = ByDiscr.create 1 in
          let absent = Partitions.replace partitions repr partition in
          assert absent;
          partition
      in
      let discr = Discr.discriminate (S.get x) in
      let point_set =
        try ByDiscr.find partition discr
        with Not_found ->
          let point_set = PointSet.create () in
          ByDiscr.replace partition discr point_set;
          point_set
      in
      PointSet.push point_set x
    );
    partitions

  let partitions_invariant () =
    partitions |> Partitions.iter @@ fun repr partition ->
    assert (U.is_representative repr);
    partition |> ByDiscr.iter @@ fun discr point_set ->
    point_set |> PointSet.iter @@ fun x ->
    assert (U.equiv x repr);
    let s = S.get x in
    if Structure.nonnull s then
      assert Discr.(equal (discriminate s) discr);
    ()

  let () = register_check partitions_invariant

  let () = Watch.new_point (fun x ->
    say "Watch.new_point %d\n" (x :> int)
  )

  (* When a new point appears, we populate a single-element partition
     that contains the point itself. *)
  let () = Watch.new_point_with_structure (fun x s ->
    let discr = Discr.discriminate s in
    assert (is_canonical x);
    let point_set = PointSet.of_list [x] in
    let partition = ByDiscr.create 1 in
    ByDiscr.add partition discr point_set;
    let absent = Partitions.add_if_absent partitions x partition in
    assert absent;
  )

  (* When two equivalence classes get fused, we fuse their partitions together. *)
  let () = Watch.fusion (fun ~victim ~survivor ->
    match Partitions.find_value_and_remove partitions victim with
    | exception Not_found -> ()
    | victim_partition ->
      if not (Partitions.mem partitions survivor) then begin
        let absent = Partitions.replace partitions survivor victim_partition in
        assert absent
      end else begin
        let survivor_partition = Partitions.find_value partitions survivor in
        victim_partition |> ByDiscr.iter (fun discr victim_set ->
          match ByDiscr.find survivor_partition discr with
          | exception Not_found ->
            ByDiscr.add survivor_partition discr victim_set
          | survivor_set ->
            PointSet.append survivor_set victim_set
        )
      end
  )

  (* We iterate on the point-set represented as vector,
     removing the points with a null structure at the same time. *)
  let pointset_iter f point_set =
    let length = ref (PointSet.length point_set) in
    let cur = ref 0 in
    while !cur < !length do
      let x = PointSet.unsafe_get point_set !cur in
      let s = S.get x in
      if Structure.nonnull s then begin
        f x s;
        incr cur;
      end else begin
        let x' = PointSet.pop_last point_set in
        decr length;
        if !cur < !length then
          PointSet.unsafe_set point_set !cur x'
      end
    done
  

  (* A naive implementation of rule rewriting, where we consider all
     terms during each rewriting step. Instead we should do the following:
     - compute a discrimination tree from our set of lhs patterns
     - use a watcher on new structures to fire rewrite rules
  *)
  let find_all (type v) (p : v pattern) (yield : point -> v subst -> unit) : unit =
    let open struct
      type 'r iter = ('r -> unit) -> unit
      type ('r1, 'r2) iter2 = ('r1 -> 'r2 -> unit) -> unit
      type 'p matcher = v subst -> 'p -> (point, v subst) iter2
    end in

    let bind_or_test env v x yield =
      match List.assoc v env with
      | exception Not_found -> yield x ((v, x) :: env)
      | y -> if equal x y then yield x env else ()
    in

    let rec match_all : v pattern matcher
      = fun env p yield ->
        partitions |> Partitions.foreach_key @@ fun repr ->
        match_in_class repr env p yield
 
    and match_in_class : Repr.t -> v pattern matcher
      = fun repr env p yield ->
      match p with
      | Var v -> bind_or_test env v repr yield
      | S ps ->
        match Partitions.find partitions repr with
        | exception Not_found -> ()
        | partition ->
          match_in_partition partition env ps yield
  
    and match_in_partition : class_partition -> v pattern Discr.structure matcher
      = fun partition env ps yield ->
        let discr = Discr.discriminate ps in
        ByDiscr.find_all partition discr |> List.iter @@ fun point_set ->
        match_in_point_set point_set env ps yield

    and match_in_point_set : PointSet.t -> v pattern Discr.structure matcher
      = fun point_set env ps yield ->
        pointset_iter (fun x s ->
          match_at_point x s env ps yield
        ) point_set
  
    and match_at_point : point -> structure -> v pattern Discr.structure matcher =
      fun x s env ps yield ->
      let cur_iter : 'v subst iter ref = ref (fun yield -> yield env) in
      Discr.iter2 (fun p' x' ->
        let prev_iter = !cur_iter in
        cur_iter := fun yield ->
          prev_iter @@ fun env' ->
          match_in_class (U.find x') env' p' (fun _p env -> yield env)
      ) ps s;
      !cur_iter (yield x)
    in match_all [] p yield

  let equate lhs rhs =
    find_all lhs (fun p env ->
      let q = instantiate rhs env in
      equate p q
    )

  type 'v rule = 'v pattern * 'v pattern
  let rewrite rules =
    let compute_num_terms () =
      process (); check ();
      H.HashSet.cardinal H.h
    in
    let rec loop ~num_terms =
      List.iter (fun (lhs, rhs) -> equate lhs rhs) rules;
      let num_terms_after = compute_num_terms () in
      if num_terms_after = num_terms then ()
      else loop ~num_terms:num_terms_after
    in loop ~num_terms:(compute_num_terms ())
end

(* -------------------------------------------------------------------------- *)

end (* Make *)
