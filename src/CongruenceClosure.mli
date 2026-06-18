(**The congruence closure algorithm is parameterized over the structure of
   terms.

   This information determines what function symbols exist as well as the
   arity of each function symbol. It is usually known as a "first-order
   signature".

   Here, it is represented in an abstract away as a parameterized type ['a t].
   A value of type ['a t] can be thought of as a tree of depth 1 whose root
   carries a certain function symbol and whose leaves have type ['a].

   As a special case, we require the type ['a t] to contain a special value
   [null], which represents the absence of a tree. (It does not represent an
   ordinary tree with zero leaves.) Thus, the type ['a t] effectively
   represents an optional structure. This lets us remove the need to work with
   values of type ['a t option]. *)
module type STRUCTURE = sig

  (**A value of type ['a t] represents an optional tree of depth 1, whose
     leaves have type ['a]. *)
  type 'a t

  (**The special value [null] represents the absence of a tree. *)
  val null    : 'a t

  (**[nonnull s] determines whether the structure [s] is not [null]. *)
  val nonnull : 'a t -> bool

  (**[equal equal s1 s2] determines whether the structures [s1] and [s2] are
     equal. The parameter [equal] is used to compare leaves. *)
  val equal   : ('a -> 'a -> bool) -> ('a t -> 'a t -> bool)

  (**[hash hash s] computes a hash code for the structure [s]. The parameter
     [hash] is used to compute a hash code for each of the leaves. *)
  val hash    : ('a -> int) -> ('a t -> int)

  (**[iter iter s] applies the function [iter] successively to each leaf of
     the structure [s]. *)
  val iter    : ('a -> unit) -> 'a t -> unit

  (**[map map s] transforms the structure [s] by applying the transformation
     [map] to each leaf. *)
  val map     : ('a -> 'b) -> 'a t -> 'b t

  (**[show show s] converts the structure [s] to a human-readable string.
     The parameter [show] is used to convert the leaves. *)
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

(**[Make(Structure)()] creates a fresh instance of the congruence closure
   algorithm. This instance has mutable internal state. *)
module Make (Structure : STRUCTURE) () : sig

  (** A point can be thought of as a variable [x]. *)
  type point

  (**A structure is a term of depth 1 whose leaves are points.
     Examples of structures are [f(x)] and [g(x, y)]. *)
  type structure =
    point Structure.t

  (**[fresh()] creates a new point. This point carries no structure:
     that is, no equality about it is known. *)
  val fresh : unit -> point

  (**[construct s] returns a point [x] whose structure is [s] or equivalent
     to [s]. In other words, it returns a point [x] such that the equation
     [x = s] holds. This may be a new point or a pre-existing point: indeed,
     a point with the d
esired structure may already exist. The structure [s]
     must be nonnull. *)
  val construct : structure -> point

  (**[equate x y] imposes the equation [x = y]. *)
  val equate : point -> point -> unit

  (**[equiv x y] determines whether the equation [x = y] follows from the
     equations imposed by previous calls to [construct] and [equate]. In
     other words, it determines whether [x] and [y] are related by the least
     congruence relation that includes these equations. *)
  val equiv : point -> point -> bool

  (**The operation of the congruence closure algorithm can be observed
     by declaring observers of several types of events, such as the
     creation of new points, the fusion of two equivalence classes, and
     so on. This allows the user to maintain certain data structures
     which the congruence closure algorithm itself does not need.

     For each type of event, zero, one, or several observers can be
     installed. When an event takes place, its observers are invoked in
     an arbitrary order.

     An observer must {i not} affect the operation of the algorithm by
     invoking one of the above functions. *)
  module Watch : sig

    (**A "new point" event takes place when a new point, without
       structure, is created. In other words, it takes place when
       [fresh()] is invoked. *)
    type new_point =
      point -> unit

    (**A "new point with structure" event takes place when a new point,
       with nonnull structure [s], is created. This occurs when
       [construct s] is invoked, provided no point with structure [s]
       exists already. *)
    type new_point_with_structure =
      point -> structure -> unit

    (**A "fusion" event takes place when two equivalence classes have
       just been merged. The first point is the victim, that is, the
       representative of the equivalence class that has disappeared.
       The second point is the survivor, that is, the representative
       of the remaining equivalence class. *)
    type fusion =
      victim:point -> survivor:point -> unit

    (**A "point loses structure" event takes place when a point that has
       nonnull structure loses its structure. This happens when the
       congruence closure algorithm detects that two points in the same
       equivalence class have the same structure. *)
    type point_loses_structure =
      victim:point -> survivor:point -> unit

    (**[new_point o] installs [o] as an observer of "new point" events. *)
    val new_point : new_point -> unit

    (**[new_point_with_structure o] installs [o] as an observer of "new
       point with structure" events. *)
    val new_point_with_structure : new_point_with_structure -> unit

    (**[fusion o] installs [o] as an observer of "fusion" events. *)
    val fusion : fusion -> unit

    (**[point_loses_structure o] installs [o] as an observer of "point
       loses structure" events. *)
    val point_loses_structure : point_loses_structure -> unit

  end

  module Match (Discr : STRUCTURE_DISCR with type 'a structure = 'a Structure.t) : sig
    type 'v pattern =
    | Var of 'v
    | S of 'v pattern Discr.structure

    type 'v subst = ('v * point) list

    val instantiate : 'v pattern -> 'v subst -> point

    val find_all : 'v pattern -> (point -> 'v subst -> unit) -> unit

    type 'v rule = 'v pattern * 'v pattern
    val rewrite : 'v rule list -> unit
  end
end
