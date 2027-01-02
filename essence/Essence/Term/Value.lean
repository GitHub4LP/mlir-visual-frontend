module

public import Essence.Term.Data

/-! Builtin type constructors use the same terms as user declarations. -/

@[expose] public section

namespace Essence.Term

def intTy (w : Int) (sign : String := "signless") : Term :=
  .ctor "builtin" "int" [.atom (.int w), .atom (.str sign)]

def floatTy (kind : String) (w : Int) : Term :=
  .ctor "builtin" "float" [.atom (.str kind), .atom (.int w)]

def indexTy : Term := .ctor "builtin" "index" []
def noneTy  : Term := .ctor "builtin" "none" []
def complexTy (elem : Term) : Term := .ctor "builtin" "complex" [elem]

def unrankedShape : Term := .ctor "builtin" "unranked" []
def rankedShape (dims : List Term) : Term := .ctor "builtin" "shape" [.list dims]

def tensorTy (shape elem : Term) (enc : Term := unitAttr) : Term :=
  .ctor "builtin" "tensor" [shape, elem, enc]

def memrefTy (shape elem : Term) (layout : Term := unitAttr) (space : Term := intAtom 0) : Term :=
  .ctor "builtin" "memref" [shape, elem, layout, space]

def vectorTy (fixed scalable : List Term) (elem : Term) : Term :=
  .ctor "builtin" "vector" [.list fixed, .list scalable, elem]

def fnTy (inputs outputs : List Term) : Term :=
  .ctor "builtin" "fn" [.list inputs, .list outputs]

def tupleTy (elems : List Term) : Term :=
  .ctor "builtin" "tuple" [.list elems]

end Essence.Term
