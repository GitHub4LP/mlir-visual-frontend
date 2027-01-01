module

public import Essence.Constraints.Product
import all Essence.Term

/-! A callable signature is an ordered pair of type families. -/

@[expose] public section
namespace Essence

/-- Structured function signature extracted from a `builtin.function` type term. -/
structure FunctionSig where
  inputs  : List Term
  outputs : List Term
  deriving DecidableEq, Repr

/-- Decode `builtin.fn [list ins, list outs]` or `builtin.function [tuple ins, tuple outs]`. -/
def decodeFunctionSig? : Term → Option FunctionSig
  | .ctor "builtin" "fn" [.list ins, .list outs] =>
      some { inputs := ins, outputs := outs }
  | .ctor "builtin" "function" [.ctor "builtin" "tuple" ins, .ctor "builtin" "tuple" outs] =>
      some { inputs := ins, outputs := outs }
  | _ => none

/-- Encode a `FunctionSig` back into a canonical `builtin.fn` term. -/
def encodeFunctionSig (sig : FunctionSig) : Term :=
  .ctor "builtin" "fn" [.list sig.inputs, .list sig.outputs]

theorem decode_encode_functionSig (sig : FunctionSig) :
    decodeFunctionSig? (encodeFunctionSig sig) = some sig := by
  rfl

namespace FunctionSig

def domains (f : FunctionSig) : List TermConstraint × List TermConstraint :=
  (f.inputs.map .eqConst, f.outputs.map .eqConst)

def pattern (outer inner : TermHead) (xs ys : List TermConstraint) : TermConstraint :=
  .product outer [.product inner xs, .product inner ys]

def requires (xs ys : List TermConstraint) : TermConstraint :=
  .anyOf [pattern (.ctor "builtin" "fn") .list xs ys,
    pattern (.ctor "builtin" "function") (.ctor "builtin" "tuple") xs ys]

def binding (xs ys : List VarId) :=
  requires (TermConstraint.reads xs) (TermConstraint.reads ys)

def arity (ins outs : Nat) :=
  requires (List.replicate ins .any) (List.replicate outs .any)

private theorem pattern_iff (ρ : Env) (t : Term) (a b : TermHead) (xs ys : List TermConstraint) :
    satTermC ρ t (pattern a b xs ys) ↔
      ∃ ins outs, t = a.pack [b.pack ins, b.pack outs] ∧
        satTermCParams ρ ins xs ∧ satTermCParams ρ outs ys := by
  rw [pattern, satTermC_product]
  constructor
  · rintro ⟨_ | ⟨x, _ | ⟨y, _ | tail⟩⟩, rfl, h⟩ <;>
      simp [satTermCParams, satTermC_product] at h
    obtain ⟨⟨ins, rfl, l⟩, ⟨outs, rfl, r⟩⟩ := h
    exact ⟨_, _, rfl, l, r⟩
  · rintro ⟨ins, outs, rfl, l, r⟩
    exact ⟨_, rfl, by simp [satTermCParams, satTermC_product, l, r]⟩

theorem requires_iff (ρ : Env) (t : Term) (xs ys : List TermConstraint) :
    satTermC ρ t (requires xs ys) ↔
      ∃ sig, decodeFunctionSig? t = some sig ∧
        satTermCParams ρ sig.inputs xs ∧ satTermCParams ρ sig.outputs ys := by
  rw [requires, satTermC]
  simp only [satTermCAny, or_false, pattern_iff, TermHead.pack]
  constructor
  · rintro (⟨i,o,rfl,l,r⟩ | ⟨i,o,rfl,l,r⟩) <;> exact ⟨⟨i,o⟩, rfl, l, r⟩
  · rintro ⟨sig, decoded, l, r⟩
    unfold decodeFunctionSig? at decoded
    split at decoded
    · cases decoded
      exact .inl ⟨_, _, rfl, l, r⟩
    · cases decoded
      exact .inr ⟨_, _, rfl, l, r⟩
    · contradiction

theorem binding_iff (ρ : Env) (t : Term) (xs ys : List VarId) :
    satTermC ρ t (binding xs ys) ↔
      decodeFunctionSig? t = some ⟨xs.map ρ.tVal, ys.map ρ.tVal⟩ := by
  simp only [binding, requires_iff, satTermCParams_reads]
  constructor
  · rintro ⟨⟨i, o⟩, dec, rfl, rfl⟩
    exact dec
  · exact fun h => ⟨_, h, rfl, rfl⟩

private theorem anyParams (ρ : Env) (ts : List Term) (n : Nat) :
    satTermCParams ρ ts (List.replicate n .any) ↔ ts.length = n := by
  induction n generalizing ts <;> cases ts <;>
    simp_all [List.replicate_succ, satTermCParams, satTermC]

theorem arity_iff (ρ : Env) (t : Term) (ins outs : Nat) :
    satTermC ρ t (arity ins outs) ↔
      ∃ sig, decodeFunctionSig? t = some sig ∧ sig.inputs.length = ins ∧ sig.outputs.length = outs := by
  simp only [arity, requires_iff, anyParams]

#print axioms requires_iff
#print axioms arity_iff
#print axioms binding_iff

end FunctionSig
end Essence
