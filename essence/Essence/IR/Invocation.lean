module

public import Essence.IR.Symbols
import all Essence.Term

/-! A call reads the callee through a field or an SSA operand. Only a
    declared type law relates that read to the forwarded positions. -/

@[expose] public section
namespace Essence

def Forwarded.bind (f : Forwarded) (target : VarId) (args results : List ValueId) : Constraint :=
  .termSat target (FunctionSig.binding ((f.args.select args).map valTVar)
    ((f.results.select results).map valTVar))

theorem Forwarded.bind_iff (ρ : Env) (f : Forwarded) (target args results) :
    satConstraint ρ (f.bind target args results) ↔
      decodeFunctionSig? (ρ.tVal target) = some
        ⟨(f.args.select args).map (ρ.tVal ∘ valTVar),
          (f.results.select results).map (ρ.tVal ∘ valTVar)⟩ := by
  simp only [bind, satConstraint, FunctionSig.binding_iff, List.map_map]

/-- The signature of a direct call is a use-site variable. A callee
    obtained from SSA needs a separate law identifying its type. -/
def SymbolMech.bindArguments (m : SymbolMech) (owner : NodeId)
    (args results : List ValueId) : List Constraint :=
  match m.invocation? with
  | some (.direct ..) =>
    if m.sameCallTypes then
      m.direct?.toList.map fun (u, f) => f.bind (nsVar owner u.signature) args results
    else []
  | some (.indirect i f) =>
    if !m.calleeTypeIsSignature then [] else
      args[i]?.toList.map fun v =>
        if m.sameCallTypes then f.bind (valTVar v) args results
        else .termSat (valTVar v) (FunctionSig.arity f.args.count f.results.count)
  | _ => []

def IRNode.callBindings (n : IRNode) :=
  n.schema.mechanisms.symbol.bindArguments n.id n.operandVals.flatten n.resultVals.flatten

theorem SymbolMech.bindArguments_map (m : SymbolMech) (xs ys : List ValueId) (a b : ValueId → ValueId)
    {ρ η : Env} {p q : NodeId}
    (localEq : ∀ v, ρ.tVal (nsVar p v) = η.tVal (nsVar q v))
    (inputs : ∀ v, ρ.tVal (valTVar (a v)) = η.tVal (valTVar v))
    (outputs : ∀ v, ρ.tVal (valTVar (b v)) = η.tVal (valTVar v)) :
    (m.bindArguments p (xs.map a) (ys.map b)).map (satConstraint ρ) =
      (m.bindArguments q xs ys).map (satConstraint η) := by
  have direct (x : SymbolUseSpec × Forwarded) :
      satConstraint ρ (x.2.bind (nsVar p x.1.signature) (xs.map a) (ys.map b)) =
      satConstraint η (x.2.bind (nsVar q x.1.signature) xs ys) := by
    simp [Forwarded.bind_iff, Span.select_map, Function.comp_def, localEq, inputs, outputs]
  have indirect (f : Forwarded) (v : ValueId) :
      satConstraint ρ (f.bind (valTVar (a v)) (xs.map a) (ys.map b)) =
      satConstraint η (f.bind (valTVar v) xs ys) := by
    simp [Forwarded.bind_iff, Span.select_map, Function.comp_def, inputs, outputs]
  unfold bindArguments
  split
  · split
    · simp [Function.comp_def, direct]
    · rfl
  · split
    · rfl
    · cases m.sameCallTypes with
      | false => simp [List.getElem?_map, Option.toList_map, Function.comp_def,
          satConstraint, FunctionSig.arity_iff, inputs]
      | true => simp [List.getElem?_map, Option.toList_map, Function.comp_def, indirect]
  · rfl

/-- Preserve the provider, selected positions and dependencies when no
    exact equation is available. -/
def OpSchema.callChecks (s : OpSchema) : List OpaquePred :=
  let m := s.mechanisms.symbol
  let sizes (f : Forwarded) := [f.args.start, f.args.count, f.results.start, f.results.count]
  let check (kind : String) (indices : List Nat) (extra : List VarId := []) :=
    [OpaquePred.mk ("call." ++ kind ++ ":" ++ s.fullName)
      (extra ++ s.properties.flatMap PropertySlot.variables)
      (indices.map (fun i => .const (Int.ofNat i))) ((s.operands ++ s.results).map (·.rangeVar))]
  match m.invocation? with
  | none => []
  | some .pending => check "roles" []
  | some (.indirect i f) =>
    if m.sameCallTypes && m.calleeTypeIsSignature then [] else check "indirect" (i :: sizes f)
  | some (.direct key f) =>
    if m.sameCallTypes then [] else
      check ("direct:" ++ key) (sizes f) (m.direct?.toList.map fun x => x.1.signature)

#print axioms Forwarded.bind_iff
#print axioms SymbolMech.bindArguments_map

end Essence
