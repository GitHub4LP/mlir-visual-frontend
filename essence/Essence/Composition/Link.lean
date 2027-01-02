module

public import Essence.Composition.Enclose
public import Essence.Morphism.Call

/-! A closed table must supply the targets of direct invocations.
    Only a declared type law requires exact argument and result checks. -/

@[expose] public section

namespace Essence.Enclose

def resolve (site : SymbolSite) (use : SymbolUseSpec) : Build SymbolEntry := do
  let n := site.node
  let some path := resolveNodeSymUsePath? n use
    | throw (.unknown, s!"unresolved invocation field {n.id}.{use.propVar}")
  let some entry := n.resolveUse? site.table use
    | throw (.reject, s!"missing invocation target {String.intercalate "::" path} at {n.id}")
  unless (n.schema.mechanisms.symbol.bindUse use).matchesEntry entry do
    throw (.reject, s!"incompatible invocation target {entry.name} at {n.id}")
  return entry

theorem resolve_sound {site u e} (ok : resolve site u = .ok e) :
    site.node.resolveUse? site.table u = some e ∧
    (site.node.schema.mechanisms.symbol.bindUse u).matchesEntry e := by
  unfold resolve at ok
  simp only [bind, pure, Except.bind] at ok
  iterate 3 split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption, by assumption⟩

def domain (types : Inline.Types) (v : ValueId) : TermConstraint :=
  ((types.lookup v).map TermConstraint.eqConst).getD .any

def link (site : SymbolSite) (types : Inline.Types) : Build Unit := do
  let n := site.node
  let m := n.schema.mechanisms.symbol
  let some (use, f) := m.direct? | return
  let entry ← resolve site use
  if m.sameCallTypes then
    let some ds := entry.domains? | throw (.unknown, s!"no signature for {entry.name} at {n.id}")
    let verdict := f.check n ds (domain types)
    if verdict != .accept then
      throw (verdict, s!"signature mismatch for {entry.name} at {n.id}")

theorem link_sound {site types u f} (ok : link site types = .ok ())
    (direct : site.node.schema.mechanisms.symbol.direct? = some (u, f))
    (exactTypes : site.node.schema.mechanisms.symbol.sameCallTypes) :
    ∃ e ds, site.node.resolveUse? site.table u = some e ∧ e.domains? = some ds ∧
      f.arity = (ds.1.length, ds.2.length) ∧
      Forwarded.Models (domain types) (f.args.select site.node.operandVals.flatten) ds.1 ∧
      Forwarded.Models (domain types) (f.results.select site.node.resultVals.flatten) ds.2 := by
  simp only [link, direct, bind, Except.bind, exactTypes, ↓reduceIte] at ok
  split at ok <;> try contradiction
  rename_i entry found
  split at ok <;> try contradiction
  rename_i ds got
  split at ok <;> try contradiction
  rename_i good
  simp only [bne_iff_ne, not_not] at good
  exact ⟨entry, ds, (resolve_sound found).1, got, (Forwarded.check_sound good).2⟩

#print axioms resolve_sound
#print axioms link_sound

end Essence.Enclose
