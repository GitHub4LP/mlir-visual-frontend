module

public import Essence.IR.Positions

/-! Instantiate local effects and fold declared recursive effects and speculation. -/

public section

namespace Essence

/-- A slot annotation covers its whole group. An absent optional group
    contributes no effects. An invalid index has no usable target evidence. -/
def instantiateEffectTargets (n : IRNode) (t : EffectTarget) : List EffectTarget :=
  let group (vs : Option (List ValueId)) := (vs.map (·.map EffectTarget.val)).getD [.global]
  match t with
  | .operandSlot idx => group n.operandVals[idx]?
  | .resultSlot idx => group n.resultVals[idx]?
  | .supported ex =>
    if ex.valid && ex.widths == n.resultVals.map List.length then
      [.through (Exposure.read ex.positions n.resultVals.flatten) (Exposure.read ex.owners n.resultVals.flatten)]
    else [.global]
  | other => [other]

def instantiateNodeOwnEffects (n : IRNode) : EffectSet :=
  if !aliasSlotsValid n then .unknown else
  match n.schema.mechanisms.effect.effects with
  | .unknown => .unknown
  | .known es => .known (es.flatMap fun e =>
      (instantiateEffectTargets n e.target).map fun t => { e with target := t })

mutual
/-- L6: Effective memory effects of a node, recursively aggregating child regions when
    `recursiveMemoryEffects = true`. -/
def effectiveEffectsNode (n : IRNode) : EffectSet :=
  let own := instantiateNodeOwnEffects n
  if n.schema.mechanisms.effect.recursiveMemoryEffects then
    EffectSet.union own (effectiveEffectsRegions n.regions)
  else own
termination_by sizeOf n

def effectiveEffectsRegions : List IRRegion → EffectSet
  | [] => .empty
  | r :: rs => EffectSet.union (effectiveEffectsRegion r) (effectiveEffectsRegions rs)
termination_by rs => sizeOf rs

def effectiveEffectsRegion (r : IRRegion) : EffectSet :=
  effectiveEffectsBlocks r.blocks
termination_by sizeOf r

def effectiveEffectsBlocks : List IRBlock → EffectSet
  | [] => .empty
  | ⟨_, _, nodes⟩ :: bs => EffectSet.union (effectiveEffectsNodes nodes) (effectiveEffectsBlocks bs)
termination_by bs => sizeOf bs

def effectiveEffectsNodes : List IRNode → EffectSet
  | [] => .empty
  | n :: ns =>
      EffectSet.union (effectiveEffectsNode n) (effectiveEffectsNodes ns)
termination_by ns => sizeOf ns
end

mutual
/-- L6: Effective speculatability resolving `.recursive` via conservative lattice meet. -/
def effectiveSpecNode (n : IRNode) : Speculatability :=
  match n.schema.mechanisms.effect.speculatability with
  | .recursive => effectiveSpecRegions n.regions
  | other      => other
termination_by sizeOf n

def effectiveSpecRegions : List IRRegion → Speculatability
  | [] => .always
  | r :: rs => Speculatability.meet (effectiveSpecRegion r) (effectiveSpecRegions rs)
termination_by rs => sizeOf rs

def effectiveSpecRegion (r : IRRegion) : Speculatability :=
  effectiveSpecBlocks r.blocks
termination_by sizeOf r

def effectiveSpecBlocks : List IRBlock → Speculatability
  | [] => .always
  | ⟨_, _, nodes⟩ :: bs => Speculatability.meet (effectiveSpecNodes nodes) (effectiveSpecBlocks bs)
termination_by bs => sizeOf bs

def effectiveSpecNodes : List IRNode → Speculatability
  | [] => .always
  | n :: ns => Speculatability.meet (effectiveSpecNode n) (effectiveSpecNodes ns)
termination_by ns => sizeOf ns
end

/-- Collect all SSA values locally allocated by `.alloc` effects inside `r`. -/
def collectLocalAllocs (effs : EffectSet) (boundInputs : List ValueId) : List ValueId :=
  match effs with
  | .unknown => []
  | .known es =>
      es.filterMap fun e =>
        if e.kind == .alloc then
          match e.target with
          | .val v => if boundInputs.contains v then none else some v
          | _ => none
        else none

end Essence
