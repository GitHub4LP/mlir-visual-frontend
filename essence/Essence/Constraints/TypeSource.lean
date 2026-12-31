module

public import Essence.Constraints.Fixed
import all Essence.Term

/-! An expression for a forced term. Its free variables are supplied by the
    caller. A failed read or constructor mismatch cannot manufacture a value. -/

@[expose] public section

namespace Essence

inductive TypeSource where
  | literal (value : Term)
  | input (name : VarId)
  | make (dialect name : String) (args : List TypeSource)
  | field (dialect name : String) (index : Nat) (base : TypeSource)
  deriving Repr

namespace TypeSource

abbrev Inputs := VarId → Option Term
abbrev Table := List (VarId × TypeSource)

mutual
def eval (read : Inputs) : TypeSource → Option Term
  | .literal t => some t
  | .input v => read v
  | .make d n xs => (evalArgs read xs).map (.ctor d n)
  | .field d n i x => do
    let .ctor d' n' ts ← x.eval read | none
    guard (d == d' && n == n')
    ts[i]?

def evalArgs (read : Inputs) : List TypeSource → Option (List Term)
  | [] => some []
  | x :: xs => return (← x.eval read) :: (← evalArgs read xs)
end

def Valid (ρ : Env) (read : Inputs) (tab : Table) : Prop :=
  ∀ v src, (v, src) ∈ tab → src.eval read = some (ρ.tVal v)

variable {ρ : Env} {read : Inputs} {tab : Table}

theorem Valid.get (ok : Valid ρ read tab) {v src} (h : tab.lookup v = some src) :
    src.eval read = some (ρ.tVal v) := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  exact ok _ _ (by simp)

theorem valid_append {xs ys : Table} :
    Valid ρ read (xs ++ ys) ↔ Valid ρ read xs ∧ Valid ρ read ys := by
  simp only [Valid, List.mem_append, or_imp, forall_and]

/- A constructor needs every field. A conjunction may supply several
    independent ways to determine the same value. -/
mutual
def build (tab : Table) : TermConstraint → Option TypeSource
  | .var v inner => (tab.lookup v).orElse fun _ => build tab inner
  | .param d n ps => (args tab ps).map (.make d n)
  | .allOf cs => firstKnown tab cs
  | c => c.fixed?.map .literal

def args (tab : Table) : List TermConstraint → Option (List TypeSource)
  | [] => some []
  | c :: cs => return (← build tab c) :: (← args tab cs)

def firstKnown (tab : Table) : List TermConstraint → Option TypeSource
  | [] => none
  | c :: cs => (build tab c).orElse fun _ => firstKnown tab cs
end

private theorem byFixed (d : TermConstraint) (t : Term) (src : TypeSource)
    (h : satTermC ρ t d) (e : d.fixed?.map literal = some src) : src.eval read = some t := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [d.fixed_sound ρ t u h hu]; rfl

mutual
theorem build_sound (ok : Valid ρ read tab) : ∀ (d : TermConstraint) (t : Term) (src : TypeSource),
    satTermC ρ t d → build tab d = some src → src.eval read = some t
  | .var v inner, t, src, h, e => by
    rw [satTermC] at h
    cases he : tab.lookup v with
    | none =>
      simp [build, he] at e
      exact build_sound ok inner t src h.2 e
    | some val =>
      simp [build, he] at e
      subst src
      exact (ok.get he).trans (congrArg some h.1)
  | .param d n ps, t, src, h, e => by
    obtain ⟨es, found, rfl⟩ := Option.map_eq_some_iff.mp e
    cases t <;> simp [satTermC] at h
    obtain ⟨rfl, rfl, valid⟩ := h
    simp [eval, args_sound ok ps _ es valid found]
  | .allOf cs, t, src, h, e => by
    rw [satTermC] at h
    exact firstKnown_sound ok cs t src h e
  | .any, _, _, h, e | .base .., _, _, h, e | .eqConst .., _, _, h, e
  | .test .., _, _, h, e | .listOf .., _, _, h, e | .intVal .., _, _, h, e
  | .anyOf .., _, _, h, e => by exact byFixed _ _ _ h e

theorem args_sound (ok : Valid ρ read tab) : ∀ cs ts es,
    satTermCParams ρ ts cs → args tab cs = some es → evalArgs read es = some ts
  | [], [], _, _, e => by cases e; rfl
  | c :: cs, t :: ts, _, h, e => by
    simp only [satTermCParams] at h
    simp only [args, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨v, hv, vs, hvs, rfl⟩ := e
    simp [evalArgs, build_sound ok c t v h.1 hv, args_sound ok cs ts vs h.2 hvs]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [satTermCParams] at h

theorem firstKnown_sound (ok : Valid ρ read tab) : ∀ cs t src,
    satTermCAll ρ t cs → firstKnown tab cs = some src → src.eval read = some t
  | [], _, _, _, e => by contradiction
  | c :: cs, t, src, h, e => by
    simp only [satTermCAll] at h
    cases he : build tab c with
    | none =>
      simp [firstKnown, he] at e
      exact firstKnown_sound ok cs t src h.2 e
    | some val =>
      simp [firstKnown, he] at e
      subst src
      exact build_sound ok c t val h.1 he
end

#print axioms build_sound

end TypeSource
end Essence
