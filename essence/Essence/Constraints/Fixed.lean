module

public import Essence.Constraints.Substitution
import all Essence.Term
import all Essence.Term.Value

/-! Determination under an assignment. A fixed value is a source
    requiring no supplied inputs. Neither judgment asserts feasibility. -/

@[expose] public section
namespace Essence
namespace TypeSource

variable {ρ : Env} {read : Inputs} {tab : Table}

def consensus (es : List TypeSource) :=
  let xs := es.map simplify
  xs.head?.filter fun x => xs.all (· == x)

theorem consensus_eq {es x s} (ok : consensus es = some s) (mem : x ∈ es) : x.simplify = s := by
  obtain ⟨_, all⟩ := Option.filter_eq_some_iff.mp ok
  exact beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem mem))

/- A constructor needs every field. A conjunction may supply several
    independent ways to determine the same value. -/
mutual
def build (tab : Table) : TermConstraint → Option TypeSource
  | .var v inner => (tab.lookup v).orElse fun _ => build tab inner
  | .product k ps => (args tab ps).map (.make k)
  | .allOf cs => firstKnown tab cs
  | .anyOf cs => (args tab cs).bind consensus
  | .eqConst t => some (.literal t)
  | .intVal (.const i) => some (.literal (.atom (.int i)))
  | _ => none

def args (tab : Table) : List TermConstraint → Option (List TypeSource)
  | [] => some []
  | c :: cs => return (← build tab c) :: (← args tab cs)

def firstKnown (tab : Table) : List TermConstraint → Option TypeSource
  | [] => none
  | c :: cs => (build tab c).orElse fun _ => firstKnown tab cs
end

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
  | .product k ps, t, src, h, e => by
    obtain ⟨es, found, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨_, rfl, sat⟩ := (satTermC_product ..).mp h
    simp [eval, args_sound ok ps _ es sat found]
  | .allOf cs, t, src, h, e => by
    rw [satTermC] at h
    exact firstKnown_sound ok cs t src h e
  | .anyOf cs, t, src, h, e => by
    rw [satTermC] at h
    obtain ⟨es, found, same⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨x, mem, val⟩ := alternative_sound ok cs t es h found
    rw [← consensus_eq same mem, simplify_eval]
    exact val
  | .eqConst _, _, _, h, e => by
    simp [build] at e
    rw [satTermC] at h
    simp [← e, eval, h]
  | .intVal i, _, _, h, e => by
    cases i <;> try contradiction
    simp [build] at e
    simp [satTermC, IntExpr.eval] at h
    simp [← e, eval, h]
  | .any, _, _, _, e | .base .., _, _, _, e | .test .., _, _, _, e
  | .listOf .., _, _, _, e => by contradiction

theorem alternative_sound (ok : Valid ρ read tab) : ∀ cs t es,
    satTermCAny ρ t cs → args tab cs = some es → ∃ src ∈ es, src.eval read = some t
  | [], _, _, h, _ => by simp [satTermCAny] at h
  | c :: cs, t, _, h, e => by
    simp only [args, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨v, hv, vs, hvs, rfl⟩ := e
    rw [satTermCAny] at h
    cases h with
    | inl hc => exact ⟨v, List.mem_cons_self .., build_sound ok c t v hc hv⟩
    | inr hs =>
      obtain ⟨w, mem, val⟩ := alternative_sound ok cs t vs hs hvs
      exact ⟨w, List.mem_cons_of_mem _ mem, val⟩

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

namespace TermConstraint

def fixed? (d : TermConstraint) := (TypeSource.build [] d).bind (TypeSource.eval fun _ => none)

def fixedParams? (ds : List TermConstraint) :=
  (TypeSource.args [] ds).bind (TypeSource.evalArgs fun _ => none)

theorem fixed_sound (ρ : Env) (c : TermConstraint) (t u : Term)
    (h : satTermC ρ t c) (e : c.fixed? = some u) : t = u := by
  obtain ⟨src, found, value⟩ := Option.bind_eq_some_iff.mp e
  have eq := TypeSource.build_sound (read := fun _ => none) (tab := []) (by simp [TypeSource.Valid])
    c t src h found
  exact Option.some.inj (eq.symm.trans value)

theorem fixedParams_sound (ρ : Env) (cs : List TermConstraint) (ts us : List Term)
    (h : satTermCParams ρ ts cs) (e : fixedParams? cs = some us) : ts = us := by
  obtain ⟨src, found, value⟩ := Option.bind_eq_some_iff.mp e
  have eq := TypeSource.args_sound (read := fun _ => none) (tab := []) (by simp [TypeSource.Valid])
    cs ts src h found
  exact Option.some.inj (eq.symm.trans value)

#print axioms fixed_sound

end TermConstraint
end Essence
