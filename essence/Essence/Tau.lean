import Essence.IR
import Essence.Verdict

/-!
# MLIR Essence — First-Class Relational Boundary Correspondence `τ` (`Essence.Tau`)

First-class relational port correspondence `Tau (src tgt : CompositeBoundary)` separating
boundary accounting from legality and materialization:

- A source port is linked to one or more target ports (`1:N`), explicitly declared `dropped`
  (`1:0`), or left unaccounted (`Verdict.unknown` — never a silent drop);
- A target port is linked from one or more source ports (`N:1`), explicitly declared `created`
  (`0:1`), or left unaccounted (`Verdict.unknown`);
- Out-of-bounds references, cross-side links (`input ↔ output`), or simultaneous link+drop /
  link+create conflicts are definite defects (`Verdict.reject`);
- Relational composition `Tau.compose` through a shared intermediate boundary satisfies
  identity (`compose_id_left`, `compose_id_right`), associativity (`compose_assoc`), and
  closure on accepted correspondences (`compose_preserves_accept`), up to `RelEquiv`.
-/

namespace Essence

/-- Side of a composite boundary: inputs (operands) vs outputs (results). -/
inductive PortSide where
  | input
  | output
  deriving DecidableEq, Repr

/-- Boundary port reference identified by side and zero-based slot position. -/
structure PortRef where
  side  : PortSide
  index : Nat
  deriving DecidableEq, Repr

/-- Every port of a `CompositeBoundary` (operand slots followed by result slots). -/
def CompositeBoundary.ports (b : CompositeBoundary) : List PortRef :=
  (List.range b.operands.length).map (fun i => ⟨.input, i⟩) ++
  (List.range b.results.length).map (fun i => ⟨.output, i⟩)

theorem CompositeBoundary.mem_ports_iff {b : CompositeBoundary} {p : PortRef} :
    p ∈ b.ports ↔
      (p.side = .input ∧ p.index < b.operands.length) ∨
      (p.side = .output ∧ p.index < b.results.length) := by
  cases p with
  | mk side index =>
      cases side <;> simp [CompositeBoundary.ports]

/-- First-class boundary correspondence relation parameterized by source and target boundaries. -/
structure Tau (src tgt : CompositeBoundary) where
  links      : List (PortRef × PortRef)
  dropped    : List PortRef := []
  created    : List PortRef := []
  provenance : String       := ""
  deriving Repr

namespace Tau

/-- Relational equivalence of two correspondences between the same boundaries
    (same link, drop, and create sets, ignoring list order, duplicates, and provenance). -/
structure RelEquiv {src tgt : CompositeBoundary} (a b : Tau src tgt) : Prop where
  links_iff   : ∀ l, l ∈ a.links ↔ l ∈ b.links
  dropped_iff : ∀ p, p ∈ a.dropped ↔ p ∈ b.dropped
  created_iff : ∀ q, q ∈ a.created ↔ q ∈ b.created

theorem RelEquiv.refl {src tgt : CompositeBoundary} (a : Tau src tgt) : RelEquiv a a :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem RelEquiv.symm {src tgt : CompositeBoundary} {a b : Tau src tgt}
    (h : RelEquiv a b) : RelEquiv b a :=
  ⟨fun l => (h.links_iff l).symm,
   fun p => (h.dropped_iff p).symm,
   fun q => (h.created_iff q).symm⟩

theorem RelEquiv.trans {src tgt : CompositeBoundary} {a b c : Tau src tgt}
    (h1 : RelEquiv a b) (h2 : RelEquiv b c) : RelEquiv a c :=
  ⟨fun l => (h1.links_iff l).trans (h2.links_iff l),
   fun p => (h1.dropped_iff p).trans (h2.dropped_iff p),
   fun q => (h1.created_iff q).trans (h2.created_iff q)⟩

theorem RelEquiv.equivalence (src tgt : CompositeBoundary) :
    Equivalence (@RelEquiv src tgt) :=
  ⟨RelEquiv.refl, RelEquiv.symm, RelEquiv.trans⟩

instance (src tgt : CompositeBoundary) : Setoid (Tau src tgt) where
  r := RelEquiv
  iseqv := RelEquiv.equivalence src tgt

/-- Identity boundary correspondence: every port links diagonally to itself. -/
def id (b : CompositeBoundary) : Tau b b where
  links      := b.ports.map (fun p => (p, p))
  dropped    := []
  created    := []
  provenance := "id"

/-- Whether `τ` has any definite structural defect (`reject`):
    out-of-bounds link/drop/create, cross-side link, or link/drop/create conflict. -/
def hasDefect {src tgt : CompositeBoundary} (τ : Tau src tgt) : Bool :=
  let badLink := τ.links.any fun (p, q) =>
    !(p ∈ src.ports) || !(q ∈ tgt.ports) || p.side != q.side
  let badDrop := τ.dropped.any fun p =>
    !(p ∈ src.ports) || τ.links.any (fun l => l.1 == p)
  let badCreate := τ.created.any fun q =>
    !(q ∈ tgt.ports) || τ.links.any (fun l => l.2 == q)
  badLink || badDrop || badCreate

/-- Whether every source and target boundary port is accounted for
    (linked or explicitly dropped/created). -/
def allAccounted {src tgt : CompositeBoundary} (τ : Tau src tgt) : Bool :=
  let srcOk := src.ports.all fun p =>
    τ.dropped.contains p || τ.links.any (fun l => l.1 == p)
  let tgtOk := tgt.ports.all fun q =>
    τ.created.contains q || τ.links.any (fun l => l.2 == q)
  srcOk && tgtOk

/-- Three-valued correspondence accounting verdict:
    - `.reject` on definite defect;
    - `.accept` when defect-free and every port is accounted for;
    - `.unknown` when defect-free but some boundary port is unaccounted. -/
def verdict {src tgt : CompositeBoundary} (τ : Tau src tgt) : Verdict :=
  if τ.hasDefect then .reject
  else if τ.allAccounted then .accept
  else .unknown

/-- Semantic characterization of an accepted correspondence. -/
structure Accepted {src tgt : CompositeBoundary} (τ : Tau src tgt) : Prop where
  link_src_mem : ∀ p q, (p, q) ∈ τ.links → p ∈ src.ports
  link_tgt_mem : ∀ p q, (p, q) ∈ τ.links → q ∈ tgt.ports
  link_side    : ∀ p q, (p, q) ∈ τ.links → p.side = q.side
  drop_mem     : ∀ p, p ∈ τ.dropped → p ∈ src.ports
  drop_disj    : ∀ p q, p ∈ τ.dropped → (p, q) ∉ τ.links
  create_mem   : ∀ q, q ∈ τ.created → q ∈ tgt.ports
  create_disj  : ∀ p q, q ∈ τ.created → (p, q) ∉ τ.links
  src_cov      : ∀ p, p ∈ src.ports → p ∈ τ.dropped ∨ ∃ q, (p, q) ∈ τ.links
  tgt_cov      : ∀ q, q ∈ tgt.ports → q ∈ τ.created ∨ ∃ p, (p, q) ∈ τ.links

theorem verdict_accept_iff {src tgt : CompositeBoundary} (τ : Tau src tgt) :
    τ.verdict = .accept ↔ τ.Accepted := by
  unfold verdict hasDefect allAccounted
  constructor
  · intro h
    have hnd : (τ.links.any (fun (p, q) => !(p ∈ src.ports) || !(q ∈ tgt.ports) || p.side != q.side) ||
      τ.dropped.any (fun p => !(p ∈ src.ports) || τ.links.any (fun l => l.1 == p)) ||
      τ.created.any (fun q => !(q ∈ tgt.ports) || τ.links.any (fun l => l.2 == q))) = false := by
      split at h
      · cases h
      · rename_i h1; exact Bool.eq_false_iff.mpr h1
    have hacc : (src.ports.all (fun p => τ.dropped.contains p || τ.links.any (fun l => l.1 == p)) &&
      tgt.ports.all (fun q => τ.created.contains q || τ.links.any (fun l => l.2 == q))) = true := by
      split at h
      · cases h
      · split at h
        · assumption
        · cases h
    simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, List.contains_eq_mem, List.any_eq_true, beq_iff_eq] at hnd hacc
    rcases hnd with ⟨⟨hbadL, hbadD⟩, hbadC⟩
    rcases hacc with ⟨hsrcC, htgtC⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q hmem
      have h1 := hbadL (p, q) hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, not_or,
        Classical.not_not] at h1
      exact h1.1.1
    · intro p q hmem
      have h1 := hbadL (p, q) hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, not_or,
        Classical.not_not] at h1
      exact h1.1.2
    · intro p q hmem
      have h1 := hbadL (p, q) hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, not_or,
        Classical.not_not] at h1
      exact h1.2
    · intro p hmem
      have h1 := hbadD p hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or,
        Classical.not_not] at h1
      exact h1.1
    · intro p q hmem hlink
      have h1 := hbadD p hmem
      simp only [not_or, not_exists, not_and] at h1
      exact h1.2 (p, q) hlink rfl
    · intro q hmem
      have h1 := hbadC q hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or,
        Classical.not_not] at h1
      exact h1.1
    · intro p q hmem hlink
      have h1 := hbadC q hmem
      simp only [not_or, not_exists, not_and] at h1
      exact h1.2 (p, q) hlink rfl
    · intro p hmem
      rcases hsrcC p hmem with hd | ⟨⟨p', q⟩, hl, rfl⟩
      · exact Or.inl (decide_eq_true_eq.mp hd)
      · exact Or.inr ⟨q, hl⟩
    · intro q hmem
      rcases htgtC q hmem with hc | ⟨⟨p, q'⟩, hl, rfl⟩
      · exact Or.inl (decide_eq_true_eq.mp hc)
      · exact Or.inr ⟨p, hl⟩
  · intro h
    have hnd : (τ.links.any (fun (p, q) => !(p ∈ src.ports) || !(q ∈ tgt.ports) || p.side != q.side) ||
      τ.dropped.any (fun p => !(p ∈ src.ports) || τ.links.any (fun l => l.1 == p)) ||
      τ.created.any (fun q => !(q ∈ tgt.ports) || τ.links.any (fun l => l.2 == q))) = false := by
      simp only [Bool.or_eq_false_iff, List.any_eq_false]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro ⟨p, q⟩ hmem
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, not_or,
          Classical.not_not]
        exact ⟨⟨h.link_src_mem p q hmem, h.link_tgt_mem p q hmem⟩, h.link_side p q hmem⟩
      · intro p hmem
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.any_eq_true, beq_iff_eq, not_or, not_exists, not_and, Classical.not_not]
        refine ⟨h.drop_mem p hmem, ?_⟩
        rintro ⟨p', q⟩ hlink rfl
        exact h.drop_disj p' q hmem hlink
      · intro q hmem
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.any_eq_true, beq_iff_eq, not_or, not_exists, not_and, Classical.not_not]
        refine ⟨h.create_mem q hmem, ?_⟩
        rintro ⟨p, q'⟩ hlink rfl
        exact h.create_disj p q' hmem hlink
    have hacc : (src.ports.all (fun p => τ.dropped.contains p || τ.links.any (fun l => l.1 == p)) &&
      tgt.ports.all (fun q => τ.created.contains q || τ.links.any (fun l => l.2 == q))) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        List.contains_eq_mem, List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro p hmem
        rcases h.src_cov p hmem with hd | ⟨q, hl⟩
        · exact Or.inl hd
        · exact Or.inr ⟨(p, q), hl, rfl⟩
      · intro q hmem
        rcases h.tgt_cov q hmem with hc | ⟨p, hl⟩
        · exact Or.inl hc
        · exact Or.inr ⟨(p, q), hl, rfl⟩
    dsimp only
    rw [hnd, hacc]
    rfl

theorem id_verdict_accept (b : CompositeBoundary) : (Tau.id b).verdict = .accept := by
  rw [verdict_accept_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h; simp [Tau.id] at h; rcases h with ⟨hq, rfl⟩; exact hq
  · intro p q h; simp [Tau.id] at h; exact h.1
  · intro p q h; simp [Tau.id] at h; rcases h with ⟨_, rfl⟩; rfl
  · intro p h; simp [Tau.id] at h
  · intro p q h; simp [Tau.id] at h
  · intro q h; simp [Tau.id] at h
  · intro p q h; simp [Tau.id] at h
  · intro p hp; exact Or.inr ⟨p, by simp [Tau.id, hp]⟩
  · intro q hq; exact Or.inr ⟨q, by simp [Tau.id, hq]⟩

/-- Relational composition `τ₁ ; τ₂` through a shared intermediate boundary `mid`:
    - `(p, r)` is linked iff `∃ m ∈ mid.ports, (p, m) ∈ τ₁.links ∧ (m, r) ∈ τ₂.links`;
    - `p ∈ src.ports` is dropped iff `p ∈ τ₁.dropped` OR `p` has at least one `τ₁`-target
      and EVERY `τ₁`-target of `p` is dropped in `τ₂`;
    - `r ∈ tgt.ports` is created iff `r ∈ τ₂.created` OR `r` has at least one `τ₂`-source
      and EVERY `τ₂`-source of `r` is created in `τ₁`. -/
def compose {src mid tgt : CompositeBoundary}
    (τ₁ : Tau src mid) (τ₂ : Tau mid tgt) : Tau src tgt where
  links :=
    (τ₁.links.flatMap fun (p, m) =>
      if m ∈ mid.ports then
        (τ₂.links.filter fun (m', _) => m' == m).map fun (_, r) => (p, r)
      else []).eraseDups
  dropped :=
    (src.ports.filter fun p =>
      τ₁.dropped.contains p ||
      (τ₁.links.any (fun l => l.1 == p && l.2 ∈ mid.ports) &&
       τ₁.links.all (fun l => !(l.1 == p) || (l.2 ∈ mid.ports && τ₂.dropped.contains l.2)))).eraseDups
  created :=
    (tgt.ports.filter fun r =>
      τ₂.created.contains r ||
      (τ₂.links.any (fun l => l.2 == r && l.1 ∈ mid.ports) &&
       τ₂.links.all (fun l => !(l.2 == r) || (l.1 ∈ mid.ports && τ₁.created.contains l.1)))).eraseDups
  provenance := τ₁.provenance ++ ";" ++ τ₂.provenance

theorem mem_compose_links {src mid tgt : CompositeBoundary}
    (τ₁ : Tau src mid) (τ₂ : Tau mid tgt) (p r : PortRef) :
    (p, r) ∈ (compose τ₁ τ₂).links ↔
      ∃ m, m ∈ mid.ports ∧ (p, m) ∈ τ₁.links ∧ (m, r) ∈ τ₂.links := by
  simp only [compose, List.mem_eraseDups, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨p', m, h1, h2⟩
    split at h2
    · rename_i hm
      simp only [List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists] at h2
      rcases h2 with ⟨m', r', ⟨h2', rfl⟩, hpair⟩
      injection hpair with hp hr
      subst hp hr
      exact ⟨m', hm, h1, h2'⟩
    · simp at h2
  · rintro ⟨m, hm, h1, h2⟩
    refine ⟨p, m, h1, ?_⟩
    simp only [hm, ↓reduceIte, List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists]
    exact ⟨m, r, ⟨h2, rfl⟩, rfl⟩

theorem mem_compose_dropped {src mid tgt : CompositeBoundary}
    (τ₁ : Tau src mid) (τ₂ : Tau mid tgt) (p : PortRef) :
    p ∈ (compose τ₁ τ₂).dropped ↔
      p ∈ src.ports ∧
        (p ∈ τ₁.dropped ∨
         ((∃ m, (p, m) ∈ τ₁.links ∧ m ∈ mid.ports) ∧
          ∀ m, (p, m) ∈ τ₁.links → m ∈ mid.ports ∧ m ∈ τ₂.dropped)) := by
  simp only [compose, List.mem_eraseDups, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
    List.contains_eq_mem, List.any_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hp, hd | ⟨⟨⟨p', m⟩, hl, rfl, hm⟩, hall⟩⟩
    · exact ⟨hp, Or.inl hd⟩
    · refine ⟨hp, Or.inr ⟨⟨m, hl, hm⟩, fun m' hl' => ?_⟩⟩
      rcases hall (p', m') hl' with hne | hok
      · exact absurd rfl hne
      · exact hok
  · rintro ⟨hp, hd | ⟨⟨m, hl, hm⟩, hall⟩⟩
    · exact ⟨hp, Or.inl hd⟩
    · refine ⟨hp, Or.inr ⟨⟨(p, m), hl, rfl, hm⟩, fun ⟨p', m'⟩ hl' => ?_⟩⟩
      by_cases hpeq : p' = p
      · subst hpeq
        exact Or.inr (hall m' hl')
      · exact Or.inl hpeq

theorem mem_compose_created {src mid tgt : CompositeBoundary}
    (τ₁ : Tau src mid) (τ₂ : Tau mid tgt) (r : PortRef) :
    r ∈ (compose τ₁ τ₂).created ↔
      r ∈ tgt.ports ∧
        (r ∈ τ₂.created ∨
         ((∃ m, (m, r) ∈ τ₂.links ∧ m ∈ mid.ports) ∧
          ∀ m, (m, r) ∈ τ₂.links → m ∈ mid.ports ∧ m ∈ τ₁.created)) := by
  simp only [compose, List.mem_eraseDups, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
    List.contains_eq_mem, List.any_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hr, hc | ⟨⟨⟨m, r'⟩, hl, rfl, hm⟩, hall⟩⟩
    · exact ⟨hr, Or.inl hc⟩
    · refine ⟨hr, Or.inr ⟨⟨m, hl, hm⟩, fun m' hl' => ?_⟩⟩
      rcases hall (m', r') hl' with hne | hok
      · exact absurd rfl hne
      · exact hok
  · rintro ⟨hr, hc | ⟨⟨m, hl, hm⟩, hall⟩⟩
    · exact ⟨hr, Or.inl hc⟩
    · refine ⟨hr, Or.inr ⟨⟨(m, r), hl, rfl, hm⟩, fun ⟨m', r'⟩ hl' => ?_⟩⟩
      by_cases hreq : r' = r
      · subst hreq
        exact Or.inr (hall m' hl')
      · exact Or.inl hreq

/-- Left identity law: `Tau.id src ; τ ≈ τ` for any accepted `τ`. -/
theorem compose_id_left {src tgt : CompositeBoundary} (τ : Tau src tgt)
    (hτ : τ.Accepted) : RelEquiv (compose (Tau.id src) τ) τ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, r⟩
    rw [mem_compose_links]
    constructor
    · rintro ⟨m, _, h1, h2⟩
      simp [Tau.id] at h1
      rcases h1 with ⟨_, rfl⟩
      exact h2
    · intro h
      exact ⟨p, hτ.link_src_mem p r h, by simp [Tau.id, hτ.link_src_mem p r h], h⟩
  · intro p
    rw [mem_compose_dropped]
    constructor
    · rintro ⟨_, hd | ⟨_, hall⟩⟩
      · simp [Tau.id] at hd
      · have hself : (p, p) ∈ (Tau.id src).links := by simp [Tau.id, ‹p ∈ src.ports›]
        exact (hall p hself).2
    · intro hd
      have hp := hτ.drop_mem p hd
      refine ⟨hp, Or.inr ⟨⟨p, by simp [Tau.id, hp], hp⟩, fun m hm => ?_⟩⟩
      simp [Tau.id] at hm
      rcases hm with ⟨_, rfl⟩
      exact ⟨hp, hd⟩
  · intro r
    rw [mem_compose_created]
    constructor
    · rintro ⟨_, hc | ⟨⟨m, hl, _⟩, hall⟩⟩
      · exact hc
      · have := (hall m hl).2
        simp [Tau.id] at this
    · intro hc
      exact ⟨hτ.create_mem r hc, Or.inl hc⟩

/-- Right identity law: `τ ; Tau.id tgt ≈ τ` for any accepted `τ`. -/
theorem compose_id_right {src tgt : CompositeBoundary} (τ : Tau src tgt)
    (hτ : τ.Accepted) : RelEquiv (compose τ (Tau.id tgt)) τ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, r⟩
    rw [mem_compose_links]
    constructor
    · rintro ⟨m, _, h1, h2⟩
      simp [Tau.id] at h2
      rcases h2 with ⟨_, rfl⟩
      exact h1
    · intro h
      exact ⟨r, hτ.link_tgt_mem p r h, h, by simp [Tau.id, hτ.link_tgt_mem p r h]⟩
  · intro p
    rw [mem_compose_dropped]
    constructor
    · rintro ⟨_, hd | ⟨⟨m, hl, _⟩, hall⟩⟩
      · exact hd
      · have := (hall m hl).2
        simp [Tau.id] at this
    · intro hd
      exact ⟨hτ.drop_mem p hd, Or.inl hd⟩
  · intro r
    rw [mem_compose_created]
    constructor
    · rintro ⟨hr, hc | ⟨_, hall⟩⟩
      · simp [Tau.id] at hc
      · have hself : (r, r) ∈ (Tau.id tgt).links := by simp [Tau.id, hr]
        exact (hall r hself).2
    · intro hc
      have hr := hτ.create_mem r hc
      refine ⟨hr, Or.inr ⟨⟨r, by simp [Tau.id, hr], hr⟩, fun m hm => ?_⟩⟩
      simp [Tau.id] at hm
      rcases hm with ⟨_, rfl⟩
      exact ⟨hr, hc⟩

/-- Closure: relational composition of two accepted correspondences is accepted. -/
theorem compose_preserves_accept {src mid tgt : CompositeBoundary}
    (τ₁ : Tau src mid) (τ₂ : Tau mid tgt)
    (h₁ : τ₁.Accepted) (h₂ : τ₂.Accepted) :
    (compose τ₁ τ₂).Accepted := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p r h
    rcases (mem_compose_links τ₁ τ₂ p r).mp h with ⟨m, _, h1, _⟩
    exact h₁.link_src_mem p m h1
  · intro p r h
    rcases (mem_compose_links τ₁ τ₂ p r).mp h with ⟨m, _, _, h2⟩
    exact h₂.link_tgt_mem m r h2
  · intro p r h
    rcases (mem_compose_links τ₁ τ₂ p r).mp h with ⟨m, _, h1, h2⟩
    exact (h₁.link_side p m h1).trans (h₂.link_side m r h2)
  · intro p h
    exact ((mem_compose_dropped τ₁ τ₂ p).mp h).1
  · intro p r hd hl
    rcases (mem_compose_dropped τ₁ τ₂ p).mp hd with ⟨_, h1d | ⟨_, hall⟩⟩
    · rcases (mem_compose_links τ₁ τ₂ p r).mp hl with ⟨m, _, h1, _⟩
      exact h₁.drop_disj p m h1d h1
    · rcases (mem_compose_links τ₁ τ₂ p r).mp hl with ⟨m, _, h1, h2⟩
      exact h₂.drop_disj m r (hall m h1).2 h2
  · intro r h
    exact ((mem_compose_created τ₁ τ₂ r).mp h).1
  · intro p r hc hl
    rcases (mem_compose_created τ₁ τ₂ r).mp hc with ⟨_, h2c | ⟨_, hall⟩⟩
    · rcases (mem_compose_links τ₁ τ₂ p r).mp hl with ⟨m, _, _, h2⟩
      exact h₂.create_disj m r h2c h2
    · rcases (mem_compose_links τ₁ τ₂ p r).mp hl with ⟨m, _, h1, h2⟩
      exact h₁.create_disj p m (hall m h2).2 h1
  · intro p hp
    rcases h₁.src_cov p hp with h1d | ⟨m, h1m⟩
    · exact Or.inl ((mem_compose_dropped τ₁ τ₂ p).mpr ⟨hp, Or.inl h1d⟩)
    · by_cases hall : ∀ m', (p, m') ∈ τ₁.links → m' ∈ τ₂.dropped
      · refine Or.inl ((mem_compose_dropped τ₁ τ₂ p).mpr ⟨hp, Or.inr ⟨⟨m, h1m, h₁.link_tgt_mem p m h1m⟩, ?_⟩⟩)
        intro m' hm'
        exact ⟨h₁.link_tgt_mem p m' hm', hall m' hm'⟩
      · simp only [Classical.not_forall] at hall
        rcases hall with ⟨m', hm', hnotd⟩
        have hm'_mem := h₁.link_tgt_mem p m' hm'
        rcases h₂.src_cov m' hm'_mem with h2d | ⟨r, h2r⟩
        · exact absurd h2d hnotd
        · exact Or.inr ⟨r, (mem_compose_links τ₁ τ₂ p r).mpr ⟨m', hm'_mem, hm', h2r⟩⟩
  · intro r hr
    rcases h₂.tgt_cov r hr with h2c | ⟨m, h2m⟩
    · exact Or.inl ((mem_compose_created τ₁ τ₂ r).mpr ⟨hr, Or.inl h2c⟩)
    · by_cases hall : ∀ m', (m', r) ∈ τ₂.links → m' ∈ τ₁.created
      · refine Or.inl ((mem_compose_created τ₁ τ₂ r).mpr ⟨hr, Or.inr ⟨⟨m, h2m, h₂.link_src_mem m r h2m⟩, ?_⟩⟩)
        intro m' hm'
        exact ⟨h₂.link_src_mem m' r hm', hall m' hm'⟩
      · simp only [Classical.not_forall] at hall
        rcases hall with ⟨m', hm', hnotc⟩
        have hm'_mem := h₂.link_src_mem m' r hm'
        rcases h₁.tgt_cov m' hm'_mem with h1c | ⟨p, h1p⟩
        · exact absurd h1c hnotc
        · exact Or.inr ⟨p, (mem_compose_links τ₁ τ₂ p r).mpr ⟨m', hm'_mem, h1p, hm'⟩⟩

/-- Associativity of relational composition on accepted correspondences:
    `(τ₁ ; τ₂) ; τ₃ ≈ τ₁ ; (τ₂ ; τ₃)`. -/
theorem compose_assoc {b0 b1 b2 b3 : CompositeBoundary}
    (τ₁ : Tau b0 b1) (τ₂ : Tau b1 b2) (τ₃ : Tau b2 b3)
    (h₁ : τ₁.Accepted) (h₂ : τ₂.Accepted) (h₃ : τ₃.Accepted) :
    RelEquiv (compose (compose τ₁ τ₂) τ₃) (compose τ₁ (compose τ₂ τ₃)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, s⟩
    rw [mem_compose_links, mem_compose_links]
    constructor
    · rintro ⟨m2, hm2, h12, h3⟩
      rcases (mem_compose_links τ₁ τ₂ p m2).mp h12 with ⟨m1, hm1, h1, h2⟩
      exact ⟨m1, hm1, h1, (mem_compose_links τ₂ τ₃ m1 s).mpr ⟨m2, hm2, h2, h3⟩⟩
    · rintro ⟨m1, hm1, h1, h23⟩
      rcases (mem_compose_links τ₂ τ₃ m1 s).mp h23 with ⟨m2, hm2, h2, h3⟩
      exact ⟨m2, hm2, (mem_compose_links τ₁ τ₂ p m2).mpr ⟨m1, hm1, h1, h2⟩, h3⟩
  · intro p
    rw [mem_compose_dropped (compose τ₁ τ₂) τ₃, mem_compose_dropped τ₁ (compose τ₂ τ₃)]
    constructor
    · rintro ⟨hp, h12d | ⟨⟨m2, h12m, _⟩, hall2⟩⟩
      · rcases (mem_compose_dropped τ₁ τ₂ p).mp h12d with ⟨_, h1d | ⟨⟨m1, h1m, hm1⟩, hall1⟩⟩
        · exact ⟨hp, Or.inl h1d⟩
        · refine ⟨hp, Or.inr ⟨⟨m1, h1m, hm1⟩, fun m1' h1m' => ?_⟩⟩
          have ⟨hm1', hd2⟩ := hall1 m1' h1m'
          exact ⟨hm1', (mem_compose_dropped τ₂ τ₃ m1').mpr ⟨hm1', Or.inl hd2⟩⟩
      · rcases (mem_compose_links τ₁ τ₂ p m2).mp h12m with ⟨m1, hm1, h1m, _⟩
        refine ⟨hp, Or.inr ⟨⟨m1, h1m, hm1⟩, fun m1' h1m' => ?_⟩⟩
        have hm1' := h₁.link_tgt_mem p m1' h1m'
        refine ⟨hm1', (mem_compose_dropped τ₂ τ₃ m1').mpr ⟨hm1', ?_⟩⟩
        rcases h₂.src_cov m1' hm1' with h2d | ⟨m2', h2m'⟩
        · exact Or.inl h2d
        · refine Or.inr ⟨⟨m2', h2m', h₂.link_tgt_mem m1' m2' h2m'⟩, fun m2'' h2m'' => ?_⟩
          have hm2'' := h₂.link_tgt_mem m1' m2'' h2m''
          have h12'' := (mem_compose_links τ₁ τ₂ p m2'').mpr ⟨m1', hm1', h1m', h2m''⟩
          exact hall2 m2'' h12''
    · rintro ⟨hp, h1d | ⟨⟨m1, h1m, hm1⟩, hall1⟩⟩
      · exact ⟨hp, Or.inl ((mem_compose_dropped τ₁ τ₂ p).mpr ⟨hp, Or.inl h1d⟩)⟩
      · by_cases hlink12 : ∃ m2, (p, m2) ∈ (compose τ₁ τ₂).links
        · rcases hlink12 with ⟨m2, h12m⟩
          have hm2 := (compose_preserves_accept τ₁ τ₂ h₁ h₂).link_tgt_mem p m2 h12m
          refine ⟨hp, Or.inr ⟨⟨m2, h12m, hm2⟩, fun m2' h12m' => ?_⟩⟩
          rcases (mem_compose_links τ₁ τ₂ p m2').mp h12m' with ⟨m1', hm1', h1m', h2m'⟩
          have ⟨_, h23d⟩ := hall1 m1' h1m'
          rcases (mem_compose_dropped τ₂ τ₃ m1').mp h23d with ⟨_, h2d | ⟨_, hall2⟩⟩
          · exact absurd h2m' (h₂.drop_disj m1' m2' h2d)
          · exact hall2 m2' h2m'
        · refine ⟨hp, Or.inl ((mem_compose_dropped τ₁ τ₂ p).mpr ⟨hp, Or.inr ⟨⟨m1, h1m, hm1⟩, fun m1' h1m' => ?_⟩⟩)⟩
          have ⟨hm1', h23d⟩ := hall1 m1' h1m'
          rcases (mem_compose_dropped τ₂ τ₃ m1').mp h23d with ⟨_, h2d | ⟨⟨m2, h2m, _⟩, _⟩⟩
          · exact ⟨hm1', h2d⟩
          · exact absurd ⟨m2, (mem_compose_links τ₁ τ₂ p m2).mpr ⟨m1', hm1', h1m', h2m⟩⟩ hlink12
  · intro s
    rw [mem_compose_created (compose τ₁ τ₂) τ₃, mem_compose_created τ₁ (compose τ₂ τ₃)]
    constructor
    · rintro ⟨hs, h3c | ⟨⟨m2, h3m, hm2⟩, hall2⟩⟩
      · exact ⟨hs, Or.inl ((mem_compose_created τ₂ τ₃ s).mpr ⟨hs, Or.inl h3c⟩)⟩
      · by_cases hlink23 : ∃ m1, (m1, s) ∈ (compose τ₂ τ₃).links
        · rcases hlink23 with ⟨m1, h23m⟩
          have hm1 := (compose_preserves_accept τ₂ τ₃ h₂ h₃).link_src_mem m1 s h23m
          refine ⟨hs, Or.inr ⟨⟨m1, h23m, hm1⟩, fun m1' h23m' => ?_⟩⟩
          rcases (mem_compose_links τ₂ τ₃ m1' s).mp h23m' with ⟨m2', hm2', h2m', h3m'⟩
          have ⟨_, h12c⟩ := hall2 m2' h3m'
          rcases (mem_compose_created τ₁ τ₂ m2').mp h12c with ⟨_, h2c | ⟨_, hall1⟩⟩
          · exact absurd h2m' (h₂.create_disj m1' m2' h2c)
          · exact hall1 m1' h2m'
        · refine ⟨hs, Or.inl ((mem_compose_created τ₂ τ₃ s).mpr ⟨hs, Or.inr ⟨⟨m2, h3m, hm2⟩, fun m2' h3m' => ?_⟩⟩)⟩
          have ⟨hm2', h12c⟩ := hall2 m2' h3m'
          rcases (mem_compose_created τ₁ τ₂ m2').mp h12c with ⟨_, h2c | ⟨⟨m1, h2m, _⟩, _⟩⟩
          · exact ⟨hm2', h2c⟩
          · exact absurd ⟨m1, (mem_compose_links τ₂ τ₃ m1 s).mpr ⟨m2', hm2', h2m, h3m'⟩⟩ hlink23
    · rintro ⟨hs, h23c | ⟨⟨m1, h23m, _⟩, hall1⟩⟩
      · rcases (mem_compose_created τ₂ τ₃ s).mp h23c with ⟨_, h3c | ⟨⟨m2, h3m, hm2⟩, hall2⟩⟩
        · exact ⟨hs, Or.inl h3c⟩
        · refine ⟨hs, Or.inr ⟨⟨m2, h3m, hm2⟩, fun m2' h3m' => ?_⟩⟩
          have ⟨hm2', hc2⟩ := hall2 m2' h3m'
          exact ⟨hm2', (mem_compose_created τ₁ τ₂ m2').mpr ⟨hm2', Or.inl hc2⟩⟩
      · rcases (mem_compose_links τ₂ τ₃ m1 s).mp h23m with ⟨m2, hm2, _, h3m⟩
        refine ⟨hs, Or.inr ⟨⟨m2, h3m, hm2⟩, fun m2' h3m' => ?_⟩⟩
        have hm2' := h₃.link_src_mem m2' s h3m'
        refine ⟨hm2', (mem_compose_created τ₁ τ₂ m2').mpr ⟨hm2', ?_⟩⟩
        rcases h₂.tgt_cov m2' hm2' with h2c | ⟨m1', h2m'⟩
        · exact Or.inl h2c
        · refine Or.inr ⟨⟨m1', h2m', h₂.link_src_mem m1' m2' h2m'⟩, fun m1'' h2m'' => ?_⟩
          have hm1'' := h₂.link_src_mem m1'' m2' h2m''
          have h23'' := (mem_compose_links τ₂ τ₃ m1'' s).mpr ⟨m2', hm2', h2m'', h3m'⟩
          exact hall1 m1'' h23''

end Tau

#print axioms Tau.verdict_accept_iff
#print axioms Tau.id_verdict_accept
#print axioms Tau.compose_id_left
#print axioms Tau.compose_id_right
#print axioms Tau.compose_preserves_accept
#print axioms Tau.compose_assoc

end Essence
