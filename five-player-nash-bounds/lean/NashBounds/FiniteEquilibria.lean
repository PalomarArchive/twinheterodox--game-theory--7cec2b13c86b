module

public import NashBounds.Generic

@[expose] public section

/-! A finite game with the face-genericity conditions has finitely many
equilibria. Each closed face has a compact, discrete set of roots. -/

namespace NashBounds

open Set

namespace Face

def roots (s : Face n) (g : RealGame n) : Set s.FreeProfile :=
  s.cube ∩ (s.reduced g) ⁻¹' {0}

theorem finite_roots {s : Face n} {g : RealGame n}
    (h : g.FullyRegular) : (s.roots g).Finite := by
  let R := s.roots g
  have hc : IsCompact R := s.cube_compact.inter_right
    (isClosed_singleton.preimage (s.reduced_contDiff g).continuous)
  have hdiscrete : DiscreteTopology R := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro y
    let F := s.reduced g
    let D := fderiv ℝ F y.val
    have hD : HasFDerivAt F D y.val :=
      ((s.reduced_contDiff g).differentiable (by norm_num) y.val).hasFDerivAt
    have hj : Function.Injective D := (h s y.val y.property.1 y.property.2).1
    let E : s.FreeProfile ≃L[ℝ] s.FreeProfile :=
      LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective D.toLinearMap
        ⟨hj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hj⟩)
    have hE : (E : s.FreeProfile →L[ℝ] s.FreeProfile) = D := by ext; rfl
    have hstr : HasStrictFDerivAt F (E : s.FreeProfile →L[ℝ] s.FreeProfile) y.val := by
      rw [hE]
      exact (s.reduced_contDiff g).contDiffAt.hasStrictFDerivAt' hD (by norm_num)
    let e := hstr.toOpenPartialHomeomorph F
    have hy : y.val ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
    apply isOpen_induced_iff.mpr
    refine ⟨e.source,e.open_source,?_⟩
    ext z
    change z.val ∈ e.source ↔ z = y
    refine ⟨fun hz => ?_, fun hz => hz ▸ hy⟩
    apply Subtype.ext
    exact e.injOn hz hy (z.property.2.trans y.property.2.symm)
  let : DiscreteTopology R := hdiscrete
  let : CompactSpace R := isCompact_iff_compactSpace.mp hc
  have hu : (univ : Set R).Finite := isCompact_univ.finite_of_discrete
  let : Finite R := Finite.of_finite_univ hu
  exact Set.toFinite _

end Face

namespace RealGame

theorem FullyRegular.finite_equilibria {g : RealGame n} (h : g.FullyRegular) :
    {p : Profile n | g.NashEquilibrium p}.Finite := by
  have hl : (⋃ s : Face n, s.lift '' s.roots g).Finite :=
    Set.finite_iUnion (fun s => (Face.finite_roots (s := s) h).image _)
  apply hl.subset
  intro p hp
  obtain ⟨s,hs⟩ := hp
  have hr := h.regularOn hs
  have hpin : s.lift (s.project p) = p := (s.lift_project p).trans hr.fixed
  have hz := congrArg s.project hr.zero
  change s.project (g.equations s p) = s.project 0 at hz
  have he := congrFun (s.project_equations g) p
  change s.project (g.equations s p) = s.reduced g (s.project p) at he
  have hred : s.reduced g (s.project p) = 0 := he.symm.trans (hz.trans (map_zero _))
  have hc : s.project p ∈ s.cube := by
    change (∀ i : s.Mixer, 0 ≤ p i.val) ∧ ∀ i : s.Mixer, p i.val ≤ 1
    constructor <;> intro i
    · have hi := hs i.val
      simp only [i.property] at hi
      exact hi.1.le
    · have hi := hs i.val
      simp only [i.property] at hi
      exact hi.2.1.le
  exact mem_iUnion.mpr ⟨s, s.project p, ⟨hc,hred⟩, hpin⟩

end RealGame

/-- The lower bound counts all Nash equilibria of a fully regular game. -/
theorem lower191_card : ∃ g : RealGame 5, g.FullyRegular ∧
    191 ≤ Nat.card {p : Profile 5 // g.NashEquilibrium p} := by
  obtain ⟨g, hg, p, hp, hr⟩ := lower191_generic
  let : Finite {p : Profile 5 // g.NashEquilibrium p} := hg.finite_equilibria
  let f : Fin 191 → {p : Profile 5 // g.NashEquilibrium p} := fun i =>
    ⟨p i, by
      obtain ⟨s, hs⟩ := hr i
      exact ⟨s, hs.nash⟩⟩
  have hf : Function.Injective f := fun _ _ h => hp (congrArg Subtype.val h)
  exact ⟨g, hg, by simpa using Nat.card_le_card_of_injective f hf⟩

#print axioms RealGame.FullyRegular.finite_equilibria
#print axioms lower191_card

end NashBounds
