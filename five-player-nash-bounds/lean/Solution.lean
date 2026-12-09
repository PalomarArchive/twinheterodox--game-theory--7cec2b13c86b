module

public import NashBounds.Theorems

@[expose] public section

/-! Proofs of the standalone statements selected by Comparator. -/

namespace NashBounds.Palomar

/-- The number of Nash equilibria with exactly `k` mixing players in a fully regular game. -/
noncomputable def layerCount (g : RealGame n) (k : Nat) : Nat :=
  Nat.card {p : Profile n // g.NashEquilibrium p ∧ (RealGame.support p).free.card = k}

theorem layerCount_eq {g : RealGame n} (hg : g.FullyRegular) (k : Nat) :
    layerCount g k = (RealGame.layer hg k).card := by
  let e : {p : Profile n // p ∈ RealGame.layer hg k} ≃
      {p : Profile n // g.NashEquilibrium p ∧ (RealGame.support p).free.card = k} :=
    { toFun := fun p => ⟨p.1, (RealGame.mem_layer hg k p.1).mp p.2⟩
      invFun := fun p => ⟨p.1, (RealGame.mem_layer hg k p.1).mpr p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [layerCount, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Theorem 1. The maximum for five players lies between 191 and 275, and the lower bound persists on an open set. -/
theorem theorem_one :
    191 ≤ maxEquilibria 5 ∧ maxEquilibria 5 ≤ 275 ∧
      IsGreatest (equilibriumCounts 5) (maxEquilibria 5) ∧
      ∃ U : Set (RealGame 5), IsOpen U ∧ U.Nonempty ∧
        ∀ g ∈ U, ∃ p : Fin 191 → Profile 5, Function.Injective p ∧
          ∀ i, g.RegularEquilibrium (p i) := by
  exact NashBounds.theorem_one

/-- Theorem 2. The bound for at most three mixing players and the odd-rounded general bound. -/
theorem theorem_two (m : Nat) (hm : 5 ≤ m) :
    (∀ (g : RealGame m) (_ : g.FullyRegular),
      (layerCount g 0 : ℚ) + layerCount g 2 +
        layerCount g 3 ≤ GeneralBound.boundaryBound m) ∧
      (maxEquilibria m : ℤ) ≤ RealGame.oddFloor (GeneralBound.boundaryBound m + RealGame.higherBound m) ∧
      IsGreatest (equilibriumCounts m) (maxEquilibria m) := by
  obtain ⟨hb, htotal, hmax⟩ := NashBounds.theorem_two m hm
  refine ⟨?_, htotal, hmax⟩
  intro g hg
  simpa only [layerCount_eq hg] using hb g hg

/-- Theorem 3. The interior and the three specified facets attain their maxima on the same open set. -/
theorem theorem_three (m : Nat) (hm : 3 ≤ m) :
    ∃ (i j : Fin m) (a : Bool), i ≠ j ∧
      ∃ U : Set (RealGame m), IsOpen U ∧ U.Nonempty ∧
        ∀ g ∈ U, {p | g.RegularOn (Face.full m) p}.encard = numDerangements m ∧
          (∀ b : Bool, {p | g.RegularOn (Face.facet i b) p}.encard = numDerangements (m-1)) ∧
          {p | g.RegularOn (Face.facet j a) p}.encard = numDerangements (m-1) := by
  exact NashBounds.theorem_three m hm

end NashBounds.Palomar
