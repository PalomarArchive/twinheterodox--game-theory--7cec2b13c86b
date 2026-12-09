module

public import NashBounds.MixedDefects
public import NashBounds.OpponentSquares
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! The main theorems stated in terms of real games, their
equilibrium counts and the topology on payoff tables. -/

namespace NashBounds

open Finset Set
open scoped BigOperators

namespace RealGame

theorem five_geometry {g : RealGame 5} (hg : g.FullyRegular) :
    6 ≤ (fiveCounts hg).defective.card ∨
      6 < ∑ v, vertexDefect ((fiveCounts hg).degree v) := by
  classical
  by_cases h : ∀ i, ∃ a, ∀ v, g.adjustedSign i v = a
  · choose c hc using h
    rcases ParityGeometry.constant_row_cases c with he | ⟨r,b,hm⟩
    · right
      rw [ParityGeometry.sum_defect_eq hg hc, he]
      decide
    · left
      exact (by decide : 6 ≤ 8).trans (ParityGeometry.eight_defects hg hc hm)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    left
    exact OpponentSquares.six_defects hg i (fun ⟨a,ha⟩ => by
      obtain ⟨v,hv⟩ := hi a
      exact hv (ha v))

theorem five_boundary_bound {g : RealGame 5} (hg : g.FullyRegular) :
    (layer hg 0).card + (layer hg 2).card + (layer hg 3).card ≤ 142 := by
  have h := (fiveCounts hg).atMost142 (fiveCounts_incidences hg) (five_geometry hg)
  simp only [BoundaryCounts.total, fiveCounts] at h
  exact_mod_cast h

theorem five_upper_bound {g : RealGame 5} (hg : g.FullyRegular) :
    Nat.card {p // g.NashEquilibrium p} ≤ 275 := by
  have h₄ := layer_derangement_bound hg 4
  have h₅ := layer_derangement_bound hg 5
  have hd₄ : numDerangements 4 = 9 := by decide +kernel
  have hd₅ : numDerangements 5 = 44 := by decide +kernel
  rw [hd₄] at h₄
  rw [hd₅] at h₅
  norm_num at h₄ h₅
  have hs := split_layers hg (by decide : 3 ≤ 5)
  norm_num [sum_range_succ] at hs
  have ho := odd_equilibria hg
  rw [← equilibria_card hg, hs] at ho
  have hI : Odd ((fiveCounts hg).total + (layer hg 4).card + (layer hg 5).card) := by
    simp only [BoundaryCounts.total,fiveCounts]
    exact_mod_cast (show Odd ((layer hg 0).card + (layer hg 2).card + (layer hg 3).card +
      (layer hg 4).card + (layer hg 5).card) from by simpa only [Nat.add_assoc] using ho)
  have h := (fiveCounts hg).atMost275 (fiveCounts_incidences hg) (five_geometry hg)
    (by exact_mod_cast h₄) (by exact_mod_cast h₅) (Int.odd_iff.mp hI)
  rw [← equilibria_card hg,hs]
  simp only [BoundaryCounts.total,fiveCounts] at h
  have h' : ((layer hg 0).card : ℤ) + (layer hg 2).card + (layer hg 3).card +
      ((layer hg 4).card + (layer hg 5).card) ≤ 275 := by
    simpa only [Int.add_assoc] using h
  exact_mod_cast h'

theorem five_regular_family_bound {g : RealGame 5} {k : Nat} {p : Fin k → Profile 5}
    (hp : Function.Injective p) (hr : ∀ j, g.RegularEquilibrium (p j)) : k ≤ 275 := by
  choose s hs using hr
  obtain ⟨U,ho,hm,hU⟩ := regularFamily_open hp hs
  obtain ⟨g',hg'U,hg'⟩ := dense_iff_inter_open.mp (fullyRegular_dense 5) U ho ⟨g,hm⟩
  obtain ⟨q,hq,hqr⟩ := hU g' hg'U
  let : Finite {p // g'.NashEquilibrium p} := hg'.finite_equilibria
  let f (j : Fin k) : {p // g'.NashEquilibrium p} := ⟨q j,⟨s j,(hqr j).nash⟩⟩
  have hf : Function.Injective f := fun _ _ he => hq (congrArg Subtype.val he)
  have hcard : k ≤ Nat.card {p // g'.NashEquilibrium p} := by
    simpa using Nat.card_le_card_of_injective f hf
  exact hcard.trans (five_upper_bound hg')

end RealGame

def equilibriumCounts (m : Nat) : Set ℕ :=
  {k | ∃ g : RealGame m, g.FullyRegular ∧ Nat.card {p // g.NashEquilibrium p} = k}

noncomputable def maxEquilibria (m : Nat) : ℕ := sSup (equilibriumCounts m)

theorem equilibriumCounts_nonempty (m : Nat) : (equilibriumCounts m).Nonempty := by
  obtain ⟨g,hg⟩ := (RealGame.fullyRegular_dense m).nonempty
  exact ⟨_,g,hg,rfl⟩

theorem five_counts_bdd : BddAbove (equilibriumCounts 5) := by
  refine ⟨275, ?_⟩
  rintro k ⟨g,hg,rfl⟩
  exact RealGame.five_upper_bound hg

/-- Theorem 1, including existence of a maximizing generic game. -/
theorem theorem_one :
    191 ≤ maxEquilibria 5 ∧ maxEquilibria 5 ≤ 275 ∧
      IsGreatest (equilibriumCounts 5) (maxEquilibria 5) ∧
      ∃ U : Set (RealGame 5), IsOpen U ∧ U.Nonempty ∧
        ∀ g ∈ U, ∃ p : Fin 191 → Profile 5, Function.Injective p ∧
          ∀ i, g.RegularEquilibrium (p i) := by
  obtain ⟨g,hg,hg₁⟩ := lower191_card
  have hn := equilibriumCounts_nonempty 5
  have hgreat : IsGreatest (equilibriumCounts 5) (maxEquilibria 5) :=
    ⟨Nat.sSup_mem hn five_counts_bdd, fun _ h => le_csSup five_counts_bdd h⟩
  refine ⟨hg₁.trans (hgreat.2 ⟨g,hg,rfl⟩), ?_, hgreat, ?_⟩
  · apply csSup_le hn
    rintro k ⟨g',hg',rfl⟩
    exact RealGame.five_upper_bound hg'
  · obtain ⟨U,ho,hm,hU⟩ := witness191_open
    exact ⟨U,ho,⟨_,hm⟩,hU⟩

/-- Theorem 2, for every dimension at least five. -/
theorem theorem_two (m : Nat) (hm : 5 ≤ m) :
    (∀ (g : RealGame m) (hg : g.FullyRegular),
      ((RealGame.layer hg 0).card : ℚ) + (RealGame.layer hg 2).card +
        (RealGame.layer hg 3).card ≤ GeneralBound.boundaryBound m) ∧
      (maxEquilibria m : ℤ) ≤ RealGame.oddFloor (GeneralBound.boundaryBound m + RealGame.higherBound m) ∧
      IsGreatest (equilibriumCounts m) (maxEquilibria m) := by
  let bound := RealGame.oddFloor (GeneralBound.boundaryBound m + RealGame.higherBound m)
  have htotal {k : Nat} (hk : k ∈ equilibriumCounts m) : (k : ℤ) ≤ bound := by
    obtain ⟨g,hg,rfl⟩ := hk
    rw [← RealGame.equilibria_card hg]
    exact RealGame.general_total_bound hg hm
  have hb : BddAbove (equilibriumCounts m) := by
    refine ⟨bound.toNat, fun _ h => ?_⟩
    have hh := htotal h
    omega
  have hn := equilibriumCounts_nonempty m
  have hs := Nat.sSup_mem hn hb
  exact ⟨fun _ hg => RealGame.general_boundary_bound hg hm, htotal hs,
    ⟨hs,fun _ h => le_csSup hb h⟩⟩

theorem general_bound_examples :
    RealGame.oddFloor (GeneralBound.boundaryBound 6 + RealGame.higherBound 6) = 1845 ∧
      RealGame.oddFloor (GeneralBound.boundaryBound 7 + RealGame.higherBound 7) = 13427 ∧
      RealGame.oddFloor (GeneralBound.boundaryBound 8 + RealGame.higherBound 8) = 108961 := by
  decide +kernel

/-- Theorem 3. The two faces fixing i are opposite, and the face
fixing the distinct player j meets both. All counts are exact on the
same open set. -/
theorem theorem_three (m : Nat) (hm : 3 ≤ m) :
    ∃ (i j : Fin m) (a : Bool), i ≠ j ∧
      ∃ U : Set (RealGame m), IsOpen U ∧ U.Nonempty ∧
        ∀ g ∈ U, {p | g.RegularOn (Face.full m) p}.encard = numDerangements m ∧
          (∀ b : Bool, {p | g.RegularOn (Face.facet i b) p}.encard = numDerangements (m-1)) ∧
          {p | g.RegularOn (Face.facet j a) p}.encard = numDerangements (m-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  obtain ⟨U,hU,hg,h⟩ := ThreeFacets.construction_attains_maxima k
  refine ⟨0,ThreeFacets.last k, ThreeFacets.lastAction k, (ThreeFacets.last_ne_zero k).symm,
    U,hU,⟨_,hg⟩,?_⟩
  intro g hg
  exact h g hg

#print axioms theorem_one
#print axioms theorem_two
#print axioms theorem_three

end NashBounds
