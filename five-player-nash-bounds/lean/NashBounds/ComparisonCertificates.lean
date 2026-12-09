module

public import NashBounds.ComparisonCheck189Low
public import NashBounds.ComparisonCheck189High
public import NashBounds.ComparisonCheckBoundaryLow
public import NashBounds.ComparisonCheckBoundaryHigh

@[expose] public section

/-! Exact equilibrium counts for the two comparison games in
Sections 2.1 and 5. -/

namespace NashBounds.Comparison

open Finset
open scoped BigOperators

private theorem block189 (b : Nat) (h : b < 27) :
    comparisonBlock game189 expected189 b = true := by
  by_cases hl : b < 14
  · exact game189Low b hl
  · exact game189High b (by omega) h

private theorem blockBoundary (b : Nat) (h : b < 27) :
    comparisonBlock gameBoundary expectedBoundary b = true := by
  by_cases hl : b < 14
  · exact gameBoundaryLow b hl
  · exact gameBoundaryHigh b (by omega) h

private theorem all_checked {G : Input} {counts : Vector Nat 243}
    (h : ∀ k, k < 27 → comparisonBlock G counts k = true) :
    ∀ s, certifiedCount G s ≠ none := by
  intro s
  have he := comparison_checked h (encodeFace s)
  rw [decode_encode] at he
  simp [he]

private def layerTotal (counts : Vector Nat 243) (k : Nat) : Nat :=
  ∑ f : Fin 243, if (Face.free (decodeFace f)).card = k then counts.get f else 0

private theorem countLayers_from_table {G : Input} {counts : Vector Nat 243}
    (h : ∀ b, b < 27 → comparisonBlock G counts b = true) (k : Nat) :
    countLayers G k = layerTotal counts k := by
  let f (s : Face 5) := (certifiedCount G s).getD 0
  calc
    _ = ∑ s ∈ univ.filter (fun s : Face 5 => s.free.card = k), f s :=
      (sum_subtype _ (fun _ => by simp) f).symm
    _ = ∑ s : Face 5, if s.free.card = k then f s else 0 := sum_filter _ _
    _ = ∑ i : Fin 243, if (Face.free (decodeFace i)).card = k then f (decodeFace i) else 0 :=
      (Equiv.sum_comp indexedFaces (fun s => if s.free.card = k then f s else 0)).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp [f,comparison_checked h i]

private theorem game189_values :
    ∀ k : Fin 6, layerTotal expected189 k.val = ![16,0,40,41,48,44] k := by
  decide +kernel

private theorem gameBoundary_values :
    ∀ k : Fin 6, layerTotal expectedBoundary k.val = ![16,0,40,41,57,27] k := by
  decide +kernel

theorem game189_factors : game189.Factors := by decide +kernel
theorem gameBoundary_factors : gameBoundary.Factors := by decide +kernel

theorem game189_equilibria (k : Fin 6) :
    Nat.card {p // game189.game.toRealGame.NashEquilibrium p ∧ (RealGame.support p).free.card = k.val} =
      ![16,0,40,41,48,44] k :=
  ((countLayers_correct game189_factors (all_checked block189) k.val).trans
    (countLayers_from_table block189 k.val)).trans (game189_values k)

theorem gameBoundary_equilibria (k : Fin 6) :
    Nat.card {p // gameBoundary.game.toRealGame.NashEquilibrium p ∧ (RealGame.support p).free.card = k.val} =
      ![16,0,40,41,57,27] k :=
  ((countLayers_correct gameBoundary_factors (all_checked blockBoundary) k.val).trans
    (countLayers_from_table blockBoundary k.val)).trans (gameBoundary_values k)

#print axioms game189_equilibria
#print axioms gameBoundary_equilibria

end NashBounds.Comparison
