module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! The incidence and defect argument of Sections 3.2 and 3.3.
The input records the local equilibrium counts and the cube incidences.
Counts are integers so subtraction in the defect identity is exact. -/

namespace NashBounds

set_option maxHeartbeats 400000

open Finset
open scoped BigOperators

abbrev Vertex := Fin 32
abbrev ThreeFace := Fin 40

def localPure (d : Fin 6) : ℤ := d.val.choose 3

def globalPure (d : Fin 6) : ℤ := if d.val = 5 then 1 else 0

def vertexDefect (d : Fin 6) : ℤ :=
  localPure d - 6 * globalPure d - ((d.val : ℤ) - 2)

theorem vertexDefect_nonneg (d : Fin 6) : 0 ≤ vertexDefect d := by
  fin_cases d <;> decide

theorem localPure_of_zero_defect (d : Fin 6) (h : vertexDefect d = 0) :
    localPure d = (d.val : ℤ) - 2 := by
  fin_cases d <;> first | decide | contradiction

structure BoundaryCounts where
  degree : Vertex → Fin 6
  pure : ThreeFace → ℤ
  squares : ThreeFace → ℤ
  interiors : ThreeFace → ℤ
  n₀ : ℤ
  n₂ : ℤ
  n₃ : ℤ

/-- The actual cube incidences and the local conclusions used in the
global arithmetic argument. -/
structure LayerIncidences (b : BoundaryCounts) : Prop where
  edges : (∑ v : Vertex, ((b.degree v).val : ℤ)) = 80
  pureIncidence : (∑ f : ThreeFace, b.pure f) = (∑ v : Vertex, localPure (b.degree v))
  globalPureCount : (∑ v : Vertex, globalPure (b.degree v)) = b.n₀
  squareIncidence : (∑ f : ThreeFace, b.squares f) = 3 * b.n₂
  interiorIncidence : (∑ f : ThreeFace, b.interiors f) = b.n₃

structure Incidences (b : BoundaryCounts) : Prop extends LayerIncidences b where
  localBound : ∀ f : ThreeFace, b.pure f + 2 * b.squares f + 6 * b.interiors f ≤ 22
  tightPure : ∀ f : ThreeFace, b.pure f + 2 * b.squares f + 6 * b.interiors f = 22 →
    b.pure f = 0 ∨ b.pure f = 4
  almostTightPure : ∀ f : ThreeFace, b.pure f + 2 * b.squares f + 6 * b.interiors f = 21 →
    b.pure f = 1

namespace BoundaryCounts

def total (b : BoundaryCounts) : ℤ := b.n₀ + b.n₂ + b.n₃

def faceDefect (b : BoundaryCounts) (f : ThreeFace) : ℤ :=
  22 - (b.pure f + 2 * b.squares f + 6 * b.interiors f)

def defective (b : BoundaryCounts) : Finset ThreeFace :=
  univ.filter fun f => 0 < b.faceDefect f

theorem faceDefect_nonneg (b : BoundaryCounts) (inc : Incidences b) (f : ThreeFace) :
    0 ≤ b.faceDefect f := by
  unfold faceDefect
  linarith [inc.localBound f]

theorem defectIdentity (b : BoundaryCounts) (inc : Incidences b) :
    (∑ f, b.faceDefect f) + (∑ v, vertexDefect (b.degree v)) =
      6 * (144 - b.total) := by
  unfold faceDefect vertexDefect total
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [inc.pureIncidence, inc.globalPureCount, inc.edges, inc.squareIncidence, inc.interiorIncidence]
  norm_num
  ring

theorem defective_card_le (b : BoundaryCounts) (inc : Incidences b) :
    (b.defective.card : ℤ) ≤ ∑ f, b.faceDefect f := by
  calc
    _ = ∑ f ∈ b.defective, (1 : ℤ) := by simp
    _ ≤ ∑ f ∈ b.defective, b.faceDefect f := by
      apply sum_le_sum
      intro f hf
      have : 0 < b.faceDefect f := (mem_filter.mp hf).2
      omega
    _ ≤ ∑ f, b.faceDefect f := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => b.faceDefect_nonneg inc f

theorem impossible_six_defects (b : BoundaryCounts) (inc : Incidences b)
    (hsix : 6 ≤ b.defective.card) (hsmall : (∑ f, b.faceDefect f) +
      (∑ v, vertexDefect (b.degree v)) ≤ 6) : False := by
  have hvnon : 0 ≤ ∑ v, vertexDefect (b.degree v) :=
    sum_nonneg fun v _ => vertexDefect_nonneg (b.degree v)
  have hfc := b.defective_card_le inc
  have hfc₆ : b.defective.card = 6 := by omega
  have hv₀ : (∑ v, vertexDefect (b.degree v)) = 0 := by omega
  have hzero (v : Vertex) : vertexDefect (b.degree v) = 0 := by
    have hle : vertexDefect (b.degree v) ≤ ∑ w, vertexDefect (b.degree w) :=
      single_le_sum (f := fun w => vertexDefect (b.degree w))
        (fun w _ => vertexDefect_nonneg (b.degree w)) (mem_univ v)
    have hn := vertexDefect_nonneg (b.degree v)
    omega
  have ht : ∑ f, b.pure f = 16 := by
    rw [inc.pureIncidence]
    simp_rw [localPure_of_zero_defect _ (hzero _)]
    rw [sum_sub_distrib, inc.edges]
    norm_num
  have hone (f : ThreeFace) (hf : f ∈ b.defective) : b.faceDefect f = 1 := by
    have hpos := (mem_filter.mp hf).2
    by_contra hne
    have hle : (∑ g ∈ b.defective, (1 : ℤ)) + 1 ≤ ∑ g ∈ b.defective, b.faceDefect g := by
      rw [← sum_erase_add _ _ hf, ← sum_erase_add _ _ hf]
      have hrest : (∑ g ∈ b.defective.erase f, (1 : ℤ)) ≤
          ∑ g ∈ b.defective.erase f, b.faceDefect g :=
        sum_le_sum fun g hg => by
          have hp := (mem_filter.mp (mem_of_mem_erase hg)).2
          omega
      omega
    have hsub : ∑ g ∈ b.defective, b.faceDefect g ≤ ∑ g, b.faceDefect g :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => b.faceDefect_nonneg inc g
    simp [hfc₆] at hle
    omega
  let full : Finset ThreeFace := univ.filter fun f => b.faceDefect f = 0 ∧ b.pure f = 4
  have hp (f : ThreeFace) :
      b.pure f = (if f ∈ b.defective then 1 else 0) + (if f ∈ full then 4 else 0) := by
    by_cases hm : f ∈ b.defective
    · have h := hone f hm
      have hf : f ∉ full := by simp [full, h]
      simp only [faceDefect] at h
      have hp' := inc.almostTightPure f (by omega)
      simp [hm, hf, hp']
    · have h : b.faceDefect f = 0 := by
        have hnon := b.faceDefect_nonneg inc f
        simp [defective] at hm
        omega
      have h' := h
      simp only [faceDefect] at h'
      rcases inc.tightPure f (by omega) with hh | hh <;> simp [full, h, hh, hm]
  have hpSum := sum_congr (rfl : (univ : Finset ThreeFace) = univ) (fun f _ => hp f)
  rw [ht, sum_add_distrib, ← sum_filter, ← sum_filter] at hpSum
  simp [hfc₆] at hpSum
  omega

/-- At most 142 equilibria have at most three mixers.
In the nonconstant case the six squares give six defective faces. In the
constant case the extreme splits cost more than six vertex defects, or
the missing-square incidences reach at least eight defective faces. -/
theorem atMost142 (b : BoundaryCounts) (inc : Incidences b)
    (geometry : 6 ≤ b.defective.card ∨ 6 < ∑ v, vertexDefect (b.degree v)) :
    b.total ≤ 142 := by
  by_contra! h
  have hsmall : (∑ f, b.faceDefect f) + (∑ v, vertexDefect (b.degree v)) ≤ 6 := by
    rw [b.defectIdentity inc]
    omega
  rcases geometry with hface | hvertex
  · exact b.impossible_six_defects inc hface hsmall
  · have hnon : 0 ≤ ∑ f, b.faceDefect f := sum_nonneg fun f _ => b.faceDefect_nonneg inc f
    omega

theorem atMost275 (b : BoundaryCounts) (inc : Incidences b)
    (geometry : 6 ≤ b.defective.card ∨ 6 < ∑ v, vertexDefect (b.degree v))
    {n₄ n₅ : ℤ} (h₄ : n₄ ≤ 90) (h₅ : n₅ ≤ 44)
    (hodd : (b.total + n₄ + n₅) % 2 = 1) :
    b.total + n₄ + n₅ ≤ 275 := by
  have h := b.atMost142 inc geometry
  omega

#print axioms atMost142
#print axioms atMost275

end BoundaryCounts
end NashBounds
