module

public import NashBounds.FaceCap
public import NashBounds.RestrictedCounts

@[expose] public section

/-! The incidence bound and its odd rounding for actual games. -/

namespace NashBounds

open Finset
open scoped BigOperators

namespace RealGame

noncomputable def vertexDegree (g : RealGame n) (v : Fin (2^n)) : Fin (n+1) :=
  ⟨(g.incoming (BinaryWord.decode v)).card, Nat.lt_succ_of_le (by
    simpa using (g.incoming (BinaryWord.decode v)).card_le_univ)⟩

theorem sum_decode (f : (Fin n → Bool) → A) [AddCommMonoid A] :
    (∑ v : Fin (2^n), f (BinaryWord.decode v)) = ∑ v : Fin n → Bool, f v :=
  Equiv.sum_comp (BinaryWord.equiv n).symm f

theorem general_boundary_bound {g : RealGame n} (hg : g.FullyRegular) (hn : 5 ≤ n) :
    ((layer hg 0).card : ℚ) + (layer hg 2).card + (layer hg 3).card ≤
      GeneralBound.boundaryBound n := by
  classical
  have hlocal (t : ThreeFace n) :
      (layer (threeGame_regular hg t) 0).card + 2*(retained hg 2 t).card +
        2*(n-2)*(retained hg 3 t).card ≤ 2*(2*n+1) := by
    obtain ⟨h,h₃⟩ := local_counts_bound hg t
    have hN : 2*(n-2) = 4+2*(n-4) := by omega
    have h' := Nat.mul_le_mul_left (2*(n-4)) h₃
    rw [hN,add_mul, ← add_assoc]
    calc
      _ ≤ 18+2*(n-4)*2 := Nat.add_le_add h h'
      _ = _ := by omega
  have hs := sum_le_sum (s := (univ : Finset (ThreeFace n))) (fun t _ => hlocal t)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Face.dimensionalFace_card] at hs
  rw [local_pure_card_sum hg, retained_card_sum hg 2 (by decide), retained_card_sum hg 3 (by decide)] at hs
  simp only [Nat.reduceSub, Nat.choose_one_right, Nat.choose_zero_right, mul_one] at hs
  have hq : (∑ v : Fin n → Bool, ((g.incoming v).card.choose 3 : ℚ)) +
      2*((layer hg 2).card : ℚ)*(n-2)+2*(n-2)*(layer hg 3).card ≤
      2*(2*n+1)*GeneralBound.faceCount n := by
    have hh : ((∑ v : Fin n → Bool, (g.incoming v).card.choose 3 : ℕ) : ℚ) +
        (2 : ℚ)*(((layer hg 2).card * (n-2) : ℕ) : ℚ) +
        2*((n-2 : ℕ) : ℚ)*(layer hg 3).card ≤
        2*(2*(GeneralBound.faceCount n : ℚ)*n + GeneralBound.faceCount n) := by
      unfold GeneralBound.faceCount
      exact_mod_cast (show _ ≤ 2*(2*(2^(n-3)*n.choose 3)*n + 2^(n-3)*n.choose 3) by
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using! hs)
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at hh ⊢
    nlinarith
  have hm : (∑ v : Fin (2^n), ((g.vertexDegree v).val : ℚ)) = (2 : ℚ)^(n-1)*n := by
    change (∑ v : Fin (2^n), ((g.incoming (BinaryWord.decode v)).card : ℚ)) = _
    rw [sum_decode (fun v => ((g.incoming v).card : ℚ)), ← Nat.cast_sum, indegree_sum]
    push_cast
    ring
  have hp : (∑ v : Fin (2^n), if (g.vertexDegree v).val = n then (1 : ℚ) else 0) =
      (layer hg 0).card := by
    change (∑ v : Fin (2^n), if (g.incoming (BinaryWord.decode v)).card = n then
      (1 : ℚ) else 0) = _
    rw [sum_decode (fun v => if (g.incoming v).card = n then (1 : ℚ) else 0)]
    exact_mod_cast sink_count hg
  apply GeneralBound.boundary_from_incidence n hn (g.vertexDegree) _ _ _ hm hp
  change (∑ v : Fin (2^n), ((g.incoming (BinaryWord.decode v)).card.choose 3 : ℚ))/2 + _ ≤ _
  rw [sum_decode (fun v => ((g.incoming v).card.choose 3 : ℚ))]
  push_cast
  nlinarith

def higherBound (n : Nat) : Nat :=
  ∑ k ∈ range (n-3), 2^(n-(k+4)) * n.choose (k+4) * numDerangements (k+4)

theorem split_layers {g : RealGame n} (hg : g.FullyRegular) (hn : 3 ≤ n) :
    (equilibria hg).card = (layer hg 0).card + (layer hg 2).card + (layer hg 3).card +
      ∑ k ∈ range (n-3), (layer hg (k+4)).card := by
  have h := sum_layers hg (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [show n+1 = 4+(n-3) by omega, sum_range_add] at h
  simpa [Finset.sum_range_succ, layer_one_empty hg, Nat.add_comm] using h

/-- The greatest odd integer bounded above by a rational number. -/
def oddFloor (x : ℚ) : ℤ := ⌊x⌋ - (⌊x⌋+1)%2

theorem oddFloor_spec (x : ℚ) :
    Odd (oddFloor x) ∧ (oddFloor x : ℚ) ≤ x ∧
      ∀ z : ℤ, Odd z → (z : ℚ) ≤ x → z ≤ oddFloor x := by
  unfold oddFloor
  have h := Int.floor_le x
  refine ⟨by rw [Int.odd_iff]; omega, ?_, ?_⟩
  · have hh : ((⌊x⌋ - (⌊x⌋+1)%2 : ℤ) : ℚ) ≤ (⌊x⌋ : ℤ) := by
      exact_mod_cast (Int.sub_le_self ⌊x⌋ (Int.emod_nonneg (⌊x⌋+1) (by decide : (2:ℤ) ≠ 0)))
    exact hh.trans h
  · intro z hz hzx
    have hz' := Int.le_floor.mpr hzx
    rw [Int.odd_iff] at hz
    omega

theorem general_total_bound {g : RealGame n} (hg : g.FullyRegular) (hn : 5 ≤ n) :
    ((equilibria hg).card : ℤ) ≤ oddFloor (GeneralBound.boundaryBound n + higherBound n) := by
  have hb := general_boundary_bound hg hn
  have hc : (∑ k ∈ range (n-3), (layer hg (k+4)).card) ≤ higherBound n :=
    sum_le_sum fun k _ => layer_derangement_bound hg (k+4)
  have hs := split_layers hg (by omega)
  have ho := odd_equilibria hg
  rw [← equilibria_card hg] at ho
  apply (oddFloor_spec _).2.2
  · exact_mod_cast ho
  · push_cast
    rw [hs]
    push_cast
    have hc' : ((∑ k ∈ range (n-3), (layer hg (k+4)).card : ℕ) : ℚ) ≤ higherBound n :=
      by exact_mod_cast hc
    push_cast at hc'
    linarith

#print axioms general_boundary_bound
#print axioms general_total_bound

end RealGame
end NashBounds
