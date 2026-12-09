module

public import NashBounds.Cube
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! The numerical incidence bound for at least five players.
The convex binomial term is estimated at the average indegree by its
supporting line. At a full sink the same line still allows the
subtraction contributed by the globally pure equilibrium. -/

namespace NashBounds.GeneralBound

open Finset
open scoped BigOperators

def line (k : Nat) (x : ℚ) : ℚ :=
  (k.choose 3 : ℚ) + (x - k) * (k.choose 2 : ℚ)

private theorem step (d : Nat) :
    ((d+1).choose 3 : ℚ) = (d.choose 3 : ℚ) + (d.choose 2 : ℚ) := by
  rw [show (3 : Nat) = 2+1 from rfl, Nat.choose_succ_succ']
  push_cast
  ring

private theorem fromLeft (k d : Nat) (h : k ≤ d) : line k d ≤ (d.choose 3 : ℚ) := by
  induction h with
  | refl => simp [line]
  | @step d h ih =>
    have hs := step d
    have hc : (k.choose 2 : ℚ) ≤ (d.choose 2 : ℚ) := by
      exact_mod_cast Nat.choose_le_choose 2 h
    simp [line] at ih ⊢
    linarith

private theorem fromRight (d k : Nat) (h : d ≤ k) : line k d ≤ (d.choose 3 : ℚ) := by
  induction h with
  | refl => simp [line]
  | @step k h ih =>
    have hs := step k
    have hc : (k.choose 2 : ℚ) ≤ ((k+1).choose 2 : ℚ) := by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.le_succ k)
    have hd : (d : ℚ) ≤ (k : ℚ) := by exact_mod_cast h
    have hprod := mul_le_mul_of_nonpos_left hc (sub_nonpos.mpr hd)
    simp [line] at ih ⊢
    linarith

theorem line_le_choose (k d : Nat) : line k d ≤ (d.choose 3 : ℚ) := by
  rcases le_total k d with h | h
  · exact fromLeft k d h
  · exact fromRight d k h

private theorem choose_add_three (k t : Nat) :
    ((k+t).choose 3 : ℚ) =
      (k.choose 3 : ℚ) + (t : ℚ) * k.choose 2 + (k : ℚ) * t.choose 2 + t.choose 3 := by
  have he : antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} := by decide
  rw [Nat.add_choose_eq,he]
  norm_num [Nat.choose_one_right, Nat.choose_zero_right]
  ring

private theorem choose_two_large (t : Nat) (ht : 3 ≤ t) : t ≤ t.choose 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction r with
  | zero => decide
  | succ r ih =>
    change (3+r)+1 ≤ ((3+r)+1).choose 2
    rw [show ((3+r)+1).choose 2 = (3+r)+(3+r).choose 2 by
      simpa using Nat.choose_succ_succ' (3+r) 1]
    omega

theorem sink_adjustment (m : Nat) (hm : 5 ≤ m) {d : Nat} (hd : d ≤ m) :
    line (m/2) d ≤ (d.choose 3 : ℚ) - (if d = m then 2*((m : ℚ)-2) else 0) := by
  by_cases he : d = m
  · subst d
    let k := m/2
    let t := m-k
    have hk : 2 ≤ k := by dsimp [k]; omega
    have ht : 3 ≤ t := by dsimp [t,k]; omega
    have hsum : k+t = m := by dsimp [t,k]; omega
    have hsum' : (k : ℚ) + t = m := by exact_mod_cast hsum
    have hch : (t : ℚ) ≤ (t.choose 2 : ℚ) := by exact_mod_cast choose_two_large t ht
    have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
    have ht' : (3 : ℚ) ≤ t := by exact_mod_cast ht
    have hmul := mul_le_mul_of_nonneg_left hch (show 0 ≤ (k : ℚ) by positivity)
    have hexp := choose_add_three k t
    rw [hsum] at hexp
    have hprod : (0 : ℚ) ≤ (k-2)*(t-2) :=
      mul_nonneg (sub_nonneg.mpr hk') (by linarith)
    change line k m ≤ (m.choose 3 : ℚ) - (if m = m then 2*((m : ℚ)-2) else 0)
    simp only [line, ite_true]
    rw [← hsum']
    have ht3 : (0 : ℚ) ≤ (t.choose 3 : ℚ) := by positivity
    nlinarith
  · simpa [he] using line_le_choose (m/2) d

def faceCount (m : Nat) : Nat := 2^(m-3) * m.choose 3

def boundaryBound (m : Nat) : ℚ :=
  (((2*m+1 : ℕ) : ℚ) * faceCount m - (2^(m-1) : ℚ) * line (m/2) ((m : ℚ)/2)) /
    ((m : ℚ)-2)

/-- Sum the supporting line over the (2^m) oriented vertices, taking
out the global pure equilibria before applying the estimate. -/
theorem average_estimate (m : Nat) (hm : 5 ≤ m)
    (degree : Fin (2^m) → Fin (m+1))
    (mean : (∑ v, ((degree v).val : ℚ)) = (2 : ℚ)^(m-1)*m)
    (pureCount : ℚ)
    (hpure : (∑ v, (if (degree v).val = m then 1 else (0 : ℚ))) = pureCount) :
    (2 : ℚ)^m * line (m/2) ((m : ℚ)/2) ≤
      (∑ v, ((degree v).val.choose 3 : ℚ)) - 2*((m : ℚ)-2)*pureCount := by
  have hs (v : Fin (2^m)) := sink_adjustment m hm (d := (degree v).val) (by omega)
  have hsum := sum_le_sum (s := (univ : Finset (Fin (2^m)))) (fun v _ => hs v)
  have htwo : (2 : ℚ)^m = (2 : ℚ)^(m-1)*2 := by
    conv_lhs => rw [show m = (m-1)+1 by omega, pow_succ]
  have hR (v : Fin (2^m)) :
      (if (degree v).val = m then 2*((m : ℚ)-2) else 0) =
      2*((m : ℚ)-2)*(if (degree v).val = m then 1 else 0) := by split <;> simp [*]
  simp_rw [hR] at hsum
  simp only [line, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mean, hpure] at hsum
  convert hsum using 1
  · rw [line, htwo]
    ring

/-- Section 4's bound from the oriented-vertex data and the summed
local three-face inequalities. -/
theorem boundary_from_incidence (m : Nat) (hm : 5 ≤ m)
    (degree : Fin (2^m) → Fin (m+1)) (n₀ n₂ n₃ : ℚ)
    (mean : (∑ v, ((degree v).val : ℚ)) = (2 : ℚ)^(m-1)*m)
    (hpure : (∑ v, (if (degree v).val = m then 1 else (0 : ℚ))) = n₀)
    (hfaces : (∑ v, ((degree v).val.choose 3 : ℚ))/2 + ((m : ℚ)-2)*(n₂+n₃) ≤
      ((2*m+1 : ℕ) : ℚ) * faceCount m) :
    n₀+n₂+n₃ ≤ boundaryBound m := by
  have ha := average_estimate m hm degree mean n₀ hpure
  have hm' : (2 : ℚ) < (m : ℚ) := by exact_mod_cast (show 2 < m by omega)
  have htwo : (2 : ℚ)^m = (2 : ℚ)^(m-1)*2 := by
    conv_lhs => rw [show m = (m-1)+1 by omega,pow_succ]
  rw [htwo] at ha
  unfold boundaryBound
  rw [le_div_iff₀ (sub_pos.mpr hm')]
  linarith

#print axioms boundary_from_incidence

end NashBounds.GeneralBound
