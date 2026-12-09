module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic

@[expose] public section

/-! Soundness of the norm tests for a preconditioned root box.
We scale the box to radius one. A strict bound on the image puts the
fixed point in the interior, where the Lipschitz bound controls its
derivative. -/

namespace NashBounds

open Set Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The image test and contraction test certify a zero of the original
system with an injective derivative. The preconditioner is square, and
its invertibility follows from the same derivative estimate. -/
theorem root_of_contraction
    (f H : E → E) (B : E →L[ℝ] E)
    (hH : ∀ x, H x = x - B (f x))
    (hdiff : Differentiable ℝ f)
    (hmap : ∀ x ∈ closedBall (0 : E) 1, ‖H x‖ < 1)
    {q : ℝ≥0} (hq : q < 1) (hcontract : LipschitzOnWith q H (closedBall (0 : E) 1)) :
    ∃ x, ‖x‖ < 1 ∧ f x = 0 ∧ Function.Injective (fderiv ℝ f x) := by
  have hmaps : MapsTo H (closedBall (0 : E) 1) (closedBall (0 : E) 1) := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr (hmap x hx).le
  have hcontract' : ContractingWith q (hmaps.restrict H _ _) :=
    ⟨hq, lipschitzOnWith_iff_restrict.mp hcontract⟩
  let : Nonempty (closedBall (0 : E) 1) := ⟨⟨0, by simp⟩⟩
  let : CompleteSpace (closedBall (0 : E) 1) := isClosed_closedBall.completeSpace_coe
  let x : closedBall (0 : E) 1 := hcontract'.fixedPoint
  have hfix : H x = (x : E) := congrArg Subtype.val hcontract'.fixedPoint_isFixedPt
  have hxin : ‖(x : E)‖ < 1 := hfix ▸ hmap x x.property
  have hnhds : closedBall (0 : E) 1 ∈ nhds (x : E) :=
    closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hxin)
  let D := fderiv ℝ f x
  let I := ContinuousLinearMap.id ℝ E
  have hD : HasFDerivAt f D x := (hdiff x).hasFDerivAt
  have hHd : HasFDerivAt H (I - B.comp D) x := by
    convert (hasFDerivAt_id (x : E)).sub (B.hasFDerivAt.comp (x : E) hD) using 1
    funext y
    exact hH y
  have hnorm : ‖I - B.comp D‖ ≤ (q : ℝ) := by
    rw [← hHd.fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ hnhds hcontract
  have hinj : Function.Injective (B.comp D) := by
    intro a b hab
    have hv : (B.comp D) (a - b) = 0 := by rw [map_sub, hab, sub_self]
    suffices h : a - b = 0 by exact sub_eq_zero.mp h
    let v := a - b
    change (B.comp D) v = 0 at hv
    change v = 0
    have hle := (I - B.comp D).le_opNorm v
    have hBv : B (D v) = 0 := hv
    have hle' := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
    have hv' : ‖v‖ ≤ (q : ℝ) * ‖v‖ := by
      have hle₀ : ‖v‖ ≤ ‖I - B.comp D‖ * ‖v‖ := by simpa [I, hBv] using hle
      exact hle₀.trans hle'
    have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
    have hv₀ : ‖v‖ = 0 := by
      by_contra hn
      have hpos := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hn)
      have := mul_lt_mul_of_pos_right hq' hpos
      linarith
    exact norm_eq_zero.mp hv₀
  have hsurj : Function.Surjective (B.comp D) :=
    (LinearMap.injective_iff_surjective (f := (B.comp D).toLinearMap)).mp hinj
  have hB : Function.Injective B :=
    (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mpr (fun y => by
      obtain ⟨w, hw⟩ := hsurj y
      exact ⟨D w, hw⟩)
  have hfx : f x = 0 := by
    apply hB
    rw [map_zero]
    have he := hfix
    rw [hH] at he
    exact sub_eq_self.mp he
  exact ⟨x, hxin, hfx, fun u v huv => hinj (by simpa using congrArg B huv)⟩

#print axioms root_of_contraction

end NashBounds
