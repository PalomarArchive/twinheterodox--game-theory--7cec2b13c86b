module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

@[expose] public section

/-! Persistence of nonsingular roots in a finite-dimensional family.
Apply the inverse function theorem to the map that keeps the parameter
and replaces the state by the value of the equations. -/

namespace NashBounds

open Filter Set
open scoped Topology

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def stateDerivative (F : A × X → X) (z : A × X) : X →L[ℝ] X :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ A X)

theorem stateDerivative_eq (F : A × X → X) {a : A} {x : X}
    (hd : DifferentiableAt ℝ F (a,x)) :
    stateDerivative F (a,x) = fderiv ℝ (fun y => F (a,y)) x := by
  have hc : HasFDerivAt (fun y : X => (a,y)) (ContinuousLinearMap.inr ℝ A X) x := by
    have hinr : ContinuousLinearMap.inr ℝ A X =
        (0 : X →L[ℝ] A).prod (ContinuousLinearMap.id ℝ X) := by
      ext y <;> simp
    rw [hinr]
    exact (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  exact (hd.hasFDerivAt.comp x hc).fderiv.symm

theorem continuous_stateDerivative (F : A × X → X) (hF : ContDiff ℝ 1 F) :
    Continuous (stateDerivative F) := by
  exact Continuous.clm_comp (hF.continuous_fderiv (by norm_num)) continuous_const

variable [CompleteSpace A] [FiniteDimensional ℝ A]
  [CompleteSpace X] [FiniteDimensional ℝ X]

theorem rootBranch {F : A × X → X} (hF : ContDiff ℝ 1 F) {a : A} {x : X}
    (hzero : F (a,x) = 0)
    (hreg : Function.Injective (stateDerivative F (a,x))) :
    ∃ g : A → X, g a = x ∧ ContinuousAt g a ∧ ∀ᶠ y in 𝓝 a, F (y,g y) = 0 := by
  let L := fderiv ℝ F (a,x)
  let G : A × X → A × X := fun z => (z.1,F z)
  let D := (ContinuousLinearMap.fst ℝ A X).prod L
  have hD : HasFDerivAt G D (a,x) :=
    (ContinuousLinearMap.fst ℝ A X).hasFDerivAt.prodMk
      (hF.differentiable (by norm_num) (a,x)).hasFDerivAt
  have hi : Function.Injective D := by
    intro u v huv
    have hfst := congrArg Prod.fst huv
    change u.1 = v.1 at hfst
    have hsnd : L u = L v := congrArg Prod.snd huv
    have hz : L (0,u.2 - v.2) = 0 := by
      have he : ((0 : A),u.2 - v.2) = u-v := by ext <;> simp [hfst]
      rw [he, map_sub, hsnd, sub_self]
    have hz' : stateDerivative F (a,x) (u.2-v.2) = 0 := hz
    have hx : u.2 - v.2 = 0 := hreg (hz'.trans (map_zero _).symm)
    exact Prod.ext hfst (sub_eq_zero.mp hx)
  have hs : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi
  let E : (A × X) ≃L[ℝ] (A × X) :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have he : (E : (A × X) →L[ℝ] (A × X)) = D := by ext z <;> rfl
  have hG : ContDiff ℝ 1 G := (ContinuousLinearMap.fst ℝ A X).contDiff.prodMk hF
  have hstr : HasStrictFDerivAt G (E : (A × X) →L[ℝ] (A × X)) (a,x) := by
    rw [he]
    exact hG.contDiffAt.hasStrictFDerivAt' hD (by norm_num)
  let J : A × X → A × X := hstr.localInverse G E (a,x)
  let g : A → X := fun y => (J (y,0)).2
  have hGax : G (a,x) = (a,0) := by simp [G, hzero]
  have hJa : J (a,0) = (a,x) := by
    rw [← hGax]
    exact hstr.localInverse_apply_image
  have hc : ContinuousAt J (a,0) := hGax ▸ hstr.localInverse_continuousAt
  have hconst : ContinuousAt (fun y : A => (y,(0 : X))) a :=
    continuousAt_id.prodMk continuousAt_const
  have hg : ContinuousAt (fun y : A => J (y, (0 : X))) a :=
    ContinuousAt.comp_of_eq (f := fun y : A => (y, (0 : X))) hc hconst rfl
  refine ⟨g, congrArg Prod.snd hJa, hg.snd, ?_⟩
  have hJ : ∀ᶠ z in 𝓝 (a,0), G (J z) = z := hGax ▸ hstr.eventually_right_inverse
  filter_upwards [hconst.tendsto.eventually hJ] with y hy
  have hy₁ : (J (y,0)).1 = y := congrArg Prod.fst hy
  have hy₂ : F (J (y,0)) = 0 := congrArg Prod.snd hy
  change F (y,(J (y,0)).2) = 0
  have heq : (y,(J (y,0)).2) = J (y,0) := Prod.ext hy₁.symm rfl
  rwa [heq]

#print axioms rootBranch

end NashBounds
