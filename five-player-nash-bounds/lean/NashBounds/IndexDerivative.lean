module

public import NashBounds.DegreeFlux
public import NashBounds.FiniteEquilibria
public import NashBounds.NashMap
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! At a regular equilibrium the clipped map has the identity as
its fixed-player block and minus the active Jacobian as its other
diagonal block. -/

namespace NashBounds

namespace Face

noncomputable def liftDirection (s : Face n) : s.FreeProfile →L[ℝ] Profile n :=
  ContinuousLinearMap.pi (fun i =>
    if h : s i = none then ContinuousLinearMap.proj ⟨i,h⟩ else 0)

theorem lift_hasFDerivAt (s : Face n) (x : s.FreeProfile) :
    HasFDerivAt s.lift s.liftDirection x := by
  have hf : s.lift = fun y => s.liftDirection y + s.lift 0 := by
    funext y i
    cases hs : s i <;> simp [lift, liftDirection, hs]
  rw [hf]
  exact s.liftDirection.hasFDerivAt.add_const _

@[simp] theorem liftDirection_single (s : Face n) (j : s.Mixer) :
    s.liftDirection (Pi.single j 1) = Pi.single j.val 1 := by
  funext i
  by_cases h : s i = none
  · by_cases he : i = j.val
    · subst i
      simp [liftDirection, h]
    · simp [liftDirection, h, he, Subtype.ext_iff]
  · have hne : i ≠ j.val := fun hi => h (hi ▸ j.property)
    simp [liftDirection, h, Pi.single_eq_of_ne hne]

end Face

namespace RealGame

theorem indexSystem_contDiff (g : RealGame n) (s : Face n) : ContDiff ℝ 1 (g.indexSystem s) := by
  apply contDiff_pi.mpr
  intro i
  cases hi : s i with
  | none =>
    simpa only [indexSystem, hi, Function.comp_apply] using
      ((delta_contDiff i).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun x => (g, x)))).neg
  | some a => simpa only [indexSystem, hi] using (contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const

theorem indexSystem_fixed_deriv (g : RealGame n) {s : Face n} (p u : Profile n)
    {i : Fin n} {a : Bool} (hi : s i = some a) :
    fderiv ℝ (g.indexSystem s) p u i = u i := by
  let L : Profile n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hf := L.hasFDerivAt.comp p
    (((g.indexSystem_contDiff s).differentiable (by norm_num) p).hasFDerivAt)
  have he : L ∘ g.indexSystem s = fun x => x i - action a := by
    funext x
    simp [L, indexSystem, hi]
  rw [he] at hf
  exact congrArg (fun A : Profile n →L[ℝ] ℝ => A u)
    (hf.unique (L.hasFDerivAt.sub_const (action a)))

theorem indexSystem_mixing_deriv (g : RealGame n) (s : Face n) (x u : s.FreeProfile) :
    s.project (fderiv ℝ (g.indexSystem s) (s.lift x) (s.liftDirection u)) =
      -(fderiv ℝ (s.reduced g) x u) := by
  have he : s.project ∘ (g.indexSystem s ∘ s.lift) = fun y => -(s.reduced g y) := by
    funext y i
    simp [indexSystem, i.property, Face.reduced]
  have hf := s.project.hasFDerivAt.comp x
    ((((g.indexSystem_contDiff s).differentiable (by norm_num) (s.lift x)).hasFDerivAt).comp
      x (s.lift_hasFDerivAt x))
  rw [he] at hf
  have hr := ((s.reduced_contDiff g).differentiable (by norm_num) x).hasFDerivAt.neg
  exact congrArg (fun A : s.FreeProfile →L[ℝ] s.FreeProfile => A u) (hf.unique hr)

theorem indexSystem_jacobian (g : RealGame n) (s : Face n) (x : s.FreeProfile) :
    Degree.jacobian (g.indexSystem s) (s.lift x) =
      LinearMap.det (-(fderiv ℝ (s.reduced g) x).toLinearMap) := by
  classical
  let A := fderiv ℝ (g.indexSystem s) (s.lift x)
  let M := LinearMap.toMatrix' A.toLinearMap
  let B := LinearMap.toMatrix' (-(fderiv ℝ (s.reduced g) x).toLinearMap)
  let mix (i : Fin n) : Prop := s i = none
  have hfixed (i : Fin n) (hi : ¬mix i) (j : Fin n) :
      M i j = (Pi.single j 1 : Profile n) i := by
    have he : M i j = A (Pi.single j 1) i := by
      change LinearMap.toMatrix' A.toLinearMap i j = _
      rw [LinearMap.toMatrix'_apply]
      rfl
    rw [he]
    cases hs : s i with
    | none => exact (hi hs).elim
    | some a => exact indexSystem_fixed_deriv g _ _ hs
  have htri : ∀ i, ¬mix i → ∀ j, mix j → M i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := by
      intro e
      exact hi (by simpa only [e] using hj)
    rw [hfixed i hi j, Pi.single_eq_of_ne hij]
  have hB : M.toSquareBlockProp mix = B := by
    ext i j
    have he := congrFun (indexSystem_mixing_deriv g s x (Pi.single j 1)) i
    rw [Face.liftDirection_single] at he
    exact he
  have hI : M.toSquareBlockProp (fun i => ¬mix i) = 1 := by
    ext i j
    change M i.val j.val = (1 : Matrix _ _ ℝ) i j
    rw [hfixed i.val i.property, Matrix.one_apply]
    simp [Pi.single_apply, Subtype.ext_iff]
  change A.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix' A.toLinearMap]
  change M.det = _
  rw [M.twoBlockTriangular_det mix htri, hB, hI, Matrix.det_one, mul_one]
  exact LinearMap.det_toMatrix' _

#print axioms indexSystem_jacobian

end RealGame
end NashBounds
