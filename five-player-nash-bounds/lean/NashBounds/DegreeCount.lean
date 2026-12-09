module

public import NashBounds.DegreeFlux
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! Local changes of variables identify the signed Jacobian integral
with the sum of the orientations of the nonsingular zeros. -/

namespace NashBounds.Degree

open Filter Finset Function MeasureTheory Metric Set
open scoped BigOperators Topology

def zeros (F : Space n → Space n) (K : Set (Space n)) : Set (Space n) :=
  {x | x ∈ K ∧ F x = 0}

noncomputable def orientation (d : ℝ) : ℤ := if 0 < d then 1 else -1

theorem orientation_eq_one_or_neg_one (d : ℝ) : orientation d = 1 ∨ orientation d = -1 := by
  unfold orientation
  split <;> simp

private theorem oriented_abs {d y : ℝ} (h : 0 < d*y) :
    y = (orientation d : ℝ) * |y| := by
  rcases mul_pos_iff.mp h with ⟨hd,hy⟩ | ⟨hd,hy⟩
  · simp [orientation, hd, abs_of_pos hy]
  · simp [orientation, hd.not_gt, abs_of_neg hy]

theorem jacobian_continuous {F : Space n → Space n} (hF : ContDiff ℝ 1 F) :
    Continuous (jacobian F) :=
  ContinuousLinearMap.continuous_det.comp (hF.fderiv_right (m := 0) (by norm_num)).continuous

private theorem local_chart {F : Space n → Space n} (hF : ContDiff ℝ 1 F)
    {x : Space n} (h : jacobian F x ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Space n) (Space n), (⇑e = F) ∧ x ∈ e.source := by
  have hd := (hF.differentiable (by norm_num) x).hasFDerivAt
  let D := fderiv ℝ F x
  have hinj : Function.Injective D :=
    LinearMap.ker_eq_bot.mp (by
      by_contra hh
      exact h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hh))
  let E : Space n ≃L[ℝ] Space n :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective D.toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩)
  have he : (E : Space n →L[ℝ] Space n) = D := by ext; rfl
  have hstrict : HasStrictFDerivAt F (E : Space n →L[ℝ] Space n) x := by
    rw [he]
    exact hF.contDiffAt.hasStrictFDerivAt' hd (by norm_num)
  exact ⟨hstrict.toOpenPartialHomeomorph F, hstrict.toOpenPartialHomeomorph_coe,
    hstrict.mem_toOpenPartialHomeomorph_source⟩

set_option maxHeartbeats 600000 in
/-- For a test density supported sufficiently close to zero, the
signed Jacobian integral is the signed count times its integral. -/
theorem integral_signedCount {F : Space n → Space n} {K : Set (Space n)}
    (hF : ContDiff ℝ 1 F) (hK : IsCompact K) [Fintype (zeros F K)]
    (hreg : ∀ z : zeros F K, z.val ∈ interior K ∧ jacobian F z.val ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : Space n → ℝ, Continuous ρ →
      (∀ y ∉ ball (0 : Space n) r, ρ y = 0) →
      (∫ x in K, ρ (F x) * jacobian F x) =
        (∑ z : zeros F K, (orientation (jacobian F z.val) : ℝ)) * ∫ x, ρ x := by
  classical
  let Z := zeros F K
  let : Fintype Z := ‹Fintype (zeros F K)›
  obtain ⟨U, hU, hUdis⟩ := (Set.toFinite (zeros F K)).t2_separation
  choose e he hsource using (fun z : Z => local_chart hF (hreg z).2)
  let W (z : Z) : Set (Space n) :=
    U z.val ∩ ((e z).source ∩ (interior K ∩
      {x | 0 < jacobian F z.val * jacobian F x}))
  have hWopen (z : Z) : IsOpen (W z) :=
    (hU z.val).2.inter ((e z).open_source.inter (isOpen_interior.inter
      (isOpen_lt continuous_const (continuous_const.mul (jacobian_continuous hF)))))
  have hWmem (z : Z) : z.val ∈ W z := by
    exact ⟨(hU z.val).1, hsource z, (hreg z).1, mul_self_pos.mpr (hreg z).2⟩
  have hWsubset (z : Z) : W z ⊆ K :=
    fun _ hx => interior_subset hx.2.2.1
  have hdis : Pairwise (Disjoint on W) := by
    intro x y hxy
    exact (hUdis x.property y.property (fun h => hxy (Subtype.ext h))).mono
      inter_subset_left inter_subset_left
  have himage_open (z : Z) : IsOpen (F '' W z) := by
    rw [← he z]
    exact (e z).isOpen_image_of_subset_source (hWopen z) (fun _ h => h.2.1)
  have hzero (z : Z) : 0 ∈ F '' W z := ⟨z.val, hWmem z, z.property.2⟩
  let C := K \ (⋃ z : Z, W z)
  have hC : IsCompact C := hK.diff (isOpen_iUnion hWopen)
  have hCZ : 0 ∉ F '' C := by
    rintro ⟨x,hx,h0⟩
    let z : Z := ⟨x,hx.1,h0⟩
    exact hx.2 (mem_iUnion.mpr ⟨z,hWmem z⟩)
  let V := (F '' C)ᶜ ∩ ⋂ z : Z, F '' W z
  have hV : IsOpen V :=
    (hC.image hF.continuous).isClosed.isOpen_compl.inter (isOpen_iInter_of_finite himage_open)
  have hV0 : 0 ∈ V := ⟨hCZ, mem_iInter.mpr hzero⟩
  obtain ⟨r,hr,hrV⟩ := isOpen_iff.mp hV 0 hV0
  refine ⟨r,hr,fun ρ hρ hsupport => ?_⟩
  have hwhole (z : Z) : (∫ x in F '' W z, ρ x) = ∫ x, ρ x := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hsupport x (fun hb => hx (mem_iInter.mp (hrV hb).2 z))
  have hpiece (z : Z) :
      (∫ x in W z, ρ (F x) * jacobian F x) =
        (orientation (jacobian F z.val) : ℝ) * ∫ x, ρ x := by
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      (f' := fun x => fderiv ℝ F x) (hWopen z).measurableSet
      (fun x _ => ((hF.differentiable (by norm_num) x).hasFDerivAt).hasFDerivWithinAt)
      (by rw [← he z]; exact (e z).injOn.mono (fun _ h => h.2.1)) ρ
    rw [← hwhole z, hcov, ← integral_const_mul]
    apply setIntegral_congr_fun (hWopen z).measurableSet
    intro x hx
    have hh := oriented_abs hx.2.2.2
    change jacobian F x = (orientation (jacobian F z.val) : ℝ) * |jacobian F x| at hh
    change ρ (F x) * jacobian F x =
      (orientation (jacobian F z.val) : ℝ) * (|jacobian F x| * ρ (F x))
    calc
      _ = ρ (F x) * ((orientation (jacobian F z.val) : ℝ) * |jacobian F x|) :=
        congrArg (ρ (F x) * ·) hh
      _ = _ := by ring
  have hintegrable : IntegrableOn (fun x => ρ (F x) * jacobian F x) K :=
    ((hρ.comp hF.continuous).mul (jacobian_continuous hF)).continuousOn.integrableOn_compact hK
  have hsubset : (⋃ z : Z, W z) ⊆ K := iUnion_subset hWsubset
  have hcut := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hK.measurableSet hsubset
    (f := fun x => ρ (F x) * jacobian F x) (fun x hx => by
      have hz : ρ (F x) = 0 := hsupport _ (fun hb => (hrV hb).1 ⟨x,hx,rfl⟩)
      simp [hz])
  have hunion :
      (∫ x in ⋃ z : Z, W z, ρ (F x) * jacobian F x) =
        ∑ z : zeros F K, ∫ x in W z, ρ (F x) * jacobian F x :=
    integral_iUnion_fintype (ι := zeros F K) (fun z => (hWopen z).measurableSet) hdis
      (fun z => hintegrable.mono_set (hWsubset z))
  rw [hcut, hunion, sum_mul]
  exact sum_congr rfl fun z _ => hpiece z

/-- A homotopy with no side zeros preserves the total orientation of
its nonsingular endpoint zeros. -/
theorem signedCount_homotopy {H : Space (n+1) → Space n} (hH : ContDiff ℝ 2 H)
    {a b : Space n} (hab : a ≤ b)
    [Fintype (zeros (timeSlice H 0) (Icc a b))] [Fintype (zeros (timeSlice H 1) (Icc a b))]
    (h₀ : ∀ z : zeros (timeSlice H 0) (Icc a b),
      z.val ∈ interior (Icc a b) ∧ jacobian (timeSlice H 0) z.val ≠ 0)
    (h₁ : ∀ z : zeros (timeSlice H 1) (Icc a b),
      z.val ∈ interior (Icc a b) ∧ jacobian (timeSlice H 1) z.val ≠ 0)
    {γ : ℝ} (hγ : 0 < γ)
    (hside : ∀ y ∈ Icc (Fin.cons 0 a : Space (n+1)) (Fin.cons 1 b), ∀ i : Fin n,
      y i.succ = a i ∨ y i.succ = b i → γ ≤ ‖H y‖) :
    (∑ z : zeros (timeSlice H 1) (Icc a b), orientation (jacobian (timeSlice H 1) z.val)) =
      ∑ z : zeros (timeSlice H 0) (Icc a b), orientation (jacobian (timeSlice H 0) z.val) := by
  obtain ⟨r₀,hr₀,H₀⟩ := integral_signedCount
    ((timeSlice_contDiff hH 0).of_le (by norm_num)) isCompact_Icc h₀
  obtain ⟨r₁,hr₁,H₁⟩ := integral_signedCount
    ((timeSlice_contDiff hH 1).of_le (by norm_num)) isCompact_Icc h₁
  let r := min γ (min r₀ r₁)
  have hr : 0 < r := lt_min hγ (lt_min hr₀ hr₁)
  let ρ : ContDiffBump (0 : Space n) := ⟨r / 2,r,half_pos hr,half_lt_self hr⟩
  have hvanish {x : Space n} (h : r ≤ ‖x‖) : ρ x = 0 :=
    ρ.zero_of_le_dist (by simpa [ρ, dist_zero_right] using h)
  have hcut {R : ℝ} (hR : r ≤ R) : ∀ x ∉ ball (0 : Space n) R, ρ x = 0 := by
    intro x hx
    apply hvanish
    exact hR.trans (by simpa [mem_ball, dist_zero_right, not_lt] using hx)
  have hside' : ∀ y ∈ Icc (Fin.cons 0 a : Space (n+1)) (Fin.cons 1 b), ∀ i : Fin n,
      y i.succ = a i ∨ y i.succ = b i → ρ (H y) = 0 :=
    fun y hy i hi => hvanish ((min_le_left _ _).trans (hside y hy i hi))
  have he := integral_homotopy hH ρ.contDiff hab hside'
  rw [H₀ ρ ρ.continuous (hcut ((min_le_right _ _).trans (min_le_left _ _))),
      H₁ ρ ρ.continuous (hcut ((min_le_right _ _).trans (min_le_right _ _)))] at he
  have hc := mul_right_cancel₀ (ρ.integral_pos (μ := volume)).ne' he
  exact_mod_cast hc

#print axioms integral_signedCount
#print axioms signedCount_homotopy

end NashBounds.Degree
