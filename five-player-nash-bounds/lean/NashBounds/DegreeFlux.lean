module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Tactic

@[expose] public section

/-! A smooth homotopy into a space of dimension one less than its
domain gives a divergence-free field. Its flux through each face
is the signed Jacobian integral of the restricted homotopy. -/

namespace NashBounds.Degree

open Finset Function MeasureTheory Set
open scoped BigOperators

abbrev Space (n : Nat) := Fin n → ℝ

def axis (i : Fin n) : Space n := Pi.single i 1

noncomputable def sign (p : Equiv.Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign p : ℤ) : ℝ)

noncomputable def entry (H : Space (n+1) → Space n)
    (x : Space (n+1)) (r : Fin n) (j : Fin (n+1)) : ℝ :=
  fderiv ℝ H x (axis j) r

private noncomputable def second (H : Space (n+1) → Space n)
    (x : Space (n+1)) (r : Fin n) (i j : Fin (n+1)) : ℝ :=
  fderiv ℝ (fderiv ℝ H) x (axis i) (axis j) r

noncomputable def coefficient (i : Fin (n+1))
    (p : Equiv.Perm (Fin (n+1))) : ℝ :=
  if p 0 = i then sign p else 0

/-- The i-th signed Jacobian minor, multiplied by a test density at
the value of the homotopy. The permutation chooses a column for each
row, with the first row reserved for the normal direction. -/
noncomputable def flux (H : Space (n+1) → Space n) (ρ : Space n → ℝ)
    (x : Space (n+1)) (i : Fin (n+1)) : ℝ :=
  ∑ p : Equiv.Perm (Fin (n+1)), coefficient i p *
    (ρ (H x) * ∏ r : Fin n, entry H x r (p r.succ))

private noncomputable def partialEval (r : Fin n) (j : Fin (n+1)) :
    (Space (n+1) →L[ℝ] Space n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).comp
    (ContinuousLinearMap.apply ℝ (Space n) (axis j))

private theorem partial_hasFDerivAt {H : Space (n+1) → Space n}
    (hH : ContDiff ℝ 2 H) (x : Space (n+1)) (r : Fin n) (j : Fin (n+1)) :
    HasFDerivAt (fun y => entry H y r j)
      ((partialEval r j).comp (fderiv ℝ (fderiv ℝ H) x)) x := by
  have hd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  exact (partialEval r j).hasFDerivAt.comp x ((hd.differentiable (by norm_num) x).hasFDerivAt)

theorem flux_contDiff {H : Space (n+1) → Space n} {ρ : Space n → ℝ}
    (hH : ContDiff ℝ 2 H) (hρ : ContDiff ℝ 1 ρ) (i : Fin (n+1)) :
    ContDiff ℝ 1 (fun x => flux H ρ x i) := by
  apply ContDiff.sum
  intro p _
  apply contDiff_const.mul
  apply (hρ.comp (hH.of_le (by norm_num))).mul
  apply contDiff_prod
  intro r _
  exact (partialEval r (p r.succ)).contDiff.comp (hH.fderiv_right (m := 1) (by norm_num))

private theorem flux_partial {H : Space (n+1) → Space n} {ρ : Space n → ℝ}
    (hH : ContDiff ℝ 2 H) (hρ : ContDiff ℝ 1 ρ)
    (x : Space (n+1)) (i : Fin (n+1)) :
    fderiv ℝ (fun y => flux H ρ y i) x (axis i) =
      ∑ p : Equiv.Perm (Fin (n+1)), coefficient i p *
        (ρ (H x) * (∑ r : Fin n, (∏ l ∈ univ.erase r, entry H x l (p l.succ)) *
          second H x r i (p r.succ)) +
          (∏ r : Fin n, entry H x r (p r.succ)) *
            fderiv ℝ ρ (H x) (fderiv ℝ H x (axis i))) := by
  have hcomp := ((hρ.differentiable (by norm_num) (H x)).hasFDerivAt).comp x
    ((hH.differentiable (by norm_num) x).hasFDerivAt)
  have hprod (p : Equiv.Perm (Fin (n+1))) :=
    HasFDerivAt.finsetProd (u := univ) (fun (r : Fin n) _ => partial_hasFDerivAt hH x r (p r.succ))
  have h := HasFDerivAt.sum (u := univ) (fun p _ => (hcomp.mul (hprod p)).const_mul (coefficient i p))
  have he : (∑ p : Equiv.Perm (Fin (n+1)), fun y => coefficient i p *
      (ρ (H y) * ∏ r : Fin n, entry H y r (p r.succ))) = fun y => flux H ρ y i := by
    funext y
    simp only [Finset.sum_apply, flux]
  change HasFDerivAt (∑ p : Equiv.Perm (Fin (n+1)), fun y => coefficient i p *
    (ρ (H y) * ∏ r : Fin n, entry H y r (p r.succ))) _ x at h
  rw [he] at h
  simpa only [_root_.sum_apply, smul_apply,
    add_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    partialEval, ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, second,
    Function.comp_apply]
    using congrArg (fun A : Space (n+1) →L[ℝ] ℝ => A (axis i)) h.fderiv

private theorem sign_swap {r : Fin n} (p : Equiv.Perm (Fin (n+1))) :
    sign (p * Equiv.swap 0 r.succ) = -sign p := by
  simp [sign, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Fin.succ_ne_zero r).symm]

private theorem hessian_cancels {H : Space (n+1) → Space n} (hH : ContDiff ℝ 2 H)
    (x : Space (n+1)) (r : Fin n) :
    (∑ p : Equiv.Perm (Fin (n+1)), sign p *
      ((∏ l ∈ univ.erase r, entry H x l (p l.succ)) *
        second H x r (p 0) (p r.succ))) = 0 := by
  let T (p : Equiv.Perm (Fin (n+1))) : ℝ :=
    sign p * ((∏ l ∈ univ.erase r, entry H x l (p l.succ)) *
      second H x r (p 0) (p r.succ))
  have hs (p : Equiv.Perm (Fin (n+1))) : T (p * Equiv.swap 0 r.succ) = -T p := by
    have heq : (∏ l ∈ univ.erase r, entry H x l ((p * Equiv.swap 0 r.succ) l.succ)) =
        ∏ l ∈ univ.erase r, entry H x l (p l.succ) := by
      apply prod_congr rfl
      intro l hl
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l)
        (fun h => (ne_of_mem_erase hl) (Fin.succ_injective _ h))]
    have hsymm := hH.contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num)
      (axis (p r.succ)) (axis (p 0))
    have hlast : second H x r (p r.succ) (p 0) = second H x r (p 0) (p r.succ) :=
      congrFun hsymm r
    dsimp only [T]
    rw [heq]
    simp only [sign_swap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hlast, neg_mul]
  let e := Equiv.mulRight (Equiv.swap (0 : Fin (n+1)) r.succ)
  have he : (∑ p, T p) = -(∑ p, T p) := by
    calc
      _ = ∑ p, T (e p) := (Equiv.sum_comp e T).symm
      _ = _ := by simp only [e, Equiv.coe_mulRight, hs, sum_neg_distrib]
  change (∑ p, T p) = 0
  linarith

private theorem gradient_cancels (A : Space (n+1) →L[ℝ] Space n)
    (L : Space n →L[ℝ] ℝ) :
    (∑ p : Equiv.Perm (Fin (n+1)), sign p *
      ((∏ r : Fin n, A (axis (p r.succ)) r) * L (A (axis (p 0))))) = 0 := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun j r =>
    Fin.cons (α := fun _ => ℝ) (L (A (axis j))) (A (axis j)) r
  have hd : M.det = 0 := by
    let v : Space (n+1) := Fin.cons 1 (fun r => -L (axis r))
    have hv : v ≠ 0 := fun h => by
      have e := congrFun h 0
      norm_num [v] at e
    have hker : M.mulVec v = 0 := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M, v, Fin.cons_zero, Fin.cons_succ,
        Pi.zero_apply]
      have he : (∑ r : Fin n, (A (axis j) r) • axis r) = A (axis j) := by
        funext r
        simp [axis, Pi.single_apply, mul_ite]
      have hl := congrArg L he
      simp only [map_sum, map_smul, smul_eq_mul] at hl
      simp_rw [mul_neg]
      rw [sum_neg_distrib, hl]
      ring
    by_contra h
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr h))
    apply hv
    apply hinj
    simpa using hker
  rw [Matrix.det_apply'] at hd
  convert hd using 1
  apply sum_congr rfl
  intro p _
  rw [Fin.prod_univ_succ]
  simp only [M, sign, Fin.cons_zero, Fin.cons_succ]
  ring

theorem flux_divergence_zero {H : Space (n+1) → Space n} {ρ : Space n → ℝ}
    (hH : ContDiff ℝ 2 H) (hρ : ContDiff ℝ 1 ρ) (x : Space (n+1)) :
    (∑ i, fderiv ℝ (fun y => flux H ρ y i) x (axis i)) = 0 := by
  simp_rw [flux_partial hH hρ x]
  rw [sum_comm]
  simp [coefficient, ite_mul, sum_ite_eq, mul_add, sum_add_distrib]
  have hd := gradient_cancels (fderiv ℝ H x) (fderiv ℝ ρ (H x))
  change (∑ p : Equiv.Perm (Fin (n+1)), sign p *
    ((∏ r : Fin n, entry H x r (p r.succ)) *
      fderiv ℝ ρ (H x) (fderiv ℝ H x (axis (p 0))))) = 0 at hd
  rw [hd, add_zero]
  calc
    _ = ρ (H x) * (∑ p : Equiv.Perm (Fin (n+1)), ∑ r : Fin n, sign p *
        ((∏ l ∈ univ.erase r, entry H x l (p l.succ)) * second H x r (p 0) (p r.succ))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [← mul_sum]
      ring
    _ = 0 := by
      rw [sum_comm, sum_eq_zero (fun r _ => hessian_cancels hH x r), mul_zero]

noncomputable def jacobian (F : Space n → Space n) (x : Space n) : ℝ :=
  (fderiv ℝ F x).toLinearMap.det

noncomputable def timeSlice (H : Space (n+1) → Space n) (t : ℝ) (x : Space n) : Space n :=
  H (Fin.cons (α := fun _ => ℝ) t x)

private noncomputable def insertTime : Space n →L[ℝ] Space (n+1) :=
  ContinuousLinearMap.pi (Fin.cons (α := fun _ => Space n →L[ℝ] ℝ) 0 ContinuousLinearMap.proj)

private theorem insertTime_axis (j : Fin n) : insertTime (axis j) = axis j.succ := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [insertTime, axis, Fin.succ_ne_zero]
  · simp [insertTime, axis, Pi.single_apply, Fin.succ_inj]

theorem timeSlice_contDiff {H : Space (n+1) → Space n} (hH : ContDiff ℝ 2 H) (t : ℝ) :
    ContDiff ℝ 2 (timeSlice H t) := by
  apply hH.comp
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases contDiff_const (fun j => ?_) i
  simpa only [Fin.cons_succ] using (contDiff_apply ℝ (fun _ : Fin n => ℝ) (n := 2) j)

private theorem timeSlice_fderiv {H : Space (n+1) → Space n} (hH : ContDiff ℝ 2 H)
    (t : ℝ) (x : Space n) :
    fderiv ℝ (timeSlice H t) x = (fderiv ℝ H (Fin.cons t x)).comp insertTime := by
  have he : (Fin.cons (α := fun _ : Fin (n+1) => ℝ) t) =
      fun y : Space n => insertTime y + Pi.single 0 t := by
    funext y i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [insertTime]
    · simp [insertTime]
  have hi : HasFDerivAt (Fin.cons (α := fun _ => ℝ) t) insertTime x := by
    rw [he]
    exact insertTime.hasFDerivAt.add_const _
  exact (((hH.differentiable (by norm_num) (Fin.cons t x)).hasFDerivAt).comp x hi).fderiv

private theorem flux_at_time {H : Space (n+1) → Space n} (hH : ContDiff ℝ 2 H)
    (ρ : Space n → ℝ) (t : ℝ) (x : Space n) :
    flux H ρ (Fin.cons t x) 0 = ρ (timeSlice H t x) * jacobian (timeSlice H t) x := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun j r =>
    Fin.cons (α := fun _ => ℝ) (axis 0 j) (fun k => entry H (Fin.cons t x) k j) r
  have hflux : flux H ρ (Fin.cons t x) 0 = ρ (H (Fin.cons t x)) * M.det := by
    rw [Matrix.det_apply', mul_sum]
    apply sum_congr rfl
    intro p _
    rw [Fin.prod_univ_succ]
    change coefficient 0 p * (ρ (H (Fin.cons t x)) * ∏ r, entry H (Fin.cons t x) r (p r.succ)) =
      ρ (H (Fin.cons t x)) * (sign p * (axis 0 (p 0) * ∏ r, entry H (Fin.cons t x) r (p r.succ)))
    by_cases hp : p 0 = 0
    · simp [coefficient, axis, hp]
      ring
    · simp [coefficient, axis, hp]
  rw [hflux, jacobian, timeSlice_fderiv hH, ← LinearMap.det_toMatrix']
  congr 1
  symm
  rw [← Matrix.det_transpose (LinearMap.toMatrix' ((fderiv ℝ H (Fin.cons t x)).comp insertTime).toLinearMap)]
  symm
  rw [Matrix.det_succ_column_zero, Fintype.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul]
    have hM : M (0 : Fin (n+1)) 0 = 1 := by simp [M, axis]
    rw [hM, one_mul]
    congr 1
    ext j r
    change entry H (Fin.cons t x) r (Fin.succAbove 0 j) =
      fderiv ℝ H (Fin.cons t x) (insertTime (axis j)) r
    rw [Fin.succAbove_zero, insertTime_axis]
    rfl
  · intro j hj
    have hM : M j 0 = 0 := by simp [M, axis, Pi.single_eq_of_ne hj]
    rw [hM, mul_zero, zero_mul]

set_option maxHeartbeats 650000 in
/-- The signed Jacobian integrals at the endpoints agree when the
test density vanishes on the image of every spatial side. -/
theorem integral_homotopy {H : Space (n+1) → Space n} {ρ : Space n → ℝ}
    (hH : ContDiff ℝ 2 H) (hρ : ContDiff ℝ 1 ρ)
    {a b : Space n} (hab : a ≤ b)
    (hside : ∀ y ∈ Icc (Fin.cons 0 a : Space (n+1)) (Fin.cons 1 b), ∀ i : Fin n,
      y i.succ = a i ∨ y i.succ = b i → ρ (H y) = 0) :
    (∫ x in Icc a b, ρ (timeSlice H 1 x) * jacobian (timeSlice H 1) x) =
      ∫ x in Icc a b, ρ (timeSlice H 0 x) * jacobian (timeSlice H 0) x := by
  let A : Space (n+1) := Fin.cons 0 a
  let B : Space (n+1) := Fin.cons 1 b
  have hAB : A ≤ B := fun i => Fin.cases zero_le_one hab i
  have hdiv : (fun x : Space (n+1) => ∑ i, fderiv ℝ (fun y => flux H ρ y i) x (Pi.single i 1)) =
      fun _ => 0 := funext (flux_divergence_zero hH hρ)
  have hd := integral_divergence_of_hasFDerivAt_off_countable' A B hAB
    (fun i x => flux H ρ x i) (fun i x => fderiv ℝ (fun y => flux H ρ y i) x)
    ∅ countable_empty (fun i => (flux_contDiff hH hρ i).continuous.continuousOn)
    (fun x _ i => ((flux_contDiff hH hρ i).differentiable (by norm_num) x).hasFDerivAt)
    (by rw [hdiv]; exact integrableOn_zero)
  have hloc (i : Fin (n+1)) (x : Space n) (c : ℝ)
      (hx : x ∈ Icc (A ∘ i.succAbove) (B ∘ i.succAbove))
      (hc : c ∈ Icc (A i) (B i)) :
      i.insertNth (α := fun _ => ℝ) c x ∈ Icc A B := by
    constructor <;> intro j <;> by_cases hj : j = i
    · simpa [hj] using hc.1
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa using hx.1 l
    · simpa [hj] using hc.2
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa using hx.2 l
  rw [hdiv, integral_zero] at hd
  rw [Fintype.sum_eq_single 0] at hd
  · simp only [A, B, Fin.succAbove_zero, Function.comp_def, Fin.cons_zero, Fin.cons_succ,
      Fin.insertNth_zero', flux_at_time hH] at hd
    exact sub_eq_zero.mp hd.symm
  · intro i hi
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
    have hzero (c : ℝ) (hc : c = A j.succ ∨ c = B j.succ) :
        (∫ x in Icc (A ∘ j.succ.succAbove) (B ∘ j.succ.succAbove),
          flux H ρ (j.succ.insertNth (α := fun _ => ℝ) c x) j.succ) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      have hcb : c ∈ Icc (A j.succ) (B j.succ) := by
        rcases hc with rfl | rfl
        · exact Set.left_mem_Icc.mpr (hAB j.succ)
        · exact Set.right_mem_Icc.mpr (hAB j.succ)
      have hz := hside _ (hloc _ _ _ hx hcb) j (by
        simpa only [Fin.insertNth_apply_same, A, B, Fin.cons_succ] using hc)
      simp [flux, hz]
    rw [hzero _ (Or.inr rfl), hzero _ (Or.inl rfl), sub_self]

#print axioms flux_divergence_zero
#print axioms integral_homotopy

end NashBounds.Degree
