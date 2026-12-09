module

public import NashBounds.IndexDerivative
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! The box contraction controls the sign as well as nonsingularity
of the active Jacobian. -/

namespace NashBounds

open Finset Metric Set
open scoped BigOperators NNReal

private theorem positive_det_near_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (hA : ‖1-A‖ < 1) :
    0 < A.det := by
  let P (t : ℝ) : E →L[ℝ] E := 1-t • (1-A)
  have he : P 1 = A := by simp [P]
  have hc : ContinuousOn (fun t => (P t).det) (Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.sub
      (continuous_id.smul continuous_const))).continuousOn
  by_contra! hneg
  have h0 : (P 0).det = 1 := by
    rw [show P 0 = 1 by simp [P]]
    change (1 : E →ₗ[ℝ] E).det = 1
    exact map_one _
  obtain ⟨t,ht,hz⟩ := (intermediate_value_Icc' zero_le_one hc) (show
      (0 : ℝ) ∈ Icc (P 1).det (P 0).det by
      simp [he,h0,hneg])
  have hn : ‖t • (1-A)‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hA)
  have hu := isUnit_one_sub_of_norm_lt_one hn
  have hv := (hu.map ContinuousLinearMap.toLinearMapRingHom).map LinearMap.det
  exact (isUnit_iff_ne_zero.mp hv) hz

namespace RealGame

theorem equations_jacobian (g : RealGame n) (s : Face n) (x : s.FreeProfile) :
    Degree.jacobian (g.equations s) (s.lift x) = LinearMap.det (fderiv ℝ (s.reduced g) x).toLinearMap := by
  classical
  let A := fderiv ℝ (g.equations s) (s.lift x)
  let B := fderiv ℝ (s.reduced g) x
  let M := LinearMap.toMatrix' A.toLinearMap
  let mix (i : Fin n) : Prop := s i = none
  have hf : Differentiable ℝ (g.equations s) :=
    ((RealGame.equations_contDiff s).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num)
  have hfixed (i : Fin n) (hi : ¬mix i) (j : Fin n) :
      M i j = (Pi.single j 1 : Profile n) i := by
    have he : M i j = A (Pi.single j 1) i := by
      change LinearMap.toMatrix' A.toLinearMap i j = _
      rw [LinearMap.toMatrix'_apply]
      rfl
    rw [he]
    cases hs : s i with
    | none => exact (hi hs).elim
    | some a =>
      let L : Profile n →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hD := L.hasFDerivAt.comp (s.lift x) (hf (s.lift x)).hasFDerivAt
      have he : L ∘ g.equations s = fun p => p i - action a := by
        funext p
        simp [L,RealGame.equations,hs]
      rw [he] at hD
      have hh := hD.unique (L.hasFDerivAt.sub_const (action a : ℝ))
      exact congrArg (fun T : Profile n →L[ℝ] ℝ => T (Pi.single j 1)) hh
  have hm : s.project.comp (A.comp s.liftDirection) = B := by
    have hD := s.project.hasFDerivAt.comp x
      ((hf (s.lift x)).hasFDerivAt.comp x (s.lift_hasFDerivAt x))
    have he : s.project ∘ (g.equations s ∘ s.lift) = s.reduced g := by
      funext y i
      have hpin : RealGame.pin s (s.lift y) = s.lift y := by
        funext j
        cases hs : s j <;> simp [RealGame.pin,Face.lift,hs]
      simp [Face.reduced,RealGame.equations,i.property,hpin]
    rw [he] at hD
    exact hD.fderiv.symm
  have htri : ∀ i, ¬mix i → ∀ j, mix j → M i j = 0 := by
    intro i hi j hj
    have hne : i ≠ j := by intro h; subst i; exact hi hj
    rw [hfixed i hi j,Pi.single_eq_of_ne hne]
  have hB : M.toSquareBlockProp mix = LinearMap.toMatrix' B.toLinearMap := by
    ext i j
    have h := congrArg (fun T : s.FreeProfile →L[ℝ] s.FreeProfile => T (Pi.single j 1) i) hm
    simpa [M,Matrix.toSquareBlockProp,LinearMap.toMatrix'_apply,Pi.single_apply,
      ← Pi.single_apply,Face.liftDirection_single] using h
  have hI : M.toSquareBlockProp (fun i => ¬mix i) = 1 := by
    ext i j
    simp [Matrix.toSquareBlockProp,hfixed i.val i.property j.val, Matrix.one_apply,Pi.single_apply,
      Subtype.ext_iff]
  change A.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix' A.toLinearMap]
  change M.det = _
  rw [M.twoBlockTriangular_det mix htri,hB,hI,Matrix.det_one,mul_one,LinearMap.det_toMatrix']

end RealGame

namespace Box

noncomputable def chartLinear (b : Box) : Point →L[ℝ] Point :=
  ContinuousLinearMap.pi fun i =>
    ((b.support i).elim (radius : ℝ) (fun _ => 1)) • ContinuousLinearMap.proj i

theorem chart_hasFDerivAt (b : Box) (x : Point) :
    HasFDerivAt b.chart b.chartLinear x := by
  have he : b.chart = fun x => b.chartLinear x + b.chart 0 := by
    funext x i
    simp [chart,chartLinear,add_comm]
  rw [he]
  exact b.chartLinear.hasFDerivAt.add_const _

theorem chart_det_pos (b : Box) : 0 < b.chartLinear.det := by
  let a (i : Player) := (b.support i).elim (radius : ℝ) (fun _ => 1)
  have hM : LinearMap.toMatrix' b.chartLinear.toLinearMap = Matrix.diagonal a := by
    ext i j
    by_cases h : i = j <;> simp [chartLinear,LinearMap.toMatrix'_apply,Matrix.diagonal,a,h]
  change 0 < b.chartLinear.toLinearMap.det
  rw [← LinearMap.det_toMatrix',hM,Matrix.det_diagonal]
  exact prod_pos fun i _ => by cases hs : b.support i <;> norm_num [a,radius,hs]

def inverseDet (b : Box) : ℚ := Matrix.det b.inverse

set_option maxRecDepth 4000 in
theorem inverseDet_cast (b : Box) : (b.inverseDet : ℝ) = b.preconditioner.det := by
  let M : Matrix Player Player ℚ := b.inverse
  have hM : (Rat.castHom ℝ).mapMatrix M = LinearMap.toMatrix' b.preconditioner.toLinearMap := by
    ext i j
    simp [preconditioner, LinearMap.toMatrix'_apply, M]
    change (Rat.castHom ℝ).mapMatrix b.inverse i j =
      (fun t => (b.inverse i t : ℝ)) ⬝ᵥ Pi.single j 1
    rw [dotProduct_single_one]
    rfl
  calc
    _ = ((Rat.castHom ℝ).mapMatrix M).det := (Rat.castHom ℝ).map_det M
    _ = _ := by rw [hM,LinearMap.det_toMatrix']

theorem preconditioned_det_pos (b : Box) (g : Game) (hc : b.check g = true)
    {p : Point} (hp : b.Contains p) (hr : g.RegularOn b.support p) :
    0 < (b.inverseDet : ℝ) * Degree.jacobian (g.toRealGame.equations b.support) p := by
  let x (i : Player) := if b.support i = none then (p i-(b.center i : ℝ))/radius else 0
  have he : b.chart x = p := by
    funext i
    have h := hp i
    cases hs : b.support i with
    | none =>
      simp only [chart,offset,x,hs,Option.elim,ite_true]
      have hn : (radius : ℝ) ≠ 0 := by norm_num [radius]
      field_simp
      ring
    | some a =>
      simp only [hs] at h
      cases a <;> simpa [chart,offset,x,hs,action] using h.symm
  have hx (i : Player) : |x i| ≤ 1 := by
    have h := hp i
    cases hs : b.support i with
    | none =>
      simp only [hs] at h
      simp only [x,hs,ite_true,abs_div,abs_of_pos (show (0 : ℝ) < radius by norm_num [radius])]
      exact (div_le_one (by norm_num [radius])).mpr h.2.2
    | some _ => simp [x,hs]
  let H (x : Point) (i : Player) := (b.iteration g i).real.evaluate x
  have htests (i : Player) := List.all_eq_true.mp hc i (List.mem_finRange i)
  have hb (i : Player) : ((b.iteration g i).bounds.1 < 1) ∧
      ((b.iteration g i).bounds.2 ≤ 1/2) := by
    have ht := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (htests i)).1)
    exact ⟨of_decide_eq_true ht.1, of_decide_eq_true ht.2⟩
  have hzero := (Game.toRealGame_regularOn hr).zero
  rw [Game.toRealGame_equations] at hzero
  have hfixed : H x = x := by rw [show H x = _ from b.iteration_evaluate g x,he,hzero,map_zero,sub_zero]
  have hxin : ‖x‖ < 1 := by
    rw [← hfixed,pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
    intro i
    have hv := Poly.evaluate_bound (b.iteration g i).real x hx
    rw [Poly.real_bounds] at hv
    have hlt : ((b.iteration g i).bounds.1 : ℝ) < 1 := by exact_mod_cast (hb i).1
    exact hv.trans_lt hlt
  have hcoords (x : Point) (hx : x ∈ closedBall (0 : Point) 1) : ∀ i, |x i| ≤ 1 := by
    intro i
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx)
  have hLip : LipschitzOnWith (1/2 : ℝ≥0) H (closedBall (0 : Point) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simp only [dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have huv (j : Player) : |u j-v j| ≤ ‖u-v‖ := norm_le_pi_norm (u-v) j
    have hh := Poly.evaluate_lip (b.iteration g i).real u v
      (hcoords u hu) (hcoords v hv) ‖u-v‖ (norm_nonneg _) huv
    rw [Poly.real_bounds] at hh
    have hl : ((b.iteration g i).bounds.2 : ℝ) ≤ 1/2 := by
      have hle := (Rat.cast_le (K := ℝ)).mpr (hb i).2
      simpa using hle
    exact hh.trans (by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg (u-v)))
  let D := fderiv ℝ (g.toRealGame.equations b.support) p
  let T := b.preconditioner.comp (D.comp b.chartLinear)
  have hf : Differentiable ℝ (g.toRealGame.equations b.support) :=
    ((RealGame.equations_contDiff b.support).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num)
  have heq : HasFDerivAt (g.toRealGame.equations b.support ∘ b.chart) (D.comp b.chartLinear) x := by
    have hD : HasFDerivAt (g.toRealGame.equations b.support) D (b.chart x) := he.symm ▸ (hf p).hasFDerivAt
    exact hD.comp x (b.chart_hasFDerivAt x)
  have hD : HasFDerivAt H (1-T) x := by
    convert (hasFDerivAt_id (x : Point)).sub (b.preconditioner.hasFDerivAt.comp x heq) using 1
    funext y
    simpa [H,Function.comp_def] using b.iteration_evaluate g y
  have hn := norm_fderiv_le_of_lipschitzOn ℝ
    (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hxin)) hLip
  rw [hD.fderiv] at hn
  have hdet := positive_det_near_one T (hn.trans_lt (by norm_num))
  rw [inverseDet_cast]
  change 0 < b.preconditioner.toLinearMap.det * D.toLinearMap.det
  change 0 < (b.preconditioner.toLinearMap.comp (D.toLinearMap.comp b.chartLinear.toLinearMap)).det at hdet
  rw [LinearMap.det_comp,LinearMap.det_comp,← mul_assoc] at hdet
  exact pos_of_mul_pos_left hdet (chart_det_pos b).le

end Box
end NashBounds
