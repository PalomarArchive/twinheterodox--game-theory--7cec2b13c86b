module

public import NashBounds.Multiaffine
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! Systems whose rows are factored by opponent coordinates.
A derangement assigns a distinct zero factor to every row. Its
Jacobian has one nonzero entry per row and per column. -/

namespace NashBounds.Factored

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Assignment (I : Type*) := {π : Equiv.Perm I // ∀ i, π i ≠ i}

def point (t : I → ℝ) (π : Assignment I) : I → ℝ :=
  fun j => t (π.val.symm j)

omit [Fintype I] [DecidableEq I] in
theorem point_injective {t : I → ℝ} (ht : Function.Injective t) :
    Function.Injective (point t) := by
  intro π σ h
  apply Subtype.ext
  ext i
  apply σ.val.symm.injective
  simpa using (ht (congrFun h (π.val i))).symm

def equation (c t : I → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  c i * ∏ j ∈ univ.erase i, (x j - t i)

theorem equation_zero (c t : I → ℝ) (π : Assignment I) : equation c t (point t π) = 0 := by
  ext i
  have hi : π.val i ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨π.property i,mem_univ _⟩
  have hzero : (∏ j ∈ univ.erase i, (point t π j-t i)) = 0 :=
    prod_eq_zero hi (by simp [point])
  simp [equation,hzero]

private theorem differentiable_product (S : Finset I) (a : ℝ) :
    Differentiable ℝ (fun x : I → ℝ => ∏ j ∈ S, (x j-a)) := by
  induction S using Finset.induction_on with
  | empty => simp [differentiable_const]
  | @insert j S hj ih =>
    simpa only [prod_insert hj] using
      ((differentiable_apply j).fun_sub (differentiable_const a)).fun_mul ih

theorem pivot_at (c t : I → ℝ) (x : I → ℝ) {i j : I} (hne : j ≠ i) (hz : x j = t i) :
    HasFDerivAt (fun x => equation c t x i)
      ((c i * ∏ l ∈ (univ.erase i).erase j, (x l-t i)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j)) x := by
  let S := (univ.erase i).erase j
  let f : (I → ℝ) → ℝ := fun y => y j-t i
  let g : (I → ℝ) → ℝ := fun y => c i * ∏ l ∈ S, (y l-t i)
  have hj : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨hne,mem_univ _⟩
  have hsplit : (fun y => equation c t y i) = fun y => g y * f y := by
    funext y
    unfold equation
    rw [← prod_erase_mul (univ.erase i) (fun l => y l-t i) hj]
    exact mul_assoc .. |>.symm
  have hf : HasFDerivAt f (ContinuousLinearMap.proj j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).hasFDerivAt.sub_const (t i)
  have hg : Differentiable ℝ g := (differentiable_const _).mul (differentiable_product S (t i))
  have hfzero : f x = 0 := sub_eq_zero.mpr hz
  rw [hsplit]
  simpa [hfzero, g, S] using ((hg x).hasFDerivAt.fun_mul hf)

theorem pivotDerivative (c t : I → ℝ) (π : Assignment I) (i : I) :
    HasFDerivAt (fun x => equation c t x i)
      ((c i * ∏ j ∈ (univ.erase i).erase (π.val i), (point t π j-t i)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) (π.val i)))
      (point t π) :=
  pivot_at c t (point t π) (π.property i) (by simp [point])

theorem equation_regular (c t : I → ℝ) (π : Assignment I)
    (hc : ∀ i, c i ≠ 0) (ht : Function.Injective t) :
    Function.Injective (fderiv ℝ (equation c t) (point t π)) := by
  let x := point t π
  let D := fderiv ℝ (equation c t) x
  have hcd : Differentiable ℝ (equation c t) := by
    apply differentiable_pi.mpr
    intro i
    exact (differentiable_const (c i)).mul (differentiable_product (univ.erase i) (t i))
  have hrow (i : I) (u : I → ℝ) :
      D u i = (c i * ∏ j ∈ (univ.erase i).erase (π.val i), (x j-t i)) * u (π.val i) := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
    have hl := (L.hasFDerivAt.comp x ((hcd x).hasFDerivAt)).unique (pivotDerivative c t π i)
    exact congrArg (fun A : (I → ℝ) →L[ℝ] ℝ => A u) hl
  have hcoeff (i : I) :
      c i * (∏ j ∈ (univ.erase i).erase (π.val i), (x j-t i)) ≠ 0 := by
    refine mul_ne_zero (hc i) (prod_ne_zero_iff.mpr ?_)
    intro j hj h
    exact ne_of_mem_erase hj (π.val.symm_apply_eq.mp (ht (sub_eq_zero.mp h)))
  intro u v huv
  funext j
  obtain ⟨i,rfl⟩ := π.val.surjective j
  have he := congrFun huv i
  change D u i = D v i at he
  rw [hrow,hrow] at he
  exact mul_left_cancel₀ (hcoeff i) he

#print axioms equation_regular

end NashBounds.Factored
