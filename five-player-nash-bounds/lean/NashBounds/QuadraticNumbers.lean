module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

@[expose] public section

/-! Exact arithmetic for the comparison certificates. A pair (a,b)
represents a + b√d, with the same rational d throughout a branch.
The sign test compares rational squares. -/

namespace NashBounds

structure Quadratic (d : ℚ) where
  rat : ℚ
  rad : ℚ
  deriving DecidableEq

namespace Quadratic

def rational (a : ℚ) : Quadratic d := ⟨a,0⟩
def radical (d : ℚ) : Quadratic d := ⟨0,1⟩

instance : Zero (Quadratic d) := ⟨rational 0⟩
instance : One (Quadratic d) := ⟨rational 1⟩
instance : Add (Quadratic d) := ⟨fun x y => ⟨x.rat+y.rat,x.rad+y.rad⟩⟩
instance : Neg (Quadratic d) := ⟨fun x => ⟨-x.rat,-x.rad⟩⟩
instance : Sub (Quadratic d) := ⟨fun x y => x + -y⟩
instance : Mul (Quadratic d) :=
  ⟨fun x y => ⟨x.rat*y.rat+x.rad*y.rad*d,x.rat*y.rad+x.rad*y.rat⟩⟩

def conjugate (x : Quadratic d) : Quadratic d := ⟨x.rat,-x.rad⟩
def norm (x : Quadratic d) : ℚ := x.rat*x.rat-x.rad*x.rad*d

instance : Inv (Quadratic d) :=
  ⟨fun x => if x.norm = 0 then rational (2*x.rat)⁻¹
    else ⟨x.rat/x.norm,-x.rad/x.norm⟩⟩

instance : Div (Quadratic d) := ⟨fun x y => x*y⁻¹⟩

noncomputable def eval (x : Quadratic d) : ℝ := x.rat + x.rad*Real.sqrt d

theorem eval_rational (a : ℚ) : (rational (d := d) a).eval = a := by simp [eval,rational]
@[simp] theorem eval_zero : (0 : Quadratic d).eval = 0 := by
  change (rational (d := d) 0).eval = 0
  rw [eval_rational]
  norm_num
@[simp] theorem eval_one : (1 : Quadratic d).eval = 1 := by
  change (rational (d := d) 1).eval = 1
  rw [eval_rational]
  norm_num
@[simp] theorem eval_radical : (radical d).eval = Real.sqrt d := by simp [eval,radical]

@[simp] theorem eval_add (x y : Quadratic d) : (x+y).eval = x.eval + y.eval := by
  change ((x.rat+y.rat : ℚ) : ℝ) + ((x.rad+y.rad : ℚ) : ℝ)*Real.sqrt d = _
  push_cast
  unfold eval
  ring

@[simp] theorem eval_neg (x : Quadratic d) : (-x).eval = -x.eval := by
  change ((-x.rat : ℚ) : ℝ) + ((-x.rad : ℚ) : ℝ)*Real.sqrt d = _
  push_cast
  unfold eval
  ring

@[simp] theorem eval_sub (x y : Quadratic d) : (x-y).eval = x.eval - y.eval := by
  change (x + -y).eval = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

theorem eval_mul (hd : 0 ≤ d) (x y : Quadratic d) : (x*y).eval = x.eval*y.eval := by
  have h := Real.sq_sqrt (by exact_mod_cast hd : (0 : ℝ) ≤ d)
  change ((x.rat*y.rat+x.rad*y.rad*d : ℚ) : ℝ) +
    ((x.rat*y.rad+x.rad*y.rat : ℚ) : ℝ)*Real.sqrt d = _
  push_cast
  unfold eval
  linear_combination -(x.rad : ℝ)*y.rad*h

theorem eval_inv (hd : 0 ≤ d) (x : Quadratic d) (hx : x.eval ≠ 0) :
    (x⁻¹).eval = x.eval⁻¹ := by
  have hnorm : x.eval*x.conjugate.eval = x.norm := by
    have he : x*x.conjugate = rational x.norm := by
      change (⟨x.rat*x.rat+x.rad*(-x.rad)*d,x.rat*(-x.rad)+x.rad*x.rat⟩ : Quadratic d) = _
      simp only [rational,norm,Quadratic.mk.injEq]
      constructor <;> ring
    rw [← eval_mul hd,he,eval_rational]
  change (if x.norm = 0 then rational (2*x.rat)⁻¹
    else (⟨x.rat/x.norm,-x.rad/x.norm⟩ : Quadratic d)).eval = x.eval⁻¹
  split
  · rename_i he
    have hc : x.conjugate.eval = 0 := by
      rw [he,Rat.cast_zero] at hnorm
      exact (mul_eq_zero.mp hnorm).resolve_left hx
    rw [eval_rational]
    push_cast
    have h : x.eval = 2*x.rat := by
      unfold eval conjugate at *
      push_cast at hc
      linarith
    rw [h]
  · rename_i he
    have hf : (x.norm : ℝ) ≠ 0 := by exact_mod_cast he
    change ((x.rat/x.norm : ℚ) : ℝ) + ((-x.rad/x.norm : ℚ) : ℝ)*Real.sqrt d = _
    push_cast
    field_simp
    simp only [eval,conjugate] at hnorm ⊢
    push_cast at hnorm
    linear_combination hnorm

theorem eval_div (hd : 0 ≤ d) (x y : Quadratic d) (hy : y.eval ≠ 0) :
    (x/y).eval = x.eval/y.eval := by
  change (x*y⁻¹).eval = _
  rw [eval_mul hd, eval_inv hd y hy, div_eq_mul_inv]

def positive (x : Quadratic d) : Bool :=
  if d = 0 ∨ x.rad = 0 then decide (0 < x.rat)
  else if 0 < x.rad then
    decide (0 ≤ x.rat ∨ x.rat*x.rat < x.rad*x.rad*d)
  else decide (0 < x.rat ∧ x.rad*x.rad*d < x.rat*x.rat)

theorem positive_iff (hd : 0 ≤ d) (x : Quadratic d) :
    x.positive = true ↔ 0 < x.eval := by
  have hSQ := Real.sq_sqrt (by exact_mod_cast hd : (0 : ℝ) ≤ d)
  unfold positive
  split
  · rename_i h
    rcases h with h | h
    · subst d
      simp [eval]
    · simp [eval,h]
  · rename_i h
    have hd' : 0 < d := lt_of_le_of_ne hd (fun he => h (Or.inl he.symm))
    have hs : 0 < Real.sqrt d := Real.sqrt_pos_of_pos (by exact_mod_cast hd')
    have hb : (x.rad : ℝ) ≠ 0 := by exact_mod_cast (fun he => h (Or.inr he) : x.rad ≠ 0)
    split
    · rename_i hr
      have hr' : (0 : ℝ) < x.rad := by exact_mod_cast hr
      have hpos := mul_pos hr' hs
      have he : ((x.rad : ℝ)*Real.sqrt d)^2 = x.rad*x.rad*d := by
        rw [mul_pow,hSQ,pow_two]
      simp only [decide_eq_true_eq,eval]
      have hh : x.rat*x.rat < x.rad*x.rad*d ↔
          (x.rat : ℝ)^2 < ((x.rad : ℝ)*Real.sqrt d)^2 := by
        rw [he,pow_two]
        exact_mod_cast Iff.rfl
      rw [hh]
      by_cases hrat : 0 ≤ x.rat
      · have hrat' : (0 : ℝ) ≤ x.rat := by exact_mod_cast hrat
        simp [hrat, add_pos_of_nonneg_of_pos hrat' hpos]
      · have hrat' : (x.rat : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hrat
        simp only [hrat,false_or]
        constructor <;> intro hl <;> nlinarith [sq_nonneg ((x.rat : ℝ)+x.rad*Real.sqrt d)]
    · rename_i hr
      have hr' : (x.rad : ℝ) < 0 :=
        lt_of_le_of_ne (by exact_mod_cast le_of_not_gt hr) hb
      have hneg := mul_neg_of_neg_of_pos hr' hs
      have he : ((x.rad : ℝ)*Real.sqrt d)^2 = x.rad*x.rad*d := by
        rw [mul_pow,hSQ,pow_two]
      simp only [decide_eq_true_eq,eval]
      have hh : x.rad*x.rad*d < x.rat*x.rat ↔
          ((x.rad : ℝ)*Real.sqrt d)^2 < (x.rat : ℝ)^2 := by
        rw [he,pow_two]
        exact_mod_cast Iff.rfl
      rw [hh]
      by_cases hrat : 0 < x.rat
      · have hrat' : (0 : ℝ) < x.rat := by exact_mod_cast hrat
        simp only [hrat,true_and]
        constructor <;> intro hl <;> nlinarith [sq_nonneg ((x.rat : ℝ)+x.rad*Real.sqrt d)]
      · have hrat' : (x.rat : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hrat
        simp [hrat, (add_neg_of_nonpos_of_neg hrat' hneg).not_gt]

def zeroTest (x : Quadratic d) : Bool := !x.positive && !(-x).positive

theorem zeroTest_iff (hd : 0 ≤ d) (x : Quadratic d) :
    x.zeroTest = true ↔ x.eval = 0 := by
  simp only [zeroTest,Bool.and_eq_true_iff,Bool.not_eq_true',← Bool.not_eq_true,
    positive_iff hd,eval_neg]
  constructor <;> intro h
  · exact le_antisymm (le_of_not_gt h.1) (by linarith [le_of_not_gt h.2])
  · simp [h]

end Quadratic
end NashBounds
