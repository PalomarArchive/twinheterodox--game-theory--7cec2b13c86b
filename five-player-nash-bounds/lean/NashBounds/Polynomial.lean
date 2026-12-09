module

public import NashBounds.Contraction
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

@[expose] public section

/-! Multiaffine polynomials in a centered box. At depth `n + 1`,
`branch p q` means `p + x₀ q` in the coefficient representation and
stores the two opposite faces in the corner representation. -/

namespace NashBounds

inductive Poly (R : Type) : Nat → Type
  | constant : R → Poly R 0
  | branch {n : Nat} : Poly R n → Poly R n → Poly R (n+1)
  deriving Repr

namespace Poly

def map (f : R → S) : Poly R n → Poly S n
  | .constant a => .constant (f a)
  | .branch p q => .branch (p.map f) (q.map f)

def zip (f : R → S → T) : Poly R n → Poly S n → Poly T n
  | .constant a, .constant b => .constant (f a b)
  | .branch p q, .branch r s => .branch (p.zip f r) (q.zip f s)

def zero [Zero R] : (n : Nat) → Poly R n
  | 0 => .constant 0
  | n+1 => .branch (zero n) (zero n)

def constantPolynomial [Zero R] (a : R) : (n : Nat) → Poly R n
  | 0 => .constant a
  | n+1 => .branch (constantPolynomial a n) (zero n)

def coordinate [Zero R] [One R] : {n : Nat} → Fin n → Poly R n
  | n+1, i => Fin.cases (.branch (zero n) (constantPolynomial 1 n))
      (fun j => .branch (coordinate j) (zero n)) i

def evaluate [Add R] [Mul R] : Poly R n → (Fin n → R) → R
  | .constant a, _ => a
  | .branch p q, x => p.evaluate (Fin.tail x) + x 0 * q.evaluate (Fin.tail x)

def interpolate [Add R] [Sub R] [Mul R] : Poly R n → (Fin n → R) → R
  | .constant a, _ => a
  | .branch p q, x =>
    let l := p.interpolate (Fin.tail x)
    l + x 0 * (q.interpolate (Fin.tail x) - l)

/-- Convert corner data to coefficients in the scaled coordinates
`offset + scale * x`. The constant and slope of the first coordinate
are obtained by substituting this affine expression into interpolation. -/
def center [Add R] [Sub R] [Mul R] :
    Poly R n → (Fin n → R) → (Fin n → R) → Poly R n
  | .constant a, _, _ => .constant a
  | .branch p q, offset, scale =>
    let l := p.center (Fin.tail offset) (Fin.tail scale)
    let r := q.center (Fin.tail offset) (Fin.tail scale)
    let d := r.zip (· - ·) l
    .branch (l.zip (· + ·) (d.map (offset 0 * ·))) (d.map (scale 0 * ·))

/-- Absolute-value and Lipschitz bounds on the unit cube. In the branch
case the new coordinate contributes the bound on its coefficient. -/
def bounds [AddGroup R] [Lattice R] : Poly R n → R × R
  | .constant a => (|a|, 0)
  | .branch p q => ⟨p.bounds.1 + q.bounds.1, p.bounds.2 + q.bounds.2 + q.bounds.1⟩

section Identities

variable [CommRing R]

@[simp] theorem evaluate_zero (x : Fin n → R) : (zero n).evaluate x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zero, evaluate, ih]

@[simp] theorem evaluate_add (p q : Poly R n) (x : Fin n → R) :
    (p.zip (· + ·) q).evaluate x = p.evaluate x + q.evaluate x := by
  induction p with
  | constant a => cases q; rfl
  | branch p r hp hr =>
    cases q with
    | branch q s =>
      simp only [zip, evaluate, hp, hr]
      ring

@[simp] theorem evaluate_sub (p q : Poly R n) (x : Fin n → R) :
    (p.zip (· - ·) q).evaluate x = p.evaluate x - q.evaluate x := by
  induction p with
  | constant a => cases q; rfl
  | branch p r hp hr =>
    cases q with
    | branch q s =>
      simp only [zip, evaluate, hp, hr]
      ring

@[simp] theorem evaluate_scale (p : Poly R n) (a : R) (x : Fin n → R) :
    (p.map (a * ·)).evaluate x = a * p.evaluate x := by
  induction p with
  | constant a => rfl
  | branch p q hp hq =>
    simp only [map, evaluate, hp, hq]
    ring

theorem evaluate_center (p : Poly R n) (offset scale x : Fin n → R) :
    (p.center offset scale).evaluate x =
      p.interpolate (fun i => offset i + scale i * x i) := by
  induction p with
  | constant a => rfl
  | @branch n p q hp hq =>
    have htail : Fin.tail (fun i => offset i + scale i * x i) =
        (fun i : Fin n => offset i.succ + scale i.succ * x i.succ) := rfl
    simp only [center, evaluate, evaluate_add, evaluate_sub, evaluate_scale,
      hp, hq, interpolate, htail, Fin.tail_def]
    change p.interpolate (fun i => offset i.succ + scale i.succ * x i.succ) + _ + _ = _
    ring

end Identities

section RealAnalysis

theorem evaluate_differentiable (p : Poly ℝ n) :
    Differentiable ℝ (fun x => p.evaluate x) := by
  induction p with
  | constant a => exact differentiable_const a
  | @branch n p q hp hq =>
    have htail : Differentiable ℝ (Fin.tail : (Fin (n+1) → ℝ) → (Fin n → ℝ)) :=
      differentiable_pi.mpr fun i => differentiable_apply i.succ
    exact (hp.comp htail).add ((differentiable_apply 0).mul (hq.comp htail))

theorem bounds_nonneg (p : Poly ℝ n) : 0 ≤ p.bounds.1 ∧ 0 ≤ p.bounds.2 := by
  induction p with
  | constant a => simp [bounds, abs_nonneg]
  | branch p q hp hq =>
    exact ⟨add_nonneg hp.1 hq.1, add_nonneg (add_nonneg hp.2 hq.2) hq.1⟩

theorem evaluate_bound (p : Poly ℝ n) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) : |p.evaluate x| ≤ p.bounds.1 := by
  induction p with
  | constant a => exact le_rfl
  | branch p q hp hq =>
    have hp' := hp (Fin.tail x) (fun i => hx i.succ)
    have hq' := hq (Fin.tail x) (fun i => hx i.succ)
    change |p.evaluate (Fin.tail x) + x 0 * q.evaluate (Fin.tail x)| ≤ p.bounds.1 + q.bounds.1
    have h := mul_le_mul_of_nonneg_right (hx 0) (abs_nonneg (q.evaluate (Fin.tail x)))
    rw [one_mul] at h
    have hproduct : |x 0 * q.evaluate (Fin.tail x)| ≤ q.bounds.1 := by
      rw [abs_mul]
      exact h.trans hq'
    exact (abs_add_le ..).trans (add_le_add hp' hproduct)

theorem evaluate_lip (p : Poly ℝ n) (x y : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hxy : ∀ i, |x i - y i| ≤ δ) :
    |p.evaluate x - p.evaluate y| ≤ p.bounds.2 * δ := by
  induction p with
  | constant a => simp [evaluate, bounds]
  | branch p q hp hq =>
    have hp' := hp (Fin.tail x) (Fin.tail y) (fun i => hx i.succ)
      (fun i => hy i.succ) (fun i => hxy i.succ)
    have hq' := hq (Fin.tail x) (Fin.tail y) (fun i => hx i.succ)
      (fun i => hy i.succ) (fun i => hxy i.succ)
    have hqY := evaluate_bound q (Fin.tail y) (fun i => hy i.succ)
    simp only [evaluate, bounds]
    have he : p.evaluate (Fin.tail x) + x 0 * q.evaluate (Fin.tail x) -
        (p.evaluate (Fin.tail y) + y 0 * q.evaluate (Fin.tail y)) =
        (p.evaluate (Fin.tail x) - p.evaluate (Fin.tail y)) +
        (x 0 * (q.evaluate (Fin.tail x) - q.evaluate (Fin.tail y)) +
          (x 0 - y 0) * q.evaluate (Fin.tail y)) := by ring
    rw [he]
    have hfirst : |x 0 * (q.evaluate (Fin.tail x) - q.evaluate (Fin.tail y))| ≤
        q.bounds.2 * δ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hx 0) (abs_nonneg _)).trans (by simpa using hq')
    have hsecond : |(x 0 - y 0) * q.evaluate (Fin.tail y)| ≤ q.bounds.1 * δ := by
      rw [abs_mul]
      simpa [mul_comm] using mul_le_mul (hxy 0) hqY (abs_nonneg _) hδ
    calc
      _ ≤ |p.evaluate (Fin.tail x) - p.evaluate (Fin.tail y)| +
          (|x 0 * (q.evaluate (Fin.tail x) - q.evaluate (Fin.tail y))| +
            |(x 0 - y 0) * q.evaluate (Fin.tail y)|) :=
        (abs_add_le ..).trans (add_le_add (le_refl _) (abs_add_le ..))
      _ ≤ p.bounds.2 * δ + (q.bounds.2 * δ + q.bounds.1 * δ) :=
        add_le_add hp' (add_le_add hfirst hsecond)
      _ = _ := by ring

end RealAnalysis

end Poly
end NashBounds
