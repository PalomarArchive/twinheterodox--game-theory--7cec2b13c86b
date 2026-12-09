module

public import NashBounds.Polynomial

@[expose] public section

/-! Translation between the game, its normalized box polynomials, and
the real equilibrium statement. Coordinates of a box are scaled to
the unit cube. Fixed coordinates are included with an identity row
in the augmented equation system. -/

namespace NashBounds

open Set Metric
open scoped NNReal BigOperators

abbrev Player := Fin 5
abbrev Point := Player → ℝ

def action [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

def Poly.tabulate (f : (Fin n → Bool) → R) : Poly R n :=
  match n with
  | 0 => .constant (f (Fin.elim0))
  | k+1 => .branch (Poly.tabulate fun (v : Fin k → Bool) => f (Fin.cons false v))
      (Poly.tabulate fun (v : Fin k → Bool) => f (Fin.cons true v))

noncomputable def Poly.real : Poly ℚ n → Poly ℝ n
  | .constant a => .constant (a : ℝ)
  | .branch p q => .branch p.real q.real

structure Game where
  differences : Fin 5 → Array Int

def Game.corner (g : Game) (i : Player) : Poly ℚ 5 :=
  Poly.tabulate fun v =>
    let k := (List.finRange 5).foldl (fun a j =>
      if i = j then a else 2 * a + (action (v j) : Nat)) 0
    ((g.differences i)[k]?.getD 0 : ℚ)

noncomputable def Game.delta (g : Game) (i : Player) (x : Point) : ℝ :=
  (g.corner i).real.interpolate x

abbrev Support := Player → Option Bool

def fixCoordinates (s : Support) (x : Point) : Point :=
  fun i => (s i).elim (x i) action

noncomputable def Game.faceSystem (g : Game) (s : Support) (p : Point) : Point :=
  fun i => match s i with
    | none => g.delta i (fixCoordinates s p)
    | some b => p i - action b

/-- Strict signs at pure actions, vanishing payoff differences at
mixing actions, and a nonsingular Jacobian on the mixing coordinates.
The fixed-coordinate rows of the augmented Jacobian are identity rows. -/
def Game.RegularOn (g : Game) (s : Support) (p : Point) : Prop :=
  (∀ i, match s i with
    | none => 0 < p i ∧ p i < 1 ∧ g.delta i p = 0
    | some false => p i = 0 ∧ g.delta i p < 0
    | some true => p i = 1 ∧ 0 < g.delta i p) ∧
  Function.Injective (fderiv ℝ (g.faceSystem s) p)

def Game.RegularEquilibrium (g : Game) (p : Point) : Prop :=
  ∃ s, g.RegularOn s p

structure Box where
  support : Support
  center : Player → ℚ
  inverse : Player → Player → ℚ

def radius : ℚ := 1 / (2 ^ 48)

def Box.offset (b : Box) (i : Player) : ℚ :=
  (b.support i).elim (b.center i) action

def Box.scale (b : Box) (i : Player) : ℚ :=
  (b.support i).elim radius (fun _ => 0)

def Box.payoff (b : Box) (g : Game) (i : Player) : Poly ℚ 5 :=
  (g.corner i).center b.offset b.scale

def Box.equation (b : Box) (g : Game) (i : Player) : Poly ℚ 5 :=
  (b.support i).elim (b.payoff g i) (fun _ => Poly.coordinate i)

def Box.normalized (b : Box) (g : Game) (i : Player) : Poly ℚ 5 :=
  (List.finRange 5).foldr
    (fun j acc => ((b.equation g j).map (b.inverse i j * ·)).zip (· + ·) acc)
    (Poly.zero 5)

def Box.iteration (b : Box) (g : Game) (i : Player) : Poly ℚ 5 :=
  (Poly.coordinate i).zip (· - ·) (b.normalized g i)

def Box.signTest (b : Box) (g : Game) (i : Player) (a : Bool) : Bool :=
  let p := b.payoff g i
  let c := p.evaluate (fun _ => 0)
  let variation := (p.zip (· - ·) (Poly.constantPolynomial c 5)).bounds.1
  decide (variation < if a then c else -c)

def Box.check (b : Box) (g : Game) : Bool :=
  (List.finRange 5).all fun i =>
    let h := (b.iteration g i).bounds
    decide (h.1 < 1) && decide (h.2 ≤ 1/2) &&
    match b.support i with
    | none => decide (radius < b.center i ∧ b.center i < 1 - radius)
    | some a => b.signTest g i a

def Box.separated (a b : Box) : Bool :=
  (List.finRange 5).any fun i =>
    (a.support i != b.support i) ||
      (a.support i == none && decide (2*radius < |a.center i - b.center i|))

noncomputable def Box.chart (b : Box) (x : Point) : Point :=
  fun i => (b.offset i : ℝ) + ((b.support i).elim (radius : ℝ) (fun _ => 1)) * x i

def Box.Contains (b : Box) (p : Point) : Prop :=
  ∀ i, match b.support i with
    | some a => p i = action a
    | none => 0 < p i ∧ p i < 1 ∧ |p i - (b.center i : ℝ)| ≤ radius

namespace Poly

@[simp] theorem real_zero (n : Nat) : (Poly.zero n : Poly ℚ n).real = Poly.zero n := by
  induction n with
  | zero => simp [real, zero]
  | succ n ih => simp [real, zero, ih]

@[simp] theorem real_constPoly (c : ℚ) (n : Nat) :
    (constantPolynomial c n).real = constantPolynomial (c : ℝ) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constantPolynomial, real, ih]

@[simp] theorem real_var (i : Fin n) : (coordinate i : Poly ℚ n).real = coordinate i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coordinate, real]
    · simp [coordinate, real, ih]

@[simp] theorem real_add (p q : Poly ℚ n) :
    (p.zip (· + ·) q).real = p.real.zip (· + ·) q.real := by
  induction p with
  | constant a => cases q; simp [zip, real]
  | branch p r hp hr =>
    cases q with
    | branch q s => simp [zip, real, hp, hr]

@[simp] theorem real_sub (p q : Poly ℚ n) :
    (p.zip (· - ·) q).real = p.real.zip (· - ·) q.real := by
  induction p with
  | constant a => cases q; simp [zip, real]
  | branch p r hp hr =>
    cases q with
    | branch q s => simp [zip, real, hp, hr]

@[simp] theorem real_scale (p : Poly ℚ n) (c : ℚ) :
    (p.map (c * ·)).real = p.real.map ((c : ℝ) * ·) := by
  induction p with
  | constant a => simp [real, map, Rat.cast_mul]
  | branch p r hp hr => simp [real, map, hp, hr]

@[simp] theorem real_center (p : Poly ℚ n) (offset scale : Fin n → ℚ) :
    (p.center offset scale).real =
      p.real.center (fun i => (offset i : ℝ)) (fun i => (scale i : ℝ)) := by
  induction p with
  | constant a => rfl
  | branch p q hp hq =>
    simp only [center, real, real_add, real_sub, real_scale, hp, hq]
    rfl

@[simp] theorem real_evaluate (p : Poly ℚ n) (x : Fin n → ℚ) :
    p.real.evaluate (fun i => (x i : ℝ)) = (p.evaluate x : ℝ) := by
  induction p with
  | constant a => rfl
  | branch p q hp hq =>
    simp only [evaluate, real, Rat.cast_add, Rat.cast_mul]
    exact congrArg₂ (fun l r => l + (x 0 : ℝ) * r) (hp (Fin.tail x)) (hq (Fin.tail x))

@[simp] theorem real_bounds (p : Poly ℚ n) :
    p.real.bounds = ((p.bounds.1 : ℝ), (p.bounds.2 : ℝ)) := by
  induction p with
  | constant a => simp [real, bounds]
  | branch p q hp hq =>
    simp [bounds, real, hp, hq, Rat.cast_add]

@[simp] theorem evaluate_constPoly (c : ℝ) (x : Fin n → ℝ) :
    (constantPolynomial c n).evaluate x = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constantPolynomial, evaluate, ih]

@[simp] theorem evaluate_variable (i : Fin n) (x : Fin n → ℝ) :
    (coordinate i).evaluate x = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coordinate, evaluate]
    · simp [coordinate, evaluate, ih, Fin.tail]

theorem interpolate_differentiable (p : Poly ℝ n) :
    Differentiable ℝ (fun x => p.interpolate x) := by
  induction p with
  | constant a => exact differentiable_const a
  | @branch n p q hp hq =>
    have htail : Differentiable ℝ (Fin.tail : (Fin (n+1) → ℝ) → (Fin n → ℝ)) :=
      differentiable_pi.mpr fun i => differentiable_apply i.succ
    exact (hp.comp htail).add ((differentiable_apply 0).mul ((hq.sub hp).comp htail))

end Poly


namespace Box

theorem payoff_evaluate (b : Box) (g : Game) (i : Player) (x : Point) :
    (b.payoff g i).real.evaluate x = g.delta i (fixCoordinates b.support (b.chart x)) := by
  rw [payoff, Poly.real_center, Poly.evaluate_center]
  unfold Game.delta
  congr 1
  funext j
  cases h : b.support j <;> simp [h, chart, fixCoordinates, offset, scale, action]
  split <;> simp

theorem equation_evaluate (b : Box) (g : Game) (i : Player) (x : Point) :
    (b.equation g i).real.evaluate x = g.faceSystem b.support (b.chart x) i := by
  cases h : b.support i <;>
    simp [h, equation, payoff_evaluate, Game.faceSystem, chart, offset, action]
  split <;> simp

noncomputable def preconditioner (b : Box) : Point →L[ℝ] Point :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Player, ((b.inverse i j : ℝ)) • ContinuousLinearMap.proj j

theorem normalized_evaluate (b : Box) (g : Game) (i : Player) (x : Point) :
    (b.normalized g i).real.evaluate x =
      b.preconditioner (g.faceSystem b.support (b.chart x)) i := by
  unfold normalized
  have hfold (l : List Player) :
      (l.foldr (fun j acc => ((b.equation g j).map (b.inverse i j * ·)).zip (· + ·) acc)
        (Poly.zero 5)).real.evaluate x =
        (l.map (fun j => (b.inverse i j : ℝ) * g.faceSystem b.support (b.chart x) j)).sum := by
    induction l with
    | nil => simp
    | cons j tail ih =>
      simp [List.foldr_cons, equation_evaluate, ih]
  rw [hfold]
  simp [preconditioner, List.finRange_succ, Fin.sum_univ_succ]

theorem iteration_evaluate (b : Box) (g : Game) (x : Point) :
    (fun i => (b.iteration g i).real.evaluate x) =
      x - b.preconditioner (g.faceSystem b.support (b.chart x)) := by
  ext i
  simp [iteration, normalized_evaluate]

theorem chart_differentiable (b : Box) : Differentiable ℝ b.chart := by
  apply differentiable_pi.mpr
  intro i
  exact (differentiable_const _).add ((differentiable_const _).mul (differentiable_apply i))

theorem sign_of_check (b : Box) (g : Game) (i : Player) (a : Bool)
    (hc : b.signTest g i a = true) (x : Point) (hx : ∀ j, |x j| ≤ 1) :
    0 < if a then g.delta i (fixCoordinates b.support (b.chart x))
        else -g.delta i (fixCoordinates b.support (b.chart x)) := by
  let p := b.payoff g i
  let c := p.evaluate (fun _ => 0)
  let variation := (p.zip (· - ·) (Poly.constantPolynomial c 5))
  have hreal := Poly.evaluate_bound variation.real x hx
  rw [Poly.real_bounds] at hreal
  simp only [variation, Poly.real_sub, Poly.real_constPoly, Poly.evaluate_sub,
    Poly.evaluate_constPoly] at hreal
  change |p.real.evaluate x - (c : ℝ)| ≤ (variation.bounds.1 : ℝ) at hreal
  have hp : (variation.bounds.1 : ℝ) < (if a then (c : ℝ) else -(c : ℝ)) := by
    have hc' : variation.bounds.1 < if a then c else -c := of_decide_eq_true hc
    cases a <;> simpa using (Rat.cast_lt (K := ℝ)).mpr hc'
  have he := b.payoff_evaluate g i x
  change p.real.evaluate x = _ at he
  rw [he] at hreal
  cases a
  · change (variation.bounds.1 : ℝ) < -(c : ℝ) at hp
    change 0 < -g.delta i (fixCoordinates b.support (b.chart x))
    linarith [(abs_le.mp hreal).2]
  · change (variation.bounds.1 : ℝ) < (c : ℝ) at hp
    change 0 < g.delta i (fixCoordinates b.support (b.chart x))
    linarith [(abs_le.mp hreal).1]

theorem check_sound (b : Box) (g : Game) (hc : b.check g = true) :
    ∃ p, b.Contains p ∧ g.RegularOn b.support p := by
  let f := g.faceSystem b.support ∘ b.chart
  let H : Point → Point := fun x i => (b.iteration g i).real.evaluate x
  have htests (i : Player) := List.all_eq_true.mp hc i (List.mem_finRange i)
  have hb (i : Player) : ((b.iteration g i).bounds.1 < 1) ∧
      ((b.iteration g i).bounds.2 ≤ 1/2) := by
    have he := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (htests i)).1)
    exact ⟨of_decide_eq_true he.1, of_decide_eq_true he.2⟩
  have hcoords (x : Point) (hx : x ∈ closedBall (0 : Point) 1) : ∀ i, |x i| ≤ 1 := by
    intro i
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx)
  have hfaceDiff : Differentiable ℝ (g.faceSystem b.support) := by
    have hproj : Differentiable ℝ (fixCoordinates b.support) := by
      apply differentiable_pi.mpr
      intro i
      cases h : b.support i
      · simpa [fixCoordinates, h] using (differentiable_apply (𝕜 := ℝ) (F' := fun _ : Player => ℝ) i)
      · simp [fixCoordinates, h, differentiable_const]
    apply differentiable_pi.mpr
    intro i
    cases h : b.support i with
    | none =>
      simpa [Game.faceSystem, h, Game.delta, Function.comp_def] using
        (Poly.interpolate_differentiable (g.corner i).real).comp hproj
    | some a =>
      simpa [Game.faceSystem, h] using
        (differentiable_apply (𝕜 := ℝ) (F' := fun _ : Player => ℝ) i).sub
          (differentiable_const (action a : ℝ))
  have hdiff : Differentiable ℝ f := hfaceDiff.comp b.chart_differentiable
  have hmap (x : Point) (hx : x ∈ closedBall (0 : Point) 1) : ‖H x‖ < 1 := by
    rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
    intro i
    have hh := Poly.evaluate_bound (b.iteration g i).real x (hcoords x hx)
    rw [Poly.real_bounds] at hh
    have hlt : ((b.iteration g i).bounds.1 : ℝ) < 1 := by exact_mod_cast (hb i).1
    rw [Real.norm_eq_abs]
    exact hh.trans_lt hlt
  have hcontract : LipschitzOnWith (1/2 : ℝ≥0) H (closedBall (0 : Point) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hxy (j : Player) : |x j - y j| ≤ ‖x-y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x-y) j
    have hh := Poly.evaluate_lip (b.iteration g i).real x y
      (hcoords x hx) (hcoords y hy) ‖x-y‖ (norm_nonneg _) hxy
    rw [Poly.real_bounds] at hh
    have hl : ((b.iteration g i).bounds.2 : ℝ) ≤ 1/2 := by
      have hle := (Rat.cast_le (K := ℝ)).mpr (hb i).2
      simpa using hle
    have hLi : ‖(H x - H y) i‖ ≤ ((b.iteration g i).bounds.2 : ℝ) * ‖x-y‖ := by
      simpa [H, Real.norm_eq_abs] using hh
    exact hLi.trans (by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg (x-y)))
  obtain ⟨x, hx, hfx, hderiv⟩ :=
    root_of_contraction f H b.preconditioner (b.iteration_evaluate g) hdiff hmap
      (by norm_num : (1/2 : ℝ≥0) < 1) hcontract
  let p := b.chart x
  have hpzero : g.faceSystem b.support p = 0 := hfx
  have hpeq (i : Player) := congrFun hpzero i
  have hpure (i : Player) (a : Bool) (ha : b.support i = some a) : p i = action a := by
    have he := hpeq i
    change g.faceSystem b.support p i = 0 at he
    simpa [Game.faceSystem, ha, sub_eq_zero] using he
  have hfixed : fixCoordinates b.support p = p := by
    funext i
    cases h : b.support i with
    | none => simp [fixCoordinates, h]
    | some a => simpa [fixCoordinates, h] using (hpure i a h).symm
  have hwithin : b.Contains p := by
    intro i
    have hxi := hcoords x (mem_closedBall_zero_iff.mpr hx.le) i
    cases hs : b.support i with
    | some a => exact hpure i a hs
    | none =>
      have hcen : radius < b.center i ∧ b.center i < 1 - radius := by
        exact of_decide_eq_true (by simpa [hs] using (Bool.and_eq_true_iff.mp (htests i)).2)
      have hcen' : (radius : ℝ) < (b.center i : ℝ) ∧
          (b.center i : ℝ) < 1 - (radius : ℝ) := by exact_mod_cast hcen
      have hr : 0 ≤ (radius : ℝ) := by norm_num [radius]
      have hpi : p i = (b.center i : ℝ) + (radius : ℝ) * x i := by
        simp [p, chart, offset, hs]
      have hbound : |p i - (b.center i : ℝ)| ≤ (radius : ℝ) := by
        rw [hpi, add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
        simpa using mul_le_mul_of_nonneg_left hxi hr
      exact ⟨by linarith [(abs_le.mp hbound).1], by linarith [(abs_le.mp hbound).2], hbound⟩
  refine ⟨p, hwithin, ⟨?_, ?_⟩⟩
  · intro i
    have hw := hwithin i
    have he := hpeq i
    change g.faceSystem b.support p i = 0 at he
    cases hs : b.support i with
    | none =>
      simp only [hs] at hw ⊢
      exact ⟨hw.1, hw.2.1, by simpa [Game.faceSystem, hs, hfixed] using he⟩
    | some a =>
      have hc' := (Bool.and_eq_true_iff.mp (htests i)).2
      rw [hs] at hc'
      have hsign := b.sign_of_check g i a hc' x (hcoords x (mem_closedBall_zero_iff.mpr hx.le))
      change 0 < (if a then g.delta i (fixCoordinates b.support p)
                       else -g.delta i (fixCoordinates b.support p)) at hsign
      rw [hfixed] at hsign
      cases a <;> simp_all [action]
  · have hcD := (b.chart_differentiable x).hasFDerivAt
    have hfD := (hfaceDiff p).hasFDerivAt
    have hcomp := (hfD.comp x hcD).fderiv
    change fderiv ℝ f x =
      (fderiv ℝ (g.faceSystem b.support) p).comp (fderiv ℝ b.chart x) at hcomp
    rw [hcomp] at hderiv
    apply (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (g.faceSystem b.support) p).toLinearMap)).mpr
    intro v
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ (g.faceSystem b.support) p).comp (fderiv ℝ b.chart x)).toLinearMap)).mp
      hderiv v
    exact ⟨fderiv ℝ b.chart x u, hu⟩

theorem disjoint_of_separated {a b : Box} (h : a.separated b = true)
    {p : Point} (ha : a.Contains p) (hb : b.Contains p) : False := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp hi with hd | hd
  · have ha' := ha i
    have hb' := hb i
    cases sa : a.support i <;> cases sb : b.support i <;>
      simp [sa, sb, action] at ha' hb' hd
    · cases ‹Bool› <;> simp_all
    · cases ‹Bool› <;> simp_all
    · rename_i x y
      cases x <;> cases y <;> simp_all
  · have hs := (Bool.and_eq_true_iff.mp hd).1
    have hfar : 2*radius < |a.center i - b.center i| :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hd).2
    have hs' : a.support i = none := beq_iff_eq.mp hs
    have ha' := ha i
    have hb' := hb i
    rw [hs'] at ha'
    cases ho : b.support i with
    | some t => cases t <;> simp_all [action]
    | none =>
      rw [ho] at hb'
      have hfar' : 2*(radius : ℝ) < |(a.center i : ℝ) - (b.center i : ℝ)| := by
        exact_mod_cast hfar
      have hdiff :
          (a.center i : ℝ) - (b.center i : ℝ) =
            ((a.center i : ℝ) - p i) + (p i - (b.center i : ℝ)) := by ring
      rw [hdiff] at hfar'
      have htri := abs_add_le ((a.center i : ℝ) - p i) (p i - (b.center i : ℝ))
      rw [abs_sub_comm (a.center i : ℝ)] at htri
      linarith [ha'.2.2, hb'.2.2]

#print axioms check_sound
#print axioms disjoint_of_separated

end Box
end NashBounds
