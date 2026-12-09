module

public import NashBounds.TwoMixers

@[expose] public section

/-! In a three-player game, two distinct regular interior roots
have opposite indices. Compare each bilinear row at the two roots
by changing its two opponent coordinates one at a time. -/

namespace NashBounds.RealGame

open Function

private def next (i : Fin 3) : Fin 3 := i + 1
private def prev (i : Fin 3) : Fin 3 := i + 2

private noncomputable def corner (g : RealGame 3) (i : Fin 3) (a b : Bool) : ℝ :=
  g.delta i (bitPoint (fun j => (j == next i && a) || (j == prev i && b)))

private noncomputable def c₀ (g : RealGame 3) (i : Fin 3) : ℝ := corner g i false false
private noncomputable def c₁ (g : RealGame 3) (i : Fin 3) : ℝ :=
  corner g i true false - corner g i false false
private noncomputable def c₂ (g : RealGame 3) (i : Fin 3) : ℝ :=
  corner g i false true - corner g i false false
private noncomputable def c₁₂ (g : RealGame 3) (i : Fin 3) : ℝ :=
  corner g i true true - corner g i true false - corner g i false true + corner g i false false

private theorem sameCorner (g : RealGame 3) (x : Profile 3) (i : Fin 3) (a b : Bool) :
    g.delta i (update (update x (next i) (action a)) (prev i) (action b)) = corner g i a b := by
  rw [← g.delta_update_self i (update (update x (next i) (action a)) (prev i) (action b)) 0]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> rfl

private theorem delta_three (g : RealGame 3) (x : Profile 3) (i : Fin 3) :
    g.delta i x = c₀ g i + x (next i)*c₁ g i + x (prev i)*c₂ g i +
      (x (next i)*x (prev i))*c₁₂ g i := by
  have he := g.delta_separatelyAffine i x (next i)
  have hrow (a : Bool) : g.delta i (update x (next i) (action a)) =
      (1-x (prev i))*corner g i a false + x (prev i)*corner g i a true := by
    rw [g.delta_separatelyAffine i (update x (next i) (action a)) (prev i)]
    have hne : ∀ j : Fin 3, prev j ≠ next j := by decide
    rw [update_of_ne (hne i)]
    exact congrArg₂ (· + ·)
      (congrArg ((1-x (prev i)) * ·) (sameCorner g x i a false))
      (congrArg (x (prev i) * ·) (sameCorner g x i a true))
  have ha : g.delta i (update x (next i) 0) =
      (1-x (prev i))*corner g i false false + x (prev i)*corner g i false true :=
    hrow false
  have hb : g.delta i (update x (next i) 1) =
      (1-x (prev i))*corner g i true false + x (prev i)*corner g i true true :=
    hrow true
  rw [he, ha, hb]
  simp only [c₀, c₁, c₂, c₁₂]
  ring

private noncomputable def forward (g : RealGame 3) (x : Profile 3) (i : Fin 3) : ℝ :=
  c₁ g i + c₁₂ g i*x (prev i)

private noncomputable def backward (g : RealGame 3) (x : Profile 3) (i : Fin 3) : ℝ :=
  c₂ g i + c₁₂ g i*x (next i)

private noncomputable def detThree (g : RealGame 3) (x : Profile 3) : ℝ :=
  forward g x 0 * forward g x 1 * forward g x 2 +
    backward g x 0 * backward g x 1 * backward g x 2

private theorem delta_three_deriv (g : RealGame 3) (x : Profile 3) (i : Fin 3) :
    HasFDerivAt (g.delta i)
      (forward g x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (next i) +
        backward g x i • ContinuousLinearMap.proj (prev i)) x := by
  let P : Profile 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (next i)
  let Q : Profile 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (prev i)
  have hP : HasFDerivAt P P x := P.hasFDerivAt
  have hQ : HasFDerivAt Q Q x := Q.hasFDerivAt
  have h := (((hP.mul_const (c₁ g i)).const_add (c₀ g i)).add
    (hQ.mul_const (c₂ g i))).add ((hP.mul hQ).mul_const (c₁₂ g i))
  have hf : g.delta i = fun y => c₀ g i + P y*c₁ g i + Q y*c₂ g i + (P y*Q y)*c₁₂ g i :=
    funext fun y => delta_three g y i
  rw [hf]
  refine h.congr_fderiv ?_
  ext u
  simp only [forward, backward, add_apply, smul_apply,
    smul_eq_mul, P, Q, ContinuousLinearMap.proj_apply]
  ring

private theorem indexSystem_det_three (g : RealGame 3) (x : Profile 3) :
    Degree.jacobian (g.indexSystem (Face.full 3)) x = -detThree g x := by
  let D : Profile 3 →L[ℝ] Profile 3 := ContinuousLinearMap.pi fun i : Fin 3 =>
    -(forward g x i • ContinuousLinearMap.proj (next i) +
      backward g x i • ContinuousLinearMap.proj (prev i))
  have hD : HasFDerivAt (g.indexSystem (Face.full 3)) D x := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact (delta_three_deriv g x i).neg
  rw [Degree.jacobian, hD.fderiv, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  have hentry (i j : Fin 3) : LinearMap.toMatrix' D.toLinearMap i j =
      -(forward g x i * (if next i = j then 1 else 0) +
        backward g x i * (if prev i = j then 1 else 0)) := by
    rw [LinearMap.toMatrix'_apply]
    simp [D, Pi.single_apply]
  simp only [hentry, detThree]
  norm_num [show next 0 = 1 by decide, show next 1 = 2 by decide, show next 2 = 0 by decide,
    show prev 0 = 2 by decide, show prev 1 = 0 by decide, show prev 2 = 1 by decide, Fin.ext_iff]
  ring

private theorem compare_rows (g : RealGame 3) {x y : Profile 3}
    (hx : g.NashOn (Face.full 3) x) (hy : g.NashOn (Face.full 3) y) (i : Fin 3) :
    forward g y i * (y (next i)-x (next i)) = -(backward g x i * (y (prev i)-x (prev i))) ∧
    backward g y i * (y (prev i)-x (prev i)) = -(forward g x i * (y (next i)-x (next i))) := by
  have h₀ : g.delta i x = 0 := (hx i).2.2
  have h₁ : g.delta i y = 0 := (hy i).2.2
  rw [delta_three] at h₀ h₁
  constructor <;> dsimp [forward, backward] <;> linear_combination h₁ - h₀

private theorem compare_det (g : RealGame 3) {x y : Profile 3}
    (hx : g.NashOn (Face.full 3) x) (hy : g.NashOn (Face.full 3) y)
    (hneq : ∀ i, y i ≠ x i) : detThree g y = -detThree g x := by
  let d : Fin 3 → ℝ := y-x
  have h (i : Fin 3) := compare_rows g hx hy i
  have h₁ := congrArg₂ (· * ·) (congrArg₂ (· * ·) (h 0).1 (h 1).1) (h 2).1
  have h₂ := congrArg₂ (· * ·) (congrArg₂ (· * ·) (h 0).2 (h 1).2) (h 2).2
  have he : (detThree g y + detThree g x) * (d 0*d 1*d 2) = 0 := by
    change (detThree g y + detThree g x) * ((y 0-x 0)*(y 1-x 1)*(y 2-x 2)) = 0
    dsimp only [detThree]
    change (forward g y 0 * (y 1-x 1) * (forward g y 1 * (y 2-x 2))) *
      (forward g y 2 * (y 0-x 0)) =
      (-(backward g x 0 * (y 2-x 2)) * -(backward g x 1 * (y 0-x 0))) *
        -(backward g x 2 * (y 1-x 1)) at h₁
    change (backward g y 0 * (y 2-x 2) * (backward g y 1 * (y 0-x 0))) *
      (backward g y 2 * (y 1-x 1)) =
      (-(forward g x 0 * (y 1-x 1)) * -(forward g x 1 * (y 2-x 2))) *
        -(forward g x 2 * (y 0-x 0)) at h₂
    linear_combination h₁ + h₂
  have hn (i : Fin 3) : d i ≠ 0 := sub_ne_zero.mpr (hneq i)
  exact eq_neg_of_add_eq_zero_left (mul_eq_zero.mp he |>.resolve_right
    (mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (hn 2)))

private theorem detThree_eq_zero_of_shared (g : RealGame 3) {x y : Profile 3}
    (hx : g.NashOn (Face.full 3) x) (hy : g.NashOn (Face.full 3) y)
    (hxy : x ≠ y) (hshared : ∃ i, y i = x i) : detThree g x = 0 := by
  have hz₁ (i : Fin 3) (ha : y (next i) ≠ x (next i)) (hb : y (prev i) = x (prev i)) :
      forward g x i = 0 := by
    have he := (compare_rows g hx hy i).2
    rwa [hb, sub_self, mul_zero, zero_eq_neg, mul_eq_zero,
      or_iff_left (sub_ne_zero.mpr ha)] at he
  have hz₂ (i : Fin 3) (ha : y (prev i) ≠ x (prev i)) (hb : y (next i) = x (next i)) :
      backward g x i = 0 := by
    have he := (compare_rows g hx hy i).1
    rwa [hb, sub_self, mul_zero, zero_eq_neg, mul_eq_zero,
      or_iff_left (sub_ne_zero.mpr ha)] at he
  have hsome : y 0 ≠ x 0 ∨ y 1 ≠ x 1 ∨ y 2 ≠ x 2 := by
    by_contra! h
    apply hxy
    funext i
    fin_cases i
    · exact h.1.symm
    · exact h.2.1.symm
    · exact h.2.2.symm
  have hnotall : y 0 = x 0 ∨ y 1 = x 1 ∨ y 2 = x 2 := by
    obtain ⟨i,hi⟩ := hshared
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  by_cases h₀ : y 0 = x 0 <;> by_cases h₁ : y 1 = x 1 <;> by_cases h₂ : y 2 = x 2
  · simp [h₀,h₁,h₂] at hsome
  · simp [detThree, hz₁ 1 h₂ h₀, hz₂ 0 h₂ h₁]
  · simp [detThree, hz₁ 0 h₁ h₂, hz₂ 2 h₁ h₀]
  · simp [detThree, hz₁ 1 h₂ h₀, hz₂ 2 h₁ h₀]
  · simp [detThree, hz₁ 2 h₀ h₁, hz₂ 1 h₀ h₂]
  · simp [detThree, hz₁ 2 h₀ h₁, hz₂ 0 h₂ h₁]
  · simp [detThree, hz₁ 0 h₁ h₂, hz₂ 1 h₀ h₂]
  · simp [h₀,h₁,h₂] at hnotall

theorem mixed_three_opposite {g : RealGame 3} (hg : g.FullyRegular) {x y : Profile 3}
    (hx : g.NashOn (Face.full 3) x) (hy : g.NashOn (Face.full 3) y) (hn : x ≠ y) :
    g.equilibriumIndex y = -g.equilibriumIndex x := by
  have hDx := equilibriumJacobian_ne_zero hg ⟨Face.full 3,hx⟩
  have he (p : Profile 3) (hp : g.NashOn (Face.full 3) p) :
      Degree.jacobian (g.displacement clip) p = -detThree g p := by
    unfold Degree.jacobian
    rw [(indexSystem_eq_eventually (hg.regularOn hp)).fderiv_eq]
    exact indexSystem_det_three g p
  rw [he x hx, neg_ne_zero] at hDx
  have hne (i : Fin 3) : y i ≠ x i :=
    fun hi => hDx (detThree_eq_zero_of_shared g hx hy hn ⟨i,hi⟩)
  have hj := compare_det g hx hy hne
  unfold equilibriumIndex Degree.orientation
  rw [he x hx, he y hy, hj, neg_neg]
  rcases lt_or_gt_of_ne hDx with h | h
  · simp [h, h.le]
  · simp [h, h.not_gt]

theorem mixed_three_card_le_two {g : RealGame 3} (hg : g.FullyRegular) :
    Nat.card {x // g.NashOn (Face.full 3) x} ≤ 2 := by
  let f : {x // g.NashOn (Face.full 3) x} → Bool :=
    fun x => decide (g.equilibriumIndex x.val = 1)
  have hinj : Function.Injective f := by
    intro x y h
    by_contra hxy
    have hne : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
    have hi := mixed_three_opposite hg x.property y.property hne
    have hx := Degree.orientation_eq_one_or_neg_one (Degree.jacobian (g.displacement clip) x.val)
    change g.equilibriumIndex x.val = 1 ∨ g.equilibriumIndex x.val = -1 at hx
    rcases hx with hx | hx <;> rw [hx] at hi <;> simp [f, hx, hi] at h
  simpa using Nat.card_le_card_of_injective f hinj

#print axioms mixed_three_opposite
#print axioms mixed_three_card_le_two

end NashBounds.RealGame
