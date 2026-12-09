module

public import NashBounds.GameModel

@[expose] public section

/-! Coordinate restrictions to a face. The projection extracts the
mixing coordinates and the lift restores the fixed actions. -/

namespace NashBounds

namespace Poly

theorem interpolate_add_constant (a : (Fin n → Bool) → ℝ) (c : ℝ) (p : Profile n) :
    (tabulate (fun v => a v + c)).interpolate p = (tabulate a).interpolate p + c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tabulate, interpolate, ih]
    ring

end Poly

namespace RealGame

def shift (g : RealGame n) (c : Profile n) : RealGame n :=
  fun i v => g i v + c i

@[simp] theorem delta_shift (g : RealGame n) (c : Profile n) (i : Fin n) (p : Profile n) :
    (g.shift c).delta i p = g.delta i p + c i :=
  Poly.interpolate_add_constant _ _ _

@[simp] theorem shift_zero (g : RealGame n) : g.shift 0 = g := by
  funext i v
  simp [shift]

theorem continuous_shift (g : RealGame n) : Continuous g.shift := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro v
  exact continuous_const.add (continuous_apply i)

end RealGame

namespace Face

abbrev Mixer (s : Face n) := {i : Fin n // s i = none}
abbrev FreeProfile (s : Face n) := Mixer s → ℝ

noncomputable def project (s : Face n) : Profile n →L[ℝ] FreeProfile s :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.val

@[simp] theorem project_apply (s : Face n) (x : Profile n) (i : Mixer s) :
    s.project x i = x i.val := rfl

noncomputable def lift (s : Face n) (x : FreeProfile s) : Profile n := fun i =>
  if h : s i = none then x ⟨i,h⟩ else (s i).elim 0 action

theorem lift_contDiff (s : Face n) : ContDiff ℝ 1 s.lift := by
  apply contDiff_pi.mpr
  intro i
  by_cases hs : s i = none
  · simpa [lift, hs] using (contDiff_apply ℝ (fun _ => ℝ) (n := 1) (⟨i,hs⟩ : Mixer s))
  · simp [lift, hs, contDiff_const]

@[simp] theorem lift_project (s : Face n) (p : Profile n) :
    s.lift (s.project p) = RealGame.pin s p := by
  ext i
  cases hs : s i <;> simp [lift, hs, RealGame.pin]

noncomputable def reduced (s : Face n) (g : RealGame n) (x : FreeProfile s) : FreeProfile s :=
  fun i => g.delta i.val (s.lift x)

theorem reduced_contDiff (s : Face n) (g : RealGame n) : ContDiff ℝ 1 (s.reduced g) := by
  apply contDiff_pi.mpr
  intro i
  exact (RealGame.delta_contDiff i.val).comp (contDiff_const.prodMk (s.lift_contDiff))

theorem project_equations (s : Face n) (g : RealGame n) :
    s.project ∘ g.equations s = s.reduced g ∘ s.project := by
  funext p i
  simp [reduced, RealGame.equations, i.property]

@[simp] theorem fderiv_reduced_shift (s : Face n) (g : RealGame n)
    (x : FreeProfile s) (c : Profile n) :
    fderiv ℝ (s.reduced (g.shift c)) x = fderiv ℝ (s.reduced g) x := by
  have he : s.reduced (g.shift c) = fun y => s.reduced g y + s.project c := by
    funext y i
    simp [reduced]
  rw [he]
  exact (((s.reduced_contDiff g).differentiable (by norm_num) x).hasFDerivAt.add_const
    (s.project c)).fderiv

theorem augmented_injective (s : Face n) (g : RealGame n) (x : Profile n)
    (hi : Function.Injective (fderiv ℝ (s.reduced g) (s.project x))) :
    Function.Injective (fderiv ℝ (g.equations s) x) := by
  have hdiff : Differentiable ℝ (g.equations s) :=
    ((RealGame.equations_contDiff s).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hD := (hdiff x).hasFDerivAt
  have hred := ((s.reduced_contDiff g).differentiable (by norm_num) (s.project x)).hasFDerivAt
  have hcomm := (s.project.hasFDerivAt.comp x hD).unique (by
    rw [project_equations]
    exact hred.comp x s.project.hasFDerivAt)
  intro u v huv
  funext i
  by_cases hs : s i = none
  · have he := congrArg (fun L : Profile n →L[ℝ] FreeProfile s => L u) hcomm
    have he' := congrArg (fun L : Profile n →L[ℝ] FreeProfile s => L v) hcomm
    have ha : s.project u = s.project v := hi (he.symm.trans ((congrArg s.project huv).trans he'))
    exact congrFun ha ⟨i,hs⟩
  · cases he : s i with
    | none => exact (hs he).elim
    | some a =>
      let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
      have eqi : L ∘ g.equations s = fun p => p i - action a := by
        funext p
        simp [L, RealGame.equations, he]
      have hd := (L.hasFDerivAt.comp x hD)
      rw [eqi] at hd
      have hm := hd.unique (L.hasFDerivAt.sub_const (action a))
      have hU := congrArg (fun L : Profile n →L[ℝ] ℝ => L u) hm
      have hV := congrArg (fun L : Profile n →L[ℝ] ℝ => L v) hm
      exact hU.symm.trans ((congrArg L huv).trans hV)

end Face
end NashBounds
