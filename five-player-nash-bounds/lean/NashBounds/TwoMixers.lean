module

public import NashBounds.EquilibriumIndex
public import NashBounds.FaceRestriction

@[expose] public section

/-! A two-player restricted game has at most one regular mixed
equilibrium. Its slopes and its index can be read from corner signs. -/

namespace NashBounds

namespace Face

def full (n : Nat) : Face n := fun _ => none

end Face

namespace RealGame

theorem FullyRegular.corner_nonzero {g : RealGame n} (h : g.FullyRegular)
    (v : Fin n → Bool) (i : Fin n) : g.delta i (bitPoint v) ≠ 0 := by
  let s := Face.vertex v
  have hx : (0 : s.FreeProfile) ∈ s.cube :=
    ⟨le_rfl, fun _ => zero_le_one⟩
  have hz : s.reduced g 0 = 0 := by
    funext j
    have hj := j.property
    simp [s, Face.vertex] at hj
  have hp : s.lift 0 = bitPoint v := by
    funext j
    simp [s, Face.vertex, Face.lift, bitPoint]
  exact hp ▸ (h s 0 hx hz).2 i (by simp [s, Face.vertex])

def low (g : RealGame 2) (i : Fin 2) : ℝ := g i (fun _ => false)
def high (g : RealGame 2) (i : Fin 2) : ℝ := g i (fun _ => true)
def slope (g : RealGame 2) (i : Fin 2) : ℝ := g.high i - g.low i

private theorem opponent_two {i : Fin 2} (j : Opponent i) : j.val = i.rev := by
  rcases j with ⟨j, hj⟩
  change j = i.rev
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem delta_two (g : RealGame 2) (x : Profile 2) (i : Fin 2) :
    g.delta i x = g.low i + x i.rev * g.slope i := by
  have he := g.delta_separatelyAffine i x i.rev
  have hcorner (a : Bool) :
      g.delta i (Function.update x i.rev (action a)) = g i (fun _ => a) := by
    let v : Fin 2 → Bool := fun j => j == i.rev && a
    have hpt : Function.update (Function.update x i.rev (action a)) i 0 = bitPoint v := by
      funext j
      fin_cases i <;> fin_cases j <;> cases a <;> rfl
    rw [← g.delta_update_self i (Function.update x i.rev (action a)) 0, hpt, delta_bitPoint]
    congr 1
    funext j
    simp [v, opponent_two j]
  have h0 := hcorner false
  have h1 := hcorner true
  change g.delta i (Function.update x i.rev 0) = g.low i at h0
  change g.delta i (Function.update x i.rev 1) = g.high i at h1
  rw [he,h0,h1,slope]
  ring

theorem two_endpoint_nonzero {g : RealGame 2} (h : g.FullyRegular) (i : Fin 2) :
    g.low i ≠ 0 ∧ g.high i ≠ 0 := by
  exact ⟨by simpa only [delta_bitPoint, low] using h.corner_nonzero (fun _ => false) i,
    by simpa only [delta_bitPoint, high] using h.corner_nonzero (fun _ => true) i⟩

theorem mixed_two_straddle {g : RealGame 2} {x : Profile 2}
    (hg : g.FullyRegular) (hx : g.NashOn (Face.full 2) x) (i : Fin 2) :
    g.low i * g.high i < 0 := by
  have hi := hx i
  change 0 < x i ∧ x i < 1 ∧ g.delta i x = 0 at hi
  have hj := hx i.rev
  change 0 < x i.rev ∧ x i.rev < 1 ∧ g.delta i.rev x = 0 at hj
  rw [delta_two, slope] at hi
  rcases two_endpoint_nonzero hg i with ⟨hl,hh⟩
  by_contra! hnn
  rcases mul_nonneg_iff.mp hnn with ⟨hl',hh'⟩ | ⟨hl',hh'⟩
  · have hp := mul_pos (sub_pos.mpr hj.2.1) (lt_of_le_of_ne hl' hl.symm)
    nlinarith [hi.2.2, mul_nonneg hj.1.le hh']
  · have hp := mul_neg_of_pos_of_neg (sub_pos.mpr hj.2.1) (lt_of_le_of_ne hl' hl)
    nlinarith [hi.2.2, mul_nonpos_of_nonneg_of_nonpos hj.1.le hh']

theorem mixed_two_unique {g : RealGame 2} {x y : Profile 2}
    (hg : g.FullyRegular) (hx : g.NashOn (Face.full 2) x) (hy : g.NashOn (Face.full 2) y) :
    x = y := by
  have h (i : Fin 2) : x i.rev = y i.rev := by
    have ha : g.delta i x = 0 := (hx i).2.2
    have hb : g.delta i y = 0 := (hy i).2.2
    rw [delta_two] at ha hb
    have hs : g.slope i ≠ 0 := by
      intro hs
      rw [hs, mul_zero, add_zero] at ha
      exact (two_endpoint_nonzero hg i).1 ha
    exact mul_right_cancel₀ hs (add_left_cancel (ha.trans hb.symm))
  funext j
  simpa only [Fin.rev_rev] using h j.rev

theorem index_two {g : RealGame 2} {p : Profile 2} (h : g.RegularOn (Face.full 2) p) :
    g.equilibriumIndex p = Degree.orientation (-(g.slope 0 * g.slope 1)) := by
  let L : Profile 2 →L[ℝ] Profile 2 :=
    ContinuousLinearMap.pi fun i => (-g.slope i) • ContinuousLinearMap.proj i.rev
  have he : g.indexSystem (Face.full 2) = fun x => L x - fun i => g.low i := by
    funext x i
    simp [L, indexSystem, Face.full, delta_two]
    ring
  have hder : fderiv ℝ (g.indexSystem (Face.full 2)) p = L := by
    rw [he]
    exact (L.hasFDerivAt.sub_const (fun i => g.low i)).fderiv
  have hej := (indexSystem_eq_eventually h).fderiv_eq (𝕜 := ℝ)
  unfold equilibriumIndex Degree.jacobian
  rw [hej,hder, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  congr 1
  simp [LinearMap.toMatrix'_apply, L, Fin.rev]

end RealGame
end NashBounds
