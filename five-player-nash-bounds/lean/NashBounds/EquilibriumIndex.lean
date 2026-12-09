module

public import NashBounds.DegreeCount
public import NashBounds.IndexDerivative

@[expose] public section

/-! The index sum of a fully regular binary-action game is one.
The clipping homotopy is smoothed near its two breakpoints. For a
small radius, smoothing leaves the map unchanged near every root
and creates no additional roots in the enclosing box. -/

namespace NashBounds.RealGame

open Degree Filter Finset Metric Set
open scoped BigOperators Topology

private def boxLow (n : Nat) : Profile n := fun _ => -1
private def boxHigh (n : Nat) : Profile n := fun _ => 2
private def indexBox (n : Nat) : Set (Profile n) := Icc (boxLow n) (boxHigh n)

private theorem interior_indexBox {p : Profile n} (h : p ∈ Icc (0 : Profile n) 1) :
    p ∈ interior (indexBox n) := by
  change p ∈ interior (Icc (boxLow n) (boxHigh n))
  rw [← Set.pi_univ_Icc, interior_pi_set finite_univ]
  intro i _
  change p i ∈ interior (Icc (boxLow n i) (boxHigh n i))
  rw [interior_Icc]
  exact ⟨by have := h.1 i; change 0 ≤ p i at this; dsimp [boxLow]; linarith,
    by have := h.2 i; change p i ≤ 1 at this; dsimp [boxHigh]; linarith⟩

theorem NashOn.lift_project {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.NashOn s p) : s.lift (s.project p) = p := by
  rw [Face.lift_project]
  funext i
  have hi := h i
  cases hs : s i with
  | none => simp [pin, hs]
  | some a => cases a <;> simp [pin, hs, action] at hi ⊢ <;> exact hi.1.symm

theorem NashOn.cube {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.NashOn s p) : s.project p ∈ s.cube := by
  constructor <;> intro i
  · have hi := h i.val
    rw [i.property] at hi
    exact hi.1.le
  · have hi := h i.val
    rw [i.property] at hi
    exact hi.2.1.le

theorem NashOn.reduced_zero {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.NashOn s p) : s.reduced g (s.project p) = 0 := by
  funext i
  have hi := h i.val
  rw [i.property] at hi
  change g.delta i.val (s.lift (s.project p)) = 0
  rw [h.lift_project]
  exact hi.2.2

noncomputable def equilibriumIndex (g : RealGame n) (p : Profile n) : ℤ :=
  orientation (jacobian (g.displacement clip) p)

theorem equilibriumJacobian_eq {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.RegularOn s p) : jacobian (g.displacement clip) p =
      LinearMap.det (-(fderiv ℝ (s.reduced g) (s.project p)).toLinearMap) := by
  have he := (indexSystem_eq_eventually h).fderiv_eq (𝕜 := ℝ)
  rw [jacobian, he]
  have hj := indexSystem_jacobian g s (s.project p)
  rw [h.nash.lift_project] at hj
  exact hj

theorem equilibriumJacobian_ne_zero {g : RealGame n} (hg : g.FullyRegular)
    {p : Profile n} (hp : g.NashEquilibrium p) : jacobian (g.displacement clip) p ≠ 0 := by
  obtain ⟨s,hs⟩ := hp
  rw [equilibriumJacobian_eq (hg.regularOn hs)]
  intro hz
  have hkinj := (hg s _ hs.cube hs.reduced_zero).1
  have hk := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
  exact hk (LinearMap.ker_eq_bot.mpr (neg_injective.comp hkinj))

set_option maxHeartbeats 850000 in
private theorem exists_smoothing {g : RealGame n} (hg : g.FullyRegular) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      (∀ p ∈ indexBox n, g.displacement (smoothClip ε) p = 0 ↔ g.NashEquilibrium p) ∧
      (∀ p, g.NashEquilibrium p → g.displacement (smoothClip ε) =ᶠ[𝓝 p] g.displacement clip) := by
  classical
  let Z := {p // g.NashEquilibrium p}
  let : Finite Z := hg.finite_equilibria
  let F := g.displacement clip
  have hlocal (z : Z) : ∀ᶠ w in 𝓝 z.val ×ˢ 𝓝[>] (0 : ℝ),
      g.displacement (smoothClip w.2) w.1 = F w.1 := by
    obtain ⟨s,hs⟩ := z.property
    have hr := hg.regularOn hs
    filter_upwards [smooth_indexSystem_eventually hr,
      (indexSystem_eq_eventually hr).prod_inl (𝓝[>] (0 : ℝ))] with w hsm hclip
    exact hsm.trans hclip.symm
  choose U hU E hE heq using (fun z => mem_prod_iff.mp (hlocal z))
  let W := ⋃ z : Z, interior (U z)
  have hW : IsOpen W := isOpen_iUnion fun z => isOpen_interior
  have hzW (z : Z) : z.val ∈ interior (U z) := mem_interior_iff_mem_nhds.mpr (hU z)
  let C := indexBox n \ W
  have hC : IsCompact C := isCompact_Icc.diff hW
  have h0 : 0 ∉ F '' C := by
    rintro ⟨p,hp,hFp⟩
    let z : Z := ⟨p, (g.nash_iff_displacement_zero p).mpr hFp⟩
    exact hp.2 (mem_iUnion.mpr ⟨z,hzW z⟩)
  have hO : IsOpen (F '' C)ᶜ := (hC.image (g.displacement_continuous continuous_clip)).isClosed.isOpen_compl
  obtain ⟨r,hr,hrC⟩ := isOpen_iff.mp hO (0 : Profile n) h0
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min r (1/2) :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min hr (by norm_num)))
  obtain ⟨ε,hε,hsmall,hall⟩ := (hpos.and (hbound.and (eventually_all.mpr hE))).exists
  have hεr := (lt_min_iff.mp hsmall).1
  have hε2 := (lt_min_iff.mp hsmall).2
  have hnear (z : Z) :
      g.displacement (smoothClip ε) =ᶠ[𝓝 z.val] F := by
    filter_upwards [hU z] with p hp
    exact heq z (show (p, ε) ∈ U z ×ˢ E z from ⟨hp,hall z⟩)
  refine ⟨ε,hε,hε2,?_,fun p hp => hnear ⟨p,hp⟩⟩
  intro p hp
  constructor
  · intro hzero
    by_cases hpW : p ∈ W
    · obtain ⟨z,hzp⟩ := mem_iUnion.mp hpW
      have he := heq z (show (p, ε) ∈ U z ×ˢ E z from ⟨interior_subset hzp,hall z⟩)
      exact (g.nash_iff_displacement_zero p).mpr (he.symm.trans hzero)
    · exfalso
      have hdist := g.displacement_error hε hε2 p
      rw [hzero, dist_comm] at hdist
      have hb : F p ∈ ball 0 r := (mem_ball).mpr (hdist.trans_lt hεr)
      exact (hrC hb) ⟨p,⟨hp,hpW⟩,rfl⟩
  · intro hN
    rw [(hnear ⟨p,hN⟩).eq_of_nhds]
    exact (g.nash_iff_displacement_zero p).mp hN

private noncomputable def nashHomotopy (g : RealGame n) (ε : ℝ)
    (y : Space (n+1)) : Profile n :=
  (1-y 0) • Fin.tail y + y 0 • g.displacement (smoothClip ε) (Fin.tail y)

private theorem nashHomotopy_contDiff (g : RealGame n) (ε : ℝ) :
    ContDiff ℝ 2 (nashHomotopy g ε) := by
  have ht : ContDiff ℝ 2 (Fin.tail : Space (n+1) → Profile n) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => ℝ) i.succ
  have ht0 : ContDiff ℝ 2 (fun y : Space (n+1) => y 0) := contDiff_apply ℝ (fun _ => ℝ) 0
  exact (((contDiff_const.sub ht0).smul ht).add
    (ht0.smul ((g.displacement_contDiff_two ε).comp ht)))

@[simp] private theorem nashHomotopy_initial (g : RealGame n) (ε : ℝ) :
    timeSlice (nashHomotopy g ε) 0 = id := by
  funext x
  simp [timeSlice, nashHomotopy]

@[simp] private theorem nashHomotopy_final (g : RealGame n) (ε : ℝ) :
    timeSlice (nashHomotopy g ε) 1 = g.displacement (smoothClip ε) := by
  funext x
  simp [timeSlice, nashHomotopy]

private theorem nashHomotopy_side (g : RealGame n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1/2)
    {y : Space (n+1)} (hy : y ∈ Icc (Fin.cons 0 (boxLow n)) (Fin.cons 1 (boxHigh n)))
    (i : Fin n) (hi : y i.succ = boxLow n i ∨ y i.succ = boxHigh n i) :
    1/2 ≤ ‖nashHomotopy g ε y‖ := by
  have ht₀ : 0 ≤ y 0 := hy.1 0
  have ht₁ : y 0 ≤ 1 := hy.2 0
  let z := Fin.tail y i + g.delta i (Fin.tail y)
  have hq := abs_le.mp (smoothClip_error hε hε2 z)
  have hlo : -ε ≤ smoothClip ε z := by linarith [(clip_mem z).1, hq.1]
  have hhi : smoothClip ε z ≤ 1+ε := by linarith [(clip_mem z).2, hq.2]
  have he : nashHomotopy g ε y i = y i.succ - y 0 * smoothClip ε z := by
    change (1-y 0)*y i.succ + y 0*(y i.succ - smoothClip ε z) = _
    ring
  have hnorm := norm_le_pi_norm (nashHomotopy g ε y) i
  rw [Real.norm_eq_abs, he] at hnorm
  rcases hi with h | h
  · change y i.succ = -1 at h
    have hz' : y i.succ - y 0 * smoothClip ε z ≤ -(1/2) := by
      nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr hlo), mul_nonneg (sub_nonneg.mpr ht₁) hε.le]
    exact (by linarith [neg_le_abs (y i.succ - y 0 * smoothClip ε z)] :
      1/2 ≤ |y i.succ - y 0 * smoothClip ε z|).trans hnorm
  · change y i.succ = 2 at h
    have hz' : 1/2 ≤ y i.succ - y 0 * smoothClip ε z := by
      nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr hhi),
        mul_nonneg (sub_nonneg.mpr ht₁) (show 0 ≤ 1+ε by positivity)]
    exact hz'.trans ((le_abs_self _).trans hnorm)

theorem NashEquilibrium.mem_cube {g : RealGame n} {p : Profile n}
    (h : g.NashEquilibrium p) : p ∈ Icc (0 : Profile n) 1 := by
  have hz := (g.nash_iff_displacement_zero p).mp h
  have hi (i : Fin n) : p i = clip (p i + g.delta i p) := sub_eq_zero.mp (congrFun hz i)
  exact ⟨fun i => (hi i).symm ▸ (clip_mem _).1, fun i => (hi i).symm ▸ (clip_mem _).2⟩

set_option maxHeartbeats 650000 in
/-- The signed equilibrium count of a fully regular binary-action
game is one. -/
theorem equilibriumIndex_sum {g : RealGame n} (hg : g.FullyRegular)
    [Fintype {p // g.NashEquilibrium p}] :
    ∑ p : {p // g.NashEquilibrium p}, g.equilibriumIndex p.val = 1 := by
  classical
  obtain ⟨ε,hε,hε2,hzeros,hsmooth⟩ := exists_smoothing hg
  let H := nashHomotopy g ε
  let Z₀ := zeros (timeSlice H 0) (indexBox n)
  let Z₁ := zeros (timeSlice H 1) (indexBox n)
  have hzero (z : Z₀) : z.val = 0 := by
    have hz := z.property.2
    change timeSlice (nashHomotopy g ε) 0 z.val = 0 at hz
    simpa only [nashHomotopy_initial, id_eq] using hz
  have hcube0 : (0 : Profile n) ∈ Icc (0 : Profile n) 1 :=
    ⟨le_rfl, fun _ => zero_le_one⟩
  let : Unique Z₀ :=
    ⟨⟨⟨0, interior_subset (interior_indexBox hcube0), by simp [H]⟩⟩,
      fun z => Subtype.ext (hzero z)⟩
  let : Fintype Z₀ := Fintype.ofFinite Z₀
  let e : Z₁ ≃ {p // g.NashEquilibrium p} :=
    Equiv.subtypeEquivRight (fun p => by
      change (p ∈ indexBox n ∧ timeSlice (nashHomotopy g ε) 1 p = 0) ↔ _
      rw [nashHomotopy_final]
      exact ⟨fun h => (hzeros p h.1).mp h.2, fun h =>
        have hK := interior_subset (interior_indexBox h.mem_cube)
        ⟨hK,(hzeros p hK).mpr h⟩⟩)
  let : Fintype Z₁ := Fintype.ofEquiv _ e.symm
  have hJ₀ (p : Profile n) : jacobian (timeSlice H 0) p = 1 := by
    simp [H, jacobian]
  have hJ₁ (z : Z₁) : jacobian (timeSlice H 1) z.val =
      jacobian (g.displacement clip) (e z).val := by
    change jacobian (timeSlice (nashHomotopy g ε) 1) z.val =
      jacobian (g.displacement clip) z.val
    unfold jacobian
    rw [nashHomotopy_final, (hsmooth z.val (e z).property).fderiv_eq]
  have hreg₀ (z : Z₀) : z.val ∈ interior (indexBox n) ∧ jacobian (timeSlice H 0) z.val ≠ 0 :=
    ⟨(hzero z).symm ▸ interior_indexBox hcube0, by rw [hJ₀]; exact one_ne_zero⟩
  have hreg₁ (z : Z₁) : z.val ∈ interior (indexBox n) ∧ jacobian (timeSlice H 1) z.val ≠ 0 := by
    refine ⟨interior_indexBox (e z).property.mem_cube, ?_⟩
    rw [hJ₁]
    exact equilibriumJacobian_ne_zero hg (e z).property
  have hsum := @signedCount_homotopy n H (nashHomotopy_contDiff g ε)
    (boxLow n) (boxHigh n) (fun _ => by norm_num [boxLow, boxHigh])
    (inferInstance : Fintype Z₀) (inferInstance : Fintype Z₁) hreg₀ hreg₁
    (1/2) (by norm_num) (fun _ hy i hi => nashHomotopy_side g hε hε2 hy i hi)
  have htotal : (∑ z : Z₀, orientation (jacobian (timeSlice H 0) z.val)) = 1 := by
    simp only [hJ₀, orientation, zero_lt_one, ite_true, sum_const, card_univ, Fintype.card_unique,
      one_nsmul]
  change (∑ z : Z₁, orientation (jacobian (timeSlice H 1) z.val)) = ∑ z : Z₀, _ at hsum
  rw [htotal] at hsum
  calc
    _ = ∑ z : Z₁, g.equilibriumIndex (e z).val := (Equiv.sum_comp e _).symm
    _ = _ := by
      simp_rw [equilibriumIndex, ← hJ₁]
      exact hsum

theorem odd_equilibria {g : RealGame n} (hg : g.FullyRegular) :
    Odd (Nat.card {p // g.NashEquilibrium p}) := by
  classical
  let : Finite {p // g.NashEquilibrium p} := hg.finite_equilibria
  let : Fintype {p // g.NashEquilibrium p} := Fintype.ofFinite _
  have hsum := equilibriumIndex_sum hg
  have hd : (2 : ℤ) ∣ ∑ p : {p // g.NashEquilibrium p}, (g.equilibriumIndex p.val - 1) := by
    apply Finset.dvd_sum
    intro p _
    rcases orientation_eq_one_or_neg_one (jacobian (g.displacement clip) p.val) with h | h
    · simp [equilibriumIndex, h]
    · exact ⟨-1, by norm_num [equilibriumIndex, h]⟩
  rw [sum_sub_distrib, hsum, sum_const, card_univ, nsmul_eq_mul, mul_one] at hd
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  omega

#print axioms equilibriumJacobian_eq
#print axioms equilibriumIndex_sum
#print axioms odd_equilibria

end NashBounds.RealGame
