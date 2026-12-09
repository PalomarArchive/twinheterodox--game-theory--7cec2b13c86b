module

public import NashBounds.GamePersistence
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-! The zeros of the clipped payoff map are Nash equilibria. A smooth
clip keeps the three affine pieces in neighborhoods of regular zeros. -/

namespace NashBounds

open Filter Set
open scoped Topology

def clip (z : ℝ) : ℝ := max 0 (min z 1)

theorem clip_mem (z : ℝ) : clip z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clip_eq_of_mem {z : ℝ} (h : z ∈ Icc (0 : ℝ) 1) : clip z = z := by
  simp [clip, min_eq_left h.2, max_eq_right h.1]

theorem clip_zero_iff (z : ℝ) : clip z = 0 ↔ z ≤ 0 := by
  by_cases h : z ≤ 0
  · simp [clip, h, min_eq_left (h.trans zero_le_one)]
  · have hz : 0 < clip z := lt_of_lt_of_le (lt_min (lt_of_not_ge h) zero_lt_one) (le_max_right _ _)
    simp [h, hz.ne']

theorem clip_one_iff (z : ℝ) : clip z = 1 ↔ 1 ≤ z := by
  by_cases h : 1 ≤ z
  · simp [clip, h]
  · have hz : clip z < 1 := max_lt zero_lt_one (min_lt_of_left_lt (lt_of_not_ge h))
    simp [h, hz.ne]

theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Smooth the two corners of the clipping function inside intervals
of radius ε, leaving the three affine pieces elsewhere. -/
noncomputable def smoothClip (ε z : ℝ) : ℝ :=
  let a := Real.smoothTransition ((z + ε) / (2 * ε))
  let b := Real.smoothTransition ((z - 1 + ε) / (2 * ε))
  (1-b)*a*z+b

theorem smoothClip_contDiff (ε : ℝ) : ContDiff ℝ 2 (smoothClip ε) := by
  unfold smoothClip
  have ha := Real.smoothTransition.contDiff (n := 2).comp
    ((contDiff_id.add contDiff_const).div_const (2*ε) :
      ContDiff ℝ 2 (fun z : ℝ => (z+ε)/(2*ε)))
  have hb := Real.smoothTransition.contDiff (n := 2).comp
    (((contDiff_id.sub contDiff_const).add contDiff_const).div_const (2*ε) :
      ContDiff ℝ 2 (fun z : ℝ => (z-1+ε)/(2*ε)))
  exact (((contDiff_const.sub hb).mul ha).mul contDiff_id).add hb

theorem smoothClip_zero {ε z : ℝ} (hε : 0 < ε) (hz : z ≤ -ε) :
    smoothClip ε z = 0 := by
  have hd : 0 < 2*ε := by positivity
  have ha : (z+ε)/(2*ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  have hb : (z-1+ε)/(2*ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  simp [smoothClip, Real.smoothTransition.zero_of_nonpos ha,
    Real.smoothTransition.zero_of_nonpos hb]

theorem smoothClip_id {ε z : ℝ} (hε : 0 < ε) (hl : ε ≤ z) (hr : z ≤ 1-ε) :
    smoothClip ε z = z := by
  have hd : 0 < 2*ε := by positivity
  have ha : 1 ≤ (z+ε)/(2*ε) := (le_div_iff₀ hd).2 (by linarith)
  have hb : (z-1+ε)/(2*ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  simp [smoothClip, Real.smoothTransition.one_of_one_le ha,
    Real.smoothTransition.zero_of_nonpos hb]

theorem smoothClip_one {ε z : ℝ} (hε : 0 < ε) (hz : 1+ε ≤ z) :
    smoothClip ε z = 1 := by
  have hd : 0 < 2*ε := by positivity
  have hb : 1 ≤ (z-1+ε)/(2*ε) := (le_div_iff₀ hd).2 (by linarith)
  simp [smoothClip, Real.smoothTransition.one_of_one_le hb]

theorem smoothClip_error {ε : ℝ} (hε : 0 < ε) (he : ε < 1/2) (z : ℝ) :
    |smoothClip ε z - clip z| ≤ ε := by
  have hd : 0 < 2*ε := by positivity
  by_cases hl : z ≤ -ε
  · rw [smoothClip_zero hε hl, (clip_zero_iff _).2 (by linarith), sub_self, abs_zero]
    exact hε.le
  by_cases ha : z < ε
  · let a := Real.smoothTransition ((z+ε)/(2*ε))
    have ha₀ : 0 ≤ a := Real.smoothTransition.nonneg _
    have ha₁ : a ≤ 1 := Real.smoothTransition.le_one _
    have hb : (z-1+ε)/(2*ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    have hz : z ≤ 1 := by linarith
    have hS : smoothClip ε z = a*z := by
      simp [smoothClip, a, Real.smoothTransition.zero_of_nonpos hb]
    rw [hS, clip, min_eq_left hz, abs_le]
    by_cases h0 : z ≤ 0
    · rw [max_eq_left h0]
      constructor <;> nlinarith [mul_nonneg ha₀ (neg_nonneg.mpr h0),
        mul_nonneg (sub_nonneg.mpr ha₁) (neg_nonneg.mpr h0)]
    · have h0' : 0 ≤ z := le_of_not_ge h0
      rw [max_eq_right h0']
      constructor <;> nlinarith [mul_nonneg ha₀ h0', mul_nonneg (sub_nonneg.mpr ha₁) h0']
  by_cases hb : z ≤ 1-ε
  · have hm : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [smoothClip_id hε (le_of_not_gt ha) hb, clip_eq_of_mem hm, sub_self, abs_zero]
    exact hε.le
  by_cases hh : 1+ε ≤ z
  · rw [smoothClip_one hε hh, (clip_one_iff _).2 (by linarith), sub_self, abs_zero]
    exact hε.le
  let b := Real.smoothTransition ((z-1+ε)/(2*ε))
  have hb₀ : 0 ≤ b := Real.smoothTransition.nonneg _
  have hb₁ : b ≤ 1 := Real.smoothTransition.le_one _
  have hop : 1 ≤ (z+ε)/(2*ε) := (le_div_iff₀ hd).2 (by linarith)
  have hS : smoothClip ε z = (1-b)*z+b := by
    simp [smoothClip, b, Real.smoothTransition.one_of_one_le hop]
  rw [hS, clip, max_eq_right (le_min (by linarith) zero_le_one), abs_le]
  by_cases hz : z ≤ 1
  · rw [min_eq_left hz]
    constructor <;> nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr hz),
      mul_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr hz)]
  · have hz' : 1 ≤ z := le_of_not_ge hz
    rw [min_eq_right hz']
    constructor <;> nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr hz'),
      mul_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr hz')]

namespace RealGame

noncomputable def displacement (g : RealGame n) (c : ℝ → ℝ) (p : Profile n) : Profile n :=
  fun i => p i - c (p i + g.delta i p)

theorem displacement_continuous (g : RealGame n) {c : ℝ → ℝ} (hc : Continuous c) :
    Continuous (g.displacement c) := by
  exact continuous_pi fun i => (continuous_apply i).sub
    (hc.comp ((continuous_apply i).add ((delta_contDiff i).continuous.comp
      (continuous_const.prodMk continuous_id))))

theorem displacement_contDiff_two (g : RealGame n) (ε : ℝ) :
    ContDiff ℝ 2 (g.displacement (smoothClip ε)) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ (fun _ => ℝ) i).sub ((smoothClip_contDiff ε).comp
    ((contDiff_apply ℝ (fun _ => ℝ) i).add ((delta_contDiff_order i 2).comp
      (contDiff_const.prodMk contDiff_id))))

theorem displacement_error (g : RealGame n) {ε : ℝ} (hε : 0 < ε) (he : ε < 1/2)
    (p : Profile n) : dist (g.displacement (smoothClip ε) p) (g.displacement clip p) ≤ ε := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε.le]
  intro i
  change |(p i - smoothClip ε (p i + g.delta i p)) - (p i - clip (p i + g.delta i p))| ≤ ε
  rw [show (p i - smoothClip ε (p i + g.delta i p)) -
    (p i - clip (p i + g.delta i p)) = -(smoothClip ε (p i + g.delta i p) -
      clip (p i + g.delta i p)) by ring, abs_neg]
  exact smoothClip_error hε he _

theorem nash_iff_displacement_zero (g : RealGame n) (p : Profile n) :
    g.NashEquilibrium p ↔ g.displacement clip p = 0 := by
  constructor
  · rintro ⟨s, h⟩
    funext i
    change p i - clip (p i + g.delta i p) = 0
    have hi := h i
    cases hs : s i with
    | none =>
      rw [hs] at hi
      simp only [hi.2.2, add_zero, clip_eq_of_mem ⟨hi.1.le, hi.2.1.le⟩, sub_self]
    | some a =>
      rw [hs] at hi
      cases a
      · rw [hi.1, zero_add, (clip_zero_iff _).2 hi.2, sub_self]
      · rw [hi.1, (clip_one_iff _).2 (le_add_of_nonneg_right hi.2), sub_self]
  · intro h
    let s : Face n := fun i => if p i = 0 then some false else if p i = 1 then some true else none
    refine ⟨s, fun i => ?_⟩
    have hi : p i = clip (p i + g.delta i p) := sub_eq_zero.mp (congrFun h i)
    have hp : p i ∈ Icc (0 : ℝ) 1 := hi.symm ▸ clip_mem _
    by_cases h0 : p i = 0
    · have hc := (clip_zero_iff (p i + g.delta i p)).mp (hi.symm.trans h0)
      simpa [s, h0] using hc
    · by_cases h1 : p i = 1
      · have hc := (clip_one_iff (p i + g.delta i p)).mp (hi.symm.trans h1)
        simpa [s, h0, h1] using hc
      · have hl : 0 < p i := lt_of_le_of_ne hp.1 (Ne.symm h0)
        have hu : p i < 1 := lt_of_le_of_ne hp.2 h1
        have hc : p i + g.delta i p ∈ Icc (0 : ℝ) 1 := by
          constructor
          · by_contra! hneg
            exact h0 (hi.trans ((clip_zero_iff _).mpr hneg.le))
          · by_contra! hbig
            exact h1 (hi.trans ((clip_one_iff _).mpr hbig.le))
        rw [clip_eq_of_mem hc] at hi
        have hd : g.delta i p = 0 := by linarith
        simpa [s, h0, h1] using And.intro hl (And.intro hu hd)

noncomputable def indexSystem (g : RealGame n) (s : Face n) (p : Profile n) : Profile n :=
  fun i => match s i with
    | none => -g.delta i p
    | some a => p i - action a

private theorem continuous_adjusted (g : RealGame n) (i : Fin n) :
    Continuous (fun p : Profile n => p i + g.delta i p) :=
  (continuous_apply i).add ((delta_contDiff i).continuous.comp
    (continuous_const.prodMk continuous_id))

theorem indexSystem_eq_eventually {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.RegularOn s p) :
    g.displacement clip =ᶠ[𝓝 p] g.indexSystem s := by
  have hlocal (i : Fin n) : ∀ᶠ q in 𝓝 p, g.displacement clip q i = g.indexSystem s q i := by
    have hi := h.1 i
    have hc := (continuous_adjusted g i).continuousAt (x := p)
    cases hs : s i with
    | none =>
      rw [hs] at hi
      have hn : (fun q : Profile n => q i + g.delta i q) ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 p :=
        hc (Ioo_mem_nhds (by simpa [hi.2.2] using hi.1) (by simpa [hi.2.2] using hi.2.1))
      filter_upwards [hn] with q hq
      change q i + g.delta i q ∈ Ioo (0 : ℝ) 1 at hq
      simp [displacement, indexSystem, hs, clip_eq_of_mem ⟨hq.1.le, hq.2.le⟩]
    | some a =>
      rw [hs] at hi
      cases a
      · have hn : (fun q : Profile n => q i + g.delta i q) ⁻¹' Iio (0 : ℝ) ∈ 𝓝 p :=
          hc (Iio_mem_nhds (by simpa [hi.1] using hi.2))
        filter_upwards [hn] with q hq
        change q i + g.delta i q < 0 at hq
        simp [displacement, indexSystem, hs, action, (clip_zero_iff _).2 hq.le]
      · have hn : (fun q : Profile n => q i + g.delta i q) ⁻¹' Ioi (1 : ℝ) ∈ 𝓝 p :=
          hc (Ioi_mem_nhds (by simpa [hi.1] using hi.2))
        filter_upwards [hn] with q hq
        change 1 < q i + g.delta i q at hq
        simp [displacement, indexSystem, hs, action, (clip_one_iff _).2 hq.le]
  filter_upwards [eventually_all.mpr hlocal] with q hq
  exact funext hq

/-- Positive smoothing radii tending to zero eventually preserve the
affine branches at each regular equilibrium and on a neighborhood. -/
theorem smooth_indexSystem_eventually {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.RegularOn s p) :
    ∀ᶠ w in 𝓝 p ×ˢ 𝓝[>] (0 : ℝ),
      g.displacement (smoothClip w.2) w.1 = g.indexSystem s w.1 := by
  have hsmall (d : ℝ) (hd : 0 < d) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < d := by
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    exact hpos.and (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hd))
  have hlocal (i : Fin n) : ∀ᶠ w in 𝓝 p ×ˢ 𝓝[>] (0 : ℝ),
      g.displacement (smoothClip w.2) w.1 i = g.indexSystem s w.1 i := by
    let z (q : Profile n) := q i + g.delta i q
    have hc : ContinuousAt z p := (continuous_adjusted g i).continuousAt
    have hi := h.1 i
    cases hs : s i with
    | none =>
      rw [hs] at hi
      have hz : z p = p i := by simp [z, hi.2.2]
      let d := min (z p) (1-z p) / 2
      have hd : 0 < d := half_pos (lt_min (by linarith [hi.1]) (by linarith [hi.2.1]))
      have hl : d < z p := lt_of_lt_of_le (half_lt_self (lt_min (by linarith [hi.1])
        (by linarith [hi.2.1]))) (min_le_left _ _)
      have hmin : min (z p) (1-z p) ≤ 1-z p := min_le_right _ _
      have hr : z p < 1-d := by dsimp [d] at hd ⊢; linarith
      have hn : ∀ᶠ q in 𝓝 p, z q ∈ Ioo d (1-d) := hc (Ioo_mem_nhds hl hr)
      filter_upwards [(hsmall d hd).prod_inr (𝓝 p), hn.prod_inl (𝓝[>] (0 : ℝ))] with w hε hq
      have hf := smoothClip_id hε.1 (show w.2 ≤ z w.1 by linarith [hε.2, hq.1])
        (show z w.1 ≤ 1-w.2 by linarith [hε.2, hq.2])
      change w.1 i - smoothClip w.2 (z w.1) = _
      simp [indexSystem, hs, hf, z]
    | some a =>
      rw [hs] at hi
      cases a
      · let d := -(z p) / 2
        have hz : z p < 0 := by simpa [z, hi.1] using hi.2
        have hd : 0 < d := by dsimp [d]; linarith
        have hp' : z p < -d := by dsimp [d]; linarith
        have hn : ∀ᶠ q in 𝓝 p, z q < -d := hc (Iio_mem_nhds hp')
        filter_upwards [(hsmall d hd).prod_inr (𝓝 p), hn.prod_inl (𝓝[>] (0 : ℝ))] with w hε hq
        have hf := smoothClip_zero hε.1 (show z w.1 ≤ -w.2 by linarith [hε.2])
        change w.1 i - smoothClip w.2 (z w.1) = _
        simp [indexSystem, hs, hf, action]
      · let d := (z p-1) / 2
        have hz : 1 < z p := by simpa [z, hi.1] using hi.2
        have hd : 0 < d := by dsimp [d]; linarith
        have hp' : 1+d < z p := by dsimp [d]; linarith
        have hn : ∀ᶠ q in 𝓝 p, 1+d < z q := hc (Ioi_mem_nhds hp')
        filter_upwards [(hsmall d hd).prod_inr (𝓝 p), hn.prod_inl (𝓝[>] (0 : ℝ))] with w hε hq
        have hf := smoothClip_one hε.1 (show 1+w.2 ≤ z w.1 by linarith [hε.2])
        change w.1 i - smoothClip w.2 (z w.1) = _
        simp [indexSystem, hs, hf, action]
  filter_upwards [eventually_all.mpr hlocal] with w hq
  exact funext hq

end RealGame
end NashBounds
