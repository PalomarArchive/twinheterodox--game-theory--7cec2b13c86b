module

public import NashBounds.Faces
public import NashBounds.GamePersistence
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-! Genericity by independent constant payoff shifts. Within a face,
Sard's lemma excludes singular roots. Adding a fixed player's payoff
difference to the equations gives a higher-dimensional target, so its
image also has dense complement. Compactness of the cube makes both
exceptional images closed. -/

namespace NashBounds

open Set MeasureTheory Filter
open scoped Topology

section CriticalValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dense_compl_of_null (S : Set E) (hn : Measure.addHaar S = 0) : Dense Sᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hUn
  by_contra he
  have hsub : U ⊆ S := by
    intro x hx
    by_contra hxs
    exact he ⟨x,hx,hxs⟩
  exact hU.measure_ne_zero Measure.addHaar hUn
    (le_antisymm ((measure_mono hsub).trans (le_of_eq hn)) bot_le)

theorem criticalValues_dense_compl (f : E → E) (hf : ContDiff ℝ 1 f) (K : Set E) :
    Dense (f '' (K ∩ {x | ¬ Function.Injective (fderiv ℝ f x)}))ᶜ := by
  apply dense_compl_of_null
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f' := fun x => fderiv ℝ f x)
  · intro x _
    exact ((hf.differentiable (by norm_num) x).hasFDerivAt).hasFDerivWithinAt
  · intro x hx
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      (fun h => hx.2 (LinearMap.ker_eq_bot.mp h))

end CriticalValues

namespace Face

def cube (s : Face n) : Set s.FreeProfile := Icc 0 1

theorem cube_compact (s : Face n) : IsCompact s.cube := isCompact_Icc

noncomputable def criticalValues (s : Face n) (g : RealGame n) : Set s.FreeProfile :=
  s.reduced g '' (s.cube ∩ {x | ¬ Function.Injective (fderiv ℝ (s.reduced g) x)})

theorem criticalValues_closed (s : Face n) (g : RealGame n) :
    IsClosed (s.criticalValues g) := by
  have ho : IsOpen {L : s.FreeProfile →L[ℝ] s.FreeProfile | Function.Injective L} :=
    ContinuousLinearMap.isOpen_injective
  have hb : IsClosed {x | ¬ Function.Injective (fderiv ℝ (s.reduced g) x)} :=
    (ho.preimage ((s.reduced_contDiff g).continuous_fderiv one_ne_zero)).isClosed_compl
  exact (((s.cube_compact).inter_right hb).image (s.reduced_contDiff g).continuous).isClosed

noncomputable def withFixed (s : Face n) (g : RealGame n) (i : Fin n)
    (x : s.FreeProfile) : s.FreeProfile × ℝ :=
  (s.reduced g x, g.delta i (s.lift x))

theorem withFixed_contDiff (s : Face n) (g : RealGame n) (i : Fin n) :
    ContDiff ℝ 1 (s.withFixed g i) :=
  (s.reduced_contDiff g).prodMk
    ((RealGame.delta_contDiff i).comp (contDiff_const.prodMk s.lift_contDiff))

noncomputable def selectFixed (s : Face n) (i : Fin n) :
    Profile n →L[ℝ] (s.FreeProfile × ℝ) :=
  s.project.prod (ContinuousLinearMap.proj i)

theorem project_surj (s : Face n) : Function.Surjective s.project := by
  intro x
  refine ⟨s.lift x,?_⟩
  funext i
  simp [lift, i.property]

theorem selectFixed_surj (s : Face n) (i : Fin n) (hi : s i ≠ none) :
    Function.Surjective (s.selectFixed i) := by
  intro x
  let p : Profile n := fun j => if hj : s j = none then x.1 ⟨j,hj⟩ else x.2
  refine ⟨p, Prod.ext ?_ ?_⟩
  · funext j
    change p j.val = x.1 j
    simp [p, j.property]
  · change p i = x.2
    simp [p, hi]

theorem withFixed_avoid_open (s : Face n) (g : RealGame n) (i : Fin n) :
    IsOpen ((-s.selectFixed i : Profile n →L[ℝ] (s.FreeProfile × ℝ)) ⁻¹'
      (s.withFixed g i '' s.cube)ᶜ) :=
  (s.cube_compact.image (s.withFixed_contDiff g i).continuous).isClosed.isOpen_compl.preimage
    (-s.selectFixed i).continuous

noncomputable def regularShifts (s : Face n) (g : RealGame n) : Set (Profile n) :=
  ((-s.project : Profile n →L[ℝ] s.FreeProfile) ⁻¹' (s.criticalValues g)ᶜ) ∩
    ⋂ i : {i : Fin n // s i ≠ none},
      (-s.selectFixed i.val : Profile n →L[ℝ] (s.FreeProfile × ℝ)) ⁻¹'
        (s.withFixed g i.val '' s.cube)ᶜ

theorem regularShifts_open (s : Face n) (g : RealGame n) :
    IsOpen (s.regularShifts g) := by
  apply IsOpen.inter ((s.criticalValues_closed g).isOpen_compl.preimage
    (-s.project).continuous)
  apply isOpen_iInter_of_finite
  intro i
  exact s.withFixed_avoid_open g i.val

theorem regularShifts_dense (s : Face n) (g : RealGame n) :
    Dense (s.regularShifts g) := by
  have hproj : Function.Surjective (-s.project : Profile n →L[ℝ] s.FreeProfile) := by
    intro y
    obtain ⟨x,hx⟩ := s.project_surj (-y)
    exact ⟨x, by simp [hx]⟩
  refine (criticalValues_dense_compl (s.reduced g) (s.reduced_contDiff g) s.cube).preimage
    ((-s.project : Profile n →L[ℝ] s.FreeProfile).isOpenMap hproj) |>.inter_of_isOpen_right ?_ ?_
  · apply dense_iInter_of_isOpen
    · intro i
      exact s.withFixed_avoid_open g i.val
    · intro i
      have hdiff := (s.withFixed_contDiff g i.val).differentiable one_ne_zero
      have hr := hdiff.dense_compl_range_of_finrank_lt_finrank (by
        rw [Module.finrank_prod, Module.finrank_self]
        omega)
      have hsurj : Function.Surjective (-s.selectFixed i.val :
          Profile n →L[ℝ] (s.FreeProfile × ℝ)) := by
        intro y
        obtain ⟨x,hx⟩ := s.selectFixed_surj i.val i.property (-y)
        exact ⟨x, by simp [hx]⟩
      exact (hr.mono (compl_subset_compl.mpr (image_subset_range _ _))).preimage
        ((-s.selectFixed i.val : Profile n →L[ℝ] (s.FreeProfile × ℝ)).isOpenMap hsurj)
  · apply isOpen_iInter_of_finite
    intro i
    exact s.withFixed_avoid_open g i.val

theorem regularShift_sound {s : Face n} {g : RealGame n} {c : Profile n}
    (hc : c ∈ s.regularShifts g) (x : s.FreeProfile) (hx : x ∈ s.cube)
    (hzero : s.reduced (g.shift c) x = 0) :
    Function.Injective (fderiv ℝ (s.reduced (g.shift c)) x) ∧
      (∀ i, s i ≠ none → (g.shift c).delta i (s.lift x) ≠ 0) := by
  have horig : s.reduced g x = -s.project c := by
    have hl : s.reduced (g.shift c) x = s.reduced g x + s.project c := by
      funext i
      simp [reduced]
    rw [hl] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hcrit : -s.project c ∉ s.criticalValues g := hc.1
  refine ⟨?_,?_⟩
  · rw [fderiv_reduced_shift]
    by_contra h
    exact hcrit ⟨x,⟨hx,h⟩,horig⟩
  · intro i hi h
    have hb := mem_iInter.mp hc.2 ⟨i,hi⟩
    change (-s.selectFixed i) c ∉ s.withFixed g i '' s.cube at hb
    rw [RealGame.delta_shift] at h
    apply hb
    exact ⟨x,hx,Prod.ext horig (eq_neg_of_add_eq_zero_left h)⟩

end Face

namespace RealGame

/-- Genericity conditions for regularity at every support. The
restrictions to closed faces have only nonsingular roots, with no
indifference of a fixed player at any such root. -/
def FullyRegular (g : RealGame n) : Prop :=
  ∀ s : Face n, ∀ x ∈ s.cube, s.reduced g x = 0 →
    Function.Injective (fderiv ℝ (s.reduced g) x) ∧
      (∀ i, s i ≠ none → g.delta i (s.lift x) ≠ 0)

theorem fullyRegular_dense (n : Nat) : Dense {g : RealGame n | g.FullyRegular} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨g,hg⟩ := hne
  have hd : Dense (⋂ s : Face n, s.regularShifts g) := dense_iInter_of_isOpen
    (fun s => s.regularShifts_open g) (fun s => s.regularShifts_dense g)
  obtain ⟨c,hcU,hc⟩ := dense_iff_inter_open.mp hd (g.shift ⁻¹' U)
    (hU.preimage (g.continuous_shift)) ⟨0,by simpa using hg⟩
  exact ⟨g.shift c,hcU,fun s => Face.regularShift_sound (mem_iInter.mp hc s)⟩

theorem FullyRegular.regularOn {n : Nat} {g : RealGame n} {s : Face n} {p : Profile n}
    (hg : g.FullyRegular) (hn : g.NashOn s p) : g.RegularOn s p := by
  have hl : s.lift (s.project p) = p := by
    rw [s.lift_project]
    funext i
    have hi := hn i
    cases he : s i with
    | none => simp [pin,he]
    | some b => cases b <;> simp [pin,he,action] at hi ⊢ <;> exact hi.1.symm
  have hcube : s.project p ∈ s.cube := by
    change (∀ i : s.Mixer, 0 ≤ p i.val) ∧ ∀ i : s.Mixer, p i.val ≤ 1
    constructor <;> intro i
    · have hi := hn i.val
      simp only [i.property] at hi
      exact hi.1.le
    · have hi := hn i.val
      simp only [i.property] at hi
      exact hi.2.1.le
  have h0 : s.reduced g (s.project p) = 0 := by
    funext i
    have hi := hn i.val
    simp only [i.property] at hi
    simpa [Face.reduced,hl] using hi.2.2
  have hr := hg s (s.project p) hcube h0
  refine ⟨?_,s.augmented_injective g p hr.1⟩
  intro i
  have hi := hn i
  cases he : s i with
  | none => simpa [he] using hi
  | some b =>
    have hne := hr.2 i (by simp [he])
    rw [hl] at hne
    cases b <;> simp only [he] at hi ⊢
    · exact ⟨hi.1,lt_of_le_of_ne hi.2 hne⟩
    · exact ⟨hi.1,lt_of_le_of_ne hi.2 hne.symm⟩

end RealGame

/-- The lower bound is attained in the dense class of payoff tables
with regular roots and strict fixed-player margins on all faces. -/
theorem lower191_generic :
    ∃ g : RealGame 5, g.FullyRegular ∧
      ∃ p : Fin 191 → Profile 5, Function.Injective p ∧
        (∀ i, g.RegularEquilibrium (p i)) := by
  obtain ⟨U,hU,hm,hnear⟩ := witness191_open
  obtain ⟨g,hg,hreg⟩ := dense_iff_inter_open.mp (RealGame.fullyRegular_dense 5) U hU
    ⟨witnessGame.toRealGame, hm⟩
  exact ⟨g,hreg,hnear g hg⟩

#print axioms RealGame.fullyRegular_dense
#print axioms lower191_generic

end NashBounds
