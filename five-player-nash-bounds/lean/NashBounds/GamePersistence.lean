module

public import NashBounds.GameModel
public import NashBounds.Witness

@[expose] public section

/-! The implicit-function argument preserves a finite family of
distinct regular equilibria, including their supports. -/

namespace NashBounds

open Set Filter
open scoped Topology

namespace RealGame

theorem RegularOn.fixed {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.RegularOn s p) : pin s p = p := by
  funext i
  have hi := h.1 i
  cases hs : s i with
  | none => simp [pin, hs]
  | some a =>
    cases a <;> simp [hs, pin, action] at hi ⊢ <;> exact hi.1.symm

theorem RegularOn.zero {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.RegularOn s p) : g.equations s p = 0 := by
  funext i
  have hi := h.1 i
  cases hs : s i with
  | none =>
    simp only [hs] at hi
    simpa [hs, equations, h.fixed] using hi.2.2
  | some a =>
    cases a <;> simp [hs, equations, action, sub_eq_zero] at hi ⊢ <;> exact hi.1

theorem equations_pin {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.equations s p = 0) : pin s p = p := by
  funext i
  have hi := congrFun h i
  change g.equations s p i = 0 at hi
  cases hs : s i with
  | none => simp [pin, hs]
  | some a =>
    have he : p i = action a := by simpa [hs, equations, sub_eq_zero] using hi
    simpa [pin, hs] using he.symm

theorem regularBranch {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.RegularOn s p) :
    ∃ q : RealGame n → Profile n, q g = p ∧ ContinuousAt q g ∧
      ∀ᶠ g' in 𝓝 g, g'.RegularOn s (q g') := by
  let F : RealGame n × Profile n → Profile n := fun z => z.1.equations s z.2
  have hF : ContDiff ℝ 1 F := equations_contDiff s
  have hpart : stateDerivative F (g,p) = fderiv ℝ (g.equations s) p :=
    stateDerivative_eq F (hF.differentiable (by norm_num) _)
  have hinj : Function.Injective (stateDerivative F (g,p)) := hpart ▸ h.2
  obtain ⟨q, hq, hcont, hroot⟩ := rootBranch hF h.zero hinj
  refine ⟨q,hq,hcont,?_⟩
  have hpair : ContinuousAt (fun y : RealGame n => (y,q y)) g :=
    continuousAt_id.prodMk hcont
  have hder : ∀ᶠ y in 𝓝 g, Function.Injective (stateDerivative F (y,q y)) := by
    have hOpen : IsOpen {L : Profile n →L[ℝ] Profile n | Function.Injective L} :=
      ContinuousLinearMap.isOpen_injective
    have hh := (continuous_stateDerivative F hF).continuousAt.comp hpair
    exact hh.tendsto.eventually (hOpen.mem_nhds (by simpa [hq] using hinj))
  have hpositivity (i : Fin n) : ∀ᶠ y in 𝓝 g,
      match s i with
      | none => 0 < q y i ∧ q y i < 1
      | some false => y.delta i (q y) < 0
      | some true => 0 < y.delta i (q y) := by
    have hh := h.1 i
    have hp : ContinuousAt (fun y => q y i) g := (continuous_apply i).continuousAt.comp hcont
    have hd : ContinuousAt (fun y => y.delta i (q y)) g :=
      (delta_contDiff i).continuous.continuousAt.comp hpair
    cases hs : s i with
    | none =>
      simp only [hs] at hh ⊢
      have hl : (0 : ℝ) < q g i := by rw [hq]; exact hh.1
      have hr : q g i < (1 : ℝ) := by rw [hq]; exact hh.2.1
      exact (continuousAt_const.eventually_lt hp hl).and (hp.eventually_lt continuousAt_const hr)
    | some a =>
      cases a <;> simp only [hs] at hh ⊢
      · exact hd.eventually_lt continuousAt_const (by simpa [hq] using hh.2)
      · exact continuousAt_const.eventually_lt hd (by simpa [hq] using hh.2)
  have hall := Filter.eventually_all.mpr hpositivity
  filter_upwards [hroot, hder, hall] with y hy hyD hyP
  have hpin := equations_pin hy
  refine ⟨?_, ?_⟩
  · intro i
    have he := congrFun hy i
    change y.equations s (q y) i = 0 at he
    have hp := hyP i
    cases hs : s i with
    | none =>
      simp only [hs] at hp ⊢
      exact ⟨hp.1, hp.2, by simpa [equations, hs, hpin] using he⟩
    | some a =>
      cases a <;> simp only [hs] at hp ⊢ <;>
        exact ⟨by simpa [equations, hs, action, sub_eq_zero] using he, hp⟩
  · have he : stateDerivative F (y,q y) = fderiv ℝ (y.equations s) (q y) :=
      stateDerivative_eq F (hF.differentiable (by norm_num) _)
    rwa [he] at hyD

/-- Simultaneous persistence preserves the face assigned to each point. -/
theorem regularFamily_eventually {I : Type*} [Finite I] {g : RealGame n}
    {s : I → Face n} {p : I → Profile n} (hinj : Function.Injective p)
    (hreg : ∀ i, g.RegularOn (s i) (p i)) :
    ∀ᶠ y in 𝓝 g, ∃ q : I → Profile n, Function.Injective q ∧
      (∀ i, y.RegularOn (s i) (q i)) := by
  classical
  choose q hq hc hr using fun i => regularBranch (hreg i)
  have hboth (i j : I) : ∀ᶠ y in 𝓝 g, i ≠ j → q i y ≠ q j y := by
    by_cases he : i = j
    · exact Filter.Eventually.of_forall (fun _ hn => (hn he).elim)
    · have hh : q i g ≠ q j g := by rw [hq i,hq j]; exact fun hp => he (hinj hp)
      exact ((hc i).ne_iff_eventually_ne (hc j)).mp hh |>.mono (fun _ h _ => h)
  have hall : ∀ᶠ y in 𝓝 g, ∀ i j, i ≠ j → q i y ≠ q j y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hboth i)
  filter_upwards [Filter.eventually_all.mpr hr, hall] with y hreg' hy
  exact ⟨fun i => q i y, fun i j he => by_contra fun hn => hy i j hn he, hreg'⟩

theorem regularFamily_open {I : Type*} [Finite I] {g : RealGame n}
    {s : I → Face n} {p : I → Profile n} (hinj : Function.Injective p)
    (hreg : ∀ i, g.RegularOn (s i) (p i)) :
    ∃ U : Set (RealGame n), IsOpen U ∧ g ∈ U ∧
      ∀ y ∈ U, ∃ q : I → Profile n, Function.Injective q ∧
        (∀ i, y.RegularOn (s i) (q i)) := by
  obtain ⟨U,hsub,hopen,hmem⟩ := mem_nhds_iff.mp (regularFamily_eventually hinj hreg)
  exact ⟨U,hopen,hmem,fun _ hy => hsub hy⟩

end RealGame

/-- The 191-equilibrium lower-bound witness persists on a nonempty
open neighborhood in the space of real payoff tables. -/
theorem witness191_open :
    ∃ U : Set (RealGame 5), IsOpen U ∧ witnessGame.toRealGame ∈ U ∧
      ∀ g ∈ U, ∃ p : Fin 191 → Profile 5, Function.Injective p ∧
        (∀ i, g.RegularEquilibrium (p i)) := by
  obtain ⟨p,hp,hr⟩ := witness191
  choose s hs using fun i => Game.toRealGame_regular (hr i)
  obtain ⟨U,ho,hm,hU⟩ := RealGame.regularFamily_open hp hs
  refine ⟨U,ho,hm,?_⟩
  intro g hg
  obtain ⟨q,hq,hs'⟩ := hU g hg
  exact ⟨q,hq,fun i => ⟨s i,hs' i⟩⟩

#print axioms witness191_open

end NashBounds
