module

public import NashBounds.EquilibriumIndex
public import NashBounds.CubeIncidence

@[expose] public section

/-! The relative interiors of the faces partition the equilibria.
Use the unique supporting face to count equilibria in each layer. -/

namespace NashBounds.RealGame

open Finset Set
open scoped BigOperators

noncomputable def support (p : Profile n) : Face n :=
  fun i => if p i = 0 then some false else if p i = 1 then some true else none

theorem NashOn.support_eq {g : RealGame n} {s : Face n} {p : Profile n} (h : g.NashOn s p) :
    support p = s := by
  funext i
  have hi := h i
  cases hs : s i with
  | none =>
    rw [hs] at hi
    simp [support, hi.1.ne', hi.2.1.ne]
  | some a =>
    rw [hs] at hi
    cases a <;> simp [support, hi.1]

theorem NashEquilibrium.on_support {g : RealGame n} {p : Profile n} (h : g.NashEquilibrium p) :
    g.NashOn (support p) p := by
  obtain ⟨s,hs⟩ := h
  simpa only [hs.support_eq] using hs

noncomputable def equilibria {g : RealGame n} (hg : g.FullyRegular) : Finset (Profile n) :=
  hg.finite_equilibria.toFinset

@[simp] theorem mem_equilibria {g : RealGame n} (hg : g.FullyRegular) (p : Profile n) :
    p ∈ equilibria hg ↔ g.NashEquilibrium p :=
  Set.Finite.mem_toFinset _

noncomputable def onFace {g : RealGame n} (hg : g.FullyRegular) (s : Face n) : Finset (Profile n) :=
  (equilibria hg).filter (fun p => support p = s)

@[simp] theorem mem_onFace {g : RealGame n} (hg : g.FullyRegular) (s : Face n) (p : Profile n) :
    p ∈ onFace hg s ↔ g.NashOn s p := by
  simp only [onFace, mem_filter, mem_equilibria]
  exact ⟨fun ⟨hp,he⟩ => he ▸ hp.on_support, fun h => ⟨⟨s,h⟩,h.support_eq⟩⟩

noncomputable def layer {g : RealGame n} (hg : g.FullyRegular) (k : Nat) : Finset (Profile n) :=
  (equilibria hg).filter (fun p => (support p).free.card = k)

@[simp] theorem mem_layer {g : RealGame n} (hg : g.FullyRegular) (k : Nat) (p : Profile n) :
    p ∈ layer hg k ↔ g.NashEquilibrium p ∧ (support p).free.card = k := by
  simp [layer]

theorem layer_one_empty {g : RealGame n} (hg : g.FullyRegular) : layer hg 1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨h, hcard⟩ := (mem_layer hg 1 p).mp hp
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hfree : support p i = none := Face.mem_free.mp (by rw [hi]; exact mem_singleton_self i)
  obtain ⟨j,hne,hj⟩ := (hg.regularOn h.on_support).has_other_mixer hfree
  have hin := Face.mem_free.mpr hj
  rw [hi,Finset.mem_singleton] at hin
  exact hne hin

theorem equilibria_card {g : RealGame n} (hg : g.FullyRegular) :
    (equilibria hg).card = Nat.card {p // g.NashEquilibrium p} := by
  unfold equilibria
  rw [← Set.ncard_eq_toFinset_card _ hg.finite_equilibria]
  exact (Nat.card_coe_set_eq _).symm

theorem sum_supports {A : Type*} [AddCommMonoid A] {g : RealGame n}
    (hg : g.FullyRegular) (f : Profile n → A) :
    (∑ p ∈ equilibria hg, f p) = ∑ s : Face n, ∑ p ∈ onFace hg s, f p := by
  exact (Finset.sum_fiberwise (s := equilibria hg) (g := support) f).symm

theorem sum_layers {A : Type*} [AddCommMonoid A] {g : RealGame n}
    (hg : g.FullyRegular) (f : Profile n → A) :
    (∑ p ∈ equilibria hg, f p) = ∑ k ∈ range (n+1), ∑ p ∈ layer hg k, f p := by
  exact (Finset.sum_fiberwise_of_maps_to (g := fun p : Profile n => (support p).free.card)
    (fun p _ => mem_range.mpr (Nat.lt_succ_of_le ((support p).free.card_le_univ.trans
      (by simp)))) f).symm

theorem equilibriumIndex_finset {g : RealGame n} (hg : g.FullyRegular) :
    ∑ p ∈ equilibria hg, g.equilibriumIndex p = 1 := by
  let : Fintype {p // g.NashEquilibrium p} := hg.finite_equilibria.fintype
  rw [Finset.sum_subtype (equilibria hg) (mem_equilibria hg)]
  exact equilibriumIndex_sum hg

end NashBounds.RealGame
