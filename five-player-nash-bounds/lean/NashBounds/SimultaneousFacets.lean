module

public import NashBounds.InteriorConstruction
public import Mathlib.Combinatorics.Derangements.Finite

@[expose] public section

/-! The construction simultaneously realizes all four families of the
sizes claimed in Section 5. A finite intersection of neighborhoods
preserves those families. -/

namespace NashBounds.ThreeFacets

open Set Filter
open scoped Topology

/-- A family with a specified number of distinct equilibria on a face. -/
def HasFamily (g : RealGame n) (s : Face n) (c : Nat) : Prop :=
  ∃ p : Fin c → Profile n, Function.Injective p ∧ ∀ i, g.RegularOn s (p i)

theorem eventually_hasFamily {I : Type*} [Finite I] {g : RealGame n} {s : Face n}
    {p : I → Profile n} (hi : Function.Injective p) (hr : ∀ i, g.RegularOn s (p i)) :
    ∀ᶠ y in 𝓝 g, HasFamily y s (Nat.card I) := by
  let : Fintype I := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  filter_upwards [RealGame.regularFamily_eventually (s := fun _ : I => s) hi hr] with y h
  obtain ⟨q,hq,hr'⟩ := h
  let e := Fintype.equivFin I
  exact ⟨q ∘ e.symm, hq.comp e.symm.injective, fun j => hr' (e.symm j)⟩

theorem facet_mixer_card (j : Fin (n+1)) (a : Bool) :
    Nat.card (Face.facet j a).Mixer = n := by
  classical
  have h₁ : Fintype.card {i : Fin (n+1) // i = j} = 1 := by
    let : Unique {i : Fin (n+1) // i = j} :=
      ⟨⟨⟨j, rfl⟩⟩, fun i => Subtype.ext i.property⟩
    exact Fintype.card_unique
  let e : (Face.facet j a).Mixer ≃ {i : Fin (n+1) // i ≠ j} :=
    Equiv.subtypeEquivRight (fun _ => Face.facet_mixer_iff)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,h₁,Fintype.card_fin]
  omega

theorem assignment_card (I : Type*) [Finite I] :
    Nat.card (Factored.Assignment I) = numDerangements (Nat.card I) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  calc
    _ = Fintype.card (derangements I) := Nat.card_eq_fintype_card
    _ = _ := by rw [card_derangements_eq_numDerangements, Nat.card_eq_fintype_card]

/-- For each (m=k+2), the paper's game lies in an open set with at
least (d_m) fully mixed equilibria and at least (d_{m-1}) on each
of the three specified facets. -/
theorem construction_open (k : Nat) :
    ∃ U : Set (RealGame (k+2)), IsOpen U ∧ game k ∈ U ∧
      ∀ g ∈ U, HasFamily g (interiorFace k) (numDerangements (k+2)) ∧
        (∀ a : Bool, HasFamily g (zeroFace k a) (numDerangements (k+1))) ∧
        HasFamily g (lastFace k) (numDerangements (k+1)) := by
  have hI := eventually_hasFamily (interiorPoint_injective k) (interior_regular k)
  rw [assignment_card,Nat.card_fin] at hI
  have hZ (b : Bool) : ∀ᶠ y in 𝓝 (game k), HasFamily y (zeroFace k b) (numDerangements (k+1)) := by
    obtain ⟨p,hi,hr⟩ := zeroFacet_family k b
    have h := eventually_hasFamily hi hr
    rwa [assignment_card, facet_mixer_card] at h
  obtain ⟨p,hi,hr⟩ := lastFacet_family k
  have hL := eventually_hasFamily hi hr
  rw [assignment_card, facet_mixer_card] at hL
  have hh := hI.and ((Filter.eventually_all.mpr hZ).and hL)
  obtain ⟨U,hU,ho,hm⟩ := eventually_nhds_iff.mp hh
  exact ⟨U,ho,hm,hU⟩

#print axioms construction_open

end NashBounds.ThreeFacets
