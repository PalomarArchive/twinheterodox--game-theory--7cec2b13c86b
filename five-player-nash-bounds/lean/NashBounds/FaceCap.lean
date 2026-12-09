module

public import NashBounds.DerangementBound
public import NashBounds.EquilibriumLayers
public import NashBounds.SimultaneousFacets

@[expose] public section

/-! The derangement cap applies on every face, including at regular
equilibria of a game that is not itself generic. -/

namespace NashBounds

open Finset Function Set
open scoped BigOperators Topology

namespace Face

@[simp] theorem takeFace_self (s : Face n) (e : Fin k ≃ s.Mixer) :
    takeFace e s = full k := by
  funext i
  exact (e i).property

@[simp] theorem full_free_card (n : Nat) : (full n).free.card = n := by
  simp [free, full]

end Face

namespace RealGame

theorem face_regular_family_bound {g : RealGame n} {s : Face n} {p : Fin l → Profile n}
    (hp : Injective p) (hr : ∀ a, g.RegularOn s (p a)) :
    l ≤ numDerangements s.free.card := by
  have hev := regularFamily_eventually (s := fun _ : Fin l => s) hp hr
  obtain ⟨U,hU,ho,hm⟩ := eventually_nhds_iff.mp hev
  obtain ⟨g',hg'U,hg'⟩ := dense_iff_inter_open.mp (fullyRegular_dense n) U ho ⟨g,hm⟩
  obtain ⟨q,hq,hqr⟩ := hU g' hg'U
  have href : s.Refines s := fun _ _ h => h
  let e := s.numberMixers rfl
  have hTake : Injective (Face.takeProfile e ∘ q) := by
    intro a b h
    apply hq
    calc
      q a = Face.emb e (Face.takeProfile e (q a)) :=
        (Face.emb_takeProfile_on e href (hqr a).nash).symm
      _ = Face.emb e (Face.takeProfile e (q b)) := congrArg (Face.emb e) h
      _ = q b := Face.emb_takeProfile_on e href (hqr b).nash
  apply DerangementBound.fully_mixed_family hTake
  intro a
  have hn := Face.nash_restrict e href (hqr a).nash
  rw [Face.takeFace_self] at hn
  exact (Face.fullyRegular_restrict e hg').regularOn hn

theorem face_regular_encard_bound (g : RealGame n) (s : Face n) :
    {p | g.RegularOn s p}.encard ≤ numDerangements s.free.card := by
  classical
  by_contra! h
  let k := numDerangements s.free.card + 1
  have hk : (k : ℕ∞) ≤ {p | g.RegularOn s p}.encard := by
    apply le_of_not_gt
    intro he
    exact (not_le_of_gt h) (ENat.lt_natCast_add_one_iff.mp (by simpa [k] using he))
  obtain ⟨t,ht,hcard⟩ := exists_subset_encard_eq hk
  let : Fintype t := (finite_of_encard_eq_coe hcard).fintype
  have hc : Fintype.card t = k :=
    ENat.natCast_inj.mp ((Set.coe_fintypeCard t).trans hcard)
  let e := Fintype.equivFinOfCardEq hc
  let p : Fin k → Profile n := fun a => (e.symm a).val
  have hp : Injective p := Subtype.val_injective.comp e.symm.injective
  have hbound := face_regular_family_bound hp (fun a => ht (e.symm a).property)
  exact (Nat.not_succ_le_self _) hbound

theorem onFace_card_bound {g : RealGame n} (hg : g.FullyRegular) (s : Face n) :
    (onFace hg s).card ≤ numDerangements s.free.card := by
  let e := Fintype.equivFin ↥(onFace hg s)
  have h := face_regular_family_bound (p := fun a => (e.symm a).val)
    (Subtype.val_injective.comp e.symm.injective) (fun a =>
      hg.regularOn ((mem_onFace hg s _).mp (e.symm a).property))
  simpa using h

theorem layer_card_sum {g : RealGame n} (hg : g.FullyRegular) (k : Nat) :
    (layer hg k).card = ∑ s : Face.DimensionalFace n k, (onFace hg s.val).card := by
  classical
  let S := {p // p ∈ layer hg k}
  let T := Σ s : Face.DimensionalFace n k, ↥(onFace hg s.val)
  let e : S ≃ T := {
    toFun := fun p =>
      let h := (mem_layer hg k p.val).mp p.property
      ⟨⟨support p.val, h.2⟩, ⟨p.val, (mem_onFace hg _ _).mpr h.1.on_support⟩⟩
    invFun := fun q =>
      let h := (mem_onFace hg _ _).mp q.2.property
      ⟨q.2.val, (mem_layer hg k _).mpr ⟨⟨q.1.val,h⟩,h.support_eq.symm ▸ q.1.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := by
      intro ⟨s,p⟩
      have hs := ((mem_onFace hg _ _).mp p.property).support_eq
      have he : (⟨support p.val, hs.symm ▸ s.property⟩ : Face.DimensionalFace n k) = s :=
        Subtype.ext hs
      apply Sigma.ext he
      apply (Subtype.heq_iff_coe_eq (fun x => by
        change x ∈ onFace hg (support p.val) ↔ x ∈ onFace hg s.val
        rw [hs])).mpr
      rfl }
  simpa only [S, T, Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr e

theorem layer_derangement_bound {g : RealGame n} (hg : g.FullyRegular) (k : Nat) :
    (layer hg k).card ≤ 2^(n-k) * n.choose k * numDerangements k := by
  calc
    (layer hg k).card = ∑ s : Face.DimensionalFace n k, (onFace hg s.val).card :=
      layer_card_sum hg k
    _ ≤ ∑ _ : Face.DimensionalFace n k, numDerangements k :=
      sum_le_sum fun s _ => by simpa only [s.property] using onFace_card_bound hg s.val
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
        Face.dimensionalFace_card]
      rfl

end RealGame

namespace ThreeFacets

theorem HasFamily.encard_lower {g : RealGame n} {s : Face n} {k : ℕ}
    (h : HasFamily g s k) : (k : ℕ∞) ≤ {p | g.RegularOn s p}.encard := by
  obtain ⟨p,hp,hr⟩ := h
  let e : (Set.univ : Set (Fin k)) ↪ {p | g.RegularOn s p} :=
    ⟨fun a => ⟨p a.val, hr a.val⟩, fun _ _ he =>
      Subtype.ext (hp (congrArg Subtype.val he))⟩
  simpa using e.encard_le

theorem regular_encard_max {g : RealGame n} {s : Face n}
    (h : HasFamily g s (numDerangements s.free.card)) :
    {p | g.RegularOn s p}.encard = numDerangements s.free.card :=
  le_antisymm (g.face_regular_encard_bound s) h.encard_lower

theorem facet_free_card (j : Fin (n+1)) (a : Bool) :
    (Face.facet j a).free.card = n := by
  rw [← Face.mixer_card_eq_free, ← Nat.card_eq_fintype_card]
  exact facet_mixer_card j a

theorem construction_attains_maxima (k : Nat) :
    ∃ U : Set (RealGame (k+2)), IsOpen U ∧ game k ∈ U ∧
      ∀ g ∈ U, {p | g.RegularOn (interiorFace k) p}.encard = numDerangements (k+2) ∧
        (∀ a : Bool, {p | g.RegularOn (zeroFace k a) p}.encard = numDerangements (k+1)) ∧
        {p | g.RegularOn (lastFace k) p}.encard = numDerangements (k+1) := by
  obtain ⟨U,ho,hg,hU⟩ := construction_open k
  refine ⟨U,ho,hg,fun g h => ?_⟩
  obtain ⟨hi,hz,hl⟩ := hU g h
  have hcardI : (interiorFace k).free.card = k+2 := Face.full_free_card _
  have exactCount (s : Face (k+2)) (c : ℕ) (hs : s.free.card = c)
      (h : HasFamily g s (numDerangements c)) :
      {p | g.RegularOn s p}.encard = numDerangements c := by
    subst c
    exact regular_encard_max h
  exact ⟨exactCount _ _ hcardI hi, fun a => exactCount _ _ (facet_free_card _ _) (hz a),
    exactCount _ _ (facet_free_card _ _) hl⟩

theorem facets_meet (k : Nat) (a : Bool) :
    ∃ v : Fin (k+2) → Bool, (Face.vertex v).Refines (zeroFace k a) ∧
      (Face.vertex v).Refines (lastFace k) := by
  refine ⟨fun i => if i = 0 then a else lastAction k, ?_, ?_⟩
  · intro i b hi
    by_cases h : i = 0
    · simpa [Face.facet, Face.vertex, h] using hi
    · simp [Face.facet, h] at hi
  · intro i b hi
    by_cases h : i = last k
    · subst i
      simpa [Face.facet, Face.vertex, last_ne_zero] using hi
    · simp [Face.facet, h] at hi

theorem opposite_facets_disjoint (k : Nat) :
    ¬ ∃ v : Fin (k+2) → Bool, (Face.vertex v).Refines (zeroFace k false) ∧
      (Face.vertex v).Refines (zeroFace k true) := by
  rintro ⟨v, hf, ht⟩
  have h0 := hf 0 false (by simp [Face.facet])
  have h1 := ht 0 true (by simp [Face.facet])
  rw [h0] at h1
  contradiction

#print axioms construction_attains_maxima

end ThreeFacets
end NashBounds
