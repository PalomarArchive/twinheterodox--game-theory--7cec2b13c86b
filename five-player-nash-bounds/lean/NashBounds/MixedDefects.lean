module

public import NashBounds.ParityGeometry

@[expose] public section

/-! Each of the four majority faces omits at least two squares.
Their mixed neighbors cannot be tight, because tight mixed faces
must retain both negative square equilibria. -/

namespace NashBounds.ParityGeometry

open Finset Function RealGame

private theorem homogeneous_parallel {g : RealGame 5} (hg : g.FullyRegular)
    {c : Fin 5 → Bool} {r : Equiv.Perm (Fin 5)} {b : Bool}
    (hc : ∀ i v, g.adjustedSign i v = c i) (hm : Majority c r b) (a a' : Fin 2) :
    (layer (threeGame_regular hg (parallel r a a')) 2).card ≤ 4 := by
  let t := parallel r a a'
  let h := threeGame_regular hg t
  rw [← Cube.localOutcome_squares]
  apply Cube.homogeneousSquares (Cube.localOutcome_valid h)
  rw [threeGame_table_of_adjusted t c hc, Cube.parityTable_equalRows]
  intro i j
  rw [majority_on_parallel_free hm a a' (t.val.numberMixers t.property i).property,
    majority_on_parallel_free hm a a' (t.val.numberMixers t.property j).property]

private theorem choose_missing {g : RealGame 5} (hg : g.FullyRegular) {r : Equiv.Perm (Fin 5)}
    (a b : Fin 2) (hsmall : (layer (threeGame_regular hg (parallel r a b)) 2).card ≤ 4) :
    ∃ f : Fin 2 ↪ Fin 6, ∀ j, ¬ ∃ p, g.NashOn (relabel r (originalSquare a b (f j))) p := by
  classical
  let t := parallel r a b
  let e := t.val.numberMixers t.property
  let s (z : Fin 6) := relabel r (originalSquare a b z)
  have href (z : Fin 6) : (s z).Refines t.val := relabel_refines r (originalSquare_refines a b z)
  have hd (z : Fin 6) : (s z).free.card = 2 := by
    rw [relabel_free_card,originalSquare_free]
  let q := threeGame g t
  let Y := layer (threeGame_regular hg t) 2
  let used := univ.filter fun z : Fin 6 => ∃ p, q.NashOn (Face.takeFace e (s z)) p
  have hu (z : ↥used) : ∃ p, q.NashOn (Face.takeFace e (s z.val)) p :=
    (mem_filter.mp z.property).2
  choose p hp using hu
  let f : ↥used → ↥Y := fun z =>
    ⟨p z, (mem_layer _ _ _).mpr ⟨⟨_,hp z⟩,by
      rw [(hp z).support_eq,Face.takeFace_free_card e (href z.val),hd]⟩⟩
  have hf : Injective f := by
    intro z z' h
    have he : p z = p z' := congrArg Subtype.val h
    have hq : Face.takeFace e (s z.val) = Face.takeFace e (s z'.val) :=
      (hp z).support_eq.symm.trans ((congrArg support he).trans (hp z').support_eq)
    have hs : s z.val = s z'.val := by
      rw [← Face.expand_takeFace e (href z.val),hq,Face.expand_takeFace e (href z'.val)]
    exact Subtype.ext (originalSquare_injective a b (relabel_injective r hs))
  have hUsed : used.card ≤ Y.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hc : used.card ≤ 4 := hUsed.trans hsmall
  let M : Finset (Fin 6) := univ \ used
  have hM : 2 ≤ Fintype.card M := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  let E := (Fintype.equivFin ↥M).symm
  let F (j : Fin 2) := E (Fin.castLE hM j)
  have hF : Injective F := E.injective.comp (Fin.castLEEmb hM).injective
  refine ⟨⟨fun j => (F j).val, Subtype.val_injective.comp hF⟩, ?_⟩
  rintro j ⟨x,hx⟩
  have hnot : (F j).val ∉ used := (mem_sdiff.mp (F j).property).2
  exact hnot (mem_filter.mpr ⟨mem_univ _,⟨_,Face.nash_restrict e (href _) hx⟩⟩)

private theorem equalRows_mixed_false {g : RealGame 5}
    {c : Fin 5 → Bool} {r : Equiv.Perm (Fin 5)} {b : Bool}
    (hc : ∀ i v, g.adjustedSign i v = c i) (hm : Majority c r b) (f : MixedFace) :
    Cube.equalRows (Cube.signTable (threeGame g (mixed r f))).val = false := by
  let t := mixed r f
  let e := t.val.numberMixers t.property
  obtain ⟨j,j',hne⟩ := mixed_signs hm f
  obtain ⟨i,hi⟩ := e.surjective j
  obtain ⟨i',hi'⟩ := e.surjective j'
  rw [threeGame_table_of_adjusted t c hc]
  apply Bool.eq_false_iff.mpr
  intro hparity
  have h := (Cube.parityTable_equalRows _).mp hparity
  have he := h i i'
  change Bool.xor (c (e i).val) (Face.fixedParity t.val) =
    Bool.xor (c (e i').val) (Face.fixedParity t.val) at he
  rw [hi,hi'] at he
  exact hne (by cases Face.fixedParity t.val <;> simpa using he)

private theorem first_active : ∀ i : Fin 3, (if i = 0 then 1 else 0 : Fin 3) ≠ i := by
  decide +kernel

private theorem second_active : ∀ i : Fin 3, (if i = 2 then 1 else 2 : Fin 3) ≠ i := by
  decide +kernel

private theorem square_index_mixed {g : RealGame 5}
    {c : Fin 5 → Bool} {r : Equiv.Perm (Fin 5)} {b : Bool}
    (hc : ∀ i v, g.adjustedSign i v = c i) (hm : Majority c r b)
    (a a' : Fin 2) (z : Fin 6) (d : Fin 2) (i : Fin 3) (u : Bool)
    (he : Face.takeFace ((mixed r (d,if d = 0 then a' else a,z)).val.numberMixers
          (mixed r (d,if d = 0 then a' else a,z)).property)
            (relabel r (originalSquare a a' z)) = Face.facet i u) :
    Cube.squareIndex (Cube.signTable (threeGame g (mixed r (d,if d = 0 then a' else a,z)))).val
        i.val (if u then 1 else 0) = some false := by
  let t := mixed r (d,if d = 0 then a' else a,z)
  let e := t.val.numberMixers t.property
  have hf (j : Fin 3) (hj : j ≠ i) : c (e j).val = b := by
    apply majority_on_square_free hm a a' z
    have hi := congrFun he j
    exact hi.trans (by simp [Face.facet,hj])
  rw [threeGame_table_of_adjusted t c hc]
  let v : Fin 2 := if u then 1 else 0
  have hv : v.val = (if u then 1 else 0 : Nat) := by cases u <;> rfl
  rw [← hv, Cube.parityTable_square]
  change some ((c (e _).val ^^ Face.fixedParity t.val) !=
    (c (e _).val ^^ Face.fixedParity t.val)) = some false
  rw [hf _ (first_active i),hf _ (second_active i)]
  simp

private theorem missing_neighbor_defective {g : RealGame 5} (hg : g.FullyRegular)
    {c : Fin 5 → Bool} {r : Equiv.Perm (Fin 5)} {b : Bool}
    (hc : ∀ i v, g.adjustedSign i v = c i) (hm : Majority c r b)
    (a a' : Fin 2) (z : Fin 6) (d : Fin 2)
    (hmissing : ¬ ∃ p, g.NashOn (relabel r (originalSquare a a' z)) p) :
    threeFaceLabel (mixed r (d,if d = 0 then a' else a,z)) ∈ (fiveCounts hg).defective := by
  let t := mixed r (d,if d = 0 then a' else a,z)
  let s := relabel r (originalSquare a a' z)
  let e := t.val.numberMixers t.property
  by_contra hn
  have href : s.Refines t.val := relabel_refines r (adjacency_refines a a' z d)
  have hdim : s.free.card = 2 := by rw [relabel_free_card,originalSquare_free]
  let h := threeGame_regular hg t
  let o := Cube.localOutcome h
  let table := Cube.signTable (threeGame g t)
  have htable : Cube.equalRows table.val = false := equalRows_mixed_false hc hm _
  have h₂ : (retained hg 2 t).card ≤ o.squares := by
    rw [Cube.localOutcome_squares]
    exact retained_card_le hg 2 t
  have h₃ : (retained hg 3 t).card ≤ o.interior := retained_card_le hg 3 t
  have hh := Cube.mixedTight table.isLt (Cube.localOutcome_valid h) htable h₂ h₃
    (fiveCounts_tight_weight hg t hn)
  have hfull : (Cube.squareLayer h false).card = Cube.negativeSeats table.val :=
    hh.2.2.1.trans hh.2.2.2.symm
  have hcard : (retained hg 2 t).card = (layer h 2).card :=
    hh.1.trans (Cube.localOutcome_squares h)
  obtain ⟨i,u,he⟩ := Cube.face_two (Face.takeFace e s) (by
    rw [Face.takeFace_free_card e href, hdim])
  have hslot := square_index_mixed hc hm a a' z d i u he
  obtain ⟨p,hp⟩ := Cube.square_of_filled_slot h false hfull i u hslot
  apply hmissing
  exact lift_of_retained_card_eq hg 2 t hcard href hdim (he.symm ▸ hp)

theorem eight_defects {g : RealGame 5} (hg : g.FullyRegular)
    {c : Fin 5 → Bool} {r : Equiv.Perm (Fin 5)} {b : Bool}
    (hc : ∀ i v, g.adjustedSign i v = c i) (hm : Majority c r b) :
    8 ≤ (fiveCounts hg).defective.card := by
  classical
  have hh (a a' : Fin 2) := choose_missing hg (r := r) a a' (homogeneous_parallel hg hc hm a a')
  choose f hf using hh
  apply missingSquareIncidence (fiveCounts hg) (fun a a' j => f a a' j)
    (fun a a' => (f a a').injective) (threeFaceLabel ∘ mixed r)
    (threeFaceLabel.injective.comp (mixed_inj r))
  rintro ⟨a,a',j⟩ d
  exact missing_neighbor_defective hg hc hm a a' (f a a' j) d (hf a a' j)

end NashBounds.ParityGeometry
