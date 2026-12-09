module

public import NashBounds.EquilibriumLayers
public import NashBounds.SquareFaces
public import NashBounds.ThreeMixers

@[expose] public section

/-! The counts of an actual three-player game occur in the finite
enumeration. Every positive or negative square equilibrium occupies
its own slot, and the interior indices sum to zero when there are two. -/

namespace NashBounds.Cube

open Finset Face RealGame
open scoped BigOperators

private theorem face_zero (s : Face 3) :
    s.free.card = 0 → ∃ v : Fin 3 → Bool, s = vertex v := by
  revert s
  decide +kernel

theorem face_two (s : Face 3) :
    s.free.card = 2 → ∃ i : Fin 3, ∃ a : Bool, s = facet i a := by
  revert s
  decide +kernel

private theorem face_three (s : Face 3) : s.free.card = 3 ↔ s = Face.full 3 := by
  revert s
  decide +kernel

private theorem point_on_vertex {g : RealGame n} {p : Profile n} {v : Fin n → Bool}
    (h : g.NashOn (vertex v) p) : p = bitPoint v := by
  rw [← h.lift_project]
  funext i
  simp [Face.lift, vertex, bitPoint]

private theorem bitPoint_injective (n : Nat) : Function.Injective (bitPoint (n := n)) := by
  intro a b hab
  funext i
  have hi := congrFun hab i
  cases ha : a i <;> cases hb : b i <;> simp [bitPoint, action, ha, hb] at *

private def pureSlots (t : Nat) : List Nat :=
  (List.range 8).filter fun v =>
    (List.range 3).all fun i => preferred t v i == v.testBit i

private theorem mem_pureSlots {g : RealGame 3} (hg : g.FullyRegular) (v : Fin 8) :
    v.val ∈ (pureSlots (signTable g).val).toFinset ↔
      g.NashOn (vertex (BinaryWord.decode v)) (bitPoint (BinaryWord.decode v)) := by
  rw [pure_iff_preferred g hg v]
  simp only [pureSlots, List.mem_toFinset, List.mem_filter, List.mem_range, v.isLt, true_and,
    List.all_eq_true, beq_iff_eq]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem pure_count {g : RealGame 3} (hg : g.FullyRegular) :
    (layer hg 0).card = pureCount (signTable g).val := by
  classical
  let P := pureSlots (signTable g).val
  have hP (k : Nat) (hk : k ∈ P.toFinset) : k < 8 :=
    List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hk)).1
  have hcard : P.toFinset.card = pureCount (signTable g).val :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [← hcard]
  symm
  apply card_bij (fun k hk => bitPoint (BinaryWord.decode (⟨k,hP k hk⟩ : Fin 8)))
  · intro k hk
    have h := (mem_pureSlots hg ⟨k,hP k hk⟩).mp hk
    exact (mem_layer hg 0 _).mpr ⟨⟨_,h⟩,by simp [h.support_eq]⟩
  · intro a ha b hb hab
    have he := (BinaryWord.equiv 3).symm.injective ((bitPoint_injective 3) hab)
    exact congrArg Fin.val he
  · intro p hp
    obtain ⟨h,hk⟩ := (mem_layer hg 0 p).mp hp
    obtain ⟨v,hs⟩ := face_zero (support p) hk
    have hn := h.on_support
    rw [hs] at hn
    have he := point_on_vertex hn
    let w := BinaryWord.encode v
    have hw : BinaryWord.decode w = v := BinaryWord.decode_encode v
    rw [he, ← hw] at hn
    refine ⟨w.val, (mem_pureSlots hg w).mpr hn, ?_⟩
    change bitPoint (BinaryWord.decode w) = p
    rw [hw,he]

private def slotList (t : Nat) (b : Bool) : List Nat :=
  (List.range 6).filter (fun k => squareIndex t (k/2) (k%2) == some b)

private theorem filterMap_count {α : Type*} (xs : List α) (f : α → Option Bool) (b : Bool) :
    ((xs.filterMap f).filter (fun a => a == b)).length =
      (xs.filter fun k => f k == some b).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simp [h,ih]
    | some a => cases a <;> cases b <;> (simp [h]; simpa using ih)

private theorem slotCard (t : Nat) (b : Bool) :
    (slotList t b).toFinset.card = if b then positiveSeats t else negativeSeats t := by
  unfold slotList
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have he := filterMap_count (List.range 6) (fun k => squareIndex t (k/2) (k%2)) b
  cases b
  · simpa [slotList, negativeSeats, possibleSquares] using he.symm
  · simpa [slotList, positiveSeats, possibleSquares] using! he.symm

noncomputable def squareLayer {g : RealGame 3} (hg : g.FullyRegular) (b : Bool) :
    Finset (Profile 3) :=
  (layer hg 2).filter (fun p => g.equilibriumIndex p = if b then 1 else -1)

private theorem square_slot_assignment {g : RealGame 3} (hg : g.FullyRegular) (b : Bool) :
    ∃ f : (↥(squareLayer hg b)) ↪ ↥((slotList (signTable g).val b).toFinset),
      ∀ p, ∃ i a, (f p).val = (squareSlot i a).val ∧ g.NashOn (facet i a) p.val := by
  classical
  let P := squareLayer hg b
  let S := (slotList (signTable g).val b).toFinset
  have h (p : P) : ∃ ia : Fin 3 × Bool,
      g.NashOn (facet ia.1 ia.2) p.val ∧ (squareSlot ia.1 ia.2).val ∈ S := by
    obtain ⟨hp,hi⟩ := Finset.mem_filter.mp p.property
    obtain ⟨hn,hk⟩ := (mem_layer hg 2 p.val).mp hp
    obtain ⟨i,a,hs⟩ := face_two (support p.val) hk
    have hf := hn.on_support
    rw [hs] at hf
    obtain ⟨c,hc,hindex⟩ := square_mixed_slot hg hf
    have he : c = b := by cases c <;> cases b <;> simp_all
    subst c
    refine ⟨(i,a), hf, ?_⟩
    simp [S,slotList,(squareSlot i a).isLt,hc]
  choose ia hface hslot using h
  let f : P → S := fun p => ⟨(squareSlot (ia p).1 (ia p).2).val, hslot p⟩
  have hf : Function.Injective f := by
    intro p q hp
    have he := squareSlot_injective (Fin.ext (congrArg Subtype.val hp))
    apply Subtype.ext
    exact square_unique hg (hface p) (he.symm ▸ hface q)
  exact ⟨⟨f,hf⟩,fun p => ⟨(ia p).1,(ia p).2,rfl,hface p⟩⟩

theorem square_count {g : RealGame 3} (hg : g.FullyRegular) (b : Bool) :
    (squareLayer hg b).card ≤ if b then positiveSeats (signTable g).val
      else negativeSeats (signTable g).val := by
  obtain ⟨f,_⟩ := square_slot_assignment hg b
  have h := Fintype.card_le_of_injective f f.injective
  simpa only [Fintype.card_coe,slotCard] using h

theorem square_of_filled_slot {g : RealGame 3} (hg : g.FullyRegular) (b : Bool)
    (hfull : (squareLayer hg b).card = if b then positiveSeats (signTable g).val
      else negativeSeats (signTable g).val)
    (i : Fin 3) (a : Bool)
    (hslot : squareIndex (signTable g).val i.val (if a then 1 else 0) = some b) :
    ∃ p, g.NashOn (facet i a) p := by
  obtain ⟨f,hf⟩ := square_slot_assignment hg b
  have hs : Function.Surjective f := by
    by_contra h
    have hc := Fintype.card_lt_of_injective_not_surjective f f.injective h
    exact (not_lt_of_ge hfull.ge) (by simpa only [Fintype.card_coe,slotCard] using hc)
  let z : ↥((slotList (signTable g).val b).toFinset) :=
    ⟨(squareSlot i a).val, by
      have ha : (squareSlot i a).val % 2 = if a then 1 else 0 := by
        exact squareSlot_mod i a
      simp [slotList,(squareSlot i a).isLt,ha,hslot]⟩
  obtain ⟨p,hp⟩ := hs z
  obtain ⟨j,c,hj,hN⟩ := hf p
  have he : squareSlot i a = squareSlot j c :=
    Fin.ext ((congrArg Subtype.val hp).symm.trans hj)
  have he' : (i,a) = (j,c) := squareSlot_injective he
  rw [Prod.mk.inj he' |>.1, Prod.mk.inj he' |>.2]
  exact ⟨p.val,hN⟩

private theorem pure_sum {g : RealGame 3} (hg : g.FullyRegular) :
    ∑ p ∈ layer hg 0, g.equilibriumIndex p = (pureCount (signTable g).val : ℤ) := by
  have hone : (∑ _ ∈ layer hg 0, (1 : ℤ)) = ((layer hg 0).card : ℤ) := by simp
  rw [← pure_count hg, ← hone]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hn,hk⟩ := (mem_layer hg 0 p).mp hp
  obtain ⟨v,hs⟩ := face_zero (support p) hk
  have hf := hn.on_support
  rw [hs] at hf
  have he := point_on_vertex hf
  rw [he]
  exact pureIndex hg v (he ▸ hf)

private theorem squareLayer_compl {g : RealGame 3} (hg : g.FullyRegular) :
    (layer hg 2).filter (fun p => ¬g.equilibriumIndex p = 1) =
      squareLayer hg false := by
  ext p
  have h := Degree.orientation_eq_one_or_neg_one (Degree.jacobian (g.displacement clip) p)
  change g.equilibriumIndex p = 1 ∨ g.equilibriumIndex p = -1 at h
  rcases h with h | h <;> simp [squareLayer, h]

private theorem square_sum {g : RealGame 3} (hg : g.FullyRegular) :
    ∑ p ∈ layer hg 2, g.equilibriumIndex p =
      ((squareLayer hg true).card : ℤ) - (squareLayer hg false).card := by
  have hsum (b : Bool) :
      (∑ p ∈ squareLayer hg b, g.equilibriumIndex p) =
        (squareLayer hg b).card • (if b then (1 : ℤ) else -1) := by
    rw [← sum_const]
    apply sum_congr rfl
    intro p hp
    exact (mem_filter.mp hp).2
  rw [← sum_filter_add_sum_filter_not (p := fun p => g.equilibriumIndex p = 1),
    squareLayer_compl hg]
  change (∑ p ∈ squareLayer hg true, g.equilibriumIndex p) +
    (∑ p ∈ squareLayer hg false, g.equilibriumIndex p) = _
  rw [hsum true, hsum false]
  simp [sub_eq_add_neg]

theorem interior_slots {g : RealGame 3} (hg : g.FullyRegular) :
    ((layer hg 3).card, ∑ p ∈ layer hg 3, g.equilibriumIndex p) ∈ interiorOptions := by
  classical
  let P := layer hg 3
  have hP : ∀ p, p ∈ P ↔ g.NashOn (Face.full 3) p := by
    intro p
    simp only [P,mem_layer,face_three]
    exact ⟨fun ⟨hn,hs⟩ => hs ▸ hn.on_support, fun h => ⟨⟨_,h⟩,h.support_eq⟩⟩
  let e : P ≃ {p // g.NashOn (Face.full 3) p} := Equiv.subtypeEquivRight hP
  have hcard : P.card ≤ 2 := by
    have h := Nat.card_congr e
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
    exact h.trans_le (mixed_three_card_le_two hg)
  change (P.card, ∑ p ∈ P, g.equilibriumIndex p) ∈ interiorOptions
  rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega) with h | h | h
  · rw [Finset.card_eq_zero.mp h]
    simp [interiorOptions]
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h
    have he := Degree.orientation_eq_one_or_neg_one (Degree.jacobian (g.displacement clip) p)
    change g.equilibriumIndex p = 1 ∨ g.equilibriumIndex p = -1 at he
    rcases he with he | he <;> simp [hp,interiorOptions,he]
  · obtain ⟨p,q,hne,hpq⟩ := Finset.card_eq_two.mp h
    have hp := (hP p).mp (by simp [hpq])
    have hq := (hP q).mp (by simp [hpq])
    rw [hpq]
    simp [hne,interiorOptions,mixed_three_opposite hg hp hq hne]

noncomputable def localOutcome {g : RealGame 3} (hg : g.FullyRegular) : Outcome :=
  ⟨(squareLayer hg true).card, (squareLayer hg false).card, (layer hg 3).card,
    ∑ p ∈ layer hg 3, g.equilibriumIndex p⟩

theorem localOutcome_squares {g : RealGame 3} (hg : g.FullyRegular) :
    (localOutcome hg).squares = (layer hg 2).card := by
  have h := card_filter_add_card_filter_not (s := layer hg 2) (fun p => g.equilibriumIndex p = 1)
  rw [squareLayer_compl hg] at h
  simpa only [localOutcome, Outcome.squares, squareLayer, ite_true] using h

@[simp] theorem localOutcome_interior {g : RealGame 3} (hg : g.FullyRegular) :
    (localOutcome hg).interior = (layer hg 3).card := rfl

theorem localOutcome_valid {g : RealGame 3} (hg : g.FullyRegular) :
    localOutcome hg ∈ outcomes (signTable g).val := by
  have hs := equilibriumIndex_finset hg
  rw [sum_layers hg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    layer_one_empty hg, sum_empty, add_zero, pure_sum hg, square_sum hg] at hs
  unfold outcomes
  apply List.mem_flatMap.mpr
  refine ⟨(squareLayer hg true).card, List.mem_range.mpr (Nat.lt_succ_of_le (square_count hg true)), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(squareLayer hg false).card, List.mem_range.mpr (Nat.lt_succ_of_le (square_count hg false)), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨((layer hg 3).card, ∑ p ∈ layer hg 3, g.equilibriumIndex p), interior_slots hg, ?_⟩
  have he : (pureCount (signTable g).val : ℤ) + (squareLayer hg true).card -
      (squareLayer hg false).card + ∑ p ∈ layer hg 3, g.equilibriumIndex p = 1 := by linarith
  simp [he, localOutcome]

#print axioms localOutcome_valid

end NashBounds.Cube
