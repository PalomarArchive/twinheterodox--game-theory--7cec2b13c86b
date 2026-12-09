module

public import NashBounds.ParitySigns
public import Mathlib.Order.Fin.SuccAboveOrderIso

@[expose] public section

/-! The squares of the opponent four-cube, represented by masks
in its two halves. A square with both adjusted signs makes the
corresponding three-face defective. -/

namespace NashBounds

open Finset
open scoped BigOperators

namespace OpponentSquares

abbrev Mask := Fin 256

def upperBits (i : Fin 3) : Nat := ![170,204,240] i

def baseFace (m : Mask) : Face 3 := fun i =>
  let h := m.val &&& upperBits i
  if h = 0 then some false else if h = m.val then some true else none

def squareFace (m : Mask) (side : Option Bool) : Face 4 :=
  Fin.lastCases side (baseFace m)

def sideVertex (b : Bool) (v : Fin 8) : Fin 4 → Bool :=
  Fin.lastCases b (BinaryWord.decode (n := 3) v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem face_bits :
    ∀ (m : Mask) (s : Option Bool) (b : Bool) (v : Fin 8),
      (m.val ∈ (if s.isSome then threeCubeSquares else threeCubeEdges)) →
      ((Face.vertex (sideVertex b v)).Refines (squareFace m s) ↔
        m.val.testBit v.val = true ∧ (s = none ∨ s = some b)) := by
  decide +kernel

private theorem square_free :
    ∀ (m : Mask) (s : Option Bool),
      m.val ∈ (if s.isSome then threeCubeSquares else threeCubeEdges) →
      (squareFace m s).free.card = 2 := by
  decide +kernel

private theorem square_face_inj
    {m₁ m₂ : Mask} {s₁ s₂ : Option Bool}
    (h₁ : m₁.val ∈ (if s₁.isSome then threeCubeSquares else threeCubeEdges))
    (h₂ : m₂.val ∈ (if s₂.isSome then threeCubeSquares else threeCubeEdges))
    (he : squareFace m₁ s₁ = squareFace m₂ s₂) :
    s₁ = s₂ ∧ m₁ = m₂ := by
  have hs : s₁ = s₂ := by
    have h := congrFun he (Fin.last 3)
    simpa only [squareFace, Fin.lastCases_last] using h
  subst s₂
  refine ⟨rfl, ?_⟩
  apply (BinaryWord.equiv 8).symm.injective
  funext v
  let b := s₁.getD false
  have hb : s₁ = none ∨ s₁ = some b := by cases s₁ <;> simp [b]
  have h := face_bits m₁ s₁ b v h₁
  rw [he,face_bits m₂ s₁ b v h₂] at h
  simp only [hb, and_true] at h
  simpa only [BinaryWord.equiv, Equiv.coe_fn_symm_mk, BinaryWord.decode] using
    (Bool.eq_iff_iff.mpr h.symm)

noncomputable def opponentLabel (i : Fin 5) : Fin 4 ≃ Opponent i :=
  (Fin.succAboveOrderIso i).toEquiv.trans (Equiv.subtypeEquivRight (fun j => by simp))

noncomputable def liftFace (i : Fin 5) (s : Face 4) : Face 5 :=
  fun j => if h : j ≠ i then s ((opponentLabel i).symm ⟨j,h⟩) else none

noncomputable def liftVertex (i : Fin 5) (w : Fin 4 → Bool) : Fin 5 → Bool :=
  fun j => if h : j ≠ i then w ((opponentLabel i).symm ⟨j,h⟩) else false

theorem liftFace_injective (i : Fin 5) : Function.Injective (liftFace i) := by
  intro s t h
  funext j
  have he := congrFun h ((opponentLabel i j).val)
  simpa [liftFace,(opponentLabel i j).property] using he

private theorem liftFace_free_card (i : Fin 5) (s : Face 4) :
    (liftFace i s).free.card = s.free.card + 1 := by
  let f (j : Fin 4) := (opponentLabel i j).val
  have hf : Function.Injective f := Subtype.val_injective.comp (opponentLabel i).injective
  have hnot : i ∉ s.free.image f := by
    rintro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    exact (opponentLabel i j).property he
  have he : (liftFace i s).free = insert i (s.free.image f) := by
    ext j
    rw [Face.mem_free,mem_insert]
    by_cases hj : j = i
    · simp [liftFace,hj]
    · rw [or_iff_right hj]
      let k := (opponentLabel i).symm ⟨j,hj⟩
      have hk : f k = j := congrArg Subtype.val ((opponentLabel i).apply_symm_apply ⟨j,hj⟩)
      rw [mem_image]
      refine ⟨fun h => ⟨k,Face.mem_free.mpr (by simpa [liftFace,hj,k] using h),hk⟩,?_⟩
      rintro ⟨l,hl,he⟩
      have hkl : l = k := hf (he.trans hk.symm)
      subst l
      simpa [liftFace,hj,k] using Face.mem_free.mp hl
  rw [he,card_insert_of_notMem hnot,card_image_of_injective _ hf]

theorem liftVertex_refines {i : Fin 5} {s : Face 4} {w : Fin 4 → Bool}
    (h : (Face.vertex w).Refines s) :
    (Face.vertex (liftVertex i w)).Refines (liftFace i s) := by
  intro j a hj
  by_cases he : j ≠ i
  · simpa only [Face.vertex, liftVertex, dite_eq_left he] using
      h ((opponentLabel i).symm ⟨j,he⟩) a (by simpa only [liftFace,dite_eq_left he] using hj)
  · simp [liftFace,he] at hj

theorem liftFace_move_free (i : Fin 5) (s : Face 4) : liftFace i s i = none := by
  simp [liftFace]

private theorem parity_ignores_own :
    ∀ (v : Fin 5 → Bool) (i : Fin 5),
      Bool.xor (cornerParity (Function.update v i false)) (Function.update v i false i) =
        Bool.xor (cornerParity v) (v i) := by
  decide +kernel

theorem adjustedSign_lift {g : RealGame 5} (i : Fin 5) (v : Fin 5 → Bool) :
    g.adjustedSign i (liftVertex i (fun j => v (opponentLabel i j).val)) =
      g.adjustedSign i v := by
  have hv : liftVertex i (fun j => v (opponentLabel i j).val) = Function.update v i false := by
    funext j
    by_cases h : j = i
    · subst j
      simp [liftVertex]
    · simp [h,liftVertex,Function.update_of_ne]
  rw [hv, RealGame.adjustedSign, RealGame.adjustedSign, parity_ignores_own]
  have hw : (fun j : Opponent i => Function.update v i false j.val) =
      fun j => v j.val :=
    funext fun j => Function.update_of_ne j.property _ _
  rw [hw]

def halfWord (color : (Fin 4 → Bool) → Bool) (b : Bool) : Mask :=
  BinaryWord.encode (n := 8) (fun v => color (sideVertex b v))

@[simp] theorem halfWord_bit (color : (Fin 4 → Bool) → Bool) (b : Bool) (v : Fin 8) :
    (halfWord color b).val.testBit v.val = color (sideVertex b v) :=
  BinaryWord.testBit_pack (fun j => color (sideVertex b j)) v

theorem sideVertex_all (w : Fin 4 → Bool) :
    sideVertex (w (Fin.last 3)) (BinaryWord.encode (fun i => w i.castSucc)) = w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.lastCases (w (Fin.last 3)) (BinaryWord.decode (n := 3)
      (BinaryWord.encode fun j => w j.castSucc)) (Fin.last 3) = w (Fin.last 3)
    exact Fin.lastCases_last
  · simp [sideVertex]

private theorem halfWord_of_constant (color : (Fin 4 → Bool) → Bool) (a : Bool)
    (h : ∀ v, color v = a) (b : Bool) : (halfWord color b).val = if a then 255 else 0 := by
  unfold halfWord
  simp_rw [h]
  cases a <;> decide +kernel

private theorem constant_of_halfWords (color : (Fin 4 → Bool) → Bool) (a : Bool)
    (h : ∀ b, (halfWord color b).val = if a then 255 else 0) :
    ∀ v, color v = a := by
  intro v
  let u := BinaryWord.encode (fun i : Fin 3 => v i.castSucc)
  have he := halfWord_bit color (v (Fin.last 3)) u
  rw [sideVertex_all, h] at he
  have H : ∀ (a : Bool) (z : Fin 8), (if a then 255 else 0 : Nat).testBit z.val = a := by
    decide +kernel
  have hr := H a u
  exact he.symm.trans hr

private def halfBad (bits mask : Nat) : Bool := !monochromatic bits mask

private def masks (s : Option Bool) : List Nat :=
  if s.isSome then threeCubeSquares else threeCubeEdges

private def badMasks (color : (Fin 4 → Bool) → Bool) (s : Option Bool) : List Nat :=
  (masks s).filter fun m => match s with
    | some b => halfBad (halfWord color b).val m
    | none => crosses (halfWord color false).val (halfWord color true).val m

private theorem badMasks_lt {color : (Fin 4 → Bool) → Bool} {s : Option Bool} {m : Nat}
    (h : m ∈ badMasks color s) : m < 256 := by
  have h' := (List.mem_filter.mp h).1
  cases s <;> simp [masks,threeCubeSquares,threeCubeEdges] at h' <;> omega

private theorem badMasks_nodup (color : (Fin 4 → Bool) → Bool) (s : Option Bool) :
    (badMasks color s).Nodup := by
  apply List.Nodup.filter
  have h : ∀ s : Option Bool, (masks s).Nodup := by decide +kernel
  exact h s

private theorem and_mask_eq (m bits : Mask) (a : Bool)
    (h : ∀ v : Fin 8, m.val.testBit v.val = true → bits.val.testBit v.val = a) :
    bits.val &&& m.val = if a then m.val else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 8
  · cases hm : m.val.testBit i
    · cases a <;> simp [hm]
    · have hb := h ⟨i,hi⟩ hm
      cases a <;> simp [hb,hm]
  · have hm := Nat.testBit_eq_false_of_lt
      (m.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 8 ≤ i)))
    cases a <;> simp [hm]

private theorem badMasks_nonconstant (color : (Fin 4 → Bool) → Bool)
    {s : Option Bool} {m : Nat} (hm : m ∈ badMasks color s) :
    ¬ ∃ a, ∀ w, (Face.vertex w).Refines (squareFace ⟨m,badMasks_lt hm⟩ s) → color w = a := by
  rintro ⟨a,ha⟩
  let M : Mask := ⟨m,badMasks_lt hm⟩
  have hmem := (List.mem_filter.mp hm).1
  have hhalf (b : Bool) (hb : s = none ∨ s = some b) :
      (halfWord color b).val &&& M.val = if a then M.val else 0 := by
    apply and_mask_eq M _ a
    intro v hv
    rw [halfWord_bit]
    exact ha _ ((face_bits M s b v hmem).mpr ⟨hv,hb⟩)
  have hbad := (List.mem_filter.mp hm).2
  change m ∈ masks s at hmem
  cases s with
  | none =>
    have h0 := hhalf false (Or.inl rfl)
    have h1 := hhalf true (Or.inl rfl)
    change crosses (halfWord color false).val (halfWord color true).val M.val = true at hbad
    cases a <;> simp [crosses,h0,h1] at hbad
  | some b =>
    have hb := hhalf b (Or.inr rfl)
    change halfBad (halfWord color b).val M.val = true at hbad
    cases a <;> simp [halfBad,monochromatic,hb] at hbad

theorem six_defects {g : RealGame 5} (hg : g.FullyRegular) (i : Fin 5)
    (hn : ¬ ∃ a, ∀ v, g.adjustedSign i v = a) :
    6 ≤ (RealGame.fiveCounts hg).defective.card := by
  classical
  let color (w : Fin 4 → Bool) := g.adjustedSign i (liftVertex i w)
  have hnot (a : Bool) :
      ¬ ∀ b, (halfWord color b).val = if a then 255 else 0 := by
    intro he
    apply hn
    refine ⟨a, fun v => ?_⟩
    have h := constant_of_halfWords color a he (fun j => v (opponentLabel i j).val)
    exact (adjustedSign_lift i v).symm.trans h
  have h₀ : ¬ ((halfWord color false).val = 0 ∧ (halfWord color true).val = 0) := by
    rintro ⟨h0,h1⟩
    exact hnot false (fun b => by cases b <;> assumption)
  have h₁ : ¬ ((halfWord color false).val = 255 ∧ (halfWord color true).val = 255) := by
    rintro ⟨h0,h1⟩
    exact hnot true (fun b => by cases b <;> assumption)
  let S := Σ s : Option Bool, ↥((badMasks color s).toFinset)
  have hS : 6 ≤ Fintype.card S := by
    have hh := sixSquares (halfWord color false).isLt (halfWord color true).isLt h₀ h₁
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe, List.toFinset_card_of_nodup (badMasks_nodup color _),
      Fintype.sum_option, Fintype.sum_bool]
    change 6 ≤ crossingCount (halfWord color false).val (halfWord color true).val +
      (squareCount (halfWord color true).val + squareCount (halfWord color false).val)
    omega
  let square (s : S) := squareFace ⟨s.2.val,badMasks_lt (List.mem_toFinset.mp s.2.property)⟩ s.1
  have hmem (s : S) := (List.mem_filter.mp (List.mem_toFinset.mp s.2.property)).1
  let t (s : S) : RealGame.ThreeFace 5 :=
    ⟨liftFace i (square s), by rw [liftFace_free_card, square_free _ _ (hmem s)]⟩
  have hdef (s : S) : RealGame.threeFaceLabel (t s) ∈ (RealGame.fiveCounts hg).defective := by
    by_contra he
    let j : (t s).val.Mixer := ⟨i,liftFace_move_free i (square s)⟩
    obtain ⟨a,ha⟩ := RealGame.tight_adjusted_const hg (t s) he j
    exact badMasks_nonconstant color (List.mem_toFinset.mp s.2.property)
      ⟨a,fun w hw => ha (liftVertex i w) (liftVertex_refines hw)⟩
  let f (s : S) : ↥(RealGame.fiveCounts hg).defective := ⟨RealGame.threeFaceLabel (t s),hdef s⟩
  have hf : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have ht := RealGame.threeFaceLabel.injective (congrArg Subtype.val h)
    have he := liftFace_injective i (congrArg Subtype.val ht)
    obtain ⟨hab,hm⟩ := square_face_inj (hmem ⟨a,x⟩) (hmem ⟨b,y⟩) he
    change a = b at hab
    subst b
    have hxy : x = y := Subtype.ext (congrArg Fin.val hm)
    subst y
    rfl
  exact hS.trans (by simpa using Fintype.card_le_of_injective f hf)

end OpponentSquares
end NashBounds
