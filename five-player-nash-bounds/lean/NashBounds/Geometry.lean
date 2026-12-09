module

public import NashBounds.Counting
public import NashBounds.Cube

@[expose] public section

/-! The finite geometry used when the total defect is at most six.
The four-cube is viewed as two three-cubes. Each crossing square is
the product of an edge of a three-cube with the interval between the
halves. The missing-square bound counts two incidences per square. -/

namespace NashBounds

open Finset

namespace Cube

theorem outcome_seats {table : Nat} {o : Outcome} (h : o ∈ outcomes table) :
    o.positive ≤ positiveSeats table ∧ o.negative ≤ negativeSeats table ∧
      o.interiorIndex ≤ 1 := by
  unfold outcomes at h
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨m,j⟩, hm, hj⟩ := List.mem_filterMap.mp h
  simp only at hj
  split at hj
  · have e := Option.some.inj hj
    subst o
    have hp' := List.mem_range.mp hp
    have hn' := List.mem_range.mp hn
    refine ⟨by simpa using (Nat.lt_succ_iff.mp hp'), by simpa using (Nat.lt_succ_iff.mp hn'), ?_⟩
    simp [interiorOptions] at hm
    rcases hm with h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;> simp
  · contradiction

/-- A three-face with all three parity constants equal loses at least
two of its six candidate squares. -/
theorem homogeneousSquares {table : Nat} {o : Outcome}
    (h : o ∈ outcomes table) (hs : equalRows table = true) : o.squares ≤ 4 := by
  have ht : table = 0x666 ∨ table = 0x999 := by simpa [equalRows] using hs
  have hh : pureCount table = 4 ∧ positiveSeats table = 0 := by
    rcases ht with rfl | rfl <;> decide
  have hi := (outcome_index h).1
  have hseats := outcome_seats h
  unfold Outcome.squares
  omega

/-- In a tight mixed-sign face, both negative candidate squares occur,
and none of the square or interior equilibria can be lost when passing
from the restriction to the full game. -/
theorem mixedTight {table : Nat} (ht : table < 4096) {o : Outcome}
    (ho : o ∈ outcomes table) (hm : equalRows table = false)
    {q₂ q₃ : Nat} (h₂ : q₂ ≤ o.squares) (h₃ : q₃ ≤ o.interior)
    (he : pureCount table + 2*q₂ + 6*q₃ = 22) :
    q₂ = o.squares ∧ q₃ = o.interior ∧ o.negative = 2 ∧ negativeSeats table = 2 := by
  have hv := outcomeOK_of_mem ht ho
  simp only [outcomeOK, Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq] at hv
  obtain ⟨⟨⟨hw, _⟩, _⟩, hclass⟩ := hv
  have hw' : weight table o = 22 := by unfold weight at *; omega
  have hno := hclass.resolve_left (fun h => h hw')
  have hcounts : o.interior = 2 ∧ pureCount table = 0 ∧ o.squares = 5 := by
    simpa [hm] using hno
  have hSi := outcome_index ho
  have hidx := hSi.2 hcounts.1
  have htn : table ∈ [0x666, 0x669, 0x696, 0x699, 0x966, 0x969, 0x996, 0x999] := by
    rw [← tightTables]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ht,
      List.any_eq_true.mpr ⟨o, ho, beq_iff_eq.mpr hw'⟩⟩
  have hneg : negativeSeats table = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htn
    rcases htn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | contradiction
  simp only [Outcome.squares, weight] at *
  omega

end Cube

def monochromatic (bits mask : Nat) : Bool :=
  (bits &&& mask) == 0 || (bits &&& mask) == mask

def threeCubeSquares : List Nat := [15, 51, 85, 170, 204, 240]
def threeCubeEdges : List Nat := [3, 5, 10, 12, 17, 34, 48, 68, 80, 136, 160, 192]

def squareCount (bits : Nat) : Nat :=
  (threeCubeSquares.filter fun mask => !monochromatic bits mask).length

def crosses (low high mask : Nat) : Bool :=
  !(((low &&& mask) == 0 && (high &&& mask) == 0) ||
    ((low &&& mask) == mask && (high &&& mask) == mask))

def crossingCount (low high : Nat) : Nat :=
  (threeCubeEdges.filter (crosses low high)).length

def halfOK (bits : Nat) : Bool :=
  (bits == 0 || bits == 255) ||
  (3 ≤ squareCount bits && 3 ≤ crossingCount bits 0 && 3 ≤ crossingCount bits 255)

private theorem allHalves : ((List.range 256).all halfOK) = true := by decide +kernel

theorem crossing_symm (low high : Nat) :
    crossingCount low high = crossingCount high low := by
  unfold crossingCount
  congr 2
  funext mask
  simp only [crosses, Bool.and_comm (x := (low &&& mask == 0)),
    Bool.and_comm (x := (low &&& mask == mask))]

theorem sixSquares {low high : Nat} (hlo : low < 256) (hhi : high < 256)
    (hzero : ¬ (low = 0 ∧ high = 0)) (hone : ¬ (low = 255 ∧ high = 255)) :
    6 ≤ squareCount low + squareCount high + crossingCount low high := by
  have hl := List.all_eq_true.mp allHalves low (List.mem_range.mpr hlo)
  have hh := List.all_eq_true.mp allHalves high (List.mem_range.mpr hhi)
  simp only [halfOK, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq,
    decide_eq_true_eq] at hl hh
  rcases hl with (rfl | rfl) | ⟨⟨hl, hl₀⟩, hl₁⟩
  · rcases hh with (rfl | rfl) | ⟨⟨hh, hh₀⟩, hh₁⟩
    · exact (hzero ⟨rfl,rfl⟩).elim
    · decide
    · rw [crossing_symm]
      omega
  · rcases hh with (rfl | rfl) | ⟨⟨hh, hh₀⟩, hh₁⟩
    · decide
    · exact (hone ⟨rfl,rfl⟩).elim
    · rw [crossing_symm]
      omega
  · rcases hh with (rfl | rfl) | ⟨⟨hh, hh₀⟩, hh₁⟩ <;> omega

theorem sixSquares_sharp : squareCount 1 + squareCount 0 + crossingCount 1 0 = 6 := by
  decide

/-- The extra bit on an incidence records which of the two negative
candidate squares in its mixed-sign face was missing. -/
theorem eightDefectiveFaces {Square : Type*} [DecidableEq Square]
    (missing : Finset Square) (defective : Finset ThreeFace)
    (whereMissing : Square × Fin 2 → ThreeFace × Fin 2)
    (hm : 8 ≤ missing.card)
    (into : Set.MapsTo whereMissing
      (↑(missing ×ˢ (univ : Finset (Fin 2))) : Set (Square × Fin 2))
      (↑(defective ×ˢ (univ : Finset (Fin 2))) : Set (ThreeFace × Fin 2)))
    (inj : Set.InjOn whereMissing (↑(missing ×ˢ (univ : Finset (Fin 2))) : Set (Square × Fin 2))) :
    8 ≤ defective.card := by
  have h := card_le_card_of_injOn whereMissing into inj
  simp only [card_product, card_univ, Fintype.card_fin] at h
  omega

/-- A mixed-sign three-face is indexed by its freed outsider, the
action of its other outsider, and the fixed member and action in the
original triple. The last pair has six possibilities. -/
abbrev MixedFace := Fin 2 × Fin 2 × Fin 6

/-- Index the two chosen missing squares in each of the four faces of
the original triple by the two outside actions and a choice bit. -/
abbrev ChosenSquare := Fin 2 × Fin 2 × Fin 2

def neighbor (chosen : Fin 2 → Fin 2 → Fin 2 → Fin 6)
    (s : ChosenSquare) (d : Fin 2) : MixedFace :=
  (d, if d = 0 then s.2.1 else s.1, chosen s.1 s.2.1 s.2.2)

theorem missingSquareIncidence (b : BoundaryCounts)
    (chosen : Fin 2 → Fin 2 → Fin 2 → Fin 6)
    (distinct : ∀ i j, Function.Injective (chosen i j))
    (asFace : MixedFace → ThreeFace) (embeds : Function.Injective asFace)
    (defect : ∀ s d, asFace (neighbor chosen s d) ∈ b.defective) :
    8 ≤ b.defective.card := by
  let incidence (p : ChosenSquare × Fin 2) : ThreeFace × Fin 2 :=
    (asFace (neighbor chosen p.1 p.2), if p.2 = 0 then p.1.1 else p.1.2.1)
  have hinj : Function.Injective incidence := by
    rintro ⟨⟨a,b,c⟩,d⟩ ⟨⟨a',b',c'⟩,d'⟩ h
    have he := embeds (congrArg Prod.fst h)
    have hd : d = d' := congrArg Prod.fst he
    subst d'
    have hfixed := congrArg (fun f : MixedFace => f.2.1) he
    have hfree := congrArg Prod.snd h
    have hslot : chosen a b c = chosen a' b' c' :=
      congrArg (fun f : MixedFace => f.2.2) he
    by_cases hz : d = 0
    · have hb : b = b' := by simpa [neighbor, hz] using hfixed
      have ha : a = a' := by simpa [incidence, hz] using hfree
      subst a'
      subst b'
      have hc := distinct a b hslot
      subst c'
      rfl
    · have ha : a = a' := by simpa [neighbor, hz] using hfixed
      have hb : b = b' := by simpa [incidence, hz] using hfree
      subst a'
      subst b'
      have hc := distinct a b hslot
      subst c'
      rfl
  exact eightDefectiveFaces (univ : Finset ChosenSquare) b.defective incidence
    (by decide) (fun p _ => mem_product.mpr ⟨defect p.1 p.2, mem_univ _⟩) hinj.injOn

theorem extremeSplit (a : Fin 6) (ha : a.val ≤ 1 ∨ 4 ≤ a.val) :
    16 * vertexDefect a + 16 * vertexDefect ⟨5-a.val, by omega⟩ = 48 := by
  fin_cases a <;> first | decide | (exfalso; exact (by decide : ¬ _) ha)

/-- The geometry hypotheses expose the incidences used in the two
branches of the paper. For a nonconstant row, the nonconstant
opponent squares inject into the defective three-faces. For homogeneous
rows with a 2+3 split, the missing incidences inject into the two
negative-square slots of the mixed-sign faces. -/
inductive DefectGeometry (b : BoundaryCounts) : Prop where
  | nonconstant (lo hi : Nat) (hlo : lo < 256) (hhi : hi < 256)
      (hz : ¬ (lo = 0 ∧ hi = 0)) (ho : ¬ (lo = 255 ∧ hi = 255))
      (embed : Fin (squareCount lo + squareCount hi + crossingCount lo hi) → ThreeFace)
      (inside : ∀ k, embed k ∈ b.defective) (inj : Function.Injective embed)
  | extreme (a : Fin 6) (split : a.val ≤ 1 ∨ 4 ≤ a.val)
      (distribution : (∑ v, vertexDefect (b.degree v)) =
        16 * vertexDefect a + 16 * vertexDefect ⟨5-a.val, by omega⟩)
  | mixed (chosen : Fin 2 → Fin 2 → Fin 2 → Fin 6)
      (distinct : ∀ i j, Function.Injective (chosen i j))
      (asFace : MixedFace → ThreeFace) (embeds : Function.Injective asFace)
      (defect : ∀ s d, asFace (neighbor chosen s d) ∈ b.defective)

theorem DefectGeometry.enough {b : BoundaryCounts} (geo : DefectGeometry b) :
    6 ≤ b.defective.card ∨ 6 < ∑ v, vertexDefect (b.degree v) := by
  cases geo with
  | nonconstant lo hi hlo hhi hz ho embed inside inj =>
    left
    have hb := card_le_card_of_injOn (s := univ) (t := b.defective) embed
      (fun k _ => inside k) inj.injOn
    simp only [card_univ, Fintype.card_fin] at hb
    exact (sixSquares hlo hhi hz ho).trans hb
  | extreme a split distribution =>
    right
    rw [distribution, extremeSplit a split]
    decide
  | mixed chosen distinct asFace embeds defect =>
    left
    exact (by decide : 6 ≤ 8).trans (missingSquareIncidence b chosen distinct asFace embeds defect)

/-- A three-face contributes full-game equilibria by retaining some of
the equilibria of its restriction. The restriction is supplied by its
sign table and one outcome of the local index-sum calculation. -/
def RealizedFaces (b : BoundaryCounts) : Prop :=
  ∀ f, ∃ (table : Fin 4096) (o : Cube.Outcome) (q₂ q₃ : Nat),
    o ∈ Cube.outcomes table.val ∧ b.pure f = (Cube.pureCount table.val : ℤ) ∧
      b.squares f = q₂ ∧ b.interiors f = q₃ ∧ q₂ ≤ o.squares ∧ q₃ ≤ o.interior

theorem RealizedFaces.incidences {b : BoundaryCounts} (hf : RealizedFaces b)
    (layers : LayerIncidences b) : Incidences b := by
  have localBounds (f : ThreeFace) :
      let w := b.pure f + 2*b.squares f + 6*b.interiors f
      w ≤ 22 ∧ (w = 22 → b.pure f = 0 ∨ b.pure f = 4) ∧
        (w = 21 → b.pure f = 1) := by
    obtain ⟨t, o, q₂, q₃, ho, hp, eq₂, eq₃, h₂, h₃⟩ := hf f
    have hh := Cube.retained_counts t.isLt ho h₂ h₃
    dsimp at hh ⊢
    rw [hp, eq₂, eq₃]
    omega
  exact ⟨layers, fun f => (localBounds f).1, fun f => (localBounds f).2.1, fun f => (localBounds f).2.2⟩

theorem upperBoundary {b : BoundaryCounts} (layers : LayerIncidences b)
    (faces : RealizedFaces b) (geo : DefectGeometry b) :
    b.total ≤ 142 :=
  b.atMost142 (faces.incidences layers) geo.enough

theorem upperTotal {b : BoundaryCounts} (layers : LayerIncidences b)
    (faces : RealizedFaces b) (geo : DefectGeometry b)
    {n₄ n₅ : ℤ} (h₄ : n₄ ≤ 90) (h₅ : n₅ ≤ 44)
    (hodd : (b.total + n₄ + n₅) % 2 = 1) :
    b.total + n₄ + n₅ ≤ 275 :=
  b.atMost275 (faces.incidences layers) geo.enough h₄ h₅ hodd

#print axioms sixSquares
#print axioms upperBoundary
#print axioms upperTotal

end NashBounds
