module

public import Mathlib.Tactic

@[expose] public section

/-! The local sign classification in Sections 3.1 and 3.3.
An orientation is stored as three rows of four bits. Within a row the
opponent actions are in binary order, with the lower-numbered opponent
in the low bit. -/

namespace NashBounds.Cube

def preferred (table vertex player : Nat) : Bool :=
  let opponents := (vertex % (2 ^ player)) + (vertex / (2 ^ (player + 1))) * (2 ^ player)
  table.testBit (4 * player + opponents)

def pureCount (table : Nat) : Nat :=
  ((List.range 8).filter fun v =>
    (List.range 3).all fun i => preferred table v i == v.testBit i).length

/-- The sign of the index of a possible square equilibrium. The result
is absent if an active edge fails to change sign or the fixed player has
no corner favoring its fixed action. -/
def squareIndex (table fixed action : Nat) : Option Bool :=
  let i := if fixed == 0 then 1 else 0
  let j := if fixed == 2 then 1 else 2
  let v := action * 2 ^ fixed
  let lhs := preferred table (v + 2 ^ j) i
  let rhs := preferred table (v + 2 ^ i) j
  if lhs == preferred table v i || rhs == preferred table v j then none
  else
    let corners := [v, v + 2 ^ i, v + 2 ^ j, v + 2 ^ i + 2 ^ j]
    if corners.any (fun w => preferred table w fixed == (action == 1)) then
      some (lhs != rhs)
    else none

def possibleSquares (table : Nat) : List Bool :=
  ((List.range 6).filterMap fun k => squareIndex table (k / 2) (k % 2))

def positiveSeats (table : Nat) : Nat := ((possibleSquares table).filter id).length
def negativeSeats (table : Nat) : Nat := ((possibleSquares table).filter (! ·)).length

structure Outcome where
  positive : Nat
  negative : Nat
  interior : Nat
  interiorIndex : Int
  deriving DecidableEq, Repr

def Outcome.squares (o : Outcome) : Nat := o.positive + o.negative

def weight (table : Nat) (o : Outcome) : Nat :=
  pureCount table + 2 * o.squares + 6 * o.interior

def interiorOptions : List (Nat × Int) := [(0,0), (1,1), (1,-1), (2,0)]

/-- Enumeration of counts allowed by the sign tests and index sum. -/
def outcomes (table : Nat) : List Outcome :=
  let h : Int := pureCount table
  (List.range (positiveSeats table + 1)).flatMap fun p =>
    (List.range (negativeSeats table + 1)).flatMap fun n =>
      interiorOptions.filterMap fun (m, s) =>
        if h + (p : Int) - n + s = 1 then some ⟨p,n,m,s⟩ else none

def checkerboard (table : Nat) : Bool :=
  (List.range 3).all fun i =>
    let row := (table / (16 ^ i)) % 16
    row == 6 || row == 9

def equalRows (table : Nat) : Bool :=
  table == 0x666 || table == 0x999

def outcomeOK (table : Nat) (o : Outcome) : Bool :=
  let h := pureCount table
  let w := weight table o
  w ≤ 22 && h + 2 * o.squares + 4 * o.interior ≤ 18 && o.interior ≤ 2 &&
  (w != 22 || (o.interior == 2 &&
     (if equalRows table then h == 4 && o.squares == 3
      else h == 0 && o.squares == 5)))

def tableOK (table : Nat) : Bool :=
  decide (pureCount table ≤ 4) && (outcomes table).all (outcomeOK table) &&
    ((outcomes table).any (fun o => weight table o == 22) == checkerboard table)

private def blockOK (block : Nat) : Bool :=
  (List.range 32).all fun k => tableOK (32 * block + k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem blocks (block : Nat) (h : block < 128) : blockOK block = true := by
  interval_cases block <;> decide +kernel

theorem allOrientations : ((List.range 4096).all tableOK) = true := by
  apply List.all_eq_true.mpr
  intro table ht
  have hb := blocks (table / 32) (by have := List.mem_range.mp ht; omega)
  have hs := List.all_eq_true.mp hb (table % 32) (List.mem_range.mpr (by omega))
  have h : 32 * (table / 32) + table % 32 = table := by omega
  rwa [h] at hs

theorem tableOK_of_lt {table : Nat} (h : table < 4096) : tableOK table = true :=
  List.all_eq_true.mp allOrientations table (List.mem_range.mpr h)

theorem outcomeOK_of_mem {table : Nat} {o : Outcome}
    (h : table < 4096) (ho : o ∈ outcomes table) : outcomeOK table o = true := by
  have h' := tableOK_of_lt h
  unfold tableOK at h'
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h').1).2 o ho

theorem tight_iff_checkerboard {table : Nat} (h : table < 4096) :
    (∃ o ∈ outcomes table, weight table o = 22) ↔ checkerboard table = true := by
  have h' := tableOK_of_lt h
  unfold tableOK at h'
  have he := (Bool.and_eq_true_iff.mp h').2
  rw [beq_iff_eq] at he
  rw [← he, List.any_eq_true]
  simp

theorem tightTables :
    (List.range 4096).filter (fun t => (outcomes t).any (fun o => weight t o == 22)) =
    [0x666, 0x669, 0x696, 0x699, 0x966, 0x969, 0x996, 0x999] := by
  calc
    _ = (List.range 4096).filter checkerboard := by
      apply List.filter_congr
      intro t ht
      have h' := tableOK_of_lt (List.mem_range.mp ht)
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h').2
    _ = _ := by decide +kernel

theorem pureCount_le_four {table : Nat} (h : table < 4096) :
    pureCount table ≤ 4 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (tableOK_of_lt h)).1).1

theorem outcome_index {table : Nat} {o : Outcome} (h : o ∈ outcomes table) :
    ((pureCount table : Int) + (o.positive : Int) - o.negative + o.interiorIndex = 1) ∧
    (o.interior = 2 → o.interiorIndex = 0) := by
  unfold outcomes at h
  obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨n, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨m, j⟩, hm, hj⟩ := List.mem_filterMap.mp h
  simp only at hj
  split at hj
  · rename_i hi
    have e := Option.some.inj hj
    subst o
    refine ⟨hi, ?_⟩
    simp [interiorOptions] at hm
    rcases hm with h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;> simp
  · contradiction

/-- A full-game face can retain only a subset of the equilibria of the
restriction. Its weighted count is at most 22, and weights 22 and 21
give the pure-count restrictions used in the defect argument. -/
theorem retained_counts {table : Nat} (ht : table < 4096)
    {o : Outcome} (ho : o ∈ outcomes table)
    {q₂ q₃ : Nat} (h₂ : q₂ ≤ o.squares) (h₃ : q₃ ≤ o.interior) :
    let w := pureCount table + 2*q₂ + 6*q₃
    w ≤ 22 ∧ (w = 22 → pureCount table = 0 ∨ pureCount table = 4) ∧
      (w = 21 → pureCount table = 1) := by
  intro w
  have hh₄ := pureCount_le_four ht
  have hi := outcome_index ho
  have hv := outcomeOK_of_mem ht ho
  simp only [outcomeOK, Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq] at hv
  obtain ⟨⟨⟨hw, hc⟩, hm⟩, hclass⟩ := hv
  have hweight : w ≤ weight table o := by
    dsimp [w, weight]
    omega
  refine ⟨hweight.trans hw, ?_, ?_⟩
  · intro he
    have hw' : weight table o = 22 := by omega
    rcases hclass with hn | htight
    · exact (hn hw').elim
    · by_cases heq : equalRows table = true
      · simp [heq] at htight
        exact Or.inr htight.2.1
      · have hne : equalRows table = false := Bool.eq_false_iff.mpr heq
        simp [hne] at htight
        exact Or.inl htight.2.1
  · intro he
    have hq₃ : q₃ = 2 := by dsimp [w] at he; omega
    have hm₂ : o.interior = 2 := by omega
    have hindex := hi.2 hm₂
    dsimp [w, Outcome.squares] at *
    omega

#print axioms allOrientations
#print axioms tightTables

end NashBounds.Cube
