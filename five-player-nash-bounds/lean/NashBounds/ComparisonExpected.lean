module

public import NashBounds.ComparisonData

@[expose] public section

/-! Per-face count certificates in ternary face order. The values
are checked by elimination before they are used in any theorem. -/

namespace NashBounds.Comparison

open scoped BigOperators

def decodeFace (f : Fin 243) : Support := fun i =>
  let d := (f.val/3^i.val)%3
  if d = 2 then none else some (decide (d = 1))

def encodeNat (s : Support) : Nat :=
  ∑ i : Player, (match s i with | none => 2 | some false => 0 | some true => 1)*3^i.val

theorem encode_lt : ∀ s : Support, encodeNat s < 243 := by
  decide +kernel

def encodeFace (s : Support) : Fin 243 := ⟨encodeNat s,encode_lt s⟩

theorem decode_encode : ∀ s : Support, decodeFace (encodeFace s) = s := by
  decide +kernel

theorem encode_decode : ∀ f : Fin 243, encodeFace (decodeFace f) = f := by
  decide +kernel

def indexedFaces : Fin 243 ≃ Face 5 := ⟨decodeFace,encodeFace,encode_decode,decode_encode⟩

def expected189 : Vector Nat 243 :=
  #v[0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1,
  1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1,
  0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 2,
  1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1,
  0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1,
  0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 7,
  0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 2,
  0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 7,
  1, 0, 2, 0, 1, 1, 1, 1, 5, 0, 1, 1, 1, 0, 1, 1, 1, 7, 1, 1, 2, 1, 1, 7, 2, 7, 44]

def expectedBoundary : Vector Nat 243 :=
  #v[0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1,
  1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1,
  0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 2,
  1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1,
  0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1,
  0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 2, 7,
  0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 9,
  0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 7,
  1, 0, 1, 0, 1, 1, 1, 1, 7, 0, 1, 1, 1, 0, 1, 1, 1, 7, 1, 1, 2, 1, 1, 7, 2, 7, 27]

def comparisonBlock (G : Input) (counts : Vector Nat 243) (block : Nat) : Bool :=
  (List.range 9).all fun j =>
    if h : 9*block+j < 243 then
      decide (certifiedCount G (decodeFace ⟨9*block+j,h⟩) = some (counts.get ⟨9*block+j,h⟩))
    else true

theorem comparison_checked {G : Input} {counts : Vector Nat 243}
    (h : ∀ k, k < 27 → comparisonBlock G counts k = true) (f : Fin 243) :
    certifiedCount G (decodeFace f) = some (counts.get f) := by
  have hblock := h (f.val/9) (by have := f.isLt; omega)
  have hk := List.all_eq_true.mp hblock (f.val%9) (List.mem_range.mpr (by omega))
  have he : 9*(f.val/9)+f.val%9 = f.val := by omega
  simp only [he,dite_eq_left f.isLt] at hk
  exact of_decide_eq_true hk

end NashBounds.Comparison
