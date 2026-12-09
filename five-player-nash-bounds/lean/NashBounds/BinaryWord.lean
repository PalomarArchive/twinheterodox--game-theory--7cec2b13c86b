module

public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The bit encodings used by the finite cube enumeration. -/

namespace NashBounds.BinaryWord

def pack : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _+1, v => Nat.bit (v 0) (pack (Fin.tail v))

theorem pack_lt {n : Nat} (v : Fin n → Bool) : pack v < 2^n := by
  induction n with
  | zero => change 0 < 2^0; decide
  | succ n ih =>
    rw [pack, pow_succ, Nat.mul_comm]
    have he : Nat.bit false (2^n) = 2 * 2^n := by simp [Nat.bit]
    rw [← he]
    exact Nat.bit_lt_bit _ _ (ih (Fin.tail v))

theorem testBit_pack {n : Nat} (v : Fin n → Bool) (i : Fin n) : (pack v).testBit i = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · exact Nat.testBit_bit_zero _ _
    · intro j
      rw [pack]
      exact (Nat.testBit_bit_succ j.val _ _).trans (ih (Fin.tail v) j)

def encode {n : Nat} (v : Fin n → Bool) : Fin (2^n) := ⟨pack v,pack_lt v⟩

def decode {n : Nat} (w : Fin (2^n)) : Fin n → Bool := fun i => w.val.testBit i

@[simp] theorem decode_encode {n : Nat} (v : Fin n → Bool) : decode (encode v) = v :=
  funext (testBit_pack v)

@[simp] theorem encode_decode {n : Nat} (w : Fin (2^n)) : encode (decode w) = w := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact testBit_pack (decode w) ⟨i,hi⟩
  · have he : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    exact (Nat.testBit_eq_false_of_lt ((encode (decode w)).isLt.trans_le he)).trans
      (Nat.testBit_eq_false_of_lt (w.isLt.trans_le he)).symm

def equiv (n : Nat) : (Fin n → Bool) ≃ Fin (2^n) :=
  ⟨encode,decode,decode_encode,encode_decode⟩

end NashBounds.BinaryWord
