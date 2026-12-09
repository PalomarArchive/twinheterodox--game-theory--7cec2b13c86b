module

public import NashBounds.FiveCounts

@[expose] public section

/-! A parity-adjusted preferred action is constant on the local
opponent square of each active player in a tight restriction. -/

namespace NashBounds

open Finset
open scoped BigOperators

/-- The parity of the number of action-1 coordinates. -/
def cornerParity (v : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin n, if v i then (1 : Nat) else 0) % 2 = 1)

namespace Cube

def parityTable (c : Fin 3 → Bool) : Fin 4096 :=
  BinaryWord.encode (n := 12) fun k =>
    let i : Fin 3 := ⟨k.val/4, by have := k.isLt; omega⟩
    Bool.xor (c i) (Bool.xor ((k.val % 4).testBit 0) ((k.val % 4).testBit 1))

theorem parity_preferred :
    ∀ (c : Fin 3 → Bool) (v : Fin 8) (i : Fin 3),
      preferred (parityTable c).val v.val i.val =
        Bool.xor (c i) (Bool.xor (cornerParity (BinaryWord.decode (n := 3) v)) (BinaryWord.decode v i)) := by
  decide +kernel

private theorem parity_tables_match :
    ∀ t : Fin 4096, t.val ∈ [0x666,0x669,0x696,0x699,0x966,0x969,0x996,0x999] →
      ∃ c : Fin 3 → Bool, t = parityTable c := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with ht|ht|ht|ht|ht|ht|ht|ht
  all_goals
    first
    | have h : t = ⟨0x666, by decide⟩ := Fin.ext ht
      rw [h]
      decide +kernel
    | have h : t = ⟨0x669, by decide⟩ := Fin.ext ht
      rw [h]
      decide +kernel
    | have h : t = ⟨0x696, by decide⟩ := Fin.ext ht
      rw [h]
      decide +kernel
    | have h : t = ⟨0x699, by decide⟩ := Fin.ext ht
      rw [h]
      decide +kernel
    | have h : t = ⟨0x966, by decide⟩ := Fin.ext ht
      rw [h]
      decide +kernel
    | have h : t = ⟨0x969, by decide⟩ := Fin.ext ht
      rw [h]
      decide +kernel
    | have h : t = ⟨0x996, by decide⟩ := Fin.ext ht
      rw [h]
      decide +kernel
    | have h : t = ⟨0x999, by decide⟩ := Fin.ext ht
      rw [h]
      decide +kernel

theorem checkerboard_parityTable (t : Fin 4096) (ht : checkerboard t.val = true) :
    ∃ c : Fin 3 → Bool, t = parityTable c := by
  apply parity_tables_match
  rw [← tightTables]
  obtain ⟨o,ho,he⟩ := (tight_iff_checkerboard t.isLt).mpr ht
  exact List.mem_filter.mpr ⟨List.mem_range.mpr t.isLt,
    List.any_eq_true.mpr ⟨o,ho,beq_iff_eq.mpr he⟩⟩

private theorem preferred_reads_all :
    ∀ k : Fin 12, ∃ (v : Fin 8) (i : Fin 3), k.val = 4*i.val + opponentIndex v i := by
  decide +kernel

theorem preferred_ext {t u : Fin 4096}
    (h : ∀ (v : Fin 8) (i : Fin 3), preferred t.val v.val i.val = preferred u.val v.val i.val) :
    t = u := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 12
  · obtain ⟨v,i,he⟩ := preferred_reads_all ⟨k,hk⟩
    change k = _ at he
    rw [he]
    exact h v i
  · have hpow : 4096 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 12 ≤ k)
    rw [Nat.testBit_eq_false_of_lt (t.isLt.trans_le hpow),
      Nat.testBit_eq_false_of_lt (u.isLt.trans_le hpow)]

theorem parityTable_equalRows :
    ∀ c : Fin 3 → Bool, equalRows (parityTable c).val = true ↔ ∀ i j, c i = c j := by
  decide +kernel

theorem parityTable_square :
    ∀ (c : Fin 3 → Bool) (i : Fin 3) (a : Fin 2),
      squareIndex (parityTable c).val i.val a.val =
        some (c (if i = 0 then 1 else 0) != c (if i = 2 then 1 else 2)) := by
  decide +kernel

end Cube

namespace Face

def fixedParity (t : Face n) : Bool :=
  cornerParity (fun i => (t i).getD false)

theorem corner_parity (t : Face n) (e : Fin k ≃ t.Mixer) (w : Fin k → Bool) :
    cornerParity (corner t e w) = Bool.xor (cornerParity w) (fixedParity t) := by
  classical
  let bit : Bool → ℕ := fun b => if b then 1 else 0
  have hb (i : Fin n) :
      bit (corner t e w i) =
        (if hi : t i = none then bit (w (e.symm ⟨i,hi⟩)) else 0) +
          bit ((t i).getD false) := by
    by_cases hi : t i = none
    · have hfalse : (t i).getD false = false := by simp [hi]
      simp only [corner, dite_eq_left hi, hfalse, bit, Bool.false_eq_true, ite_false, add_zero]
    · simp only [corner, dite_eq_right hi, zero_add]
  let f (i : Fin n) := if hi : t i = none then bit (w (e.symm ⟨i,hi⟩)) else 0
  have hsum : (∑ i : Fin n, f i) =
      ∑ j : Fin k, bit (w j) := by
    calc
      _ = ∑ i ∈ univ.filter (fun i : Fin n => t i = none), f i := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i hi
        by_cases h : t i = none <;> simp [f,h]
      _ = ∑ i : t.Mixer, f i.val :=
        Finset.sum_subtype _ (fun i => by simp) f
      _ = ∑ i : t.Mixer, bit (w (e.symm i)) := by
        apply sum_congr rfl
        intro i _
        simp only [f, dite_eq_left i.property]
      _ = _ := Equiv.sum_comp e.symm (fun j => bit (w j))
  have he : (∑ i : Fin n, bit (corner t e w i)) =
      (∑ j : Fin k, bit (w j)) + ∑ i : Fin n, bit ((t i).getD false) := by
    simp_rw [hb]
    rw [sum_add_distrib, hsum]
  change decide ((∑ i : Fin n, bit (corner t e w i)) % 2 = 1) =
    Bool.xor (decide ((∑ j : Fin k, bit (w j)) % 2 = 1))
      (decide ((∑ i : Fin n, bit ((t i).getD false)) % 2 = 1))
  rw [he]
  generalize (∑ j : Fin k, bit (w j)) = a
  generalize (∑ i : Fin n, bit ((t i).getD false)) = b
  by_cases h₁ : a%2=1 <;> by_cases h₂ : b%2=1 <;> simp [h₁,h₂] <;> omega

end Face

namespace RealGame

noncomputable def adjustedSign (g : RealGame n) (i : Fin n) (v : Fin n → Bool) : Bool :=
  Bool.xor (g.preferredAction i (fun j => v j.val)) (Bool.xor (cornerParity v) (v i))

theorem preferred_threeCorner (g : RealGame n) (t : ThreeFace n) (v : Fin 8) (i : Fin 3) :
    let e := t.val.numberMixers t.property
    let w := Face.corner t.val e (BinaryWord.decode v)
    Cube.preferred (Cube.signTable (threeGame g t)).val v.val i.val =
      g.preferredAction (e i).val (fun j => w j.val) := by
  let e := t.val.numberMixers t.property
  let w := Face.corner t.val e (BinaryWord.decode v)
  have hw : ∀ j a, t.val j = some a → w j = a :=
    fun j a h => Option.some.inj (Face.corner_refines _ _ _ j a h)
  have he : (fun j => w (e j).val) = BinaryWord.decode v :=
    funext (Face.corner_free _ _ _)
  have hemb := Face.emb_bitPoint e w hw
  rw [he] at hemb
  change Cube.preferred (Cube.signTable (threeGame g t)).val v.val i.val =
    g.preferredAction (e i).val (fun j => w j.val)
  rw [Cube.preferred_signTable, threeGame, Face.delta_restrict, hemb, delta_bitPoint]
  rfl

theorem adjusted_on_threeCorner (g : RealGame n) (t : ThreeFace n)
    (v : Fin 8) (i : Fin 3) :
    let e := t.val.numberMixers t.property
    let w := Face.corner t.val e (BinaryWord.decode v)
    g.adjustedSign (e i).val w =
      Bool.xor (Cube.preferred (Cube.signTable (threeGame g t)).val v.val i.val)
        (Bool.xor (Bool.xor (cornerParity (BinaryWord.decode (n := 3) v)) (Face.fixedParity t.val))
          (BinaryWord.decode v i)) := by
  dsimp only [adjustedSign]
  rw [← preferred_threeCorner, Face.corner_parity, Face.corner_free]

theorem tight_adjusted_const {g : RealGame 5} (hg : g.FullyRegular) (t : ThreeFace 5)
    (ht : threeFaceLabel t ∉ (fiveCounts hg).defective) (i : t.val.Mixer) :
    ∃ c : Bool, ∀ v, (Face.vertex v).Refines t.val → g.adjustedSign i.val v = c := by
  obtain ⟨c,hc⟩ := Cube.checkerboard_parityTable _ (fiveCounts_tight_table hg t ht)
  let e := t.val.numberMixers t.property
  obtain ⟨j,rfl⟩ := e.surjective i
  refine ⟨Bool.xor (c j) (Face.fixedParity t.val), fun v hv => ?_⟩
  let u := BinaryWord.encode (fun i => v (e i).val)
  have he : Face.corner t.val e (BinaryWord.decode u) = v := by
    rw [BinaryWord.decode_encode]
    exact Face.corner_take _ _ hv
  have hh := adjusted_on_threeCorner g t u j
  change _ = Bool.xor (c j) (Face.fixedParity t.val)
  rw [← he]
  rw [hh, hc, Cube.parity_preferred]
  cases c j <;> cases cornerParity (BinaryWord.decode u) <;>
    cases BinaryWord.decode u j <;> cases Face.fixedParity t.val <;> decide

theorem threeGame_table_of_adjusted {g : RealGame n} (t : ThreeFace n)
    (c : Fin n → Bool) (hc : ∀ i v, g.adjustedSign i v = c i) :
    Cube.signTable (threeGame g t) =
      Cube.parityTable (fun j => Bool.xor (c ((t.val.numberMixers t.property j).val))
        (Face.fixedParity t.val)) := by
  apply Cube.preferred_ext
  intro v i
  rw [Cube.parity_preferred]
  have h := adjusted_on_threeCorner g t v i
  dsimp only at h
  rw [hc] at h
  generalize Cube.preferred (Cube.signTable (threeGame g t)).val v.val i.val = x at h ⊢
  generalize c (t.val.numberMixers t.property i).val = a at h ⊢
  generalize Face.fixedParity t.val = b at h ⊢
  generalize cornerParity (BinaryWord.decode (n := 3) v) = p at h ⊢
  generalize BinaryWord.decode v i = z at h ⊢
  cases x <;> cases a <;> cases b <;> cases p <;> cases z <;> revert h <;> decide

end RealGame
end NashBounds
