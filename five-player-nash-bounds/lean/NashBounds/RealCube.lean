module

public import NashBounds.BinaryWord
public import NashBounds.Cube
public import NashBounds.TwoMixers

@[expose] public section

/-! Real three-player payoff differences encoded by the same twelve
bits as the exhaustive local enumeration. -/

namespace NashBounds.Cube

open Finset

def opponentIndex (v : Fin 8) (i : Fin 3) : Nat :=
  v.val % (2^i.val) + (v.val / (2^(i.val+1))) * 2^i.val

def opponentActions (i : Fin 3) (w : Nat) : Opponent i → Bool :=
  fun j => w.testBit (if j.val < i then j.val.val else j.val.val-1)

private theorem opponentIndex_bound (v : Fin 8) (i : Fin 3) : opponentIndex v i < 4 := by
  revert v i
  decide +kernel

private theorem opponentActions_decode (v : Fin 8) (i : Fin 3) :
    opponentActions i (opponentIndex v i) = fun j => BinaryWord.decode v j.val := by
  funext j
  revert v i j
  decide +kernel

def rowIndex (k : Fin 12) : Fin 3 := ⟨k.val/4, by have := k.isLt; omega⟩

noncomputable def signTable (g : RealGame 3) : Fin 4096 :=
  BinaryWord.encode (n := 12) fun k =>
    decide (0 < g (rowIndex k) (opponentActions (rowIndex k) (k.val % 4)))

theorem preferred_signTable (g : RealGame 3) (v : Fin 8) (i : Fin 3) :
    preferred (signTable g).val v.val i.val =
      decide (0 < g.delta i (bitPoint (BinaryWord.decode v))) := by
  let k : Fin 12 := ⟨4*i.val + opponentIndex v i, by
    have := opponentIndex_bound v i
    have := i.isLt
    omega⟩
  have hk : rowIndex k = i := by
    apply Fin.ext
    change (4*i.val + opponentIndex v i)/4 = i.val
    have := opponentIndex_bound v i
    omega
  have he : k.val % 4 = opponentIndex v i := by
    change (4*i.val + opponentIndex v i)%4 = opponentIndex v i
    have := opponentIndex_bound v i
    omega
  change BinaryWord.decode (signTable g) k = _
  unfold signTable
  rw [BinaryWord.decode_encode, hk, he, opponentActions_decode, RealGame.delta_bitPoint]

theorem pure_iff_preferred (g : RealGame 3) (hg : g.FullyRegular) (v : Fin 8) :
    g.NashOn (Face.vertex (BinaryWord.decode v)) (bitPoint (BinaryWord.decode v)) ↔
      ∀ i : Fin 3, preferred (signTable g).val v.val i.val = v.val.testBit i.val := by
  have hl (i : Fin 3) := hg.corner_nonzero (BinaryWord.decode v) i
  constructor
  · intro h i
    rw [preferred_signTable]
    have hi := h i
    cases hb : BinaryWord.decode v i
    · change v.val.testBit i.val = false at hb
      rw [hb]
      apply decide_eq_false
      change BinaryWord.decode v i = false at hb
      simp only [Face.vertex, hb] at hi
      exact not_lt_of_ge hi.2
    · change v.val.testBit i.val = true at hb
      rw [hb]
      apply decide_eq_true
      change BinaryWord.decode v i = true at hb
      simp only [Face.vertex, hb] at hi
      exact lt_of_le_of_ne hi.2 (hl i).symm
  · intro h i
    have hi := h i
    rw [preferred_signTable] at hi
    change decide (0 < g.delta i (bitPoint (BinaryWord.decode v))) = BinaryWord.decode v i at hi
    cases hb : BinaryWord.decode v i
    · rw [hb] at hi
      simpa [Face.vertex, bitPoint, action, hb] using
        (le_of_not_gt (of_decide_eq_false hi))
    · rw [hb] at hi
      simpa [Face.vertex, bitPoint, action, hb] using (of_decide_eq_true hi).le

theorem pureIndex {g : RealGame n} (hg : g.FullyRegular) (v : Fin n → Bool)
    (h : g.NashOn (Face.vertex v) (bitPoint v)) : g.equilibriumIndex (bitPoint v) = 1 := by
  have he := RealGame.equilibriumJacobian_eq (hg.regularOn h)
  let s := Face.vertex v
  let : IsEmpty s.Mixer := ⟨fun j => by have hj := j.property; simp [s, Face.vertex] at hj⟩
  have hh : -(fderiv ℝ (s.reduced g) (s.project (bitPoint v))).toLinearMap = LinearMap.id :=
    Subsingleton.elim _ _
  change Degree.jacobian (g.displacement clip) (bitPoint v) = _ at he
  rw [RealGame.equilibriumIndex, he]
  change Degree.orientation (LinearMap.det (-(fderiv ℝ (s.reduced g) (s.project (bitPoint v))).toLinearMap)) = _
  rw [hh, LinearMap.det_id]
  simp [Degree.orientation]

#print axioms preferred_signTable
#print axioms pure_iff_preferred

end NashBounds.Cube
