module

public import NashBounds.CheckedBoxes
public import NashBounds.Separation

@[expose] public section

/-! Link the computations on the printed payoff table to a family of
191 distinct regular equilibria of that game. -/

namespace NashBounds

theorem distinct_on_boxes {n : Nat} (g : Game) (boxes : Fin n → Box)
    (checks : ∀ i, (boxes i).check g = true)
    (separation : ∀ i j, i < j → (boxes i).separated (boxes j) = true) :
    ∃ profiles : Fin n → Point, Function.Injective profiles ∧
      (∀ i, g.RegularOn (boxes i).support (profiles i)) := by
  classical
  have hboxes (i : Fin n) := (boxes i).check_sound g (checks i)
  choose profiles hcontains hregular using hboxes
  have hsep (i j : Fin n) (hij : i < j) (he : profiles i = profiles j) : False :=
    Box.disjoint_of_separated (separation i j hij) (hcontains i) (he.symm ▸ hcontains j)
  refine ⟨profiles, ?_, hregular⟩
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hsep i j h he).elim
  · exact h
  · exact (hsep j i h he.symm).elim

theorem distinct_of_boxes {n : Nat} (g : Game) (boxes : Fin n → Box)
    (checks : ∀ i, (boxes i).check g = true)
    (separation : ∀ i j, i < j → (boxes i).separated (boxes j) = true) :
    ∃ profiles : Fin n → Point, Function.Injective profiles ∧
      (∀ i, g.RegularEquilibrium (profiles i)) := by
  obtain ⟨p,hp,hr⟩ := distinct_on_boxes g boxes checks separation
  exact ⟨p,hp,fun i => ⟨_,hr i⟩⟩

def witnessBoxes (i : Fin 191) : Box := (checkedBoxes.get i).val

theorem witnessBoxChecks (i : Fin 191) : (witnessBoxes i).check witnessGame = true :=
  (checkedBoxes.get i).property

def orderedBoxes : List Box := checkedBoxes.toList.map Subtype.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem witnessOrder : orderedBoxes.IsChain Box.Before := by
  decide +kernel

theorem witnessSeparation (i j : Fin 191) (h : i < j) :
    (witnessBoxes i).separated (witnessBoxes j) = true := by
  have hp := List.isChain_iff_pairwise.mp witnessOrder
  have hi : i.val < orderedBoxes.length := by simp [orderedBoxes]
  have hj : j.val < orderedBoxes.length := by simp [orderedBoxes]
  have hpair := List.pairwise_iff_getElem.mp hp i.val j.val hi hj h
  apply Box.separated_of_before
  simpa [orderedBoxes, witnessBoxes, Vector.getElem_toList, Vector.get] using hpair

/-- The printed integer game has at least 191 distinct regular Nash
equilibria. Each point satisfies the conditions on its certified
support. -/
theorem witness191 :
    ∃ profiles : Fin 191 → Point, Function.Injective profiles ∧
      (∀ i, witnessGame.RegularEquilibrium (profiles i)) :=
  distinct_of_boxes witnessGame witnessBoxes witnessBoxChecks witnessSeparation

#print axioms witnessBoxChecks
#print axioms witnessSeparation
#print axioms witness191

end NashBounds
