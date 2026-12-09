module

public import NashBounds.Theorems

@[expose] public section

/-! The support of every certified point is part of the certificate.
The same layer counts persist on the common open neighborhood. -/

namespace NashBounds

open Finset

def witnessLayer (k : Nat) : Finset (Fin 191) :=
  univ.filter fun i => (Face.free (witnessBoxes i).support).card = k

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem witnessLayer_card : ∀ k : Fin 6, (witnessLayer k.val).card = ![16,0,40,40,52,43] k := by
  decide +kernel

theorem witness_layers_open :
    ∃ U : Set (RealGame 5), IsOpen U ∧ witnessGame.toRealGame ∈ U ∧
      ∀ g ∈ U, ∃ p : Fin 191 → Profile 5, Function.Injective p ∧
        ∀ i, g.RegularOn (witnessBoxes i).support (p i) := by
  obtain ⟨p,hp,hr⟩ := distinct_on_boxes witnessGame witnessBoxes witnessBoxChecks witnessSeparation
  exact RealGame.regularFamily_open hp (fun i => Game.toRealGame_regularOn (hr i))

theorem witness_layers_generic :
    ∃ (g : RealGame 5) (hg : g.FullyRegular),
      ∀ k : Fin 6, ![16,0,40,40,52,43] k ≤ (RealGame.layer hg k.val).card := by
  obtain ⟨U,ho,hm,hU⟩ := witness_layers_open
  obtain ⟨g,hg,hr⟩ := dense_iff_inter_open.mp (RealGame.fullyRegular_dense 5) U ho ⟨_,hm⟩
  obtain ⟨p,hp,hreg⟩ := hU g hg
  refine ⟨g,hr,fun k => ?_⟩
  let f : ↥(witnessLayer k.val) → ↥(RealGame.layer hr k.val) := fun i =>
    ⟨p i.val,(RealGame.mem_layer hr _ _).mpr ⟨⟨_,(hreg i.val).nash⟩,by
      rw [(hreg i.val).nash.support_eq]
      exact (mem_filter.mp i.property).2⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h))
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,witnessLayer_card] using hcard

#print axioms witness_layers_generic

end NashBounds
