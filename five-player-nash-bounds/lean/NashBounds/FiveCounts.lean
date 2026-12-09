module

public import NashBounds.GeneralTheorem
public import NashBounds.Geometry

@[expose] public section

/-! Apply the five-cube defect identity to the counts in the
restrictions of a real five-player game. -/

namespace NashBounds

open Finset
open scoped BigOperators

namespace RealGame

noncomputable def threeFaceLabel : ThreeFace 5 ≃ NashBounds.ThreeFace :=
  Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,Face.dimensionalFace_card]; decide)

noncomputable def fiveCounts {g : RealGame 5} (hg : g.FullyRegular) : BoundaryCounts where
  degree := g.vertexDegree
  pure f := (layer (threeGame_regular hg (threeFaceLabel.symm f)) 0).card
  squares f := (retained hg 2 (threeFaceLabel.symm f)).card
  interiors f := (retained hg 3 (threeFaceLabel.symm f)).card
  n₀ := (layer hg 0).card
  n₂ := (layer hg 2).card
  n₃ := (layer hg 3).card

private theorem sum_faces (f : ThreeFace 5 → A) [AddCommMonoid A] :
    (∑ l : NashBounds.ThreeFace, f (threeFaceLabel.symm l)) = ∑ t : ThreeFace 5, f t :=
  Equiv.sum_comp threeFaceLabel.symm f

theorem fiveCounts_layers {g : RealGame 5} (hg : g.FullyRegular) :
    LayerIncidences (fiveCounts hg) := by
  classical
  constructor
  · change (∑ v : Fin 32, ((g.incoming (BinaryWord.decode v)).card : ℤ)) = 80
    calc
      _ = ∑ v : Fin 5 → Bool, ((g.incoming v).card : ℤ) :=
        sum_decode (n := 5) (fun v => ((g.incoming v).card : ℤ))
      _ = _ := by exact_mod_cast indegree_sum g
  · change (∑ f : NashBounds.ThreeFace,
      ((layer (threeGame_regular hg (threeFaceLabel.symm f)) 0).card : ℤ)) =
      ∑ v : Fin 32, ((g.incoming (BinaryWord.decode v)).card.choose 3 : ℤ)
    calc
      _ = ∑ t : ThreeFace 5, ((layer (threeGame_regular hg t) 0).card : ℤ) := sum_faces _
      _ = ∑ v : Fin 5 → Bool, ((g.incoming v).card.choose 3 : ℤ) := by
        exact_mod_cast local_pure_card_sum hg
      _ = _ := (sum_decode (n := 5) (fun v => ((g.incoming v).card.choose 3 : ℤ))).symm
  · change (∑ v : Fin 32, if (g.incoming (BinaryWord.decode v)).card = 5 then (1 : ℤ) else 0) =
      ((layer hg 0).card : ℤ)
    calc
      _ = ∑ v : Fin 5 → Bool, if (g.incoming v).card = 5 then (1 : ℤ) else 0 :=
        sum_decode (n := 5) (fun v => if (g.incoming v).card = 5 then (1 : ℤ) else 0)
      _ = _ := by exact_mod_cast sink_count hg
  · change (∑ f : NashBounds.ThreeFace, ((retained hg 2 (threeFaceLabel.symm f)).card : ℤ)) =
      3*((layer hg 2).card : ℤ)
    rw [sum_faces (fun t => ((retained hg 2 t).card : ℤ))]
    have h := retained_card_sum hg 2 (by decide)
    norm_num at h
    exact_mod_cast (h.trans (Nat.mul_comm _ _))
  · change (∑ f : NashBounds.ThreeFace, ((retained hg 3 (threeFaceLabel.symm f)).card : ℤ)) =
      ((layer hg 3).card : ℤ)
    rw [sum_faces (fun t => ((retained hg 3 t).card : ℤ))]
    have h := retained_card_sum hg 3 (by decide)
    norm_num at h
    exact_mod_cast h

theorem fiveCounts_realized {g : RealGame 5} (hg : g.FullyRegular) :
    RealizedFaces (fiveCounts hg) := by
  intro f
  let t := threeFaceLabel.symm f
  let h := threeGame_regular hg t
  refine ⟨Cube.signTable (threeGame g t), Cube.localOutcome h,
    (retained hg 2 t).card,(retained hg 3 t).card,Cube.localOutcome_valid h,?_,rfl,rfl,?_,?_⟩
  · exact congrArg (fun n : Nat => (n : ℤ)) (Cube.pure_count h)
  · rw [Cube.localOutcome_squares]
    exact retained_card_le hg 2 t
  · exact retained_card_le hg 3 t

theorem fiveCounts_incidences {g : RealGame 5} (hg : g.FullyRegular) :
    Incidences (fiveCounts hg) := (fiveCounts_realized hg).incidences (fiveCounts_layers hg)

theorem fiveCounts_tight_weight {g : RealGame 5} (hg : g.FullyRegular) (t : ThreeFace 5)
    (ht : threeFaceLabel t ∉ (fiveCounts hg).defective) :
    Cube.pureCount (Cube.signTable (threeGame g t)).val +
      2*(retained hg 2 t).card + 6*(retained hg 3 t).card = 22 := by
  have hge := (fiveCounts hg).faceDefect_nonneg (fiveCounts_incidences hg) (threeFaceLabel t)
  have hz : (fiveCounts hg).faceDefect (threeFaceLabel t) = 0 := by
    simp only [BoundaryCounts.defective,mem_filter,mem_univ,true_and,not_lt] at ht
    omega
  simp only [BoundaryCounts.faceDefect, fiveCounts, Equiv.symm_apply_apply,
    Cube.pure_count] at hz
  omega

theorem fiveCounts_tight_table {g : RealGame 5} (hg : g.FullyRegular) (t : ThreeFace 5)
    (ht : threeFaceLabel t ∉ (fiveCounts hg).defective) :
    Cube.checkerboard (Cube.signTable (threeGame g t)).val = true := by
  have he := fiveCounts_tight_weight hg t ht
  let h := threeGame_regular hg t
  let o := Cube.localOutcome h
  have h₂ : (retained hg 2 t).card ≤ o.squares := by
    rw [Cube.localOutcome_squares]
    exact retained_card_le hg 2 t
  have h₃ : (retained hg 3 t).card ≤ o.interior :=
    retained_card_le hg 3 t
  let table := Cube.signTable (threeGame g t)
  change Cube.pureCount table.val + 2*(retained hg 2 t).card +
    6*(retained hg 3 t).card = 22 at he
  have ho : o ∈ Cube.outcomes table.val := Cube.localOutcome_valid h
  have hv := Cube.outcomeOK_of_mem table.isLt ho
  simp only [Cube.outcomeOK, Bool.and_eq_true_iff, decide_eq_true_eq] at hv
  have hw : Cube.weight table.val o = 22 := by
    unfold Cube.weight
    have hb := hv.1.1.1
    unfold Cube.weight at hb
    omega
  exact (Cube.tight_iff_checkerboard table.isLt).mp ⟨o,ho,hw⟩

end RealGame
end NashBounds
