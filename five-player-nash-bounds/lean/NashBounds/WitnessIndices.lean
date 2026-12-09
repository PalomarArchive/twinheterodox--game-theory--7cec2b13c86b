module

public import NashBounds.WitnessIndexValues
public import NashBounds.WitnessLayers

@[expose] public section

/-! Sign certificates for the 191 exhibited equilibria. -/

namespace NashBounds

open Finset
open scoped BigOperators

theorem Box.certifiedIndex_sound (b : Box) (g : Game) (hb : b.check g = true)
    {p : Point} (hp : b.Contains p) (hr : g.RegularOn b.support p) :
    g.toRealGame.equilibriumIndex p = b.certifiedIndex := by
  let s : Face 5 := b.support
  let x := s.project p
  let k := s.free.card
  let m := (-1 : ℝ)^k
  let J := (fderiv ℝ (s.reduced g.toRealGame) x).toLinearMap
  have h := b.preconditioned_det_pos g hb hp hr
  have hreg := Game.toRealGame_regularOn hr
  have hd := RealGame.equations_jacobian g.toRealGame s x
  rw [hreg.nash.lift_project] at hd
  rw [hd] at h
  have hidx : Degree.jacobian (g.toRealGame.displacement clip) p = m * J.det := by
    rw [RealGame.equilibriumJacobian_eq hreg]
    change LinearMap.det (-J) = _
    rw [← neg_one_smul ℝ J,LinearMap.det_smul,Module.finrank_pi,
      Face.mixer_card_eq_free]
  have hm : m*m = 1 := by simp [m,← mul_pow]
  have hsame : 0 < (m*(b.inverseDet : ℝ))*(m*J.det) := by
    calc
      _ = (m*m)*((b.inverseDet : ℝ)*J.det) := by ring
      _ = (b.inverseDet : ℝ)*J.det := by rw [hm,one_mul]
      _ > 0 := h
  have he : 0 < m*J.det ↔ 0 < m*(b.inverseDet : ℝ) := by
    rcases mul_pos_iff.mp hsame with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [h₁,h₂]
    · simp [h₁.not_gt,h₂.not_gt]
  have he' : 0 < m*(b.inverseDet : ℝ) ↔ 0 < (-1 : ℚ)^k*b.inverseDet := by
    unfold m
    exact_mod_cast Iff.rfl
  unfold RealGame.equilibriumIndex Degree.orientation certifiedIndex
  rw [hidx]
  have H := he.trans he'
  by_cases hr : 0 < (-1 : ℚ)^k*b.inverseDet
  · exact (ite_eq_left (H.mpr hr)).trans (ite_eq_left hr).symm
  · exact (ite_eq_right (mt H.mp hr)).trans (ite_eq_right hr).symm

theorem witness_indices :
    ∃ p : Fin 191 → Profile 5, Function.Injective p ∧
      (∀ i, witnessGame.toRealGame.RegularOn (witnessBoxes i).support (p i)) ∧
      ∑ i, witnessGame.toRealGame.equilibriumIndex (p i) = 1 := by
  classical
  choose p hp hr using fun i => (witnessBoxes i).check_sound witnessGame (witnessBoxChecks i)
  have hsep (i j : Fin 191) (hij : i < j) (he : p i = p j) : False :=
    Box.disjoint_of_separated (witnessSeparation i j hij) (hp i) (he.symm ▸ hp j)
  refine ⟨p, ?_, fun i => Game.toRealGame_regularOn (hr i), ?_⟩
  · intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hsep i j h he).elim
    · exact h
    · exact (hsep j i h he.symm).elim
  · calc
      _ = ∑ i : Fin 191, (witnessBoxes i).certifiedIndex := by
        apply sum_congr rfl
        intro i _
        exact (witnessBoxes i).certifiedIndex_sound witnessGame (witnessBoxChecks i) (hp i) (hr i)
      _ = 1 := witnessIndexSum

#print axioms witness_indices

end NashBounds
