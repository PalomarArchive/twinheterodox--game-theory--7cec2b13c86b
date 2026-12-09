module

public import NashBounds.Boxes

@[expose] public section

/-! Boxes on different supports are disjoint. On a single support the
first mixing coordinate separates the centers in the supplied
certificate. Ordering by support and then by this coordinate therefore
lets the verifier check adjacent pairs. -/

namespace NashBounds.Box

def supportCode (b : Box) : Nat :=
  (List.finRange 5).foldl (fun n i => 3*n + (b.support i).elim 2 action) 0

def lead (b : Box) : Player :=
  ((List.finRange 5).find? (fun i => b.support i == none)).getD 0

def orderKey (b : Box) : ℚ := 2 * (b.supportCode : ℚ) + b.offset b.lead

def Before (a b : Box) : Prop := a.orderKey + 2 * radius < b.orderKey

instance : DecidableRel Before := fun a b =>
  inferInstanceAs (Decidable (a.orderKey + 2 * radius < b.orderKey))

theorem radius_nonneg : 0 ≤ radius := by norm_num [radius]

instance : Trans Before Before Before where
  trans := by
    intro a b c hab hbc
    unfold Before at *
    linarith [radius_nonneg]

theorem separated_of_before {a b : Box} (h : Before a b) : a.separated b = true := by
  classical
  by_cases hs : a.support = b.support
  · have hi : a.lead = b.lead := by simp [lead, hs]
    have hcode : a.supportCode = b.supportCode := by simp [supportCode, hs]
    unfold Before orderKey at h
    rw [hi, hcode] at h
    have hg : 2 * radius < b.offset b.lead - a.offset b.lead := by linarith
    cases he : b.support b.lead with
    | some x =>
      simp [offset, hs, he] at hg
      linarith [radius_nonneg]
    | none =>
      apply List.any_eq_true.mpr
      refine ⟨b.lead, List.mem_finRange _, ?_⟩
      have ha : a.support b.lead = none := by rw [hs, he]
      have hgap : 2 * radius < |a.center b.lead - b.center b.lead| := by
        have hd : 2 * radius < b.center b.lead - a.center b.lead := by
          simpa [offset, ha, he] using hg
        rw [abs_sub_comm]
        exact hd.trans_le (le_abs_self _)
      simp [ha, he, hgap]
  · have hd : ∃ i, a.support i ≠ b.support i := by
      by_contra! hEq
      exact hs (funext hEq)
    obtain ⟨i, hi⟩ := hd
    exact List.any_eq_true.mpr ⟨i, List.mem_finRange _, by simp [hi]⟩

end NashBounds.Box
