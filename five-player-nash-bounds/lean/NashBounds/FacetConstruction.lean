module

public import NashBounds.Factored
public import NashBounds.GamePersistence
public import NashBounds.Faces

@[expose] public section

/-! Payoff functions used in the simultaneous-facet construction.
The last row interpolates between two factored rows as player zero
varies its probability. -/

namespace NashBounds

open Finset
open scoped BigOperators

namespace Face

def facet (i : Fin n) (a : Bool) : Face n :=
  fun j => if j = i then some a else none

@[simp] theorem facet_mixer_iff {i j : Fin n} {a : Bool} :
    facet i a j = none ↔ j ≠ i := by
  by_cases h : j = i <;> simp [facet,h]

@[simp] theorem lift_facet_fixed (i : Fin n) (a : Bool) (p : (facet i a).FreeProfile) :
    (facet i a).lift p i = action a := by simp [facet,lift]

theorem lift_facet_free {i j : Fin n} {a : Bool} (p : (facet i a).FreeProfile) (h : j ≠ i) :
    (facet i a).lift p j = p ⟨j,facet_mixer_iff.mpr h⟩ := by
  simp [facet,lift,h]

theorem product_on_facet (i : Fin n) (a : Bool) (p : (facet i a).FreeProfile) (b : ℝ)
    (j : (facet i a).Mixer) :
    ∏ l ∈ (univ.erase j.val).erase i, ((facet i a).lift p l-b) =
      ∏ l ∈ univ.erase j, (p l-b) := by
  classical
  let S := (univ.erase j.val).erase i
  have hs (l : Fin n) (h : l ∈ S) : facet i a l = none :=
    facet_mixer_iff.mpr (ne_of_mem_erase h)
  have he : S.subtype (fun l => facet i a l = none) = univ.erase j := by
    ext l
    have hli := facet_mixer_iff.mp l.property
    have hEq : l.val = j.val ↔ l = j := ⟨Subtype.ext,congrArg Subtype.val⟩
    simp [S,hli,hEq]
  rw [← prod_subtype_of_mem (fun l => (facet i a).lift p l-b) hs,he]
  apply prod_congr rfl
  intro l _
  rw [lift_facet_free p (facet_mixer_iff.mp l.property)]

end Face

namespace Factored

/-- Lift a derangement root of the reduced equations to a regular
equilibrium when the fixed players' signs are strict. -/
theorem regular_of_restriction {g : RealGame n} {s : Face n}
    (c t : s.Mixer → ℝ) (π : Assignment s.Mixer)
    (he : s.reduced g = equation c t) (hc : ∀ i, c i ≠ 0)
    (ht : Function.Injective t) (hbetween : ∀ i, 0 < t i ∧ t i < 1)
    (hsigns : ∀ i a, s i = some a →
      0 < (if a then 1 else -1) * g.delta i (s.lift (point t π))) :
    g.RegularOn s (s.lift (point t π)) := by
  let x := point t π
  have hproj : s.project (s.lift x) = x := by
    funext i
    simp [Face.lift, i.property]
  have hz : s.reduced g x = 0 := he ▸ equation_zero c t π
  refine ⟨?_,s.augmented_injective g (s.lift x) ?_⟩
  · intro i
    cases hs : s i with
    | none =>
      let j : s.Mixer := ⟨i,hs⟩
      have hp : s.lift x i = t (π.val.symm j) := by simp [Face.lift,hs,x,point,j]
      have hzero : g.delta i (s.lift x) = 0 := congrFun hz j
      exact ⟨hp ▸ (hbetween (π.val.symm j)).1, hp ▸ (hbetween (π.val.symm j)).2, hzero⟩
    | some a =>
      have hp : s.lift x i = action a := by simp [Face.lift,hs]
      have hsign := hsigns i a hs
      cases a <;> simp [action] at hsign hp ⊢ <;> exact ⟨hp,hsign⟩
  · rw [hproj,he]
    exact equation_regular c t π hc ht

end Factored

namespace ThreeFacets

abbrev P (k : Nat) := Fin (k+2)

def last (k : Nat) : P k := Fin.last (k+1)

def middle (k : Nat) : Finset (P k) := (univ.erase (last k)).erase 0

theorem last_ne_zero (k : Nat) : last k ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [last] at hv

def sigma (k : Nat) : ℝ := (-1)^(k+1)

noncomputable def threshold (i : P k) : ℝ :=
  if i = 0 then 1/2 else 1/4 + (i.val : ℝ)/(4*(k+2))

theorem threshold_range (i : P k) : 1/4 < threshold i ∧ threshold i ≤ 1/2 := by
  by_cases hi : i = 0
  · simp [threshold,hi]
    norm_num
  · have hpos : (0 : ℝ) < (i.val : ℝ) := by
      exact_mod_cast (Fin.val_pos_iff.mpr (Fin.pos_iff_ne_zero.mpr hi))
    have hlt : (i.val : ℝ) < (k+2 : ℝ) := by exact_mod_cast i.isLt
    simp only [threshold, hi, ite_false]
    have hden : (0 : ℝ) < 4*(k+2) := by positivity
    constructor
    · linarith [div_pos hpos hden]
    · have h : (i.val : ℝ)/(4*(k+2)) < 1/4 := (div_lt_iff₀ hden).mpr (by linarith)
      linarith

theorem threshold_strict {i : P k} (hi : i ≠ 0) : threshold i < 1/2 := by
  have hlt : (i.val : ℝ) < (k+2 : ℝ) := by exact_mod_cast i.isLt
  simp only [threshold, hi, ite_false]
  have h : (i.val : ℝ)/(4*(k+2)) < 1/4 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem threshold_injective (k : Nat) : Function.Injective (threshold (k := k)) := by
  intro i j hij
  by_cases hi : i = 0
  · by_contra h
    have hj : j ≠ 0 := by intro he; exact h (hi.trans he.symm)
    have hlt := threshold_strict hj
    rw [← hij] at hlt
    simp [threshold,hi] at hlt
  · by_cases hj : j = 0
    · have hlt := threshold_strict hi
      rw [hij] at hlt
      simp [threshold,hj] at hlt
    · simp only [threshold,hi,hj,ite_false] at hij
      have hd : (4*(k+2) : ℝ) ≠ 0 := by positivity
      have he := (div_left_inj' hd).mp (add_left_cancel hij)
      exact Fin.ext (by exact_mod_cast he)

noncomputable def productRow (c : ℝ) (S : Finset (P k)) (a : ℝ)
    (x : Profile (k+2)) : ℝ := c * ∏ j ∈ S, (x j-a)

noncomputable def functions (k : Nat) (i : P k) (x : Profile (k+2)) : ℝ :=
  if i = last k then
    (1-x 0) * productRow 1 (middle k) (3/4) x +
      x 0 * productRow (sigma k) (middle k) (1/4) x
  else productRow (if i = 0 then sigma k else 1) (univ.erase i) (threshold i) x

noncomputable def game (k : Nat) : RealGame (k+2) :=
  RealGame.ofFunctions (functions k)

theorem productRow_ignores {c a : ℝ} {S : Finset (P k)} {i : P k} (hi : i ∉ S) :
    Ignores (productRow c S a) i := by
  intro x u
  unfold productRow
  exact congrArg (c * ·) (ignores_prod_sub a hi x u)

@[simp] theorem delta_game (k : Nat) (i : P k) (x : Profile (k+2)) :
    (game k).delta i x = functions k i x := by
  apply RealGame.delta_ofFunctions
  · intro j
    change SeparatelyAffine (fun p => functions k j p)
    by_cases hj : j = last k
    · simp only [functions,hj,ite_true]
      apply separatelyAffine_blend
      · exact separatelyAffine_smul _ (separatelyAffine_prod_sub _ _)
      · exact separatelyAffine_smul _ (separatelyAffine_prod_sub _ _)
      · exact productRow_ignores (by simp [middle])
      · exact productRow_ignores (by simp [middle])
    · simp only [functions,hj,ite_false]
      exact separatelyAffine_smul _ (separatelyAffine_prod_sub _ _)
  · intro j
    by_cases hj : j = last k
    · subst j
      intro p u
      have hn : (0 : P k) ≠ last k := (last_ne_zero k).symm
      have hmid : last k ∉ middle k := by simp [middle]
      simp only [functions, ite_true, Function.update_of_ne hn,
        productRow_ignores hmid p u]
    · have he : (functions k j) =
          productRow (if j = 0 then sigma k else 1) (univ.erase j) (threshold j) := by
        funext p
        simp [functions,hj]
      rw [he]
      exact productRow_ignores (by simp)

def lastAction (k : Nat) : Bool := k % 2 == 0

abbrev lastFace (k : Nat) := Face.facet (last k) (lastAction k)

noncomputable def lastScale (k : Nat) (i : (lastFace k).Mixer) : ℝ :=
  (if i.val = 0 then sigma k else 1) *
    (action (lastAction k) - threshold i.val)

theorem lastFace_reduced (k : Nat) : (lastFace k).reduced (game k) =
    Factored.equation (lastScale k) (fun i => threshold i.val) := by
  funext p j
  have hj : j.val ≠ last k := Face.facet_mixer_iff.mp j.property
  have hm : last k ∈ (univ : Finset (P k)).erase j.val :=
    mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩
  change (game k).delta j.val ((lastFace k).lift p) = _
  rw [delta_game]
  simp only [functions,hj,ite_false,productRow]
  rw [← prod_erase_mul _ _ hm, Face.lift_facet_fixed, Face.product_on_facet]
  unfold Factored.equation lastScale
  ring

theorem lastScale_ne_zero (k : Nat) (i : (lastFace k).Mixer) : lastScale k i ≠ 0 := by
  have h := threshold_range i.val
  have hσ : sigma k ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold lastScale
  apply mul_ne_zero (by split <;> simp [hσ])
  cases he : lastAction k <;> simp [action] <;> linarith [h.1,h.2]

theorem middle_card (k : Nat) : (middle k).card = k := by
  have h : (0 : P k) ∈ (univ : Finset (P k)).erase (last k) :=
    mem_erase.mpr ⟨(last_ne_zero k).symm,mem_univ _⟩
  rw [middle,card_erase_of_mem h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

private theorem lastSign (k : Nat) :
    (if lastAction k then (1 : ℝ) else -1) * (-1)^k = 1 := by
  have hk : k = 2*(k/2) + k%2 := by omega
  have hneg : (-1 : ℝ)^k = (-1)^(k%2) := by
    conv_lhs => rw [hk,pow_add,pow_mul]
    norm_num
  rw [hneg]
  have hb : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hb with h | h <;> simp [lastAction,h]

theorem lastFace_sign (k : Nat) (π : Factored.Assignment (lastFace k).Mixer) :
    0 < (if lastAction k then 1 else -1) *
      (game k).delta (last k)
        ((lastFace k).lift (Factored.point (fun j => threshold j.val) π)) := by
  let p := (lastFace k).lift (Factored.point (fun j => threshold j.val) π)
  let A := ∏ j ∈ middle k, ((3/4 : ℝ)-p j)
  let B := ∏ j ∈ middle k, (p j-(1/4 : ℝ))
  have hr (j : P k) (hj : j ≠ last k) : 1/4 < p j ∧ p j ≤ 1/2 := by
    rw [show p j = _ from Face.lift_facet_free _ hj]
    exact threshold_range ((π.val.symm ⟨j,Face.facet_mixer_iff.mpr hj⟩).val)
  have hp₀ : p 0 < 1/2 := by
    let i : (lastFace k).Mixer := ⟨0,Face.facet_mixer_iff.mpr (last_ne_zero k).symm⟩
    have hne : (π.val.symm i).val ≠ 0 := by
      intro he
      have hh : π.val.symm i = i := Subtype.ext he
      exact π.property i (π.val.symm_apply_eq.mp hh |>.symm)
    have he : p 0 = threshold (π.val.symm i).val :=
      Face.lift_facet_free _ (last_ne_zero k).symm
    rw [he]
    exact threshold_strict hne
  have hm (j : P k) (hj : j ∈ middle k) : j ≠ last k :=
    ne_of_mem_erase (mem_of_mem_erase hj)
  have hB : 0 < B := prod_pos fun j hj => sub_pos.mpr (hr j (hm j hj)).1
  have hAB : B ≤ A := Finset.prod_le_prod₀
    (fun j hj => (sub_pos.mpr (hr j (hm j hj)).1).le)
    (fun j hj => by linarith [(hr j (hm j hj)).2])
  have hweighted : 0 < (1-p 0)*A - p 0*B := by
    have hp : 0 ≤ 1-p 0 := by linarith
    have hh := mul_le_mul_of_nonneg_left hAB hp
    have hh' := mul_pos (show 0 < 1-2*p 0 by linarith) hB
    nlinarith
  have hprod : (∏ j ∈ middle k, (p j-(3/4 : ℝ))) = (-1)^k * A := by
    unfold A
    have hp : (-1 : ℝ)^k = ∏ _j ∈ middle k, (-1 : ℝ) := by
      rw [prod_const,middle_card]
    rw [hp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    ring
  change 0 < (if lastAction k then 1 else -1) * (game k).delta (last k) p
  rw [delta_game]
  simp only [functions, ite_true, productRow, one_mul,hprod]
  change 0 < (if lastAction k then 1 else -1) *
    ((1-p 0) * ((-1)^k*A) + p 0 * (sigma k*B))
  have hσ : sigma k = -((-1 : ℝ)^k) := by simp [sigma,pow_succ]
  rw [hσ, show (1-p 0)*((-1)^k*A) + p 0*(-((-1)^k)*B) =
    (-1 : ℝ)^k*((1-p 0)*A-p 0*B) by ring, ← mul_assoc, lastSign, one_mul]
  exact hweighted

/-- The last-player facet contains the regular equilibria indexed by
all derangements of the remaining players. -/
theorem lastFacet_family (k : Nat) :
    ∃ p : Factored.Assignment (lastFace k).Mixer → Profile (k+2),
      Function.Injective p ∧
        ∀ π, (game k).RegularOn (lastFace k) (p π) := by
  let t : (lastFace k).Mixer → ℝ := fun j => threshold j.val
  refine ⟨fun π => (lastFace k).lift (Factored.point t π),?_,?_⟩
  · intro π τ h
    apply Factored.point_injective (fun i j he => Subtype.ext (threshold_injective k he))
    have hp (x : (lastFace k).FreeProfile) : (lastFace k).project ((lastFace k).lift x) = x := by
      funext i
      simp [Face.lift, i.property]
    simpa [hp] using congrArg (lastFace k).project h
  · intro π
    apply Factored.regular_of_restriction (lastScale k) t π (lastFace_reduced k) (lastScale_ne_zero k)
    · exact fun i j he => Subtype.ext (threshold_injective k he)
    · intro i
      rcases threshold_range i.val with ⟨h₁,h₂⟩
      exact ⟨by linarith [h₁],by linarith [h₂]⟩
    · intro i a he
      have hi : i = last k := by by_contra hn; simp [lastFace,Face.facet,hn] at he
      subst i
      have ha : a = lastAction k := by simpa [lastFace,Face.facet] using he.symm
      subst a
      exact lastFace_sign k π

abbrev zeroFace (k : Nat) (a : Bool) := Face.facet (0 : P k) a

def lastMixer (k : Nat) (a : Bool) : (zeroFace k a).Mixer :=
  ⟨last k,Face.facet_mixer_iff.mpr (last_ne_zero k)⟩

noncomputable def zeroTarget (k : Nat) (a : Bool) (i : (zeroFace k a).Mixer) : ℝ :=
  if i.val = last k then (if a then 1/4 else 3/4) else threshold i.val

noncomputable def zeroScale (k : Nat) (a : Bool) (i : (zeroFace k a).Mixer) : ℝ :=
  if i.val = last k then (if a then sigma k else 1) else action a - threshold i.val

theorem zeroFace_reduced (k : Nat) (a : Bool) : (zeroFace k a).reduced (game k) =
    Factored.equation (zeroScale k a) (zeroTarget k a) := by
  funext p j
  have hj : j.val ≠ (0 : P k) := Face.facet_mixer_iff.mp j.property
  have hm : (0 : P k) ∈ (univ : Finset (P k)).erase j.val :=
    mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩
  change (game k).delta j.val ((zeroFace k a).lift p) = _
  rw [delta_game]
  by_cases h : j.val = last k
  · have e (b : ℝ) :
      ∏ l ∈ middle k, ((zeroFace k a).lift p l - b) = ∏ l ∈ univ.erase j, (p l-b) := by
      simpa [middle,h] using Face.product_on_facet (0 : P k) a p b j
    simp only [functions,h,ite_true,Face.lift_facet_fixed,productRow,e,
      Factored.equation, zeroScale, zeroTarget]
    cases a <;> simp [action]
  · simp only [functions,h,hj,ite_false,productRow,one_mul,Factored.equation,zeroScale,zeroTarget]
    rw [← prod_erase_mul _ _ hm, Face.lift_facet_fixed, Face.product_on_facet]
    ring

theorem zeroTarget_inj (k : Nat) (a : Bool) : Function.Injective (zeroTarget k a) := by
  intro i j he
  have hi := Face.facet_mixer_iff.mp i.property
  have hj := Face.facet_mixer_iff.mp j.property
  have hli := threshold_range i.val
  have hlj := threshold_range j.val
  by_cases hb : i.val = last k <;> by_cases hd : j.val = last k
  · exact Subtype.ext (hb.trans hd.symm)
  · simp only [zeroTarget,hb,hd,ite_true,ite_false] at he
    cases a <;> simp at he <;> linarith
  · simp only [zeroTarget,hb,hd,ite_true,ite_false] at he
    cases a <;> simp at he <;> linarith
  · simp only [zeroTarget,hb,hd,ite_false] at he
    exact Subtype.ext (threshold_injective k he)

theorem zeroFace_sign (k : Nat) (a : Bool) (π : Factored.Assignment (zeroFace k a).Mixer) :
    0 < (if a then 1 else -1) * (game k).delta 0
      ((zeroFace k a).lift (Factored.point (zeroTarget k a) π)) := by
  let p := (zeroFace k a).lift (Factored.point (zeroTarget k a) π)
  let l := lastMixer k a
  let S : Finset (zeroFace k a).Mixer := univ.erase l
  let A := ∏ j ∈ S, ((1/2 : ℝ)-threshold j.val)
  have hS (j : (zeroFace k a).Mixer) (hj : j ∈ S) : j.val ≠ last k :=
    fun h => ne_of_mem_erase hj (Subtype.ext h)
  have hf (j : (zeroFace k a).Mixer) : p j.val = (zeroTarget k a) (π.val.symm j) :=
    Face.lift_facet_free _ (Face.facet_mixer_iff.mp j.property)
  have ht :
      ∏ j ∈ (univ : Finset (P k)).erase 0, (p j - threshold (0 : P k)) =
        ∏ j : (zeroFace k a).Mixer, (zeroTarget k a j - 1/2) := by
    have hsub : ((univ : Finset (P k)).erase 0).subtype
        (fun j => Face.facet 0 a j = none) = univ := by
      ext j
      simp [Face.facet_mixer_iff.mp j.property]
    have hm (j : P k) (hj : j ∈ (univ : Finset (P k)).erase 0) : Face.facet 0 a j = none :=
      Face.facet_mixer_iff.mpr (ne_of_mem_erase hj)
    rw [← prod_subtype_of_mem _ hm,hsub]
    simp only [threshold, ite_true, hf]
    exact Fintype.prod_equiv π.val.symm _ _ (fun _ => rfl)
  have hcard : S.card = k := by
    have hV : ((univ : Finset (P k)).erase 0).subtype
        (fun j => Face.facet 0 a j = none) = univ := by
      ext j
      simp [Face.facet_mixer_iff.mp j.property]
    have hF : ((univ : Finset (P k)).erase 0).filter
        (fun j => Face.facet 0 a j = none) = univ.erase 0 := by
      apply filter_true_of_mem
      intro j hj
      exact Face.facet_mixer_iff.mpr (ne_of_mem_erase hj)
    have he := congrArg Finset.card hV
    rw [card_subtype, hF,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at he
    dsimp only [S]
    rw [card_erase_of_mem (mem_univ _),← he]
    omega
  have hA : 0 < A := by
    apply prod_pos
    intro j hj
    exact sub_pos.mpr (threshold_strict (Face.facet_mixer_iff.mp j.property))
  have hprod : (∏ j ∈ S, (zeroTarget k a j - 1/2)) = (-1 : ℝ)^k * A := by
    have hp : (-1 : ℝ)^k = ∏ _j ∈ S, (-1 : ℝ) := by rw [prod_const,hcard]
    unfold A
    rw [hp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    simp [zeroTarget,hS j hj]
  have hsign : sigma k * (-1 : ℝ)^k = -1 := by
    simp only [sigma,pow_succ, mul_assoc]
    rw [mul_comm (-1 : ℝ), ← mul_assoc, ← pow_add,
      show k+k = 2*k by omega,pow_mul]
    norm_num
  change 0 < (if a then 1 else -1)*(game k).delta 0 p
  rw [delta_game]
  simp only [functions,(last_ne_zero k).symm,ite_false,ite_true,productRow,ht]
  rw [← prod_erase_mul _ _ (mem_univ l),show univ.erase l = S from rfl,hprod]
  have hmul (z : ℝ) : sigma k * ((-1 : ℝ)^k * A * z) = -1 * A * z := by
    calc
      _ = (sigma k * (-1 : ℝ)^k) * A * z := by ring
      _ = _ := by rw [hsign]
  rw [hmul]
  change 0 < (if a then 1 else -1) * (-1 * A * (zeroTarget k a l - 1/2))
  cases a <;> simp [zeroTarget,l,lastMixer] <;> nlinarith

/-- Both opposite zero-player facets contain a regular equilibrium
for each derangement of their remaining players. -/
theorem zeroFacet_family (k : Nat) (a : Bool) :
    ∃ p : Factored.Assignment (zeroFace k a).Mixer → Profile (k+2),
      Function.Injective p ∧
        ∀ π, (game k).RegularOn (zeroFace k a) (p π) := by
  let t := zeroTarget k a
  refine ⟨fun π => (zeroFace k a).lift (Factored.point t π),?_,?_⟩
  · intro π τ h
    apply Factored.point_injective (zeroTarget_inj k a)
    have hp (x : (zeroFace k a).FreeProfile) :
        (zeroFace k a).project ((zeroFace k a).lift x) = x := by
      funext i
      simp [Face.lift,i.property]
    simpa [hp] using congrArg (zeroFace k a).project h
  · intro π
    apply Factored.regular_of_restriction (zeroScale k a) t π (zeroFace_reduced k a)
    · intro i
      have h := threshold_range i.val
      have hσ : sigma k ≠ 0 := pow_ne_zero _ (by norm_num)
      by_cases he : i.val = last k
      · cases a <;> simp [zeroScale,he,hσ]
      · cases a <;> simp [zeroScale,he,action] <;> linarith [h.1,h.2]
    · exact zeroTarget_inj k a
    · intro i
      by_cases he : i.val = last k
      · cases a <;> norm_num [t,zeroTarget,he]
      · rcases threshold_range i.val with ⟨h₁,h₂⟩
        simp [t,zeroTarget,he]
        exact ⟨by linarith [h₁],by linarith [h₂]⟩
    · intro i b he
      have hi : i = 0 := by by_contra hn; simp [zeroFace,Face.facet,hn] at he
      subst i
      have hb : b = a := by simpa [zeroFace,Face.facet] using he.symm
      subst b
      exact zeroFace_sign k a π

/-- Realizing the manuscript's construction yields a single finite
binary game for each dimension (k+2). -/
theorem construction_payoff (k : Nat) :
    ∃ g : RealGame (k+2), ∀ i x, g.delta i x = functions k i x :=
  ⟨game k,delta_game k⟩

end ThreeFacets
end NashBounds
