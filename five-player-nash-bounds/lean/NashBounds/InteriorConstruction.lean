module

public import NashBounds.FacetConstruction

@[expose] public section

/-! Assign thresholds to the product rows using a derangement. The
remaining coordinate is obtained by solving the last affine equation. -/

namespace NashBounds.ThreeFacets

open Finset
open scoped BigOperators

noncomputable def base (k : Nat) (π : Factored.Assignment (P k)) : Profile (k+2) :=
  Factored.point (threshold (k := k)) π

def pivot (k : Nat) (π : Factored.Assignment (P k)) : P k := π.val (last k)

noncomputable def leftWeight (k : Nat) (π : Factored.Assignment (P k)) : ℝ :=
  ∏ l ∈ (middle k).erase (pivot k π), (3/4 - base k π l)

noncomputable def rightWeight (k : Nat) (π : Factored.Assignment (P k)) : ℝ :=
  ∏ l ∈ (middle k).erase (pivot k π), (base k π l - 1/4)

noncomputable def rootCoordinate (k : Nat) (π : Factored.Assignment (P k)) : ℝ :=
  let A := leftWeight k π
  let B := rightWeight k π
  let u := base k π 0
  if pivot k π = 0 then A/(A+B)
  else ((1-u)*A*(3/4) + u*B*(1/4))/((1-u)*A+u*B)

noncomputable def interiorPoint (k : Nat) (π : Factored.Assignment (P k)) : Profile (k+2) :=
  Function.update (base k π) (pivot k π) (rootCoordinate k π)

theorem base_range (k : Nat) (π : Factored.Assignment (P k)) (l : P k) :
    1/4 < base k π l ∧ base k π l ≤ 1/2 :=
  threshold_range (π.val.symm l)

theorem base_zero_lt {k : Nat} {π : Factored.Assignment (P k)} :
    base k π 0 < 1/2 :=
  threshold_strict (fun h => π.property 0 ((π.val.symm_apply_eq).mp h).symm)

theorem weights_pos (k : Nat) (π : Factored.Assignment (P k)) :
    0 < rightWeight k π ∧ rightWeight k π ≤ leftWeight k π := by
  exact ⟨prod_pos (fun l _ => sub_pos.mpr (base_range k π l).1),
    Finset.prod_le_prod₀ (fun l _ => (sub_pos.mpr (base_range k π l).1).le)
      (fun l _ => by linarith [(base_range k π l).2])⟩

theorem root_range (k : Nat) (π : Factored.Assignment (P k)) :
    1/2 ≤ rootCoordinate k π ∧ rootCoordinate k π < 1 ∧
      (pivot k π ≠ 0 → 1/2 < rootCoordinate k π) := by
  obtain ⟨hB,hAB⟩ := weights_pos k π
  have hA := hB.trans_le hAB
  let u := base k π 0
  have hu : 0 < u := by linarith [(base_range k π 0).1]
  have hu' : u < 1/2 := base_zero_lt
  have hL : 0 < (1-u)*leftWeight k π := mul_pos (by linarith) hA
  have hR : 0 < u*rightWeight k π := mul_pos hu hB
  have hLR : u*rightWeight k π < (1-u)*leftWeight k π :=
    (mul_lt_mul_of_pos_right (by linarith : u < 1-u) hB).trans_le
      (mul_le_mul_of_nonneg_left hAB (by linarith))
  by_cases hj : pivot k π = 0
  · have hsum := add_pos hA hB
    simp only [rootCoordinate,hj,ite_true]
    refine ⟨?_,?_,fun hn => (hn rfl).elim⟩
    · rw [le_div_iff₀ hsum]
      linarith
    · rw [div_lt_iff₀ hsum]
      linarith
  · simp only [rootCoordinate,hj,ite_false,ne_eq,not_false_eq_true,true_implies]
    change 1/2 ≤ ((1-u)*leftWeight k π*(3/4)+u*rightWeight k π*(1/4)) /
        ((1-u)*leftWeight k π+u*rightWeight k π) ∧ _
    have hsum := add_pos hL hR
    have hl : (1/2 : ℝ) < ((1-u)*leftWeight k π*(3/4)+u*rightWeight k π*(1/4)) /
        ((1-u)*leftWeight k π+u*rightWeight k π) := by
      rw [lt_div_iff₀ hsum]
      linarith
    refine ⟨hl.le,?_ ,hl⟩
    rw [div_lt_iff₀ hsum]
    linarith

theorem interior_range (k : Nat) (π : Factored.Assignment (P k)) (i : P k) :
    0 < interiorPoint k π i ∧ interiorPoint k π i < 1 := by
  by_cases hi : i = pivot k π
  · subst i
    rcases root_range k π with ⟨h₀,h₁,_⟩
    simpa [interiorPoint] using And.intro (show 0 < rootCoordinate k π by linarith) h₁
  · have h := base_range k π i
    simpa [interiorPoint, Function.update_of_ne hi] using
      And.intro (show 0 < base k π i by linarith [h.1])
        (show base k π i < 1 by linarith [h.2])

theorem row_pivot_value (k : Nat) (π : Factored.Assignment (P k))
    {i : P k} (hi : i ≠ last k) :
    interiorPoint k π (π.val i) = threshold i := by
  have he : π.val i ≠ pivot k π := fun h => hi (π.val.injective h)
  simp [interiorPoint, Function.update_of_ne he, base, Factored.point]

/-- The only threshold-(i) zero available to product row (i)
is the coordinate assigned by its derangement. -/
theorem row_pivot_unique (k : Nat) (π : Factored.Assignment (P k))
    {i j : P k} (hji : j ≠ i) (hv : interiorPoint k π j = threshold i) :
    j = π.val i := by
  by_cases hj : j = pivot k π
  · subst j
    have he : rootCoordinate k π = threshold i := by simpa [interiorPoint] using hv
    have hi : i = 0 := by
      by_contra hi
      have hh := threshold_strict hi
      rw [← he] at hh
      linarith [(root_range k π).1]
    have hne : pivot k π ≠ 0 := by simpa [hi] using hji
    have hh := (root_range k π).2.2 hne
    rw [he] at hh
    linarith [(threshold_range i).2]
  · have he : base k π j = threshold i := by
      simpa [interiorPoint, Function.update_of_ne hj] using hv
    exact π.val.symm_apply_eq.mp (threshold_injective k he)

theorem interiorPoint_injective (k : Nat) : Function.Injective (interiorPoint k) := by
  intro π τ e
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i = last k
  · have hother (j : P k) (hj : j ≠ last k) : π.val j = τ.val j := by
      apply row_pivot_unique k τ (π.property j)
      rw [← e,row_pivot_value k π hj]
    obtain ⟨j,hj⟩ := π.val.surjective (τ.val (last k))
    by_cases h : j = last k
    · simpa [h,hi] using hj
    · exact (h (τ.val.injective ((hother j h).symm.trans hj))).elim
  · apply row_pivot_unique k τ (π.property i)
    rw [← e,row_pivot_value k π hi]

private theorem sign_prod (S : Finset (P k)) (x : Profile (k+2)) :
    (∏ j ∈ S, (x j-(3/4 : ℝ))) =
      (-1 : ℝ)^S.card * ∏ j ∈ S, ((3/4 : ℝ)-x j) := by
  rw [← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  ring

theorem last_line (k : Nat) (π : Factored.Assignment (P k)) (v : ℝ) :
    (game k).delta (last k) (Function.update (base k π) (pivot k π) v) =
      if pivot k π = 0 then
        (-1 : ℝ)^k*((1-v)*leftWeight k π - v*rightWeight k π)
      else sigma k * ((1-base k π 0)*leftWeight k π*(v-3/4) +
        base k π 0*rightWeight k π*(v-1/4)) := by
  let j := pivot k π
  let p := Function.update (base k π) j v
  let S := (middle k).erase j
  have hprod (a : ℝ) : ∏ l ∈ S, (p l-a) = ∏ l ∈ S, (base k π l-a) := by
    apply prod_congr rfl
    intro l hl
    simp [p,Function.update_of_ne (ne_of_mem_erase hl)]
  have hσ : sigma k = -((-1 : ℝ)^k) := by simp [sigma,pow_succ]
  change (game k).delta (last k) p = _
  rw [delta_game]
  simp only [functions,ite_true,productRow,one_mul]
  by_cases hj : j = 0
  · have hnot : j ∉ middle k := by simp [middle,hj]
    have hS : S = middle k := erase_eq_of_notMem hnot
    have hp : p 0 = v := by simp [p,hj]
    rw [hp,sign_prod, ← hS]
    have hneg : ∏ l ∈ S, ((3/4 : ℝ)-p l) = leftWeight k π := by
      apply prod_congr rfl
      intro l hl
      simp [p,Function.update_of_ne (ne_of_mem_erase hl)]
    rw [hneg,hprod, show S.card = k by rw [hS,middle_card]]
    change (1-v) * ((-1)^k * leftWeight k π) + v*(sigma k*rightWeight k π) = _
    rw [ite_eq_left hj,hσ]
    ring
  · have hjq : j ≠ last k := π.property (last k)
    have hm : j ∈ middle k := by simp [middle,hj,hjq]
    have hp : p 0 = base k π 0 := by simp [p, Function.update_of_ne (Ne.symm hj)]
    have hpc : p j = v := Function.update_self _ _ _
    have hcard : S.card = k-1 := by dsimp only [S]; rw [card_erase_of_mem hm,middle_card]
    have hk : 1 ≤ k := by
      have hc : 0 < (middle k).card := card_pos.mpr ⟨j,hm⟩
      rw [middle_card] at hc
      omega
    have hpσ : (-1 : ℝ)^S.card = sigma k := by
      rw [hcard,sigma,show k+1 = (k-1)+2 by omega,pow_add]
      norm_num
    rw [hp, ← prod_erase_mul _ _ hm, ← prod_erase_mul _ _ hm,hpc,hprod,hprod,sign_prod,hpσ,
      ite_eq_right hj]
    change (1-base k π 0) * (sigma k*leftWeight k π*(v-3/4)) +
      base k π 0 * (sigma k*(rightWeight k π*(v-1/4))) = _
    ring

theorem last_at_root (k : Nat) (π : Factored.Assignment (P k)) :
    (game k).delta (last k) (interiorPoint k π) = 0 := by
  unfold interiorPoint
  rw [last_line]
  obtain ⟨hB,hAB⟩ := weights_pos k π
  have hA := hB.trans_le hAB
  by_cases hj : pivot k π = 0
  · simp only [rootCoordinate,hj,ite_true]
    have hsum : leftWeight k π + rightWeight k π ≠ 0 := ne_of_gt (add_pos hA hB)
    field_simp
    ring
  · simp only [rootCoordinate,hj,ite_false]
    have hu : 0 < base k π 0 := by linarith [(base_range k π 0).1]
    have hv : 0 < 1-base k π 0 := by linarith [(base_range k π 0).2]
    have hsum : (1-base k π 0)*leftWeight k π+base k π 0*rightWeight k π ≠ 0 :=
      ne_of_gt (add_pos (mul_pos hv hA) (mul_pos hu hB))
    field_simp
    ring

noncomputable def lastSlope (k : Nat) (π : Factored.Assignment (P k)) : ℝ :=
  if pivot k π = 0
  then (-1 : ℝ)^k * (-(leftWeight k π + rightWeight k π))
  else sigma k*((1-base k π 0)*leftWeight k π+base k π 0*rightWeight k π)

theorem lastSlope_ne_zero (k : Nat) (π : Factored.Assignment (P k)) :
    lastSlope k π ≠ 0 := by
  obtain ⟨hB,hAB⟩ := weights_pos k π
  have hA := hB.trans_le hAB
  unfold lastSlope
  split
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (neg_ne_zero.mpr (ne_of_gt (add_pos hA hB)))
  · have hu : 0 < base k π 0 := by linarith [(base_range k π 0).1]
    have hv : 0 < 1-base k π 0 := by linarith [(base_range k π 0).2]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (ne_of_gt (add_pos (mul_pos hv hA) (mul_pos hu hB)))

theorem lastDeriv (k : Nat) (π : Factored.Assignment (P k)) (v : ℝ) :
    HasDerivAt (fun u => (game k).delta (last k)
      (Function.update (base k π) (pivot k π) u)) (lastSlope k π) v := by
  let f := fun u => (game k).delta (last k) (Function.update (base k π) (pivot k π) u)
  have hline : f = fun u => f 0 + u*lastSlope k π := by
    funext u
    unfold f
    simp only [last_line, lastSlope]
    split <;> ring
  change HasDerivAt f _ v
  rw [hline]
  exact (hasDerivAt_const v (f 0)).add ((hasDerivAt_id v).mul_const (lastSlope k π))
    |>.congr_deriv (by simp)

def interiorFace (k : Nat) : Face (k+2) := fun _ => none

private noncomputable def inspectCoord {n : Nat} (j : Fin n) : ℝ →L[ℝ] Profile n :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single j (1 : ℝ))

private theorem update_hasFDerivAt {n : Nat} (p : Profile n) (j : Fin n) (u : ℝ) :
    HasFDerivAt (fun v => Function.update p j v) (inspectCoord j) u := by
  have h : (fun v => Function.update p j v) =
      fun v => p + inspectCoord j (v-p j) := by
    funext v i
    by_cases hi : i = j
    · subst i
      simp [inspectCoord]
    · simp [inspectCoord,Pi.single_eq_of_ne hi,Function.update_of_ne hi]
  rw [h]
  simpa [ContinuousLinearMap.comp_id] using
    ((inspectCoord j).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const (p j))).const_add p

theorem interior_regular (k : Nat) (π : Factored.Assignment (P k)) :
    (game k).RegularOn (interiorFace k) (interiorPoint k π) := by
  let q := last k
  let j := pivot k π
  let x := interiorPoint k π
  let f : Profile (k+2) → Profile (k+2) := fun x i => (game k).delta i x
  let c : P k → ℝ := fun i => if i = 0 then sigma k else 1
  have hrow (i : P k) (hi : i ≠ q) : (fun y => f y i) = fun y =>
      Factored.equation c threshold y i := by
    funext y
    simp [f,functions,q,hi,Factored.equation,c,productRow]
  have hzero (i : P k) : f x i = 0 := by
    by_cases hi : i = q
    · subst i
      exact last_at_root k π
    · have h := congrFun (hrow i hi) x
      have hm : π.val i ∈ (univ : Finset (P k)).erase i :=
        mem_erase.mpr ⟨π.property i,mem_univ _⟩
      have hz := prod_eq_zero (f := fun l => x l - threshold i) hm
        (sub_eq_zero.mpr (row_pivot_value k π hi))
      rw [h]
      simp [Factored.equation,hz]
  have hEq : (game k).equations (interiorFace k) = f := by
    funext y i
    rfl
  refine ⟨?_,?_⟩
  · intro i
    exact ⟨(interior_range k π i).1,(interior_range k π i).2,hzero i⟩
  · rw [hEq]
    let D := fderiv ℝ f x
    have hd : Differentiable ℝ f := by
      apply differentiable_pi.mpr
      intro i
      have hp : ContDiff ℝ 1 (fun p : Profile (k+2) => (game k,p)) :=
        contDiff_const.prodMk contDiff_id
      exact ((RealGame.delta_contDiff i).comp hp).differentiable (by norm_num)
    have hD : HasFDerivAt f D x := (hd x).hasFDerivAt
    have hrowD (i : P k) (hi : i ≠ q) (z : Profile (k+2)) :
        D z i = (c i * ∏ l ∈ (univ.erase i).erase (π.val i), (x l-threshold i)) *
          z (π.val i) := by
      let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P k => ℝ) i
      have hL : HasFDerivAt (fun y => f y i) (L.comp D) x := L.hasFDerivAt.comp x hD
      rw [hrow i hi] at hL
      have hc := hL.unique (Factored.pivot_at c threshold x (π.property i)
        (row_pivot_value k π hi))
      exact congrArg (fun L : Profile (k+2) →L[ℝ] ℝ => L z) hc
    have hc (i : P k) (hi : i ≠ q) :
        c i * (∏ l ∈ (univ.erase i).erase (π.val i), (x l-threshold i)) ≠ 0 := by
      apply mul_ne_zero
      · by_cases he : i = 0 <;> simp [c,he,sigma]
      · apply prod_ne_zero_iff.mpr
        intro l hl he
        exact ne_of_mem_erase hl (row_pivot_unique k π (ne_of_mem_erase (mem_of_mem_erase hl))
          (sub_eq_zero.mp he))
    let W := inspectCoord j
    have hinspect : HasFDerivAt (fun u => Function.update (base k π) j u) W
        (rootCoordinate k π) := update_hasFDerivAt _ _ _
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P k => ℝ) q
    have hcomp := (L.hasFDerivAt.comp x hD).comp (rootCoordinate k π) hinspect
    have hslope := hcomp.unique (lastDeriv k π (rootCoordinate k π)).hasFDerivAt
    have hj : D (W 1) q = lastSlope k π := by
      simpa [L] using congrArg (fun C : ℝ →L[ℝ] ℝ => C 1) hslope
    intro u v huv
    let z := u-v
    have hDz : D z = 0 := by
      change D u = D v at huv
      change D (u-v) = 0
      rw [map_sub,huv,sub_self]
    have hother (l : P k) (hl : l ≠ j) : z l = 0 := by
      obtain ⟨i,rfl⟩ := π.val.surjective l
      have hi : i ≠ q := fun hi => hl (congrArg π.val hi)
      have he := hrowD i hi z
      rw [hDz] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (hc i hi)
    have hrepr : z = (z j) • (W 1) := by
      funext i
      by_cases hi : i = j
      · subst i; simp [W,inspectCoord]
      · simp [W,inspectCoord,Pi.single_eq_of_ne hi,hother i hi]
    have hzj : z j = 0 := by
      have h := congrFun hDz q
      conv_lhs at h => rw [hrepr,map_smul]
      change z j * D (W 1) q = 0 at h
      rw [hj] at h
      exact (mul_eq_zero.mp h).resolve_right (lastSlope_ne_zero k π)
    have hz : z = 0 := by rw [hrepr,hzj,zero_smul]
    exact sub_eq_zero.mp hz

#print axioms interior_regular

end NashBounds.ThreeFacets
