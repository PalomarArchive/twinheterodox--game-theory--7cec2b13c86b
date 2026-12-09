module

public import NashBounds.DerangementColumns
public import NashBounds.TwoMixers
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

/-! The fully mixed bound. A nonsingular grid matrix makes all
grid-polynomial functions linear combinations of its columns. At
the common payoff zeros, only the derangement columns survive.
The rank argument applies after arbitrarily small payoff changes. -/

namespace NashBounds.DerangementBound

open DerangementColumns Filter Finset Function GridPolynomial Polynomial RealGame Set
open scoped BigOperators Topology

private noncomputable def separatingCoord {p : Fin k → Profile n} (hp : Injective p)
    {a b : Fin k} (h : a ≠ b) : Fin n :=
  (Function.ne_iff.mp (fun h' => h (hp h'))).choose

private theorem separatingCoord_ne {p : Fin k → Profile n} (hp : Injective p)
    {a b : Fin k} (h : a ≠ b) :
    p a (separatingCoord hp h) ≠ p b (separatingCoord hp h) :=
  (Function.ne_iff.mp (fun h' => h (hp h'))).choose_spec

private noncomputable def separationFactor {p : Fin k → Profile n} (hp : Injective p)
    (a b : Fin k) (x : Profile n) : ℝ :=
  if h : a = b then 1
  else
    let i := separatingCoord hp h
    (x i-p b i)/(p a i-p b i)

private theorem separationFactor_affine {p : Fin k → Profile n} (hp : Injective p)
    (a b : Fin k) : SeparatelyAffine (separationFactor hp a b) := by
  by_cases h : a = b
  · intro x i
    simp only [separationFactor,dite_eq_left h]
    ring
  · have he : separationFactor hp a b = fun x =>
        (x (separatingCoord hp h)-p b (separatingCoord hp h)) /
          (p a (separatingCoord hp h)-p b (separatingCoord hp h)) := by
      funext x
      simp [separationFactor,h]
    rw [he]
    let j := separatingCoord hp h
    have hh := separatelyAffine_smul (p a j-p b j)⁻¹
      (separatelyAffine_prod_sub ({j} : Finset (Fin n)) (p b j))
    simpa [div_eq_inv_mul] using hh

private noncomputable def rootBasis {p : Fin k → Profile n} (hp : Injective p)
    (a : Fin k) (x : Profile n) : ℝ :=
  ∏ b : Fin k, separationFactor hp a b x

private theorem rootBasis_eval {p : Fin k → Profile n} (hp : Injective p) (a b : Fin k) :
    rootBasis hp a (p b) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp only [rootBasis]
    apply prod_eq_one
    intro b _
    by_cases hb : a = b
    · simp [separationFactor,hb]
    · simp [separationFactor,hb, sub_ne_zero.mpr (separatingCoord_ne hp hb)]
  · rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ b) (by simp [separationFactor,h])

private theorem rootBasis_degree {p : Fin k → Profile n} (hp : Injective p) (a : Fin k) :
    DegreeBound k (rootBasis hp a) := by
  unfold rootBasis
  simpa only [Finset.card_fin] using product_of_affine univ (separationFactor hp a)
    (fun b _ => of_separatelyAffine (separationFactor_affine hp a b))

private theorem interpolation_at_roots {p : Fin k → Profile n} (hp : Injective p)
    {d : Nat} (hd : k ≤ d) (y : Fin k → ℝ) :
    ∃ f : Profile n → ℝ, DegreeBound d f ∧ ∀ a, f (p a) = y a := by
  refine ⟨fun x => ∑ a : Fin k, y a*rootBasis hp a x, ?_, ?_⟩
  · apply DegreeBound.sum
    intro a _ i
    exact ((rootBasis_degree hp a i).mono hd).const_mul (y a)
  · intro a
    simp [rootBasis_eval, mul_ite, Finset.sum_ite_eq']

theorem bound_of_gridMatrix {g : RealGame n} {d : Nat} (hn : n ≤ d+1) (hk : k ≤ d)
    (hdet : (gridMatrix hn g).det ≠ 0) {p : Fin k → Profile n} (hp : Injective p)
    (hroot : ∀ a i, g.delta i (p a) = 0) :
    k ≤ numDerangements n := by
  classical
  let I := {w : Grid n d // exceptional hn w}
  let M : Matrix (Fin k) I ℝ := fun a w => column hn g w.val (p a)
  have hM : Surjective M.mulVec := by
    intro y
    obtain ⟨f,hf,hfy⟩ := interpolation_at_roots hp hk y
    have hG := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((gridMatrix hn g).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
    obtain ⟨c,hc⟩ := hG (fun v => f (gridPoint v))
    let F (x : Profile n) := ∑ w : Grid n d, column hn g w x * c w
    have hF : DegreeBound d F := by
      apply DegreeBound.sum
      intro w _ i
      simpa only [mul_comm] using (column_degree hn g w i).const_mul (c w)
    have hEq : F = f := grid_unique hF hf (fun v => congrFun hc v)
    refine ⟨fun w => c w.val,?_⟩
    funext a
    have hzero : (∑ w ∈ univ.filter (fun w : Grid n d => ¬ exceptional hn w),
        column hn g w (p a)*c w) = 0 := by
      apply sum_eq_zero
      intro w hw
      rw [column_vanish hn (hroot a) (mem_filter.mp hw).2, zero_mul]
    have hsum : (∑ w : I, column hn g w.val (p a)*c w.val) = F (p a) := by
      have hmem (w : Grid n d) : w ∈ univ.filter (exceptional hn) ↔ exceptional hn w := by
        simp
      rw [Finset.sum_subtype (univ.filter (exceptional hn)) hmem
        (fun w => column hn g w (p a)*c w) |>.symm]
      change _ = ∑ w : Grid n d, column hn g w (p a)*c w
      have ht := sum_filter_add_sum_filter_not (univ : Finset (Grid n d)) (exceptional hn)
        (fun w => column hn g w (p a)*c w)
      rwa [hzero, add_zero] at ht
    change (∑ w : I, column hn g w.val (p a)*c w.val) = y a
    rw [hsum,hEq,hfy]
  have hle := M.mulVecLin.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hM, finrank_top] at hle
  have hfin : k ≤ Nat.card I := by
    simpa only [Module.finrank_pi, Fintype.card_fin, Nat.card_eq_fintype_card] using hle
  exact hfin.trans (exceptional_card hn)

theorem fully_mixed_family {g : RealGame n} {p : Fin k → Profile n}
    (hp : Injective p) (hreg : ∀ a, g.RegularOn (Face.full n) (p a)) :
    k ≤ numDerangements n := by
  let d := max n k
  have hn : n ≤ d+1 := (le_max_left _ _).trans (Nat.le_succ _)
  have hk : k ≤ d := le_max_right _ _
  have ht : Tendsto (gameLine g) (𝓝 0) (𝓝 g) := by
    have hc : ContinuousAt (gameLine g) (0 : ℝ) := (continuous_gameLine g).continuousAt
    simpa only [gameLine_zero] using hc.tendsto
  have hfamily := ht.eventually (regularFamily_eventually (s := fun _ : Fin k => Face.full n) hp hreg)
  obtain ⟨U,hU,hopen,h0⟩ := eventually_nhds_iff.mp hfamily
  have hfinite := finite_setOfPred_isRoot (detPolynomial_ne_zero hn g)
  obtain ⟨t,htU,htpol⟩ := dense_iff_inter_open.mp (hfinite.countable.dense_compl ℝ) U hopen ⟨0,h0⟩
  obtain ⟨q,hq,hqr⟩ := hU t htU
  have hdet : (gridMatrix hn (gameLine g t)).det ≠ 0 := by
    intro he
    exact htpol ((eval_detPolynomial hn g t).trans he)
  exact bound_of_gridMatrix hn hk hdet hq (fun a i => ((hqr a).1 i).2.2)

#print axioms fully_mixed_family

end NashBounds.DerangementBound
