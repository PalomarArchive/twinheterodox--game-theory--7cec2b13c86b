module

public import NashBounds.GridPolynomial
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import all Mathlib.Basic.Real.Basic
import all Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

/-! At the factored game, one row multiple supplies each grid basis
function except those associated with derangements. Interpolating
between this game and arbitrary payoffs gives a polynomial matrix
whose determinant is nonzero at the factored endpoint. -/

namespace NashBounds.DerangementColumns

open Finset Function GridPolynomial Polynomial RealGame
open scoped BigOperators

def node (h : n ≤ d+1) (i : Fin n) : Fin (d+1) := ⟨i.val,i.isLt.trans_le h⟩

def exceptional (h : n ≤ d+1) (w : Grid n d) : Prop :=
  ∀ i : Fin n, ∃ j : Opponent i, w j.val = node h i

theorem exceptional_card (h : n ≤ d+1) :
    Nat.card {w // exceptional h w} ≤ numDerangements n := by
  classical
  let I := {w // exceptional h w}
  let choose (w : I) (i : Fin n) := (w.property i).choose
  have hchoose (w : I) (i : Fin n) : w.val (choose w i).val = node h i :=
    (w.property i).choose_spec
  have hinj (w : I) : Injective fun i => (choose w i).val := by
    intro i j he
    change (choose w i).val = (choose w j).val at he
    have hi := (hchoose w i).symm.trans ((congrArg w.val he).trans (hchoose w j))
    apply Fin.ext
    exact congrArg (fun z : Fin (d+1) => z.val) hi
  let perm (w : I) := Equiv.ofBijective (fun i => (choose w i).val)
    ⟨hinj w, Finite.surjective_of_injective (hinj w)⟩
  let f : I → derangements (Fin n) := fun w => ⟨perm w,fun i => (choose w i).property⟩
  have hf : Injective f := by
    intro u v he
    apply Subtype.ext
    funext j
    obtain ⟨i,hi⟩ := (perm u).surjective j
    have hperm : perm u = perm v := congrArg Subtype.val he
    change (choose u i).val = j at hi
    have hj : (choose v i).val = j := by
      exact (congrArg (fun p : Fin n ≃ Fin n => p i) hperm).symm.trans hi
    calc
      u.val j = u.val (choose u i).val := congrArg u.val hi.symm
      _ = node h i := hchoose u i
      _ = v.val (choose v i).val := (hchoose v i).symm
      _ = v.val j := congrArg v.val hj
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := derangements (Fin n)),
    card_derangements_eq_numDerangements, Fintype.card_fin] at hb
  exact hb

noncomputable def missed (h : n ≤ d+1) {w : Grid n d} (hw : ¬ exceptional h w) : Fin n :=
  (not_forall.mp hw).choose

private theorem missed_ne (h : n ≤ d+1) {w : Grid n d} (hw : ¬ exceptional h w)
    {j : Fin n} (hj : j ≠ missed h hw) : w j ≠ node h (missed h hw) :=
  fun h' => (not_forall.mp hw).choose_spec ⟨⟨j,hj⟩,h'⟩

noncomputable def gridFactor {d : Nat} (w : Fin (d+1)) (omitRoots : Finset (Fin (d+1))) :
    ℝ[X] :=
  ∏ k ∈ (univ.erase w) \ omitRoots, (X - C (k.val : ℝ))

private theorem gridFactor_base_degree {d : Nat} (w : Fin (d+1)) :
    (gridFactor w ∅).natDegree = d := by
  rw [gridFactor, sdiff_empty, natDegree_finsetProd_X_sub_C_eq_card,
    card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
  omega

private theorem gridFactor_omit_degree {d : Nat} {w v : Fin (d+1)} (h : v ≠ w) :
    (gridFactor w {v}).natDegree + 1 ≤ d := by
  have hv : v ∈ (univ : Finset (Fin (d+1))).erase w := mem_erase.mpr ⟨h,mem_univ _⟩
  have hc := card_pos.mpr ⟨v,hv⟩
  rw [gridFactor, natDegree_finsetProd_X_sub_C_eq_card, sdiff_singleton_eq_erase,
    card_erase_of_mem hv]
  simpa [card_erase_of_mem (mem_univ w)] using (show _ by omega : ((univ.erase w).card-1)+1 ≤ (univ.erase w).card)

private theorem gridFactor_restore {d : Nat} {w v : Fin (d+1)} (h : v ≠ w) :
    (X - C (v.val : ℝ)) * gridFactor w {v} = gridFactor w ∅ := by
  rw [gridFactor, gridFactor, sdiff_singleton_eq_erase, sdiff_empty, mul_comm]
  exact prod_erase_mul _ _ (mem_erase.mpr ⟨h,mem_univ _⟩)

noncomputable def basisFunction (w : Grid n d) (x : Profile n) : ℝ :=
  ∏ j : Fin n, (gridFactor (w j) ∅).eval (x j)

noncomputable def multiplier (h : n ≤ d+1) (w : Grid n d) (i : Fin n) (x : Profile n) : ℝ :=
  ∏ j : Fin n, (gridFactor (w j) (if j = i then ∅ else {node h i})).eval (x j)

noncomputable def column (h : n ≤ d+1) (g : RealGame n) (w : Grid n d) (x : Profile n) : ℝ := by
  classical
  exact if hw : exceptional h w then basisFunction w x
    else g.delta (missed h hw) x * multiplier h w (missed h hw) x

theorem column_vanish (h : n ≤ d+1) {g : RealGame n} {x : Profile n}
    (hx : ∀ i, g.delta i x = 0) {w : Grid n d} (hw : ¬ exceptional h w) :
    column h g w x = 0 := by simp [column,hw,hx]

theorem column_degree (h : n ≤ d+1) (g : RealGame n) (w : Grid n d) :
    DegreeBound d (column h g w) := by
  intro j
  by_cases hw : exceptional h w
  · have he : column h g w = basisFunction w := by funext x; simp [column,hw]
    rw [he]
    have ht := coordinate_product (fun j => gridFactor (w j) ∅) j
    unfold basisFunction
    simpa only [gridFactor_base_degree] using ht
  · have he : column h g w = fun x => g.delta (missed h hw) x * multiplier h w (missed h hw) x := by
      funext x
      simp [column,hw]
    rw [he]
    let i := missed h hw
    let p := fun k => gridFactor (w k) (if k = i then ∅ else {node h i})
    have hp : DegreeIn (p j).natDegree j (multiplier h w i) := coordinate_product p j
    by_cases hj : j = i
    · subst j
      have hp' : DegreeIn d i (multiplier h w i) := by
        simpa [p, gridFactor_base_degree] using hp
      simpa only [zero_add] using (delta_degree_self g i).mul hp'
    · apply ((delta_degree g i j).mul hp).mono
      have hne := (missed_ne h hw hj).symm
      have hk := gridFactor_omit_degree hne
      simpa only [p,ite_eq_right hj, Nat.add_comm 1] using hk

noncomputable def benchmark (n : Nat) : RealGame n :=
  RealGame.ofFunctions fun i x => ∏ j ∈ (univ : Finset (Fin n)).erase i, (x j-i.val)

theorem benchmark_delta (i : Fin n) (x : Profile n) :
    (benchmark n).delta i x = ∏ j ∈ (univ : Finset (Fin n)).erase i, (x j-i.val) := by
  unfold benchmark
  apply RealGame.delta_ofFunctions
  · intro j
    exact separatelyAffine_prod_sub _ _
  · intro j
    exact ignores_prod_sub _ (notMem_erase _ _)

private theorem benchmark_column (h : n ≤ d+1) (w : Grid n d) :
    column h (benchmark n) w = basisFunction w := by
  funext x
  by_cases hw : exceptional h w
  · simp [column,hw]
  · simp only [column, dite_eq_right hw, benchmark_delta]
    let i := missed h hw
    have he : (∏ j ∈ (univ : Finset (Fin n)).erase i, (x j-i.val)) =
        ∏ j : Fin n, if j = i then 1 else x j-i.val := by
      rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl,mul_one]
      refine prod_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm
    rw [he]
    unfold multiplier basisFunction
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj, i]
    · have hr := congrArg (Polynomial.eval (x j)) (gridFactor_restore (missed_ne h hw hj).symm)
      simpa [node, hj, i] using hr

private theorem gridFactor_eq_zero_at {d : Nat} {w v : Fin (d+1)} (h : v ≠ w) :
    (gridFactor w ∅).eval (v.val : ℝ) = 0 := by
  rw [gridFactor, sdiff_empty, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩) (by simp)

private theorem gridFactor_nonzero_at {d : Nat} (w : Fin (d+1)) :
    (gridFactor w ∅).eval (w.val : ℝ) ≠ 0 := by
  rw [gridFactor, sdiff_empty, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  have he : (w.val : ℝ) ≠ j.val := by
    intro h
    exact (ne_of_mem_erase hj) (Fin.ext (by exact_mod_cast h.symm))
  simpa using sub_ne_zero.mpr he

private theorem basis_grid_zero {w v : Grid n d} (h : v ≠ w) :
    basisFunction w (gridPoint v) = 0 := by
  have he : ∃ i, v i ≠ w i := by
    by_contra! ht
    exact h (funext ht)
  obtain ⟨i,hi⟩ := he
  exact prod_eq_zero (mem_univ i) (gridFactor_eq_zero_at hi)

private theorem basis_grid_nonzero (w : Grid n d) :
    basisFunction w (gridPoint w) ≠ 0 :=
  prod_ne_zero_iff.mpr (fun j _ => gridFactor_nonzero_at (w j))

noncomputable def gridMatrix (h : n ≤ d+1) (g : RealGame n) : Matrix (Grid n d) (Grid n d) ℝ :=
  Matrix.of fun v w => column h g w (gridPoint v)

theorem benchmark_matrix_det (h : n ≤ d+1) :
    (gridMatrix h (benchmark n)).det ≠ 0 := by
  classical
  have he : gridMatrix h (benchmark n) = Matrix.diagonal (fun w => basisFunction w (gridPoint w)) := by
    ext v w
    change column h (benchmark n) w (gridPoint v) = _
    rw [benchmark_column]
    by_cases hv : v = w
    · subst v
      simp
    · rw [Matrix.diagonal_apply_ne _ hv, basis_grid_zero hv]
  rw [he, Matrix.det_diagonal]
  exact prod_ne_zero_iff.mpr fun w _ => basis_grid_nonzero w

private theorem interpolate_mix (f g : (Fin n → Bool) → ℝ) (t : ℝ) (x : Profile n) :
    (Poly.tabulate (fun v => (1-t)*f v+t*g v)).interpolate x =
      (1-t)*(Poly.tabulate f).interpolate x+t*(Poly.tabulate g).interpolate x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Poly.tabulate, Poly.interpolate, ih]
    ring

noncomputable def gameLine (g : RealGame n) (t : ℝ) : RealGame n :=
  fun i v => (1-t)*g i v+t*(benchmark n) i v

theorem continuous_gameLine (g : RealGame n) : Continuous (gameLine g) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro v
  exact ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

@[simp] theorem gameLine_zero (g : RealGame n) : gameLine g 0 = g := by
  funext i v
  simp [gameLine]

@[simp] theorem gameLine_one (g : RealGame n) : gameLine g 1 = benchmark n := by
  funext i v
  simp [gameLine]

private theorem column_gameLine (h : n ≤ d+1) (g : RealGame n) (t : ℝ)
    (w : Grid n d) (x : Profile n) :
    column h (gameLine g t) w x = (1-t)*column h g w x+t*column h (benchmark n) w x := by
  by_cases hw : exceptional h w
  · simp only [column,dite_eq_left hw]
    ring
  · simp only [column,dite_eq_right hw]
    have hline : (gameLine g t).delta (missed h hw) x =
        (1-t)*g.delta (missed h hw) x+t*(benchmark n).delta (missed h hw) x :=
      interpolate_mix _ _ _ _
    rw [hline]
    ring

noncomputable def detPolynomial (h : n ≤ d+1) (g : RealGame n) : ℝ[X] :=
  Matrix.det (Matrix.of fun v w : Grid n d =>
    (1-X)*C (gridMatrix h g v w) + X*C (gridMatrix h (benchmark n) v w))

theorem eval_detPolynomial (h : n ≤ d+1) (g : RealGame n) (t : ℝ) :
    (detPolynomial h g).eval t = (gridMatrix h (gameLine g t)).det := by
  rw [detPolynomial, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext v w
  change ((1-X)*C (gridMatrix h g v w)+X*C (gridMatrix h (benchmark n) v w)).eval t =
    column h (gameLine g t) w (gridPoint v)
  rw [column_gameLine]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C]
  rfl

theorem detPolynomial_ne_zero (h : n ≤ d+1) (g : RealGame n) : detPolynomial h g ≠ 0 := by
  intro he
  have hdet := eval_detPolynomial h g 1
  rw [he, eval_zero, gameLine_one] at hdet
  exact benchmark_matrix_det h hdet.symm

end NashBounds.DerangementColumns
