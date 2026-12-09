module

public import NashBounds.Multiaffine
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! A function polynomial of separately bounded degree is determined
by its values on a Cartesian grid of the requisite size. -/

namespace NashBounds.GridPolynomial

open Finset Function Polynomial
open scoped BigOperators

def DegreeIn (d : Nat) (i : Fin n) (f : Profile n → ℝ) : Prop :=
  ∀ x : Profile n, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ z : ℝ, p.eval z = f (update x i z)

def DegreeBound (d : Nat) (f : Profile n → ℝ) : Prop :=
  ∀ i, DegreeIn d i f

theorem DegreeIn.mono {i : Fin n} {f : Profile n → ℝ} {d e : Nat}
    (h : DegreeIn d i f) (hde : d ≤ e) : DegreeIn e i f := by
  intro x
  obtain ⟨p,hp,he⟩ := h x
  exact ⟨p,hp.trans hde,he⟩

theorem DegreeIn.add {i : Fin n} {f g : Profile n → ℝ} {d : Nat}
    (hf : DegreeIn d i f) (hg : DegreeIn d i g) : DegreeIn d i (fun x => f x + g x) := by
  intro x
  obtain ⟨p,hp,he⟩ := hf x
  obtain ⟨q,hq,he'⟩ := hg x
  exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,fun z => by simp [he,he']⟩

theorem DegreeIn.mul {i : Fin n} {f g : Profile n → ℝ} {d e : Nat}
    (hf : DegreeIn d i f) (hg : DegreeIn e i g) : DegreeIn (d+e) i (fun x => f x * g x) := by
  intro x
  obtain ⟨p,hp,he⟩ := hf x
  obtain ⟨q,hq,he'⟩ := hg x
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun z => by simp [he,he']⟩

theorem DegreeIn.const_mul {i : Fin n} {f : Profile n → ℝ} {d : Nat}
    (hf : DegreeIn d i f) (c : ℝ) : DegreeIn d i (fun x => c * f x) := by
  intro x
  obtain ⟨p,hp,he⟩ := hf x
  exact ⟨C c*p,(natDegree_C_mul_le _ _).trans hp,fun z => by simp [he]⟩

theorem DegreeIn.const {i : Fin n} (c : ℝ) (d : Nat) :
    DegreeIn d i (fun _ => c) := fun _ => ⟨C c,by simp,by simp⟩

theorem of_separatelyAffine {f : Profile n → ℝ} (hf : SeparatelyAffine f) :
    DegreeBound 1 f := by
  intro i x
  let a := f (update x i 0)
  let b := f (update x i 1)
  refine ⟨C a + X * C (b-a), natDegree_add_le_of_degree_le (by simp)
    ((natDegree_mul_le (p := X) (q := C (b-a))).trans (by simp)), ?_⟩
  intro z
  have he := hf (update x i z) i
  simp only [update_self, update_idem] at he
  rw [he]
  simp [a,b]
  ring

theorem delta_degree (g : RealGame n) (i : Fin n) : DegreeBound 1 (g.delta i) :=
  of_separatelyAffine (g.delta_separatelyAffine i)

theorem delta_degree_self (g : RealGame n) (i : Fin n) : DegreeIn 0 i (g.delta i) := by
  intro x
  exact ⟨C (g.delta i x),by simp,fun z => by simp [g.delta_update_self i x z]⟩

theorem coordinate_product (p : Fin n → ℝ[X]) (i : Fin n) :
    DegreeIn (p i).natDegree i (fun x => ∏ j : Fin n, (p j).eval (x j)) := by
  intro x
  let a := ∏ j ∈ (univ : Finset (Fin n)).erase i, (p j).eval (x j)
  refine ⟨C a*p i,natDegree_C_mul_le _ _,?_⟩
  intro z
  simp only [eval_mul,eval_C]
  rw [← prod_erase_mul _ _ (mem_univ i),update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (ne_of_mem_erase hj)]

theorem DegreeBound.sum {ι : Type*} (s : Finset ι) {f : ι → Profile n → ℝ} {d : Nat}
    (hf : ∀ i ∈ s, DegreeBound d (f i)) :
    DegreeBound d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [sum_empty]
    exact DegreeIn.const (i := j) (0 : ℝ) d
  | @insert a s ha ih =>
    intro j
    simpa only [sum_insert ha] using (hf a (mem_insert_self _ _) j).add
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) j)

theorem product_of_affine {ι : Type*} (s : Finset ι) (f : ι → Profile n → ℝ)
    (hf : ∀ i ∈ s, DegreeBound 1 (f i)) :
    DegreeBound s.card (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [card_empty, prod_empty]
    exact DegreeIn.const (i := j) (1 : ℝ) 0
  | @insert a s ha ih =>
    intro j
    have h := (ih (fun i hi => hf i (mem_insert_of_mem hi)) j).mul (hf a (mem_insert_self _ _) j)
    have he : (fun x => ∏ i ∈ insert a s, f i x) = fun x => (∏ i ∈ s, f i x)*f a x := by
      funext x
      rw [prod_insert ha, mul_comm]
    rw [he,card_insert_of_notMem ha]
    exact h

abbrev Grid (n d : Nat) := Fin n → Fin (d+1)

def gridPoint (w : Grid n d) : Profile n := fun j => (w j).val

theorem grid_unique {f g : Profile n → ℝ} {d : Nat} (hf : DegreeBound d f)
    (hg : DegreeBound d g) (hgrid : ∀ w : Grid n d, f (gridPoint w) = g (gridPoint w)) : f = g := by
  classical
  have h (S : Finset (Fin n)) :
      ∀ x : Profile n, (∀ i ∉ S, ∃ j : Fin (d+1), x i = (j.val : ℝ)) → f x = g x := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      choose w hw using (fun i => hx i (notMem_empty _))
      have he : x = gridPoint w := funext hw
      rw [he]
      exact hgrid w
    | @insert i S hi ih =>
      intro x hx
      obtain ⟨p,hp,hev⟩ := hf i x
      obtain ⟨q,hq,hew⟩ := hg i x
      have hz : p-q = 0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun j : Fin (d+1) => (j.val : ℝ))
        · intro a b he
          change (a.val : ℝ) = (b.val : ℝ) at he
          exact Fin.ext (by exact_mod_cast he)
        · intro a
          rw [eval_sub, hev, hew, sub_eq_zero]
          apply ih
          intro j hj
          by_cases he : j = i
          · subst j
            exact ⟨a,update_self ..⟩
          · rw [update_of_ne he]
            exact hx j (by simp [he,hj])
        · rw [Fintype.card_fin]
          exact (natDegree_sub_le _ _).trans_lt (Nat.lt_succ_of_le (max_le hp hq))
      have he := congrArg (Polynomial.eval (x i)) (sub_eq_zero.mp hz)
      simpa only [hev,hew,update_eq_self] using he
  funext x
  exact h univ x (fun i hi => (hi (mem_univ i)).elim)

end NashBounds.GridPolynomial
