module

public import NashBounds.GameModel

@[expose] public section

/-! Characterizing payoff interpolation by coordinatewise affinity.
This lets the factored equations in Section 5 be used directly as the
payoff differences of finite binary-action games. -/

namespace NashBounds

open Finset
open scoped BigOperators

def bitPoint (v : Fin n → Bool) : Profile n := fun i => action (v i)

def SeparatelyAffine (f : Profile n → ℝ) : Prop :=
  ∀ x i, f x = (1-x i)*f (Function.update x i 0) + x i*f (Function.update x i 1)

namespace Poly

theorem interpolate_nonpos (f : (Fin n → Bool) → ℝ) (hf : ∀ v, f v ≤ 0)
    (x : Profile n) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (tabulate f).interpolate x ≤ 0 := by
  induction n with
  | zero => exact hf Fin.elim0
  | succ n ih =>
    let p (b : Bool) := (tabulate fun v => f (Fin.cons b v)).interpolate (Fin.tail x)
    have hp (b : Bool) : p b ≤ 0 := ih _ (fun v => hf (Fin.cons b v)) _ (fun j => hx j.succ)
    change p false + x 0 * (p true - p false) ≤ 0
    have he : p false + x 0 * (p true - p false) = (1-x 0)*p false + x 0*p true := by ring
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx 0).2) (hp false))
      (mul_nonpos_of_nonneg_of_nonpos (hx 0).1 (hp true))

theorem interpolate_separatelyAffine (f : (Fin n → Bool) → ℝ) :
    SeparatelyAffine (tabulate f).interpolate := by
  intro x i
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · simp [tabulate, interpolate, Fin.tail_update_zero]
      ring
    · intro j
      have h (b : Bool) := ih (fun v => f (Fin.cons b v)) (Fin.tail x) j
      simp only [tabulate, interpolate, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      conv_lhs => rw [h false, h true]
      simp only [Fin.tail_def]
      ring

theorem interpolate_vertices (f : (Fin n → Bool) → ℝ) (v : Fin n → Bool) :
    (tabulate f).interpolate (bitPoint v) = f v := by
  induction n with
  | zero =>
    have he : Fin.elim0 = v := Subsingleton.elim _ _
    simp only [tabulate, interpolate, he]
  | succ n ih =>
    have he : Fin.tail (bitPoint v) = bitPoint (Fin.tail v) := rfl
    simp only [tabulate, interpolate, he, ih]
    have hv : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    cases h : v 0 <;> simp [bitPoint, action, h] at hv ⊢ <;> exact congrArg f hv

theorem interpolate_eq_of_separatelyAffine (f : Profile n → ℝ) (hf : SeparatelyAffine f)
    (x : Profile n) : (tabulate (fun v => f (bitPoint v))).interpolate x = f x := by
  induction n with
  | zero =>
    have h : bitPoint Fin.elim0 = x := Subsingleton.elim _ _
    simp only [tabulate, interpolate, h]
  | succ n ih =>
    let edge (u : ℝ) : Profile n → ℝ := fun p => f (Fin.cons u p)
    have hedge (u : ℝ) : SeparatelyAffine (edge u) := by
      intro p i
      have h := hf (Fin.cons u p) i.succ
      have hup (a : ℝ) :
          Function.update (Fin.cons u p : Profile (n+1)) i.succ a = Fin.cons u (Function.update p i a) := by
        funext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · by_cases hEq : j'=i <;> simp [Function.update, hEq]
      rwa [hup,hup,Fin.cons_succ] at h
    have hbp (b : Bool) (v : Fin n → Bool) :
        bitPoint (Fin.cons b v) = Fin.cons (action b) (bitPoint v) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have ht (b : Bool) :
        (tabulate fun v : Fin n → Bool => f (bitPoint (Fin.cons b v))).interpolate (Fin.tail x) =
          edge (action b) (Fin.tail x) := by
      simp_rw [hbp]
      exact ih _ (hedge _) _
    simp only [tabulate,interpolate,ht,action, Bool.false_eq_true, ite_false, ite_true]
    have hup (a : ℝ) : Function.update x 0 a = Fin.cons a (Fin.tail x) := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.tail]
    have he := hf x (0 : Fin (n+1))
    rw [hup,hup] at he
    change f x = (1-x 0)*edge 0 (Fin.tail x) + x 0*edge 1 (Fin.tail x) at he
    rw [he]
    ring

end Poly

theorem separatelyAffine_nonpos {f : Profile n → ℝ} (ha : SeparatelyAffine f)
    (h : ∀ v, f (bitPoint v) ≤ 0) (x : Profile n) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    f x ≤ 0 := by
  rw [← Poly.interpolate_eq_of_separatelyAffine f ha x]
  exact Poly.interpolate_nonpos _ h x hx

theorem separatelyAffine_neg {f : Profile n → ℝ} (h : SeparatelyAffine f) :
    SeparatelyAffine (-f) := by
  intro x i
  change -f x = (1 - x i) * -f (Function.update x i 0) + x i * -f (Function.update x i 1)
  rw [h x i]
  ring

theorem separatelyAffine_prod_sub_each (S : Finset (Fin n)) (a : Fin n → ℝ) :
    SeparatelyAffine (fun x : Profile n => ∏ j ∈ S, (x j-a j)) := by
  intro x i
  have hu (r : ℝ) :
      (∏ j ∈ S.erase i, (Function.update x i r j-a j)) = ∏ j ∈ S.erase i, (x j-a j) := by
    apply prod_congr rfl
    intro j hj
    simp [Function.update_of_ne (ne_of_mem_erase hj)]
  dsimp only
  by_cases hi : i ∈ S
  · rw [← prod_erase_mul S (fun j => x j-a j) hi,
        ← prod_erase_mul S (fun j => Function.update x i 0 j-a j) hi,
        ← prod_erase_mul S (fun j => Function.update x i 1 j-a j) hi]
    simp only [hu,Function.update_self]
    ring
  · have h₀ := hu 0
    have h₁ := hu 1
    rw [erase_eq_of_notMem hi] at h₀ h₁
    rw [h₀,h₁]
    ring

theorem separatelyAffine_prod_sub (S : Finset (Fin n)) (a : ℝ) :
    SeparatelyAffine (fun x : Profile n => ∏ j ∈ S, (x j-a)) :=
  separatelyAffine_prod_sub_each S (fun _ => a)

theorem separatelyAffine_smul (c : ℝ) {f : Profile n → ℝ} (h : SeparatelyAffine f) :
    SeparatelyAffine (fun x => c * f x) := by
  intro x i
  dsimp only
  rw [h x i]
  ring

def Ignores (f : Profile n → ℝ) (i : Fin n) : Prop :=
  ∀ x a, f (Function.update x i a) = f x

theorem ignores_prod_sub {S : Finset (Fin n)} (a : ℝ) {i : Fin n} (hi : i ∉ S) :
    Ignores (fun x : Profile n => ∏ j ∈ S, (x j-a)) i := by
  intro x r
  apply prod_congr rfl
  intro j hj
  have hj' : j ≠ i := fun he => hi (he ▸ hj)
  simp [Function.update_of_ne hj']

theorem separatelyAffine_blend {f g : Profile n → ℝ} {i : Fin n}
    (hf : SeparatelyAffine f) (hg : SeparatelyAffine g) (hfi : Ignores f i) (hgi : Ignores g i) :
    SeparatelyAffine (fun x => (1-x i)*f x + x i*g x) := by
  intro x j
  by_cases he : j=i
  · subst j
    simp [hfi x 0,hgi x 1]
  · simp only [Function.update_of_ne (Ne.symm he)]
    conv_lhs => rw [hf x j,hg x j]
    ring

namespace RealGame

theorem delta_separatelyAffine (g : RealGame n) (i : Fin n) :
    SeparatelyAffine (g.delta i) :=
  Poly.interpolate_separatelyAffine _

@[simp] theorem delta_bitPoint (g : RealGame n) (i : Fin n) (v : Fin n → Bool) :
    g.delta i (bitPoint v) = g i (fun j => v j.val) :=
  Poly.interpolate_vertices _ _

noncomputable def ofFunctions (f : Fin n → Profile n → ℝ) : RealGame n :=
  fun i w => f i (bitPoint fun j => if h : j ≠ i then w ⟨j,h⟩ else false)

theorem delta_ofFunctions (f : Fin n → Profile n → ℝ)
    (ha : ∀ i, SeparatelyAffine (f i)) (hi : ∀ i, Ignores (f i) i)
    (i : Fin n) (x : Profile n) : (ofFunctions f).delta i x = f i x := by
  unfold delta
  rw [← Poly.interpolate_eq_of_separatelyAffine (f i) (ha i) x]
  congr 2
  funext v
  unfold ofFunctions
  have h : bitPoint (fun j => if h : j ≠ i then v (⟨j,h⟩ : Opponent i).val else false) =
      Function.update (bitPoint v) i 0 := by
    funext j
    by_cases e : j = i
    · subst j; simp [bitPoint,action]
    · simp [bitPoint,e,Function.update_of_ne]
  rw [h,hi i]

end RealGame
end NashBounds
