module

public import NashBounds.QuadraticNumbers

@[expose] public section

/-! Exhaustive linear and quadratic elimination. A failed elimination
is recorded separately from an empty set of roots. -/

namespace NashBounds
namespace Elimination

structure Formula where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def Formula.constant (p : Formula) (x : ℝ) : ℝ := p.a + p.b*x
def Formula.linear (p : Formula) (x : ℝ) : ℝ := p.c + p.d*x
def Formula.eval (p : Formula) (x y : ℝ) : ℝ := p.constant x + p.linear x*y

structure Radical where
  discriminant : ℚ
  root : Quadratic discriminant

def Radical.rational (x : ℚ) : Radical := ⟨0,Quadratic.rational x⟩
noncomputable def Radical.eval (x : Radical) : ℝ := x.root.eval

def univariate (a b c : ℚ) : Option (List Radical) :=
  if a = 0 then
    if b = 0 then if c = 0 then none else some []
    else some [Radical.rational (-c/b)]
  else
    let disc := b*b-4*a*c
    if disc < 0 then some []
    else if disc = 0 then some [Radical.rational (-b/(2*a))]
    else some [⟨disc,⟨-b/(2*a),-1/(2*a)⟩⟩,⟨disc,⟨-b/(2*a),1/(2*a)⟩⟩]

theorem univariate_nonneg {a b c : ℚ} {xs : List Radical} (h : univariate a b c = some xs)
    {x : Radical} (hx : x ∈ xs) : 0 ≤ x.discriminant := by
  unfold univariate at h
  split at h
  · split at h
    · split at h <;> simp_all
    · simp only [Option.some.injEq] at h
      subst xs
      simp [Radical.rational] at hx ⊢
      subst x
      exact le_rfl
  · dsimp only at h
    split at h
    · simp_all
    · rename_i hn
      split at h
      · simp only [Option.some.injEq] at h
        subst xs
        simp only [List.mem_singleton] at hx
        subst x
        exact le_rfl
      · simp only [Option.some.injEq] at h
        subst xs
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> exact le_of_not_gt hn

theorem univariate_complete {a b c : ℚ} {xs : List Radical} (h : univariate a b c = some xs)
    {x : ℝ} (hx : (a : ℝ)*x*x+b*x+c = 0) : ∃ y ∈ xs, y.eval = x := by
  unfold univariate at h
  split at h
  · rename_i ha
    have ha' : (a : ℝ) = 0 := by exact_mod_cast ha
    split at h
    · rename_i hb
      have hb' : (b : ℝ) = 0 := by exact_mod_cast hb
      split at h
      · contradiction
      · rename_i hc
        exfalso
        exact hc (by exact_mod_cast (show (c : ℝ) = 0 by simpa [ha',hb'] using hx))
    · rename_i hb
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      simp only [Option.some.injEq] at h
      subst xs
      refine ⟨_,List.mem_singleton_self _,?_⟩
      simp only [Radical.eval,Radical.rational,Quadratic.eval_rational]
      push_cast
      apply (div_eq_iff hb').mpr
      rw [ha',zero_mul,zero_mul,zero_add] at hx
      linarith
  · rename_i ha
    dsimp only at h
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    let disc : ℚ := b*b-4*a*c
    have hcast : (disc : ℝ) = (b : ℝ)*b-4*a*c := by simp [disc]
    have hsq : (2*(a : ℝ)*x+b)^2 = disc := by
      push_cast [disc]
      linear_combination (4*(a : ℝ))*hx
    split at h
    · rename_i hd
      have hd' : (disc : ℝ) < 0 := by exact_mod_cast hd
      nlinarith [sq_nonneg (2*(a : ℝ)*x+b)]
    · rename_i hd
      have hnon : 0 ≤ (disc : ℝ) := by exact_mod_cast le_of_not_gt hd
      have hden : (2*(a : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) ha'
      split at h
      · rename_i hz
        simp only [Option.some.injEq] at h
        subst xs
        have hz' : (disc : ℝ) = 0 := by exact_mod_cast hz
        have he : 2*(a : ℝ)*x+b = 0 := by
          rw [hz',pow_eq_zero_iff (by decide)] at hsq
          exact hsq
        refine ⟨_,List.mem_singleton_self _,?_⟩
        simp only [Radical.eval,Radical.rational,Quadratic.eval_rational]
        push_cast
        exact (div_eq_iff hden).mpr (by linarith)
      · simp only [Option.some.injEq] at h
        subst xs
        have he : (2*(a : ℝ)*x+b)^2 = (Real.sqrt disc)^2 :=
          hsq.trans (Real.sq_sqrt hnon).symm
        have hs : (2*(a : ℝ)*x+b - Real.sqrt disc)*
            (2*(a : ℝ)*x+b + Real.sqrt disc) = 0 := by linear_combination he
        rcases mul_eq_zero.mp hs with hplus | hminus
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),?_⟩
          unfold Radical.eval Quadratic.eval
          push_cast
          rw [← hcast]
          change -(b : ℝ)/(2*(a : ℝ)) + 1/(2*(a : ℝ))*Real.sqrt disc = x
          field_simp
          linarith
        · refine ⟨_, List.mem_cons_self,?_⟩
          unfold Radical.eval Quadratic.eval
          push_cast
          rw [← hcast]
          change -(b : ℝ)/(2*(a : ℝ)) + -1/(2*(a : ℝ))*Real.sqrt disc = x
          field_simp
          linarith

structure PairRoot where
  first : Radical
  second : Quadratic first.discriminant

def denominator (p : Formula) (r : Radical) : Quadratic r.discriminant :=
  Quadratic.rational p.c + Quadratic.rational p.d * r.root

def numerator (p : Formula) (r : Radical) : Quadratic r.discriminant :=
  Quadratic.rational p.a + Quadratic.rational p.b * r.root

theorem denominator_eval (p : Formula) (r : Radical) (hd : 0 ≤ r.discriminant) :
    (denominator p r).eval = p.linear r.eval := by
  simp [denominator,Quadratic.eval_mul hd,Quadratic.eval_rational,Formula.linear,Radical.eval]

theorem numerator_eval (p : Formula) (r : Radical) (hd : 0 ≤ r.discriminant) :
    (numerator p r).eval = p.constant r.eval := by
  simp [numerator,Quadratic.eval_mul hd,Quadratic.eval_rational,Formula.constant,Radical.eval]

def inOpenUnit (x : Quadratic d) : Bool := x.positive && (1-x).positive

theorem inOpenUnit_spec (hd : 0 ≤ d) (x : Quadratic d) :
    inOpenUnit x = true ↔ 0 < x.eval ∧ x.eval < 1 := by
  simp only [inOpenUnit,Bool.and_eq_true_iff,Quadratic.positive_iff hd,Quadratic.eval_sub,
    Quadratic.eval_one,sub_pos]

def reconstruct (p q : Formula) (r : Radical) : Option (List PairRoot) :=
  if inOpenUnit r.root = false then some []
  else if (denominator p r).zeroTest = false then some [⟨r,-numerator p r/denominator p r⟩]
  else if (denominator q r).zeroTest = false then some [⟨r,-numerator q r/denominator q r⟩]
  else if (numerator p r).zeroTest = false ∨ (numerator q r).zeroTest = false then some []
  else none

theorem reconstruct_complete (p q : Formula) (r : Radical)
    (hd : 0 ≤ r.discriminant) {ys : List PairRoot} (hr : reconstruct p q r = some ys)
    {x y : ℝ} (he : r.eval = x) (hx : 0 < x ∧ x < 1) (hp : p.eval x y = 0) (hq : q.eval x y = 0) :
    ∃ z ∈ ys, z.first = r ∧ z.first.eval = x ∧ z.second.eval = y := by
  have hu : inOpenUnit r.root = true := (inOpenUnit_spec hd r.root).mpr (by
    change 0 < r.eval ∧ r.eval < 1
    simpa only [he] using hx)
  simp only [reconstruct,hu,Bool.true_eq_false,ite_false] at hr
  have step (f : Formula) (hf : f.eval x y = 0) (hn : (denominator f r).zeroTest = false) :
      (-numerator f r/denominator f r).eval = y := by
    have hden : (denominator f r).eval ≠ 0 := by
      intro hz
      rw [(Quadratic.zeroTest_iff hd _).mpr hz] at hn
      contradiction
    rw [Quadratic.eval_div hd _ _ hden,Quadratic.eval_neg,numerator_eval _ _ hd,
      denominator_eval _ _ hd,he]
    rw [denominator_eval _ _ hd,he] at hden
    unfold Formula.eval at hf
    exact (div_eq_iff hden).mpr (by linarith)
  split at hr
  · rename_i h
    simp only [Option.some.injEq] at hr
    subst ys
    exact ⟨_,List.mem_singleton_self _,rfl,he,step p hp h⟩
  · rename_i hdp
    split at hr
    · rename_i h
      simp only [Option.some.injEq] at hr
      subst ys
      exact ⟨_,List.mem_singleton_self _,rfl,he,step q hq h⟩
    · rename_i hdq
      have hz (f : Formula) (hf : f.eval x y = 0)
          (h : ¬ (denominator f r).zeroTest = false) : (numerator f r).zeroTest = true := by
        have h' := Bool.eq_true_of_not_eq_false h
        have H := (Quadratic.zeroTest_iff hd _).mp h'
        rw [denominator_eval _ _ hd,he] at H
        apply (Quadratic.zeroTest_iff hd _).mpr
        rw [numerator_eval _ _ hd,he]
        simpa [Formula.eval,H] using hf
      simp [hz p hp hdp,hz q hq hdq] at hr

def bivariate (p q : Formula) : Option (List PairRoot) :=
  match univariate (p.b*q.d-q.b*p.d) (p.a*q.d+p.b*q.c-q.a*p.d-q.b*p.c) (p.a*q.c-q.a*p.c) with
  | none => none
  | some roots => match roots.mapM (reconstruct p q) with
    | none => none
    | some ys => some ys.flatten

theorem list_mapM_complete {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (x : α) (hx : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hb : as.mapM f with
      | none => simp [ha,hb] at h
      | some bs =>
        simp [ha,hb] at h
        subst ys
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b,List.mem_cons_self,ha⟩
        · obtain ⟨y,hy,he⟩ := ih hb hx
          exact ⟨y,List.mem_cons_of_mem _ hy,he⟩

theorem bivariate_complete (p q : Formula) {ys : List PairRoot} (h : bivariate p q = some ys)
    {x y : ℝ} (hx : 0 < x ∧ x < 1) (hp : p.eval x y = 0) (hq : q.eval x y = 0) :
    ∃ z ∈ ys, 0 ≤ z.first.discriminant ∧ z.first.eval = x ∧ z.second.eval = y := by
  unfold bivariate at h
  split at h
  · contradiction
  · rename_i roots he
    split at h
    · contradiction
    · rename_i lists hl
      simp only [Option.some.injEq] at h
      subst ys
      have hz : ((p.b*q.d-q.b*p.d : ℚ) : ℝ)*x*x +
          ((p.a*q.d+p.b*q.c-q.a*p.d-q.b*p.c : ℚ) : ℝ)*x +
          ((p.a*q.c-q.a*p.c : ℚ) : ℝ) = 0 := by
        push_cast
        unfold Formula.eval Formula.constant Formula.linear at hp hq
        linear_combination (q.c+q.d*x)*hp-(p.c+p.d*x)*hq
      obtain ⟨r,hr,heval⟩ := univariate_complete he hz
      obtain ⟨zs,hzs,hcalc⟩ := list_mapM_complete hl r hr
      have hd := univariate_nonneg he hr
      obtain ⟨z,hz',hzr,hx',hy'⟩ := reconstruct_complete p q r hd hcalc heval hx hp hq
      exact ⟨z,List.mem_flatten.mpr ⟨zs,hzs,hz'⟩,hzr.symm ▸ hd,hx',hy'⟩

end Elimination
end NashBounds
