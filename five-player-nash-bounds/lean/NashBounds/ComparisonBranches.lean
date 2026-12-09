module

public import NashBounds.ComparisonModel

@[expose] public section

/-! Completing a branch means bounding each as-yet-unassigned
probability by the remaining one or two payoff equations. -/

namespace NashBounds.Comparison

open Elimination Function

def unknown (G : Input) (s : Support) (f : Target) : List Player :=
  (List.finRange 5).filter fun j => (anchor G s f j).isNone

theorem mem_unknown (G : Input) (s : Support) (f : Target) (j : Player) :
    j ∈ unknown G s f ↔ anchor G s f j = none := by
  simp [unknown,Option.isNone_iff_eq_none]

def remaining (s : Support) : List Player :=
  [3,4].filter fun j => decide (s j = none)

theorem remaining_active {s : Support} {i : Player} (h : i ∈ remaining s) : s i = none := by
  simpa using (List.mem_filter.mp h).2

def basePoint (G : Input) (s : Support) (f : Target) : Player → ℚ :=
  fun j => (anchor G s f j).getD 0

def writeTwo (base : Player → R) (u v : Player) (x y : R) : Player → R :=
  fun j => if j = u then x else if j = v then y else base j

@[simp] theorem writeTwo_left (base : Player → R) (u v : Player) (x y : R) :
    writeTwo base u v x y u = x := by simp [writeTwo]

@[simp] theorem writeTwo_right (base : Player → R) {u v : Player} (h : u ≠ v) (x y : R) :
    writeTwo base u v x y v = y := by simp [writeTwo,h.symm]

theorem update_writeTwo_left (base : Player → R) (u v : Player) (x y z : R) :
    update (writeTwo base u v x y) u z = writeTwo base u v z y := by
  funext j
  by_cases h : j = u <;> simp [writeTwo,Function.update,h]

theorem update_writeTwo_right (base : Player → R) {u v : Player} (h : u ≠ v) (x y z : R) :
    update (writeTwo base u v x y) v z = writeTwo base u v x z := by
  funext j
  by_cases he : j = v
  · subst j
    simp [h]
  · simp [writeTwo,Function.update,he]

def formula (G : Input) (base : Player → ℚ) (i u v : Player) : Formula :=
  let a := ratDelta G i (writeTwo base u v 0 0)
  let b := ratDelta G i (writeTwo base u v 1 0)
  let c := ratDelta G i (writeTwo base u v 0 1)
  let d := ratDelta G i (writeTwo base u v 1 1)
  ⟨a,b-a,c-a,d-b-c+a⟩

theorem formula_eval (G : Input) (base : Player → ℚ) (i : Player)
    {u v : Player} (h : u ≠ v) (x y : ℝ) :
    (formula G base i u v).eval x y =
      G.game.toRealGame.delta i (writeTwo (fun j => (base j : ℝ)) u v x y) := by
  let g := G.game.toRealGame
  let p := fun j => (base j : ℝ)
  have hf := g.delta_separatelyAffine i
  have h1 := hf (writeTwo p u v x y) u
  rw [writeTwo_left,update_writeTwo_left,update_writeTwo_left] at h1
  have h2 (r : ℝ) := hf (writeTwo p u v r y) v
  simp only [writeTwo_right p h,update_writeTwo_right p h] at h2
  have hcast (r s : ℚ) (j : Player) :
      ((writeTwo base u v r s j : ℚ) : ℝ) = writeTwo p u v (r : ℝ) (s : ℝ) j := by
    by_cases hu : j = u <;> by_cases hv : j = v <;> simp [writeTwo, p, hu, hv,h.symm]
  simp only [formula,Formula.eval,Formula.constant,Formula.linear,Rat.cast_add,Rat.cast_sub,
    ratDelta_cast,hcast,Rat.cast_zero,Rat.cast_one]
  rw [h1,h2 0,h2 1]
  ring

structure Candidate where
  support : Support
  discriminant : ℚ
  point : Player → Quadratic discriminant

noncomputable def Candidate.profile (z : Candidate) : Point := fun i => (z.point i).eval

def linearBranch (G : Input) (s : Support) (base : Player → ℚ) (i u : Player) :
    Option (List Candidate) :=
  let a := ratDelta G i (update base u 0)
  let b := ratDelta G i (update base u 1)-a
  (univariate 0 b a).map (List.map fun r => ⟨s,r.discriminant,
    update (fun j => Quadratic.rational (base j)) u r.root⟩)

def quadraticBranch (G : Input) (s : Support) (base : Player → ℚ) (i j u v : Player) :
    Option (List Candidate) :=
  (bivariate (formula G base i u v) (formula G base j u v)).map (List.map fun r =>
    ⟨s,r.first.discriminant,
      writeTwo (fun j => Quadratic.rational (base j)) u v r.first.root r.second⟩)

def enumerateBranch (G : Input) (s : Support) (f : Target) : Option (List Candidate) :=
  if Valid s f then
    let base := basePoint G s f
    match unknown G s f, remaining s with
    | [], [] => some [⟨s,0,fun j => Quadratic.rational (base j)⟩]
    | [u], [i] => linearBranch G s base i u
    | [u,v], [i,j] => quadraticBranch G s base i j u v
    | _, _ => none
  else some []

private theorem outside_unknown_eq {G : Input} {s : Support} {f : Target} {p : Point}
    (hn : G.game.toRealGame.NashOn s p)
    (hf : ∀ i, s (owner i) = none → p (f i) = G.threshold i (f i))
    {j : Player} (h : j ∉ unknown G s f) : p j = basePoint G s f j := by
  cases ha : anchor G s f j with
  | none => exact (h ((mem_unknown _ _ _ _).mpr ha)).elim
  | some a => simpa [basePoint,ha] using anchor_sound hn hf ha

private theorem unknown_interior {G : Input} {s : Support} {f : Target} {p : Point}
    (hn : G.game.toRealGame.NashOn s p) {j : Player} (h : j ∈ unknown G s f) :
    0 < p j ∧ p j < 1 := by
  have hj := (mem_unknown G s f j).mp h
  have hs : s j = none := by
    cases hsj : s j <;> simp_all [anchor]
  have hp := hn j
  rw [hs] at hp
  exact ⟨hp.1,hp.2.1⟩

private theorem unknown_nodup (G : Input) (s : Support) (f : Target) :
    (unknown G s f).Nodup := (List.nodup_finRange 5).filter _

private theorem linear_eval (G : Input) (base : Player → ℚ) (i u : Player) (x : ℝ) :
    G.game.toRealGame.delta i (update (fun j => (base j : ℝ)) u x) =
      ratDelta G i (update base u 0) +
        ((ratDelta G i (update base u 1) - ratDelta G i (update base u 0) : ℚ) : ℝ)*x := by
  have h := G.game.toRealGame.delta_separatelyAffine i (update (fun j => (base j : ℝ)) u x) u
  rw [Function.update_self,Function.update_idem,Function.update_idem] at h
  have he (a : ℚ) : (fun j => ((update base u a j : ℚ) : ℝ)) =
      update (fun j => (base j : ℝ)) u (a : ℝ) := by
    funext j
    by_cases hj : j = u <;> simp [Function.update,hj]
  simp only [ratDelta_cast,he,Rat.cast_zero,Rat.cast_one,Rat.cast_sub]
  rw [h]
  ring

private theorem linearBranch_complete {G : Input} {s : Support} {base : Player → ℚ} {i u : Player}
    {zs : List Candidate} (h : linearBranch G s base i u = some zs)
    {p : Point} (hp : p = update (fun j => (base j : ℝ)) u (p u))
    (hz : G.game.toRealGame.delta i p = 0) :
    ∃ z ∈ zs, z.support = s ∧ 0 ≤ z.discriminant ∧ z.profile = p := by
  unfold linearBranch at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨xs,hx,rfl⟩ := h
  have ht : (0 : ℝ)*(p u)*(p u) +
      ((ratDelta G i (update base u 1)-ratDelta G i (update base u 0) : ℚ) : ℝ)*(p u) +
        ratDelta G i (update base u 0) = 0 := by
    conv at hz => lhs; rw [hp,linear_eval]
    linarith
  obtain ⟨r,hr,he⟩ := univariate_complete (x := p u) hx (by simpa only [Rat.cast_zero] using ht)
  refine ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl,univariate_nonneg hx hr,?_⟩
  funext j
  by_cases hj : j = u
  · subst j
    simpa [Candidate.profile,Radical.eval] using he
  · have hh := congrFun hp j
    simpa [Candidate.profile,Function.update_of_ne hj,Quadratic.eval_rational] using hh.symm

private theorem quadraticBranch_complete {G : Input} {s : Support}
    {base : Player → ℚ} {i j u v : Player} (hne : u ≠ v)
    {zs : List Candidate} (h : quadraticBranch G s base i j u v = some zs)
    {p : Point} (hp : p = writeTwo (fun k => (base k : ℝ)) u v (p u) (p v))
    (hu : 0 < p u ∧ p u < 1)
    (hi : G.game.toRealGame.delta i p = 0) (hj : G.game.toRealGame.delta j p = 0) :
    ∃ z ∈ zs, z.support = s ∧ 0 ≤ z.discriminant ∧ z.profile = p := by
  simp only [quadraticBranch,Option.map_eq_some_iff] at h
  obtain ⟨xs,hx,rfl⟩ := h
  have hI : (formula G base i u v).eval (p u) (p v) = 0 := by
    rw [formula_eval G base _ hne,← hp,hi]
  have hJ : (formula G base j u v).eval (p u) (p v) = 0 := by
    rw [formula_eval G base _ hne,← hp,hj]
  obtain ⟨r,hr,hd,hx',hy'⟩ := bivariate_complete _ _ hx hu hI hJ
  refine ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl,hd,?_⟩
  funext k
  have hh := congrFun hp k
  by_cases hk : k = u
  · subst k
    simpa [Candidate.profile,Radical.eval] using hx'
  · by_cases hk' : k = v
    · subst k
      simpa [Candidate.profile,writeTwo_right _ hne] using hy'
    · simpa [Candidate.profile,writeTwo,hk,hk',Quadratic.eval_rational] using hh.symm

theorem enumerateBranch_complete {G : Input} {s : Support} {f : Target} {p : Point}
    (hn : G.game.toRealGame.NashOn s p) (hv : Valid s f)
    (hf : ∀ i, s (owner i) = none → p (f i) = G.threshold i (f i))
    {zs : List Candidate} (h : enumerateBranch G s f = some zs) :
    ∃ z ∈ zs, z.support = s ∧ 0 ≤ z.discriminant ∧ z.profile = p := by
  simp only [enumerateBranch,ite_eq_left hv] at h
  let base := basePoint G s f
  have ha (j : Player) (hj : j ∉ unknown G s f) : p j = base j := outside_unknown_eq hn hf hj
  have hz {i : Player} (hi : i ∈ remaining s) : G.game.toRealGame.delta i p = 0 := by
    have he := hn i
    rw [remaining_active hi] at he
    exact he.2.2
  split at h
  · rename_i hs hi
    simp only [Option.some.injEq] at h
    subst zs
    refine ⟨_,List.mem_singleton_self _,rfl,le_rfl,?_⟩
    funext j
    exact (Quadratic.eval_rational (base j)).trans (ha j (by simp [hs])).symm
  · rename_i u i hu hi
    have hp : p = update (fun j => (base j : ℝ)) u (p u) := by
      funext j
      by_cases he : j = u
      · subst j
        rw [Function.update_self]
      · rw [Function.update_of_ne he]
        exact ha j (by simp [hu,he])
    exact linearBranch_complete h hp (hz (by simp [hi]))
  · rename_i u v i j huv hij
    have hne : u ≠ v := by
      have hh := unknown_nodup G s f
      simpa [huv] using hh
    have hp : p = writeTwo (fun k => (base k : ℝ)) u v (p u) (p v) := by
      funext k
      by_cases hu : k = u <;> by_cases hv : k = v
      · simp [hu]
      · simp [hu]
      · simp [hv,hne]
      · simp [writeTwo,hu,hv,ha k (by simp [huv,hu,hv])]
    exact quadraticBranch_complete hne h hp
      (unknown_interior (f := f) (j := u) hn (by simp [huv]))
      (hz (i := i) (by simp [hij])) (hz (i := j) (by simp [hij]))
  · contradiction

end NashBounds.Comparison
