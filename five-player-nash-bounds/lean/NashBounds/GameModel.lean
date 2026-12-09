module

public import NashBounds.Boxes
public import NashBounds.Persistence

@[expose] public section

/-! Real payoff tables, for an arbitrary number of binary-action
players. Each row is indexed by the pure actions of the other players.
The pure coordinates on a face are enforced by identity equations. -/

namespace NashBounds

abbrev Profile (n : Nat) := Fin n → ℝ

abbrev Opponent {n : Nat} (i : Fin n) := {j : Fin n // j ≠ i}

abbrev RealGame (n : Nat) := (i : Fin n) → (Opponent i → Bool) → ℝ

abbrev Face (n : Nat) := Fin n → Option Bool

namespace Poly

theorem tabulate_real (f : (Fin n → Bool) → ℚ) :
    (tabulate f).real = tabulate (fun v => (f v : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tabulate, real, ih]

theorem interpolate_tabulate_contDiff {E : Type*} {r : WithTop ℕ∞}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → (Fin n → Bool) → ℝ) (p : E → Profile n)
    (ha : ∀ v, ContDiff ℝ r (fun z => a z v))
    (hp : ∀ i, ContDiff ℝ r (fun z => p z i)) :
    ContDiff ℝ r (fun z => (tabulate (a z)).interpolate (p z)) := by
  induction n with
  | zero => exact ha Fin.elim0
  | succ n ih =>
    let f (b : Bool) (z : E) :=
      (tabulate (fun v : Fin n → Bool => a z (Fin.cons b v))).interpolate (Fin.tail (p z))
    have hs (b : Bool) : ContDiff ℝ r (f b) :=
      ih (fun z v => a z (Fin.cons b v)) (fun z => Fin.tail (p z))
        (fun v => ha (Fin.cons b v)) (fun i => hp i.succ)
    exact (hs false).add ((hp 0).mul ((hs true).sub (hs false)))

theorem interpolate_update_eq (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (hf : ∀ v b, f (Function.update v i b) = f v)
    (p : Profile n) (u : ℝ) :
    (tabulate f).interpolate (Function.update p i u) = (tabulate f).interpolate p := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i hf
    · intro h
      have he : (fun v : Fin n → Bool => f (Fin.cons true v)) =
          fun v => f (Fin.cons false v) := by
        funext v
        simpa [Fin.update_cons_zero] using h (Fin.cons false v) true
      simp [tabulate, interpolate, Fin.tail_update_zero, he]
    · intro j h
      have hb (b : Bool) := ih (fun v => f (Fin.cons b v)) j
        (fun v a => by simpa only [Fin.cons_update] using h (Fin.cons b v) a) (Fin.tail p)
      simp [tabulate, interpolate, Fin.tail_update_succ, hb,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]

end Poly

namespace RealGame

noncomputable def delta (g : RealGame n) (i : Fin n) (p : Profile n) : ℝ :=
  (Poly.tabulate fun v => g i (fun j => v j.val)).interpolate p

theorem delta_update_self (g : RealGame n) (i : Fin n) (p : Profile n) (u : ℝ) :
    g.delta i (Function.update p i u) = g.delta i p := by
  apply Poly.interpolate_update_eq
  intro v b
  congr 1
  funext j
  exact Function.update_of_ne j.property b v

def pin (s : Face n) (p : Profile n) : Profile n :=
  fun i => (s i).elim (p i) action

noncomputable def equations (g : RealGame n) (s : Face n) (p : Profile n) : Profile n :=
  fun i => match s i with
    | none => delta g i (pin s p)
    | some a => p i - action a

def NashOn (g : RealGame n) (s : Face n) (p : Profile n) : Prop :=
  ∀ i, match s i with
  | none => 0 < p i ∧ p i < 1 ∧ g.delta i p = 0
  | some false => p i = 0 ∧ g.delta i p ≤ 0
  | some true => p i = 1 ∧ 0 ≤ g.delta i p

def NashEquilibrium (g : RealGame n) (p : Profile n) : Prop :=
  ∃ s, g.NashOn s p

def RegularOn (g : RealGame n) (s : Face n) (p : Profile n) : Prop :=
  (∀ i, match s i with
    | none => 0 < p i ∧ p i < 1 ∧ g.delta i p = 0
    | some false => p i = 0 ∧ g.delta i p < 0
    | some true => p i = 1 ∧ 0 < g.delta i p) ∧
  Function.Injective (fderiv ℝ (g.equations s) p)

def RegularEquilibrium (g : RealGame n) (p : Profile n) : Prop :=
  ∃ s, g.RegularOn s p

theorem RegularOn.nash {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.RegularOn s p) : g.NashOn s p := by
  intro i
  have hi := h.1 i
  cases es : s i with
  | none => simpa [es] using hi
  | some a =>
    cases a <;> simp only [es] at hi ⊢ <;> exact ⟨hi.1, hi.2.le⟩

theorem delta_contDiff_order (i : Fin n) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun z : RealGame n × Profile n => z.1.delta i z.2) := by
  apply Poly.interpolate_tabulate_contDiff
  · intro v
    have hf : ContDiff ℝ r (fun z : RealGame n × Profile n => z.1) := contDiff_fst
    exact (contDiff_apply ℝ (fun _ => ℝ) (fun j : Opponent i => v j.val)).comp (contDiff_pi.mp hf i)
  · intro j
    exact (contDiff_apply ℝ (fun _ => ℝ) j).comp contDiff_snd

theorem delta_contDiff (i : Fin n) :
    ContDiff ℝ 1 (fun z : RealGame n × Profile n => z.1.delta i z.2) :=
  delta_contDiff_order i 1

theorem pin_contDiff (s : Face n) : ContDiff ℝ 1 (pin s) := by
  apply contDiff_pi.mpr
  intro i
  cases hs : s i
  · simpa [pin, hs] using (contDiff_apply ℝ (fun _ => ℝ) (n := 1) i)
  · simp [pin, hs, contDiff_const]

theorem equations_contDiff (s : Face n) :
    ContDiff ℝ 1 (fun z : RealGame n × Profile n => z.1.equations s z.2) := by
  apply contDiff_pi.mpr
  intro i
  cases hs : s i with
  | none =>
    simpa [equations, hs, Function.comp_def] using
      (delta_contDiff i).comp (contDiff_fst.prodMk ((pin_contDiff s).comp contDiff_snd))
  | some a =>
    simpa [equations, hs] using ((contDiff_apply ℝ _ i).comp (contDiff_snd
      (E := RealGame n) (F := Profile n))).sub (contDiff_const (c := action a))

theorem RegularOn.has_other_mixer {g : RealGame n} {s : Face n} {p : Profile n}
    (h : g.RegularOn s p) {i : Fin n} (hi : s i = none) :
    ∃ j, j ≠ i ∧ s j = none := by
  by_contra! hsingle
  let d : Profile n := Pi.single i 1
  let L : ℝ →L[ℝ] Profile n := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let f : ℝ → Profile n := fun t => p + L t
  have hL : HasFDerivAt f L 0 := L.hasFDerivAt.const_add p
  have hcd : ContDiff ℝ 1 (g.equations s) :=
    (equations_contDiff s).comp (contDiff_const.prodMk contDiff_id)
  have hD := (hcd.differentiable (by norm_num) p).hasFDerivAt
  have hf : f 0 = p := by simp [f]
  have hD' : HasFDerivAt (g.equations s) (fderiv ℝ (g.equations s) p) (f 0) :=
    hf.symm ▸ hD
  have hcomp := hD'.comp 0 hL
  have hconst : g.equations s ∘ f = fun _ => g.equations s p := by
    funext t j
    have hcoord (l : Fin n) (hl : l ≠ i) : f t l = p l := by
      simp [f, L, d, Pi.single_eq_of_ne hl]
    by_cases hj : j = i
    · subst j
      have hpin : pin s (f t) = Function.update (pin s p) i (f t i) := by
        funext l
        by_cases hl : l = i
        · subst l
          simp [pin, hi]
        · simp [pin, Function.update_of_ne hl, hcoord l hl]
      simp [equations, hi, hpin, delta_update_self]
    · cases hs : s j with
      | none => exact (hsingle j hj hs).elim
      | some a => simp [equations, hs, hcoord j hj]
  rw [hconst] at hcomp
  have hzero := hcomp.unique (hasFDerivAt_const (g.equations s p) 0)
  have hd := congrArg (fun A : ℝ →L[ℝ] Profile n => A 1) hzero
  have hkernel : fderiv ℝ (g.equations s) p d = fderiv ℝ (g.equations s) p 0 := by
    simpa [L] using hd
  have hn := congrFun (h.2 hkernel) i
  norm_num [d] at hn

end RealGame

namespace Game

noncomputable def toRealGame (g : Game) : RealGame 5 :=
  fun i v =>
    let k := (List.finRange 5).foldl (fun a j =>
      if h : i = j then a else 2*a + (action (v ⟨j, Ne.symm h⟩) : Nat)) 0
    ((g.differences i)[k]?.getD 0 : ℝ)

@[simp] theorem toRealGame_delta (g : Game) (i : Player) (p : Point) :
    g.toRealGame.delta i p = g.delta i p := by
  unfold RealGame.delta Game.delta Game.corner
  rw [Poly.tabulate_real]
  congr 2

@[simp] theorem toRealGame_equations (g : Game) (s : Support) :
    g.toRealGame.equations s = g.faceSystem s := by
  funext p i
  cases h : s i <;> simp [RealGame.equations, faceSystem, h]
  rfl

theorem toRealGame_regularOn {g : Game} {s : Support} {p : Point}
    (h : g.RegularOn s p) : g.toRealGame.RegularOn s p := by
  refine ⟨?_, ?_⟩
  · intro i
    have hi := h.1 i
    cases hs : s i with
    | none => simpa only [hs, toRealGame_delta] using hi
    | some b => cases b <;> simpa only [hs, toRealGame_delta] using hi
  · simpa only [toRealGame_equations] using h.2

theorem toRealGame_regular {g : Game} {p : Point} (h : g.RegularEquilibrium p) :
    g.toRealGame.RegularEquilibrium p := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,toRealGame_regularOn hs⟩

end Game
end NashBounds
