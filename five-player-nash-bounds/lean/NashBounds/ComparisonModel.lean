module

public import NashBounds.Elimination
public import NashBounds.Multiaffine
public import NashBounds.CubeIncidence

@[expose] public section

/-! In each comparison game the first three payoff rows factor.
An active factored row must assign one of its thresholds to a
different active player. Distinct thresholds in each column prevent
two rows from assigning the same player. -/

namespace NashBounds.Comparison

open Finset Function
open scoped BigOperators

structure Input where
  game : Game
  scale : ℚ
  threshold : Fin 3 → Player → ℚ

def owner (i : Fin 3) : Player := i.castLE (by decide)

def Input.factor [CommRing R] (scale : R) (threshold : Fin 3 → Player → R)
    (i : Fin 3) (p : Player → R) : R :=
  scale^4 * ∏ j ∈ (univ : Finset Player).erase (owner i), (p j-threshold i j)

def Input.Factors (G : Input) : Prop :=
  0 < G.scale ∧
    (∀ i : Fin 3, ∀ j : Player, j ≠ owner i → 0 < G.threshold i j ∧ G.threshold i j < 1) ∧
    (∀ i k : Fin 3, ∀ j : Player, i ≠ k → j ≠ owner i → j ≠ owner k →
      G.threshold i j ≠ G.threshold k j) ∧
    ∀ (i : Fin 3) (v : Player → Bool),
      (G.game.corner (owner i)).interpolate (fun j => action (v j)) =
        Input.factor G.scale G.threshold i (fun j => action (v j))

instance (G : Input) : Decidable G.Factors := by
  unfold Input.Factors
  infer_instance

@[simp] theorem Poly_interpolate_rat (p : Poly ℚ n) (x : Fin n → ℚ) :
    (p.interpolate x : ℝ) = p.real.interpolate (fun i => (x i : ℝ)) := by
  induction p with
  | constant => rfl
  | branch p q hp hq =>
    simp [Poly.interpolate,Poly.real,hp,hq,Fin.tail_def]

theorem delta_factor {G : Input} (h : G.Factors) (i : Fin 3) (p : Point) :
    G.game.toRealGame.delta (owner i) p =
      Input.factor (G.scale : ℝ) (fun k j => (G.threshold k j : ℝ)) i p := by
  rw [Game.toRealGame_delta]
  let f := Input.factor (G.scale : ℝ) (fun k j => (G.threshold k j : ℝ)) i
  have hf : SeparatelyAffine f := separatelyAffine_smul _
    (separatelyAffine_prod_sub_each _ (fun j => (G.threshold i j : ℝ)))
  change (G.game.corner (owner i)).real.interpolate p = f p
  rw [← Poly.interpolate_eq_of_separatelyAffine f hf]
  have he : (G.game.corner (owner i)).real = Poly.tabulate (fun v => f (bitPoint v)) := by
    unfold Game.corner
    rw [Poly.tabulate_real]
    congr 1
    funext v
    have hh := congrArg (fun q : ℚ => (q : ℝ)) (h.2.2.2 i v)
    change ((G.game.corner (owner i)).interpolate (fun j => action (v j)) : ℝ) =
      ((Input.factor G.scale G.threshold i (fun j => action (v j)) : ℚ) : ℝ) at hh
    rw [Poly_interpolate_rat,Game.corner,Poly.tabulate_real] at hh
    have he : (fun j => ((action (v j) : ℚ) : ℝ)) = bitPoint v := by
      funext j
      cases hv : v j <;> simp [bitPoint,action,hv]
    rw [he,Poly.interpolate_vertices] at hh
    simpa only [Input.factor, f, bitPoint, Rat.cast_mul,Rat.cast_pow,Rat.cast_prod,
      Rat.cast_sub,congrFun he] using hh
  rw [he]

abbrev Target := Fin 3 → Player

def Valid (s : Support) (f : Target) : Prop :=
  (∀ i : Fin 3, if s (owner i) = none then f i ≠ owner i ∧ s (f i) = none else f i = owner i) ∧
  ∀ i k : Fin 3, s (owner i) = none → s (owner k) = none → f i = f k → i = k

instance (s : Support) (f : Target) : Decidable (Valid s f) := by
  unfold Valid
  infer_instance

theorem equilibrium_target {G : Input} (h : G.Factors) {s : Support} {p : Point}
    (hn : G.game.toRealGame.NashOn s p) :
    ∃ f : Target, Valid s f ∧
      ∀ i, s (owner i) = none → p (f i) = G.threshold i (f i) := by
  classical
  have ht (i : Fin 3) (hi : s (owner i) = none) :
      ∃ j, j ≠ owner i ∧ s j = none ∧ p j = G.threshold i j := by
    have hz := hn (owner i)
    rw [hi] at hz
    have hp := hz.2.2
    rw [delta_factor h,Input.factor] at hp
    have hscale : (G.scale : ℝ)^4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast h.1.ne')
    obtain ⟨j,hj,hz⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left hscale)
    have hne := ne_of_mem_erase hj
    have hpj := sub_eq_zero.mp hz
    refine ⟨j,hne,?_ ,hpj⟩
    cases hs : s j with
    | none => rfl
    | some a =>
      have hh := h.2.1 i j hne
      have hj' := hn j
      rw [hs] at hj'
      cases a
      · have hgt : (0 : ℝ) < G.threshold i j := by exact_mod_cast hh.1
        exact (hgt.ne' (hpj.symm.trans hj'.1)).elim
      · have hlt : (G.threshold i j : ℝ) < 1 := by exact_mod_cast hh.2
        exact (hlt.ne (hpj.symm.trans hj'.1)).elim
  choose t ht using ht
  let f (i : Fin 3) := if hi : s (owner i) = none then t i hi else owner i
  have hf (i : Fin 3) (hi : s (owner i) = none) :
      f i ≠ owner i ∧ s (f i) = none ∧ p (f i) = G.threshold i (f i) := by
    simpa only [f,dite_eq_left hi] using ht i hi
  refine ⟨f, ⟨fun i => ?_, ?_⟩,fun i hi => (hf i hi).2.2⟩
  · by_cases hi : s (owner i) = none
    · exact ite_eq_left hi ▸ ⟨(hf i hi).1,(hf i hi).2.1⟩
    · simp [f,hi]
  · intro i k hi hk he
    by_contra hne
    have hqi : p (f i) = G.threshold i (f i) := (hf i hi).2.2
    have hqk : p (f i) = G.threshold k (f i) := he ▸ (hf k hk).2.2
    exact h.2.2.1 i k (f i) hne (hf i hi).1 (he ▸ (hf k hk).1)
      (by exact_mod_cast hqi.symm.trans hqk)

def anchor (G : Input) (s : Support) (f : Target) (j : Player) : Option ℚ :=
  match s j with
  | some a => some (action a)
  | none => (List.finRange 3).findSome? fun i =>
    if s (owner i) = none ∧ f i = j then some (G.threshold i j) else none

theorem anchor_sound {G : Input} {s : Support} {f : Target} {p : Point}
    (hn : G.game.toRealGame.NashOn s p)
    (hf : ∀ i, s (owner i) = none → p (f i) = G.threshold i (f i))
    {j : Player} {a : ℚ} (ha : anchor G s f j = some a) : p j = a := by
  unfold anchor at ha
  split at ha
  · rename_i b hb
    have h := hn j
    rw [hb] at h
    obtain rfl := Option.some.inj ha
    cases b <;> simpa [action] using h.1
  · obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some ha
    split at hi
    · rename_i h
      obtain rfl := Option.some.inj hi
      simpa only [h.2] using hf i h.1
    · contradiction

def ratDelta (G : Input) (i : Player) (p : Player → ℚ) : ℚ :=
  (G.game.corner i).interpolate p

theorem ratDelta_cast (G : Input) (i : Player) (p : Player → ℚ) :
    (ratDelta G i p : ℝ) = G.game.toRealGame.delta i (fun j => (p j : ℝ)) := by
  exact (Poly_interpolate_rat _ _).trans (Game.toRealGame_delta _ _ _).symm

def quadDelta (G : Input) {d : ℚ} (i : Player) (p : Player → Quadratic d) : Quadratic d :=
  ((G.game.corner i).map Quadratic.rational).interpolate p

theorem interpolate_quad (p : Poly ℚ n) {d : ℚ} (hd : 0 ≤ d) (x : Fin n → Quadratic d) :
    ((p.map Quadratic.rational).interpolate x).eval = p.real.interpolate (fun i => (x i).eval) := by
  induction p with
  | constant => exact Quadratic.eval_rational _
  | branch p q hp hq =>
    simp [Poly.interpolate,Poly.real,Quadratic.eval_mul hd,hp,hq,Poly.map,Fin.tail_def]

theorem quadDelta_eval (G : Input) {d : ℚ} (hd : 0 ≤ d) (i : Player) (p : Player → Quadratic d) :
    (quadDelta G i p).eval = G.game.toRealGame.delta i (fun j => (p j).eval) :=
  (interpolate_quad _ hd _).trans (Game.toRealGame_delta _ _ _).symm

end NashBounds.Comparison
