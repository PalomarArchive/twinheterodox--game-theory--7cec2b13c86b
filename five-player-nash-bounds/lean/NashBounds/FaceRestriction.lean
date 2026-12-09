module

public import NashBounds.CubeIncidence
public import NashBounds.Generic
public import NashBounds.Multiaffine

@[expose] public section

/-! The game of the players free on a face, with the other players
held at the specified actions. The coordinate equivalence names the
free players in the restricted game. -/

namespace NashBounds.Face

variable {n k : Nat} {t : Face n}

noncomputable def emb (e : Fin k ≃ t.Mixer) (p : Profile k) : Profile n :=
  t.lift (p ∘ e.symm)

@[simp] theorem emb_free (e : Fin k ≃ t.Mixer) (p : Profile k) (i : Fin k) :
    emb e p (e i).val = p i := by
  simp [emb, lift, (e i).property]

theorem emb_fixed (e : Fin k ≃ t.Mixer) (p : Profile k) {i : Fin n}
    {a : Bool} (hi : t i = some a) : emb e p i = action a := by
  simp [emb, lift, hi]

theorem emb_update (e : Fin k ≃ t.Mixer) (p : Profile k) (i : Fin k) (u : ℝ) :
    emb e (Function.update p i u) = Function.update (emb e p) (e i).val u := by
  funext j
  by_cases hj : j = (e i).val
  · rw [hj, emb_free, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj]
    by_cases ht : t j = none
    · let l : Fin k := e.symm ⟨j, ht⟩
      have hl : (e l).val = j := congrArg Subtype.val (Equiv.apply_symm_apply e ⟨j, ht⟩)
      have he : l ≠ i := fun h => hj (hl.symm.trans (congrArg (fun q => (e q).val) h))
      rw [← hl, emb_free, emb_free, Function.update_of_ne he]
    · simp [emb, lift, ht]

theorem delta_emb_separatelyAffine (e : Fin k ≃ t.Mixer) (g : RealGame n) (i : Fin n) :
    SeparatelyAffine (fun p => g.delta i (emb e p)) := by
  intro x l
  dsimp only
  rw [emb_update, emb_update, ← emb_free e x l]
  exact g.delta_separatelyAffine i (emb e x) (e l).val

noncomputable def restrict (e : Fin k ≃ t.Mixer) (g : RealGame n) : RealGame k :=
  RealGame.ofFunctions (fun i p => g.delta (e i).val (emb e p))

@[simp] theorem delta_restrict (e : Fin k ≃ t.Mixer) (g : RealGame n) (i : Fin k)
    (p : Profile k) : (restrict e g).delta i p = g.delta (e i).val (emb e p) := by
  unfold restrict
  apply RealGame.delta_ofFunctions
  · intro j
    exact delta_emb_separatelyAffine e g (e j).val
  · intro j x a
    dsimp only
    rw [emb_update, RealGame.delta_update_self]

def takeProfile (e : Fin k ≃ t.Mixer) (p : Profile n) : Profile k :=
  fun i => p (e i).val

def takeFace (e : Fin k ≃ t.Mixer) (s : Face n) : Face k :=
  fun i => s (e i).val

@[simp] theorem takeProfile_emb (e : Fin k ≃ t.Mixer) (x : Profile k) :
    takeProfile e (emb e x) = x := by
  funext i
  exact emb_free e x i

theorem emb_takeProfile (e : Fin k ≃ t.Mixer) {p : Profile n}
    (hp : ∀ i a, t i = some a → p i = action a) : emb e (takeProfile e p) = p := by
  funext i
  cases he : t i with
  | none => simp [emb, lift, he, takeProfile]
  | some a => exact (emb_fixed _ _ he).trans (hp i a he).symm

theorem emb_takeProfile_on (e : Fin k ≃ t.Mixer) {g : RealGame n} {s : Face n}
    {p : Profile n} (hs : s.Refines t) (h : g.NashOn s p) :
    emb e (takeProfile e p) = p := by
  apply emb_takeProfile
  intro i a hi
  have hh := h i
  rw [hs i a hi] at hh
  cases a <;> exact hh.1

theorem nash_restrict (e : Fin k ≃ t.Mixer) {g : RealGame n} {s : Face n}
    {p : Profile n} (hs : s.Refines t) (h : g.NashOn s p) :
    (restrict e g).NashOn (takeFace e s) (takeProfile e p) := by
  have hp := emb_takeProfile_on e hs h
  intro i
  have hi := h (e i).val
  cases he : s (e i).val with
  | none => simpa [takeFace, takeProfile, he, hp] using hi
  | some a => cases a <;> simpa [takeFace, takeProfile, he, hp] using hi

theorem emb_bitPoint (e : Fin k ≃ t.Mixer) (v : Fin n → Bool)
    (hv : ∀ i a, t i = some a → v i = a) :
    emb e (bitPoint (fun i => v (e i).val)) = bitPoint v :=
  emb_takeProfile e (fun i a hi => congrArg action (hv i a hi))

/-- A corner of a face is a pure equilibrium in its restricted game
exactly when every free direction points into that corner. -/
theorem pure_restrict_iff (e : Fin k ≃ t.Mixer) (g : RealGame n) (v : Fin n → Bool)
    (hv : ∀ i a, t i = some a → v i = a) :
    (restrict e g).NashOn (vertex fun i => v (e i).val)
        (bitPoint fun i => v (e i).val) ↔
      ∀ i : t.Mixer, match v i.val with
        | false => g.delta i.val (bitPoint v) ≤ 0
        | true => 0 ≤ g.delta i.val (bitPoint v) := by
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := e.surjective i
    have hj := h j
    simp only [vertex, delta_restrict, emb_bitPoint e v hv] at hj
    cases he : v (e j).val <;> simpa [he, bitPoint, action] using hj
  · intro h j
    have hj := h (e j)
    simp only [vertex, delta_restrict, emb_bitPoint e v hv]
    cases he : v (e j).val <;> simpa [he, bitPoint, action] using hj

def expandFace (e : Fin k ≃ t.Mixer) (s : Face k) : Face n :=
  fun i => if h : t i = none then s (e.symm ⟨i, h⟩) else t i

@[simp] theorem expandFace_apply_free (e : Fin k ≃ t.Mixer) (s : Face k) (j : Fin k) :
    expandFace e s (e j).val = s j := by
  simp [expandFace, (e j).property]

theorem expand_takeFace (e : Fin k ≃ t.Mixer) {s : Face n} (hs : s.Refines t) :
    expandFace e (takeFace e s) = s := by
  funext i
  cases he : t i with
  | none => simp [expandFace, takeFace, he]
  | some a => simp [expandFace, he, hs i a he]

theorem free_of_expand_free (e : Fin k ≃ t.Mixer) (s : Face k)
    (i : (expandFace e s).Mixer) : t i.val = none := by
  by_contra h
  exact h (by simpa [expandFace, h] using i.property)

def expandMixer (e : Fin k ≃ t.Mixer) (s : Face k) :
    s.Mixer ≃ (expandFace e s).Mixer where
  toFun j := ⟨(e j.val).val, by simpa using j.property⟩
  invFun i := ⟨e.symm ⟨i.val, free_of_expand_free e s i⟩, by
    have h := i.property
    simpa [expandFace, free_of_expand_free e s i] using h⟩
  left_inv j := by
    apply Subtype.ext
    exact e.symm_apply_apply j.val
  right_inv i := by
    apply Subtype.ext
    change (e (e.symm ⟨i.val, free_of_expand_free e s i⟩)).val = i.val
    rw [Equiv.apply_symm_apply]

theorem takeFace_free_card (e : Fin k ≃ t.Mixer) {s : Face n} (hs : s.Refines t) :
    (takeFace e s).free.card = s.free.card := by
  rw [← mixer_card_eq_free, ← mixer_card_eq_free]
  have he := Fintype.card_congr (expandMixer e (takeFace e s))
  rw [expand_takeFace e hs] at he
  exact he

noncomputable def expandProfile (e : Fin k ≃ t.Mixer) (s : Face k) :
    s.FreeProfile ≃L[ℝ] (expandFace e s).FreeProfile :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (expandMixer e s)

@[simp] theorem expandProfile_apply (e : Fin k ≃ t.Mixer) (s : Face k)
    (x : s.FreeProfile) (j : s.Mixer) :
    expandProfile e s x (expandMixer e s j) = x j := by
  simp [expandProfile, ContinuousLinearEquiv.piCongrLeft, Homeomorph.piCongrLeft]

theorem lift_expand (e : Fin k ≃ t.Mixer) (s : Face k) (x : s.FreeProfile) :
    (expandFace e s).lift (expandProfile e s x) = emb e (s.lift x) := by
  funext i
  by_cases hi : t i = none
  · obtain ⟨j,hj⟩ := e.surjective ⟨i, hi⟩
    have hval : (e j).val = i := congrArg Subtype.val hj
    rw [← hval, emb_free]
    cases hs : s j with
    | none =>
      let j' : s.Mixer := ⟨j,hs⟩
      have he := expandFace_apply_free e s j
      have he' : expandFace e s (e j).val = none := he.trans hs
      have hx := expandProfile_apply e s x j'
      simpa [lift, he', hs, expandMixer, j'] using hx
    | some b =>
      have he := expandFace_apply_free e s j
      have he' : expandFace e s (e j).val = some b := he.trans hs
      simp [lift, he', hs]
  · simp [lift, expandFace, emb, hi]

theorem reduced_expand (e : Fin k ≃ t.Mixer) (g : RealGame n) (s : Face k) :
    (expandFace e s).reduced g ∘ expandProfile e s =
      expandProfile e s ∘ s.reduced (restrict e g) := by
  funext x j
  obtain ⟨i,rfl⟩ := (expandMixer e s).surjective j
  simp only [Function.comp_apply, expandProfile_apply]
  change g.delta (e i.val).val ((expandFace e s).lift (expandProfile e s x)) =
    (restrict e g).delta i.val (s.lift x)
  rw [delta_restrict, lift_expand]

theorem reduced_deriv_expand (e : Fin k ≃ t.Mixer) (g : RealGame n) (s : Face k)
    (x : s.FreeProfile) :
    (fderiv ℝ ((expandFace e s).reduced g) (expandProfile e s x)).comp
      (expandProfile e s).toContinuousLinearMap =
    (expandProfile e s).toContinuousLinearMap.comp (fderiv ℝ (s.reduced (restrict e g)) x) := by
  let E := expandProfile e s
  have ha := ((reduced_contDiff (expandFace e s) g).differentiable (by norm_num) (E x)).hasFDerivAt
  have hb := ((s.reduced_contDiff (restrict e g)).differentiable (by norm_num) x).hasFDerivAt
  have hc := ha.comp x E.hasFDerivAt
  have he : (expandFace e s).reduced g ∘ E = E ∘ s.reduced (restrict e g) := reduced_expand e g s
  rw [he] at hc
  exact hc.unique (E.hasFDerivAt.comp x hb)

theorem reduced_neg_det_expand (e : Fin k ≃ t.Mixer) (g : RealGame n) (s : Face k)
    (x : s.FreeProfile) :
    LinearMap.det (-(fderiv ℝ ((expandFace e s).reduced g) (expandProfile e s x)).toLinearMap) =
      LinearMap.det (-(fderiv ℝ (s.reduced (restrict e g)) x).toLinearMap) := by
  let E := expandProfile e s
  let f := (fderiv ℝ ((expandFace e s).reduced g) (E x)).toLinearMap
  let h := (fderiv ℝ (s.reduced (restrict e g)) x).toLinearMap
  let L := E.toLinearEquiv
  have he : -f = (L : _ →ₗ[ℝ] _) ∘ₗ (-h) ∘ₗ (L.symm : _ →ₗ[ℝ] _) := by
    apply LinearMap.ext
    intro y
    obtain ⟨u,rfl⟩ := L.surjective y
    have hd := congrFun (congrArg DFunLike.coe (reduced_deriv_expand e g s x)) u
    change f (L u) = L (h u) at hd
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, L.symm_apply_apply]
    rw [hd, map_neg]
  change LinearMap.det (-f) = LinearMap.det (-h)
  rw [he, LinearMap.det_conj]

theorem fullyRegular_restrict (e : Fin k ≃ t.Mixer) {g : RealGame n} (h : g.FullyRegular) :
    (restrict e g).FullyRegular := by
  intro s x hx hz
  let E := expandProfile e s
  have hcube : E x ∈ (expandFace e s).cube := by
    constructor <;> intro j <;> obtain ⟨i,rfl⟩ := (expandMixer e s).surjective j
    · exact (expandProfile_apply e s x i).symm ▸ hx.1 i
    · exact (expandProfile_apply e s x i).symm ▸ hx.2 i
  have hfun : (expandFace e s).reduced g ∘ E = E ∘ s.reduced (restrict e g) :=
    reduced_expand e g s
  have hzero : (expandFace e s).reduced g (E x) = 0 := by
    have he := congrFun hfun x
    change (expandFace e s).reduced g (E x) = E (s.reduced (restrict e g) x) at he
    rw [he,hz,map_zero]
  have hreg := h (expandFace e s) (E x) hcube hzero
  constructor
  · have hmat := reduced_deriv_expand e g s x
    intro u v huv
    apply E.injective
    apply hreg.1
    exact (congrArg (fun L => L u) hmat).trans
      ((congrArg E huv).trans (congrArg (fun L => L v) hmat).symm)
  · intro i hi
    have ha := hreg.2 (e i).val (by simpa using hi)
    simpa only [E, delta_restrict, lift_expand] using ha

#print axioms nash_restrict
#print axioms pure_restrict_iff
#print axioms fullyRegular_restrict

end NashBounds.Face
