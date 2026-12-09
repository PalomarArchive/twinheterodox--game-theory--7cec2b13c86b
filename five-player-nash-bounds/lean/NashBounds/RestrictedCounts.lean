module

public import NashBounds.LocalCounts
public import NashBounds.Orientation
public import NashBounds.GeneralBound

@[expose] public section

/-! Count the restrictions in which each full-game equilibrium and
each pure corner occurs. -/

namespace NashBounds

open Finset
open scoped BigOperators

namespace Face

def corner (t : Face n) (e : Fin k ≃ t.Mixer) (w : Fin k → Bool) : Fin n → Bool :=
  fun i => if h : t i = none then w (e.symm ⟨i,h⟩) else (t i).getD false

@[simp] theorem corner_free (t : Face n) (e : Fin k ≃ t.Mixer) (w : Fin k → Bool) (i : Fin k) :
    corner t e w (e i).val = w i := by
  simp [corner, (e i).property]

theorem corner_refines (t : Face n) (e : Fin k ≃ t.Mixer) (w : Fin k → Bool) :
    (vertex (corner t e w)).Refines t := by
  intro i a ht
  simp [corner,vertex,ht]

theorem corner_take (t : Face n) (e : Fin k ≃ t.Mixer) {v : Fin n → Bool}
    (hv : (vertex v).Refines t) : corner t e (fun i => v (e i).val) = v := by
  funext i
  cases h : t i with
  | none => simp [corner,h]
  | some a =>
    have hi := Option.some.inj (hv i a h)
    simp [corner,h,hi]

end Face

namespace RealGame

abbrev ThreeFace (n : Nat) := Face.DimensionalFace n 3

noncomputable def threeGame (g : RealGame n) (t : ThreeFace n) : RealGame 3 :=
  Face.restrict (t.val.numberMixers t.property) g

theorem threeGame_regular {g : RealGame n} (hg : g.FullyRegular) (t : ThreeFace n) :
    (threeGame g t).FullyRegular :=
  Face.fullyRegular_restrict _ hg

noncomputable def retained {g : RealGame n} (hg : g.FullyRegular) (k : Nat) (t : ThreeFace n) :
    Finset (Profile n) :=
  (layer hg k).filter (fun p => (support p).Refines t.val)

theorem retained_inj {g : RealGame n} (hg : g.FullyRegular) (k : Nat) (t : ThreeFace n) :
    Function.Injective (fun p : ↥(retained hg k t) =>
      Face.takeProfile (t.val.numberMixers t.property) p.val) := by
  intro p q he
  apply Subtype.ext
  let e := t.val.numberMixers t.property
  have h (x : ↥(retained hg k t)) : Face.emb e (Face.takeProfile e x.val) = x.val :=
    Face.emb_takeProfile_on e (mem_filter.mp x.property).2
      ((mem_layer hg k x.val).mp (mem_filter.mp x.property).1).1.on_support
  exact (h p).symm.trans ((congrArg (Face.emb e) he).trans (h q))

noncomputable def retainedMap {g : RealGame n} (hg : g.FullyRegular) (k : Nat) (t : ThreeFace n) :
    ↥(retained hg k t) ↪ ↥(layer (threeGame_regular hg t) k) where
  toFun p :=
    ⟨Face.takeProfile (t.val.numberMixers t.property) p.val, by
      obtain ⟨h,hs⟩ := mem_filter.mp p.property
      obtain ⟨hn,hk⟩ := (mem_layer hg k p.val).mp h
      have he := Face.nash_restrict (t.val.numberMixers t.property) hs hn.on_support
      apply (mem_layer _ _ _).mpr
      refine ⟨⟨_,he⟩,?_⟩
      rw [he.support_eq, Face.takeFace_free_card _ hs, hk]⟩
  inj' := fun _ _ h => retained_inj hg k t (congrArg Subtype.val h)

theorem retained_card_le {g : RealGame n} (hg : g.FullyRegular) (k : Nat) (t : ThreeFace n) :
    (retained hg k t).card ≤ (layer (threeGame_regular hg t) k).card := by
  simpa using Fintype.card_le_of_injective (retainedMap hg k t) (retainedMap hg k t).injective

theorem lift_of_retained_card_eq {g : RealGame n} (hg : g.FullyRegular)
    (k : Nat) (t : ThreeFace n) (hcard : (retained hg k t).card = (layer (threeGame_regular hg t) k).card)
    {s : Face n} (hs : s.Refines t.val) (hk : s.free.card = k)
    {p : Profile 3} (hp : (threeGame g t).NashOn (Face.takeFace (t.val.numberMixers t.property) s) p) :
    ∃ q, g.NashOn s q := by
  let f := retainedMap hg k t
  have hf : Function.Surjective f := by
    by_contra h
    have hlt := Fintype.card_lt_of_injective_not_surjective f f.injective h
    exact (not_lt_of_ge hcard.ge) (by simpa using hlt)
  have hm : p ∈ layer (threeGame_regular hg t) k := (mem_layer _ _ _).mpr
    ⟨⟨_,hp⟩, by rw [hp.support_eq,Face.takeFace_free_card _ hs,hk]⟩
  obtain ⟨q,hq⟩ := hf ⟨p,hm⟩
  let e := t.val.numberMixers t.property
  have hq' : Face.takeProfile e q.val = p := congrArg Subtype.val hq
  obtain ⟨hl,href⟩ := mem_filter.mp q.property
  have hn := ((mem_layer hg k q.val).mp hl).1.on_support
  have hr := Face.nash_restrict e href hn
  rw [hq'] at hr
  have he := hr.support_eq.symm.trans hp.support_eq
  have heq : support q.val = s := by
    rw [← Face.expand_takeFace e href,he,Face.expand_takeFace e hs]
  exact ⟨q.val,heq ▸ hn⟩

private theorem containing_threeFace_card (s : Face n) {k : Nat} (hk : k ≤ 3)
    (hs : s.free.card = k) :
    Fintype.card {t : ThreeFace n // s.Refines t.val} = (n-k).choose (3-k) := by
  let e : {t : ThreeFace n // s.Refines t.val} ≃
      {t : Face n // s.Refines t ∧ t.free.card = 3} :=
    ⟨fun t => ⟨t.val.val,t.property,t.val.property⟩,
      fun t => ⟨⟨t.val,t.property.2⟩,t.property.1⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e,
    Face.containing_card s 3 (hs.symm ▸ hk), hs]

theorem retained_card_sum {g : RealGame n} (hg : g.FullyRegular) (k : Nat) (hk : k ≤ 3) :
    (∑ t : ThreeFace n, (retained hg k t).card) =
      (layer hg k).card * (n-k).choose (3-k) := by
  classical
  have hf (t : ThreeFace n) : (retained hg k t).card =
    ∑ p ∈ layer hg k, if (support p).Refines t.val then (1 : Nat) else 0 := by
    rw [sum_boole]
    rfl
  simp_rw [hf]
  rw [sum_comm]
  have hp (p : Profile n) (hp : p ∈ layer hg k) :
      (∑ t : ThreeFace n, if (support p).Refines t.val then 1 else 0) =
        (n-k).choose (3-k) := by
    rw [sum_boole, ← Fintype.card_coe]
    let e : ↥(univ.filter (fun t : ThreeFace n => (support p).Refines t.val)) ≃
        {t : ThreeFace n // (support p).Refines t.val} :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    exact (Fintype.card_congr e).trans (containing_threeFace_card (support p) hk
      ((mem_layer hg k p).mp hp).2)
  rw [sum_congr rfl hp, sum_const, nsmul_eq_mul]
  rfl

noncomputable def pureInEquiv {g : RealGame n} (hg : g.FullyRegular) (t : ThreeFace n) :
    {v : Fin n → Bool // (Face.vertex v).Refines t.val ∧ t.val.free ⊆ g.incoming v} ≃
      ↥(layer (threeGame_regular hg t) 0) := by
  let e := t.val.numberMixers t.property
  have h (v : Fin n → Bool) (hv : (Face.vertex v).Refines t.val) :
      (threeGame g t).PureAt (fun i => v (e i).val) ↔ t.val.free ⊆ g.incoming v := by
    have hfix i a ht := Option.some.inj (hv i a ht)
    rw [PureAt, threeGame, Face.pure_restrict_iff e g v hfix]
    exact ⟨fun h i hi => (incoming_iff hg v i).mpr (h ⟨i,Face.mem_free.mp hi⟩),
      fun h i => (incoming_iff hg v i.val).mp (h (Face.mem_free.mpr i.property))⟩
  let hinv (w : {v // (threeGame g t).PureAt v}) :
      t.val.free ⊆ g.incoming (Face.corner t.val e w.val) := by
    apply (h _ (Face.corner_refines _ _ _)).mp
    have he : (fun i => Face.corner t.val e w.val (e i).val) = w.val :=
      funext (Face.corner_free _ _ _)
    rw [he]
    exact w.property
  refine (Equiv.mk (fun v => ⟨fun i => v.val (e i).val, (h _ v.property.1).mpr v.property.2⟩)
    (fun w => ⟨Face.corner t.val e w.val, Face.corner_refines _ _ _, hinv w⟩) ?_ ?_).trans
      (pureEquiv (threeGame_regular hg t))
  · intro v
    exact Subtype.ext (Face.corner_take _ _ v.property.1)
  · intro w
    exact Subtype.ext (funext (Face.corner_free _ _ _))

theorem local_pure_card_sum {g : RealGame n} (hg : g.FullyRegular) :
    (∑ t : ThreeFace n, (layer (threeGame_regular hg t) 0).card) =
      ∑ v : Fin n → Bool, (g.incoming v).card.choose 3 := by
  classical
  let P (t : ThreeFace n) (v : Fin n → Bool) :=
    (Face.vertex v).Refines t.val ∧ t.val.free ⊆ g.incoming v
  have ht (t : ThreeFace n) : (layer (threeGame_regular hg t) 0).card =
      ∑ v : Fin n → Bool, if P t v then 1 else 0 := by
    rw [sum_boole, ← Fintype.card_coe, ← Fintype.card_coe]
    exact (Fintype.card_congr (pureInEquiv hg t)).symm.trans
      (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => by simp [P])).symm)
  simp_rw [ht]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_boole, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let e : ↥(univ.filter fun t : ThreeFace n => P t v) ≃
      {t : Face n // (Face.vertex v).Refines t ∧ t.free.card = 3 ∧ t.free ⊆ g.incoming v} :=
    (Equiv.subtypeEquivRight fun _ => by simp).trans {
      toFun := fun t : {t : ThreeFace n // P t v} =>
        ⟨t.val.val,t.property.1,t.val.property,t.property.2⟩
      invFun := fun t => ⟨⟨t.val,t.property.2.1⟩,t.property.1,t.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Face.pureFaces_card]
  rfl

theorem local_counts_bound {g : RealGame n} (hg : g.FullyRegular) (t : ThreeFace n) :
    (layer (threeGame_regular hg t) 0).card + 2*(retained hg 2 t).card +
      4*(retained hg 3 t).card ≤ 18 ∧ (retained hg 3 t).card ≤ 2 := by
  let h := threeGame_regular hg t
  have ho := Cube.outcomeOK_of_mem (Cube.signTable (threeGame g t)).isLt (Cube.localOutcome_valid h)
  simp only [Cube.outcomeOK, Bool.and_eq_true_iff, decide_eq_true_eq] at ho
  have h₂ := retained_card_le hg 2 t
  have h₃ := retained_card_le hg 3 t
  rw [← Cube.pure_count h, Cube.localOutcome_squares, Cube.localOutcome_interior] at ho
  omega

end RealGame
end NashBounds
