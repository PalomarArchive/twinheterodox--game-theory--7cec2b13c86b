module

public import NashBounds.Faces
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! A containing face is obtained by freeing some of the coordinates
that the smaller face fixed. This identifies the incidences counted in
Sections 3 and 4 without choosing an ordering of the cube's faces. -/

namespace NashBounds.Face

open Finset

def free (s : Face n) : Finset (Fin n) :=
  univ.filter fun i => s i = none

@[simp] theorem mem_free {s : Face n} {i : Fin n} : i ∈ s.free ↔ s i = none := by
  simp [free]

abbrev DimensionalFace (n k : Nat) := {s : Face n // s.free.card = k}

private abbrev faceLayout (n k : Nat) :=
  Σ S : ↥((univ : Finset (Fin n)).powersetCard k), ({i : Fin n // i ∉ S.val} → Bool)

private def layoutToFace {n k : Nat} (L : faceLayout n k) : Face n :=
  fun i => if h : i ∈ L.1.val then none else some (L.2 ⟨i,h⟩)

private theorem layout_free {n k : Nat} (L : faceLayout n k) :
    (layoutToFace L).free = L.1.val := by
  ext i
  by_cases hi : i ∈ L.1.val <;> simp [layoutToFace, hi]

private def equivLayout (n k : Nat) : DimensionalFace n k ≃ faceLayout n k where
  toFun s := ⟨⟨s.val.free, mem_powersetCard.mpr ⟨subset_univ _,s.property⟩⟩,
    fun i => (s.val i.val).getD false⟩
  invFun L := ⟨layoutToFace L, by rw [layout_free]; exact (mem_powersetCard.mp L.1.property).2⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    cases hs : s.val i <;> simp [layoutToFace, hs]
  right_inv L := by
    have h := layout_free L
    cases L with
    | mk S b =>
      apply Sigma.ext
      · exact Subtype.ext h
      · have heq (i : Fin n) : i ∉ (layoutToFace ⟨S,b⟩).free ↔ i ∉ S.val := by
          rw [layout_free]
        refine Function.hfunext (congrArg Subtype (funext fun i => propext (heq i))) ?_
        rintro ⟨i,hi⟩ ⟨j,hj⟩ he
        have hij : i = j := (Subtype.heq_iff_coe_eq heq).mp he
        subst j
        simp [layoutToFace, hj]

theorem dimensionalFace_card (n k : Nat) :
    Nat.card (DimensionalFace n k) = 2^(n-k) * n.choose k := by
  rw [Nat.card_congr (equivLayout n k)]
  unfold faceLayout
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_sigma]
  have hs (S : ↥((univ : Finset (Fin n)).powersetCard k)) :
      Fintype.card {i : Fin n // i ∉ S.val} = n-k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr
    exact (Fintype.card_coe S.val).trans (mem_powersetCard.mp S.property).2
  simp only [Fintype.card_fun, Fintype.card_bool, hs, sum_const, card_univ, Fintype.card_coe,
    card_powersetCard, Fintype.card_fin, nsmul_eq_mul, Nat.mul_comm]
  rfl

theorem mixer_card_eq_free (s : Face n) : Fintype.card s.Mixer = s.free.card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => mem_free.symm)

noncomputable def numberMixers (s : Face n) {k : Nat} (h : s.free.card = k) : Fin k ≃ s.Mixer :=
  (Fintype.equivFinOfCardEq ((mixer_card_eq_free s).trans h)).symm

def Refines (s t : Face n) : Prop := ∀ i a, t i = some a → s i = some a

instance (s t : Face n) : Decidable (s.Refines t) := by
  unfold Refines
  infer_instance

theorem free_subset_of_refines {s t : Face n} (h : s.Refines t) : s.free ⊆ t.free := by
  intro i hi
  rw [mem_free] at hi ⊢
  cases ht : t i with
  | none => rfl
  | some a => exact (by simpa [hi] using h i a ht : False).elim

def freeAlong (s : Face n) (d : Finset (Fin n)) : Face n :=
  fun i => if i ∈ d then none else s i

theorem refines_freeAlong (s : Face n) (d : Finset (Fin n)) : s.Refines (s.freeAlong d) := by
  intro i a h
  by_cases hi : i ∈ d <;> simp_all [freeAlong]

@[simp] theorem free_freeAlong (s : Face n) (d : Finset (Fin n)) :
    (s.freeAlong d).free = s.free ∪ d := by
  ext i
  by_cases hi : i ∈ d <;> simp [freeAlong,hi]

theorem freeAlong_sdiff {s t : Face n} (h : s.Refines t) :
    s.freeAlong (t.free \ s.free) = t := by
  funext i
  cases ht : t i with
  | none =>
    by_cases hs : s i = none <;> simp [freeAlong,mem_sdiff,ht,hs]
  | some a => simp [freeAlong,mem_sdiff,ht,h i a ht]

/-- The number of (k)-dimensional faces containing a fixed face
of dimension (r) is (inom{n-r}{k-r}). -/
noncomputable def containingEquiv (s : Face n) (k : Nat) (hk : s.free.card ≤ k) :
    {t : Face n // s.Refines t ∧ t.free.card = k} ≃
      ↥((univ \ s.free).powersetCard (k-s.free.card)) where
  toFun t := ⟨t.val.free \ s.free, by
    have hs := free_subset_of_refines t.property.1
    rw [mem_powersetCard]
    exact ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
      by rw [card_sdiff_of_subset hs, t.property.2]⟩⟩
  invFun d := ⟨s.freeAlong d.val, by
    have hd := mem_powersetCard.mp d.property
    have hdisj : Disjoint s.free d.val := by
      rw [disjoint_left]
      intro i hi hid
      exact (mem_sdiff.mp (hd.1 hid)).2 hi
    refine ⟨refines_freeAlong _ _,?_⟩
    rw [free_freeAlong, card_union_of_disjoint hdisj, hd.2]
    omega⟩
  left_inv t := Subtype.ext (freeAlong_sdiff t.property.1)
  right_inv d := by
    apply Subtype.ext
    have hd := (mem_powersetCard.mp d.property).1
    change (s.freeAlong d.val).free \ s.free = d.val
    rw [free_freeAlong]
    ext i
    constructor
    · intro hi
      have h := mem_sdiff.mp hi
      exact (mem_union.mp h.1).resolve_left h.2
    · intro hi
      exact mem_sdiff.mpr ⟨mem_union_right _ hi,(mem_sdiff.mp (hd hi)).2⟩

theorem containing_card (s : Face n) (k : Nat) (hk : s.free.card ≤ k) :
    Nat.card {t : Face n // s.Refines t ∧ t.free.card = k} =
      (n-s.free.card).choose (k-s.free.card) := by
  rw [Nat.card_congr (containingEquiv s k hk), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

theorem square_in_threeFaces {s : Face n} (hs : s.free.card = 2) :
    Nat.card {t : Face n // s.Refines t ∧ t.free.card = 3} = n-2 := by
  rw [containing_card _ _ (by omega), hs]
  simp

theorem threeFace_in_threeFaces {s : Face n} (hs : s.free.card = 3) :
    Nat.card {t : Face n // s.Refines t ∧ t.free.card = 3} = 1 := by
  rw [containing_card _ _ (by omega), hs]
  simp

/-- The vertex written as a zero-dimensional face. -/
def vertex (v : Fin n → Bool) : Face n := fun i => some (v i)

@[simp] theorem vertex_free (v : Fin n → Bool) : (vertex v).free = ∅ := by
  ext i
  simp [vertex]

/-- For a corner with a specified set of incoming directions, there
are (inom{d}{k}) containing (k)-faces with only incoming
free directions. -/
noncomputable def pureFacesEquiv (v : Fin n → Bool) (incoming : Finset (Fin n)) (k : Nat) :
    {t : Face n // (vertex v).Refines t ∧ t.free.card = k ∧ t.free ⊆ incoming} ≃
      ↥(incoming.powersetCard k) where
  toFun t := ⟨t.val.free, mem_powersetCard.mpr ⟨t.property.2.2,t.property.2.1⟩⟩
  invFun d := ⟨(vertex v).freeAlong d.val, by
    refine ⟨refines_freeAlong _ _,?_⟩
    simpa using ⟨(mem_powersetCard.mp d.property).2,(mem_powersetCard.mp d.property).1⟩⟩
  left_inv t := by
    apply Subtype.ext
    have he := freeAlong_sdiff t.property.1
    simpa using he
  right_inv d := by apply Subtype.ext; simp

theorem pureFaces_card (v : Fin n → Bool) (incoming : Finset (Fin n)) (k : Nat) :
    Nat.card {t : Face n // (vertex v).Refines t ∧ t.free.card = k ∧ t.free ⊆ incoming} =
      incoming.card.choose k := by
  rw [Nat.card_congr (pureFacesEquiv v incoming k), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_powersetCard]

#print axioms square_in_threeFaces
#print axioms pureFaces_card

end NashBounds.Face
