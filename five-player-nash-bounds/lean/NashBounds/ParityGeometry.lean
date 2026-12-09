module

public import NashBounds.ParitySigns

@[expose] public section

/-! The geometry of the constant parity rows. In the 2+3 split,
label the majority players 0, 1 and 2. The remaining coordinates
label the parallel majority faces and their mixed neighbors. -/

namespace NashBounds.ParityGeometry

open Finset Function
open scoped BigOperators

def degree (c : Fin 5 → Bool) (v : Fin 5 → Bool) : Fin 6 :=
  ⟨(univ.filter fun i => c i = cornerParity v).card, Nat.lt_succ_of_le (by
    simpa using card_filter_le (univ : Finset (Fin 5)) (fun i => c i = cornerParity v))⟩

def Majority (c : Fin 5 → Bool) (r : Equiv.Perm (Fin 5)) (b : Bool) : Prop :=
  ∀ i, c (r i) = if i.val < 3 then b else !b

instance (c : Fin 5 → Bool) (r : Equiv.Perm (Fin 5)) (b : Bool) :
    Decidable (Majority c r b) := by
  unfold Majority
  infer_instance

private def moves (i j : Fin 5) : Equiv.Perm (Fin 5) :=
  let s := Equiv.swap 3 i
  (Equiv.swap 4 (s.symm j)).trans s

theorem constant_row_cases :
    ∀ c : Fin 5 → Bool,
      (∑ v : Fin 5 → Bool, vertexDefect (degree c v)) = 48 ∨
        ∃ r : Equiv.Perm (Fin 5), ∃ b, Majority c r b := by
  have h : ∀ c : Fin 5 → Bool,
      (∑ v : Fin 5 → Bool, vertexDefect (degree c v)) = 48 ∨
        ∃ (i j : Fin 5) (b : Bool), Majority c (moves i j) b := by
    decide +kernel
  intro c
  exact (h c).imp_right (fun ⟨i,j,b,hb⟩ => ⟨moves i j,b,hb⟩)

theorem incoming_of_adjusted {g : RealGame 5} {c : Fin 5 → Bool}
    (hc : ∀ i v, g.adjustedSign i v = c i) (v : Fin 5 → Bool) (i : Fin 5) :
    i ∈ g.incoming v ↔ c i = cornerParity v := by
  rw [RealGame.mem_incoming, ← hc i v, RealGame.adjustedSign]
  cases v i <;> cases cornerParity v <;>
    cases g.preferredAction i (fun j => v j.val) <;> decide

theorem sum_defect_eq {g : RealGame 5} (hg : g.FullyRegular) {c : Fin 5 → Bool}
    (hc : ∀ i v, g.adjustedSign i v = c i) :
    (∑ v, vertexDefect ((RealGame.fiveCounts hg).degree v)) =
      ∑ v : Fin 5 → Bool, vertexDefect (degree c v) := by
  have he (v : Fin 5 → Bool) : g.incoming v = univ.filter (fun i => c i = cornerParity v) := by
    ext i
    rw [incoming_of_adjusted hc]
    simp
  calc
    _ = ∑ v : Fin 32, vertexDefect (degree c (BinaryWord.decode (n := 5) v)) := by
      apply sum_congr rfl
      intro v _
      congr 1
      exact Fin.ext (congrArg Finset.card (he _))
    _ = _ := RealGame.sum_decode (n := 5) (fun v => vertexDefect (degree c v))

def relabel (r : Equiv.Perm (Fin 5)) (s : Face 5) : Face 5 :=
  s ∘ r.symm

theorem relabel_injective (r : Equiv.Perm (Fin 5)) : Injective (relabel r) := by
  intro s t h
  funext i
  simpa [relabel] using congrFun h (r i)

@[simp] theorem relabel_apply (r : Equiv.Perm (Fin 5)) (s : Face 5) (i : Fin 5) :
    relabel r s (r i) = s i := by simp [relabel]

theorem relabel_free_card (r : Equiv.Perm (Fin 5)) (s : Face 5) :
    (relabel r s).free.card = s.free.card := by
  have he : (relabel r s).free = s.free.map r.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := r.surjective i
    simp only [Face.mem_free,relabel_apply,mem_map,Equiv.toEmbedding_apply,Equiv.apply_eq_iff_eq]
    exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,h⟩ => h ▸ hk⟩
  rw [he,card_map]

theorem relabel_refines (r : Equiv.Perm (Fin 5)) {s t : Face 5} (h : s.Refines t) :
    (relabel r s).Refines (relabel r t) := fun i a hi => h (r.symm i) a hi

def outside (d : Fin 2) : Fin 5 := ⟨3+d.val, by omega⟩
def slotFixed (z : Fin 6) : Fin 5 := ⟨z.val/2, by omega⟩
def slotAction (z : Fin 6) : Bool := decide (z.val%2=1)
def slotValue (a : Fin 2) : Bool := decide (a.val=1)

def majorityFace (a b : Fin 2) : Face 5 := fun i =>
  if i = 3 then some (slotValue a) else if i = 4 then some (slotValue b) else none

def originalSquare (a b : Fin 2) (z : Fin 6) : Face 5 := fun i =>
  if i = slotFixed z then some (slotAction z) else majorityFace a b i

def adjacency (f : MixedFace) : Face 5 := fun i =>
  if i = slotFixed f.2.2 then some (slotAction f.2.2)
  else if i = outside f.1.rev then some (slotValue f.2.1)
  else none

theorem majorityFace_free : ∀ a b, (majorityFace a b).free.card = 3 := by decide +kernel
theorem originalSquare_free : ∀ a b z, (originalSquare a b z).free.card = 2 := by decide +kernel
theorem adjacency_free : ∀ f, (adjacency f).free.card = 3 := by decide +kernel
theorem originalSquare_refines : ∀ a b z, (originalSquare a b z).Refines (majorityFace a b) := by
  decide +kernel
theorem adjacency_refines : ∀ a b z d, (originalSquare a b z).Refines
    (adjacency (d, if d = 0 then b else a, z)) := by
  decide +kernel
theorem majorityFace_free_majority : ∀ a b i, majorityFace a b i = none → i.val < 3 := by
  decide +kernel
theorem originalSquare_free_majority : ∀ a b z i, originalSquare a b z i = none → i.val < 3 := by
  decide +kernel
theorem adjacency_free_types : ∀ f : MixedFace,
    (∃ i, adjacency f i = none ∧ i.val < 3) ∧
      (∃ i, adjacency f i = none ∧ 3 ≤ i.val) := by
  decide +kernel

theorem adjacency_injective : Injective adjacency := by
  change ∀ f f', adjacency f = adjacency f' → f = f'
  decide +kernel

theorem originalSquare_injective (a b : Fin 2) : Injective (originalSquare a b) := by
  revert a b
  decide +kernel

noncomputable def parallel (r : Equiv.Perm (Fin 5)) (a b : Fin 2) : RealGame.ThreeFace 5 :=
  ⟨relabel r (majorityFace a b), by rw [relabel_free_card,majorityFace_free]⟩

noncomputable def mixed (r : Equiv.Perm (Fin 5)) (f : MixedFace) : RealGame.ThreeFace 5 :=
  ⟨relabel r (adjacency f), by rw [relabel_free_card,adjacency_free]⟩

theorem mixed_inj (r : Equiv.Perm (Fin 5)) : Injective (mixed r) :=
  fun _ _ h => adjacency_injective (relabel_injective r (congrArg Subtype.val h))

theorem majority_on_parallel_free {c : Fin 5 → Bool} {r : Equiv.Perm (Fin 5)} {b : Bool}
    (h : Majority c r b) (a a' : Fin 2) {i : Fin 5}
    (hi : (parallel r a a').val i = none) : c i = b := by
  obtain ⟨j,rfl⟩ := r.surjective i
  change relabel r (majorityFace a a') (r j) = none at hi
  rw [relabel_apply] at hi
  simpa [majorityFace_free_majority _ _ _ hi] using h j

theorem majority_on_square_free {c : Fin 5 → Bool} {r : Equiv.Perm (Fin 5)} {b : Bool}
    (h : Majority c r b) (a a' : Fin 2) (z : Fin 6) {i : Fin 5}
    (hi : relabel r (originalSquare a a' z) i = none) : c i = b := by
  obtain ⟨j,rfl⟩ := r.surjective i
  rw [relabel_apply] at hi
  simpa [originalSquare_free_majority _ _ _ _ hi] using h j

theorem mixed_signs {c : Fin 5 → Bool} {r : Equiv.Perm (Fin 5)} {b : Bool}
    (h : Majority c r b) (f : MixedFace) :
    ∃ i j : (mixed r f).val.Mixer, c i.val ≠ c j.val := by
  obtain ⟨⟨i,hi,hmi⟩,⟨j,hj,hmj⟩⟩ := adjacency_free_types f
  refine ⟨⟨r i,by simpa [mixed] using hi⟩,⟨r j,by simpa [mixed] using hj⟩,?_⟩
  have hci := h i
  have hcj := h j
  simp only [ite_eq_left hmi, ite_eq_right (Nat.not_lt.mpr hmj)] at hci hcj
  rw [hci,hcj]
  cases b <;> decide

end NashBounds.ParityGeometry
