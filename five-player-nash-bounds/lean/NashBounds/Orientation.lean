module

public import NashBounds.EquilibriumLayers
public import NashBounds.FaceRestriction
public import NashBounds.TwoMixers
public import NashBounds.BinaryWord

@[expose] public section

/-! Orient the edges by the preferred pure actions. The incoming
directions at a vertex specify exactly the restrictions in which
that vertex is a pure equilibrium. -/

namespace NashBounds

open Finset
open scoped BigOperators

namespace RealGame

noncomputable def preferredAction (g : RealGame n) (i : Fin n) (v : Opponent i → Bool) :
    Bool := decide (0 < g i v)

noncomputable def incoming (g : RealGame n) (v : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => v i = g.preferredAction i (fun j => v j.val))

@[simp] theorem mem_incoming {g : RealGame n} {v : Fin n → Bool} {i : Fin n} :
    i ∈ g.incoming v ↔ v i = g.preferredAction i (fun j => v j.val) := by
  simp [incoming]

theorem incoming_iff {g : RealGame n} (hg : g.FullyRegular) (v : Fin n → Bool) (i : Fin n) :
    i ∈ g.incoming v ↔
      match v i with
      | false => g.delta i (bitPoint v) ≤ 0
      | true => 0 ≤ g.delta i (bitPoint v) := by
  have hn := hg.corner_nonzero v i
  rw [mem_incoming, preferredAction, ← delta_bitPoint g i v]
  cases he : v i
  · simp [not_lt]
  · have h : 0 < g.delta i (bitPoint v) ↔ 0 ≤ g.delta i (bitPoint v) :=
      ⟨fun h => h.le, fun h => lt_of_le_of_ne h hn.symm⟩
    simpa using h

private def assemble (i : Fin n) (w : Opponent i → Bool) (a : Bool) : Fin n → Bool :=
  fun j => if h : j ≠ i then w ⟨j,h⟩ else a

private noncomputable def incomingEquiv (g : RealGame n) (i : Fin n) :
    (Opponent i → Bool) ≃ {v : Fin n → Bool // i ∈ g.incoming v} where
  toFun w := ⟨assemble i w (g.preferredAction i w), by
    rw [mem_incoming]
    have he : (fun j : Opponent i => assemble i w (g.preferredAction i w) j.val) = w := by
      funext j
      simp [assemble,j.property]
    rw [he]
    simp [assemble]⟩
  invFun v := fun j => v.val j.val
  left_inv w := by
    funext j
    simp [assemble,j.property]
  right_inv v := by
    apply Subtype.ext
    funext j
    by_cases h : j ≠ i
    · simp [assemble,h]
    · have hv := mem_incoming.mp v.property
      simpa [not_ne_iff.mp h,assemble] using hv.symm

private theorem opponent_card (i : Fin n) : Fintype.card (Opponent i) = n-1 := by
  have he : Fintype.card {j : Fin n // j = i} = 1 := by
    let : Unique {j : Fin n // j = i} := ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext j.property⟩
    exact Fintype.card_unique
  rw [Fintype.card_subtype_compl, Fintype.card_fin, he]

theorem indegree_sum (g : RealGame n) :
    (∑ v : Fin n → Bool, (g.incoming v).card) = n*2^(n-1) := by
  classical
  have hcard (i : Fin n) : (univ.filter (fun v : Fin n → Bool => i ∈ g.incoming v)).card = 2^(n-1) := by
    rw [← Fintype.card_coe]
    have h := Fintype.card_congr (incomingEquiv g i)
    rw [Fintype.card_fun, Fintype.card_bool, opponent_card] at h
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)).trans h.symm
  have hsum (v : Fin n → Bool) :
      (g.incoming v).card = ∑ i : Fin n, if i ∈ g.incoming v then 1 else 0 := by
    rw [Finset.sum_boole, filter_mem_eq_inter, univ_inter]
    rfl
  simp_rw [hsum]
  rw [sum_comm]
  simp only [Finset.sum_boole, hcard, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

def PureAt (g : RealGame n) (v : Fin n → Bool) : Prop :=
  g.NashOn (Face.vertex v) (bitPoint v)

theorem pureAt_iff_incoming {g : RealGame n} (hg : g.FullyRegular) (v : Fin n → Bool) :
    g.PureAt v ↔ (g.incoming v).card = n := by
  have he : (g.incoming v).card = n ↔ g.incoming v = univ := by
    simpa only [card_univ,Fintype.card_fin] using (card_eq_iff_eq_univ (s := g.incoming v))
  rw [he]
  constructor
  · intro h
    apply eq_univ_of_forall
    intro i
    rw [incoming_iff hg]
    have hi := h i
    cases he : v i <;> simp [Face.vertex,he] at hi ⊢ <;> exact hi.2
  · intro h i
    have hi : i ∈ g.incoming v := h.symm ▸ mem_univ _
    rw [incoming_iff hg] at hi
    cases he : v i <;> simpa [Face.vertex, bitPoint, action, he] using hi

private theorem support_zero_iff (s : Face n) : s.free.card = 0 ↔ ∃ v, s = Face.vertex v := by
  constructor
  · intro hs
    have he := card_eq_zero.mp hs
    refine ⟨fun i => (s i).getD false,?_⟩
    funext i
    cases hi : s i with
    | none =>
      have ht := Face.mem_free.mpr hi
      simp [he] at ht
    | some a => simp [hi,Face.vertex]
  · rintro ⟨v,rfl⟩
    simp

private theorem bitPoint_inj : Function.Injective (bitPoint (n := n)) := by
  intro v w h
  funext i
  have hi := congrFun h i
  cases hv : v i <;> cases hw : w i <;> simp [bitPoint,action,hv,hw] at *

noncomputable def pureEquiv {g : RealGame n} (hg : g.FullyRegular) :
    {v // g.PureAt v} ≃ ↥(layer hg 0) :=
  Equiv.ofBijective (fun v => ⟨bitPoint v.val, (mem_layer hg 0 _).mpr
    ⟨⟨Face.vertex v.val,v.property⟩, by rw [v.property.support_eq,Face.vertex_free,card_empty]⟩⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (bitPoint_inj (congrArg Subtype.val h))
      · intro x
        obtain ⟨hx,h₀⟩ := (mem_layer hg 0 x.val).mp x.property
        obtain ⟨v,hv⟩ := (support_zero_iff _).mp h₀
        have he := hx.on_support
        rw [hv] at he
        have heq : x.val = bitPoint v := by
          rw [← he.lift_project]
          funext i
          simp [Face.lift,Face.vertex,bitPoint]
        rw [heq] at he
        exact ⟨⟨v,he⟩, Subtype.ext heq.symm⟩)

theorem sink_count {g : RealGame n} (hg : g.FullyRegular) :
    (∑ v : Fin n → Bool, if (g.incoming v).card = n then 1 else 0) = (layer hg 0).card := by
  classical
  rw [sum_boole, ← Fintype.card_coe]
  have he : ↥(univ.filter (fun v : Fin n → Bool => (g.incoming v).card = n)) ≃
      {v // g.PureAt v} := Equiv.subtypeEquivRight fun v => by
    simpa using (pureAt_iff_incoming hg v).symm
  exact (Fintype.card_congr (he.trans (pureEquiv hg))).trans (Fintype.card_coe _)

end RealGame
end NashBounds
