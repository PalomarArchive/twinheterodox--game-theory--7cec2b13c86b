module

public import NashBounds.RealCube
public import NashBounds.FacetConstruction
public import Mathlib.Order.Fin.SuccAboveOrderIso

@[expose] public section

/-! The two-mixer test on a square of the three-cube. There is at
most one equilibrium on the square, and it can occupy only the
index slot selected by the two active edge signs. -/

namespace NashBounds.Cube

open Face RealGame

private def op₀ (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0
private def op₁ (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2
def bit (a : Bool) : Nat := if a then 1 else 0

def squareSlot (i : Fin 3) (a : Bool) : Fin 6 := ⟨2*i.val+bit a, by
  have hi := i.isLt
  cases a <;> simp [bit] <;> omega⟩

theorem squareSlot_injective : Function.Injective (fun ia : Fin 3 × Bool => squareSlot ia.1 ia.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have h := congrArg Fin.val he
  change 2*i.val+bit a = 2*j.val+bit b at h
  have ht : i = j := by apply Fin.ext; cases a <;> cases b <;> simp [bit] at h <;> omega
  have ha : a = b := by cases a <;> cases b <;> simp_all [bit]
  exact Prod.ext ht ha

@[simp] theorem squareSlot_div (i : Fin 3) (a : Bool) : (squareSlot i a).val / 2 = i.val := by
  change (2*i.val+bit a) / 2 = i.val
  cases a <;> (simp only [bit, Bool.false_eq_true, ite_false, ite_true]; omega)

@[simp] theorem squareSlot_mod (i : Fin 3) (a : Bool) : (squareSlot i a).val % 2 = bit a := by
  cases a <;> simp [squareSlot, bit]

private theorem op₀_val : ∀ i : Fin 3, (if i.val == 0 then 1 else 0) = (op₀ i).val := by
  decide +kernel

private theorem op₁_val : ∀ i : Fin 3, (if i.val == 2 then 1 else 2) = (op₁ i).val := by
  decide +kernel

noncomputable def squarePlayers (i : Fin 3) (a : Bool) : Fin 2 ≃ (facet i a).Mixer :=
  (Fin.succAboveOrderIso i).toEquiv.trans (Equiv.subtypeEquivRight (by
    intro j
    simp))

@[simp] private theorem squarePlayers_zero (i : Fin 3) (a : Bool) :
    (squarePlayers i a 0).val = op₀ i := by
  change i.succAbove 0 = op₀ i
  revert i
  decide +kernel

@[simp] private theorem squarePlayers_one (i : Fin 3) (a : Bool) :
    (squarePlayers i a 1).val = op₁ i := by
  change i.succAbove 1 = op₁ i
  revert i
  decide +kernel

private def squareCorner (i : Fin 3) (a b c : Bool) : Fin 8 :=
  ⟨bit a*2^i.val + bit b*2^(op₀ i).val + bit c*2^(op₁ i).val, by
    revert i a b c
    decide +kernel⟩

private theorem squareCorner_coord (i : Fin 3) (a b c : Bool) :
    (BinaryWord.decode (squareCorner i a b c) i = a) ∧
      BinaryWord.decode (squareCorner i a b c) (op₀ i) = b ∧
      BinaryWord.decode (squareCorner i a b c) (op₁ i) = c := by
  revert i a b c
  decide +kernel

private theorem emb_squareCorner (i : Fin 3) (a : Bool) (w : Fin 2 → Bool) :
    emb (squarePlayers i a) (bitPoint w) =
      bitPoint (BinaryWord.decode (squareCorner i a (w 0) (w 1))) := by
  funext j
  have h := squareCorner_coord i a (w 0) (w 1)
  by_cases he : j = i
  · subst j
    have hf : facet i a i = some a := by simp [facet]
    rw [emb_fixed _ _ hf]
    simp [bitPoint, h.1]
  · let j' : (facet i a).Mixer := ⟨j,facet_mixer_iff.mpr he⟩
    obtain ⟨k,hk⟩ := (squarePlayers i a).surjective j'
    have hz : (squarePlayers i a k).val = j := congrArg Subtype.val hk
    rw [← hz, emb_free]
    fin_cases k
    · simp [bitPoint, h.2.1]
    · simp [bitPoint, h.2.2]

private theorem full_square (i : Fin 3) (a : Bool) :
    expandFace (squarePlayers i a) (Face.full 2) = facet i a := by
  funext j
  by_cases h : facet i a j = none <;> simp [expandFace, Face.full, h]

private theorem restrict_square_nash {g : RealGame 3} {i : Fin 3} {a : Bool} {p : Profile 3}
    (h : g.NashOn (facet i a) p) :
    (restrict (squarePlayers i a) g).NashOn (Face.full 2) (takeProfile (squarePlayers i a) p) := by
  have he : takeFace (squarePlayers i a) (facet i a) = Face.full 2 := by
    funext j
    exact (squarePlayers i a j).property
  rw [← he]
  exact nash_restrict (squarePlayers i a) (fun _ _ h => h) h

theorem square_unique {g : RealGame 3} (hg : g.FullyRegular)
    {i : Fin 3} {a : Bool} {p q : Profile 3}
    (hp : g.NashOn (facet i a) p) (hq : g.NashOn (facet i a) q) : p = q := by
  let e := squarePlayers i a
  have he := mixed_two_unique (fullyRegular_restrict e hg)
    (restrict_square_nash hp) (restrict_square_nash hq)
  have hl (x : Profile 3) (hx : g.NashOn (facet i a) x) : emb e (takeProfile e x) = x :=
    emb_takeProfile_on e (fun _ _ h => h) hx
  rw [← hl p hp, ← hl q hq, he]

private theorem square_index_restrict {g : RealGame 3} (hg : g.FullyRegular)
    {i : Fin 3} {a : Bool} {p : Profile 3} (h : g.NashOn (facet i a) p) :
    g.equilibriumIndex p =
      (restrict (squarePlayers i a) g).equilibriumIndex (takeProfile (squarePlayers i a) p) := by
  let e := squarePlayers i a
  let q := takeProfile e p
  let s := Face.full 2
  have hq : (restrict e g).NashOn s q := restrict_square_nash h
  have hp : emb e q = p := emb_takeProfile_on e (fun _ _ h => h) h
  have hs : (expandFace e s).lift (expandProfile e s (s.project q)) = p := by
    rw [lift_expand, hq.lift_project, hp]
  have hcoord : expandProfile e s (s.project q) = (expandFace e s).project p := by
    funext j
    have hj := congrFun hs j.val
    simpa [Face.lift, j.property] using hj
  unfold RealGame.equilibriumIndex
  rw [equilibriumJacobian_eq (hg.regularOn h),
    equilibriumJacobian_eq ((fullyRegular_restrict e hg).regularOn hq)]
  congr 1
  have hd := reduced_neg_det_expand e g s (s.project q)
  rw [hcoord, show expandFace e s = facet i a from full_square i a] at hd
  exact hd

private theorem square_favors_fixed {g : RealGame 3} (hg : g.FullyRegular)
    {i : Fin 3} {a : Bool} {p : Profile 3} (h : g.NashOn (facet i a) p) :
    ∃ b c : Bool, preferred (signTable g).val (squareCorner i a b c).val i.val = a := by
  let e := squarePlayers i a
  let q := takeProfile e p
  let f := fun x : Profile 2 => g.delta i (emb e x)
  have hq := restrict_square_nash h
  have hcube (j : Fin 2) : 0 ≤ q j ∧ q j ≤ 1 := ⟨(hq j).1.le,(hq j).2.1.le⟩
  have hp : emb e q = p := emb_takeProfile_on e (fun _ _ h => h) h
  have hz := (hg.regularOn h).1 i
  have hfi : facet i a i = some a := by simp [facet]
  rw [hfi] at hz
  by_contra! hn
  have hcode (w : Fin 2 → Bool) :
      decide (0 < f (bitPoint w)) ≠ a := by
    simpa only [preferred_signTable, ← emb_squareCorner] using hn (w 0) (w 1)
  cases a
  · have hh (w : Fin 2 → Bool) : (-f) (bitPoint w) ≤ 0 := by
      have heq : decide (0 < f (bitPoint w)) = true := by
        cases he : decide (0 < f (bitPoint w)) with
        | false => exact (hcode w he).elim
        | true => rfl
      exact neg_nonpos.mpr (of_decide_eq_true heq).le
    have hn := separatelyAffine_nonpos (separatelyAffine_neg (delta_emb_separatelyAffine e g i))
      hh q hcube
    change -g.delta i (emb e q) ≤ 0 at hn
    rw [hp] at hn
    exact (not_le_of_gt hz.2) (neg_nonpos.mp hn)
  · have hh (w : Fin 2 → Bool) : f (bitPoint w) ≤ 0 :=
      le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr (hcode w)))
    have hn := separatelyAffine_nonpos (delta_emb_separatelyAffine e g i) hh q hcube
    change g.delta i (emb e q) ≤ 0 at hn
    rw [hp] at hn
    exact (not_le_of_gt hz.2) hn

private theorem preferred_square (g : RealGame 3) (i : Fin 3) (a : Bool)
    (w : Fin 2 → Bool) (j : Fin 2) :
    preferred (signTable g).val (squareCorner i a (w 0) (w 1)).val (squarePlayers i a j).val.val =
      decide (0 < (restrict (squarePlayers i a) g).delta j (bitPoint w)) := by
  rw [preferred_signTable, ← emb_squareCorner, delta_restrict]

private theorem straddle_signs {a b : ℝ} (h : a*b < 0) :
    decide (0 < a) ≠ decide (0 < b) ∧ b-a ≠ 0 ∧ (0 < b-a ↔ 0 < b) := by
  rcases mul_neg_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hs : b-a < 0 := by linarith
    simp [ha, hb.not_gt, hs.ne, hs.not_gt]
  · have hs : 0 < b-a := by linarith
    simp [ha.not_gt, hb, hs.ne', hs]

private theorem square_index_sign {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Degree.orientation (-(a*b)) = if decide (0 < a) != decide (0 < b) then 1 else -1 := by
  unfold Degree.orientation
  by_cases hapos : 0 < a <;> by_cases hbpos : 0 < b
  · simp [hapos, hbpos, (mul_pos hapos hbpos).not_gt]
  · have hn : b < 0 := lt_of_le_of_ne (le_of_not_gt hbpos) hb
    simp [hapos, hbpos, mul_neg_of_pos_of_neg hapos hn]
  · have hn : a < 0 := lt_of_le_of_ne (le_of_not_gt hapos) ha
    simp [hapos, hbpos, mul_neg_of_neg_of_pos hn hbpos]
  · have hna : a < 0 := lt_of_le_of_ne (le_of_not_gt hapos) ha
    have hnb : b < 0 := lt_of_le_of_ne (le_of_not_gt hbpos) hb
    simp [hapos, hbpos, (mul_pos_of_neg_of_neg hna hnb).not_gt]

theorem square_mixed_slot {g : RealGame 3} (hg : g.FullyRegular)
    {i : Fin 3} {a : Bool} {p : Profile 3} (h : g.NashOn (facet i a) p) :
    ∃ s : Bool, squareIndex (signTable g).val i.val (bit a) = some s ∧
      g.equilibriumIndex p = if s then 1 else -1 := by
  let e := squarePlayers i a
  let G := restrict e g
  have hG := fullyRegular_restrict e hg
  have hq := restrict_square_nash h
  have hs (j : Fin 2) :=
    straddle_signs (mixed_two_straddle hG hq j)
  let L (j : Fin 2) := decide (0 < G.low j)
  let R (j : Fin 2) := decide (0 < G.high j)
  have hlo (j : Fin 2) : preferred (signTable g).val (squareCorner i a false false).val (e j).val.val =
      L j := by
    rw [preferred_square g i a (fun _ => false) j, delta_two]
    simp [L, G, e, bitPoint, action]
  have hhi₀ : preferred (signTable g).val (squareCorner i a false true).val (op₀ i).val =
      R 0 := by
    have he := preferred_square g i a (fun j => j == 1) 0
    change preferred (signTable g).val (squareCorner i a false true).val (e 0).val.val =
      decide (0 < G.delta 0 (bitPoint (fun j => j == 1))) at he
    rw [show (e 0).val = op₀ i from squarePlayers_zero i a, delta_two] at he
    simpa [R, bitPoint, action, RealGame.slope, show (0 : Fin 2).rev = 1 by decide] using he
  have hhi₁ : preferred (signTable g).val (squareCorner i a true false).val (op₁ i).val =
      R 1 := by
    have he := preferred_square g i a (fun j => j == 0) 1
    change preferred (signTable g).val (squareCorner i a true false).val (e 1).val.val =
      decide (0 < G.delta 1 (bitPoint (fun j => j == 0))) at he
    rw [show (e 1).val = op₁ i from squarePlayers_one i a, delta_two] at he
    simpa [R, bitPoint, action, RealGame.slope, show (1 : Fin 2).rev = 0 by decide] using he
  let V := bit a * 2^i.val
  let X := 2^(op₀ i).val
  let Y := 2^(op₁ i).val
  have hbase : (squareCorner i a false false).val = V := by simp [squareCorner, V, bit]
  have hstep₀ : (squareCorner i a true false).val = V + X := by simp [squareCorner, V, X, bit]
  have hstep₁ : (squareCorner i a false true).val = V + Y := by simp [squareCorner, V, Y, bit]
  have hboth : (squareCorner i a true true).val = V + X + Y := by simp [squareCorner, V, X, Y, bit]
  have hfixed :
      [V, V+X, V+Y, V+X+Y].any (fun w => preferred (signTable g).val w i.val == a) = true := by
    obtain ⟨b,c,hb⟩ := square_favors_fixed hg h
    apply List.any_eq_true.mpr
    refine ⟨(squareCorner i a b c).val, ?_, by simp [hb]⟩
    cases b <;> cases c <;> simp [hbase,hstep₀,hstep₁,hboth]
  have hlow₀ := hlo 0
  have hlow₁ := hlo 1
  rw [hbase, squarePlayers_zero] at hlow₀
  rw [hbase, squarePlayers_one] at hlow₁
  rw [hstep₁] at hhi₀
  rw [hstep₀] at hhi₁
  refine ⟨R 0 != R 1, ?_, ?_⟩
  · unfold squareIndex
    dsimp only
    rw [op₀_val i, op₁_val i]
    change (if (preferred (signTable g).val (V+Y) (op₀ i).val ==
        preferred (signTable g).val V (op₀ i).val) ||
        (preferred (signTable g).val (V+X) (op₁ i).val ==
        preferred (signTable g).val V (op₁ i).val) then none else
      if [V,V+X,V+Y,V+X+Y].any (fun w => preferred (signTable g).val w i.val == (bit a == 1))
      then some (preferred (signTable g).val (V+Y) (op₀ i).val !=
        preferred (signTable g).val (V+X) (op₁ i).val) else none) = _
    have hbit : (bit a == 1) = a := by cases a <;> rfl
    have hn (j : Fin 2) : (R j == L j) = false :=
      beq_eq_false_iff_ne.mpr (hs j).1.symm
    simp only [hhi₀, hhi₁, hlow₀, hlow₁, hn, Bool.or_false, Bool.false_eq_true, ite_false,
      hbit, hfixed, ite_true]
  · rw [square_index_restrict hg h, index_two (hG.regularOn hq)]
    change Degree.orientation (-(G.slope 0 * G.slope 1)) = _
    rw [square_index_sign (a := G.slope 0) (b := G.slope 1) (hs 0).2.1 (hs 1).2.1]
    have he (j : Fin 2) : decide (0 < G.slope j) = R j := by
      by_cases h : 0 < G.high j
      · have h' : 0 < G.slope j := (hs j).2.2.mpr h
        simp [R, h, h']
      · have h' : ¬0 < G.slope j := fun h' => h ((hs j).2.2.mp h')
        simp [R, h, h']
    rw [he,he]

#print axioms square_unique
#print axioms square_mixed_slot

end NashBounds.Cube
