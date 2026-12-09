module

public import NashBounds.ComparisonBranches
public import NashBounds.EquilibriumLayers
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! Certify the exact count on a face. Elimination covers all the
candidates, exact signs test best responses, and disjoint dyadic bins
prove that the candidates counted on the face are distinct. -/

namespace NashBounds.Comparison

open Elimination Finset Function
open scoped BigOperators

def words (xs : List A) : (n : Nat) → List (Fin n → A)
  | 0 => [Fin.elim0]
  | n+1 => xs.flatMap fun a => (words xs n).map (Fin.cons a)

private theorem mem_words (xs : List A) (h : ∀ a : A, a ∈ xs) (v : Fin n → A) :
    v ∈ words xs n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    exact List.mem_flatMap.mpr ⟨v 0,h _,List.mem_map.mpr
      ⟨Fin.tail v,ih _,Fin.cons_self_tail v⟩⟩

def targets : List Target := words (List.finRange 5) 3

private theorem targets_all (f : Target) : f ∈ targets :=
  mem_words _ (fun i => by simp) f

def nonneg (x : Quadratic d) : Bool := !(-x).positive

private theorem nonneg_iff (hd : 0 ≤ d) (x : Quadratic d) :
    nonneg x = true ↔ 0 ≤ x.eval := by
  simp [nonneg,← Bool.not_eq_true,Quadratic.positive_iff hd,not_lt]

def Candidate.onFace (G : Input) (s : Support) (z : Candidate) : Bool :=
  decide (0 ≤ z.discriminant ∧ z.support = s) &&
    (List.finRange 5).all fun i =>
      let x := z.point i
      let di := quadDelta G i z.point
      match s i with
      | none => inOpenUnit x && di.zeroTest
      | some false => x.zeroTest && nonneg (-di)
      | some true => (x-1).zeroTest && nonneg di

theorem Candidate.onFace_iff (G : Input) (s : Support) (z : Candidate) :
    z.onFace G s = true ↔
      0 ≤ z.discriminant ∧ z.support = s ∧ G.game.toRealGame.NashOn s z.profile := by
  unfold Candidate.onFace
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies]
  have h (hd : 0 ≤ z.discriminant) (i : Player) :
      (match s i with
        | none => inOpenUnit (z.point i) && (quadDelta G i z.point).zeroTest
        | some false => (z.point i).zeroTest && nonneg (-quadDelta G i z.point)
        | some true => (z.point i-1).zeroTest && nonneg (quadDelta G i z.point)) = true ↔
      (match s i with
        | none => 0 < z.profile i ∧ z.profile i < 1 ∧ G.game.toRealGame.delta i z.profile = 0
        | some false => z.profile i = 0 ∧ G.game.toRealGame.delta i z.profile ≤ 0
        | some true => z.profile i = 1 ∧ 0 ≤ G.game.toRealGame.delta i z.profile) := by
    have he : (quadDelta G i z.point).eval = G.game.toRealGame.delta i z.profile :=
      quadDelta_eval G hd i z.point
    cases s i with
    | none =>
      simp only [Bool.and_eq_true_iff,inOpenUnit_spec hd,Quadratic.zeroTest_iff hd,he,and_assoc]
      rfl
    | some a =>
      cases a
      · simp only [Bool.and_eq_true_iff,Quadratic.zeroTest_iff hd,nonneg_iff hd,
          Quadratic.eval_neg,neg_nonneg,he]
        rfl
      · simp only [Bool.and_eq_true_iff,Quadratic.zeroTest_iff hd,nonneg_iff hd,
          Quadratic.eval_sub,Quadratic.eval_one,sub_eq_zero,he]
        rfl
  exact ⟨fun ⟨⟨hd,hs⟩,ha⟩ => ⟨hd,hs,fun i => (h hd i).mp (ha i)⟩,
    fun ⟨hd,hs,hn⟩ => ⟨⟨hd,hs⟩,fun i => (h hd i).mpr (hn i)⟩⟩

def logEstimate : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, n => if n < 2 then 0 else 1 + logEstimate f (n/2)

def sqrtIter (n : Nat) : Nat → Nat → Nat
  | 0, guess => guess
  | f+1, guess =>
    let next := (guess + n/guess)/2
    if next < guess then sqrtIter n f next else guess

def sqrtEstimate (d : ℚ) : ℚ :=
  let n := d.num.natAbs * d.den * 2^256
  let root := if n < 2 then n else sqrtIter n 64 (2^(logEstimate 1024 n / 2 + 1))
  (root : ℚ) / ((d.den : ℚ)*2^128)

def binScale : ℚ := 2^40

def Candidate.key (z : Candidate) (i : Player) : ℤ :=
  Rat.floor (binScale*((z.point i).rat + (z.point i).rad*sqrtEstimate z.discriminant))

def binBoundary (k : ℤ) : ℚ := (k : ℚ)/binScale

def Candidate.binCheck (z : Candidate) : Bool :=
  (List.finRange 5).all fun i =>
    nonneg (z.point i - Quadratic.rational (binBoundary (z.key i))) &&
      (Quadratic.rational (binBoundary (z.key i+1)) - z.point i).positive

theorem Candidate.key_sound (z : Candidate) (hd : 0 ≤ z.discriminant)
    (h : z.binCheck = true) (i : Player) :
    z.key i = ⌊z.profile i * (binScale : ℝ)⌋ := by
  have hi := List.all_eq_true.mp h i (by simp)
  simp only [Bool.and_eq_true_iff,nonneg_iff hd,Quadratic.positive_iff hd,Quadratic.eval_sub,
    Quadratic.eval_rational,sub_nonneg,sub_pos] at hi
  have hs : 0 < (binScale : ℝ) := by norm_num [binScale]
  apply Eq.symm
  apply Int.floor_eq_iff.mpr
  change ((z.key i : ℤ) : ℝ) ≤ _ ∧ _ < ((z.key i : ℤ) : ℝ)+1
  have h₁ : ((z.key i : ℤ) : ℝ)/(binScale : ℝ) ≤ z.profile i := by
    simpa [binBoundary,Candidate.profile] using hi.1
  have h₂ : z.profile i < (((z.key i : ℤ) : ℝ)+1)/(binScale : ℝ) := by
    simpa [binBoundary,Candidate.profile] using hi.2
  exact ⟨(div_le_iff₀ hs).mp h₁,(lt_div_iff₀ hs).mp h₂⟩

def faceCandidates (G : Input) (s : Support) : Option (List Candidate) :=
  (targets.mapM (enumerateBranch G s)).map (fun lists => lists.flatten.filter (Candidate.onFace G s))

theorem faceCandidates_complete {G : Input} (hG : G.Factors) {s : Support} {zs : List Candidate}
    (h : faceCandidates G s = some zs) {p : Point} (hp : G.game.toRealGame.NashOn s p) :
    ∃ z ∈ zs, z.profile = p := by
  obtain ⟨f,hf,hp'⟩ := equilibrium_target hG hp
  obtain ⟨lists,hcalc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rs,hrs,he⟩ := list_mapM_complete hcalc f (targets_all f)
  obtain ⟨z,hz,hs,hd,heq⟩ := enumerateBranch_complete hp hf hp' he
  refine ⟨z,List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨rs,hrs,hz⟩,?_⟩,heq⟩
  exact (Candidate.onFace_iff G s z).mpr ⟨hd,hs,heq.symm ▸ hp⟩

theorem faceCandidates_sound {G : Input} {s : Support} {zs : List Candidate}
    (h : faceCandidates G s = some zs) {z : Candidate} (hz : z ∈ zs) :
    0 ≤ z.discriminant ∧ G.game.toRealGame.NashOn s z.profile := by
  obtain ⟨lists,_,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hd,_,hn⟩ := (Candidate.onFace_iff G s z).mp (List.mem_filter.mp hz).2
  exact ⟨hd,hn⟩

def certifiedCount (G : Input) (s : Support) : Option Nat :=
  match faceCandidates G s with
  | none => none
  | some zs =>
    if zs.all Candidate.binCheck = true ∧ (zs.map Candidate.key).Nodup then some zs.length else none

theorem certifiedCount_correct {G : Input} (hG : G.Factors) {s : Support} {c : Nat}
    (hv : certifiedCount G s = some c) :
    Nonempty (Fin c ≃ {p // G.game.toRealGame.NashOn s p}) := by
  unfold certifiedCount at hv
  split at hv
  · contradiction
  · rename_i zs hz
    split at hv
    swap
    · contradiction
    rename_i hc
    obtain rfl := Option.some.inj hv
    let f (i : Fin zs.length) : {p // G.game.toRealGame.NashOn s p} :=
      ⟨(zs.get i).profile,(faceCandidates_sound hz (List.get_mem zs i)).2⟩
    refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
    · intro i j he
      have hp : (zs.get i).profile = (zs.get j).profile := congrArg Subtype.val he
      let keyIndex : Fin zs.length ≃ Fin (zs.map Candidate.key).length :=
        finCongr (List.length_map Candidate.key).symm
      apply keyIndex.injective
      apply List.nodup_iff_injective_get.mp hc.2
      have hb (i : Fin zs.length) := List.all_eq_true.mp hc.1 _ (List.get_mem zs i)
      have hd (i : Fin zs.length) := (faceCandidates_sound hz (List.get_mem zs i)).1
      have hK : (zs.get i).key = (zs.get j).key := by
        funext k
        rw [Candidate.key_sound _ (hd i) (hb i), Candidate.key_sound _ (hd j) (hb j),hp]
      simpa [keyIndex, List.get_eq_getElem] using hK
    · intro p
      obtain ⟨z,hz',hp⟩ := faceCandidates_complete hG hz p.property
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz'
      refine ⟨i,Subtype.ext ?_⟩
      change (zs.get i).profile = p.val
      exact (congrArg Candidate.profile hi).trans hp

def countLayers (G : Input) (k : Nat) : Nat :=
  ∑ s : Face.DimensionalFace 5 k, (certifiedCount G s.val).getD 0

theorem countLayers_correct {G : Input} (hG : G.Factors) (h : ∀ s, certifiedCount G s ≠ none)
    (k : Nat) : Nat.card {p // G.game.toRealGame.NashEquilibrium p ∧
      (RealGame.support p).free.card = k} = countLayers G k := by
  classical
  let E (s : Face.DimensionalFace 5 k) := {p // G.game.toRealGame.NashOn s.val p}
  have hv (s : Face.DimensionalFace 5 k) :
      certifiedCount G s.val = some ((certifiedCount G s.val).getD 0) := by
    cases hs : certifiedCount G s.val
    · exact (h _ hs).elim
    · rfl
  let e (s : Face.DimensionalFace 5 k) :=
    (certifiedCount_correct hG (hv s)).some
  let (s : Face.DimensionalFace 5 k) : Fintype (E s) :=
    Fintype.ofEquiv _ (e s)
  let equiv : {p // G.game.toRealGame.NashEquilibrium p ∧
      (RealGame.support p).free.card = k} ≃ Σ s : Face.DimensionalFace 5 k, E s := {
    toFun := fun p => ⟨⟨RealGame.support p.val,p.property.2⟩,⟨p.val,p.property.1.on_support⟩⟩
    invFun := fun q => ⟨q.2.val,⟨⟨q.1.val,q.2.property⟩,
      q.2.property.support_eq.symm ▸ q.1.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨s,p⟩
      have hs := p.property.support_eq
      have he : (⟨RealGame.support p.val,hs.symm ▸ s.property⟩ : Face.DimensionalFace 5 k) = s :=
        Subtype.ext hs
      apply Sigma.ext he
      apply (Subtype.heq_iff_coe_eq (fun x => by
        change G.game.toRealGame.NashOn (RealGame.support p.val) x ↔
          G.game.toRealGame.NashOn s.val x
        rw [hs])).mpr
      rfl }
  rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply sum_congr rfl
  intro s _
  exact (Fintype.card_congr (e s)).symm.trans (Fintype.card_fin _)

end NashBounds.Comparison
