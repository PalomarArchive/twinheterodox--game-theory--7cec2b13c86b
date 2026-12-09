module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! # Bounds on Nash equilibria in binary games

The statements are Theorems 1–3 of Hexagon 2612.00235v1. A game is specified
by real payoff differences for the two actions at each opponents' profile.
The zeros of each reduced payoff map are tested on the entire closed face
in the definition of full regularity. Regular equilibria on a given face
lie in its relative interior and satisfy strict inequalities at its fixed
coordinates. The certificate data and the proofs are kept in the solution.
-/

namespace NashBounds

open Finset Set
open scoped BigOperators

abbrev Profile (n : Nat) := Fin n → ℝ

abbrev Opponent {n : Nat} (i : Fin n) := {j : Fin n // j ≠ i}

abbrev RealGame (n : Nat) := (i : Fin n) → (Opponent i → Bool) → ℝ

abbrev Face (n : Nat) := Fin n → Option Bool

def action [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

inductive Poly (R : Type) : Nat → Type
  | constant : R → Poly R 0
  | branch {n : Nat} : Poly R n → Poly R n → Poly R (n+1)
  deriving Repr

def Poly.tabulate (f : (Fin n → Bool) → R) : Poly R n :=
  match n with
  | 0 => .constant (f (Fin.elim0))
  | k+1 => .branch (Poly.tabulate fun (v : Fin k → Bool) => f (Fin.cons false v))
      (Poly.tabulate fun (v : Fin k → Bool) => f (Fin.cons true v))

namespace Poly

-- The two evaluations share a generated pattern matcher.
def evaluate [Add R] [Mul R] : Poly R n → (Fin n → R) → R
  | .constant a, _ => a
  | .branch p q, x => p.evaluate (Fin.tail x) + x 0 * q.evaluate (Fin.tail x)

def interpolate [Add R] [Sub R] [Mul R] : Poly R n → (Fin n → R) → R
  | .constant a, _ => a
  | .branch p q, x =>
    let l := p.interpolate (Fin.tail x)
    l + x 0 * (q.interpolate (Fin.tail x) - l)

end Poly

namespace RealGame

noncomputable def delta (g : RealGame n) (i : Fin n) (p : Profile n) : ℝ :=
  (Poly.tabulate fun v => g i (fun j => v j.val)).interpolate p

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

end RealGame

namespace Face

abbrev Mixer (s : Face n) := {i : Fin n // s i = none}
abbrev FreeProfile (s : Face n) := Mixer s → ℝ

noncomputable def lift (s : Face n) (x : FreeProfile s) : Profile n := fun i =>
  if h : s i = none then x ⟨i,h⟩ else (s i).elim 0 action

noncomputable def reduced (s : Face n) (g : RealGame n) (x : FreeProfile s) : FreeProfile s :=
  fun i => g.delta i.val (s.lift x)

def cube (s : Face n) : Set s.FreeProfile := Icc 0 1

def free (s : Face n) : Finset (Fin n) :=
  univ.filter fun i => s i = none

def full (n : Nat) : Face n := fun _ => none

def facet (i : Fin n) (a : Bool) : Face n :=
  fun j => if j = i then some a else none

end Face

namespace RealGame

def FullyRegular (g : RealGame n) : Prop :=
  ∀ s : Face n, ∀ x ∈ s.cube, s.reduced g x = 0 →
    Function.Injective (fderiv ℝ (s.reduced g) x) ∧
      (∀ i, s i ≠ none → g.delta i (s.lift x) ≠ 0)

noncomputable def support (p : Profile n) : Face n :=
  fun i => if p i = 0 then some false else if p i = 1 then some true else none

def higherBound (n : Nat) : Nat :=
  ∑ k ∈ range (n-3), 2^(n-(k+4)) * n.choose (k+4) * numDerangements (k+4)

def oddFloor (x : ℚ) : ℤ := ⌊x⌋ - (⌊x⌋+1)%2

end RealGame

namespace GeneralBound

def line (k : Nat) (x : ℚ) : ℚ :=
  (k.choose 3 : ℚ) + (x - k) * (k.choose 2 : ℚ)

def faceCount (m : Nat) : Nat := 2^(m-3) * m.choose 3

def boundaryBound (m : Nat) : ℚ :=
  (((2*m+1 : ℕ) : ℚ) * faceCount m - (2^(m-1) : ℚ) * line (m/2) ((m : ℚ)/2)) /
    ((m : ℚ)-2)

end GeneralBound

def equilibriumCounts (m : Nat) : Set ℕ :=
  {k | ∃ g : RealGame m, g.FullyRegular ∧ Nat.card {p // g.NashEquilibrium p} = k}

noncomputable def maxEquilibria (m : Nat) : ℕ := sSup (equilibriumCounts m)

namespace Palomar

/-- The number of Nash equilibria with exactly `k` mixing players in a fully regular game. -/
noncomputable def layerCount (g : RealGame n) (k : Nat) : Nat :=
  Nat.card {p : Profile n // g.NashEquilibrium p ∧ (RealGame.support p).free.card = k}

/-- Theorem 1. The maximum for five players lies between 191 and 275, and the lower bound persists on an open set. -/
theorem theorem_one :
    191 ≤ maxEquilibria 5 ∧ maxEquilibria 5 ≤ 275 ∧
      IsGreatest (equilibriumCounts 5) (maxEquilibria 5) ∧
      ∃ U : Set (RealGame 5), IsOpen U ∧ U.Nonempty ∧
        ∀ g ∈ U, ∃ p : Fin 191 → Profile 5, Function.Injective p ∧
          ∀ i, g.RegularEquilibrium (p i) := by
  sorry

/-- Theorem 2. The bound for at most three mixing players and the odd-rounded general bound. -/
theorem theorem_two (m : Nat) (hm : 5 ≤ m) :
    (∀ (g : RealGame m) (_ : g.FullyRegular),
      (layerCount g 0 : ℚ) + layerCount g 2 +
        layerCount g 3 ≤ GeneralBound.boundaryBound m) ∧
      (maxEquilibria m : ℤ) ≤ RealGame.oddFloor (GeneralBound.boundaryBound m + RealGame.higherBound m) ∧
      IsGreatest (equilibriumCounts m) (maxEquilibria m) := by
  sorry

/-- Theorem 3. The interior and the three specified facets attain their maxima on the same open set. -/
theorem theorem_three (m : Nat) (hm : 3 ≤ m) :
    ∃ (i j : Fin m) (a : Bool), i ≠ j ∧
      ∃ U : Set (RealGame m), IsOpen U ∧ U.Nonempty ∧
        ∀ g ∈ U, {p | g.RegularOn (Face.full m) p}.encard = numDerangements m ∧
          (∀ b : Bool, {p | g.RegularOn (Face.facet i b) p}.encard = numDerangements (m-1)) ∧
          {p | g.RegularOn (Face.facet j a) p}.encard = numDerangements (m-1) := by
  sorry

end Palomar

end NashBounds
