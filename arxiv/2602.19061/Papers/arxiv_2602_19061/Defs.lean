module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "Gain Bounds for Diagonal
   Superelliptic Equations under the Strong ABC Conjecture", arXiv:2602.19061,
   https://arxiv.org/abs/2602.19061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2602.19061/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.AbcConjecture

/-!
# Core Definitions for Diagonal Superelliptic Gain Bounds

This module defines the fundamental objects and predicates for Karsten Müller's *Gain Bounds for
Diagonal Superelliptic Equations under the Strong ABC Conjecture* (`arXiv:2602.19061v1`), reusing
`UniqueFactorizationMonoid.radical` on `ℕ` and `TauCeti.AbcConjecture`.

## Main declarations

* `termProduct`: parameter product `x * y * A * B * k`.
* `abcTripleQuality`: logarithmic ABC quality `ln c / ln(\mathrm{rad}(a * b * c))`.
* `ExplicitAbcBoundAt`, `ExplicitAbcConjectureWithExponent`, `StrongAbcBound`,
  `EffectiveStrongAbcConjecture`, `UnitCoeffStrongAbcBound`: explicit quality bounds for coprime
  positive triples and unit-coefficient diagonal superelliptic solutions.
* `DiagSuperellipticSol`: canonical structure for non-trivial coprime solutions
  `(n, x, y, A, B, k)` to `B * y ^ n = A * x ^ n + k` (`n ≥ 2`, `x, y ≥ 2`, `A, B, k ≥ 1`,
  `gcd(gcd(A * x, B * y), k) = 1`).
* `IsPosSuperellipticSol`, `IsCoprimeSuperellipticSol`, `IsDiagSuperellipticSol`,
  `IsDiagSuperellipticSolInt`: solution predicates on `ℕ` and `ℤ`.
* `approxGain`, `powerGain`, `superellipticQuality`, `structuralApproxGainMin`: adapted
  approximation gain `G_a`, power gain `G_p`, ABC-like quality `q`, and structural lower bound
  `G_{a,min}`.

## Source correspondence

* `Power_bound_superelliptic.tex`, Section 1 (lines 32–76, Definitions 1–6) and Section 2
  (lines 82–87).
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2602_19061

/-- The product `x * y * A * B * k` of the parameters of `B * y ^ n = A * x ^ n + k`. -/
def termProduct (x y A B k : ℕ) : ℕ := x * y * A * B * k

/-- Definitional unfolding of `termProduct`. -/
theorem termProduct_def (x y A B k : ℕ) : termProduct x y A B k = x * y * A * B * k := by
  delta termProduct; rfl

/-- The ABC quality `ln c / ln(\mathrm{rad}(a * b * c))` of a natural number triple `(a, b, c)`. -/
noncomputable def abcTripleQuality (a b c : ℕ) : ℝ :=
  Real.log (c : ℝ) / Real.log ((radical (a * b * c) : ℕ) : ℝ)

/-- Definitional unfolding of `abcTripleQuality`. -/
theorem abcTripleQuality_def (a b c : ℕ) :
    abcTripleQuality a b c = Real.log (c : ℝ) / Real.log ((radical (a * b * c) : ℕ) : ℝ) := by
  delta abcTripleQuality; rfl

/-- The parameterized Strong ABC bound: every coprime positive triple `a + b = c` satisfies
`abcTripleQuality a b c < qMax`. -/
def StrongAbcBound (qMax : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → abcTripleQuality a b c < qMax

/-- Definitional unfolding of `StrongAbcBound`. -/
theorem strongAbcBound_def (qMax : ℝ) : StrongAbcBound qMax =
    (∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → abcTripleQuality a b c < qMax) := by
  delta StrongAbcBound; rfl

/-- Logical unfolding of `StrongAbcBound`. -/
@[simp, grind =]
theorem strongAbcBound_iff (qMax : ℝ) : StrongAbcBound qMax ↔
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → abcTripleQuality a b c < qMax := by
  rw [strongAbcBound_def]

/-- Explicit constant-1 ABC inequality `c < \mathrm{rad}(a * b * c) ^ qMax` at a triple
`(a, b, c)`. -/
def ExplicitAbcBoundAt (qMax : ℝ) (a b c : ℕ) : Prop :=
  (c : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) ^ qMax

/-- Logical unfolding of `ExplicitAbcBoundAt`. -/
@[simp, grind =]
theorem explicitAbcBoundAt_iff (qMax : ℝ) (a b c : ℕ) :
    ExplicitAbcBoundAt qMax a b c ↔ (c : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) ^ qMax := by
  delta ExplicitAbcBoundAt; rfl

/-- Explicit constant-1 ABC conjecture with exponent `qMax`: every coprime positive triple
`a + b = c` satisfies `c < \mathrm{rad}(a * b * c) ^ qMax`. -/
def ExplicitAbcConjectureWithExponent (qMax : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → ExplicitAbcBoundAt qMax a b c

/-- Logical unfolding of `ExplicitAbcConjectureWithExponent`. -/
@[simp, grind =]
theorem explicitAbcConjectureWithExponent_iff (qMax : ℝ) :
    ExplicitAbcConjectureWithExponent qMax ↔
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) ^ qMax := by
  delta ExplicitAbcConjectureWithExponent ExplicitAbcBoundAt; rfl

/-- The effective Strong ABC Conjecture (`K = 1`, `ε = 1`), formulated as
`ExplicitAbcConjectureWithExponent 2`. -/
abbrev EffectiveStrongAbcConjecture : Prop := ExplicitAbcConjectureWithExponent 2

/-- A positive integer solution `(x, y, A, B, k)` to `B * y ^ n = A * x ^ n + k` with `n ≥ 1`,
`x ≥ 1`, `y ≥ 2`, and `A, B, k ≥ 1`. -/
def IsPosSuperellipticSol (n x y A B k : ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧ B * y ^ n = A * x ^ n + k

/-- Definitional unfolding of `IsPosSuperellipticSol`. -/
theorem isPosSuperellipticSol_def (n x y A B k : ℕ) : IsPosSuperellipticSol n x y A B k =
    (1 ≤ n ∧ 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧ B * y ^ n = A * x ^ n + k) := by
  delta IsPosSuperellipticSol; rfl

/-- Logical unfolding of `IsPosSuperellipticSol`. -/
@[simp, grind =]
theorem isPosSuperellipticSol_iff (n x y A B k : ℕ) :
    IsPosSuperellipticSol n x y A B k ↔
      1 ≤ n ∧ 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧ B * y ^ n = A * x ^ n + k := by
  rw [isPosSuperellipticSol_def]

/-- A coprime positive integer solution `(x, y, A, B, k)` to `B * y ^ n = A * x ^ n + k` with
`n ≥ 2`, `x ≥ 1`, `y ≥ 2`, `A, B, k ≥ 1`, and `gcd(gcd(A * x, B * y), k) = 1`. -/
def IsCoprimeSuperellipticSol (n x y A B k : ℕ) : Prop :=
  2 ≤ n ∧ 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧
    B * y ^ n = A * x ^ n + k ∧ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1

/-- Definitional unfolding of `IsCoprimeSuperellipticSol`. -/
theorem isCoprimeSuperellipticSol_def (n x y A B k : ℕ) :
    IsCoprimeSuperellipticSol n x y A B k = (2 ≤ n ∧ 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧
      B * y ^ n = A * x ^ n + k ∧ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1) := by
  delta IsCoprimeSuperellipticSol; rfl

/-- Logical unfolding of `IsCoprimeSuperellipticSol`. -/
@[simp, grind =]
theorem isCoprimeSuperellipticSol_iff (n x y A B k : ℕ) :
    IsCoprimeSuperellipticSol n x y A B k ↔ 2 ≤ n ∧ 1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧
      B * y ^ n = A * x ^ n + k ∧ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1 := by
  rw [isCoprimeSuperellipticSol_def]

/-- A non-trivial diagonal superelliptic solution `(x, y, A, B, k)` to `B * y ^ n = A * x ^ n + k`,
satisfying `n ≥ 2`, `x ≥ 2`, `y ≥ 2`, `A, B, k ≥ 1`, and `gcd(gcd(A * x, B * y), k) = 1`. -/
def IsDiagSuperellipticSol (n x y A B k : ℕ) : Prop :=
  2 ≤ n ∧ 2 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧
    B * y ^ n = A * x ^ n + k ∧ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1

/-- Definitional unfolding of `IsDiagSuperellipticSol`. -/
theorem isDiagSuperellipticSol_def (n x y A B k : ℕ) :
    IsDiagSuperellipticSol n x y A B k = (2 ≤ n ∧ 2 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧
      B * y ^ n = A * x ^ n + k ∧ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1) := by
  delta IsDiagSuperellipticSol; rfl

/-- Logical unfolding of `IsDiagSuperellipticSol`. -/
@[simp, grind =]
theorem isDiagSuperellipticSol_iff (n x y A B k : ℕ) :
    IsDiagSuperellipticSol n x y A B k ↔ 2 ≤ n ∧ 2 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧
      B * y ^ n = A * x ^ n + k ∧ Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1 := by
  rw [isDiagSuperellipticSol_def]

/-- Integer-typed formulation of Definition 3 (`B * y ^ n = A * x ^ n + k` for `(x, y, A, B, k) : ℤ`
with `n ≥ 2`, `x, y ≥ 2`, `A, B, k ≥ 1`, and `gcd(gcd(A * x, B * y), k) = 1`). -/
def IsDiagSuperellipticSolInt (n : ℕ) (x y A B k : ℤ) : Prop :=
  2 ≤ n ∧ 2 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧
    B * y ^ n = A * x ^ n + k ∧ Int.gcd (Int.gcd (A * x) (B * y)) k = 1

/-- Logical unfolding of `IsDiagSuperellipticSolInt`. -/
@[simp, grind =]
theorem isDiagSuperellipticSolInt_iff (n : ℕ) (x y A B k : ℤ) :
    IsDiagSuperellipticSolInt n x y A B k ↔ 2 ≤ n ∧ 2 ≤ x ∧ 2 ≤ y ∧ 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ k ∧
      B * y ^ n = A * x ^ n + k ∧ Int.gcd (Int.gcd (A * x) (B * y)) k = 1 := by
  delta IsDiagSuperellipticSolInt; rfl

/-- Canonical carrier structure for a non-trivial coprime solution `(n, x, y, A, B, k)` to the
generalized diagonal superelliptic equation `B * y ^ n = A * x ^ n + k` (Definition 3). -/
@[ext]
structure DiagSuperellipticSol where
  /-- Exponent `n ≥ 2`. -/
  n : ℕ
  /-- Base `x ≥ 2` on the right-hand side. -/
  x : ℕ
  /-- Base `y ≥ 2` on the left-hand side. -/
  y : ℕ
  /-- Coefficient `A ≥ 1`. -/
  A : ℕ
  /-- Coefficient `B ≥ 1`. -/
  B : ℕ
  /-- Additive offset `k ≥ 1`. -/
  k : ℕ
  /-- Condition `n ≥ 2`. -/
  two_le_n : 2 ≤ n
  /-- Non-triviality condition `x ≥ 2`. -/
  two_le_x : 2 ≤ x
  /-- Non-triviality condition `y ≥ 2`. -/
  two_le_y : 2 ≤ y
  /-- Positivity condition `A ≥ 1`. -/
  one_le_A : 1 ≤ A
  /-- Positivity condition `B ≥ 1`. -/
  one_le_B : 1 ≤ B
  /-- Positivity condition `k ≥ 1`. -/
  one_le_k : 1 ≤ k
  /-- Diophantine equation `B * y ^ n = A * x ^ n + k`. -/
  eq : B * y ^ n = A * x ^ n + k
  /-- Coprimality condition `gcd(gcd(A * x, B * y), k) = 1`. -/
  coprime : Nat.gcd (Nat.gcd (A * x) (B * y)) k = 1

/-- Predicate view of `DiagSuperellipticSol`. -/
theorem DiagSuperellipticSol.isDiagSuperellipticSol (s : DiagSuperellipticSol) :
    IsDiagSuperellipticSol s.n s.x s.y s.A s.B s.k :=
  ⟨s.two_le_n, s.two_le_x, s.two_le_y, s.one_le_A, s.one_le_B, s.one_le_k, s.eq, s.coprime⟩

/-- Construct a `DiagSuperellipticSol` from `IsDiagSuperellipticSol`. -/
def DiagSuperellipticSol.ofPred {n x y A B k : ℕ} (h : IsDiagSuperellipticSol n x y A B k) :
    DiagSuperellipticSol :=
  { n := n
    x := x
    y := y
    A := A
    B := B
    k := k
    two_le_n := h.1
    two_le_x := h.2.1
    two_le_y := h.2.2.1
    one_le_A := h.2.2.2.1
    one_le_B := h.2.2.2.2.1
    one_le_k := h.2.2.2.2.2.1
    eq := h.2.2.2.2.2.2.1
    coprime := h.2.2.2.2.2.2.2 }

/-- The adapted approximation gain `G_a = ln(max(A * x ^ n, B * y ^ n)) / ln(x * y * A * B * k)`. -/
noncomputable def approxGain (n x y A B k : ℕ) : ℝ :=
  Real.log ((max (A * x ^ n) (B * y ^ n) : ℕ) : ℝ) / Real.log ((termProduct x y A B k : ℕ) : ℝ)

/-- Definitional unfolding of `approxGain`. -/
theorem approxGain_def (n x y A B k : ℕ) : approxGain n x y A B k =
    Real.log ((max (A * x ^ n) (B * y ^ n) : ℕ) : ℝ) /
      Real.log ((termProduct x y A B k : ℕ) : ℝ) := by
  delta approxGain; rfl

/-- The adapted power gain `G_p = ln(x * y * A * B * k) / ln(\mathrm{rad}(x * y * A * B * k))`. -/
noncomputable def powerGain (x y A B k : ℕ) : ℝ :=
  Real.log ((termProduct x y A B k : ℕ) : ℝ) /
    Real.log ((radical (termProduct x y A B k) : ℕ) : ℝ)

/-- Definitional unfolding of `powerGain`. -/
theorem powerGain_def (x y A B k : ℕ) : powerGain x y A B k =
    Real.log ((termProduct x y A B k : ℕ) : ℝ) /
      Real.log ((radical (termProduct x y A B k) : ℕ) : ℝ) := by
  delta powerGain; rfl

/-- The ABC-like quality `q = ln(max(A * x ^ n, B * y ^ n)) / ln(\mathrm{rad}(x * y * A * B * k))`.
-/
noncomputable def superellipticQuality (n x y A B k : ℕ) : ℝ :=
  Real.log ((max (A * x ^ n) (B * y ^ n) : ℕ) : ℝ) /
    Real.log ((radical (termProduct x y A B k) : ℕ) : ℝ)

/-- Definitional unfolding of `superellipticQuality`. -/
theorem superellipticQuality_def (n x y A B k : ℕ) : superellipticQuality n x y A B k =
    Real.log ((max (A * x ^ n) (B * y ^ n) : ℕ) : ℝ) /
      Real.log ((radical (termProduct x y A B k) : ℕ) : ℝ) := by
  delta superellipticQuality; rfl

/-- The structural lower bound `G_{a,min}` on `G_a`:
`1 / ((n + 2) / n + ((n - 1) * ln(A * B)) / (n * (n * ln y + ln B)))`. -/
noncomputable def structuralApproxGainMin (n y A B : ℕ) : ℝ :=
  1 / (((n : ℝ) + 2) / (n : ℝ) + ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
    ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ))))

/-- Definitional unfolding of `structuralApproxGainMin`. -/
theorem structuralApproxGainMin_def (n y A B : ℕ) :
    structuralApproxGainMin n y A B = 1 / (((n : ℝ) + 2) / (n : ℝ) +
      ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
        ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))) := by
  delta structuralApproxGainMin; rfl

/-- Unit-coefficient Strong ABC bound (`A = B = 1`), asserting `q < qMax` for all non-trivial
coprime diagonal superelliptic solutions `y ^ n = x ^ n + k` (`x, y ≥ 2`). Unlike the global bound
`StrongAbcBound (3 / 2)` (which is refuted by Reyssat's triple with `A = 109`),
`UnitCoeffStrongAbcBound (3 / 2)` remains an unrefuted hypothesis on unit-coefficient equations. -/
def UnitCoeffStrongAbcBound (qMax : ℝ) : Prop :=
  ∀ n x y k : ℕ, IsDiagSuperellipticSol n x y 1 1 k → superellipticQuality n x y 1 1 k < qMax

/-- Definitional unfolding of `UnitCoeffStrongAbcBound`. -/
theorem unitCoeffStrongAbcBound_def (qMax : ℝ) : UnitCoeffStrongAbcBound qMax =
    (∀ n x y k : ℕ, IsDiagSuperellipticSol n x y 1 1 k →
      superellipticQuality n x y 1 1 k < qMax) := by
  delta UnitCoeffStrongAbcBound; rfl

/-- Logical unfolding of `UnitCoeffStrongAbcBound`. -/
@[simp, grind =]
theorem unitCoeffStrongAbcBound_iff (qMax : ℝ) : UnitCoeffStrongAbcBound qMax ↔
    ∀ n x y k : ℕ, IsDiagSuperellipticSol n x y 1 1 k →
      superellipticQuality n x y 1 1 k < qMax := by
  rw [unitCoeffStrongAbcBound_def]

end Papers.arxiv_2602_19061

end
