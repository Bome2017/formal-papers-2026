module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wadim Zudilin, "A supercongruence fantasy on
   Fibonacci and Lucas (after Guillera)", arXiv:2602.06679 (v1),
   https://arxiv.org/abs/2602.06679v1. Original paper copyright (c) 2026 Wadim Zudilin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2602_06679.Defs

/-!
# Fibonacci, Lucas, and Apéry--Pell Supercongruence Conjectures and Reductions

Formalizes all twelve open Ramanujan--Guillera--Zudilin supercongruence families for the
truncated sums $S_1(N), \dots, S_6(N)$ from `Papers.arxiv_2602_06679.Defs`, together with
unconditional $M$-integrality (`isModIntegral_zudilinS1`..`isModIntegral_zudilinS6`), $s = 1$
specializations, and upper-half $p$-adic vanishing theorems (`zudilinS1_prime_modEq_half`..
`zudilinS4_prime_modEq_half_pow_four`, `ZudilinS3PrimePowAt.toHalf_one`,
`ZudilinS4PrimePowAt.toHalf_one`) from Wadim Zudilin, *A supercongruence fantasy on Fibonacci and
Lucas (after Guillera)*, `arXiv:2602.06679v1` (`\label{eq5}`--`\label{eq11}`).
-/

public section

namespace Papers.arxiv_2602_06679

/-! ### 1. All twelve conjectural supercongruence families -/

/-- Prime-level supercongruence $S_1(p) \equiv 10 \left(\frac{-5}{p}\right) p \pmod{p^3}$. -/
def GuilleraFibLucasS1PrimeAt (p : ℕ) [Fact p.Prime] : Prop :=
  Rat.QModEq (p ^ 3) (zudilinS1 p) (10 * ((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ))

theorem guilleraFibLucasS1PrimeAt_def (p : ℕ) [Fact p.Prime] :
    GuilleraFibLucasS1PrimeAt p = Rat.QModEq (p ^ 3) (zudilinS1 p)
      (10 * ((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ)) := by rfl
@[simp, grind =] theorem guilleraFibLucasS1PrimeAt_iff {p : ℕ} [Fact p.Prime] :
    GuilleraFibLucasS1PrimeAt p ↔ Rat.QModEq (p ^ 3) (zudilinS1 p)
      (10 * ((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ)) := by exact Iff.rfl

/-- Guillera's open prime-level supercongruence conjecture for $S_1(p)$ ($p > 2$ prime). -/
def GuilleraFibLucasS1PrimeConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → GuilleraFibLucasS1PrimeAt p

theorem guilleraFibLucasS1PrimeConjecture_def : GuilleraFibLucasS1PrimeConjecture =
    (∀ (p : ℕ) [Fact p.Prime], 2 < p → GuilleraFibLucasS1PrimeAt p) := by rfl
@[simp, grind =] theorem guilleraFibLucasS1PrimeConjecture_iff :
    GuilleraFibLucasS1PrimeConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], 2 < p → GuilleraFibLucasS1PrimeAt p := by exact Iff.rfl

/-- Prime-level supercongruence $S_2(p) \equiv 2 \left(\frac{-1}{p}\right) p \pmod{p^3}$. -/
def GuilleraFibLucasS2PrimeAt (p : ℕ) [Fact p.Prime] : Prop :=
  Rat.QModEq (p ^ 3) (zudilinS2 p) (2 * ((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ))

theorem guilleraFibLucasS2PrimeAt_def (p : ℕ) [Fact p.Prime] :
    GuilleraFibLucasS2PrimeAt p = Rat.QModEq (p ^ 3) (zudilinS2 p)
      (2 * ((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ)) := by rfl
@[simp, grind =] theorem guilleraFibLucasS2PrimeAt_iff {p : ℕ} [Fact p.Prime] :
    GuilleraFibLucasS2PrimeAt p ↔ Rat.QModEq (p ^ 3) (zudilinS2 p)
      (2 * ((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ)) := by exact Iff.rfl

/-- Guillera's open prime-level supercongruence conjecture for $S_2(p)$ ($p > 2$ prime). -/
def GuilleraFibLucasS2PrimeConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → GuilleraFibLucasS2PrimeAt p

theorem guilleraFibLucasS2PrimeConjecture_def : GuilleraFibLucasS2PrimeConjecture =
    (∀ (p : ℕ) [Fact p.Prime], 2 < p → GuilleraFibLucasS2PrimeAt p) := by rfl
@[simp, grind =] theorem guilleraFibLucasS2PrimeConjecture_iff :
    GuilleraFibLucasS2PrimeConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], 2 < p → GuilleraFibLucasS2PrimeAt p := by exact Iff.rfl

/-- Prime-power supercongruence
$S_1(p^s) \equiv \left(\frac{-5}{p}\right) p S_1(p^{s-1}) \pmod{p^{3s}}$ at $(p, s)$. -/
def ZudilinS1PrimePowAt (p : ℕ) [Fact p.Prime] (s : ℕ) : Prop :=
  Rat.QModEq (p ^ (3 * s)) (zudilinS1 (p ^ s))
    (((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ) * zudilinS1 (p ^ (s - 1)))

theorem zudilinS1PrimePowAt_def (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ZudilinS1PrimePowAt p s = Rat.QModEq (p ^ (3 * s)) (zudilinS1 (p ^ s))
      (((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ) * zudilinS1 (p ^ (s - 1))) := by rfl
@[simp, grind =] theorem zudilinS1PrimePowAt_iff {p : ℕ} [Fact p.Prime] {s : ℕ} :
    ZudilinS1PrimePowAt p s ↔ Rat.QModEq (p ^ (3 * s)) (zudilinS1 (p ^ s))
      (((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ) * zudilinS1 (p ^ (s - 1))) := by exact Iff.rfl

/-- Zudilin's open prime-power supercongruence conjecture for $S_1(p^s)$ ($p > 2$, $s \ge 1$). -/
def ZudilinS1PrimePowConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS1PrimePowAt p s

theorem zudilinS1PrimePowConjecture_def : ZudilinS1PrimePowConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS1PrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS1PrimePowConjecture_iff : ZudilinS1PrimePowConjecture ↔
    ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS1PrimePowAt p s := by exact Iff.rfl

/-- Prime-power supercongruence
$S_2(p^s) \equiv \left(\frac{-1}{p}\right) p S_2(p^{s-1}) \pmod{p^{3s}}$ at $(p, s)$. -/
def ZudilinS2PrimePowAt (p : ℕ) [Fact p.Prime] (s : ℕ) : Prop :=
  Rat.QModEq (p ^ (3 * s)) (zudilinS2 (p ^ s))
    (((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ) * zudilinS2 (p ^ (s - 1)))

theorem zudilinS2PrimePowAt_def (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ZudilinS2PrimePowAt p s = Rat.QModEq (p ^ (3 * s)) (zudilinS2 (p ^ s))
      (((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ) * zudilinS2 (p ^ (s - 1))) := by rfl
@[simp, grind =] theorem zudilinS2PrimePowAt_iff {p : ℕ} [Fact p.Prime] {s : ℕ} :
    ZudilinS2PrimePowAt p s ↔ Rat.QModEq (p ^ (3 * s)) (zudilinS2 (p ^ s))
      (((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ) * zudilinS2 (p ^ (s - 1))) := by exact Iff.rfl

/-- Zudilin's open prime-power supercongruence conjecture for $S_2(p^s)$ ($p > 2$, $s \ge 1$). -/
def ZudilinS2PrimePowConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS2PrimePowAt p s

theorem zudilinS2PrimePowConjecture_def : ZudilinS2PrimePowConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS2PrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS2PrimePowConjecture_iff : ZudilinS2PrimePowConjecture ↔
    ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS2PrimePowAt p s := by exact Iff.rfl

/-- Half-truncation supercongruence
$S_1((p^s+1)/2) \equiv \left(\frac{-5}{p}\right) p S_1((p^{s-1}+1)/2) \pmod{p^{3s}}$ at $(p, s)$. -/
def ZudilinS1HalfPrimePowAt (p : ℕ) [Fact p.Prime] (s : ℕ) : Prop :=
  Rat.QModEq (p ^ (3 * s)) (zudilinS1 ((p ^ s + 1) / 2))
    (((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ) * zudilinS1 ((p ^ (s - 1) + 1) / 2))

theorem zudilinS1HalfPrimePowAt_def (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ZudilinS1HalfPrimePowAt p s = Rat.QModEq (p ^ (3 * s)) (zudilinS1 ((p ^ s + 1) / 2))
      (((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ) * zudilinS1 ((p ^ (s - 1) + 1) / 2)) := by rfl
@[simp, grind =] theorem zudilinS1HalfPrimePowAt_iff {p : ℕ} [Fact p.Prime] {s : ℕ} :
    ZudilinS1HalfPrimePowAt p s ↔ Rat.QModEq (p ^ (3 * s)) (zudilinS1 ((p ^ s + 1) / 2))
      (((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ) * zudilinS1 ((p ^ (s - 1) + 1) / 2)) := by
  exact Iff.rfl

/-- Zudilin's open half-truncation conjecture for $S_1((p^s+1)/2)$ ($p > 2$, $s \ge 1$). -/
def ZudilinS1HalfPrimePowConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS1HalfPrimePowAt p s

theorem zudilinS1HalfPrimePowConjecture_def : ZudilinS1HalfPrimePowConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS1HalfPrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS1HalfPrimePowConjecture_iff :
    ZudilinS1HalfPrimePowConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS1HalfPrimePowAt p s := by
  exact Iff.rfl

/-- Half-truncation supercongruence
$S_2((p^s+1)/2) \equiv \left(\frac{-1}{p}\right) p S_2((p^{s-1}+1)/2) \pmod{p^{3s}}$ at $(p, s)$. -/
def ZudilinS2HalfPrimePowAt (p : ℕ) [Fact p.Prime] (s : ℕ) : Prop :=
  Rat.QModEq (p ^ (3 * s)) (zudilinS2 ((p ^ s + 1) / 2))
    (((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ) * zudilinS2 ((p ^ (s - 1) + 1) / 2))

theorem zudilinS2HalfPrimePowAt_def (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ZudilinS2HalfPrimePowAt p s = Rat.QModEq (p ^ (3 * s)) (zudilinS2 ((p ^ s + 1) / 2))
      (((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ) * zudilinS2 ((p ^ (s - 1) + 1) / 2)) := by rfl
@[simp, grind =] theorem zudilinS2HalfPrimePowAt_iff {p : ℕ} [Fact p.Prime] {s : ℕ} :
    ZudilinS2HalfPrimePowAt p s ↔ Rat.QModEq (p ^ (3 * s)) (zudilinS2 ((p ^ s + 1) / 2))
      (((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ) * zudilinS2 ((p ^ (s - 1) + 1) / 2)) := by
  exact Iff.rfl

/-- Zudilin's open half-truncation conjecture for $S_2((p^s+1)/2)$ ($p > 2$, $s \ge 1$). -/
def ZudilinS2HalfPrimePowConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS2HalfPrimePowAt p s

theorem zudilinS2HalfPrimePowConjecture_def : ZudilinS2HalfPrimePowConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS2HalfPrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS2HalfPrimePowConjecture_iff :
    ZudilinS2HalfPrimePowConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS2HalfPrimePowAt p s := by
  exact Iff.rfl

/-- Prime-power supercongruence
$S_3(p^s) \equiv \left(\frac{5}{p}\right) p^2 S_3(p^{s-1}) \pmod{p^{5s}}$ at $(p, s)$. -/
def ZudilinS3PrimePowAt (p : ℕ) [Fact p.Prime] (s : ℕ) : Prop :=
  Rat.QModEq (p ^ (5 * s)) (zudilinS3 (p ^ s))
    (((legendreSym p 5 : ℤ) : ℚ) * (p : ℚ) ^ 2 * zudilinS3 (p ^ (s - 1)))

theorem zudilinS3PrimePowAt_def (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ZudilinS3PrimePowAt p s = Rat.QModEq (p ^ (5 * s)) (zudilinS3 (p ^ s))
      (((legendreSym p 5 : ℤ) : ℚ) * (p : ℚ) ^ 2 * zudilinS3 (p ^ (s - 1))) := by rfl
@[simp, grind =] theorem zudilinS3PrimePowAt_iff {p : ℕ} [Fact p.Prime] {s : ℕ} :
    ZudilinS3PrimePowAt p s ↔ Rat.QModEq (p ^ (5 * s)) (zudilinS3 (p ^ s))
      (((legendreSym p 5 : ℤ) : ℚ) * (p : ℚ) ^ 2 * zudilinS3 (p ^ (s - 1))) := by exact Iff.rfl

/-- Zudilin's open prime-power supercongruence conjecture for $S_3(p^s)$ ($p > 2$, $s \ge 1$). -/
def ZudilinS3PrimePowConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS3PrimePowAt p s

theorem zudilinS3PrimePowConjecture_def : ZudilinS3PrimePowConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS3PrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS3PrimePowConjecture_iff : ZudilinS3PrimePowConjecture ↔
    ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS3PrimePowAt p s := by exact Iff.rfl

/-- Prime-power supercongruence $S_4(p^s) \equiv p^2 S_4(p^{s-1}) \pmod{p^{5s}}$ at $(p, s)$. -/
def ZudilinS4PrimePowAt (p s : ℕ) : Prop :=
  Rat.QModEq (p ^ (5 * s)) (zudilinS4 (p ^ s)) ((p : ℚ) ^ 2 * zudilinS4 (p ^ (s - 1)))

theorem zudilinS4PrimePowAt_def (p s : ℕ) :
    ZudilinS4PrimePowAt p s = Rat.QModEq (p ^ (5 * s)) (zudilinS4 (p ^ s))
      ((p : ℚ) ^ 2 * zudilinS4 (p ^ (s - 1))) := by rfl
@[simp, grind =] theorem zudilinS4PrimePowAt_iff {p s : ℕ} :
    ZudilinS4PrimePowAt p s ↔ Rat.QModEq (p ^ (5 * s)) (zudilinS4 (p ^ s))
      ((p : ℚ) ^ 2 * zudilinS4 (p ^ (s - 1))) := by exact Iff.rfl

/-- Zudilin's open prime-power supercongruence conjecture for $S_4(p^s)$ ($p > 2$, $s \ge 1$). -/
def ZudilinS4PrimePowConjecture : Prop :=
  ∀ p s : ℕ, p.Prime → 2 < p → 1 ≤ s → ZudilinS4PrimePowAt p s

theorem zudilinS4PrimePowConjecture_def : ZudilinS4PrimePowConjecture =
    (∀ p s : ℕ, p.Prime → 2 < p → 1 ≤ s → ZudilinS4PrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS4PrimePowConjecture_iff : ZudilinS4PrimePowConjecture ↔
    ∀ p s : ℕ, p.Prime → 2 < p → 1 ≤ s → ZudilinS4PrimePowAt p s := by exact Iff.rfl

/-- Half-truncation supercongruence
$S_3((p^s+1)/2) \equiv \left(\frac{5}{p}\right) p^2 S_3((p^{s-1}+1)/2) \pmod{p^{4s}}$ at $(p, s)$.
-/
def ZudilinS3HalfPrimePowAt (p : ℕ) [Fact p.Prime] (s : ℕ) : Prop :=
  Rat.QModEq (p ^ (4 * s)) (zudilinS3 ((p ^ s + 1) / 2))
    (((legendreSym p 5 : ℤ) : ℚ) * (p : ℚ) ^ 2 * zudilinS3 ((p ^ (s - 1) + 1) / 2))

theorem zudilinS3HalfPrimePowAt_def (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ZudilinS3HalfPrimePowAt p s = Rat.QModEq (p ^ (4 * s)) (zudilinS3 ((p ^ s + 1) / 2))
      (((legendreSym p 5 : ℤ) : ℚ) * (p : ℚ) ^ 2 * zudilinS3 ((p ^ (s - 1) + 1) / 2)) := by rfl
@[simp, grind =] theorem zudilinS3HalfPrimePowAt_iff {p : ℕ} [Fact p.Prime] {s : ℕ} :
    ZudilinS3HalfPrimePowAt p s ↔ Rat.QModEq (p ^ (4 * s)) (zudilinS3 ((p ^ s + 1) / 2))
      (((legendreSym p 5 : ℤ) : ℚ) * (p : ℚ) ^ 2 * zudilinS3 ((p ^ (s - 1) + 1) / 2)) := by
  exact Iff.rfl

/-- Zudilin's open half-truncation conjecture for $S_3((p^s+1)/2)$ ($p > 2$, $s \ge 1$). -/
def ZudilinS3HalfPrimePowConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS3HalfPrimePowAt p s

theorem zudilinS3HalfPrimePowConjecture_def : ZudilinS3HalfPrimePowConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS3HalfPrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS3HalfPrimePowConjecture_iff :
    ZudilinS3HalfPrimePowConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS3HalfPrimePowAt p s := by
  exact Iff.rfl

/-- Half-truncation supercongruence
$S_4((p^s+1)/2) \equiv p^2 S_4((p^{s-1}+1)/2) \pmod{p^{4s}}$ at $(p, s)$. -/
def ZudilinS4HalfPrimePowAt (p s : ℕ) : Prop :=
  Rat.QModEq (p ^ (4 * s)) (zudilinS4 ((p ^ s + 1) / 2))
    ((p : ℚ) ^ 2 * zudilinS4 ((p ^ (s - 1) + 1) / 2))

theorem zudilinS4HalfPrimePowAt_def (p s : ℕ) :
    ZudilinS4HalfPrimePowAt p s = Rat.QModEq (p ^ (4 * s)) (zudilinS4 ((p ^ s + 1) / 2))
      ((p : ℚ) ^ 2 * zudilinS4 ((p ^ (s - 1) + 1) / 2)) := by rfl
@[simp, grind =] theorem zudilinS4HalfPrimePowAt_iff {p s : ℕ} :
    ZudilinS4HalfPrimePowAt p s ↔ Rat.QModEq (p ^ (4 * s)) (zudilinS4 ((p ^ s + 1) / 2))
      ((p : ℚ) ^ 2 * zudilinS4 ((p ^ (s - 1) + 1) / 2)) := by exact Iff.rfl

/-- Zudilin's open half-truncation conjecture for $S_4((p^s+1)/2)$ ($p > 2$, $s \ge 1$). -/
def ZudilinS4HalfPrimePowConjecture : Prop :=
  ∀ p s : ℕ, p.Prime → 2 < p → 1 ≤ s → ZudilinS4HalfPrimePowAt p s

theorem zudilinS4HalfPrimePowConjecture_def : ZudilinS4HalfPrimePowConjecture =
    (∀ p s : ℕ, p.Prime → 2 < p → 1 ≤ s → ZudilinS4HalfPrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS4HalfPrimePowConjecture_iff : ZudilinS4HalfPrimePowConjecture ↔
    ∀ p s : ℕ, p.Prime → 2 < p → 1 ≤ s → ZudilinS4HalfPrimePowAt p s := by exact Iff.rfl

/-- Apéry--Pell prime-power supercongruence
$S_5(p^s) \equiv \left(\frac{-3}{p}\right) p S_5(p^{s-1}) \pmod{p^{3s}}$ at $(p, s)$. -/
def ZudilinS5PrimePowAt (p : ℕ) [Fact p.Prime] (s : ℕ) : Prop :=
  Rat.QModEq (p ^ (3 * s)) (zudilinS5 (p ^ s))
    (((legendreSym p (-3) : ℤ) : ℚ) * (p : ℚ) * zudilinS5 (p ^ (s - 1)))

theorem zudilinS5PrimePowAt_def (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ZudilinS5PrimePowAt p s = Rat.QModEq (p ^ (3 * s)) (zudilinS5 (p ^ s))
      (((legendreSym p (-3) : ℤ) : ℚ) * (p : ℚ) * zudilinS5 (p ^ (s - 1))) := by rfl
@[simp, grind =] theorem zudilinS5PrimePowAt_iff {p : ℕ} [Fact p.Prime] {s : ℕ} :
    ZudilinS5PrimePowAt p s ↔ Rat.QModEq (p ^ (3 * s)) (zudilinS5 (p ^ s))
      (((legendreSym p (-3) : ℤ) : ℚ) * (p : ℚ) * zudilinS5 (p ^ (s - 1))) := by exact Iff.rfl

/-- Zudilin's open Apéry--Pell conjecture for $S_5(p^s)$ ($p > 2$ prime, $s \ge 1$). -/
def ZudilinS5PrimePowConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS5PrimePowAt p s

theorem zudilinS5PrimePowConjecture_def : ZudilinS5PrimePowConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS5PrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS5PrimePowConjecture_iff : ZudilinS5PrimePowConjecture ↔
    ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ZudilinS5PrimePowAt p s := by exact Iff.rfl

/-- Apéry--Pell prime-power supercongruence
$S_6(p^s) \equiv \left(\frac{-2}{p}\right) p S_6(p^{s-1}) \pmod{p^{3s}}$ at $(p, s)$. -/
def ZudilinS6PrimePowAt (p : ℕ) [Fact p.Prime] (s : ℕ) : Prop :=
  Rat.QModEq (p ^ (3 * s)) (zudilinS6 (p ^ s))
    (((legendreSym p (-2) : ℤ) : ℚ) * (p : ℚ) * zudilinS6 (p ^ (s - 1)))

theorem zudilinS6PrimePowAt_def (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ZudilinS6PrimePowAt p s = Rat.QModEq (p ^ (3 * s)) (zudilinS6 (p ^ s))
      (((legendreSym p (-2) : ℤ) : ℚ) * (p : ℚ) * zudilinS6 (p ^ (s - 1))) := by rfl
@[simp, grind =] theorem zudilinS6PrimePowAt_iff {p : ℕ} [Fact p.Prime] {s : ℕ} :
    ZudilinS6PrimePowAt p s ↔ Rat.QModEq (p ^ (3 * s)) (zudilinS6 (p ^ s))
      (((legendreSym p (-2) : ℤ) : ℚ) * (p : ℚ) * zudilinS6 (p ^ (s - 1))) := by exact Iff.rfl

/-- Zudilin's open Apéry--Pell conjecture for $S_6(p^s)$ ($p > 2$ prime, $s \ge 1$,
$(p, s) \ne (3, 1)$). -/
def ZudilinS6PrimePowConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ¬ (p = 3 ∧ s = 1) → ZudilinS6PrimePowAt p s

theorem zudilinS6PrimePowConjecture_def : ZudilinS6PrimePowConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ¬ (p = 3 ∧ s = 1) →
      ZudilinS6PrimePowAt p s) := by rfl
@[simp, grind =] theorem zudilinS6PrimePowConjecture_iff : ZudilinS6PrimePowConjecture ↔
    ∀ (p : ℕ) [Fact p.Prime] (s : ℕ), 2 < p → 1 ≤ s → ¬ (p = 3 ∧ s = 1) →
      ZudilinS6PrimePowAt p s := by exact Iff.rfl

/-! ### 2. Unconditional $M$-integrality, specialization, and upper-half vanishing -/

private lemma isModIntegral_intCast_div_two_pow {M : ℕ} (hM : (2 : ℕ).Coprime M) (k : ℕ)
    (a : ℤ) : Rat.IsModIntegral M ((a : ℚ) / (2 : ℚ) ^ k) := by
  have hcast : ((2 : ℚ) ^ k) = ((2 ^ k : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast]
  exact (Rat.isModIntegral_intCast M a).div_natCast (pow_ne_zero k (by decide)) (hM.pow_left k)

private lemma isModIntegral_cube_fibLucas {M : ℕ} (hM : (2 : ℕ).Coprime M) (a b c d : ℤ)
    (n : ℕ) : Rat.IsModIntegral M (((2 * n).choose n : ℚ) ^ 3 *
      (((a : ℚ) * (Nat.fib (8 * n) : ℚ) + (b : ℚ) * (Nat.lucas (8 * n) : ℚ)) * (n : ℚ) +
        ((c : ℚ) * (Nat.fib (8 * n) : ℚ) + (d : ℚ) * (Nat.lucas (8 * n) : ℚ))) /
      (2 : ℚ) ^ (12 * n)) := by
  have h := isModIntegral_intCast_div_two_pow hM (12 * n)
    (((2 * n).choose n : ℤ) ^ 3 *
      ((a * (Nat.fib (8 * n) : ℤ) + b * (Nat.lucas (8 * n) : ℤ)) * (n : ℤ) +
        (c * (Nat.fib (8 * n) : ℤ) + d * (Nat.lucas (8 * n) : ℤ))))
  push_cast at h; exact h

private lemma isModIntegral_quint_fibLucas {M : ℕ} (hM : (2 : ℕ).Coprime M)
    (a b c d e f : ℤ) (n : ℕ) :
    Rat.IsModIntegral M (((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ) * (-1 : ℚ) ^ n *
      (((a : ℚ) * (Nat.fib (15 * n) : ℚ) + (b : ℚ) * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) ^ 2 +
        ((c : ℚ) * (Nat.fib (15 * n) : ℚ) + (d : ℚ) * (Nat.lucas (15 * n) : ℚ)) * (n : ℚ) +
        ((e : ℚ) * (Nat.fib (15 * n) : ℚ) + (f : ℚ) * (Nat.lucas (15 * n) : ℚ))) /
      (2 : ℚ) ^ (6 * n)) := by
  have h := isModIntegral_intCast_div_two_pow hM (6 * n)
    (((2 * n).choose n : ℤ) ^ 4 * ((3 * n).choose n : ℤ) * (-1 : ℤ) ^ n *
      ((a * (Nat.fib (15 * n) : ℤ) + b * (Nat.lucas (15 * n) : ℤ)) * (n : ℤ) ^ 2 +
        (c * (Nat.fib (15 * n) : ℤ) + d * (Nat.lucas (15 * n) : ℤ)) * (n : ℤ) +
        (e * (Nat.fib (15 * n) : ℤ) + f * (Nat.lucas (15 * n) : ℤ))))
  push_cast at h; exact h

/-- $S_1(N)$ is $M$-integral whenever $\gcd(2, M) = 1$. -/
theorem isModIntegral_zudilinS1 {M : ℕ} (hM : (2 : ℕ).Coprime M) (N : ℕ) :
    Rat.IsModIntegral M (zudilinS1 N) := by
  rw [zudilinS1_def]
  refine Rat.isModIntegral_sum _ _ fun n _ ↦ ?_
  rw [zudilinS1Term_def]
  simpa using isModIntegral_cube_fibLucas hM (-30) 42 1 5 n

/-- $S_2(N)$ is $M$-integral whenever $\gcd(2, M) = 1$. -/
theorem isModIntegral_zudilinS2 {M : ℕ} (hM : (2 : ℕ).Coprime M) (N : ℕ) :
    Rat.IsModIntegral M (zudilinS2 N) := by
  rw [zudilinS2_def]
  refine Rat.isModIntegral_sum _ _ fun n _ ↦ ?_
  rw [zudilinS2Term_def]
  simpa [sub_eq_add_neg] using isModIntegral_cube_fibLucas hM 210 (-30) 25 1 n

/-- $S_3(N)$ is $M$-integral whenever $\gcd(2, M) = 1$. -/
theorem isModIntegral_zudilinS3 {M : ℕ} (hM : (2 : ℕ).Coprime M) (N : ℕ) :
    Rat.IsModIntegral M (zudilinS3 N) := by
  rw [zudilinS3_def]
  refine Rat.isModIntegral_sum _ _ fun n _ ↦ ?_
  rw [zudilinS3Term_def]
  simpa using isModIntegral_quint_fibLucas hM 2440 1080 1818 810 336 150 n

/-- $S_4(N)$ is $M$-integral whenever $\gcd(2, M) = 1$. -/
theorem isModIntegral_zudilinS4 {M : ℕ} (hM : (2 : ℕ).Coprime M) (N : ℕ) :
    Rat.IsModIntegral M (zudilinS4 N) := by
  rw [zudilinS4_def]
  refine Rat.isModIntegral_sum _ _ fun n _ ↦ ?_
  rw [zudilinS4Term_def]
  simpa using isModIntegral_quint_fibLucas hM 5400 2440 4050 1818 750 336 n

/-- $S_5(N)$ is integer-valued and therefore $M$-integral for every modulus $M$. -/
theorem isModIntegral_zudilinS5 (M N : ℕ) : Rat.IsModIntegral M (zudilinS5 N) := by
  rw [zudilinS5_def]
  refine Rat.isModIntegral_sum _ _ fun n _ ↦ ?_
  rw [zudilinS5Term_def]
  exact_mod_cast Rat.isModIntegral_intCast M ((PaperLib.Nat.aperyNumber n : ℤ) *
    ((800 * zudilinU n + 16 * zudilinV n) * (n : ℤ) + (640 * zudilinU n + 13 * zudilinV n)))

/-- $S_6(N)$ is integer-valued and therefore $M$-integral for every modulus $M$. -/
theorem isModIntegral_zudilinS6 (M N : ℕ) : Rat.IsModIntegral M (zudilinS6 N) := by
  rw [zudilinS6_def]
  refine Rat.isModIntegral_sum _ _ fun n _ ↦ ?_
  rw [zudilinS6Term_def]
  exact_mod_cast Rat.isModIntegral_intCast M ((PaperLib.Nat.aperyNumber n : ℤ) *
    ((1920 * zudilinU n + 40 * zudilinV n) * (n : ℤ) + (1560 * zudilinU n + 32 * zudilinV n)))

/-- At $s = 1$, `ZudilinS1PrimePowAt p 1` is equivalent to `GuilleraFibLucasS1PrimeAt p`. -/
theorem zudilinS1PrimePowAt_one_iff (p : ℕ) [Fact p.Prime] :
    ZudilinS1PrimePowAt p 1 ↔ GuilleraFibLucasS1PrimeAt p := by
  simp only [zudilinS1PrimePowAt_iff, guilleraFibLucasS1PrimeAt_iff, mul_one, pow_one,
    Nat.sub_self, pow_zero, zudilinS1_one]
  ring_nf

/-- At $s = 1$, `ZudilinS2PrimePowAt p 1` is equivalent to `GuilleraFibLucasS2PrimeAt p`. -/
theorem zudilinS2PrimePowAt_one_iff (p : ℕ) [Fact p.Prime] :
    ZudilinS2PrimePowAt p 1 ↔ GuilleraFibLucasS2PrimeAt p := by
  simp only [zudilinS2PrimePowAt_iff, guilleraFibLucasS2PrimeAt_iff, mul_one, pow_one,
    Nat.sub_self, pow_zero, zudilinS2_one]
  ring_nf

/-- Specialization of `ZudilinS1PrimePowConjecture` at $s = 1$ to
`GuilleraFibLucasS1PrimeConjecture`. -/
theorem ZudilinS1PrimePowConjecture.toPrimeConjecture (h : ZudilinS1PrimePowConjecture) :
    GuilleraFibLucasS1PrimeConjecture :=
  fun p _ hp2 ↦ (zudilinS1PrimePowAt_one_iff p).mp (h p 1 hp2 le_rfl)

/-- Specialization of `ZudilinS2PrimePowConjecture` at $s = 1$ to
`GuilleraFibLucasS2PrimeConjecture`. -/
theorem ZudilinS2PrimePowConjecture.toPrimeConjecture (h : ZudilinS2PrimePowConjecture) :
    GuilleraFibLucasS2PrimeConjecture :=
  fun p _ hp2 ↦ (zudilinS2PrimePowAt_one_iff p).mp (h p 1 hp2 le_rfl)

private lemma coprime_two_prime_pow {p k : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    (2 : ℕ).Coprime (p ^ k) :=
  (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := Nat.le_of_dvd (by decide) hd; omega).symm.pow_right k

private lemma modEq_pow_three_centralBinom_cube_div_two_pow {p n : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hLo : (p + 1) / 2 ≤ n) (hHi : n < p) :
    Rat.QModEq (p ^ 3) (((2 * n).choose n : ℚ) ^ 3 / (2 : ℚ) ^ (6 * n)) 0 := by
  have h := NumberTheory.modEq_pow_three_ratPochhammer_half_div_factorial hp2 hLo hHi
  rw [NumberTheory.ratPochhammer_half_div_factorial_eq_choose] at h
  have hEq : (((2 * n).choose n : ℚ) / 4 ^ n) ^ 3 =
      ((2 * n).choose n : ℚ) ^ 3 / (2 : ℚ) ^ (6 * n) := by
    rw [div_pow, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    ring_nf
  rwa [hEq] at h

private lemma sum_range_modEq_of_Ico_zero {M m N : ℕ} (hm : m ≤ N) {f : ℕ → ℚ}
    (hf : ∀ n ∈ Finset.Ico m N, Rat.QModEq M (f n) 0) :
    Rat.QModEq M (∑ n ∈ Finset.range N, f n) (∑ n ∈ Finset.range m, f n) := by
  rw [← Finset.sum_range_add_sum_Ico f hm]
  have hz := Rat.QModEq.sum (Finset.Ico m N) hf
  simp only [Finset.sum_const_zero] at hz
  simpa only [add_zero] using (Rat.QModEq.refl M (∑ n ∈ Finset.range m, f n)).add hz

private lemma sum_prime_modEq_half_of_cube_div {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {f : ℕ → ℚ} (a : ℕ → ℤ)
    (hf : ∀ n, f n = ((2 * n).choose n : ℚ) ^ 3 * (a n : ℚ) / (2 : ℚ) ^ (12 * n)) :
    Rat.QModEq (p ^ 3) (∑ n ∈ Finset.range p, f n) (∑ n ∈ Finset.range ((p + 1) / 2), f n) := by
  refine sum_range_modEq_of_Ico_zero (by omega) fun n hn ↦ ?_
  obtain ⟨hLo, hHi⟩ := Finset.mem_Ico.mp hn
  have h0 := modEq_pow_three_centralBinom_cube_div_two_pow hp2 hLo hHi
  have hInt : Rat.IsModIntegral (p ^ 3) ((a n : ℚ) / (2 : ℚ) ^ (6 * n)) :=
    isModIntegral_intCast_div_two_pow (coprime_two_prime_pow hp2) (6 * n) (a n)
  have hEq : (((2 * n).choose n : ℚ) ^ 3 / (2 : ℚ) ^ (6 * n)) *
      ((a n : ℚ) / (2 : ℚ) ^ (6 * n)) = f n := by
    rw [hf n, div_mul_div_comm, ← pow_add, show 6 * n + 6 * n = 12 * n by omega]
  simpa only [zero_mul, hEq] using h0.mul_right hInt

/-- For every odd prime $p > 2$, the upper-half summands of $S_1(p)$ vanish modulo $p^3$, so
$S_1(p) \equiv S_1((p + 1) / 2) \pmod{p^3}$. -/
theorem zudilinS1_prime_modEq_half {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 3) (zudilinS1 p) (zudilinS1 ((p + 1) / 2)) := by
  rw [zudilinS1_def, zudilinS1_def]
  exact sum_prime_modEq_half_of_cube_div hp2
    (fun n ↦ (-30 * (Nat.fib (8 * n) : ℤ) + 42 * (Nat.lucas (8 * n) : ℤ)) * (n : ℤ) +
      ((Nat.fib (8 * n) : ℤ) + 5 * (Nat.lucas (8 * n) : ℤ)))
    fun n ↦ by rw [zudilinS1Term_def]; push_cast; rfl

/-- For every odd prime $p > 2$, the upper-half summands of $S_2(p)$ vanish modulo $p^3$, so
$S_2(p) \equiv S_2((p + 1) / 2) \pmod{p^3}$. -/
theorem zudilinS2_prime_modEq_half {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 3) (zudilinS2 p) (zudilinS2 ((p + 1) / 2)) := by
  rw [zudilinS2_def, zudilinS2_def]
  exact sum_prime_modEq_half_of_cube_div hp2
    (fun n ↦ (210 * (Nat.fib (8 * n) : ℤ) - 30 * (Nat.lucas (8 * n) : ℤ)) * (n : ℤ) +
      (25 * (Nat.fib (8 * n) : ℤ) + (Nat.lucas (8 * n) : ℤ)))
    fun n ↦ by rw [zudilinS2Term_def]; push_cast; rfl

/-- For every odd prime $p > 2$, `ZudilinS1HalfPrimePowAt p 1` is equivalent to
`GuilleraFibLucasS1PrimeAt p`. -/
theorem zudilinS1HalfPrimePowAt_one_iff {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ZudilinS1HalfPrimePowAt p 1 ↔ GuilleraFibLucasS1PrimeAt p := by
  have hHalf := zudilinS1_prime_modEq_half hp2
  simp only [zudilinS1HalfPrimePowAt_iff, guilleraFibLucasS1PrimeAt_iff, mul_one, pow_one,
    Nat.sub_self, pow_zero, show (1 + 1) / 2 = 1 by decide, zudilinS1_one]
  rw [show ((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ) * 10 =
      10 * ((legendreSym p (-5) : ℤ) : ℚ) * (p : ℚ) by ring]
  exact ⟨fun h ↦ hHalf.trans h, fun h ↦ hHalf.symm.trans h⟩

/-- For every odd prime $p > 2$, `ZudilinS2HalfPrimePowAt p 1` is equivalent to
`GuilleraFibLucasS2PrimeAt p`. -/
theorem zudilinS2HalfPrimePowAt_one_iff {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ZudilinS2HalfPrimePowAt p 1 ↔ GuilleraFibLucasS2PrimeAt p := by
  have hHalf := zudilinS2_prime_modEq_half hp2
  simp only [zudilinS2HalfPrimePowAt_iff, guilleraFibLucasS2PrimeAt_iff, mul_one, pow_one,
    Nat.sub_self, pow_zero, show (1 + 1) / 2 = 1 by decide, zudilinS2_one]
  rw [show ((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ) * 2 =
      2 * ((legendreSym p (-1) : ℤ) : ℚ) * (p : ℚ) by ring]
  exact ⟨fun h ↦ hHalf.trans h, fun h ↦ hHalf.symm.trans h⟩

/-- Specialization of `ZudilinS1HalfPrimePowConjecture` at $s = 1$ to
`GuilleraFibLucasS1PrimeConjecture`. -/
theorem ZudilinS1HalfPrimePowConjecture.toPrimeConjecture (h : ZudilinS1HalfPrimePowConjecture) :
    GuilleraFibLucasS1PrimeConjecture :=
  fun p _ hp2 ↦ (zudilinS1HalfPrimePowAt_one_iff hp2).mp (h p 1 hp2 le_rfl)

/-- Specialization of `ZudilinS2HalfPrimePowConjecture` at $s = 1$ to
`GuilleraFibLucasS2PrimeConjecture`. -/
theorem ZudilinS2HalfPrimePowConjecture.toPrimeConjecture (h : ZudilinS2HalfPrimePowConjecture) :
    GuilleraFibLucasS2PrimeConjecture :=
  fun p _ hp2 ↦ (zudilinS2HalfPrimePowAt_one_iff hp2).mp (h p 1 hp2 le_rfl)

/-- For every odd prime $p > 2$ and $(p + 1) / 2 \le n < p$,
$\binom{2n}{n}^4 \equiv 0 \pmod{p^4}$. -/
theorem modEq_pow_four_centralBinom_pow_four {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hLo : (p + 1) / 2 ≤ n) (hHi : n < p) :
    Rat.QModEq (p ^ 4) (((2 * n).choose n : ℚ) ^ 4) 0 := by
  set q : ℚ := NumberTheory.ratPochhammer (1 / 2) n / (n.factorial : ℚ)
  have hqEq : q = ((2 * n).choose n : ℚ) / 4 ^ n :=
    NumberTheory.ratPochhammer_half_div_factorial_eq_choose n
  have hqNe : q ≠ 0 := by
    rw [hqEq]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      (pow_ne_zero n (by norm_num))
  have hVal1 : padicValRat p q = 1 :=
    NumberTheory.padicValRat_ratPochhammer_half_div_factorial_eq_one hp2 hLo hHi
  have hq4 : Rat.QModEq (p ^ 4) (q ^ 4) 0 := by
    rw [Rat.qModEq_prime_pow_iff_padicValRat (by omega), sub_zero]
    right
    rw [show q ^ 4 = (q * q) * (q * q) by ring,
      padicValRat.mul (mul_ne_zero hqNe hqNe) (mul_ne_zero hqNe hqNe),
      padicValRat.mul hqNe hqNe, hVal1]
    omega
  rw [hqEq, div_pow] at hq4
  have h4Int : Rat.IsModIntegral (p ^ 4) (((4 : ℚ) ^ n) ^ 4) := by simp
  have hMul := hq4.mul_right h4Int
  have h4Ne : ((4 : ℚ) ^ n) ^ 4 ≠ 0 := by positivity
  simpa only [zero_mul, div_mul_cancel₀ _ h4Ne] using hMul

private lemma sum_prime_modEq_half_of_pow_four_div {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {f : ℕ → ℚ} (a : ℕ → ℤ)
    (hf : ∀ n, f n = ((2 * n).choose n : ℚ) ^ 4 * ((a n : ℚ) / (2 : ℚ) ^ (6 * n))) :
    Rat.QModEq (p ^ 4) (∑ n ∈ Finset.range p, f n) (∑ n ∈ Finset.range ((p + 1) / 2), f n) := by
  refine sum_range_modEq_of_Ico_zero (by omega) fun n hn ↦ ?_
  obtain ⟨hLo, hHi⟩ := Finset.mem_Ico.mp hn
  have h0 := modEq_pow_four_centralBinom_pow_four hp2 hLo hHi
  have hInt : Rat.IsModIntegral (p ^ 4) ((a n : ℚ) / (2 : ℚ) ^ (6 * n)) :=
    isModIntegral_intCast_div_two_pow (coprime_two_prime_pow hp2) (6 * n) (a n)
  simpa only [zero_mul, ← hf n] using h0.mul_right hInt

/-- For every odd prime $p > 2$, $S_3(p) \equiv S_3((p + 1) / 2) \pmod{p^4}$. -/
theorem zudilinS3_prime_modEq_half_pow_four {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 4) (zudilinS3 p) (zudilinS3 ((p + 1) / 2)) := by
  rw [zudilinS3_def, zudilinS3_def]
  exact sum_prime_modEq_half_of_pow_four_div hp2
    (fun n ↦ ((3 * n).choose n : ℤ) * (-1 : ℤ) ^ n *
      ((2440 * (Nat.fib (15 * n) : ℤ) + 1080 * (Nat.lucas (15 * n) : ℤ)) * (n : ℤ) ^ 2 +
        (1818 * (Nat.fib (15 * n) : ℤ) + 810 * (Nat.lucas (15 * n) : ℤ)) * (n : ℤ) +
        (336 * (Nat.fib (15 * n) : ℤ) + 150 * (Nat.lucas (15 * n) : ℤ))))
    fun n ↦ by rw [zudilinS3Term_def, mul_div_assoc']; push_cast; ring

/-- For every odd prime $p > 2$, $S_4(p) \equiv S_4((p + 1) / 2) \pmod{p^4}$. -/
theorem zudilinS4_prime_modEq_half_pow_four {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 4) (zudilinS4 p) (zudilinS4 ((p + 1) / 2)) := by
  rw [zudilinS4_def, zudilinS4_def]
  exact sum_prime_modEq_half_of_pow_four_div hp2
    (fun n ↦ ((3 * n).choose n : ℤ) * (-1 : ℤ) ^ n *
      ((5400 * (Nat.fib (15 * n) : ℤ) + 2440 * (Nat.lucas (15 * n) : ℤ)) * (n : ℤ) ^ 2 +
        (4050 * (Nat.fib (15 * n) : ℤ) + 1818 * (Nat.lucas (15 * n) : ℤ)) * (n : ℤ) +
        (750 * (Nat.fib (15 * n) : ℤ) + 336 * (Nat.lucas (15 * n) : ℤ))))
    fun n ↦ by rw [zudilinS4Term_def, mul_div_assoc']; push_cast; ring

/-- For every odd prime $p > 2$, the modulo-$p^5$ congruence `ZudilinS3PrimePowAt p 1` implies the
modulo-$p^4$ half-truncation congruence `ZudilinS3HalfPrimePowAt p 1`. -/
theorem ZudilinS3PrimePowAt.toHalf_one {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (h : ZudilinS3PrimePowAt p 1) : ZudilinS3HalfPrimePowAt p 1 := by
  rw [zudilinS3PrimePowAt_iff, mul_one, pow_one, Nat.sub_self, pow_zero] at h
  rw [zudilinS3HalfPrimePowAt_iff, mul_one, pow_one, Nat.sub_self, pow_zero,
    show (1 + 1) / 2 = 1 by decide]
  exact (zudilinS3_prime_modEq_half_pow_four hp2).symm.trans (h.of_dvd ⟨p, by ring⟩)

/-- For every odd prime $p > 2$, the modulo-$p^5$ congruence `ZudilinS4PrimePowAt p 1` implies the
modulo-$p^4$ half-truncation congruence `ZudilinS4HalfPrimePowAt p 1`. -/
theorem ZudilinS4PrimePowAt.toHalf_one {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (h : ZudilinS4PrimePowAt p 1) : ZudilinS4HalfPrimePowAt p 1 := by
  rw [zudilinS4PrimePowAt_iff, mul_one, pow_one, Nat.sub_self, pow_zero] at h
  rw [zudilinS4HalfPrimePowAt_iff, mul_one, pow_one, Nat.sub_self, pow_zero,
    show (1 + 1) / 2 = 1 by decide]
  exact (zudilinS4_prime_modEq_half_pow_four hp2).symm.trans (h.of_dvd ⟨p, by ring⟩)

end Papers.arxiv_2602_06679
