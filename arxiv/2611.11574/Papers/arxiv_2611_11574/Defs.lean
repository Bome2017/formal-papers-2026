module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franco Golfieri and Victor N. Schv\"ollner,
   "On the $\Delta$-primitive squares conjecture", arXiv:2611.11574 (v1),
   https://arxiv.org/abs/2611.11574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Tactic.Ring

/-!
# Core Definitions for "On the $\Delta$-primitive squares conjecture"

This module defines the arithmetic objects, sequences, and open problems from Franco Golfieri and
Victor N. Schvöllner, *On the $\Delta$-primitive squares conjecture* (`arXiv:2611.11574v1`).

## Main declarations

* `Papers.«arxiv-2611.11574».factorDiffSet`: the factor-difference set $D^*_n$.
* `Papers.«arxiv-2611.11574».factorDiffSumSet`: the sumset $D^+_n$ of positive factor differences.
* `Papers.«arxiv-2611.11574».HasDeltaProperty`: $n \in \mathbb{N}(\Delta)$.
* `Papers.«arxiv-2611.11574».IsDeltaTriple`, `IsDuplicatedDeltaTriple`, `IsGenericDeltaTriple`:
  $\Delta$-triples $(x, y, z)$ for $n$ and their duplicated ($y = z$) and generic ($y < z$) regimes.
* `Papers.«arxiv-2611.11574».IsDeltaPrimitive`: $\Delta$-primitivity of
  $n \in \mathbb{N}(\Delta)$.
* `Papers.«arxiv-2611.11574».F1`, `Papers.«arxiv-2611.11574».n1`: the polynomial families
  $F_1(x) = x(2x - 1)(3x - 2)$ and $n_1(t) = 3t^2(4t^2 - 1)$.
* `Papers.«arxiv-2611.11574».deltaSquareSet`, `IsMinimalInS`, `minDeltaSquareSet`: the set
  $\mathcal{S} = \{N \ge 1 : N^2 \in \mathbb{N}(\Delta)\}$ and its divisibility-minimal elements.
* `Papers.«arxiv-2611.11574».pellU`, `pellV`, `pellT`, `pellN`, `rhoK`, `sigmaK`: the Pell
  sequences $(u_k, v_k)$ for $u^2 - 3v^2 = 1$, $t_k = u_k / 2$, $N_k = 3 t_k v_k$, and
  $(\rho_k, \sigma_k)$ for $\rho^2 - 3\sigma^2 = -2$.
* `Papers.«arxiv-2611.11574».DeltaPrimitiveSquaresConjecture`,
  `UniqueTriplePrimeIndexConjecture`, `PrimeIndexPrimitiveAllConjecture`,
  `PrimeIndexPrimitiveInfiniteConjecture`, `DoubleDeltaPrimitiveInfiniteConjecture`: formal
  statements of the conjectures and problems in the paper.
-/

public section

namespace Papers.arxiv_2611_11574

/-- The factor-difference set $D^*_n = \{|a - b| : a, b \ge 1,\ ab = n\}$ (`sec:intro`). -/
@[expose] def factorDiffSet (n : ℕ) : Set ℕ :=
  {h : ℕ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a * b = n ∧ Int.natAbs ((a : ℤ) - b) = h}

theorem factorDiffSet_def (n : ℕ) :
    factorDiffSet n =
      {h : ℕ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a * b = n ∧
        Int.natAbs ((a : ℤ) - b) = h} := rfl

@[simp]
theorem mem_factorDiffSet_iff {n h : ℕ} :
    h ∈ factorDiffSet n ↔
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a * b = n ∧ Int.natAbs ((a : ℤ) - b) = h := Iff.rfl

theorem mem_factorDiffSet_ordered_iff {n h : ℕ} :
    h ∈ factorDiffSet n ↔ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ a * b = n ∧ b - a = h := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rcases le_total a b with hle | hle
    · refine ⟨a, b, ha, hle, hab, ?_⟩
      omega
    · refine ⟨b, a, hb, hle, mul_comm a b ▸ hab, ?_⟩
      omega
  · rintro ⟨a, b, ha, hle, hab, rfl⟩
    refine ⟨a, b, ha, le_trans ha hle, hab, ?_⟩
    omega

/-- The sumset $D^+_n = \{x + y : x, y \in D^*_n \setminus \{0\}\}$ (`sec:intro`). -/
@[expose] def factorDiffSumSet (n : ℕ) : Set ℕ :=
  {s : ℕ | ∃ x y : ℕ,
    x ∈ factorDiffSet n ∧ x ≠ 0 ∧ y ∈ factorDiffSet n ∧ y ≠ 0 ∧ s = x + y}

theorem factorDiffSumSet_def (n : ℕ) :
    factorDiffSumSet n =
      {s : ℕ | ∃ x y : ℕ,
        x ∈ factorDiffSet n ∧ x ≠ 0 ∧ y ∈ factorDiffSet n ∧
          y ≠ 0 ∧ s = x + y} := rfl

@[simp]
theorem mem_factorDiffSumSet_iff {n s : ℕ} :
    s ∈ factorDiffSumSet n ↔
      ∃ x y : ℕ,
        x ∈ factorDiffSet n ∧ x ≠ 0 ∧ y ∈ factorDiffSet n ∧ y ≠ 0 ∧ s = x + y :=
  Iff.rfl

/-- A positive natural number $n \ge 1$ has the $\Delta$ property ($n \in \mathbb{N}(\Delta)$)
when $D^*_n \cap D^+_n \neq \varnothing$ (`sec:intro`). -/
def HasDeltaProperty (n : ℕ) : Prop :=
  1 ≤ n ∧ (factorDiffSet n ∩ factorDiffSumSet n).Nonempty

theorem hasDeltaProperty_def (n : ℕ) :
    HasDeltaProperty n ↔ 1 ≤ n ∧ (factorDiffSet n ∩ factorDiffSumSet n).Nonempty := Iff.rfl

@[simp]
theorem not_hasDeltaProperty_zero : ¬ HasDeltaProperty 0 := fun h ↦ by
  have := h.1
  omega

/-- A triple $(x, y, z)$ is a $\Delta$-triple for $n$ when $x, y, z \mid n$,
$1 < x < y \le z < \sqrt{n}$, and $n/x - x = (n/y - y) + (n/z - z)$ (`tool:caracterizacion`). -/
def IsDeltaTriple (n x y z : ℕ) : Prop :=
  1 < x ∧ x < y ∧ y ≤ z ∧ z ^ 2 < n ∧ x ∣ n ∧ y ∣ n ∧ z ∣ n ∧
    n / x - x = (n / y - y) + (n / z - z)

theorem isDeltaTriple_def (n x y z : ℕ) :
    IsDeltaTriple n x y z ↔
      1 < x ∧ x < y ∧ y ≤ z ∧ z ^ 2 < n ∧ x ∣ n ∧ y ∣ n ∧ z ∣ n ∧
        n / x - x = (n / y - y) + (n / z - z) := Iff.rfl

/-- A $\Delta$-triple $(x, y, z)$ is duplicated when $y = z$ (`sec:tools`). -/
def IsDuplicatedDeltaTriple (n x y z : ℕ) : Prop :=
  IsDeltaTriple n x y z ∧ y = z

theorem isDuplicatedDeltaTriple_def (n x y z : ℕ) :
    IsDuplicatedDeltaTriple n x y z ↔ IsDeltaTriple n x y z ∧ y = z := Iff.rfl

/-- A $\Delta$-triple $(x, y, z)$ is generic when $y < z$ (`sec:tools`). -/
def IsGenericDeltaTriple (n x y z : ℕ) : Prop :=
  IsDeltaTriple n x y z ∧ y < z

theorem isGenericDeltaTriple_def (n x y z : ℕ) :
    IsGenericDeltaTriple n x y z ↔ IsDeltaTriple n x y z ∧ y < z := Iff.rfl

/-- An element $n \in \mathbb{N}(\Delta)$ is $\Delta$-primitive if there are no integers
$\alpha, m \ge 2$ with $n = \alpha^2 m$ and $m \in \mathbb{N}(\Delta)$ (`sec:intro`). -/
def IsDeltaPrimitive (n : ℕ) : Prop :=
  HasDeltaProperty n ∧
    ¬ ∃ α m : ℕ, 2 ≤ α ∧ 2 ≤ m ∧ n = α ^ 2 * m ∧ HasDeltaProperty m

theorem isDeltaPrimitive_def (n : ℕ) :
    IsDeltaPrimitive n ↔
      HasDeltaProperty n ∧
        ¬ ∃ α m : ℕ, 2 ≤ α ∧ 2 ≤ m ∧ n = α ^ 2 * m ∧ HasDeltaProperty m :=
  Iff.rfl

/-- The cubic family $F_1(x) = x(2x - 1)(3x - 2)$ (`tool:rescaling`). -/
@[expose] def F1 (x : ℕ) : ℕ := x * (2 * x - 1) * (3 * x - 2)

@[simp]
theorem F1_apply (x : ℕ) : F1 x = x * (2 * x - 1) * (3 * x - 2) := rfl

/-- The quartic family $n_1(t) = 3 t^2 (4 t^2 - 1)$ (`thm:F1`). -/
@[expose] def n1 (t : ℕ) : ℕ := 3 * t ^ 2 * (4 * t ^ 2 - 1)

@[simp]
theorem n1_apply (t : ℕ) : n1 t = 3 * t ^ 2 * (4 * t ^ 2 - 1) := rfl

/-- The set $\mathcal{S} = \{N \ge 1 : N^2 \in \mathbb{N}(\Delta)\}$ (`def:S`). -/
@[expose] def deltaSquareSet : Set ℕ :=
  {N : ℕ | 1 ≤ N ∧ HasDeltaProperty (N ^ 2)}

theorem deltaSquareSet_def :
    deltaSquareSet = {N : ℕ | 1 ≤ N ∧ HasDeltaProperty (N ^ 2)} := rfl

@[simp]
theorem mem_deltaSquareSet_iff {N : ℕ} :
    N ∈ deltaSquareSet ↔ 1 ≤ N ∧ HasDeltaProperty (N ^ 2) := Iff.rfl

/-- An element $N \in \mathcal{S}$ is minimal when no proper divisor $d \mid N$ ($d < N$) belongs
to $\mathcal{S}$ (`def:S`). -/
def IsMinimalInS (N : ℕ) : Prop :=
  N ∈ deltaSquareSet ∧ ∀ d : ℕ, d ∣ N → d < N → d ∉ deltaSquareSet

theorem isMinimalInS_def (N : ℕ) :
    IsMinimalInS N ↔
      N ∈ deltaSquareSet ∧ ∀ d : ℕ, d ∣ N → d < N → d ∉ deltaSquareSet :=
  Iff.rfl

/-- The set $\mathrm{Min}(\mathcal{S})$ of divisibility-minimal elements of $\mathcal{S}$
(`def:S`). -/
@[expose] def minDeltaSquareSet : Set ℕ :=
  {N : ℕ | IsMinimalInS N}

theorem minDeltaSquareSet_def : minDeltaSquareSet = {N : ℕ | IsMinimalInS N} := rfl

@[simp]
theorem mem_minDeltaSquareSet_iff {N : ℕ} :
    N ∈ minDeltaSquareSet ↔ IsMinimalInS N := Iff.rfl

/-- Auxiliary pair $(u_k, v_k)$ defining $u_k + v_k \sqrt{3} = (2 + \sqrt{3})^k$ (`sec:tools`). -/
@[expose] def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let p := pellPair k
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

@[simp]
theorem pellPair_zero : pellPair 0 = (1, 0) := rfl

@[simp]
theorem pellPair_succ (k : ℕ) :
    pellPair (k + 1) =
      (2 * (pellPair k).1 + 3 * (pellPair k).2, (pellPair k).1 + 2 * (pellPair k).2) :=
  rfl

/-- The sequence $u_k$ with $u_k + v_k\sqrt{3} = (2 + \sqrt{3})^k$ (`sec:tools`). -/
@[expose] def pellU (k : ℕ) : ℕ := (pellPair k).1

/-- The sequence $v_k$ with $u_k + v_k\sqrt{3} = (2 + \sqrt{3})^k$ (`sec:tools`). -/
@[expose] def pellV (k : ℕ) : ℕ := (pellPair k).2

@[simp]
theorem pellU_zero : pellU 0 = 1 := rfl

@[simp]
theorem pellV_zero : pellV 0 = 0 := rfl

@[simp]
theorem pellU_succ (k : ℕ) : pellU (k + 1) = 2 * pellU k + 3 * pellV k := rfl

@[simp]
theorem pellV_succ (k : ℕ) : pellV (k + 1) = pellU k + 2 * pellV k := rfl

/-- The sequence $t_k = u_k / 2$ (for odd $k$) (`sec:proof`). -/
@[expose] def pellT (k : ℕ) : ℕ := pellU k / 2

theorem pellT_def (k : ℕ) : pellT k = pellU k / 2 := rfl

/-- The sequence $N_k = 3 t_k v_k$ (for odd $k$) (`sec:proof`). -/
@[expose] def pellN (k : ℕ) : ℕ := 3 * pellT k * pellV k

theorem pellN_def (k : ℕ) : pellN k = 3 * pellT k * pellV k := rfl

/-- Auxiliary pair $(\rho_{2m+1}, \sigma_{2m+1})$ satisfying
$\rho_{2m+1} + \sigma_{2m+1}\sqrt{3} = (1 + \sqrt{3})(2 + \sqrt{3})^m$ (`lem:rho-sigma`). -/
@[expose] def rhoSigmaPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | m + 1 =>
    let p := rhoSigmaPair m
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

@[simp]
theorem rhoSigmaPair_zero : rhoSigmaPair 0 = (1, 1) := rfl

@[simp]
theorem rhoSigmaPair_succ (m : ℕ) :
    rhoSigmaPair (m + 1) =
      (2 * (rhoSigmaPair m).1 + 3 * (rhoSigmaPair m).2,
        (rhoSigmaPair m).1 + 2 * (rhoSigmaPair m).2) := rfl

/-- The sequence $\rho_k$ for odd $k$ (`lem:rho-sigma`). -/
@[expose] def rhoK (k : ℕ) : ℕ := (rhoSigmaPair ((k - 1) / 2)).1

/-- The sequence $\sigma_k$ for odd $k$ (`lem:rho-sigma`). -/
@[expose] def sigmaK (k : ℕ) : ℕ := (rhoSigmaPair ((k - 1) / 2)).2

theorem rhoK_def (k : ℕ) : rhoK k = (rhoSigmaPair ((k - 1) / 2)).1 := rfl

theorem sigmaK_def (k : ℕ) : sigmaK k = (rhoSigmaPair ((k - 1) / 2)).2 := rfl

/-- `tool:conj-squares`: There are infinitely many $\Delta$-primitive squares
(proved unconditionally in `thm:main`). -/
def DeltaPrimitiveSquaresConjecture : Prop :=
  Set.Infinite {n : ℕ | IsSquare n ∧ IsDeltaPrimitive n}

theorem deltaPrimitiveSquaresConjecture_def :
    DeltaPrimitiveSquaresConjecture ↔
      Set.Infinite {n : ℕ | IsSquare n ∧ IsDeltaPrimitive n} :=
  Iff.rfl

/-- `prob:prime-index` (universal part): Is $N_p^2$ $\Delta$-primitive for every odd prime $p$? -/
def PrimeIndexPrimitiveAllConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p → IsDeltaPrimitive ((pellN p) ^ 2)

theorem primeIndexPrimitiveAllConjecture_def :
    PrimeIndexPrimitiveAllConjecture ↔
      ∀ p : ℕ, Nat.Prime p → Odd p → IsDeltaPrimitive ((pellN p) ^ 2) := Iff.rfl

/-- `prob:prime-index` (infinitude part): Is $N_p^2$ $\Delta$-primitive for infinitely many
odd primes $p$? -/
def PrimeIndexPrimitiveInfiniteConjecture : Prop :=
  Set.Infinite {p : ℕ | Nat.Prime p ∧ Odd p ∧ IsDeltaPrimitive ((pellN p) ^ 2)}

theorem primeIndexPrimitiveInfiniteConjecture_def :
    PrimeIndexPrimitiveInfiniteConjecture ↔
      Set.Infinite {p : ℕ | Nat.Prime p ∧ Odd p ∧ IsDeltaPrimitive ((pellN p) ^ 2)} := Iff.rfl

/-- `conj:unique`: For every odd prime $p$, the only $\Delta$-triple for $N_p^2$ is
$(t_p, \rho_p^2, 3\sigma_p^2)$. -/
def UniqueTriplePrimeIndexConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p → ∀ x y z : ℕ,
    IsDeltaTriple ((pellN p) ^ 2) x y z → (x, y, z) = (pellT p, (rhoK p) ^ 2, 3 * (sigmaK p) ^ 2)

theorem uniqueTriplePrimeIndexConjecture_def :
    UniqueTriplePrimeIndexConjecture ↔
      ∀ p : ℕ, Nat.Prime p → Odd p → ∀ x y z : ℕ,
        IsDeltaTriple ((pellN p) ^ 2) x y z →
          (x, y, z) = (pellT p, (rhoK p) ^ 2, 3 * (sigmaK p) ^ 2) := Iff.rfl

/-- `prob:double`: Are there infinitely many $n$ such that both $n$ and $n^2$ are
$\Delta$-primitive? -/
def DoubleDeltaPrimitiveInfiniteConjecture : Prop :=
  Set.Infinite {n : ℕ | IsDeltaPrimitive n ∧ IsDeltaPrimitive (n ^ 2)}

theorem doubleDeltaPrimitiveInfiniteConjecture_def :
    DoubleDeltaPrimitiveInfiniteConjecture ↔
      Set.Infinite {n : ℕ | IsDeltaPrimitive n ∧ IsDeltaPrimitive (n ^ 2)} := Iff.rfl

end Papers.arxiv_2611_11574
