module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Laniewski, K. Müller, "Weak Hall's
   conjecture, approximation gains, and continued fractions", arXiv:2609.35252,
   https://arxiv.org/abs/2609.35252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_35252/README.md.
-/

public import PaperLib.NumberTheory.Diophantine.HallConjecture
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Solutions to the Mordell Equation and Their Gains

Formalizes §2 of arXiv:2609.35252 (*Weak Hall's conjecture, approximation
gains, and continued fractions* by R. Laniewski and K. Müller).

## Main declarations

* `Papers.arxiv_2609_35252.Solution`: positive integer triples $(x, y, k)$ solving
  $y^2 = x^3 + k$ with $x \ge 1$, $y \ge 1$, and $k \ne 0$.
* `Papers.arxiv_2609_35252.Solution.IsPrimitive`: primitivity condition $\gcd(x, y) = 1$.
* `Papers.arxiv_2609_35252.Solution.M`, `P`, `N`: the invariants $M = \max\{x^3, y^2\}$,
  $P = x y |k|$, and $N = \mathrm{rad}(x y |k|)$, with lower bounds $2 \le P$ and $2 \le N$.
* `Papers.arxiv_2609_35252.Solution.approxGain`, `powerGain`, `quality`, `hallExponent`: the
  approximation gain $G_a$, power gain $G_p$, quality $X = \log M / \log N$, and (for $x \ge 2$)
  Hall exponent $c = \log |k| / \log x$.
* `Papers.arxiv_2609_35252.Solution.mordellTriple`, `product_formula`, `one_le_powerGain`,
  `approxGain_le_quality`: coprime triple factorization $X = G_a G_p$ with $G_p \ge 1$ and
  $G_a \le X$.

## Source correspondence

* `arXiv:2609.35252` (`Laniewski_Muller_hall_approximation_gain_Sep28_2026`):
  * `\label{def:mordell}` (§2): `Solution`, `Solution.IsPrimitive`, `Solution.M`, `Solution.P`,
    `Solution.N`, `Solution.approxGain`, `Solution.powerGain`, `Solution.hallExponent`,
    `Solution.two_le_P`, `Solution.two_le_N`.
  * `\label{lem:mordelltriple}`, `\label{eq:product}` (§2): `Solution.pairwise_coprime`,
    `Solution.coprime_triple`, `Solution.mordellTriple`, `Solution.mordellTriple_spec`,
    `Solution.quality`, `Solution.product_formula`, `Solution.one_le_powerGain`,
    `Solution.approxGain_le_quality`.

## Formalization Notes

None.
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2609_35252

/-- Positive integer solution $(x, y, k)$ to the Mordell equation $y^2 = x^3 + k$ with
$x \ge 1$, $y \ge 1$, and $k \ne 0$. -/
@[ext]
structure Solution where
  /-- The $x$-coordinate ($x \ge 1$). -/
  x : ℤ
  /-- The $y$-coordinate ($y \ge 1$). -/
  y : ℤ
  /-- The nonzero constant term $k \ne 0$. -/
  k : ℤ
  /-- Positivity constraint $1 \le x$. -/
  hx : 1 ≤ x
  /-- Positivity constraint $1 \le y$. -/
  hy : 1 ≤ y
  /-- Nonvanishing constraint $k \ne 0$. -/
  hk : k ≠ 0
  /-- The Mordell curve equation $y^2 = x^3 + k$. -/
  eq : y ^ 2 = x ^ 3 + k

namespace Solution

/-- Characterization of the underlying Bachet–Mordell relation for a `Solution`. -/
theorem isBachetMordellPoint (s : Solution) : Int.IsBachetMordellPoint s.k s.x s.y :=
  Int.isBachetMordellPoint_iff.2 s.eq

/-- Strict positivity of `s.x`. -/
theorem x_pos (s : Solution) : 0 < s.x := by
  have := s.hx
  omega

/-- Strict positivity of `s.y`. -/
theorem y_pos (s : Solution) : 0 < s.y := by
  have := s.hy
  omega

/-- Strict positivity of `|s.k|`. -/
theorem abs_k_pos (s : Solution) : 0 < |s.k| :=
  abs_pos.mpr s.hk

/-- Positivity `1 ≤ |s.k|`. -/
theorem one_le_abs_k (s : Solution) : 1 ≤ |s.k| :=
  Int.one_le_abs s.hk

/-- A solution $(x, y, k)$ is *primitive* when $\gcd(x, y) = 1$. -/
def IsPrimitive (s : Solution) : Prop :=
  Int.gcd s.x s.y = 1

/-- Definitional unfolding of `Solution.IsPrimitive`. -/
theorem isPrimitive_def (s : Solution) : s.IsPrimitive = (Int.gcd s.x s.y = 1) := (rfl)

/-- Characterization of `Solution.IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff {s : Solution} : s.IsPrimitive ↔ Int.gcd s.x s.y = 1 := (Iff.rfl)

/-- Primitivity in `IsCoprime` form. -/
theorem IsPrimitive.isCoprime_xy {s : Solution} (hs : s.IsPrimitive) : IsCoprime s.x s.y :=
  Int.isCoprime_iff_gcd_eq_one.2 (isPrimitive_iff.1 hs)

/-- The invariant $M = \max\{x^3, y^2\} \in \mathbb{N}$ of a solution. -/
def M (s : Solution) : ℕ :=
  max (s.x.natAbs ^ 3) (s.y.natAbs ^ 2)

/-- Definitional unfolding of `Solution.M`. -/
theorem M_def (s : Solution) : s.M = max (s.x.natAbs ^ 3) (s.y.natAbs ^ 2) := (rfl)

/-- Real/integer form of `s.M`: `(s.M : ℤ) = max (s.x ^ 3) (s.y ^ 2)`. -/
@[simp, grind =]
theorem M_coe_int (s : Solution) : (s.M : ℤ) = max (s.x ^ 3) (s.y ^ 2) := by
  rw [M_def]
  push_cast
  rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le]

/-- Lower bound `x^3 ≤ M`. -/
theorem x_pow_three_le_M (s : Solution) : s.x ^ 3 ≤ (s.M : ℤ) := by
  rw [M_coe_int]
  exact le_max_left _ _

/-- Lower bound `y^2 ≤ M`. -/
theorem y_sq_le_M (s : Solution) : s.y ^ 2 ≤ (s.M : ℤ) := by
  rw [M_coe_int]
  exact le_max_right _ _

/-- Strict upper bound `|k| < M`. -/
theorem abs_k_lt_M (s : Solution) : |s.k| < (s.M : ℤ) := by
  rw [M_coe_int]
  have hx3 : 0 < s.x ^ 3 := pow_pos s.x_pos 3
  have hy2 : 0 < s.y ^ 2 := pow_pos s.y_pos 2
  have hk_eq : s.k = s.y ^ 2 - s.x ^ 3 := by linarith [s.eq]
  rw [hk_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have hxm : s.x ^ 3 ≤ max (s.x ^ 3) (s.y ^ 2) := le_max_left _ _
    linarith
  · have hym : s.y ^ 2 ≤ max (s.x ^ 3) (s.y ^ 2) := le_max_right _ _
    linarith

/-- Lower bound `2 ≤ M` (since `1 ≤ |k| < M`). -/
theorem two_le_M (s : Solution) : 2 ≤ s.M := by
  have h1 : 1 ≤ |s.k| := s.one_le_abs_k
  have hlt : |s.k| < (s.M : ℤ) := s.abs_k_lt_M
  omega

/-- The denominator product $P = x y |k| \in \mathbb{N}$ of a solution. -/
def P (s : Solution) : ℕ :=
  s.x.natAbs * s.y.natAbs * s.k.natAbs

/-- Definitional unfolding of `Solution.P`. -/
theorem P_def (s : Solution) : s.P = s.x.natAbs * s.y.natAbs * s.k.natAbs := (rfl)

/-- Integer cast formula `(s.P : ℤ) = s.x * s.y * |s.k|`. -/
@[simp, grind =]
theorem P_coe_int (s : Solution) : (s.P : ℤ) = s.x * s.y * |s.k| := by
  rw [P_def]
  push_cast
  rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le]

/-- Lower bound `2 ≤ P`: if `x = y = 1`, then `k = y^2 - x^3 = 0`, contradicting `k ≠ 0`. -/
theorem two_le_P (s : Solution) : 2 ≤ s.P := by
  by_contra hlt
  have hx1 : 1 ≤ s.x.natAbs := by
    have := s.hx
    omega
  have hy1 : 1 ≤ s.y.natAbs := by
    have := s.hy
    omega
  have hk1 : 1 ≤ s.k.natAbs := Int.natAbs_pos.2 s.hk
  have hP1 : s.P = 1 := by
    have hge : 1 ≤ s.P := by
      rw [P_def]
      exact Nat.mul_pos (Nat.mul_pos hx1 hy1) hk1
    omega
  rw [P_def] at hP1
  have hxy_eq1 : s.x.natAbs * s.y.natAbs = 1 := by
    nlinarith [hk1]
  have hx_eq1 : s.x.natAbs = 1 := by nlinarith [hx1, hy1]
  have hy_eq1 : s.y.natAbs = 1 := by nlinarith [hx1, hy1]
  have hxZ : s.x = 1 := by
    have := s.hx
    omega
  have hyZ : s.y = 1 := by
    have := s.hy
    omega
  have hk0 : s.k = 0 := by
    have heq := s.eq
    rw [hxZ, hyZ] at heq
    linarith
  exact s.hk hk0

/-- Positivity `0 < Real.log s.P`. -/
theorem log_P_pos (s : Solution) : 0 < Real.log (s.P : ℝ) :=
  Real.log_pos (by exact_mod_cast (by have := s.two_le_P; omega : 1 < s.P))

/-- The radical $N = \mathrm{rad}(x y |k|) \in \mathbb{N}$ of a solution. -/
noncomputable def N (s : Solution) : ℕ :=
  radical s.P

/-- Definitional unfolding of `Solution.N`. -/
theorem N_def (s : Solution) : s.N = radical s.P := (rfl)

/-- Lower bound `N ≤ P`, since `P ≥ 2 > 0`. -/
theorem N_le_P (s : Solution) : s.N ≤ s.P := by
  rw [N_def]
  exact Nat.le_of_dvd (by have := s.two_le_P; omega) radical_dvd_self

/-- Lower bound `2 ≤ N`: if `N = 1`, then `x y |k|` has no prime factors, forcing `x y |k| = 1`,
contradicting `P ≥ 2`. -/
theorem two_le_N (s : Solution) : 2 ≤ s.N := by
  have hP2 : 2 ≤ s.P := s.two_le_P
  have hNpos : 1 ≤ s.N := by
    rw [N_def]
    exact Nat.radical_pos s.P
  by_contra hlt
  have hN1 : s.N = 1 := by omega
  rw [N_def] at hN1
  have hP1 : s.P = 1 := by
    by_contra hne
    have hgt1 : 1 < s.P := by omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
    have hpdvd : p ∣ radical s.P :=
      Nat.dvd_of_mem_primeFactors
        ((Nat.primeFactors_radical s.P).symm ▸ Nat.mem_primeFactors.2 ⟨hp, hdvd, by omega⟩)
    rw [hN1] at hpdvd
    exact hp.not_dvd_one hpdvd
  omega

/-- Positivity `0 < Real.log s.N`. -/
theorem log_N_pos (s : Solution) : 0 < Real.log (s.N : ℝ) :=
  Real.log_pos (by exact_mod_cast (by have := s.two_le_N; omega : 1 < s.N))

/-- The approximation gain $G_a = \log M / \log P$ of a solution. -/
noncomputable def approxGain (s : Solution) : ℝ :=
  Real.log (s.M : ℝ) / Real.log (s.P : ℝ)

/-- Definitional unfolding of `Solution.approxGain`. -/
theorem approxGain_def (s : Solution) :
    s.approxGain = Real.log (s.M : ℝ) / Real.log (s.P : ℝ) := (rfl)

/-- Positivity `0 < s.approxGain`. -/
theorem approxGain_pos (s : Solution) : 0 < s.approxGain := by
  rw [approxGain_def]
  exact div_pos (Real.log_pos (by exact_mod_cast (by have := s.two_le_M; omega : 1 < s.M)))
    s.log_P_pos

/-- The power gain $G_p = \log P / \log N$ of a solution. -/
noncomputable def powerGain (s : Solution) : ℝ :=
  Real.log (s.P : ℝ) / Real.log (s.N : ℝ)

/-- Definitional unfolding of `Solution.powerGain`. -/
theorem powerGain_def (s : Solution) :
    s.powerGain = Real.log (s.P : ℝ) / Real.log (s.N : ℝ) := (rfl)

/-- Inequality `1 ≤ s.powerGain`, since `2 ≤ N ≤ P`. -/
theorem one_le_powerGain (s : Solution) : 1 ≤ s.powerGain := by
  rw [powerGain_def, one_le_div s.log_N_pos]
  exact Real.log_le_log (by exact_mod_cast (by have := s.two_le_N; omega : 0 < s.N))
    (by exact_mod_cast s.N_le_P)

/-- The Hall exponent $c = \log |k| / \log x$ of a solution, guarded on the explicit domain
hypothesis $2 \le x$ so $\log x > 0$. -/
noncomputable def hallExponent (s : Solution) (_hx : 2 ≤ s.x) : ℝ :=
  Real.log ((|s.k| : ℤ) : ℝ) / Real.log (s.x : ℝ)

/-- Definitional unfolding of `Solution.hallExponent`. -/
theorem hallExponent_def (s : Solution) (hx : 2 ≤ s.x) :
    s.hallExponent hx = Real.log ((|s.k| : ℤ) : ℝ) / Real.log (s.x : ℝ) := (rfl)

/-- Nonnegativity `0 ≤ s.hallExponent hx`. -/
theorem hallExponent_nonneg (s : Solution) (hx : 2 ≤ s.x) : 0 ≤ s.hallExponent hx := by
  rw [hallExponent_def]
  have hlogk : 0 ≤ Real.log ((|s.k| : ℤ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast s.one_le_abs_k)
  have hlogx : 0 < Real.log (s.x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s.x))
  exact div_nonneg hlogk hlogx.le

/-- The quality $X = \log M / \log N$ of the associated triple $(x^3, |k|, y^2)$. -/
noncomputable def quality (s : Solution) : ℝ :=
  Real.log (s.M : ℝ) / Real.log (s.N : ℝ)

/-- Definitional unfolding of `Solution.quality`. -/
theorem quality_def (s : Solution) :
    s.quality = Real.log (s.M : ℝ) / Real.log (s.N : ℝ) := (rfl)

/-- Positivity `0 < s.quality`. -/
theorem quality_pos (s : Solution) : 0 < s.quality := by
  rw [quality_def]
  exact div_pos (Real.log_pos (by exact_mod_cast (by have := s.two_le_M; omega : 1 < s.M)))
    s.log_N_pos

/-- Factorization `X = G_a * G_p`. -/
theorem product_formula (s : Solution) : s.quality = s.approxGain * s.powerGain := by
  rw [quality_def, approxGain_def, powerGain_def]
  have hP : Real.log (s.P : ℝ) ≠ 0 := s.log_P_pos.ne'
  field_simp

/-- Approximation gain never exceeds quality: `G_a ≤ X`. -/
theorem approxGain_le_quality (s : Solution) : s.approxGain ≤ s.quality := by
  rw [product_formula]
  exact le_mul_of_one_le_right s.approxGain_pos.le s.one_le_powerGain

/-- For a primitive solution ($\gcd(x, y) = 1$), the three integers $x$, $y$, and $k$ are pairwise
coprime. -/
theorem pairwise_coprime {s : Solution} (hs : s.IsPrimitive) :
    IsCoprime s.x s.y ∧ IsCoprime s.x s.k ∧ IsCoprime s.y s.k := by
  have hxy : IsCoprime s.x s.y := hs.isCoprime_xy
  refine ⟨hxy, ?_, ?_⟩
  · have hx_y2 : IsCoprime s.x (s.y ^ 2) := hxy.pow_right
    have hk_eq : s.k = s.y ^ 2 + s.x * (-s.x ^ 2) := by linarith [s.eq]
    rw [hk_eq]
    exact hx_y2.add_mul_left_right (-s.x ^ 2)
  · have hy_x3 : IsCoprime s.y (s.x ^ 3) := hxy.symm.pow_right
    have hk_eq : s.k = -s.x ^ 3 + s.y * s.y := by linarith [s.eq]
    rw [hk_eq]
    exact (hy_x3.neg_right).add_mul_left_right s.y

/-- For a primitive solution, the terms $x^3$, $|k|$, and $y^2$ are pairwise coprime natural
numbers, with one equal to the sum of the other two, largest term $M$, and product radical $N$. -/
theorem coprime_triple {s : Solution} (hs : s.IsPrimitive) :
    Nat.Coprime (s.x.natAbs ^ 3) s.k.natAbs ∧
      Nat.Coprime (s.x.natAbs ^ 3) (s.y.natAbs ^ 2) ∧
      Nat.Coprime s.k.natAbs (s.y.natAbs ^ 2) ∧
      (if 0 < s.k then s.x.natAbs ^ 3 + s.k.natAbs = s.y.natAbs ^ 2
        else s.y.natAbs ^ 2 + s.k.natAbs = s.x.natAbs ^ 3) ∧
      max (max (s.x.natAbs ^ 3) s.k.natAbs) (s.y.natAbs ^ 2) = s.M ∧
      radical (s.x.natAbs ^ 3 * s.k.natAbs * s.y.natAbs ^ 2) = s.N := by
  obtain ⟨hxy, hxk, hyk⟩ := pairwise_coprime hs
  have hxyn : Nat.Coprime s.x.natAbs s.y.natAbs := Int.isCoprime_iff_nat_coprime.1 hxy
  have hxkn : Nat.Coprime s.x.natAbs s.k.natAbs := Int.isCoprime_iff_nat_coprime.1 hxk
  have hykn : Nat.Coprime s.y.natAbs s.k.natAbs := Int.isCoprime_iff_nat_coprime.1 hyk
  refine ⟨hxkn.pow_left 3, (hxyn.pow_left 3).pow_right 2, (hykn.pow_left 2).symm, ?_, ?_, ?_⟩
  · split_ifs with hkpos
    · zify
      rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le, abs_of_pos hkpos]
      linarith [s.eq]
    · have hkneg : s.k ≤ 0 := le_of_not_gt hkpos
      zify
      rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le, abs_of_nonpos hkneg]
      linarith [s.eq]
  · rw [M_def]
    have hlt : s.k.natAbs < max (s.x.natAbs ^ 3) (s.y.natAbs ^ 2) := by
      have hk_le := s.abs_k_lt_M
      zify
      rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le]
      rwa [M_coe_int] at hk_le
    rw [max_comm (s.x.natAbs ^ 3) s.k.natAbs, max_assoc]
    exact max_eq_right hlt.le
  · rw [N_def, P_def]
    have hrad : radical (s.x.natAbs ^ 3 * s.k.natAbs * s.y.natAbs ^ 2) =
        radical (s.x.natAbs * s.y.natAbs * s.k.natAbs) := by
      refine Nat.dvd_antisymm ?_ ?_
      · have hne : (s.x.natAbs * s.y.natAbs * s.k.natAbs) ^ 3 ≠ 0 := by
          have := s.two_le_P
          rw [← P_def]
          positivity
        have hdvd : s.x.natAbs ^ 3 * s.k.natAbs * s.y.natAbs ^ 2 ∣
            (s.x.natAbs * s.y.natAbs * s.k.natAbs) ^ 3 := by
          refine ⟨s.y.natAbs * s.k.natAbs ^ 2, ?_⟩
          ring
        simpa [radical_pow _ (by norm_num : 3 ≠ 0)] using radical_dvd_radical hdvd hne
      · have hne : s.x.natAbs ^ 3 * s.k.natAbs * s.y.natAbs ^ 2 ≠ 0 := by
          have hx0 : s.x.natAbs ≠ 0 := Int.natAbs_ne_zero.2 s.x_pos.ne'
          have hy0 : s.y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 s.y_pos.ne'
          have hk0 : s.k.natAbs ≠ 0 := Int.natAbs_ne_zero.2 s.hk
          positivity
        have hdvd : s.x.natAbs * s.y.natAbs * s.k.natAbs ∣
            s.x.natAbs ^ 3 * s.k.natAbs * s.y.natAbs ^ 2 := by
          refine ⟨s.x.natAbs ^ 2 * s.y.natAbs, ?_⟩
          ring
        exact radical_dvd_radical hdvd hne
    exact hrad

/-- The standard $(a, b, c)$ positive coprime triple associated to a primitive solution
$(x, y, k)$, ordered so $a + b = c$. -/
def mordellTriple (s : Solution) : ℕ × ℕ × ℕ :=
  if 0 < s.k then (s.x.natAbs ^ 3, s.k.natAbs, s.y.natAbs ^ 2)
  else (s.y.natAbs ^ 2, s.k.natAbs, s.x.natAbs ^ 3)

/-- Unfolding `mordellTriple` when `0 < s.k`. -/
@[simp]
theorem mordellTriple_of_pos {s : Solution} (hk : 0 < s.k) :
    s.mordellTriple = (s.x.natAbs ^ 3, s.k.natAbs, s.y.natAbs ^ 2) := by
  simp [mordellTriple, hk]

/-- Unfolding `mordellTriple` when `s.k < 0`. -/
@[simp]
theorem mordellTriple_of_neg {s : Solution} (hk : s.k < 0) :
    s.mordellTriple = (s.y.natAbs ^ 2, s.k.natAbs, s.x.natAbs ^ 3) := by
  have hk' : ¬ 0 < s.k := not_lt_of_gt hk
  simp [mordellTriple, hk']

/-- The associated `mordellTriple` of a primitive solution is a positive coprime triple
satisfying `a + b = c`, largest entry `c = M`, and radical `rad(a b c) = N`. -/
theorem mordellTriple_spec {s : Solution} (hs : s.IsPrimitive) :
    let t := s.mordellTriple
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
      t.2.2 = s.M ∧ radical (t.1 * t.2.1 * t.2.2) = s.N := by
  obtain ⟨hxk, hxy, hyk, hsum, -, hrad⟩ := coprime_triple hs
  have hxpos : 0 < s.x.natAbs ^ 3 := pow_pos (Int.natAbs_pos.2 s.x_pos.ne') 3
  have hypos : 0 < s.y.natAbs ^ 2 := pow_pos (Int.natAbs_pos.2 s.y_pos.ne') 2
  have hkpos : 0 < s.k.natAbs := Int.natAbs_pos.2 s.hk
  by_cases hkp : 0 < s.k
  · rw [mordellTriple_of_pos hkp]
    simp only [hkp, ↓reduceIte] at hsum
    have hM : s.y.natAbs ^ 2 = s.M := by
      rw [M_def]
      refine (max_eq_right ?_).symm
      zify
      rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le]
      linarith [s.eq]
    exact ⟨hxpos, hkpos, hypos, hxk, hsum, hM, hrad⟩
  · have hkn : s.k < 0 := lt_of_le_of_ne (le_of_not_gt hkp) s.hk
    rw [mordellTriple_of_neg hkn]
    simp only [hkp, ↓reduceIte] at hsum
    have hM : s.x.natAbs ^ 3 = s.M := by
      rw [M_def]
      refine (max_eq_left ?_).symm
      zify
      rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le]
      linarith [s.eq]
    have hmul : s.y.natAbs ^ 2 * s.k.natAbs * s.x.natAbs ^ 3 =
        s.x.natAbs ^ 3 * s.k.natAbs * s.y.natAbs ^ 2 := by ring
    exact ⟨hypos, hkpos, hxpos, hyk.symm, hsum, hM, hmul ▸ hrad⟩

/-- Non-degenerate intended-domain witness: $(2, 3, 1)$ is a primitive solution with $M = 9$,
$P = 6$, and $N = 6$. -/
def sol_two_three_one : Solution where
  x := 2
  y := 3
  k := 1
  hx := by decide
  hy := by decide
  hk := by decide
  eq := by decide

/-- Primitivity and invariants for the witness $(2, 3, 1)$. -/
theorem sol_two_three_one_spec :
    sol_two_three_one.IsPrimitive ∧ sol_two_three_one.M = 9 ∧
      sol_two_three_one.P = 6 ∧ sol_two_three_one.N = 6 := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · rw [isPrimitive_iff]
    decide
  · rw [N_def, show sol_two_three_one.P = 2 * 3 by decide,
      UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp (by decide)),
      UniqueFactorizationMonoid.radical_of_prime (Nat.prime_two.prime),
      UniqueFactorizationMonoid.radical_of_prime (Nat.prime_three.prime)]
    decide

end Solution

end Papers.arxiv_2609_35252

end
