module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Papers.arxiv_2607_17102.AsymptoticLemmas
public import Papers.arxiv_2607_17102.DiagonalSeries

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dominant Singularity $\zeta$ and Asymptotics of $G_0$ (`arXiv:2607.17102v1`, Section 5)

This module formalizes Section 5 ("The Coefficients of $G_0$") of Steven E. Landsburg,
*Some Integer Sequences Arising From Game Theory* (`arXiv:2607.17102v1`,
`vercounts-arxiv.tex`). It defines the dominant singularity
$\zeta \in (0, 1)$ as the unique positive root of $1 - 3y - y^2 - y^3 = 0$, proves that $\zeta$
is the unique root of $Q(y) = (1 - y)(1 - 3y - y^2 - y^3)$ of smallest modulus with
$\zeta^{-1} \approx 3.38298$, establishes the analyticity of $\sqrt{R(y)}$ for
$R(y) = Q(y) / (1 - y / \zeta)$ on the disk $\lvert y \rvert < 1 / 2$ of radius strictly greater
than $\zeta$ (Lemma 5.2), and derives the asymptotic expansion and equivalence for the main
diagonal $t$-numbers $g(0, n)$ (Theorem 5.3).

## Main declarations

- `Papers.«arxiv-2607.17102».zetaCubic`, `Papers.«arxiv-2607.17102».existsUnique_zeta`,
  `Papers.«arxiv-2607.17102».zeta`:
  the cubic factor $1 - 3y - y^2 - y^3$, unique existence of its positive root, and $\zeta$.
- `Papers.«arxiv-2607.17102».zeta_pos`, `Papers.«arxiv-2607.17102».zeta_lt_one`,
  `Papers.«arxiv-2607.17102».zeta_spec`, `Papers.«arxiv-2607.17102».zeta_pow_three`,
  `Papers.«arxiv-2607.17102».zeta_gt`, `Papers.«arxiv-2607.17102».zeta_lt`,
  `Papers.«arxiv-2607.17102».zeta_inv_gt`, `Papers.«arxiv-2607.17102».zeta_inv_lt`,
  `Papers.«arxiv-2607.17102».zeta_smallest_root_qPoly`:
  defining identities, numerical brackets, and minimal-modulus characterization of $\zeta$.
- `Papers.«arxiv-2607.17102».rPoly`, `Papers.«arxiv-2607.17102».rSqrt`,
  `Papers.«arxiv-2607.17102».qPoly_eq_one_sub_div_zeta_mul_rPoly`,
  `Papers.«arxiv-2607.17102».rPoly_zeta`, `Papers.«arxiv-2607.17102».rSqrt_zeta`:
  quotient polynomial $R(y) = Q(y) / (1 - y / \zeta)$, its principal square root $\sqrt{R(y)}$,
  and the exact evaluation $\sqrt{R(\zeta)} = 2 \zeta \sqrt{2 + \zeta}$.
- `Papers.«arxiv-2607.17102».analyticOnNhd_rSqrt`,
  `Papers.«arxiv-2607.17102».differentiableOn_rSqrt`,
  `Papers.«arxiv-2607.17102».sBranch_eq_rSqrt_mul`,
  `Papers.«arxiv-2607.17102».diagG0Phi`, `Papers.«arxiv-2607.17102».diagG0Seq`,
  `Papers.«arxiv-2607.17102».hasSum_diagG0Seq_zeta`:
  analyticity of $\sqrt{R}$ on `Metric.ball 0 (1 / 2)` (Lemma 5.2) and the power series
  representation of $y G_0(y) + 1 = (1 - y) / \sqrt{R(y)} (1 - y / \zeta)^{-1/2}$ on
  `Metric.ball 0 zeta`.
- `Papers.«arxiv-2607.17102».c1Const`, `Papers.«arxiv-2607.17102».c2Const`:
  Notation 5.1 constants $C_1 \approx 2.660$ and $C_2 = C_1 / \sqrt{\pi} \approx 1.501$.
- `Papers.«arxiv-2607.17102».gDiag_zero_isBigO`,
  `Papers.«arxiv-2607.17102».gDiag_zero_isEquivalent`:
  Theorem 5.3(a)–(b) asymptotic expansion and equivalence for $g(0, n)$.

## Source correspondence

All references point to `vercounts-arxiv.tex`, Section 5
(`\newsec{The Coefficients of $G_0$}`, lines 410–466):
- **Notation 5.1** (lines 416–430): `Papers.«arxiv-2607.17102».zetaCubic`,
  `Papers.«arxiv-2607.17102».existsUnique_zeta`, `Papers.«arxiv-2607.17102».zeta`,
  `Papers.«arxiv-2607.17102».zeta_smallest_root_qPoly`, `Papers.«arxiv-2607.17102».rPoly`,
  `Papers.«arxiv-2607.17102».rSqrt`, `Papers.«arxiv-2607.17102».c1Const`,
  `Papers.«arxiv-2607.17102».c2Const`.
- **Lemma 5.2** (lines 433–438): `Papers.«arxiv-2607.17102».analyticOnNhd_rSqrt`,
  `Papers.«arxiv-2607.17102».differentiableOn_rSqrt`.
- **Theorem 5.3** (lines 444–465): `Papers.«arxiv-2607.17102».gDiag_zero_isBigO`,
  `Papers.«arxiv-2607.17102».gDiag_zero_isEquivalent`.

-/

@[expose] public section

open scoped Asymptotics Topology Real

namespace Papers.arxiv_2607_17102

/-! ### Dominant singularity $\zeta$ (Notation 5.1) -/

/-- The cubic factor $1 - 3y - y^2 - y^3$ of $Q(y) = (1 - y)(1 - 3y - y^2 - y^3)$
whose unique positive root is the dominant singularity $\zeta$. -/
def zetaCubic (y : ℝ) : ℝ := 1 - 3 * y - y ^ 2 - y ^ 3

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».zetaCubic`. -/
theorem zetaCubic_def (y : ℝ) : zetaCubic y = 1 - 3 * y - y ^ 2 - y ^ 3 := rfl

private lemma strictAntiOn_zetaCubic : StrictAntiOn zetaCubic (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [zetaCubic_def, zetaCubic_def]
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have hdiff : (1 - 3 * x - x ^ 2 - x ^ 3) - (1 - 3 * y - y ^ 2 - y ^ 3) =
      (y - x) * (3 + (x + y) + (x ^ 2 + x * y + y ^ 2)) := by ring
  have hpos : 0 < (y - x) * (3 + (x + y) + (x ^ 2 + x * y + y ^ 2)) := by
    have h1 : 0 < y - x := sub_pos.2 hxy
    have h2 : 0 < 3 + (x + y) + (x ^ 2 + x * y + y ^ 2) := by nlinarith
    exact mul_pos h1 h2
  linarith

private lemma zetaCubic_lower_pos : 0 < zetaCubic 0.2955977 := by
  rw [zetaCubic_def]
  norm_num

private lemma zetaCubic_upper_neg : zetaCubic 0.2955978 < 0 := by
  rw [zetaCubic_def]
  norm_num

/-- Unique existence of the positive root $\zeta \in (0, 1)$ of `zetaCubic y = 0`. -/
theorem existsUnique_zeta : ∃! y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ zetaCubic y = 0 := by
  have hab : (0.2955977 : ℝ) ≤ 0.2955978 := by norm_num
  have hcont : ContinuousOn zetaCubic (Set.Icc (0.2955977 : ℝ) 0.2955978) := by
    unfold zetaCubic
    fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (zetaCubic 0.2955978) (zetaCubic 0.2955977) :=
    ⟨zetaCubic_upper_neg.le, zetaCubic_lower_pos.le⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc' hab hcont h0
  have hy₀_lo : (0.2955977 : ℝ) ≤ y₀ := hy₀_mem.1
  have hy₀_hi : y₀ ≤ 0.2955978 := hy₀_mem.2
  refine ⟨y₀, ⟨⟨by linarith, by linarith⟩, hy₀_eq⟩, ?_⟩
  intro y hy
  have hy_nonneg : y ∈ Set.Ici (0 : ℝ) := hy.1.1.le
  have hy₀_nonneg : y₀ ∈ Set.Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ y₀
    linarith
  exact strictAntiOn_zetaCubic.injOn hy_nonneg hy₀_nonneg (hy.2.trans hy₀_eq.symm)

/-- The dominant singularity $\zeta \in (0, 1)$, defined as the unique root in $(0, 1)$ of
$1 - 3y - y^2 - y^3 = 0$. -/
noncomputable def zeta : ℝ := Classical.choose existsUnique_zeta.exists

/-- Membership of `Papers.«arxiv-2607.17102».zeta` in `(0, 1)`. -/
theorem zeta_mem_Ioo : zeta ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_zeta.exists).1

/-- Strict positivity $0 < \zeta$. -/
theorem zeta_pos : 0 < zeta := zeta_mem_Ioo.1

/-- Strict upper bound $\zeta < 1$. -/
theorem zeta_lt_one : zeta < 1 := zeta_mem_Ioo.2

/-- Defining cubic equation $1 - 3\zeta - \zeta^2 - \zeta^3 = 0$ for `zeta`. -/
theorem zeta_spec : 1 - 3 * zeta - zeta ^ 2 - zeta ^ 3 = 0 :=
  (Classical.choose_spec existsUnique_zeta.exists).2

/-- Uniqueness characterization of `Papers.«arxiv-2607.17102».zeta` on `(0, 1)`. -/
theorem zeta_eq_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : zetaCubic y = 0) :
    y = zeta :=
  existsUnique_zeta.unique ⟨hy, hz⟩ ⟨zeta_mem_Ioo, zeta_spec⟩

/-- Cubic reduction identity $\zeta^3 = 1 - 3\zeta - \zeta^2$. -/
theorem zeta_pow_three : zeta ^ 3 = 1 - 3 * zeta - zeta ^ 2 := by
  linarith [zeta_spec]

/-- Tight lower bound $0.2955977 < \zeta$. -/
theorem zeta_gt : (0.2955977 : ℝ) < zeta := by
  by_contra h
  push Not at h
  have hle : zetaCubic 0.2955977 ≤ zetaCubic zeta :=
    strictAntiOn_zetaCubic.antitoneOn zeta_pos.le (by norm_num) h
  have h0 : zetaCubic zeta = 0 := zeta_spec
  linarith [zetaCubic_lower_pos]

/-- Tight upper bound $\zeta < 0.2955978$. -/
theorem zeta_lt : zeta < 0.2955978 := by
  by_contra h
  push Not at h
  have hle : zetaCubic zeta ≤ zetaCubic 0.2955978 :=
    strictAntiOn_zetaCubic.antitoneOn (by norm_num) zeta_pos.le h
  have h0 : zetaCubic zeta = 0 := zeta_spec
  linarith [zetaCubic_upper_neg]

/-- Upper bound $\zeta < 1 / 3$. -/
theorem zeta_lt_one_third : zeta < 1 / 3 := by linarith [zeta_lt]

/-- Upper bound $\zeta < 1 / 2$. -/
theorem zeta_lt_half : zeta < 1 / 2 := by linarith [zeta_lt]

/-- Lower bound $1 / 5 < \zeta$. -/
theorem one_fifth_lt_zeta : (1 / 5 : ℝ) < zeta := by linarith [zeta_gt]

/-- Lower bound $3.38297 < \zeta^{-1}$. -/
theorem zeta_inv_gt : (3.38297 : ℝ) < zeta⁻¹ := by
  rw [← one_div]
  refine (lt_div_iff₀ zeta_pos).2 ?_
  linarith [zeta_lt]

/-- Upper bound $\zeta^{-1} < 3.38299$. -/
theorem zeta_inv_lt : zeta⁻¹ < 3.38299 := by
  rw [← one_div]
  refine (div_lt_iff₀ zeta_pos).2 ?_
  linarith [zeta_gt]

/-- Factorization $Q(z) = (1 - z)(1 - 3z - z^2 - z^3)$ in `ℂ`. -/
theorem qPoly_eq_one_sub_mul_cubic (z : ℂ) :
    qPoly z = (1 - z) * (1 - 3 * z - z ^ 2 - z ^ 3) := by
  rw [qPoly_def]
  ring

/-- Minimal-modulus characterization: $\zeta$ is the unique root of $Q(y)$ closest to the
origin; every root $z \in \mathbb{C}$ of $Q(z) = 0$ either equals $\zeta$ or satisfies
$\zeta < \lVert z \rVert$. -/
theorem zeta_smallest_root_qPoly {z : ℂ} (hz : qPoly z = 0) :
    z = (zeta : ℂ) ∨ zeta < ‖z‖ := by
  rw [qPoly_eq_one_sub_mul_cubic, mul_eq_zero] at hz
  rcases hz with h1 | hcub
  · right
    have hz1 : z = 1 := (sub_eq_zero.1 h1).symm
    rw [hz1, norm_one]
    exact zeta_lt_one
  · have hsum1 : 3 * z + z ^ 2 + z ^ 3 = 1 := by linear_combination -hcub
    have hnorm_ge : zeta ≤ ‖z‖ := by
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ ‖z‖ := norm_nonneg z
      have h1 : 1 ≤ 3 * ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 := by
        calc
          (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖3 * z + z ^ 2 + z ^ 3‖ := by rw [hsum1]
          _ ≤ ‖3 * z + z ^ 2‖ + ‖z ^ 3‖ := norm_add_le _ _
          _ ≤ (‖3 * z‖ + ‖z ^ 2‖) + ‖z ^ 3‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = 3 * ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 := by simp [norm_pow]
      have hp2 : ‖z‖ ^ 2 < zeta ^ 2 := pow_lt_pow_left₀ hlt hnn (by norm_num)
      have hp3 : ‖z‖ ^ 3 < zeta ^ 3 := pow_lt_pow_left₀ hlt hnn (by norm_num)
      have h2 : 3 * ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 < 3 * zeta + zeta ^ 2 + zeta ^ 3 := by
        linarith
      have hzeta1 : 3 * zeta + zeta ^ 2 + zeta ^ 3 = 1 := by linarith [zeta_spec]
      exact lt_irrefl (1 : ℝ) (h1.trans_lt (h2.trans_eq hzeta1))
    rcases lt_or_eq_of_le hnorm_ge with hgt | heq
    · exact Or.inr hgt
    · left
      have hre_sum : 3 * z.re + (z ^ 2).re + (z ^ 3).re = 1 := by
        have hre := congrArg Complex.re hsum1
        simpa [Complex.add_re] using hre
      have hle1 : z.re ≤ zeta := by
        rw [heq]
        exact Complex.re_le_norm z
      have hle2 : (z ^ 2).re ≤ zeta ^ 2 := by
        calc
          (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm _
          _ = ‖z‖ ^ 2 := norm_pow z 2
          _ = zeta ^ 2 := by rw [← heq]
      have hle3 : (z ^ 3).re ≤ zeta ^ 3 := by
        calc
          (z ^ 3).re ≤ ‖z ^ 3‖ := Complex.re_le_norm _
          _ = ‖z‖ ^ 3 := norm_pow z 3
          _ = zeta ^ 3 := by rw [← heq]
      have hzeta1 : 3 * zeta + zeta ^ 2 + zeta ^ 3 = 1 := by linarith [zeta_spec]
      have hre_eq : z.re = zeta := by linarith
      have hnormSq : z.re ^ 2 + z.im ^ 2 = zeta ^ 2 := by
        have hsq := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, ← heq, ← sq, ← sq] at hsq
        exact hsq
      have him_sq : z.im ^ 2 = 0 := by
        rw [hre_eq] at hnormSq
        linarith
      have him_eq : z.im = 0 := sq_eq_zero_iff.1 him_sq
      exact Complex.ext hre_eq him_eq

/-! ### Quotient polynomial $R(y) = Q(y) / (1 - y / \zeta)$ and its square root (Lemma 5.2) -/

/-- Quotient polynomial $R(y) = Q(y) / (1 - y / \zeta) = (1 - y)(1 + \zeta(1 + \zeta)y +
\zeta y^2)$. -/
noncomputable def rPoly (y : ℂ) : ℂ :=
  (1 - y) * (1 + (zeta : ℂ) * (1 + (zeta : ℂ)) * y + (zeta : ℂ) * y ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».rPoly`. -/
theorem rPoly_def (y : ℂ) :
    rPoly y = (1 - y) * (1 + (zeta : ℂ) * (1 + (zeta : ℂ)) * y + (zeta : ℂ) * y ^ 2) := rfl

/-- Exact polynomial factorization $Q(y) = (1 - y / \zeta) R(y)$ in `ℂ`. -/
theorem qPoly_eq_one_sub_div_zeta_mul_rPoly (y : ℂ) :
    qPoly y = (1 - y / (zeta : ℂ)) * rPoly y := by
  have hζ0 : (zeta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 zeta_pos.ne'
  have hcub : (1 : ℂ) - 3 * (zeta : ℂ) - (zeta : ℂ) ^ 2 - (zeta : ℂ) ^ 3 = 0 := by
    exact_mod_cast zeta_spec
  rw [qPoly_eq_one_sub_mul_cubic, rPoly_def]
  field_simp [hζ0]
  linear_combination (1 - y) * y * hcub

/-- Constant term $R(0) = 1$. -/
@[simp]
theorem rPoly_zero : rPoly 0 = 1 := by simp [rPoly_def]

/-- Exact algebraic value $R(\zeta) = 4 \zeta^2 (2 + \zeta)$. -/
theorem rPoly_zeta : rPoly (zeta : ℂ) = 4 * (zeta : ℂ) ^ 2 * (2 + (zeta : ℂ)) := by
  have hcub : (1 : ℂ) - 3 * (zeta : ℂ) - (zeta : ℂ) ^ 2 - (zeta : ℂ) ^ 3 = 0 := by
    exact_mod_cast zeta_spec
  rw [rPoly_def]
  linear_combination (1 + 2 * (zeta : ℂ)) * hcub

/-- Principal square root $\sqrt{R(y)} = R(y)^{1 / 2}$ on $\mathbb{C}$. -/
noncomputable def rSqrt (y : ℂ) : ℂ := rPoly y ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».rSqrt`. -/
theorem rSqrt_def (y : ℂ) : rSqrt y = rPoly y ^ (1 / 2 : ℂ) := rfl

/-- Constant term $\sqrt{R(0)} = 1$. -/
@[simp]
theorem rSqrt_zero : rSqrt 0 = 1 := by simp [rSqrt_def]

/-- Squaring property $(\sqrt{R(y)})^2 = R(y)$. -/
theorem rSqrt_sq (y : ℂ) : rSqrt y ^ 2 = rPoly y := by
  rw [rSqrt_def, ← Complex.cpow_mul_nat, show (1 / 2 : ℂ) * (2 : ℕ) = 1 by norm_num,
    Complex.cpow_one]

/-- Positive real part of $R(y)$ on the disk $\lVert y \rVert < 1 / 2$. -/
theorem re_rPoly_pos_of_norm_lt {y : ℂ} (hy : ‖y‖ < 1 / 2) : 0 < (rPoly y).re := by
  have hζ0 : 0 < zeta := zeta_pos
  have hζ_lt : zeta < 0.2955978 := zeta_lt
  have h1_coeff : 0 < 1 - zeta * (1 + zeta) := by nlinarith
  have hnorm_c1 : ‖(1 : ℂ) - (zeta : ℂ) * (1 + (zeta : ℂ))‖ = 1 - zeta * (1 + zeta) := by
    have heq : (1 : ℂ) - (zeta : ℂ) * (1 + (zeta : ℂ)) =
        ((1 - zeta * (1 + zeta) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg h1_coeff.le]
  have hnorm_c2 : ‖(zeta : ℂ) ^ 2‖ = zeta ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hζ0.le]
  have hnorm_c3 : ‖(zeta : ℂ)‖ = zeta := by
    rw [Complex.norm_real, Real.norm_of_nonneg hζ0.le]
  have hexp : rPoly y - 1 =
      -(1 - (zeta : ℂ) * (1 + (zeta : ℂ))) * y - (zeta : ℂ) ^ 2 * y ^ 2 -
        (zeta : ℂ) * y ^ 3 := by
    rw [rPoly_def]
    ring
  have hbound : ‖rPoly y - 1‖ ≤
      (1 - zeta * (1 + zeta)) * ‖y‖ + zeta ^ 2 * ‖y‖ ^ 2 + zeta * ‖y‖ ^ 3 := by
    rw [hexp]
    calc
      ‖-(1 - (zeta : ℂ) * (1 + (zeta : ℂ))) * y - (zeta : ℂ) ^ 2 * y ^ 2 -
          (zeta : ℂ) * y ^ 3‖
        ≤ ‖-(1 - (zeta : ℂ) * (1 + (zeta : ℂ))) * y - (zeta : ℂ) ^ 2 * y ^ 2‖ +
            ‖(zeta : ℂ) * y ^ 3‖ := norm_sub_le _ _
      _ ≤ (‖-(1 - (zeta : ℂ) * (1 + (zeta : ℂ))) * y‖ + ‖(zeta : ℂ) ^ 2 * y ^ 2‖) +
            ‖(zeta : ℂ) * y ^ 3‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = (1 - zeta * (1 + zeta)) * ‖y‖ + zeta ^ 2 * ‖y‖ ^ 2 + zeta * ‖y‖ ^ 3 := by
            simp only [norm_mul, norm_neg, norm_pow, hnorm_c1, hnorm_c2, hnorm_c3]
  have hlt1 : (1 - zeta * (1 + zeta)) * ‖y‖ + zeta ^ 2 * ‖y‖ ^ 2 + zeta * ‖y‖ ^ 3 < 1 := by
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
    have hy2 : ‖y‖ ^ 2 < 1 / 4 := by nlinarith
    have hy3 : ‖y‖ ^ 3 < 1 / 8 := by nlinarith
    nlinarith
  have hre : |(rPoly y - 1).re| ≤ ‖rPoly y - 1‖ := Complex.abs_re_le_norm _
  have hsub : (rPoly y - 1).re = (rPoly y).re - 1 := by simp
  linarith [abs_le.1 hre]

private lemma re_cpow_half_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w ^ (1 / 2 : ℂ)).re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [Complex.cpow_def_of_ne_zero hw0]
  have harg : |(Complex.log w * (1 / 2 : ℂ)).im| < Real.pi / 2 := by
    have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      simp [Complex.log_im]
      ring
    rw [him, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hpi : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
    linarith [Real.pi_pos]
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 harg))

/-- Positive real part of $\sqrt{R(y)}$ on the disk $\lVert y \rVert < 1 / 2$. -/
theorem re_rSqrt_pos_of_norm_lt {y : ℂ} (hy : ‖y‖ < 1 / 2) : 0 < (rSqrt y).re :=
  re_cpow_half_pos (re_rPoly_pos_of_norm_lt hy)

/-- Nonvanishing of $\sqrt{R(y)}$ on $\lVert y \rVert < 1 / 2$. -/
theorem rSqrt_ne_zero_of_norm_lt {y : ℂ} (hy : ‖y‖ < 1 / 2) : rSqrt y ≠ 0 := by
  intro h0
  have hre := re_rSqrt_pos_of_norm_lt hy
  simp [h0] at hre

/-- Exact evaluation $\sqrt{R(\zeta)} = 2 \zeta \sqrt{2 + \zeta}$. -/
theorem rSqrt_zeta : rSqrt (zeta : ℂ) = (2 * zeta * Real.sqrt (2 + zeta) : ℝ) := by
  set c : ℝ := 2 * zeta * Real.sqrt (2 + zeta)
  have hc_pos : 0 < c := by
    have h1 : 0 < zeta := zeta_pos
    have h2 : 0 < Real.sqrt (2 + zeta) := Real.sqrt_pos.2 (by linarith)
    positivity
  have hc_sq : (c : ℂ) ^ 2 = rPoly (zeta : ℂ) := by
    rw [rPoly_zeta]
    have hreal : c ^ 2 = 4 * zeta ^ 2 * (2 + zeta) := by
      dsimp only [c]
      rw [mul_pow, Real.sq_sqrt (by linarith [zeta_pos])]
      ring
    exact_mod_cast hreal
  have hsq_eq : rSqrt (zeta : ℂ) ^ 2 = (c : ℂ) ^ 2 := (rSqrt_sq (zeta : ℂ)).trans hc_sq.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq_eq with hpos | hneg
  · exact hpos
  · exfalso
    have hnorm : ‖(zeta : ℂ)‖ < 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg zeta_pos.le]
      exact zeta_lt_half
    have hre := re_rSqrt_pos_of_norm_lt hnorm
    rw [hneg, Complex.neg_re, Complex.ofReal_re] at hre
    linarith

/-- Analyticity of $\sqrt{R(y)}$ on `Metric.ball 0 (1 / 2)` (of radius strictly exceeding
$\zeta < 0.296$). -/
theorem analyticOnNhd_rSqrt : AnalyticOnNhd ℂ rSqrt (Metric.ball 0 (1 / 2)) := by
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hr_ana : AnalyticAt ℂ rPoly y := by
    unfold rPoly
    fun_prop
  have hmem : rPoly y ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (re_rPoly_pos_of_norm_lt hy))
  exact hr_ana.cpow analyticAt_const hmem

/-- Complex differentiability of $\sqrt{R(y)}$ on `Metric.ball 0 (1 / 2)`. -/
theorem differentiableOn_rSqrt : DifferentiableOn ℂ rSqrt (Metric.ball 0 (1 / 2)) :=
  analyticOnNhd_rSqrt.differentiableOn

/-- Principal-branch factorization $S(y) = \sqrt{R(y)} (1 - y / \zeta)^{1 / 2}$ on
`Metric.ball 0 (1 / 5)`. -/
theorem sBranch_eq_rSqrt_mul {y : ℂ} (hy : ‖y‖ < 1 / 5) :
    sBranch y = rSqrt y * (1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ) := by
  have hy_half : ‖y‖ < 1 / 2 := by linarith
  have hsq : sBranch y ^ 2 = (rSqrt y * (1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [mul_pow, sBranch_sq, rSqrt_sq,
      ← Complex.cpow_mul_nat, show (1 / 2 : ℂ) * (2 : ℕ) = 1 by norm_num, Complex.cpow_one,
      qPoly_eq_one_sub_div_zeta_mul_rPoly, mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · exact hpos
  · exfalso
    have hre_s : 0 < (sBranch y).re := re_sBranch_pos_of_norm_lt hy
    have hre_r : 0 < (rSqrt y).re := re_rSqrt_pos_of_norm_lt hy_half
    have hre_x_base : 0 < (1 - y / (zeta : ℂ)).re := by
      have hdiv_lt : ‖y / (zeta : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg zeta_pos.le,
          div_lt_one zeta_pos]
        exact hy.trans one_fifth_lt_zeta
      have hre_le : |(y / (zeta : ℂ)).re| ≤ ‖y / (zeta : ℂ)‖ := Complex.abs_re_le_norm _
      have hsub : (1 - y / (zeta : ℂ)).re = 1 - (y / (zeta : ℂ)).re := by simp
      linarith [(abs_le.1 hre_le).2]
    have hre_x : 0 < ((1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ)).re := re_cpow_half_pos hre_x_base
    set u : ℂ := rSqrt y
    set v : ℂ := (1 - y / (zeta : ℂ)) ^ (1 / 2 : ℂ)
    have hsq_u : u ^ 2 = rPoly y := rSqrt_sq y
    have hsq_v : v ^ 2 = 1 - y / (zeta : ℂ) := by
      dsimp only [v]
      rw [← Complex.cpow_mul_nat, show (1 / 2 : ℂ) * (2 : ℕ) = 1 by norm_num, Complex.cpow_one]
    have hu_re_pos : 0 < u.re := hre_r
    have hv_re_pos : 0 < v.re := hre_x
    have hu_sq_re : 0 < (u ^ 2).re := by
      rw [hsq_u]
      exact re_rPoly_pos_of_norm_lt hy_half
    have hv_sq_re : 0 < (v ^ 2).re := by
      rw [hsq_v]
      exact hre_x_base
    have hu_abs : |u.im| < u.re := by
      have h1 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by simp [sq, Complex.mul_re]
      have h2 : u.im ^ 2 < u.re ^ 2 := by linarith
      exact sq_lt_sq.1 (by simpa [Real.sq_sqrt (sq_nonneg _)] using h2) |>.trans_eq
        (abs_of_pos hu_re_pos)
    have hv_abs : |v.im| < v.re := by
      have h1 : (v ^ 2).re = v.re ^ 2 - v.im ^ 2 := by simp [sq, Complex.mul_re]
      have h2 : v.im ^ 2 < v.re ^ 2 := by linarith
      exact sq_lt_sq.1 (by simpa [Real.sq_sqrt (sq_nonneg _)] using h2) |>.trans_eq
        (abs_of_pos hv_re_pos)
    have huv_re : 0 < (u * v).re := by
      rw [Complex.mul_re]
      obtain ⟨hu1, hu2⟩ := abs_lt.1 hu_abs
      obtain ⟨hv1, hv2⟩ := abs_lt.1 hv_abs
      nlinarith
    have hneg_re := congrArg Complex.re hneg
    rw [Complex.neg_re] at hneg_re
    linarith

/-! ### Analytic extension of $B(y) = y G_0(y) + 1$ on $\lVert y \rVert < \zeta$ -/

/-- The analytic prefactor $F(y) = (1 - y) / \sqrt{R(y)}$ in $y G_0(y) + 1 = F(y) (1 - y /
\zeta)^{-1 / 2}$. -/
noncomputable def diagG0Phi (y : ℂ) : ℂ := (1 - y) / rSqrt y

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».diagG0Phi`. -/
theorem diagG0Phi_def (y : ℂ) : diagG0Phi y = (1 - y) / rSqrt y := rfl

/-- Complex differentiability of `diagG0Phi` on `Metric.ball 0 (1 / 2)`. -/
theorem differentiableOn_diagG0Phi : DifferentiableOn ℂ diagG0Phi (Metric.ball 0 (1 / 2)) := by
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hr : AnalyticAt ℂ rSqrt y :=
    analyticOnNhd_rSqrt y (Metric.mem_ball.2 (by rwa [dist_zero_right]))
  have hr0 : rSqrt y ≠ 0 := rSqrt_ne_zero_of_norm_lt hy
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) y := analyticAt_const.sub analyticAt_id
  exact (hnum.div hr hr0).differentiableAt.differentiableWithinAt

/-- Evaluation of `diagG0Phi` at $y = \zeta$: $F(\zeta) = (1 - \zeta) / (2 \zeta \sqrt{2 + \zeta})
\in \mathbb{R}$. -/
theorem diagG0Phi_zeta :
    diagG0Phi (zeta : ℂ) = (((1 - zeta) / (2 * zeta * Real.sqrt (2 + zeta)) : ℝ) : ℂ) := by
  rw [diagG0Phi_def, rSqrt_zeta]
  push_cast
  rfl

/-- Coefficient sequence $b(n)$ of $B(y) = y G_0(y) + 1 = 1 + \sum_{n \ge 1} g(0, n - 1) y^n$. -/
def diagG0Seq (n : ℕ) : ℝ := if n = 0 then 1 else (gDiag 0 (n - 1) : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».diagG0Seq`. -/
theorem diagG0Seq_def (n : ℕ) :
    diagG0Seq n = if n = 0 then 1 else (gDiag 0 (n - 1) : ℝ) := rfl

@[simp]
theorem diagG0Seq_zero : diagG0Seq 0 = 1 := rfl

@[simp]
theorem diagG0Seq_succ (n : ℕ) : diagG0Seq (n + 1) = (gDiag 0 n : ℝ) := rfl

private lemma eq_of_hasSum_pow_small_ball {r : ℝ} (hr : 0 < r) {φ ψ : ℕ → ℂ} {Φ : ℂ → ℂ}
    (hφ : ∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ φ n * y ^ n) (Φ y))
    (hψ : ∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ ψ n * y ^ n) (Φ y)) :
    φ = ψ := by
  have hasFPS : ∀ {c : ℕ → ℂ},
      (∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ c n * y ^ n) (Φ y)) →
      HasFPowerSeriesAt Φ (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    intro c hc
    let r₀ : NNReal := ⟨r / 2, by positivity⟩
    have hr₀_pos : (0 : ENNReal) < r₀ := ENNReal.coe_pos.2 (by change 0 < r / 2; positivity)
    have hr₀_mem : ((r₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hr
    have hsum0 := hc ((r₀ : ℝ) : ℂ) hr₀_mem
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ ‖(FormalMultilinearSeries.ofScalars ℂ c) n‖ *
        (r₀ : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      have ht := hsum0.summable.tendsto_atTop_zero.norm
      rw [norm_zero] at ht
      refine ht.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hrad : (r₀ : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius :=
      (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto hlim0
    refine ⟨r₀, hrad, hr₀_pos, fun {y} hy ↦ ?_⟩
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
    have hy_ball : y ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hy.trans (half_lt_self hr)
    rw [zero_add]
    refine (hc y hy_ball).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hasFPS hφ).eq_formalMultilinearSeries (hasFPS hψ))

/-- Power series expansion of $y G_0(y) + 1 = \mathrm{diagG0Phi}(y) (1 - y / \zeta)^{-1 / 2}$ on
the entire disk `Metric.ball 0 zeta`. -/
theorem hasSum_diagG0Seq_zeta {y : ℂ} (hy : y ∈ Metric.ball (0 : ℂ) zeta) :
    HasSum (fun n : ℕ ↦ (diagG0Seq n : ℂ) * y ^ n)
      (diagG0Phi y * (1 - y / (zeta : ℂ)) ^ (((-1 : ℤ) : ℂ) + 1 / 2)) := by
  let Φ : ℂ → ℂ := fun z ↦ diagG0Phi z * (1 - z / (zeta : ℂ)) ^ (((-1 : ℤ) : ℂ) + 1 / 2)
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 zeta) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz_half : z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans zeta_lt_half
    have hF : DifferentiableAt ℂ diagG0Phi z :=
      (differentiableOn_diagG0Phi z hz_half).differentiableAt (Metric.isOpen_ball.mem_nhds hz_half)
    have h1z_re : 0 < (1 - z / (zeta : ℂ)).re := by
      have hdiv_lt : ‖z / (zeta : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg zeta_pos.le, div_lt_one zeta_pos]
        exact hz
      have hre_le : |(z / (zeta : ℂ)).re| ≤ ‖z / (zeta : ℂ)‖ := Complex.abs_re_le_norm _
      have hsub : (1 - z / (zeta : ℂ)).re = 1 - (z / (zeta : ℂ)).re := by simp
      linarith [(abs_le.1 hre_le).2]
    have h1z_ana : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w / (zeta : ℂ)) z :=
      analyticAt_const.sub (analyticAt_id.div analyticAt_const
        (Complex.ofReal_ne_zero.2 zeta_pos.ne'))
    have hcpow : DifferentiableAt ℂ
        (fun w : ℂ ↦ (1 - w / (zeta : ℂ)) ^ (((-1 : ℤ) : ℂ) + 1 / 2)) z :=
      (h1z_ana.cpow analyticAt_const
        (Complex.mem_slitPlane_iff.2 (Or.inl h1z_re))).differentiableAt
    exact (hF.mul hcpow).differentiableWithinAt
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n Φ 0
  have hc_sum : ∀ z ∈ Metric.ball (0 : ℂ) zeta, HasSum (fun n : ℕ ↦ c n * z ^ n) (Φ z) := by
    intro z hz
    have ht := Complex.hasSum_taylorSeries_on_ball hΦ_diff hz
    refine ht.congr_fun fun n ↦ ?_
    simp only [c, smul_eq_mul]
    ring
  have hsmall : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 5),
      HasSum (fun n : ℕ ↦ (diagG0Seq n : ℂ) * z ^ n) (Φ z) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz4 : ‖z‖ < 1 / 4 := by linarith
    have hz_half : ‖z‖ < 1 / 2 := by linarith
    have h0 := (hasSum_diagSeries 0 hz4).mul_left z
    have hshift : HasSum (fun n : ℕ ↦ (diagG0Seq n : ℂ) * z ^ n) (z * diagSeries 0 z + 1) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, diagG0Seq_zero, Complex.ofReal_one, pow_zero, mul_one,
        add_sub_cancel_right]
      refine h0.congr_fun fun j ↦ ?_
      dsimp only [diagG0Seq]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel_right, pow_succ']
      push_cast
      ring
    have hΦ_eq : z * diagSeries 0 z + 1 = Φ z := by
      rw [diagSeries_zero_eq_branch hz, mul_diagG0Branch_add_one hz, sBranch_eq_rSqrt_mul hz]
      dsimp only [Φ]
      rw [diagG0Phi_def]
      have hr0 : rSqrt z ≠ 0 := rSqrt_ne_zero_of_norm_lt hz_half
      have h1z0 : 1 - z / (zeta : ℂ) ≠ 0 := by
        intro h0'
        have hdiv : z / (zeta : ℂ) = 1 := (sub_eq_zero.1 h0').symm
        have hnorm : ‖z‖ / zeta = 1 := by
          simpa [norm_div, Complex.norm_real, Real.norm_of_nonneg zeta_pos.le] using
            congrArg norm hdiv
        have hzz : ‖z‖ = zeta := (div_eq_one_iff_eq zeta_pos.ne').1 hnorm
        linarith [one_fifth_lt_zeta]
      have hexp : (((-1 : ℤ) : ℂ) + 1 / 2) = -(1 / 2 : ℂ) := by
        push_cast
        ring
      have hcpow_ne : (1 - z / (zeta : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 h1z0
      rw [hexp, Complex.cpow_neg]
      field_simp [hr0, hcpow_ne]
    rwa [hΦ_eq] at hshift
  have hc_eq : c = fun n : ℕ ↦ (diagG0Seq n : ℂ) := by
    refine eq_of_hasSum_pow_small_ball (by norm_num : (0 : ℝ) < 1 / 5) ?_ hsmall
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz_zeta : z ∈ Metric.ball (0 : ℂ) zeta := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans one_fifth_lt_zeta
    exact hc_sum z hz_zeta
  have hres := hc_sum y hy
  rw [hc_eq] at hres
  exact hres

/-! ### Asymptotic constants $C_1, C_2$ and Theorem 5.3 -/

/-- Leading constant $C_1 = (1 - \zeta) / (2 \zeta^2 \sqrt{2 + \zeta}) \approx 2.660$. -/
noncomputable def c1Const : ℝ := (1 - zeta) / (2 * zeta ^ 2 * Real.sqrt (2 + zeta))

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».c1Const`. -/
theorem c1Const_def : c1Const = (1 - zeta) / (2 * zeta ^ 2 * Real.sqrt (2 + zeta)) := rfl

/-- Strict positivity $0 < C_1$. -/
theorem c1Const_pos : 0 < c1Const := by
  rw [c1Const_def]
  have h1 : 0 < 1 - zeta := sub_pos.2 zeta_lt_one
  have h2 : 0 < zeta := zeta_pos
  have h3 : 0 < Real.sqrt (2 + zeta) := Real.sqrt_pos.2 (by linarith)
  positivity

/-- Lower bound $2.660 < C_1$. -/
theorem c1Const_gt : (2.660 : ℝ) < c1Const := by
  rw [c1Const_def]
  have hsqrt_lt : Real.sqrt (2 + zeta) < 1.5153 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [zeta_lt]
  have hden_pos : 0 < 2 * zeta ^ 2 * Real.sqrt (2 + zeta) := by
    have h1 := zeta_pos
    have h2 : 0 < Real.sqrt (2 + zeta) := Real.sqrt_pos.2 (by linarith)
    positivity
  rw [lt_div_iff₀ hden_pos]
  have hζ_lt := zeta_lt
  have hζ_pos := zeta_pos
  have hsqrt_pos : 0 < Real.sqrt (2 + zeta) := Real.sqrt_pos.2 (by linarith)
  nlinarith

/-- Upper bound $C_1 < 2.661$. -/
theorem c1Const_lt : c1Const < 2.661 := by
  rw [c1Const_def]
  have hsqrt_gt : (1.515 : ℝ) < Real.sqrt (2 + zeta) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [zeta_gt]
  have hden_pos : 0 < 2 * zeta ^ 2 * Real.sqrt (2 + zeta) := by
    have h1 := zeta_pos
    have h2 : 0 < Real.sqrt (2 + zeta) := Real.sqrt_pos.2 (by linarith)
    positivity
  rw [div_lt_iff₀ hden_pos]
  have hζ_gt := zeta_gt
  have hζ_pos := zeta_pos
  nlinarith

/-- Leading constant $C_2 = C_1 / \sqrt{\pi} \approx 1.501$. -/
noncomputable def c2Const : ℝ := c1Const / Real.sqrt Real.pi

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».c2Const`. -/
theorem c2Const_def : c2Const = c1Const / Real.sqrt Real.pi := rfl

/-- Strict positivity $0 < C_2$. -/
theorem c2Const_pos : 0 < c2Const := by
  rw [c2Const_def]
  have h1 := c1Const_pos
  have h2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  positivity

/-- Lower bound $1.500 < C_2$. -/
theorem c2Const_gt : (1.500 : ℝ) < c2Const := by
  rw [c2Const_def]
  have hpi_lt : Real.sqrt Real.pi < 1.773 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hden_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [lt_div_iff₀ hden_pos]
  nlinarith [c1Const_gt]

/-- Upper bound $C_2 < 1.502$. -/
theorem c2Const_lt : c2Const < 1.502 := by
  rw [c2Const_def]
  have hpi_gt : (1.772 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d4]
  have hden_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [div_lt_iff₀ hden_pos]
  nlinarith [c1Const_lt]

/-- Asymptotic expansion of the main diagonal $t$-numbers
$$g(0, n) = C_1 \left|\binom{-1/2}{n + 1}\right| \zeta^{-n} + O(\zeta^{-n} n^{-3/2})$$
as $n \to \infty$. -/
theorem gDiag_zero_isBigO :
    (fun n : ℕ ↦ (gDiag 0 n : ℝ) - c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 1)| * zeta ^ (-(n : ℤ)))
      =O[Filter.atTop] (fun n : ℕ ↦ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hF_im : (diagG0Phi (zeta : ℂ)).im = 0 := by
    rw [diagG0Phi_zeta, Complex.ofReal_im]
  have hF_re : (diagG0Phi (zeta : ℂ)).re = (1 - zeta) / (2 * zeta * Real.sqrt (2 + zeta)) := by
    rw [diagG0Phi_zeta, Complex.ofReal_re]
  have htrans := singularity_transfer_real zeta_pos zeta_lt_half (-1) differentiableOn_diagG0Phi
    hF_im (fun y hy ↦ hasSum_diagG0Seq_zeta hy)
  have hshift := htrans.comp_tendsto (Filter.tendsto_add_atTop_nat 1)
  have hfun_eq :
      ((fun m : ℕ ↦
          diagG0Seq m - (diagG0Phi (zeta : ℂ)).re * halfIntCoeff (-1) m * zeta ^ (-(m : ℤ))) ∘
        fun n : ℕ ↦ n + 1) =
      fun n : ℕ ↦
        (gDiag 0 n : ℝ) - c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 1)| * zeta ^ (-(n : ℤ)) := by
    ext n
    dsimp only [Function.comp_apply]
    rw [diagG0Seq_succ, hF_re, halfIntCoeff_neg_one_eq_abs_choose, c1Const_def]
    have hpow : zeta ^ (-((n + 1 : ℕ) : ℤ)) = zeta⁻¹ * zeta ^ (-(n : ℤ)) := by
      have hexp : -((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-(n : ℤ)) := by omega
      rw [hexp, zpow_add₀ zeta_pos.ne', zpow_neg_one]
    rw [hpow]
    have hζ0 : zeta ≠ 0 := zeta_pos.ne'
    have hsq0 : Real.sqrt (2 + zeta) ≠ 0 := (Real.sqrt_pos.2 (by linarith [zeta_pos])).ne'
    field_simp [hζ0, hsq0]
  rw [hfun_eq] at hshift
  have hrhs_bound :
      ((fun m : ℕ ↦ zeta ^ (-(m : ℤ)) * (m : ℝ) ^ (-((-1 : ℤ) : ℝ) - 5 / 2)) ∘
        fun n : ℕ ↦ n + 1)
        =O[Filter.atTop] (fun n : ℕ ↦ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
    refine Asymptotics.isBigO_iff.2 ⟨zeta⁻¹, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
    dsimp only [Function.comp_apply]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hexp_eq : -((-1 : ℤ) : ℝ) - 5 / 2 = -(3 : ℝ) / 2 := by norm_num
    rw [hexp_eq, Real.norm_of_nonneg (mul_nonneg (zpow_nonneg zeta_pos.le _)
          (Real.rpow_nonneg hn1_pos.le _)),
      Real.norm_of_nonneg (mul_nonneg (zpow_nonneg zeta_pos.le _)
          (Real.rpow_nonneg hn_pos.le _))]
    have hpow : zeta ^ (-((n + 1 : ℕ) : ℤ)) = zeta⁻¹ * zeta ^ (-(n : ℤ)) := by
      have hexp : -((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-(n : ℤ)) := by omega
      rw [hexp, zpow_add₀ zeta_pos.ne', zpow_neg_one]
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_nonpos hn_pos ?_ (by norm_num)
      push_cast
      linarith
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrpow (zpow_nonneg zeta_pos.le _))
      (inv_nonneg.2 zeta_pos.le)
  exact hshift.trans hrhs_bound

/-- Leading asymptotic equivalence for the main diagonal $t$-numbers
$$g(0, n) \sim \frac{C_2 \, \zeta^{-n}}{\sqrt{n + 1}}$$
as $n \to \infty$. -/
theorem gDiag_zero_isEquivalent :
    (fun n : ℕ ↦ (gDiag 0 n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ c2Const * zeta ^ (-(n : ℤ)) / Real.sqrt ((n : ℝ) + 1)) := by
  let u : ℕ → ℝ := fun n ↦ (gDiag 0 n : ℝ)
  let m : ℕ → ℝ := fun n ↦
    c1Const * |Ring.choose (-1 / 2 : ℝ) (n + 1)| * zeta ^ (-(n : ℤ))
  let v : ℕ → ℝ := fun n ↦ c2Const * zeta ^ (-(n : ℤ)) / Real.sqrt ((n : ℝ) + 1)
  have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦ by
    dsimp only [v]
    have h1 := c2Const_pos
    have h2 : 0 < zeta ^ (-(n : ℤ)) := zpow_pos zeta_pos _
    have h3 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hm_div : Filter.Tendsto (fun n : ℕ ↦ m n / v n) Filter.atTop (𝓝 1) := by
    have hratio : ∀ n : ℕ,
        m n / v n = Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1) * halfIntCoeff (-1) (n + 1) := by
      intro n
      dsimp only [m, v]
      rw [← halfIntCoeff_neg_one_eq_abs_choose, c2Const_def]
      have hc1 : c1Const ≠ 0 := c1Const_pos.ne'
      have hζn : zeta ^ (-(n : ℤ)) ≠ 0 := (zpow_pos zeta_pos _).ne'
      have hsqn : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      field_simp [hc1, hζn, hsqn, hpi_pos.ne']
    have hlow_lim : Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2))) Filter.atTop (𝓝 1) := by
      have harg :
          Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) Filter.atTop (𝓝 1) := by
        have hsub : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
          have hd : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hd]
          ring
        simp_rw [hsub]
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub hinv
      have hcomp : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (Real.sqrt 1)) :=
        (Real.continuous_sqrt.tendsto 1).comp harg
      rwa [Real.sqrt_one] at hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds ?_ ?_
    · intro n
      dsimp only
      rw [hratio n]
      obtain ⟨hlow, _⟩ := halfIntCoeff_neg_one_bounds (by omega : 1 ≤ n + 1)
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast, mul_comm ((n : ℝ) + 2) Real.pi, Real.sqrt_mul Real.pi_pos.le] at hlow
      have hsq2 : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
      calc
        Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2))
          = Real.sqrt ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 2) :=
              Real.sqrt_div (by positivity) _
        _ = (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1)) *
              (1 / (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 2))) := by
              field_simp [hpi_pos.ne', hsq2.ne']
        _ ≤ (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1)) * halfIntCoeff (-1) (n + 1) := by
              gcongr
    · intro n
      dsimp only
      rw [hratio n]
      obtain ⟨_, hupp⟩ := halfIntCoeff_neg_one_bounds (by omega : 1 ≤ n + 1)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast, mul_comm ((n : ℝ) + 1) Real.pi, Real.sqrt_mul Real.pi_pos.le] at hupp
      have hsq1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      calc
        (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1)) * halfIntCoeff (-1) (n + 1)
          ≤ (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1)) *
              (1 / (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1))) := by gcongr
        _ = 1 := by field_simp [hpi_pos.ne', hsq1.ne']
  have hdiff_lim : Filter.Tendsto (fun n : ℕ ↦ (u n - m n) / v n) Filter.atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.1 gDiag_zero_isBigO
    let K₁ : ℝ := max K 1
    have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hbound_lim : Filter.Tendsto (fun n : ℕ ↦ (2 * K₁ / c2Const) * (n : ℝ)⁻¹)
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (2 * K₁ / c2Const)
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hK
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hrem_raw := hN n hnN
    rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg zeta_pos.le _)
      (Real.rpow_nonneg hn_pos.le _))] at hrem_raw
    have hrhs_nn : 0 ≤ zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2) :=
      mul_nonneg (zpow_nonneg zeta_pos.le _) (Real.rpow_nonneg hn_pos.le _)
    have hrem : ‖u n - m n‖ ≤ K₁ * (zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) :=
      hrem_raw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)
    have hrpow : (n : ℝ) ^ (-(3 : ℝ) / 2) = (n : ℝ)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
      have hexp : (-(3 : ℝ) / 2) = (-1 : ℝ) + -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_add hn_pos, Real.rpow_neg_one, Real.rpow_neg hn_pos.le,
        ← Real.sqrt_eq_rpow]
    have h4sq : Real.sqrt 4 = 2 := by
      have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4eq, Real.sqrt_sq (by norm_num)]
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hsq : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by linarith
      calc
        Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4sq]
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hsq1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hζn_pos : 0 < zeta ^ (-(n : ℤ)) := zpow_pos zeta_pos _
    rw [norm_div, Real.norm_of_nonneg (hv_pos n).le]
    calc
      ‖u n - m n‖ / v n
        ≤ (K₁ * (zeta ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2))) /
            (c2Const * zeta ^ (-(n : ℤ)) / Real.sqrt ((n : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hrem (hv_pos n).le
      _ = (K₁ / c2Const) * (n : ℝ)⁻¹ * (Real.sqrt ((n : ℝ) + 1) / Real.sqrt (n : ℝ)) := by
          rw [hrpow]
          field_simp [c2Const_pos.ne', hζn_pos.ne', hn_pos.ne', hsq_pos.ne', hsq1_pos.ne']
      _ ≤ (K₁ / c2Const) * (n : ℝ)⁻¹ * 2 := by
          have hdiv2 : Real.sqrt ((n : ℝ) + 1) / Real.sqrt (n : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hsq_pos]
            exact hsqrt_le
          exact mul_le_mul_of_nonneg_left hdiv2
            (mul_nonneg (div_nonneg hK₁_pos.le c2Const_pos.le) (inv_nonneg.2 hn_pos.le))
      _ = (2 * K₁ / c2Const) * (n : ℝ)⁻¹ := by ring
  have hu_div : Filter.Tendsto (fun n : ℕ ↦ u n / v n) Filter.atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ u n / v n) = fun n : ℕ ↦ (u n - m n) / v n + m n / v n := by
      ext n
      field_simp [(hv_pos n).ne']
      ring
    rw [heq]
    simpa using hdiff_lim.add hm_div
  exact Asymptotics.isEquivalent_of_tendsto_one hu_div

end Papers.arxiv_2607_17102
