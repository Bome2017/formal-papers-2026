module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Gaussian-Perron
   Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function",
   arXiv:2607.04316, https://arxiv.org/abs/2607.04316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04316.LocalProfiles
public import Papers.arxiv_2607_04316.PrimeSmoothing
public import Papers.arxiv_2607_04316.StripLogDeriv

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Explicit Prime-Force Defect Formula, Trivial Zeros, and Nonlocal Remainder

This module formalizes the contour-shifted explicit formula for the Gaussian–Perron smoothed
prime-force defect, the finiteness and vanishing criteria for the crossed trivial-zero
contribution, and the explicit decomposition of the nonlocal remainder after separating a
simple crossed non-trivial zero, for Netzer Moriya, *"A Gaussian–Perron Prime-Side Defect and
Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function"* (`arXiv:2607.04316`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04316.defectIntegrand`,
  `Papers.arxiv_2607_04316.zeroTerm`,
  `Papers.arxiv_2607_04316.crossedZeroSum`,
  `Papers.arxiv_2607_04316.nonSelectedZeroSum`,
  `Papers.arxiv_2607_04316.poleContribution`,
  `Papers.arxiv_2607_04316.trivialZeroContribution`,
  `Papers.arxiv_2607_04316.shiftedContourTrunc`,
  `Papers.arxiv_2607_04316.shiftedContourLimit`,
  `Papers.arxiv_2607_04316.nonlocalRemainder`: the contour integrand, explicit-formula pieces,
  truncated and limiting shifted-contour integrals, and nonlocal remainder.
- `Papers.arxiv_2607_04316.finite_crossed_trivialZeros`,
  `Papers.arxiv_2607_04316.trivialZeroContribution_eq_sum`,
  `Papers.arxiv_2607_04316.trivialZeroContribution_eq_zero_of_lt`,
  `Papers.arxiv_2607_04316.trivialZeroContribution_eq_zero_on_compact`: finiteness and
  vanishing of the trivial-zero sum.
- `Papers.arxiv_2607_04316.summable_norm_crossedZeroTerm`,
  `Papers.arxiv_2607_04316.summable_crossedZeroTerm`,
  `Papers.arxiv_2607_04316.summable_norm_nonSelectedZeroTerm`,
  `Papers.arxiv_2607_04316.summable_nonSelectedZeroTerm`: absolute convergence of the
  crossed non-trivial zero sums.
- `Papers.arxiv_2607_04316.tendsto_shiftedContourTrunc`,
  `Papers.arxiv_2607_04316.explicit_field_defect`,
  `Papers.arxiv_2607_04316.explicit_defect`,
  `Papers.arxiv_2607_04316.shiftedContourLimit_congr`,
  `Papers.arxiv_2607_04316.shiftedContourLimit_eq_verticalLineIntegral`,
  `Papers.arxiv_2607_04316.explicit_field_defect_of_verticalIntegrable`,
  `Papers.arxiv_2607_04316.explicit_defect_of_verticalIntegrable`: the explicit formula for
  $P_{X,\alpha}(s) - (\zeta'/\zeta)(s)$ and $\Delta_{X,\alpha}(s)$, sequence independence, and
  identification with the vertical-line integral under absolute integrability.
- `Papers.arxiv_2607_04316.crossedZeroSum_eq_add_nonSelectedZeroSum`,
  `Papers.arxiv_2607_04316.primeForceDefect_eq_local_add_remainder`,
  `Papers.arxiv_2607_04316.explicit_nonlocal_remainder`,
  `Papers.arxiv_2607_04316.explicit_nonlocal_remainder_of_verticalIntegrable`: separation of
  a simple crossed zero and the explicit nonlocal remainder formula.

## Source correspondence

- `nRHD_8.tex`:
  - Section 3, `\eqref{eq:explicit-field-defect}`,
    `\eqref{eq:shifted-contour-limit}`, `\eqref{eq:explicit-defect}`: `defectIntegrand`,
    `crossedZeroSum`, `poleContribution`, `trivialZeroContribution`, `shiftedContourTrunc`,
    `shiftedContourLimit`, `tendsto_shiftedContourTrunc`, `explicit_field_defect`,
    `explicit_defect`, `shiftedContourLimit_eq_verticalLineIntegral`
  - Section 4, `\label{prop:trivial-zero}`: `finite_crossed_trivialZeros`,
    `trivialZeroContribution_eq_zero_of_lt`, `trivialZeroContribution_eq_zero_on_compact`
  - Section 6, `\eqref{eq:full-decomposition}`,
    `\eqref{eq:nonlocal-remainder}`: `nonlocalRemainder`, `nonSelectedZeroSum`,
    `primeForceDefect_eq_local_add_remainder`, `explicit_nonlocal_remainder`,
    `explicit_nonlocal_remainder_of_verticalIntegrable`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04316

open Complex Real Filter Topology Set MeasureTheory

/-! ### 1. Explicit-formula integrand and structural components -/

/-- The contour integrand for the Gaussian–Perron prime-force defect,
$$F_s(z) = \frac{\zeta'}{\zeta}(s + z)\,\frac{H_{X,\alpha}(z)}{z}.$$ -/
noncomputable def defectIntegrand (X α : ℝ) (s z : ℂ) : ℂ :=
  logDeriv riemannZeta (s + z) * (gaussianPerronKernel X α z / z)

/-- Unfolding lemma for `defectIntegrand`. -/
theorem defectIntegrand_def (X α : ℝ) (s z : ℂ) :
    defectIntegrand X α s z =
      logDeriv riemannZeta (s + z) * (gaussianPerronKernel X α z / z) := by
  rfl

/-- The residue contribution of a non-trivial zero $\rho$ of $\zeta$ to the explicit defect
formula,
$$\frac{m_\rho H_{X,\alpha}(\rho - s)}{\rho - s}.$$ -/
noncomputable def zeroTerm (X α : ℝ) (s ρ : ℂ) : ℂ :=
  (zeroMult ρ : ℂ) * (gaussianPerronKernel X α (ρ - s) / (ρ - s))

/-- Unfolding lemma for `zeroTerm`. -/
theorem zeroTerm_def (X α : ℝ) (s ρ : ℂ) :
    zeroTerm X α s ρ =
      (zeroMult ρ : ℂ) * (gaussianPerronKernel X α (ρ - s) / (ρ - s)) := by
  rfl

/-- The crossed non-trivial zero sum across the strip $-d < \mathrm{Re}(\rho - s) < c$,
$$\mathcal{Z}_{X,\alpha}(s) = \sum_{\rho:\,-d < \mathrm{Re}(\rho - s) < c}
  \frac{m_\rho H_{X,\alpha}(\rho - s)}{\rho - s}.$$ -/
noncomputable def crossedZeroSum (X α c d : ℝ) (s : ℂ) : ℂ :=
  ∑' ρ : ℂ, Set.indicator {ρ : ℂ | IsNontrivialZero ρ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
    (zeroTerm X α s) ρ

/-- Unfolding lemma for `crossedZeroSum`. -/
theorem crossedZeroSum_def (X α c d : ℝ) (s : ℂ) :
    crossedZeroSum X α c d s =
      ∑' ρ : ℂ, Set.indicator {ρ : ℂ | IsNontrivialZero ρ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
        (zeroTerm X α s) ρ := by
  rfl

/-- The crossed non-trivial zero sum with a distinguished zero $\rho_0$ removed,
$$\sum_{\rho \neq \rho_0:\,-d < \mathrm{Re}(\rho - s) < c}
  \frac{m_\rho H_{X,\alpha}(\rho - s)}{\rho - s}.$$ -/
noncomputable def nonSelectedZeroSum (ρ₀ : ℂ) (X α c d : ℝ) (s : ℂ) : ℂ :=
  ∑' ρ : ℂ, Set.indicator
    {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
    (zeroTerm X α s) ρ

/-- Unfolding lemma for `nonSelectedZeroSum`. -/
theorem nonSelectedZeroSum_def (ρ₀ : ℂ) (X α c d : ℝ) (s : ℂ) :
    nonSelectedZeroSum ρ₀ X α c d s =
      ∑' ρ : ℂ, Set.indicator
        {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
        (zeroTerm X α s) ρ := by
  rfl

/-- The residue contribution of the pole $s + z = 1$ when crossed by the contour shift,
$$\mathcal{P}_{X,\alpha}(s) = -\mathbf{1}_{\{-d < \mathrm{Re}(1 - s) < c\}}
  \frac{H_{X,\alpha}(1 - s)}{1 - s}.$$ -/
noncomputable def poleContribution (X α c d : ℝ) (s : ℂ) : ℂ :=
  Set.indicator {w : ℂ | -d < (1 - w).re ∧ (1 - w).re < c}
    (fun w ↦ -(gaussianPerronKernel X α (1 - w) / (1 - w))) s

/-- Unfolding lemma for `poleContribution`. -/
theorem poleContribution_def (X α c d : ℝ) (s : ℂ) :
    poleContribution X α c d s =
      Set.indicator {w : ℂ | -d < (1 - w).re ∧ (1 - w).re < c}
        (fun w ↦ -(gaussianPerronKernel X α (1 - w) / (1 - w))) s := by
  rfl

/-- Evaluation of `poleContribution` when the pole $1$ is crossed by the contour shift. -/
theorem poleContribution_of_mem {X α c d : ℝ} {s : ℂ}
    (hlo : -d < (1 - s).re) (hhi : (1 - s).re < c) :
    poleContribution X α c d s = -(gaussianPerronKernel X α (1 - s) / (1 - s)) := by
  rw [poleContribution_def]
  exact Set.indicator_of_mem (s := {w : ℂ | -d < (1 - w).re ∧ (1 - w).re < c}) ⟨hlo, hhi⟩ _

/-- Evaluation of `poleContribution` when the pole $1$ is not crossed by the contour shift. -/
theorem poleContribution_of_notMem {X α c d : ℝ} {s : ℂ}
    (h : ¬(-d < (1 - s).re ∧ (1 - s).re < c)) :
    poleContribution X α c d s = 0 := by
  rw [poleContribution_def]
  exact Set.indicator_of_notMem h _

/-- The residue contribution of all crossed trivial zeros $s + z = -2m$ ($m \ge 1$),
$$\mathcal{T}_{X,\alpha}(s) = \sum_{m \ge 1:\,-d < \mathrm{Re}(-2m - s) < c}
  \frac{H_{X,\alpha}(-2m - s)}{-2m - s}.$$ -/
noncomputable def trivialZeroContribution (X α c d : ℝ) (s : ℂ) : ℂ :=
  ∑' m : ℕ, Set.indicator
    {m : ℕ | 1 ≤ m ∧ -d < (-(2 * (m : ℂ)) - s).re ∧ (-(2 * (m : ℂ)) - s).re < c}
    (fun m : ℕ ↦ gaussianPerronKernel X α (-(2 * (m : ℂ)) - s) / (-(2 * (m : ℂ)) - s)) m

/-- Unfolding lemma for `trivialZeroContribution`. -/
theorem trivialZeroContribution_def (X α c d : ℝ) (s : ℂ) :
    trivialZeroContribution X α c d s =
      ∑' m : ℕ, Set.indicator
        {m : ℕ | 1 ≤ m ∧ -d < (-(2 * (m : ℂ)) - s).re ∧ (-(2 * (m : ℂ)) - s).re < c}
        (fun m : ℕ ↦ gaussianPerronKernel X α (-(2 * (m : ℂ)) - s) / (-(2 * (m : ℂ)) - s)) m := by
  rfl

/-- The truncated shifted vertical contour integral on $\mathrm{Re}(z) = -d$ over
$\mathrm{Im}(z) \in [-T, T]$,
$$\frac{1}{2\pi i} \int_{-d - iT}^{-d + iT} F_s(z)\,dz
  = \frac{1}{2\pi} \int_{-T}^{T} F_s(-d + iv)\,dv.$$ -/
noncomputable def shiftedContourTrunc (X α d T : ℝ) (s : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ v in (-T)..T, defectIntegrand X α s ((-d : ℂ) + (v : ℂ) * Complex.I)

/-- Unfolding lemma for `shiftedContourTrunc`. -/
theorem shiftedContourTrunc_def (X α d T : ℝ) (s : ℂ) :
    shiftedContourTrunc X α d T s =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ v in (-T)..T, defectIntegrand X α s ((-d : ℂ) + (v : ℂ) * Complex.I) := by
  rfl

/-- The limiting shifted vertical contour integral along a height sequence $T : \mathbb{N} \to
\mathbb{R}$,
$$R_{X,\alpha,d}(s) = \lim_{j \to \infty} \frac{1}{2\pi i}
  \int_{-d - i T_j}^{-d + i T_j} F_s(z)\,dz.$$ -/
noncomputable def shiftedContourLimit (X α d : ℝ) (T : ℕ → ℝ) (s : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun j ↦ shiftedContourTrunc X α d (T j) s)

/-- Unfolding lemma for `shiftedContourLimit`. -/
theorem shiftedContourLimit_def (X α d : ℝ) (T : ℕ → ℝ) (s : ℂ) :
    shiftedContourLimit X α d T s =
      Filter.limUnder Filter.atTop (fun j ↦ shiftedContourTrunc X α d (T j) s) := by
  rfl

/-- The nonlocal remainder obtained by subtracting the single-zero local profile
$\mathcal{L}_{\rho_0,X,\alpha}(s)$ from the full prime-force defect $\Delta_{X,\alpha}(s)$,
$$\mathcal{E}_{\rho_0,X,\alpha}(s) = \Delta_{X,\alpha}(s) - \mathcal{L}_{\rho_0,X,\alpha}(s).$$ -/
noncomputable def nonlocalRemainder (ρ₀ : ℂ) (X α : ℝ) (s : ℂ) : ℝ :=
  primeForceDefect X α s - singleZeroLocal ρ₀ X α s

/-- Unfolding lemma for `nonlocalRemainder`. -/
theorem nonlocalRemainder_def (ρ₀ : ℂ) (X α : ℝ) (s : ℂ) :
    nonlocalRemainder ρ₀ X α s =
      primeForceDefect X α s - singleZeroLocal ρ₀ X α s := by
  rfl

/-- Additive decomposition of the prime-force defect into the selected single-zero local term
and the nonlocal remainder. -/
theorem primeForceDefect_eq_local_add_remainder (ρ₀ : ℂ) (X α : ℝ) (s : ℂ) :
    primeForceDefect X α s = singleZeroLocal ρ₀ X α s + nonlocalRemainder ρ₀ X α s := by
  rw [nonlocalRemainder_def]
  ring

/-! ### 2. Trivial zero contribution -/

private lemma neg_two_mul_sub_re (m : ℕ) (s : ℂ) :
    (-(2 * (m : ℂ)) - s).re = -(2 * (m : ℝ)) - s.re := by
  simp

/-- Only finitely many positive integers $m \ge 1$ satisfy $-d < \mathrm{Re}(-2m - s) < c$. -/
theorem finite_crossed_trivialZeros (c d : ℝ) (s : ℂ) :
    {m : ℕ | 1 ≤ m ∧ -d < (-(2 * (m : ℂ)) - s).re ∧ (-(2 * (m : ℂ)) - s).re < c}.Finite := by
  refine (Set.finite_Iio (Nat.ceil ((d - s.re) / 2) + 1)).subset ?_
  intro m hm
  rw [Set.mem_Iio]
  have hre : -d < -(2 * (m : ℝ)) - s.re := by
    simpa [neg_two_mul_sub_re] using hm.2.1
  have hm_lt : (m : ℝ) < (d - s.re) / 2 := by linarith
  have hceil : (d - s.re) / 2 ≤ (Nat.ceil ((d - s.re) / 2) : ℝ) := Nat.le_ceil _
  have hlt : (m : ℝ) < ((Nat.ceil ((d - s.re) / 2) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hlt

/-- The crossed trivial-zero series equals a finite sum over the crossed indices $m \ge 1$. -/
theorem trivialZeroContribution_eq_sum (X α c d : ℝ) (s : ℂ) :
    trivialZeroContribution X α c d s =
      ∑ m ∈ (finite_crossed_trivialZeros c d s).toFinset,
        gaussianPerronKernel X α (-(2 * (m : ℂ)) - s) / (-(2 * (m : ℂ)) - s) := by
  rw [trivialZeroContribution_def]
  rw [tsum_eq_sum (s := (finite_crossed_trivialZeros c d s).toFinset)]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact Set.indicator_of_mem ((finite_crossed_trivialZeros c d s).mem_toFinset.mp hm) _
  · intro m hm
    have hnot : m ∉ {m : ℕ | 1 ≤ m ∧ -d < (-(2 * (m : ℂ)) - s).re ∧
        (-(2 * (m : ℂ)) - s).re < c} := by
      simpa [Finite.mem_toFinset] using hm
    exact Set.indicator_of_notMem hnot _

/-- If $d < 2 + \mathrm{Re}(s)$, no trivial zero $-2m$ ($m \ge 1$) lies to the right of the
shifted contour $\mathrm{Re}(z) = -d$, so the trivial-zero contribution vanishes identically. -/
theorem trivialZeroContribution_eq_zero_of_lt {X α c d : ℝ} {s : ℂ} (hd : d < 2 + s.re) :
    trivialZeroContribution X α c d s = 0 := by
  rw [trivialZeroContribution_def]
  convert tsum_zero with m
  refine Set.indicator_of_notMem ?_ _
  rintro ⟨hm1, hlo, _⟩
  rw [neg_two_mul_sub_re] at hlo
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  linarith

/-- Uniform vanishing of the trivial-zero contribution on any compact set $S \subset
\mathbb{C}$ whenever $d < 2 + \inf_{w \in S} \mathrm{Re}(w)$. -/
theorem trivialZeroContribution_eq_zero_on_compact {S : Set ℂ} (hS : IsCompact S)
    (X α c : ℝ) {d : ℝ} (hd : d < 2 + sInf (Complex.re '' S)) :
    ∀ s ∈ S, trivialZeroContribution X α c d s = 0 := by
  have hcomp : IsCompact (Complex.re '' S) := hS.image Complex.continuous_re
  have hbdd : BddBelow (Complex.re '' S) := hcomp.bddBelow
  intro s hs
  have hle : sInf (Complex.re '' S) ≤ s.re := csInf_le hbdd ⟨s, hs, rfl⟩
  exact trivialZeroContribution_eq_zero_of_lt (by linarith)

/-! ### 3. Absolute convergence of the crossed non-trivial zero sum -/

private lemma exists_dist_nontrivialZero_pos {s : ℂ} (hs : riemannZeta s ≠ 0) :
    ∃ δ > 0, ∀ ρ : ℂ, IsNontrivialZero ρ → δ ≤ ‖ρ - s‖ := by
  classical
  let S₁ : Finset ℂ := (finite_nontrivialZeros_abs_im_sub_le s.im 1).toFinset
  by_cases hne : S₁.Nonempty
  · let m : ℝ := S₁.inf' hne (fun ρ ↦ ‖ρ - s‖)
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro ρ hρ
      have hnt : IsNontrivialZero ρ :=
        ((finite_nontrivialZeros_abs_im_sub_le s.im 1).mem_toFinset.mp hρ).1
      have hρne : ρ ≠ s := fun h ↦ hs (h ▸ (isNontrivialZero_iff ρ).mp hnt |>.1)
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hρne)
    refine ⟨min 1 m, lt_min zero_lt_one hm_pos, fun ρ hρ ↦ ?_⟩
    by_cases him : |ρ.im - s.im| ≤ 1
    · have hmem : ρ ∈ S₁ :=
        (finite_nontrivialZeros_abs_im_sub_le s.im 1).mem_toFinset.mpr ⟨hρ, him⟩
      exact (min_le_right 1 m).trans (Finset.inf'_le (fun z ↦ ‖z - s‖) hmem)
    · push Not at him
      have h1 : (1 : ℝ) ≤ ‖ρ - s‖ := by
        have habs := Complex.abs_im_le_norm (ρ - s)
        rw [Complex.sub_im] at habs
        linarith
      exact (min_le_left 1 m).trans h1
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun ρ hρ ↦ ?_⟩
    have him : 1 < |ρ.im - s.im| := by
      by_contra hle
      push Not at hle
      have hmem : ρ ∈ S₁ :=
        (finite_nontrivialZeros_abs_im_sub_le s.im 1).mem_toFinset.mpr ⟨hρ, hle⟩
      rw [hne] at hmem
      exact Finset.notMem_empty ρ hmem
    have habs := Complex.abs_im_le_norm (ρ - s)
    rw [Complex.sub_im] at habs
    linarith

private lemma summable_poly_mul_exp_neg_sq {A : ℝ} (hA : 0 < A) (b : ℝ) :
    Summable (fun k : ℕ ↦
      ((k : ℝ) + 2) * (|b| + (k : ℝ) + 3) * Real.exp (-A * (k : ℝ) ^ 2)) := by
  rw [← summable_nat_add_iff 1]
  let C : ℝ := 6 * (|b| + 4) / A ^ 2
  have hbase : Summable (fun k : ℕ ↦ C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have hpow : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact ((summable_nat_add_iff 1).mpr hpow).mul_left C
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hbase
  set r : ℝ := ((k + 1 : ℕ) : ℝ)
  have hr1 : 1 ≤ r := by simp [r]
  have hr_pos : 0 < r := by positivity
  have h1 : r + 2 ≤ 3 * r := by linarith
  have h2 : |b| + r + 3 ≤ (|b| + 4) * r := by nlinarith [abs_nonneg b]
  have hmul : (r + 2) * (|b| + r + 3) ≤ 3 * (|b| + 4) * r ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hexp_ge : (A * r ^ 2) ^ 2 / 2 ≤ Real.exp (A * r ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ A * r ^ 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    linarith [show (0 : ℝ) ≤ 1 + A * r ^ 2 by positivity]
  have hexp_inv : Real.exp (-A * r ^ 2) ≤ 2 / (A ^ 2 * r ^ 4) := by
    rw [show -A * r ^ 2 = -(A * r ^ 2) by ring, Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : 0 < (A * r ^ 2) ^ 2 / 2) hexp_ge
    calc (Real.exp (A * r ^ 2))⁻¹ ≤ ((A * r ^ 2) ^ 2 / 2)⁻¹ := hinv
      _ = 2 / (A ^ 2 * r ^ 4) := by field_simp
  have hbound : (r + 2) * (|b| + r + 3) * Real.exp (-A * r ^ 2) ≤
      (3 * (|b| + 4) * r ^ 2) * (2 / (A ^ 2 * r ^ 4)) :=
    mul_le_mul hmul hexp_inv (Real.exp_nonneg _) (by positivity)
  calc (r + 2) * (|b| + r + 3) * Real.exp (-A * r ^ 2)
      ≤ (3 * (|b| + 4) * r ^ 2) * (2 / (A ^ 2 * r ^ 4)) := hbound
    _ = C * (1 / r ^ 2) := by dsimp [C]; field_simp [hA.ne', hr_pos.ne']; ring

/-- Absolute summability of the crossed non-trivial zero terms for any $X > 1$, $\alpha > 0$,
any $s \in \mathbb{C}$ with $\zeta(s) \neq 0$, and any vertical strip $-d < \mathrm{Re}(\rho - s)
< c$. -/
theorem summable_norm_crossedZeroTerm {X α : ℝ} (hX : 1 < X) (hα : 0 < α) {s : ℂ}
    (hs : riemannZeta s ≠ 0) (c d : ℝ) :
    Summable (fun ρ : ℂ ↦
      Set.indicator {ρ : ℂ | IsNontrivialZero ρ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
        (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) := by
  classical
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hYpos : 0 < Real.log X := Real.log_pos hX
  set A : ℝ := α ^ 2 * Real.log X
  have hA : 0 < A := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_nontrivialZero_pos hs
  obtain ⟨C, hC_pos, hC⟩ := exists_sum_zeroMult_abs_sub_le_of_nonneg
  let R : ℝ := 1 + |s.re|
  let M₀ : ℝ := X ^ R * Real.exp (A * R ^ 2)
  have hM₀_pos : 0 < M₀ := by positivity
  let g : ℕ → ℝ := fun k ↦
    (M₀ / δ) * C * (((k : ℝ) + 2) * (|s.im| + (k : ℝ) + 3) * Real.exp (-A * (k : ℝ) ^ 2))
  have hg_sum : Summable g := (summable_poly_mul_exp_neg_sq hA s.im).mul_left ((M₀ / δ) * C)
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by positivity
  refine summable_of_sum_le (c := ∑' k : ℕ, g k)
    (fun ρ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ρ) fun F ↦ ?_
  let F₀ : Finset ℂ := F.filter (fun ρ ↦ IsNontrivialZero ρ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c)
  have hF_eq : (∑ ρ ∈ F, Set.indicator
      {ρ : ℂ | IsNontrivialZero ρ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
      (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) = ∑ ρ ∈ F₀, ‖zeroTerm X α s ρ‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ ↦ Set.indicator_apply _ _ _
  rw [hF_eq]
  let K : ℕ := F₀.sup (fun ρ ↦ ⌊|ρ.im - s.im|⌋₊) + 1
  have hmaps : ∀ ρ ∈ F₀, ⌊|ρ.im - s.im|⌋₊ ∈ Finset.range K := by
    intro ρ hρ
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun z : ℂ ↦ ⌊|z.im - s.im|⌋₊) hρ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell : ∀ k ∈ Finset.range K,
      ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - s.im|⌋₊ = k), ‖zeroTerm X α s ρ‖ ≤ g k := by
    intro k _
    let B_k : Finset ℂ := (finite_nontrivialZeros_abs_im_sub_le s.im ((k : ℝ) + 1)).toFinset
    have hterm : ∀ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - s.im|⌋₊ = k),
        ‖zeroTerm X α s ρ‖ ≤ (M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2) * (zeroMult ρ : ℝ) := by
      intro ρ hρ
      have hρF₀ : ρ ∈ F₀ := (Finset.mem_filter.mp hρ).1
      have hfl : ⌊|ρ.im - s.im|⌋₊ = k := (Finset.mem_filter.mp hρ).2
      have hnt : IsNontrivialZero ρ := (Finset.mem_filter.mp hρF₀).2.1
      have hnt' := (isNontrivialZero_iff ρ).mp hnt
      have hre_abs : |(ρ - s).re| ≤ R := by
        rw [Complex.sub_re, abs_le]
        constructor <;> linarith [hnt'.2.1, hnt'.2.2, neg_abs_le s.re, le_abs_self s.re]
      have hre_le : (ρ - s).re ≤ R := (le_abs_self _).trans hre_abs
      have hre_sq : ((ρ - s).re) ^ 2 ≤ R ^ 2 := by
        nlinarith [abs_le.mp hre_abs]
      have hk_le : (k : ℝ) ≤ |ρ.im - s.im| := by
        rw [← hfl]
        exact Nat.floor_le (abs_nonneg _)
      have hsq_le : (k : ℝ) ^ 2 ≤ ((ρ - s).im) ^ 2 := by
        rw [Complex.sub_im, ← sq_abs (ρ.im - s.im)]
        exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg (ρ.im - s.im)]) hk_le
      have hkern : ‖gaussianPerronKernel X α (ρ - s)‖ ≤ M₀ * Real.exp (-A * (k : ℝ) ^ 2) := by
        have hdecomp : ρ - s = (((ρ - s).re : ℝ) : ℂ) + (((ρ - s).im : ℝ) : ℂ) * Complex.I :=
          (Complex.re_add_im (ρ - s)).symm
        rw [hdecomp, norm_gaussianPerronKernel_add_mul_I hXpos]
        have hXr : X ^ (ρ - s).re ≤ X ^ R := Real.rpow_le_rpow_of_exponent_le hX.le hre_le
        have hexp_le : Real.exp (A * ((ρ - s).re ^ 2 - (ρ - s).im ^ 2)) ≤
            Real.exp (A * R ^ 2) * Real.exp (-A * (k : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc X ^ (ρ - s).re * Real.exp (A * ((ρ - s).re ^ 2 - (ρ - s).im ^ 2))
            ≤ X ^ R * (Real.exp (A * R ^ 2) * Real.exp (-A * (k : ℝ) ^ 2)) :=
              mul_le_mul hXr hexp_le (Real.exp_nonneg _) (Real.rpow_nonneg hXpos.le _)
          _ = M₀ * Real.exp (-A * (k : ℝ) ^ 2) := by dsimp [M₀]; ring
      have hdiv : ‖gaussianPerronKernel X α (ρ - s) / (ρ - s)‖ ≤
          (M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2) := by
        rw [norm_div]
        calc ‖gaussianPerronKernel X α (ρ - s)‖ / ‖ρ - s‖
            ≤ (M₀ * Real.exp (-A * (k : ℝ) ^ 2)) / δ :=
              div_le_div₀ (by positivity) hkern hδ_pos (hδ ρ hnt)
          _ = (M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2) := by ring
      rw [zeroTerm_def, norm_mul, Complex.norm_natCast]
      calc (zeroMult ρ : ℝ) * ‖gaussianPerronKernel X α (ρ - s) / (ρ - s)‖
          ≤ (zeroMult ρ : ℝ) * ((M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ = (M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2) * (zeroMult ρ : ℝ) := by ring
    have hsub : F₀.filter (fun ρ ↦ ⌊|ρ.im - s.im|⌋₊ = k) ⊆ B_k := by
      intro ρ hρ
      have hρF₀ : ρ ∈ F₀ := (Finset.mem_filter.mp hρ).1
      have hfl : ⌊|ρ.im - s.im|⌋₊ = k := (Finset.mem_filter.mp hρ).2
      have hnt : IsNontrivialZero ρ := (Finset.mem_filter.mp hρF₀).2.1
      have hlt : |ρ.im - s.im| < (k : ℝ) + 1 := by
        rw [← hfl]
        exact Nat.lt_floor_add_one _
      exact (finite_nontrivialZeros_abs_im_sub_le s.im ((k : ℝ) + 1)).mem_toFinset.mpr ⟨hnt, hlt.le⟩
    have hcount := hC s.im ((k : ℝ) + 1) (by positivity)
    have hlog_le : Real.log (|s.im| + ((k : ℝ) + 1) + 2) ≤ |s.im| + (k : ℝ) + 3 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < |s.im| + ((k : ℝ) + 1) + 2)
      linarith
    have hsum_mult : ∑ ρ ∈ B_k, (zeroMult ρ : ℝ) ≤
        C * ((k : ℝ) + 2) * (|s.im| + (k : ℝ) + 3) := by
      have hcast : ∑ ρ ∈ B_k, (zeroMult ρ : ℝ) = ((∑ ρ ∈ B_k, zeroMult ρ : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
      rw [hcast]
      calc ((∑ ρ ∈ B_k, zeroMult ρ : ℕ) : ℝ)
          ≤ C * (((k : ℝ) + 1) + 1) * Real.log (|s.im| + ((k : ℝ) + 1) + 2) := hcount
        _ ≤ C * (((k : ℝ) + 1) + 1) * (|s.im| + (k : ℝ) + 3) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = C * ((k : ℝ) + 2) * (|s.im| + (k : ℝ) + 3) := by ring
    calc ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - s.im|⌋₊ = k), ‖zeroTerm X α s ρ‖
        ≤ ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - s.im|⌋₊ = k),
            ((M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2) * (zeroMult ρ : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2) *
            ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - s.im|⌋₊ = k), (zeroMult ρ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2) * ∑ ρ ∈ B_k, (zeroMult ρ : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (M₀ / δ) * Real.exp (-A * (k : ℝ) ^ 2) *
            (C * ((k : ℝ) + 2) * (|s.im| + (k : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left hsum_mult (by positivity)
      _ = g k := by dsimp [g]; ring
  calc ∑ k ∈ Finset.range K, ∑ ρ ∈ F₀.filter (fun ρ ↦ ⌊|ρ.im - s.im|⌋₊ = k), ‖zeroTerm X α s ρ‖
      ≤ ∑ k ∈ Finset.range K, g k := Finset.sum_le_sum hshell
    _ ≤ ∑' k : ℕ, g k := hg_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hg_nn k

/-- Complex summability of the crossed non-trivial zero sum. -/
theorem summable_crossedZeroTerm {X α : ℝ} (hX : 1 < X) (hα : 0 < α) {s : ℂ}
    (hs : riemannZeta s ≠ 0) (c d : ℝ) :
    Summable (fun ρ : ℂ ↦
      Set.indicator {ρ : ℂ | IsNontrivialZero ρ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
        (zeroTerm X α s) ρ) := by
  refine Summable.of_norm ?_
  convert summable_norm_crossedZeroTerm hX hα hs c d using 1
  ext ρ
  exact norm_indicator_eq_indicator_norm _ _

/-- Absolute summability of the non-selected crossed non-trivial zero terms. -/
theorem summable_norm_nonSelectedZeroTerm (ρ₀ : ℂ) {X α : ℝ} (hX : 1 < X) (hα : 0 < α) {s : ℂ}
    (hs : riemannZeta s ≠ 0) (c d : ℝ) :
    Summable (fun ρ : ℂ ↦
      Set.indicator
        {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
        (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) := by
  refine Summable.of_nonneg_of_le
    (fun ρ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ρ) (fun ρ ↦ ?_)
    (summable_norm_crossedZeroTerm hX hα hs c d)
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ ↦ norm_nonneg _) ρ
  exact fun z hz ↦ ⟨hz.1, hz.2.2⟩

/-- Complex summability of the non-selected crossed non-trivial zero sum. -/
theorem summable_nonSelectedZeroTerm (ρ₀ : ℂ) {X α : ℝ} (hX : 1 < X) (hα : 0 < α) {s : ℂ}
    (hs : riemannZeta s ≠ 0) (c d : ℝ) :
    Summable (fun ρ : ℂ ↦
      Set.indicator
        {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
        (zeroTerm X α s) ρ) := by
  refine Summable.of_norm ?_
  convert summable_norm_nonSelectedZeroTerm ρ₀ hX hα hs c d using 1
  ext ρ
  exact norm_indicator_eq_indicator_norm _ _

/-- Separating a simple crossed non-trivial zero $\rho_0$ from `crossedZeroSum`. -/
theorem crossedZeroSum_eq_add_nonSelectedZeroSum {ρ₀ : ℂ} {X α c d : ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs : riemannZeta s ≠ 0)
    (hρ₀ : IsSimpleNontrivialZero ρ₀) (hlo : -d < (ρ₀ - s).re) (hhi : (ρ₀ - s).re < c) :
    crossedZeroSum X α c d s =
      gaussianPerronKernel X α (ρ₀ - s) / (ρ₀ - s) + nonSelectedZeroSum ρ₀ X α c d s := by
  classical
  have hρ₀' := (isSimpleNontrivialZero_iff ρ₀).mp hρ₀
  rw [crossedZeroSum_def, nonSelectedZeroSum_def]
  have hf := summable_crossedZeroTerm hX hα hs c d
  rw [hf.tsum_eq_add_tsum_ite ρ₀]
  congr 1
  · have hmem : ρ₀ ∈ {ρ : ℂ | IsNontrivialZero ρ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c} :=
      ⟨hρ₀'.1, hlo, hhi⟩
    rw [Set.indicator_of_mem hmem, zeroTerm_def, hρ₀'.2]
    simp
  · refine tsum_congr fun ρ ↦ ?_
    by_cases hρ : ρ = ρ₀
    · subst hρ
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Set.indicator_of_notMem (by simp)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hρ)]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hρ, ne_eq, not_false_eq_true, true_and]

/-! ### 4. Analyticity, meromorphicity, and residues of `defectIntegrand` -/

private lemma analyticAt_gaussianPerronKernel {X : ℝ} (hX : 0 < X) (α : ℝ) (z : ℂ) :
    AnalyticAt ℂ (gaussianPerronKernel X α) z := by
  have heq : gaussianPerronKernel X α = fun w : ℂ ↦
      Complex.exp (Complex.log (X : ℂ) * w) *
        Complex.exp ((α : ℂ) ^ 2 * (Real.log X : ℂ) * w ^ 2) := by
    ext w
    rw [gaussianPerronKernel_def,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne')]
  rw [heq]
  exact ((analyticAt_const.mul analyticAt_id).cexp).mul
    ((analyticAt_const.mul (analyticAt_id.pow 2)).cexp)

private lemma logDeriv_riemannZeta_add_eventuallyEq {s z₀ : ℂ} {n : ℤ}
    (hn : meromorphicOrderAt riemannZeta (s + z₀) = (n : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (s + z₀) ∧ g (s + z₀) ≠ 0 ∧
      (fun z : ℂ ↦ logDeriv riemannZeta (s + z)) =ᶠ[𝓝[≠] z₀]
        fun z : ℂ ↦ (n : ℂ) * (z - z₀)⁻¹ + logDeriv g (s + z) := by
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (TauCeti.meromorphic_riemannZeta _) hn
  refine ⟨g, hg_an, hg_ne, ?_⟩
  have htend : Tendsto (fun z : ℂ ↦ s + z) (𝓝[≠] z₀) (𝓝[≠] (s + z₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro h
      exact hz (add_left_cancel h)
  filter_upwards [htend.eventually hgerm] with z hz
  have hsub : s + z - (s + z₀) = z - z₀ := by ring
  simpa only [hsub] using hz

private lemma meromorphicAt_defectIntegrand {X : ℝ} (hX : 0 < X) (α : ℝ) (s z₀ : ℂ) :
    MeromorphicAt (defectIntegrand X α s) z₀ := by
  have hord : ∃ n : ℤ, meromorphicOrderAt riemannZeta (s + z₀) = (n : WithTop ℤ) := by
    by_cases h1 : s + z₀ = 1
    · exact ⟨-1, h1 ▸ meromorphicOrderAt_riemannZeta_one⟩
    · exact ⟨(zeroMult (s + z₀) : ℤ), by
        simpa using meromorphicOrderAt_riemannZeta_eq_zeroMult h1⟩
  obtain ⟨n, hn⟩ := hord
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := logDeriv_riemannZeta_add_eventuallyEq hn
  have hlogg : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv g (s + z)) z₀ :=
    (AnalyticAt.logDeriv hg_an hg_ne).comp
      (analyticAt_const.add analyticAt_id)
  have hld : MeromorphicAt (fun z : ℂ ↦ logDeriv riemannZeta (s + z)) z₀ :=
    (((analyticAt_const (v := (n : ℂ))).meromorphicAt.mul
      (TauCeti.Contour.meromorphicAt_sub_inv z₀)).add hlogg.meromorphicAt).congr hgerm.symm
  have hfun : defectIntegrand X α s =
      fun z ↦ logDeriv riemannZeta (s + z) * (gaussianPerronKernel X α z / z) :=
    funext (defectIntegrand_def X α s)
  rw [hfun]
  exact hld.mul ((analyticAt_gaussianPerronKernel hX α z₀).meromorphicAt.div
    analyticAt_id.meromorphicAt)

private lemma residue_defectIntegrand_of_ne_zero {X : ℝ} (hX : 0 < X) (α : ℝ) {s z₀ : ℂ}
    {n : ℤ} (hz₀ : z₀ ≠ 0) (hn : meromorphicOrderAt riemannZeta (s + z₀) = (n : WithTop ℤ)) :
    TauCeti.Contour.residue (defectIntegrand X α s) z₀ =
      (n : ℂ) * (gaussianPerronKernel X α z₀ / z₀) := by
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := logDeriv_riemannZeta_add_eventuallyEq hn
  have hlogg : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv g (s + z)) z₀ :=
    (AnalyticAt.logDeriv hg_an hg_ne).comp
      (analyticAt_const.add analyticAt_id)
  let h : ℂ → ℂ := fun z ↦ gaussianPerronKernel X α z / z
  have hh : AnalyticAt ℂ h z₀ :=
    (analyticAt_gaussianPerronKernel hX α z₀).div analyticAt_id hz₀
  have hmero := meromorphicAt_defectIntegrand hX α s z₀
  have htend : Tendsto (fun z : ℂ ↦ (z - z₀) * defectIntegrand X α s z) (𝓝[≠] z₀)
      (𝓝 ((n : ℂ) * h z₀)) := by
    have hcont : ContinuousAt
        (fun z : ℂ ↦ (n : ℂ) * h z + (z - z₀) * logDeriv g (s + z) * h z) z₀ :=
      (continuousAt_const.mul hh.continuousAt).add
        (((continuousAt_id.sub continuousAt_const).mul hlogg.continuousAt).mul hh.continuousAt)
    have hlim : Tendsto (fun z : ℂ ↦ (n : ℂ) * h z + (z - z₀) * logDeriv g (s + z) * h z)
        (𝓝[≠] z₀) (𝓝 ((n : ℂ) * h z₀)) := by
      have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))
      simpa using h1
    refine hlim.congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hzne
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    rw [defectIntegrand_def, hz]
    change (n : ℂ) * h z + (z - z₀) * logDeriv g (s + z) * h z =
      (z - z₀) * (((n : ℂ) * (z - z₀)⁻¹ + logDeriv g (s + z)) * h z)
    field_simp [hsub]
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend

private lemma residue_defectIntegrand_zero {X : ℝ} (hX : 0 < X) (α : ℝ) {s : ℂ}
    (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0) :
    TauCeti.Contour.residue (defectIntegrand X α s) 0 = logDeriv riemannZeta s := by
  have hld : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv riemannZeta (s + z)) 0 := by
    have h0 : AnalyticAt ℂ (logDeriv riemannZeta) (s + 0) := by
      rw [add_zero]
      exact AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hsζ
    exact h0.comp (analyticAt_const.add analyticAt_id)
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦
      logDeriv riemannZeta (s + z) * gaussianPerronKernel X α z) 0 :=
    hld.mul (analyticAt_gaussianPerronKernel hX α 0)
  have htend : Tendsto (fun z : ℂ ↦ (z - 0) * defectIntegrand X α s z) (𝓝[≠] 0)
      (𝓝 (logDeriv riemannZeta s)) := by
    have hlim : Tendsto (fun z : ℂ ↦
        logDeriv riemannZeta (s + z) * gaussianPerronKernel X α z) (𝓝[≠] 0)
        (𝓝 (logDeriv riemannZeta s)) := by
      have h1 := hnum.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
      simpa [gaussianPerronKernel_zero] using h1
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    rw [defectIntegrand_def, sub_zero]
    field_simp [hz0]
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_defectIntegrand hX α s 0) htend

private lemma residue_defectIntegrand_nontrivialZero {X : ℝ} (hX : 0 < X) (α : ℝ) {s ρ : ℂ}
    (hsζ : riemannZeta s ≠ 0) (hρ : IsNontrivialZero ρ) :
    TauCeti.Contour.residue (defectIntegrand X α s) (ρ - s) = zeroTerm X α s ρ := by
  have hz₀ : ρ - s ≠ 0 := sub_ne_zero.mpr (fun h ↦ hsζ (h ▸ (isNontrivialZero_iff ρ).mp hρ |>.1))
  have hord : meromorphicOrderAt riemannZeta (s + (ρ - s)) = ((zeroMult ρ : ℤ) : WithTop ℤ) := by
    rw [add_sub_cancel]
    simpa using meromorphicOrderAt_riemannZeta_eq_zeroMult hρ.ne_one
  rw [residue_defectIntegrand_of_ne_zero hX α hz₀ hord, zeroTerm_def]
  simp

private lemma residue_defectIntegrand_pole {X : ℝ} (hX : 0 < X) (α : ℝ) {s : ℂ} (hs1 : s ≠ 1) :
    TauCeti.Contour.residue (defectIntegrand X α s) (1 - s) =
      -(gaussianPerronKernel X α (1 - s) / (1 - s)) := by
  have hz₀ : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hord : meromorphicOrderAt riemannZeta (s + (1 - s)) = ((-1 : ℤ) : WithTop ℤ) := by
    rw [add_sub_cancel]
    exact meromorphicOrderAt_riemannZeta_one
  rw [residue_defectIntegrand_of_ne_zero hX α hz₀ hord]
  simp

private lemma residue_defectIntegrand_trivialZero {X : ℝ} (hX : 0 < X) (α : ℝ) {s : ℂ}
    (hsζ : riemannZeta s ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.Contour.residue (defectIntegrand X α s) (-(2 * (m : ℂ)) - s) =
      gaussianPerronKernel X α (-(2 * (m : ℂ)) - s) / (-(2 * (m : ℂ)) - s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hζ0 : riemannZeta (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 := by
    rw [show -(2 * ((k + 1 : ℕ) : ℂ)) = -2 * ((k : ℂ) + 1) by push_cast; ring]
    exact riemannZeta_neg_two_mul_nat_add_one k
  have hz₀ : -(2 * ((k + 1 : ℕ) : ℂ)) - s ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hsζ (h ▸ hζ0))
  have hord : meromorphicOrderAt riemannZeta (s + (-(2 * ((k + 1 : ℕ) : ℂ)) - s)) =
      ((1 : ℤ) : WithTop ℤ) := by
    rw [add_sub_cancel, show -(2 * ((k + 1 : ℕ) : ℂ)) = -(2 * ((k : ℂ) + 1)) by push_cast; ring]
    exact meromorphicOrderAt_riemannZeta_neg_two_mul_succ k
  rw [residue_defectIntegrand_of_ne_zero hX α hz₀ hord]
  simp

/-! ### 5. Finite-rectangle contour shift -/

private lemma finite_rect_defect_formula {X α c d T : ℝ} {s : ℂ}
    (hX : 1 < X) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d) (hT : 2 ≤ T)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hT_avoid : ∀ u ∈ Set.Icc (s.re - d) (s.re + c),
      (u : ℂ) + ((s.im + T : ℝ) : ℂ) * Complex.I ≠ 1 ∧
      (u : ℂ) + ((s.im - T : ℝ) : ℂ) * Complex.I ≠ 1 ∧
      riemannZeta ((u : ℂ) + ((s.im + T : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
      riemannZeta ((u : ℂ) + ((s.im - T : ℝ) : ℂ) * Complex.I) ≠ 0) :
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ v in (-T)..T, defectIntegrand X α s ((c : ℂ) + (v : ℂ) * Complex.I)) -
      shiftedContourTrunc X α d T s +
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + (T : ℂ) * Complex.I)) =
      logDeriv riemannZeta s +
        Set.indicator {z : ℂ | -d < z.re ∧ z.re < c ∧ |z.im| < T}
          (fun z ↦ -(gaussianPerronKernel X α z / z)) (1 - s) +
        (∑ ρ ∈ (finite_nontrivialZeros_im_mem_Icc (s.im - (T + 1)) (s.im + (T + 1))).toFinset,
          Set.indicator {ρ : ℂ | -d < (ρ - s).re ∧ (ρ - s).re < c ∧ |(ρ - s).im| < T}
            (zeroTerm X α s) ρ) +
        (∑ m ∈ (finite_crossed_trivialZeros (c + 1) (d + 1) s).toFinset,
          Set.indicator
            {m : ℕ | -d < (-(2 * (m : ℂ)) - s).re ∧ (-(2 * (m : ℂ)) - s).re < c ∧
              |(-(2 * (m : ℂ)) - s).im| < T}
            (fun m : ℕ ↦ gaussianPerronKernel X α (-(2 * (m : ℂ)) - s) /
              (-(2 * (m : ℂ)) - s)) m) := by
  classical
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hc_pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hsc : 1 < s.re + c := by linarith [lt_of_le_of_lt (le_max_right _ _) hc]
  set z₀ : ℂ := (-d : ℂ) - (T : ℂ) * Complex.I
  set w₀ : ℂ := (c : ℂ) + (T : ℂ) * Complex.I
  have hz₀_re : z₀.re = -d := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = c := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  set U : Set ℂ := Set.Ioo (-d - 1) (c + 1) ×ℂ Set.Ioo (-(T + 1)) (T + 1)
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRU : Rectangle z₀ w₀ ⊆ U := by
    intro z hz
    simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
      uIcc_of_le (by linarith : -d ≤ c), uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  set F_nt : Finset ℂ :=
    (finite_nontrivialZeros_im_mem_Icc (s.im - (T + 1)) (s.im + (T + 1))).toFinset
  set F_triv : Finset ℕ := (finite_crossed_trivialZeros (c + 1) (d + 1) s).toFinset
  set S_nt : Finset ℂ := F_nt.image (fun ρ ↦ ρ - s)
  set S_triv : Finset ℂ := F_triv.image (fun m : ℕ ↦ -(2 * (m : ℂ)) - s)
  set S : Finset ℂ := insert 0 (insert (1 - s) (S_nt ∪ S_triv))
  have hfr_ok : ∀ z ∈ frontier (Rectangle z₀ w₀),
      z ≠ 0 ∧ s + z ≠ 1 ∧ riemannZeta (s + z) ≠ 0 := by
    intro z hz
    rw [Complex.frontier_rectangle] at hz
    simp only [hz₀_re, hw₀_re, hz₀_im, hw₀_im, uIcc_of_le (by linarith : -d ≤ c),
      uIcc_of_le (by linarith : -T ≤ T), Set.mem_union, mem_reProdIm, Set.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, _⟩
    · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at him; linarith
      have hu : s.re + z.re ∈ Set.Icc (s.re - d) (s.re + c) :=
        ⟨by linarith [hre.1], by linarith [hre.2]⟩
      have hsz : s + z = ((s.re + z.re : ℝ) : ℂ) + ((s.im - T : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [him]; ring
      rw [hsz]
      exact ⟨hz0, (hT_avoid _ hu).2.1, (hT_avoid _ hu).2.2.2⟩
    · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at him; linarith
      have hu : s.re + z.re ∈ Set.Icc (s.re - d) (s.re + c) :=
        ⟨by linarith [hre.1], by linarith [hre.2]⟩
      have hsz : s + z = ((s.re + z.re : ℝ) : ℂ) + ((s.im + T : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [him]
      rw [hsz]
      exact ⟨hz0, (hT_avoid _ hu).1, (hT_avoid _ hu).2.2.1⟩
    · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hre; linarith
      have hz_eq : z = (-d : ℂ) + (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre]
      have hz0' : (-d : ℂ) + (z.im : ℂ) * Complex.I ≠ 0 := hz_eq ▸ hz0
      rw [hz_eq]
      exact ⟨hz0', (hd_avoid z.im).1, (hd_avoid z.im).2⟩
    · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hre; linarith
      have hre_gt : 1 < (s + z).re := by simp [hre]; linarith
      have hne1 : s + z ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hre_gt; linarith
      exact ⟨hz0, hne1, riemannZeta_ne_zero_of_one_lt_re hre_gt⟩
  have hS_avoid : ∀ z ∈ S, z ∉ frontier (Rectangle z₀ w₀) := by
    intro z hz hfr
    obtain ⟨hz0, hne1, hζne⟩ := hfr_ok z hfr
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact hz0 rfl
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact hne1 (by ring)
      · rcases Finset.mem_union.mp hz2 with hnt | htriv
        · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hnt
          have hρnt := ((finite_nontrivialZeros_im_mem_Icc _ _).mem_toFinset.mp hρ).1
          rw [add_sub_cancel] at hζne
          exact hζne ((isNontrivialZero_iff ρ).mp hρnt).1
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp htriv
          have hm1 := ((finite_crossed_trivialZeros _ _ _).mem_toFinset.mp hm).1
          rw [add_sub_cancel] at hζne
          exact hζne ((riemannZeta_eq_zero_iff_nontrivial_or_trivial
            (by rw [add_sub_cancel] at hne1; exact hne1)).mpr (Or.inr ⟨m, hm1, rfl⟩))
  have hdiff : DifferentiableOn ℂ (defectIntegrand X α s) (U \ (S : Set ℂ)) := by
    intro z ⟨hzU, hzS⟩
    have hz0 : z ≠ 0 := fun h ↦ hzS (by simp [S, h])
    have hne1 : s + z ≠ 1 := fun h ↦ hzS (by
      have : z = 1 - s := eq_sub_of_add_eq' h
      simp [S, this])
    have hζne : riemannZeta (s + z) ≠ 0 := by
      intro hζ0
      rcases (riemannZeta_eq_zero_iff_nontrivial_or_trivial hne1).mp hζ0 with hnt | ⟨m, hm1, hm⟩
      · have him : (s + z).im ∈ Set.Icc (s.im - (T + 1)) (s.im + (T + 1)) := by
          simp only [Complex.add_im, Set.mem_Icc]
          exact ⟨by linarith [hzU.2.1], by linarith [hzU.2.2]⟩
        have hmem : s + z ∈ F_nt :=
          (finite_nontrivialZeros_im_mem_Icc _ _).mem_toFinset.mpr ⟨hnt, him⟩
        have hz_mem : z ∈ S_nt := Finset.mem_image.mpr ⟨s + z, hmem, by ring⟩
        exact hzS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ hz_mem))))
      · have hz_eq : z = -(2 * (m : ℂ)) - s := eq_sub_of_add_eq' hm
        have hmem : m ∈ F_triv := by
          refine (finite_crossed_trivialZeros _ _ _).mem_toFinset.mpr ⟨hm1, ?_, ?_⟩
          · rw [← hz_eq]; linarith [hzU.1.1]
          · rw [← hz_eq]; linarith [hzU.1.2]
        have hz_mem : z ∈ S_triv := Finset.mem_image.mpr ⟨m, hmem, hz_eq.symm⟩
        exact hzS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ hz_mem))))
    have hld : DifferentiableAt ℂ (fun w ↦ logDeriv riemannZeta (s + w)) z :=
      ((AnalyticAt.logDeriv (analyticOn_riemannZeta _ hne1) hζne).comp
        (analyticAt_const.add analyticAt_id)).differentiableAt
    have hkern : DifferentiableAt ℂ (fun w ↦ gaussianPerronKernel X α w / w) z :=
      ((analyticAt_gaussianPerronKernel hXpos α z).div analyticAt_id hz0).differentiableAt
    have hfun : defectIntegrand X α s =
        fun w ↦ logDeriv riemannZeta (s + w) * (gaussianPerronKernel X α w / w) :=
      funext (defectIntegrand_def X α s)
    rw [hfun]
    exact (hld.mul hkern).differentiableWithinAt
  have hmero : ∀ z ∈ S, z ∈ U → MeromorphicAt (defectIntegrand X α s) z :=
    fun z _ _ ↦ meromorphicAt_defectIntegrand hXpos α s z
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiff hmero
    (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
    (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ hmem ↦ hS_avoid _ (Finset.mem_coe.mp hmem) (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  have hcont_fr : ContinuousOn (defectIntegrand X α s) (frontier (Rectangle z₀ w₀)) :=
    (hdiff.mono fun z hz ↦ ⟨hRU ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hz),
      fun hzS ↦ hS_avoid z (Finset.mem_coe.mp hzS) hz⟩).continuousOn
  rw [Complex.integral_rectBoundary hcont_fr, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hres
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  set I_bot : ℂ :=
    ∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
  set I_top : ℂ := ∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + (T : ℂ) * Complex.I)
  set I_right : ℂ := ∫ v in (-T)..T, defectIntegrand X α s ((c : ℂ) + (v : ℂ) * Complex.I)
  set I_left : ℂ := ∫ v in (-T)..T, defectIntegrand X α s ((-d : ℂ) + (v : ℂ) * Complex.I)
  have hres' : I_bot - I_top + Complex.I * I_right - Complex.I * I_left =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ z ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 z *
          TauCeti.Contour.residue (defectIntegrand X α s) z := by
    simpa only [I_bot, I_top, I_right, I_left, smul_eq_mul, Complex.ofReal_neg] using hres
  have hLHS :
      (1 / (2 * (Real.pi : ℂ))) * I_right - shiftedContourTrunc X α d T s +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * I_bot -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * I_top =
      (I_bot - I_top + Complex.I * I_right - Complex.I * I_left) /
        (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [shiftedContourTrunc_def]
    change (1 / (2 * (Real.pi : ℂ))) * I_right - (1 / (2 * (Real.pi : ℂ))) * I_left +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * I_bot -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * I_top = _
    field_simp [hpi, Complex.I_ne_zero]
    ring
  change (1 / (2 * (Real.pi : ℂ))) * I_right - shiftedContourTrunc X α d T s +
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * I_bot -
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * I_top = _
  rw [hLHS, hres', mul_div_cancel_left₀ _ h2piI]
  have hw_eval : ∀ z ∈ S,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 z =
        if -d < z.re ∧ z.re < c ∧ |z.im| < T then 1 else 0 := by
    intro z hz
    split_ifs with hin
    · exact TauCeti.Contour.windingNumber_rectBoundary_eq_one
        ⟨⟨by rw [hz₀_re]; exact hin.1, by rw [hw₀_re]; exact hin.2.1⟩,
          ⟨by rw [hz₀_im]; linarith [(abs_lt.mp hin.2.2).1],
            by rw [hw₀_im]; linarith [(abs_lt.mp hin.2.2).2]⟩⟩
    · refine TauCeti.Contour.windingNumber_rectBoundary_eq_zero ?_
      intro hmem
      have hfr : z ∈ frontier (Rectangle z₀ w₀) := by
        rw [Complex.frontier_rectangle]
        simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
          uIcc_of_le (by linarith : -d ≤ c), uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hmem
        simp only [hz₀_re, hw₀_re, hz₀_im, hw₀_im, uIcc_of_le (by linarith : -d ≤ c),
          uIcc_of_le (by linarith : -T ≤ T), Set.mem_union, mem_reProdIm, Set.mem_Icc,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra hnotfr
        push Not at hnotfr
        have hre_ne : z.re ≠ -d ∧ z.re ≠ c := by
          constructor <;> intro h <;>
            exact absurd (hnotfr.2 (by tauto) hmem.2.1) (not_lt.mpr hmem.2.2)
        apply hin
        refine ⟨lt_of_le_of_ne hmem.1.1 (Ne.symm hre_ne.1),
          lt_of_le_of_ne hmem.1.2 hre_ne.2,
          abs_lt.mpr ⟨lt_of_le_of_ne hmem.2.1 (Ne.symm (hnotfr.1 hmem.1).1),
            lt_of_le_of_ne hmem.2.2 (hnotfr.1 hmem.1).2⟩⟩
      exact hS_avoid z hz hfr
  have h0_not : (0 : ℂ) ∉ insert (1 - s) (S_nt ∪ S_triv) := by
    intro h
    rcases Finset.mem_insert.mp h with h01 | h0u
    · exact hs1 (sub_eq_zero.mp h01.symm).symm
    · rcases Finset.mem_union.mp h0u with hnt | htriv
      · obtain ⟨ρ, hρ, hρ0⟩ := Finset.mem_image.mp hnt
        have hρnt := ((finite_nontrivialZeros_im_mem_Icc _ _).mem_toFinset.mp hρ).1
        exact hsζ ((sub_eq_zero.mp hρ0) ▸ ((isNontrivialZero_iff ρ).mp hρnt).1)
      · obtain ⟨m, hm, hm0⟩ := Finset.mem_image.mp htriv
        have hm1 := ((finite_crossed_trivialZeros _ _ _).mem_toFinset.mp hm).1
        have hs_eq : s = -(2 * (m : ℂ)) := (sub_eq_zero.mp hm0).symm
        exact hsζ ((riemannZeta_eq_zero_iff_nontrivial_or_trivial hs1).mpr (Or.inr ⟨m, hm1, hs_eq⟩))
  have h1_not : (1 - s) ∉ S_nt ∪ S_triv := by
    intro h
    rcases Finset.mem_union.mp h with hnt | htriv
    · obtain ⟨ρ, hρ, hρ1⟩ := Finset.mem_image.mp hnt
      have hρnt := ((finite_nontrivialZeros_im_mem_Icc _ _).mem_toFinset.mp hρ).1
      exact hρnt.ne_one (sub_left_inj.mp hρ1)
    · obtain ⟨m, _, hm1⟩ := Finset.mem_image.mp htriv
      have hre := congrArg Complex.re (sub_left_inj.mp hm1)
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdisj : Disjoint S_nt S_triv := by
    rw [Finset.disjoint_left]
    intro z hnt htriv
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hnt
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp htriv
    have hρnt := ((finite_nontrivialZeros_im_mem_Icc _ _).mem_toFinset.mp hρ).1
    have hre := congrArg Complex.re (sub_left_inj.mp hm)
    simp at hre
    linarith [((isNontrivialZero_iff ρ).mp hρnt).2.1, Nat.cast_nonneg (α := ℝ) m]
  have hsum_split :
      ∑ z ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 z *
          TauCeti.Contour.residue (defectIntegrand X α s) z =
        TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 0 *
            TauCeti.Contour.residue (defectIntegrand X α s) 0 +
          TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 (1 - s) *
            TauCeti.Contour.residue (defectIntegrand X α s) (1 - s) +
          (∑ z ∈ S_nt, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 z *
            TauCeti.Contour.residue (defectIntegrand X α s) z) +
          (∑ z ∈ S_triv, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 z *
            TauCeti.Contour.residue (defectIntegrand X α s) z) := by
    simp only [S]
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_union hdisj]
    ring
  rw [hsum_split]
  have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 0 = 1 := by
    have hcond : -d < (0 : ℂ).re ∧ (0 : ℂ).re < c ∧ |(0 : ℂ).im| < T :=
      ⟨by simp [hd], by simp [hc_pos], by simp; linarith⟩
    rw [hw_eval 0 (Finset.mem_insert_self _ _), ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
  have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 (1 - s) =
      if -d < (1 - s).re ∧ (1 - s).re < c ∧ |(1 - s).im| < T then 1 else 0 :=
    hw_eval (1 - s) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hterm0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 0 *
      TauCeti.Contour.residue (defectIntegrand X α s) 0 = logDeriv riemannZeta s := by
    rw [hw0, one_mul, residue_defectIntegrand_zero hXpos α hs1 hsζ]
  have hterm1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 (1 - s) *
      TauCeti.Contour.residue (defectIntegrand X α s) (1 - s) =
        Set.indicator {z : ℂ | -d < z.re ∧ z.re < c ∧ |z.im| < T}
          (fun z ↦ -(gaussianPerronKernel X α z / z)) (1 - s) := by
    rw [hw1, residue_defectIntegrand_pole hXpos α hs1, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hsum_nt :
      ∑ z ∈ S_nt, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 z *
          TauCeti.Contour.residue (defectIntegrand X α s) z =
        ∑ ρ ∈ F_nt,
          Set.indicator {ρ : ℂ | -d < (ρ - s).re ∧ (ρ - s).re < c ∧ |(ρ - s).im| < T}
            (zeroTerm X α s) ρ := by
    rw [Finset.sum_image (fun a _ b _ h ↦ sub_left_inj.mp h)]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hρS : ρ - s ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)))
    have hρnt := ((finite_nontrivialZeros_im_mem_Icc _ _).mem_toFinset.mp hρ).1
    rw [hw_eval (ρ - s) hρS, residue_defectIntegrand_nontrivialZero hXpos α hsζ hρnt,
      Set.indicator_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hsum_triv :
      ∑ z ∈ S_triv, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 z *
          TauCeti.Contour.residue (defectIntegrand X α s) z =
        ∑ m ∈ F_triv,
          Set.indicator
            {m : ℕ | -d < (-(2 * (m : ℂ)) - s).re ∧ (-(2 * (m : ℂ)) - s).re < c ∧
              |(-(2 * (m : ℂ)) - s).im| < T}
            (fun m : ℕ ↦ gaussianPerronKernel X α (-(2 * (m : ℂ)) - s) /
              (-(2 * (m : ℂ)) - s)) m := by
    have hinj : ∀ a ∈ F_triv, ∀ b ∈ F_triv,
        -(2 * (a : ℂ)) - s = -(2 * (b : ℂ)) - s → a = b := by
      intro a _ b _ h
      have hre := congrArg Complex.re (sub_left_inj.mp h)
      simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
      exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmS : -(2 * (m : ℂ)) - s ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)))
    have hm1 := ((finite_crossed_trivialZeros _ _ _).mem_toFinset.mp hm).1
    rw [hw_eval _ hmS, residue_defectIntegrand_trivialZero hXpos α hsζ hm1, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [hterm0, hterm1, hsum_nt, hsum_triv]

/-! ### 6. Passage to the limit `j → ∞` along admissible heights -/

private lemma tendsto_horizontal_integral_zero {X α c d : ℝ} {T : ℕ → ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hT : IsAdmissibleHeightSeq (s.re - d) (s.re + c) s.im T) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun j ↦
      ∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hYpos : 0 < Real.log X := Real.log_pos hX
  have hc_pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  set A : ℝ := α ^ 2 * Real.log X
  have hA : 0 < A := by positivity
  obtain ⟨C, hC_pos, hC⟩ := hT.logDeriv_bound
  set M : ℝ := C * X ^ c * Real.exp (A * (max c d) ^ 2) * |c - (-d)|
  have hM_nn : 0 ≤ M := by positivity
  have hdom_tendsto : Tendsto (fun j ↦ M / (A * T j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j ↦ (A * T j)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hT.tendsto.const_mul_atTop hA)
    simpa [div_eq_mul_inv] using hinv.const_mul M
  refine squeeze_zero_norm (fun j ↦ ?_) hdom_tendsto
  have hTj_ge : 2 ≤ T j := hT.two_le j
  have hTj_pos : 0 < T j := by linarith
  have hsgn_sq : (sgn * T j) ^ 2 = (T j) ^ 2 := by
    rcases hsgn with rfl | rfl <;> ring
  have hsgn_abs : |sgn * T j| = T j := by
    rcases hsgn with rfl | rfl
    · simp [abs_of_pos hTj_pos]
    · simp [abs_of_pos hTj_pos]
  have hlog_le : Real.log (T j) ≤ T j := by
    linarith [Real.log_le_sub_one_of_pos hTj_pos]
  have hlog_nn : 0 ≤ Real.log (T j) := Real.log_nonneg (by linarith)
  have hexp_le : Real.exp (-A * (T j) ^ 2) ≤ 1 / (A * (T j) ^ 2) := by
    rw [show -A * (T j) ^ 2 = -(A * (T j) ^ 2) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (A * (T j) ^ 2)])
  have hbound_pt : ∀ u ∈ Set.uIoc (-d) c,
      ‖defectIntegrand X α s ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I)‖ ≤
        C * X ^ c * Real.exp (A * (max c d) ^ 2) / (A * T j) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : -d ≤ c)] at hu
    have hu_Icc : s.re + u ∈ Set.Icc (s.re - d) (s.re + c) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsz : s + ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I) =
        ((s.re + u : ℝ) : ℂ) + ((s.im + sgn * T j : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hld : ‖logDeriv riemannZeta (s + ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I))‖ ≤
        C * (Real.log (T j)) ^ 2 := by
      rw [hsz]
      rcases hsgn with rfl | rfl
      · simpa using (hC j (s.re + u) hu_Icc).1
      · simpa [sub_eq_add_neg] using (hC j (s.re + u) hu_Icc).2
    have hnorm_z : T j ≤ ‖(u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I‖ := by
      have h := Complex.abs_im_le_norm ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I)
      simpa [hsgn_abs] using h
    have hu_sq : u ^ 2 ≤ (max c d) ^ 2 := by
      have habs : |u| ≤ max c d := abs_le.mpr
        ⟨by linarith [hu.1, le_max_right c d], hu.2.trans (le_max_left c d)⟩
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ max c d)])
    have hkern :
        ‖gaussianPerronKernel X α ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I) /
            ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I)‖ ≤
          X ^ c * Real.exp (A * (max c d) ^ 2) * Real.exp (-A * (T j) ^ 2) / T j := by
      rw [norm_gaussianPerronKernel_div_add_mul_I hXpos]
      have hXu : X ^ u ≤ X ^ c := Real.rpow_le_rpow_of_exponent_le hX.le hu.2
      have hexp : Real.exp (A * (u ^ 2 - (sgn * T j) ^ 2)) ≤
          Real.exp (A * (max c d) ^ 2) * Real.exp (-A * (T j) ^ 2) := by
        rw [← Real.exp_add, hsgn_sq]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hprod : X ^ u * Real.exp (A * (u ^ 2 - (sgn * T j) ^ 2)) ≤
          X ^ c * Real.exp (A * (max c d) ^ 2) * Real.exp (-A * (T j) ^ 2) := by
        calc X ^ u * Real.exp (A * (u ^ 2 - (sgn * T j) ^ 2))
            ≤ X ^ c * (Real.exp (A * (max c d) ^ 2) * Real.exp (-A * (T j) ^ 2)) :=
              mul_le_mul hXu hexp (Real.exp_nonneg _) (Real.rpow_nonneg hXpos.le _)
          _ = X ^ c * Real.exp (A * (max c d) ^ 2) * Real.exp (-A * (T j) ^ 2) := by ring
      exact div_le_div₀ (by positivity) hprod hTj_pos hnorm_z
    rw [defectIntegrand_def, norm_mul]
    have hstep1 := mul_le_mul hld hkern (norm_nonneg _) (by positivity)
    have hstep2 : (Real.log (T j)) ^ 2 * (Real.exp (-A * (T j) ^ 2) / T j) ≤ 1 / (A * T j) := by
      have hsq : (Real.log (T j)) ^ 2 ≤ (T j) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hlog_nn, abs_of_pos hTj_pos]; exact hlog_le)
      calc (Real.log (T j)) ^ 2 * (Real.exp (-A * (T j) ^ 2) / T j)
          ≤ (T j) ^ 2 * ((1 / (A * (T j) ^ 2)) / T j) :=
            mul_le_mul hsq (div_le_div_of_nonneg_right hexp_le hTj_pos.le)
              (by positivity) (by positivity)
        _ = 1 / (A * T j) := by field_simp [hA.ne', hTj_pos.ne']
    calc ‖logDeriv riemannZeta (s + ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I))‖ *
          ‖gaussianPerronKernel X α ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I) /
            ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I)‖
        ≤ (C * (Real.log (T j)) ^ 2) *
            (X ^ c * Real.exp (A * (max c d) ^ 2) * Real.exp (-A * (T j) ^ 2) / T j) := hstep1
      _ = C * X ^ c * Real.exp (A * (max c d) ^ 2) *
            ((Real.log (T j)) ^ 2 * (Real.exp (-A * (T j) ^ 2) / T j)) := by ring
      _ ≤ C * X ^ c * Real.exp (A * (max c d) ^ 2) * (1 / (A * T j)) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = C * X ^ c * Real.exp (A * (max c d) ^ 2) / (A * T j) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
  calc ‖∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + ((sgn * T j : ℝ) : ℂ) * Complex.I)‖
      ≤ C * X ^ c * Real.exp (A * (max c d) ^ 2) / (A * T j) * |c - (-d)| := hint
    _ = M / (A * T j) := by dsimp [M]; ring

private lemma tendsto_truncated_crossedZeroSum {X α c d : ℝ} {T : ℕ → ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hsζ : riemannZeta s ≠ 0)
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun j ↦
      ∑ ρ ∈ (finite_nontrivialZeros_im_mem_Icc (s.im - (T j + 1)) (s.im + (T j + 1))).toFinset,
        Set.indicator {ρ : ℂ | -d < (ρ - s).re ∧ (ρ - s).re < c ∧ |(ρ - s).im| < T j}
          (zeroTerm X α s) ρ)
      atTop (𝓝 (crossedZeroSum X α c d s)) := by
  classical
  let g : ℂ → ℂ := fun ρ ↦
    Set.indicator {ρ : ℂ | IsNontrivialZero ρ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
      (zeroTerm X α s) ρ
  have hsum : HasSum g (crossedZeroSum X α c d s) :=
    (summable_crossedZeroTerm hX hα hsζ c d).hasSum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hsum ε hε
  let R : ℝ := ∑ ρ ∈ F₀, |(ρ - s).im| + 1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hT.eventually (Filter.eventually_gt_atTop R))
  refine ⟨N, fun j hj ↦ ?_⟩
  have hTj_gt : R < T j := hN j hj
  let S_j : Finset ℂ :=
    (finite_nontrivialZeros_im_mem_Icc (s.im - (T j + 1)) (s.im + (T j + 1))).toFinset
  let F_j : Finset ℂ := S_j.filter (fun ρ ↦ |(ρ - s).im| < T j)
  have hsum_eq :
      (∑ ρ ∈ S_j,
        Set.indicator {ρ : ℂ | -d < (ρ - s).re ∧ (ρ - s).re < c ∧ |(ρ - s).im| < T j}
          (zeroTerm X α s) ρ) =
      ∑ ρ ∈ F_j ∪ F₀, g ρ := by
    have h1 : (∑ ρ ∈ S_j,
        Set.indicator {ρ : ℂ | -d < (ρ - s).re ∧ (ρ - s).re < c ∧ |(ρ - s).im| < T j}
          (zeroTerm X α s) ρ) = ∑ ρ ∈ F_j, g ρ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hnt : IsNontrivialZero ρ :=
        ((finite_nontrivialZeros_im_mem_Icc _ _).mem_toFinset.mp hρ).1
      dsimp only [g]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> tauto
    rw [h1]
    refine Finset.sum_subset Finset.subset_union_left fun ρ hρU hρF ↦ ?_
    have hρ0 : ρ ∈ F₀ := by
      rcases Finset.mem_union.mp hρU with h | h
      · exact absurd h hρF
      · exact h
    have hleR : |(ρ - s).im| < R := by
      have hsingle : |(ρ - s).im| ≤ ∑ z ∈ F₀, |(z - s).im| :=
        Finset.single_le_sum (f := fun z ↦ |(z - s).im|) (fun _ _ ↦ abs_nonneg _) hρ0
      linarith
    have him_lt : |(ρ - s).im| < T j := hleR.trans hTj_gt
    dsimp only [g]
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨hnt, _, _⟩
    apply hρF
    rw [Finset.mem_filter]
    refine ⟨?_, him_lt⟩
    rw [(finite_nontrivialZeros_im_mem_Icc _ _).mem_toFinset]
    have him_abs : |ρ.im - s.im| < T j := by simpa [Complex.sub_im] using him_lt
    have hIcc := abs_lt.mp him_abs
    exact ⟨hnt, by linarith, by linarith⟩
  rw [hsum_eq]
  exact hF₀ (F_j ∪ F₀) Finset.subset_union_right

/-! ### 7. Main explicit formula theorems -/

/-- Convergence of the truncated shifted vertical contour integral along any admissible height
sequence to the explicit-formula remainder value. -/
theorem tendsto_shiftedContourTrunc {X α c d : ℝ} {T : ℕ → ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hT : IsAdmissibleHeightSeq (s.re - d) (s.re + c) s.im T) :
    Tendsto (fun j ↦ shiftedContourTrunc X α d (T j) s) atTop
      (𝓝 ((smoothedPrimeField X α s - logDeriv riemannZeta s) -
        (crossedZeroSum X α c d s + poleContribution X α c d s +
          trivialZeroContribution X α c d s))) := by
  classical
  have hright : Tendsto (fun j ↦
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ v in (-T j)..(T j), defectIntegrand X α s ((c : ℂ) + (v : ℂ) * Complex.I))
      atTop (𝓝 (smoothedPrimeField X α s)) := by
    have hint : Integrable (fun v : ℝ ↦
        defectIntegrand X α s ((c : ℂ) + (v : ℂ) * Complex.I)) :=
      verticalIntegrable_smoothedPrime hX hα hc
    have htend := MeasureTheory.intervalIntegral_tendsto_integral hint
      (Filter.tendsto_neg_atTop_atBot.comp hT.tendsto) hT.tendsto
    have hmul := htend.const_mul (1 / (2 * (Real.pi : ℂ)))
    rw [← verticalLineIntegral_def] at hmul
    have hEq : verticalLineIntegral c (defectIntegrand X α s) = smoothedPrimeField X α s := by
      rw [← smoothedPrimeIntegral_eq_smoothedPrimeField hX hα hc, smoothedPrimeIntegral_def]
      rfl
    rwa [hEq] at hmul
  have hbot : Tendsto (fun j ↦
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + ((-T j : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have h0 := (tendsto_horizontal_integral_zero hX hα hc hd hT (-1) (Or.inr rfl)).const_mul
      (1 / (2 * (Real.pi : ℂ) * Complex.I))
    simpa [neg_one_mul] using h0
  have htop : Tendsto (fun j ↦
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + (T j : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have h0 := (tendsto_horizontal_integral_zero hX hα hc hd hT 1 (Or.inl rfl)).const_mul
      (1 / (2 * (Real.pi : ℂ) * Complex.I))
    simpa [one_mul] using h0
  have hZ := tendsto_truncated_crossedZeroSum (c := c) (d := d) hX hα hsζ hT.tendsto
  have hP : Tendsto (fun j ↦
      Set.indicator {z : ℂ | -d < z.re ∧ z.re < c ∧ |z.im| < T j}
        (fun z ↦ -(gaussianPerronKernel X α z / z)) (1 - s))
      atTop (𝓝 (poleContribution X α c d s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.tendsto.eventually (Filter.eventually_gt_atTop |(1 - s).im|)] with j hj
    rw [poleContribution_def, Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> tauto
  have hTr : Tendsto (fun j ↦
      ∑ m ∈ (finite_crossed_trivialZeros (c + 1) (d + 1) s).toFinset,
        Set.indicator
          {m : ℕ | -d < (-(2 * (m : ℂ)) - s).re ∧ (-(2 * (m : ℂ)) - s).re < c ∧
            |(-(2 * (m : ℂ)) - s).im| < T j}
          (fun m : ℕ ↦ gaussianPerronKernel X α (-(2 * (m : ℂ)) - s) /
            (-(2 * (m : ℂ)) - s)) m)
      atTop (𝓝 (trivialZeroContribution X α c d s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.tendsto.eventually (Filter.eventually_gt_atTop |s.im|)] with j hj
    rw [trivialZeroContribution_eq_sum]
    have hsub : (finite_crossed_trivialZeros c d s).toFinset ⊆
        (finite_crossed_trivialZeros (c + 1) (d + 1) s).toFinset := by
      intro m hm
      have h := (finite_crossed_trivialZeros c d s).mem_toFinset.mp hm
      exact (finite_crossed_trivialZeros (c + 1) (d + 1) s).mem_toFinset.mpr
        ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have h := (finite_crossed_trivialZeros c d s).mem_toFinset.mp hm
      have him : |(-(2 * (m : ℂ)) - s).im| < T j := by
        simpa [Complex.sub_im, Complex.neg_im, abs_neg] using hj
      have hmem : m ∈ {m : ℕ | -d < (-(2 * (m : ℂ)) - s).re ∧ (-(2 * (m : ℂ)) - s).re < c ∧
          |(-(2 * (m : ℂ)) - s).im| < T j} := ⟨h.2.1, h.2.2, him⟩
      exact Set.indicator_of_mem hmem _
    · intro m hm_big hm_small
      have hbig := (finite_crossed_trivialZeros (c + 1) (d + 1) s).mem_toFinset.mp hm_big
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨hlo, hhi, _⟩
      exact hm_small ((finite_crossed_trivialZeros c d s).mem_toFinset.mpr ⟨hbig.1, hlo, hhi⟩)
  have hcomb : Tendsto (fun j ↦
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ v in (-T j)..(T j), defectIntegrand X α s ((c : ℂ) + (v : ℂ) * Complex.I)) +
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + ((-T j : ℝ) : ℂ) * Complex.I)) -
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ u in (-d)..c, defectIntegrand X α s ((u : ℂ) + (T j : ℂ) * Complex.I)) -
      (logDeriv riemannZeta s +
        Set.indicator {z : ℂ | -d < z.re ∧ z.re < c ∧ |z.im| < T j}
          (fun z ↦ -(gaussianPerronKernel X α z / z)) (1 - s) +
        (∑ ρ ∈ (finite_nontrivialZeros_im_mem_Icc (s.im - (T j + 1)) (s.im + (T j + 1))).toFinset,
          Set.indicator {ρ : ℂ | -d < (ρ - s).re ∧ (ρ - s).re < c ∧ |(ρ - s).im| < T j}
            (zeroTerm X α s) ρ) +
        (∑ m ∈ (finite_crossed_trivialZeros (c + 1) (d + 1) s).toFinset,
          Set.indicator
            {m : ℕ | -d < (-(2 * (m : ℂ)) - s).re ∧ (-(2 * (m : ℂ)) - s).re < c ∧
              |(-(2 * (m : ℂ)) - s).im| < T j}
            (fun m : ℕ ↦ gaussianPerronKernel X α (-(2 * (m : ℂ)) - s) /
              (-(2 * (m : ℂ)) - s)) m)))
      atTop (𝓝 ((smoothedPrimeField X α s + 0 - 0) -
        (logDeriv riemannZeta s + poleContribution X α c d s +
          crossedZeroSum X α c d s + trivialZeroContribution X α c d s))) :=
    (((hright.add hbot).sub htop).sub (((tendsto_const_nhds.add hP).add hZ).add hTr))
  have hlim_eq :
      (smoothedPrimeField X α s + 0 - 0) -
          (logDeriv riemannZeta s + poleContribution X α c d s +
            crossedZeroSum X α c d s + trivialZeroContribution X α c d s) =
        (smoothedPrimeField X α s - logDeriv riemannZeta s) -
          (crossedZeroSum X α c d s + poleContribution X α c d s +
            trivialZeroContribution X α c d s) := by
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr fun j ↦ ?_
  have hrect := finite_rect_defect_formula (X := X) (α := α) hX hs1 hsζ hc hd (hT.two_le j)
    hd_avoid (fun u hu ↦ hT.avoids j hu)
  linear_combination hrect

/-- The truncated shifted contour integrals converge to `shiftedContourLimit`. -/
theorem tendsto_shiftedContourTrunc_lim {X α c d : ℝ} {T : ℕ → ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hT : IsAdmissibleHeightSeq (s.re - d) (s.re + c) s.im T) :
    Tendsto (fun j ↦ shiftedContourTrunc X α d (T j) s) atTop
      (𝓝 (shiftedContourLimit X α d T s)) := by
  have ht := tendsto_shiftedContourTrunc hX hα hs1 hsζ hc hd hd_avoid hT
  rwa [shiftedContourLimit_def, ht.limUnder_eq]

/-- **Explicit field-defect formula**: for $X > 1$, $\alpha > 0$, $s$ neither a zero nor the pole
$1$ of $\zeta$, $c > \max(0, 1 - \mathrm{Re}(s))$, $d > 0$ avoiding poles on
$\mathrm{Re}(z) = -d$, and any admissible height sequence $T_j$,
$$P_{X,\alpha}(s) - \frac{\zeta'}{\zeta}(s)
  = \mathcal{Z}_{X,\alpha}(s) + \mathcal{P}_{X,\alpha}(s)
    + \mathcal{T}_{X,\alpha}(s) + R_{X,\alpha,d}(s).$$ -/
theorem explicit_field_defect {X α c d : ℝ} {T : ℕ → ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hT : IsAdmissibleHeightSeq (s.re - d) (s.re + c) s.im T) :
    smoothedPrimeField X α s - logDeriv riemannZeta s =
      crossedZeroSum X α c d s + poleContribution X α c d s +
        trivialZeroContribution X α c d s + shiftedContourLimit X α d T s := by
  have ht := tendsto_shiftedContourTrunc hX hα hs1 hsζ hc hd hd_avoid hT
  have hlim : shiftedContourLimit X α d T s =
      (smoothedPrimeField X α s - logDeriv riemannZeta s) -
        (crossedZeroSum X α c d s + poleContribution X α c d s +
          trivialZeroContribution X α c d s) := by
    rw [shiftedContourLimit_def, ht.limUnder_eq]
  linear_combination -hlim

/-- **Explicit prime-force defect formula**:
$$\Delta_{X,\alpha}(s) = \left(\mathrm{Re}(s) - \frac{1}{2}\right)
  \mathrm{Re}\!\left[\mathcal{Z}_{X,\alpha}(s) + \mathcal{P}_{X,\alpha}(s)
    + \mathcal{T}_{X,\alpha}(s) + R_{X,\alpha,d}(s)\right].$$ -/
theorem explicit_defect {X α c d : ℝ} {T : ℕ → ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hT : IsAdmissibleHeightSeq (s.re - d) (s.re + c) s.im T) :
    primeForceDefect X α s =
      (s.re - 1 / 2) *
        (crossedZeroSum X α c d s + poleContribution X α c d s +
          trivialZeroContribution X α c d s + shiftedContourLimit X α d T s).re := by
  rw [primeForceDefect_def, explicit_field_defect hX hα hs1 hsζ hc hd hd_avoid hT]

/-- The limiting shifted-contour integral is independent of the choice of admissible height
sequence. -/
theorem shiftedContourLimit_congr {X α c d : ℝ} {T₁ T₂ : ℕ → ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hT₁ : IsAdmissibleHeightSeq (s.re - d) (s.re + c) s.im T₁)
    (hT₂ : IsAdmissibleHeightSeq (s.re - d) (s.re + c) s.im T₂) :
    shiftedContourLimit X α d T₁ s = shiftedContourLimit X α d T₂ s := by
  have h1 := explicit_field_defect hX hα hs1 hsζ hc hd hd_avoid hT₁
  have h2 := explicit_field_defect hX hα hs1 hsζ hc hd hd_avoid hT₂
  linear_combination h2 - h1

/-- Whenever the shifted-line integrand is absolutely integrable along $\mathrm{Re}(z) = -d$,
the limiting shifted-contour integral equals the ordinary vertical-line integral. -/
theorem shiftedContourLimit_eq_verticalLineIntegral {X α d : ℝ} {T : ℕ → ℝ} {s : ℂ}
    (hT : Tendsto T atTop atTop)
    (hint : Complex.VerticalIntegrable (defectIntegrand X α s) (-d)) :
    shiftedContourLimit X α d T s = verticalLineIntegral (-d) (defectIntegrand X α s) := by
  have htend := (MeasureTheory.intervalIntegral_tendsto_integral hint
    (Filter.tendsto_neg_atTop_atBot.comp hT) hT).const_mul (1 / (2 * (Real.pi : ℂ)))
  have htend' : Tendsto (fun j ↦ shiftedContourTrunc X α d (T j) s) atTop
      (𝓝 (verticalLineIntegral (-d) (defectIntegrand X α s))) := by
    simpa only [shiftedContourTrunc_def, verticalLineIntegral_def, Function.comp_apply,
      Complex.ofReal_neg] using htend
  rw [shiftedContourLimit_def]
  exact htend'.limUnder_eq

/-- Explicit field-defect formula when the shifted-line integral is absolutely convergent,
expressed directly in terms of `verticalLineIntegral`. -/
theorem explicit_field_defect_of_verticalIntegrable {X α c d : ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hint : Complex.VerticalIntegrable (defectIntegrand X α s) (-d)) :
    smoothedPrimeField X α s - logDeriv riemannZeta s =
      crossedZeroSum X α c d s + poleContribution X α c d s +
        trivialZeroContribution X α c d s +
        verticalLineIntegral (-d) (defectIntegrand X α s) := by
  have hc_pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hAB : s.re - d < s.re + c := by linarith
  have hT := canonicalAdmissibleSeq_spec hAB s.im
  rw [explicit_field_defect hX hα hs1 hsζ hc hd hd_avoid hT,
    shiftedContourLimit_eq_verticalLineIntegral hT.tendsto hint]

/-- Explicit prime-force defect formula when the shifted-line integral is absolutely convergent,
expressed directly in terms of `verticalLineIntegral`. -/
theorem explicit_defect_of_verticalIntegrable {X α c d : ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hint : Complex.VerticalIntegrable (defectIntegrand X α s) (-d)) :
    primeForceDefect X α s =
      (s.re - 1 / 2) *
        (crossedZeroSum X α c d s + poleContribution X α c d s +
          trivialZeroContribution X α c d s +
          verticalLineIntegral (-d) (defectIntegrand X α s)).re := by
  rw [primeForceDefect_def,
    explicit_field_defect_of_verticalIntegrable hX hα hs1 hsζ hc hd hd_avoid hint]

/-! ### 8. Explicit nonlocal remainder formula -/

/-- **Explicit nonlocal remainder formula**: when a simple non-trivial zero $\rho_0$ is crossed
by the contour shift, subtracting its local contribution $\mathcal{L}_{\rho_0,X,\alpha}(s)$ from
$\Delta_{X,\alpha}(s)$ leaves the non-selected crossed zeros, the pole term, the trivial-zero
term, and the shifted-contour term. -/
theorem explicit_nonlocal_remainder {ρ₀ : ℂ} {X α c d : ℝ} {T : ℕ → ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hT : IsAdmissibleHeightSeq (s.re - d) (s.re + c) s.im T)
    (hρ₀ : IsSimpleNontrivialZero ρ₀) (hlo : -d < (ρ₀ - s).re) (hhi : (ρ₀ - s).re < c) :
    nonlocalRemainder ρ₀ X α s =
      (s.re - 1 / 2) * (nonSelectedZeroSum ρ₀ X α c d s).re +
        (s.re - 1 / 2) * (poleContribution X α c d s).re +
        (s.re - 1 / 2) * (trivialZeroContribution X α c d s).re +
        (s.re - 1 / 2) * (shiftedContourLimit X α d T s).re := by
  rw [nonlocalRemainder_def, explicit_defect hX hα hs1 hsζ hc hd hd_avoid hT,
    crossedZeroSum_eq_add_nonSelectedZeroSum hX hα hsζ hρ₀ hlo hhi, singleZeroLocal_def]
  simp only [Complex.add_re]
  ring

/-- Explicit nonlocal remainder formula when the shifted-line integral is absolutely convergent,
expressed directly in terms of `verticalLineIntegral`. -/
theorem explicit_nonlocal_remainder_of_verticalIntegrable {ρ₀ : ℂ} {X α c d : ℝ} {s : ℂ}
    (hX : 1 < X) (hα : 0 < α) (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0)
    (hc : max 0 (1 - s.re) < c) (hd : 0 < d)
    (hd_avoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0)
    (hint : Complex.VerticalIntegrable (defectIntegrand X α s) (-d))
    (hρ₀ : IsSimpleNontrivialZero ρ₀) (hlo : -d < (ρ₀ - s).re) (hhi : (ρ₀ - s).re < c) :
    nonlocalRemainder ρ₀ X α s =
      (s.re - 1 / 2) * (nonSelectedZeroSum ρ₀ X α c d s).re +
        (s.re - 1 / 2) * (poleContribution X α c d s).re +
        (s.re - 1 / 2) * (trivialZeroContribution X α c d s).re +
        (s.re - 1 / 2) * (verticalLineIntegral (-d) (defectIntegrand X α s)).re := by
  have hc_pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hAB : s.re - d < s.re + c := by linarith
  have hT := canonicalAdmissibleSeq_spec hAB s.im
  rw [explicit_nonlocal_remainder hX hα hs1 hsζ hc hd hd_avoid hT hρ₀ hlo hhi,
    shiftedContourLimit_eq_verticalLineIntegral hT.tendsto hint]

end Papers.arxiv_2607_04316
