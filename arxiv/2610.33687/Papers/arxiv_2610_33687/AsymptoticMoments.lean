module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2610_33687.ExactMoments

import Papers.arxiv_2610_33687.MainTermAsymptotics
import Papers.arxiv_2610_33687.Variance

/-!
# Sample Covariance Matrices from Large Fold Tensor Vectors: Asymptotic Moments

Exact and asymptotic first-moment formulas for the normalized tensor sample covariance matrix,
quantitative non-crossing main-term and crossing remainder estimates, the relative-error moment
expansion, the fixed-order asymptotic moment theorem for the raw tensor sample covariance matrix,
and the expectation and simultaneous almost sure asymptotic moment formulas for the normalized
tensor sample covariance matrix.

## Main declarations
- `integral_trace_tensorSampleCov_eq_pow_mul_sum`,
  `integral_trace_normalizedTensorSampleCov_eq_sum`,
  `mul_integral_trace_normalizedTensorSampleCov_eq_sum`,
  `integral_re_trace_normalizedTensorSampleCov_eq_sum`,
  `integral_re_trace_normalizedTensorSampleCov_pow_one_eq_sum`: exact first-moment
  trace identities for $M_{n,k,m}$ and $\widetilde{M}_{n,k,m}$.
- `tendsto_integral_re_trace_normalizedTensorSampleCov`,
  `tendsto_integral_re_trace_normalizedTensorSampleCov_and_pos`,
  `tendsto_integral_trace_normalizedTensorSampleCov`,
  `ae_tendsto_re_trace_normalizedTensorSampleCov`: limiting first spectral moment
  $n^{-k} \mathbb{E}[\mathrm{Tr}\, \widetilde{M}_{n,k,m}] \to c m_1^{(\tau)} > 0$ in expectation and
  almost surely.
- `isBigO_noncrossing_leadingSum_sub_mainTerm`,
  `isBigO_crossingMomentRemainder`,
  `isBigO_crossingMomentRemainder_div_normMomentSum_pow`,
  `isBigO_integral_re_trace_tensorSampleCov_pow_div_mainTerm_sub_one`,
  `exists_isBigO_integral_re_trace_tensorSampleCov_pow`,
  `exists_isBigO_integral_trace_tensorSampleCov_pow`: non-crossing main-term
  error, crossing remainder bounds, and quantitative relative-error moment expansion.
- `tendsto_integral_re_trace_tensorSampleCov_pow_div_mainTerm`,
  `tendsto_integral_trace_tensorSampleCov_pow_div_mainTerm`,
  `isEquivalent_integral_re_trace_tensorSampleCov_pow`,
  `exists_isLittleO_integral_re_trace_tensorSampleCov_pow`,
  `exists_isLittleO_integral_trace_tensorSampleCov_pow`: asymptotic moment
  formula for $n^{-k} \mathbb{E}[\mathrm{Tr}\, M_{n,k,m}^p]$.
- `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm`,
  `tendsto_integral_trace_normalizedTensorSampleCov_pow_div_mainTerm`,
  `isEquivalent_integral_re_trace_normalizedTensorSampleCov_pow`,
  `exists_isLittleO_integral_re_trace_normalizedTensorSampleCov_pow`,
  `exists_isLittleO_integral_trace_normalizedTensorSampleCov_pow`,
  `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm`,
  `ae_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm`,
  `ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow`,
  `ae_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow`,
  `ae_forall_exists_isLittleO_trace_normalizedTensorSampleCov_pow`,
  `ae_exists_isLittleO_trace_normalizedTensorSampleCov_pow`: expectation and
  simultaneous almost sure asymptotic moment formulas for $\widetilde{M}_{n,k,m}$.

## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 1: `\label{Thm-main}`,
    `\label{eq-example-first-moment}`.
  - Section 4: `\label{thm-moment-relative-error}`, `\label{eq-crossing-relative-scale}`.
  - Section 6: `\label{cor-normalized-moment-as}`,
    `\label{eq-example-quadratic-first-as}`.

## Formalization notes
None.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_33687

/-! ### Exact and Asymptotic First Moment -/

section FirstMoment
private lemma integral_trace_raw_pow_eq_ofReal_re {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (p : ℕ) :
    (∫ ω, (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P) =
      ((∫ ω, ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (coe_re_trace_tensorSampleCov_pow τ (fun α l b ↦ y α l b ω) p).symm), integral_complex_ofReal]
private lemma integral_trace_norm_pow_eq_ofReal_re {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (p : ℕ) :
    (∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P) =
      ((∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (coe_re_trace_normalizedTensorSampleCov_pow τ (fun α l b ↦ y α l b ω) p).symm),
    integral_complex_ofReal]
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
private lemma singleFactorMoment_fin_one_eq_natCast (hξ : IsAdmissibleBaseEntry ξ P) {n m : ℕ}
    (α : Fin 1 → Fin m) : singleFactorMoment ξ P n α = (n : ℂ) := by
  rw [singleFactorMoment_eq_sum_walkEntryMoment hξ le_rfl α]
  have hwalk : ∀ i : Fin 1 → Fin n, walkEntryMoment ξ P i α = 1 := fun i ↦ by
    have hbal : IsBalancedMomentGraph i α :=
      isBalancedMomentGraph_iff.mpr fun a b ↦ by rw [upEdgeMult_def, downEdgeMult_def]; rfl
    rw [walkEntryMoment_eq_prod_absMoment_of_isBalancedMomentGraph hbal]
    have hprod : (∏ a : Fin m, ∏ b : Fin n, absMoment ξ P (2 * reducedEdgeMult i α a b)) = 1 :=
      Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b _ ↦ by
        rw [hbal.reducedEdgeMult_eq_downEdgeMult a b, downEdgeMult_def]
        by_cases hab : α 0 = a ∧ i 0 = b
        · rw [Finset.filter_eq_self.mpr fun u _ ↦ by rwa [Subsingleton.elim u 0],
            Finset.card_univ, Fintype.card_fin, mul_one, hξ.second_moment_eq_one]
        · rw [Finset.filter_eq_empty_iff.mpr fun u _ ↦ by rwa [Subsingleton.elim u 0],
            Finset.card_empty, mul_zero, absMoment_zero]
    rw [hprod, Complex.ofReal_one]
  simp [hwalk, Fintype.card_pi]

/-- Exact first-moment trace identity $\mathbb{E}[\mathrm{Tr}\, M_{n,k,m}] = n^k \sum_{j < m}
\tau_j$ for an i.i.d. admissible base copy family, requiring no off-diagonal mixed-moment
assumptions. -/
theorem integral_trace_tensorSampleCov_eq_pow_mul_sum (hξ : IsAdmissibleBaseEntry ξ P)
    {n k m : ℕ} (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) :
    ∫ ω, (tensorSampleCov τ (fun α l b ↦ y α l b ω)).trace ∂P =
      ((n : ℂ) ^ k) * ∑ j ∈ Finset.range m, (τ j : ℂ) := by
  have h1 := integral_trace_tensorSampleCov_pow_eq_sum_singleFactorMoment hξ le_rfl τ hy
  simp only [pow_one] at h1; rw [h1]
  simp_rw [singleFactorMoment_fin_one_eq_natCast hξ, Fintype.prod_unique]
  rw [← Finset.sum_mul, mul_comm]
  exact congrArg _ ((Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m))
    (fun α ↦ (τ (α default) : ℂ)) (fun j ↦ (τ j : ℂ)) (fun _ ↦ rfl)).trans
    (Fin.sum_univ_eq_sum_range (fun j ↦ (τ j : ℂ)) m))

/-- Unscaled complex first-moment trace identity $\mathbb{E}[\mathrm{Tr}\, \widetilde{M}_{n,k,m}] =
\sum_{j < m} \tau_j$ for $n \ge 1$ under an i.i.d. admissible base copy family. -/
theorem integral_trace_normalizedTensorSampleCov_eq_sum (hξ : IsAdmissibleBaseEntry ξ P)
    {n k m : ℕ} (hn : 1 ≤ n) (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) :
    ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω)).trace ∂P =
      ∑ j ∈ Finset.range m, (τ j : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  simp_rw [show ∀ ω : Ω, (normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω)).trace =
      ((((n : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * (tensorSampleCov τ (fun α l b ↦ y α l b ω)).trace from fun ω ↦
    by simpa only [pow_one, one_mul] using
      trace_normalizedTensorSampleCov_pow τ (fun α l b ↦ y α l b ω) 1]
  rw [integral_const_mul, integral_trace_tensorSampleCov_eq_pow_mul_sum hξ τ hy, ← mul_assoc,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    inv_mul_cancel₀ (pow_ne_zero k hn0), one_mul]

/-- Scaled complex first-moment trace identity $n^{-k} \mathbb{E}[\mathrm{Tr}\,
\widetilde{M}_{n,k,m}] = n^{-k} \sum_{j < m} \tau_j$ for $n \ge 1$ under an i.i.d. admissible base
copy family. -/
theorem mul_integral_trace_normalizedTensorSampleCov_eq_sum (hξ : IsAdmissibleBaseEntry ξ P)
    {n k m : ℕ} (hn : 1 ≤ n) (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) :
    (1 / ((n : ℂ) ^ k)) * ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω)).trace ∂P =
      (1 / ((n : ℂ) ^ k)) * ∑ j ∈ Finset.range m, (τ j : ℂ) := by
  rw [integral_trace_normalizedTensorSampleCov_eq_sum hξ hn τ hy]

/-- Scaled real first-moment trace identity $n^{-k} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\,
\widetilde{M}_{n,k,m}] = n^{-k} \sum_{j < m} \tau_j$ for $n \ge 1$ under an i.i.d. admissible base
copy family. -/
theorem integral_re_trace_normalizedTensorSampleCov_eq_sum (hξ : IsAdmissibleBaseEntry ξ P)
    {n k m : ℕ} (hn : 1 ≤ n) (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) :
    (1 / ((n : ℝ) ^ k)) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω)).trace).re ∂P =
      (1 / ((n : ℝ) ^ k)) * ∑ j ∈ Finset.range m, τ j := by
  have hcoe := integral_trace_norm_pow_eq_ofReal_re P τ y 1
  simp only [pow_one] at hcoe
  have hid := congrArg Complex.re (integral_trace_normalizedTensorSampleCov_eq_sum hξ hn τ hy)
  rw [hcoe, Complex.ofReal_re, Complex.re_sum] at hid
  simp only [Complex.ofReal_re] at hid; rw [hid]

/-- First-power version $n^{-k} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^1] =
n^{-k} \sum_{j < m} \tau_j$ for $n \ge 1$ under an i.i.d. admissible base copy family. -/
theorem integral_re_trace_normalizedTensorSampleCov_pow_one_eq_sum (hξ : IsAdmissibleBaseEntry ξ P)
    {n k m : ℕ} (hn : 1 ≤ n) (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) :
    (1 / ((n : ℝ) ^ k)) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω) ^ 1).trace).re ∂P =
      (1 / ((n : ℝ) ^ k)) * ∑ j ∈ Finset.range m, τ j := by
  simp_rw [pow_one]; exact integral_re_trace_normalizedTensorSampleCov_eq_sum hξ hn τ hy

end FirstMoment

section FirstMomentLimit

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- Convergence $n^{-k(n)} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}] \to
c\, m_1^{(\tau)}$ in the asymptotic tensor regime under convergent nonnegative weights and i.i.d.
admissible base copies. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov (hξ : IsAdmissibleBaseEntry ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω)).trace).re ∂P)
      Filter.atTop (nhds (c * mTau 1)) := by
  refine (hreg.tendsto_ratio.mul ((hτ.tendsto_moment 1 le_rfl).comp hreg.tendsto_m)).congr' ?_
  filter_upwards [hreg.tendsto_m.eventually (Filter.eventually_ge_atTop 1)] with n hm1
  have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm1)
  dsimp only [Function.comp_def]
  rw [integral_re_trace_normalizedTensorSampleCov_eq_sum hξ n.pos τ (hy n)]
  simp only [pow_one]; field_simp [hm0]

/-- Positivity $0 < c\, m_1^{(\tau)}$ and convergence of the expected first spectral moment
$n^{-k(n)} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}] \to c\, m_1^{(\tau)}$.
-/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_and_pos
    (hξ : IsAdmissibleBaseEntry ξ P) (hreg : IsAsymptoticTensorRegime k m c)
    (hτ : IsConvergentWeightSeq τ mTau) (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) :
    0 < c * mTau 1 ∧ Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω)).trace).re ∂P)
      Filter.atTop (nhds (c * mTau 1)) :=
  ⟨mul_pos hreg.c_pos (hτ.limit_pos 1 le_rfl),
    tendsto_integral_re_trace_normalizedTensorSampleCov hξ hreg hτ hy⟩

/-- Complex-valued convergence $n^{-k(n)} \mathbb{E}[\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}] \to
c\, m_1^{(\tau)}$ in $\mathbb{C}$. -/
theorem tendsto_integral_trace_normalizedTensorSampleCov (hξ : IsAdmissibleBaseEntry ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω)).trace ∂P)
      Filter.atTop (nhds ((c * mTau 1 : ℝ) : ℂ)) := by
  refine ((Complex.continuous_ofReal.continuousAt.tendsto).comp
    (tendsto_integral_re_trace_normalizedTensorSampleCov hξ hreg hτ hy)).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [integral_re_trace_normalizedTensorSampleCov_eq_sum hξ n.pos τ (hy n),
    mul_integral_trace_normalizedTensorSampleCov_eq_sum hξ n.pos τ (hy n)]
  push_cast; rfl

/-- Almost sure convergence $n^{-k(n)} \mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)} \to
c\, m_1^{(\tau)}$ requiring no off-diagonal mixed-moment assumptions. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov (hξ : IsAdmissibleBaseEntry ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω)).trace).re)
      Filter.atTop (nhds (c * mTau 1)) := by
  have hexp := tendsto_integral_re_trace_normalizedTensorSampleCov hξ hreg hτ hy
  filter_upwards [ae_tendsto_trace_normalizedTensorSampleCov_pow_sub_integral hξ hreg hτ hy
    (le_rfl : 1 ≤ 1)] with ω hω
  simp only [pow_one, integral_const_mul] at hω
  simpa only [zero_add, sub_add_cancel] using hω.add hexp

end FirstMomentLimit

/-! ### Quantitative Relative-Error Expansion -/

section RelativeErrorExpansion
private lemma seqDeg_mem_Icc_of_canonical {s p : ℕ} {α : Fin p → Fin s}
    (hcan : α ∈ canonicalSeqFinset s p) (a : Fin s) : seqDeg a α ∈ Finset.Icc 1 p := by
  obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hcan)).1 a
  refine Finset.mem_Icc.mpr ⟨?_, (Finset.single_le_sum (f := fun t ↦ seqDeg t α)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (α u))).trans_eq (sum_seqDeg_eq α)⟩
  rw [seqDeg_def]
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
private lemma abs_pow_sub_pow_le {x y B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    ∀ s : ℕ, |x ^ s - y ^ s| ≤ (s : ℝ) * B ^ (s - 1) * |x - y|
  | 0 => by simp
  | 1 => by simp
  | s + 2 => by
      have ih := abs_pow_sub_pow_le hB hx hy (s + 1)
      have hy_pow : |y ^ (s + 1)| ≤ B ^ (s + 1) :=
        abs_pow y (s + 1) ▸ pow_le_pow_left₀ (abs_nonneg y) hy (s + 1)
      calc
        |x ^ (s + 2) - y ^ (s + 2)|
          = |(x - y) * y ^ (s + 1) + x * (x ^ (s + 1) - y ^ (s + 1))| := by ring_nf
        _ ≤ |x - y| * |y ^ (s + 1)| + |x| * |x ^ (s + 1) - y ^ (s + 1)| := by
            simpa only [abs_mul] using abs_add_le ((x - y) * y ^ (s + 1))
              (x * (x ^ (s + 1) - y ^ (s + 1)))
        _ ≤ |x - y| * B ^ (s + 1) + B * (((s + 1 : ℕ) : ℝ) * B ^ s * |x - y|) :=
            add_le_add (mul_le_mul_of_nonneg_left hy_pow (abs_nonneg _))
              (mul_le_mul hx (by simpa using ih) (abs_nonneg _) hB)
        _ = ((s + 2 : ℕ) : ℝ) * B ^ (s + 1) * |x - y| := by
            have hBs : B * B ^ s = B ^ (s + 1) := (pow_succ' B s).symm
            push_cast; linear_combination (((s : ℝ) + 1) * |x - y|) * hBs
private lemma leading_raw_sum_eq_ratio_sum {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ)
    (P : Measure Ω) {n k m p : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (τ : ℕ → ℝ) :
    (1 / ((n : ℝ) ^ k)) * (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ leadingCanonicalSeqFinset s p,
      (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))) *
        ((n : ℝ) ^ (1 - (s : ℤ)) *
          ∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α)) ^ k) =
    ∑ s ∈ Finset.Icc 1 p, ((m : ℝ) / (n : ℝ) ^ k) ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
      ((1 / (m : ℝ) ^ s) * ∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a α) *
        (∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α)) ^ k := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hwt : (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))) =
      ∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a α :=
    Finset.sum_congr rfl fun φ _ ↦ prod_embedSeq_eq_prod_pow_seqDeg (fun j : Fin m ↦ τ j) φ α
  have hzpow : (n : ℝ) ^ (1 - (s : ℤ)) = ((n : ℝ) ^ (s - 1))⁻¹ := by
    rw [show (1 : ℤ) - (s : ℤ) = -(((s - 1 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast]
  have hscale : (1 / ((n : ℝ) ^ k)) * (((n : ℝ) ^ (s - 1))⁻¹) ^ k =
      ((m : ℝ) / (n : ℝ) ^ k) ^ s * (1 / (m : ℝ) ^ s) := by
    have hnk : (n : ℝ) ^ k * ((n : ℝ) ^ (s - 1)) ^ k = ((n : ℝ) ^ k) ^ s := by
      rw [← pow_mul, ← pow_mul, ← pow_add,
        show k + (s - 1) * k = k * s by
          calc k + (s - 1) * k = (1 + (s - 1)) * k := by ring
            _ = s * k := congrArg (· * k) (by omega)
            _ = k * s := mul_comm s k]
    rw [inv_pow, one_div, ← mul_inv, hnk, div_pow, one_div]
    have hms : (m : ℝ) ^ s ≠ 0 := pow_ne_zero s hm0
    have hnks : ((n : ℝ) ^ k) ^ s ≠ 0 := pow_ne_zero s (pow_ne_zero k hn0)
    field_simp [hms, hnks]
  rw [hwt, hzpow, mul_pow]
  linear_combination ((∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a α) *
    (∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α)) ^ k) * hscale

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Non-crossing leading-sum approximation bound on the $H_n(p)^k$ scale: the difference between the
exact non-crossing sum and `asymptoticMomentMainTerm` is $O(H_n(p)^k (|m / n^k - c| + \max_{1 \le q
\le p} |m^{-1} \sum_{j < m} \tau_j^q - m_q^{(\tau)}| + m^{-1}))$. -/
theorem isBigO_noncrossing_leadingSum_sub_mainTerm (hξ : IsAdmissibleBaseEntry ξ P)
    {k m : ℕ+ → ℕ} {c : ℝ} (hreg : IsAsymptoticTensorRegime k m c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau) {p : ℕ} (hp : 1 ≤ p) :
    (fun n : ℕ+ ↦
      (∑ s ∈ Finset.Icc 1 p, ((m n : ℝ) / ((n : ℕ) : ℝ) ^ k n) ^ s *
        ∑ α ∈ leadingCanonicalSeqFinset s p,
          ((1 / (m n : ℝ) ^ s) * ∑ φ : Fin s ↪ Fin (m n), ∏ a : Fin s, τ (φ a) ^ seqDeg a α) *
            (∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α)) ^ k n) -
      asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
    =O[Filter.atTop]
    (fun n : ℕ+ ↦ (normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n *
      (|(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c| +
        ((Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
          |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|) +
        1 / (m n : ℝ))) := by
  obtain ⟨K_wt, hK_wt_nn, hwt_err⟩ := exists_abs_sum_embedding_prod_sub_prod_mTau_le hτ hp
  let B : ℝ := max 1 (c + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_nn : 0 ≤ B := zero_le_one.trans hB1
  let M_lim : ℝ := ∑ s ∈ Finset.Icc 1 p, ∑ α ∈ leadingCanonicalSeqFinset s p,
    ∏ a : Fin s, |mTau (seqDeg a α)|
  let N_nc : ℝ := ∑ s ∈ Finset.Icc 1 p, (#(leadingCanonicalSeqFinset s p) : ℝ)
  let C_tot : ℝ := (p : ℝ) * B ^ p * M_lim + B ^ p * N_nc * K_wt
  refine Asymptotics.IsBigO.of_bound C_tot ?_
  filter_upwards [hreg.tendsto_m.eventually (Filter.eventually_ge_atTop 1),
    hreg.tendsto_ratio.eventually (gt_mem_nhds (lt_add_one c))] with n hm1 hr_lt
  let r_n : ℝ := (m n : ℝ) / ((n : ℕ) : ℝ) ^ k n
  have hr_le : |r_n| ≤ B := (abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg _) _))).trans_le (hr_lt.le.trans (le_max_right 1 (c + 1)))
  have hc_le : |c| ≤ B := (abs_of_pos hreg.c_pos).trans_le
    ((lt_add_one c).le.trans (le_max_right 1 (c + 1)))
  let supErr : ℝ := (Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
    |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|
  have hsup_nn : 0 ≤ supErr := (abs_nonneg _).trans
    (Finset.le_sup' (fun q ↦ |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|)
      (Finset.left_mem_Icc.mpr hp))
  let H_pow : ℝ := (normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n
  have hH_nn : 0 ≤ H_pow := pow_nonneg (normMomentSum_nonneg hξ (n : ℕ) p) (k n)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hH_nn (by positivity)),
    asymptoticMomentMainTerm_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun s ↦ ∑ α ∈ leadingCanonicalSeqFinset s p, H_pow *
      ((p : ℝ) * B ^ p * (∏ a : Fin s, |mTau (seqDeg a α)|) * |r_n - c| +
        B ^ p * K_wt * (supErr + 1 / (m n : ℝ)))) fun s hs ↦ ?_).trans ?_)
  · obtain ⟨_, hsp⟩ := Finset.mem_Icc.mp hs
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
    let W_n : ℝ := (1 / (m n : ℝ) ^ s) *
      ∑ φ : Fin s ↪ Fin (m n), ∏ a : Fin s, τ (φ a) ^ seqDeg a α
    let W_lim : ℝ := ∏ a : Fin s, mTau (seqDeg a α)
    let H_α : ℝ := (∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α)) ^ k n
    have hHα_nn : 0 ≤ H_α :=
      pow_nonneg (Finset.prod_nonneg fun a _ ↦ normMomentSum_nonneg hξ (n : ℕ) _) (k n)
    have hHα_le : H_α ≤ H_pow := pow_le_pow_left₀
      (Finset.prod_nonneg fun a _ ↦ normMomentSum_nonneg hξ (n : ℕ) _)
      (prod_normMomentSum_le_of_sum_eq hξ hp (fun a : Fin s ↦ seqDeg a α) (sum_seqDeg_eq α) (n : ℕ))
      (k n)
    have hpow_diff : |r_n ^ s - c ^ s| ≤ (p : ℝ) * B ^ p * |r_n - c| :=
      (abs_pow_sub_pow_le hB_nn hr_le hc_le s).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast hsp) (pow_le_pow_right₀ hB1 (by omega))
          (pow_nonneg hB_nn _) (Nat.cast_nonneg p)) (abs_nonneg _))
    have hr_pow_le : |r_n ^ s| ≤ B ^ p :=
      abs_pow r_n s ▸ (pow_le_pow_left₀ (abs_nonneg r_n) hr_le s).trans (pow_le_pow_right₀ hB1 hsp)
    have hW_diff := hwt_err hm1 s hs α (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα)
    rw [show r_n ^ s * (W_n * H_α) - c ^ s * (W_lim * H_α) =
        H_α * ((r_n ^ s - c ^ s) * W_lim + r_n ^ s * (W_n - W_lim)) by ring,
      abs_mul, abs_of_nonneg hHα_nn]
    refine mul_le_mul hHα_le ?_ (abs_nonneg _) hH_nn
    calc
      |(r_n ^ s - c ^ s) * W_lim + r_n ^ s * (W_n - W_lim)|
        ≤ |r_n ^ s - c ^ s| * |W_lim| + |r_n ^ s| * |W_n - W_lim| := by
            simpa only [abs_mul] using abs_add_le ((r_n ^ s - c ^ s) * W_lim)
              (r_n ^ s * (W_n - W_lim))
      _ ≤ ((p : ℝ) * B ^ p * |r_n - c|) * (∏ a : Fin s, |mTau (seqDeg a α)|) +
            B ^ p * (K_wt * (supErr + 1 / (m n : ℝ))) :=
          add_le_add ((Finset.abs_prod _ _ : |W_lim| = _) ▸
            mul_le_mul_of_nonneg_right hpow_diff (abs_nonneg _))
            (mul_le_mul hr_pow_le hW_diff (abs_nonneg _) (pow_nonneg hB_nn p))
      _ = (p : ℝ) * B ^ p * (∏ a : Fin s, |mTau (seqDeg a α)|) * |r_n - c| +
            B ^ p * K_wt * (supErr + 1 / (m n : ℝ)) := by ring
  · simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ leadingCanonicalSeqFinset s p,
        (p : ℝ) * B ^ p * (∏ a : Fin s, |mTau (seqDeg a α)|) * |r_n - c|) =
        (p : ℝ) * B ^ p * M_lim * |r_n - c| := by
      dsimp only [M_lim]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : (∑ s ∈ Finset.Icc 1 p, ∑ _α ∈ leadingCanonicalSeqFinset s p,
        B ^ p * K_wt * (supErr + 1 / (m n : ℝ))) =
        B ^ p * N_nc * K_wt * (supErr + 1 / (m n : ℝ)) := by
      dsimp only [N_nc]; simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [← Finset.sum_mul]; ring
    rw [h1, h2]
    have hc1_nn : 0 ≤ (p : ℝ) * B ^ p * M_lim := mul_nonneg
      (mul_nonneg (Nat.cast_nonneg p) (pow_nonneg hB_nn p))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have hc2_nn : 0 ≤ B ^ p * N_nc * K_wt := mul_nonneg (mul_nonneg (pow_nonneg hB_nn p)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) hK_wt_nn
    have hterm1 := mul_le_mul_of_nonneg_left
      (by linarith [hsup_nn, show (0 : ℝ) ≤ 1 / (m n : ℝ) by positivity] :
        |r_n - c| ≤ |r_n - c| + supErr + 1 / (m n : ℝ)) hc1_nn
    have hterm2 := mul_le_mul_of_nonneg_left
      (by linarith [abs_nonneg (r_n - c)] :
        supErr + 1 / (m n : ℝ) ≤ |r_n - c| + supErr + 1 / (m n : ℝ)) hc2_nn
    have hcomb : (p : ℝ) * B ^ p * M_lim * |r_n - c| +
          B ^ p * N_nc * K_wt * (supErr + 1 / (m n : ℝ)) ≤
        C_tot * (|r_n - c| + supErr + 1 / (m n : ℝ)) := by
      have hdistrib := add_mul ((p : ℝ) * B ^ p * M_lim) (B ^ p * N_nc * K_wt)
        (|r_n - c| + supErr + 1 / (m n : ℝ))
      change _ ≤ ((p : ℝ) * B ^ p * M_lim + B ^ p * N_nc * K_wt) * _; linarith
    exact (mul_le_mul_of_nonneg_left hcomb hH_nn).trans_eq
      (by rw [← mul_assoc, mul_comm H_pow C_tot, mul_assoc])

/-- Polynomial-exponential upper bound $\|R_{n,k,m}^{(p)}\| = O(C_p^k n^{(p - 1) k})$ on the
crossing-sequence remainder in the asymptotic tensor regime. -/
theorem isBigO_crossingMomentRemainder (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {k m : ℕ+ → ℕ} {c : ℝ}
    (hreg : IsAsymptoticTensorRegime k m c) {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau)
    (p : ℕ) :
    (fun n : ℕ+ ↦ crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p)
    =O[Filter.atTop]
    (fun n : ℕ+ ↦ (crossingMomentBoundConst (absMoment ξ P) p) ^ k n *
      (((n : ℕ) : ℝ) ^ (p - 1)) ^ k n) := by
  let C_p := crossingMomentBoundConst (absMoment ξ P) p
  have hC1 : 1 ≤ C_p := one_le_crossingMomentBoundConst (absMoment ξ P) p
  have hev_tau : ∀ᶠ n : ℕ+ in Filter.atTop, ∀ q ∈ Finset.Icc 1 p,
      (1 / (m n : ℝ)) * ∑ j ∈ Finset.range (m n), τ j ^ q ≤ mTau q + 1 :=
    (Filter.eventually_all_finset (Finset.Icc 1 p)).mpr fun q hq ↦
      (((hτ.tendsto_moment q (Finset.mem_Icc.mp hq).1).comp hreg.tendsto_m).eventually
        (gt_mem_nhds (lt_add_one (mTau q)))).mono fun _ h ↦ h.le
  let K_cr : ℝ := ∑ s ∈ Finset.Icc 1 p, (c + 1) ^ s *
    ∑ α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p,
      ∏ a : Fin s, (mTau (seqDeg a α) + 1)
  refine Asymptotics.IsBigO.of_bound K_cr ?_
  filter_upwards [hev_tau, hreg.tendsto_m.eventually (Filter.eventually_ge_atTop 1),
    (hreg.tendsto_ratio.eventually (gt_mem_nhds (lt_add_one c))).mono fun _ h ↦ h.le]
    with n htau hm1 hr_le
  have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm1)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hC1) _)
    (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))]
  refine (norm_crossingMomentRemainder_le_pow hξ hmix τ n.pos).trans ?_
  dsimp only [K_cr]; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  obtain ⟨hcan, hcr⟩ := (mem_sdiff_leadingCanonicalSeqFinset_iff hs1).mp hα
  have hs2 : s + 2 ≤ p := add_two_le_of_isCrossingSeq hcan hcr
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hτ.nonneg _)]
  have hwt_le : (∑ φ : Fin s ↪ Fin (m n), ∏ t : Fin p, τ (φ (α t))) ≤
      (m n : ℝ) ^ s * ∏ a : Fin s, (mTau (seqDeg a α) + 1) := by
    refine (sum_embedding_prod_pow_seqDeg_le hτ.nonneg α).trans ?_
    have hsplit : (∏ a : Fin s, ∑ j ∈ Finset.range (m n), τ j ^ seqDeg a α) =
        (m n : ℝ) ^ s *
          ∏ a : Fin s, ((1 / (m n : ℝ)) * ∑ j ∈ Finset.range (m n), τ j ^ seqDeg a α) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div_pow]
      have hms : (m n : ℝ) ^ s ≠ 0 := pow_ne_zero s hm0
      field_simp [hms]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun a _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hτ.nonneg _) _))
      fun a _ ↦ htau _ (seqDeg_mem_Icc_of_canonical hcan a)) (by positivity)
  have hm_pow : (m n : ℝ) ^ s ≤ (c + 1) ^ s * (((n : ℕ) : ℝ) ^ s) ^ k n := by
    have hn_pos : (0 : ℝ) < (((n : ℕ) : ℝ) ^ k n) ^ s :=
      pow_pos (pow_pos (by exact_mod_cast n.pos) (k n)) s
    have hdiv := pow_le_pow_left₀
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hr_le s
    rw [div_pow, div_le_iff₀ hn_pos] at hdiv
    rwa [← pow_mul, mul_comm (k n) s, pow_mul] at hdiv
  have hexp : (((n : ℕ) : ℝ) ^ s) ^ k n * (C_p * ((n : ℕ) : ℝ) ^ (p - s - 1)) ^ k n =
      C_p ^ k n * (((n : ℕ) : ℝ) ^ (p - 1)) ^ k n := by
    rw [mul_pow, ← mul_assoc, mul_comm ((((n : ℕ) : ℝ) ^ s) ^ k n), mul_assoc, ← mul_pow,
      ← pow_add, show s + (p - s - 1) = p - 1 by omega]
  have hprod_nn : 0 ≤ ∏ a : Fin s, (mTau (seqDeg a α) + 1) := Finset.prod_nonneg fun a _ ↦ by
    linarith [hτ.limit_pos (seqDeg a α) (Finset.mem_Icc.mp (seqDeg_mem_Icc_of_canonical hcan a)).1]
  have hfac_nn : 0 ≤ (C_p * ((n : ℕ) : ℝ) ^ (p - s - 1)) ^ k n :=
    pow_nonneg (mul_nonneg (zero_le_one.trans hC1) (pow_nonneg (Nat.cast_nonneg _) _)) _
  exact (mul_le_mul_of_nonneg_right hwt_le hfac_nn).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_pow hprod_nn) hfac_nn).trans_eq
      (by rw [← hexp]; ring))

/-- Relative-scale crossing remainder bound $\|R_{n,k,m}^{(p)}\| / H_n(p)^k = O((C_p / n)^k)$ in
the asymptotic tensor regime, where $C_p = \mathrm{crossingMomentBoundConst}\, m\, p$. -/
theorem isBigO_crossingMomentRemainder_div_normMomentSum_pow (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {k m : ℕ+ → ℕ} {c : ℝ}
    (hreg : IsAsymptoticTensorRegime k m c) {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau)
    (p : ℕ) :
    (fun n : ℕ+ ↦ ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖ /
      (normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n)
    =O[Filter.atTop]
    (fun n : ℕ+ ↦ (crossingMomentBoundConst (absMoment ξ P) p / (n : ℕ)) ^ k n) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun n ↦ ?_)
    simp [crossingMomentRemainder_def]
  · let C_p := crossingMomentBoundConst (absMoment ξ P) p
    have hC_nn : 0 ≤ C_p := zero_le_one.trans (one_le_crossingMomentBoundConst (absMoment ξ P) p)
    obtain ⟨K, hK_ev⟩ := (isBigO_crossingMomentRemainder hξ hmix hreg hτ p).bound
    refine Asymptotics.IsBigO.of_bound (max 0 K) (hK_ev.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    have hH_pos : 0 < (normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n :=
      pow_pos (normMomentSum_pos hξ n.pos p) (k n)
    have hnp_le : (((n : ℕ) : ℝ) ^ p) ^ k n ≤ (normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n :=
      pow_le_pow_left₀ (pow_nonneg hn_pos.le p) (pow_le_normMomentSum hξ (n : ℕ) p) (k n)
    have hrhs_nn : 0 ≤ C_p ^ k n * (((n : ℕ) : ℝ) ^ (p - 1)) ^ k n :=
      mul_nonneg (pow_nonneg hC_nn _) (pow_nonneg (pow_nonneg hn_pos.le _) _)
    rw [Real.norm_of_nonneg hrhs_nn] at hn
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hH_pos.le),
      Real.norm_of_nonneg (pow_nonneg (div_nonneg hC_nn hn_pos.le) _)]
    calc
      ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖ /
          (normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n
        ≤ ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖ / (((n : ℕ) : ℝ) ^ p) ^ k n :=
          div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (pow_pos hn_pos p) (k n)) hnp_le
      _ ≤ (max 0 K * (C_p ^ k n * (((n : ℕ) : ℝ) ^ (p - 1)) ^ k n)) / (((n : ℕ) : ℝ) ^ p) ^ k n :=
          div_le_div_of_nonneg_right
            (hn.trans (mul_le_mul_of_nonneg_right (le_max_right 0 K) hrhs_nn))
            (pow_nonneg (pow_nonneg hn_pos.le p) (k n))
      _ = max 0 K * (C_p / (n : ℕ)) ^ k n := by
          rw [mul_div_assoc, ← mul_pow, ← div_pow]; congr 2
          rw [show ((n : ℕ) : ℝ) ^ p = (n : ℕ) * ((n : ℕ) : ℝ) ^ (p - 1) by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']]
          exact mul_div_mul_right C_p ((n : ℕ) : ℝ) (pow_ne_zero (p - 1) hn_pos.ne')

end RelativeErrorExpansion

section RelativeErrorTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- Quantitative relative-error bound for the $p$-th raw trace moment ($p \ge 1$): dividing
$n^{-k} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, M_{n,k,m}^p]$ by `asymptoticMomentMainTerm` yields
$1 + O(|m / n^k - c| + \max_{1 \le q \le p} |m^{-1} \sum_{j < m} \tau_j^q - m_q^{(\tau)}| +
(C_p / n)^k)$ with $C_p = \mathrm{crossingMomentBoundConst}\, m\, p$. -/
theorem isBigO_integral_re_trace_tensorSampleCov_pow_div_mainTerm_sub_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
      asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p - 1)
    =O[Filter.atTop]
    (fun n : ℕ+ ↦ |(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c| +
      ((Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
        |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|) +
      (crossingMomentBoundConst (absMoment ξ P) p / (n : ℕ)) ^ k n) := by
  let C_p := crossingMomentBoundConst (absMoment ξ P) p
  have hC1 : 1 ≤ C_p := one_le_crossingMomentBoundConst (absMoment ξ P) p
  obtain ⟨K₁, hK₁_ev⟩ := (isBigO_noncrossing_leadingSum_sub_mainTerm hξ hreg hτ hp).bound
  obtain ⟨K₂, hK₂_ev⟩ :=
    (isBigO_crossingMomentRemainder_div_normMomentSum_pow hξ hmix hreg hτ p).bound
  let K₁' := max 0 K₁; let K₂' := max 0 K₂
  have hc_pos : 0 < c := hreg.c_pos
  have hdenom_const_pos : 0 < c * mTau p := mul_pos hc_pos (hτ.limit_pos p hp)
  let C_final : ℝ := (1 / (c * mTau p)) * (K₁' + K₁' * (2 / c) + K₂')
  refine Asymptotics.IsBigO.of_bound C_final ?_
  filter_upwards [hK₁_ev, hK₂_ev,
    hreg.tendsto_ratio.eventually (lt_mem_nhds (half_lt_self hc_pos))] with n hn₁ hn₂ hr_lb
  have hn_pos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hm_pos : (0 : ℝ) < m n := by
    by_contra hm_le; push Not at hm_le
    rw [le_antisymm hm_le (Nat.cast_nonneg _), zero_div] at hr_lb; linarith [half_pos hc_pos]
  let mainTerm := asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p
  have hmain_pos : 0 < mainTerm := asymptoticMomentMainTerm_pos hξ hc_pos hτ n.pos (k n) hp
  let H_pow := (normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n
  have hH_pos : 0 < H_pow := pow_pos (normMomentSum_pos hξ n.pos p) (k n)
  let supErr : ℝ := (Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
    |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|
  have hsup_nn : 0 ≤ supErr := (abs_nonneg _).trans
    (Finset.le_sup' (fun q ↦ |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|)
      (Finset.left_mem_Icc.mpr hp))
  let errScale : ℝ := |(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c| + supErr + (C_p / (n : ℕ)) ^ k n
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (add_nonneg (abs_nonneg _) hsup_nn)
    (pow_nonneg (div_nonneg (zero_le_one.trans hC1) hn_pos.le) _)),
    show ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) / mainTerm - 1 =
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
          ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) - mainTerm) /
        mainTerm by rw [sub_div, div_self hmain_pos.ne'],
    abs_div, abs_of_pos hmain_pos,
    integral_re_trace_tensorSampleCov_pow_eq_leading_add_remainder hξ hmix n.pos hp τ (hy n),
    leading_raw_sum_eq_ratio_sum ξ P n.pos (by exact_mod_cast hm_pos) τ]
  let leadSum : ℝ := ∑ s ∈ Finset.Icc 1 p, ((m n : ℝ) / ((n : ℕ) : ℝ) ^ k n) ^ s *
    ∑ α ∈ leadingCanonicalSeqFinset s p,
      ((1 / (m n : ℝ) ^ s) * ∑ φ : Fin s ↪ Fin (m n), ∏ a : Fin s, τ (φ a) ^ seqDeg a α) *
        (∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α)) ^ k n
  change |(leadSum + (crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p).re) - mainTerm| /
      mainTerm ≤ C_final * errScale
  have hnum_le : |(leadSum + (crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p).re) -
      mainTerm| ≤ |leadSum - mainTerm| + ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖ := by
    rw [show (leadSum + (crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p).re) - mainTerm =
      (leadSum - mainTerm) + (crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p).re by ring]
    exact (abs_add_le _ _).trans (add_le_add_right (Complex.abs_re_le_norm _) _)
  have hlead_div : |leadSum - mainTerm| / H_pow ≤
      K₁' * (|(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c| + supErr + 1 / (m n : ℝ)) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hH_pos.le (by positivity))] at hn₁
    rw [div_le_iff₀ hH_pos]
    exact hn₁.trans ((by ring : K₁ * (H_pow * _) = (K₁ * _) * H_pow).le.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 0 K₁) (by positivity)) hH_pos.le))
  have hrem_div : ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖ / H_pow ≤
      K₂' * (C_p / (n : ℕ)) ^ k n := by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hH_pos.le),
      Real.norm_of_nonneg (pow_nonneg (div_nonneg (zero_le_one.trans hC1) hn_pos.le) _)] at hn₂
    exact hn₂.trans (mul_le_mul_of_nonneg_right (le_max_right 0 K₂)
      (pow_nonneg (div_nonneg (zero_le_one.trans hC1) hn_pos.le) _))
  have hm_inv : 1 / (m n : ℝ) ≤ (2 / c) * (C_p / (n : ℕ)) ^ k n := by
    have hnk_pos : 0 < ((n : ℕ) : ℝ) ^ k n := pow_pos hn_pos (k n)
    have h2 : 1 / (m n : ℝ) ≤ (2 / c) * (1 / ((n : ℕ) : ℝ) ^ k n) :=
      ((one_div_le_one_div hm_pos (mul_pos (half_pos hc_pos) hnk_pos)).mpr
        ((lt_div_iff₀ hnk_pos).mp hr_lb).le).trans_eq (by field_simp [hc_pos.ne', hnk_pos.ne'])
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hC1 hn_pos.le) (k n)
  have hstep_comb : |leadSum - mainTerm| / H_pow +
        ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖ / H_pow ≤
      (K₁' + K₁' * (2 / c) + K₂') * errScale := by
    let A := |(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c| + supErr
    let D := (C_p / (n : ℕ)) ^ k n
    have hA_nn : 0 ≤ A := add_nonneg (abs_nonneg _) hsup_nn
    have hD_nn : 0 ≤ D := pow_nonneg (div_nonneg (zero_le_one.trans hC1) hn_pos.le) _
    have hb1 : |leadSum - mainTerm| / H_pow ≤ K₁' * A + (K₁' * (2 / c)) * D :=
      (hlead_div.trans (mul_le_mul_of_nonneg_left (add_le_add_right hm_inv A)
        (le_max_left 0 K₁))).trans_eq (by ring)
    have hb2 := mul_le_mul_of_nonneg_left (by linarith : A ≤ A + D) (le_max_left 0 K₁)
    have hb3 := mul_le_mul_of_nonneg_left (by linarith : D ≤ A + D)
      (mul_nonneg (le_max_left 0 K₁) (by positivity : (0 : ℝ) ≤ 2 / c))
    have hb4 := mul_le_mul_of_nonneg_left (by linarith : D ≤ A + D) (le_max_left 0 K₂)
    have hdist : (K₁' + K₁' * (2 / c) + K₂') * (A + D) =
        K₁' * (A + D) + (K₁' * (2 / c)) * (A + D) + K₂' * (A + D) := by ring
    change |leadSum - mainTerm| / H_pow +
        ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖ / H_pow ≤
      (K₁' + K₁' * (2 / c) + K₂') * (A + D)
    linarith [hrem_div]
  calc
    |(leadSum + (crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p).re) - mainTerm| / mainTerm
      ≤ (|leadSum - mainTerm| + ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖) /
          (c * mTau p * H_pow) :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hdenom_const_pos hH_pos)
          (le_asymptoticMomentMainTerm hξ hc_pos hτ (n : ℕ) (k n) hp)).trans
          (div_le_div_of_nonneg_right hnum_le (mul_pos hdenom_const_pos hH_pos).le)
    _ = (1 / (c * mTau p)) * (|leadSum - mainTerm| / H_pow +
          ‖crossingMomentRemainder ξ P τ (n : ℕ) (k n) (m n) p‖ / H_pow) := by
        field_simp [hdenom_const_pos.ne', hH_pos.ne']
    _ ≤ C_final * errScale :=
        (mul_le_mul_of_nonneg_left hstep_comb (by positivity)).trans_eq (by rw [← mul_assoc])

/-- Multiplicative relative-error representation of $n^{-k} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\,
M_{n,k,m}^p]$ ($p \ge 1$): there exists `err : ℕ+ → ℝ` bounded in big-$O$ by the quantitative
error scale such that the identity holds for every $n \in \mathbb{N}_+$. -/
theorem exists_isBigO_integral_re_trace_tensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ err : ℕ+ → ℝ,
      (err =O[Filter.atTop] fun n : ℕ+ ↦ |(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c| +
        ((Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
          |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|) +
        (crossingMomentBoundConst (absMoment ξ P) p / (n : ℕ)) ^ k n) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P =
        asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p * (1 + err n) := by
  refine ⟨fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
    asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p - 1,
    isBigO_integral_re_trace_tensorSampleCov_pow_div_mainTerm_sub_one hξ hmix hreg hτ hy hp,
    fun n ↦ ?_⟩
  rw [add_sub_cancel,
    mul_div_cancel₀ _ (asymptoticMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp).ne']

/-- Complex-valued multiplicative relative-error representation of $n^{-k}
\mathbb{E}[\mathrm{Tr}\, M_{n,k,m}^p]$ ($p \ge 1$) with a real-valued relative error sequence. -/
theorem exists_isBigO_integral_trace_tensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ err : ℕ+ → ℝ,
      (err =O[Filter.atTop] fun n : ℕ+ ↦ |(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c| +
        ((Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
          |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|) +
        (crossingMomentBoundConst (absMoment ξ P) p / (n : ℕ)) ^ k n) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℂ) ^ k n) *
          ∫ ω, (tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P =
        (asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p : ℂ) *
          (1 + (err n : ℂ)) := by
  obtain ⟨err, herr_O, herr_eq⟩ :=
    exists_isBigO_integral_re_trace_tensorSampleCov_pow hξ hmix hreg hτ hy hp
  refine ⟨err, herr_O, fun n ↦ ?_⟩
  rw [integral_trace_raw_pow_eq_ofReal_re P τ (y n) p, show (1 / ((n : ℕ) : ℂ) ^ k n) *
      ((∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) =
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) by
    push_cast; rfl, herr_eq n]
  push_cast; rfl

end RelativeErrorTheorem

/-! ### Asymptotic Moment Formula for the Raw Sample Covariance Matrix -/

section MainMomentTheorem
private lemma exists_mul_one_add_of_tendsto_div_one {u v : ℕ+ → ℝ} (hv : ∀ n : ℕ+, 0 < v n)
    (hlim : Filter.Tendsto (fun n : ℕ+ ↦ u n / v n) Filter.atTop (nhds 1)) :
    ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧ ∀ n : ℕ+, u n = v n * (1 + o n) :=
  ⟨fun n ↦ u n / v n - 1, by simpa only [sub_self] using hlim.sub_const 1, fun n ↦ by
    rw [add_sub_cancel, mul_div_cancel₀ _ (hv n).ne']⟩
private lemma tendsto_relativeErrorScale_zero {k m : ℕ+ → ℕ} {c : ℝ}
    (hreg : IsAsymptoticTensorRegime k m c) {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau)
    (C_p : ℝ) (hC_nn : 0 ≤ C_p) {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ |(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c| +
      ((Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
        |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|) +
      (C_p / (n : ℕ)) ^ k n) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ+ ↦ |(m n : ℝ) / ((n : ℕ) : ℝ) ^ k n - c|)
      Filter.atTop (nhds 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hreg.tendsto_ratio
  have h2 : Filter.Tendsto (fun n : ℕ+ ↦
      (Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
        |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    refine ((Filter.eventually_all_finset (Finset.Icc 1 p)).mpr fun q hq ↦ by
      have hq0 : Filter.Tendsto
          (fun n : ℕ+ ↦ |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|)
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, Real.norm_eq_abs] using
          tendsto_iff_norm_sub_tendsto_zero.mp
            ((hτ.tendsto_moment q (Finset.mem_Icc.mp hq).1).comp hreg.tendsto_m)
      exact hq0.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans (Finset.le_sup'
      (fun q ↦ |(1 / (m n : ℝ)) * (∑ j ∈ Finset.range (m n), τ j ^ q) - mTau q|)
      (Finset.left_mem_Icc.mpr hp)))]
    exact (Finset.sup'_lt_iff _).mpr hn
  have h3 : Filter.Tendsto (fun n : ℕ+ ↦ (C_p / (n : ℕ)) ^ k n) Filter.atTop (nhds 0) := by
    have hdiv_zero : Filter.Tendsto (fun n : ℕ+ ↦ C_p / (n : ℕ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by
          have : b + 1 ≤ (n : ℕ) := Subtype.coe_le_coe.mpr hn; omega⟩))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero
      (Filter.Eventually.of_forall fun n ↦
        pow_nonneg (div_nonneg hC_nn (Nat.cast_nonneg _)) (k n))
      (((hreg.tendsto_k.eventually (Filter.eventually_ge_atTop 1)).and
        (hdiv_zero.eventually (gt_mem_nhds zero_lt_one))).mono fun n ⟨hk1, hlt1⟩ ↦ ?_)
    simpa only [pow_one] using
      pow_le_pow_of_le_one (div_nonneg hC_nn (Nat.cast_nonneg _)) hlt1.le hk1
  simpa only [add_zero] using (h1.add h2).add h3

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- Ratio-to-$1$ asymptotic moment theorem for the raw tensor sample covariance matrix $M_{n,k,m}$:
for every fixed $p \ge 1$, the ratio of $n^{-k} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, M_{n,k,m}^p]$
to `asymptoticMomentMainTerm` converges to $1$ as $n \to \infty$. -/
theorem tendsto_integral_re_trace_tensorSampleCov_pow_div_mainTerm
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
      asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
      Filter.atTop (nhds 1) := by
  have hsub := (isBigO_integral_re_trace_tensorSampleCov_pow_div_mainTerm_sub_one
    hξ hmix hreg hτ hy hp).trans_tendsto (tendsto_relativeErrorScale_zero hreg hτ
      (crossingMomentBoundConst (absMoment ξ P) p)
      (zero_le_one.trans (one_le_crossingMomentBoundConst (absMoment ξ P) p)) hp)
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 : ℝ)

/-- Complex-valued ratio-to-$1$ asymptotic moment theorem for $n^{-k}
\mathbb{E}[\mathrm{Tr}\, M_{n,k,m}^p]$ ($p \ge 1$) in $\mathbb{C}$. -/
theorem tendsto_integral_trace_tensorSampleCov_pow_div_mainTerm
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℂ) ^ k n) *
        ∫ ω, (tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P) /
      (asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p : ℂ))
      Filter.atTop (nhds (1 : ℂ)) := by
  have hreal := (Complex.continuous_ofReal.continuousAt.tendsto).comp
    (tendsto_integral_re_trace_tensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)
  rw [Complex.ofReal_one] at hreal
  refine hreal.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [integral_trace_raw_pow_eq_ofReal_re P τ (y n) p]; push_cast; rfl

/-- Asymptotic equivalence (`~[Filter.atTop]`) between $n^{-k}
\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, M_{n,k,m}^p]$ and `asymptoticMomentMainTerm` for $p \ge 1$. -/
theorem isEquivalent_integral_re_trace_tensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      ~[Filter.atTop]
    (fun n : ℕ+ ↦ asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_integral_re_trace_tensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)

/-- Multiplicative $(1 + o(1))$ asymptotic representation of $n^{-k}
\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, M_{n,k,m}^p]$ for $p \ge 1$. -/
theorem exists_isLittleO_integral_re_trace_tensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P =
        asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p * (1 + o n) :=
  exists_mul_one_add_of_tendsto_div_one
    (fun n ↦ asymptoticMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp)
    (tendsto_integral_re_trace_tensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)

/-- Complex-valued multiplicative $(1 + o(1))$ asymptotic representation of $n^{-k}
\mathbb{E}[\mathrm{Tr}\, M_{n,k,m}^p]$ for $p \ge 1$. -/
theorem exists_isLittleO_integral_trace_tensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ o : ℕ+ → ℝ, (o =o[Filter.atTop] (1 : ℕ+ → ℝ)) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℂ) ^ k n) *
          ∫ ω, (tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P =
        (asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p : ℂ) *
          (1 + (o n : ℂ)) := by
  obtain ⟨o, ho0, hoeq⟩ :=
    exists_isLittleO_integral_re_trace_tensorSampleCov_pow hξ hmix hreg hτ hy hp
  refine ⟨o, (Asymptotics.isLittleO_one_iff ℝ).mpr ho0, fun n ↦ ?_⟩
  rw [integral_trace_raw_pow_eq_ofReal_re P τ (y n) p, show (1 / ((n : ℕ) : ℂ) ^ k n) *
      ((∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) =
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) by
    push_cast; rfl, hoeq n]
  push_cast; rfl

end MainMomentTheorem

/-! ### Expectation and Almost Sure Asymptotics for Normalized Moments -/

section NormalizedMomentAsymptotics
private lemma normalized_integral_ratio_eq_raw_ratio {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ)
    (P : Measure Ω) (τ mTau : ℕ → ℝ) (c : ℝ)
    {k m : ℕ+ → ℕ} (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ) (p : ℕ) (n : ℕ+) :
    (((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
      normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p) =
    (((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
      asymptoticMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p) := by
  have hn_pos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  simp_rw [re_trace_normalizedTensorSampleCov_pow]
  rw [integral_const_mul, ← mul_assoc,
    mul_comm (1 / ((n : ℕ) : ℝ) ^ k n) ((((n : ℕ) : ℝ) ^ (p * k n))⁻¹), mul_assoc,
    normalizedMomentMainTerm_eq_inv_pow_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero (p * k n) hn_pos.ne'))
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- Expectation asymptotic formula for the normalized tensor sample covariance matrix
$\widetilde{M}_{n,k,m}$: for every fixed $p \ge 1$, the ratio of $n^{-k}
\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p]$ to `normalizedMomentMainTerm`
converges to $1$ as $n \to \infty$. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
      normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
      Filter.atTop (nhds 1) := by
  simp_rw [normalized_integral_ratio_eq_raw_ratio]
  exact tendsto_integral_re_trace_tensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp

/-- Complex-valued expectation asymptotic formula for $n^{-k}
\mathbb{E}[\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p]$ ($p \ge 1$) relative to
`normalizedMomentMainTerm`. -/
theorem tendsto_integral_trace_normalizedTensorSampleCov_pow_div_mainTerm
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℂ) ^ k n) *
        ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P) /
      (normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p : ℂ))
      Filter.atTop (nhds (1 : ℂ)) := by
  have hreal := (Complex.continuous_ofReal.continuousAt.tendsto).comp
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)
  rw [Complex.ofReal_one] at hreal
  refine hreal.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [integral_trace_norm_pow_eq_ofReal_re P τ (y n) p]; push_cast; rfl

/-- Asymptotic equivalence (`~[Filter.atTop]`) between $n^{-k}
\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p]$ and `normalizedMomentMainTerm` for
$p \ge 1$. -/
theorem isEquivalent_integral_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      ~[Filter.atTop]
    (fun n : ℕ+ ↦ normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)

/-- Multiplicative $(1 + o(1))$ expectation asymptotic representation of $n^{-k}
\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p]$ for $p \ge 1$. -/
theorem exists_isLittleO_integral_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P =
        normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p * (1 + o n) :=
  exists_mul_one_add_of_tendsto_div_one
    (fun n ↦ normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp)
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)

/-- Complex-valued multiplicative $(1 + o(1))$ expectation asymptotic representation of $n^{-k}
\mathbb{E}[\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p]$ for $p \ge 1$. -/
theorem exists_isLittleO_integral_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ o : ℕ+ → ℝ, (o =o[Filter.atTop] (1 : ℕ+ → ℝ)) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℂ) ^ k n) *
          ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P =
        (normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p : ℂ) *
          (1 + (o n : ℂ)) := by
  obtain ⟨o, ho0, hoeq⟩ :=
    exists_isLittleO_integral_re_trace_normalizedTensorSampleCov_pow hξ hmix hreg hτ hy hp
  refine ⟨o, (Asymptotics.isLittleO_one_iff ℝ).mpr ho0, fun n ↦ ?_⟩
  rw [integral_trace_norm_pow_eq_ofReal_re P τ (y n) p, show (1 / ((n : ℕ) : ℂ) ^ k n) *
      ((∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) =
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) by
    push_cast; rfl, hoeq n]
  push_cast; rfl

/-- Simultaneous almost sure asymptotic moment formula across all fixed orders $p \ge 1$: almost
surely, for every $p \ge 1$, the ratio of $n^{-k} \mathrm{Re}\,\mathrm{Tr}\,
\widetilde{M}_{n,k,m}^p$ to `normalizedMomentMainTerm` converges to $1$ as $n \to \infty$. -/
theorem ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦
      ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
      normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
      Filter.atTop (nhds 1) := by
  filter_upwards [ae_forall_tendsto_trace_normalizedTensorSampleCov_pow_sub_integral
    hξ hreg hτ hy] with ω hω p hp
  let X : ℕ+ → ℝ := fun n ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
    ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re
  let E : ℕ+ → ℝ := fun n ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
    ∫ ω', ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω') ^ p).trace).re ∂P
  let M : ℕ+ → ℝ := fun n ↦ normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p
  have hcenter : Filter.Tendsto (fun n : ℕ+ ↦ X n - E n) Filter.atTop (nhds 0) := by
    simpa only [X, E, integral_const_mul] using hω p hp
  let L_p : ℝ := c ^ p * (mTau 1) ^ p
  have hL_pos : 0 < L_p := mul_pos (pow_pos hreg.c_pos p) (pow_pos (hτ.limit_pos 1 le_rfl) p)
  have hdiv_zero : Filter.Tendsto (fun n : ℕ+ ↦ (X n - E n) / M n) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, Real.norm_eq_abs, sub_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hcenter).const_mul (1 / L_p))
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hM_lb : L_p ≤ M n := le_normalizedMomentMainTerm hξ hreg.c_pos hτ n.pos (k n) hp
    rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos (hL_pos.trans_le hM_lb),
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hL_pos hM_lb
  have hsum := hdiv_zero.add
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ by dsimp only [X, E, M]; rw [← add_div, sub_add_cancel]

/-- Per-order almost sure asymptotic moment formula for fixed $p \ge 1$: almost surely, the ratio
of $n^{-k} \mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p$ to `normalizedMomentMainTerm`
converges to $1$ as $n \to \infty$. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦
      ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
      normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
      Filter.atTop (nhds 1) :=
  (ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    hξ hmix hreg hτ hy).mono fun _ hω ↦ hω p hp

/-- Simultaneous almost sure multiplicative $(1 + o(1))$ asymptotic representation across all fixed
orders $p \ge 1$ for $n^{-k} \mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p$. -/
theorem ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re =
        normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p * (1 + o n) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    hξ hmix hreg hτ hy] with ω hω p hp
  exact exists_mul_one_add_of_tendsto_div_one
    (fun n ↦ normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp) (hω p hp)

/-- Per-order almost sure multiplicative $(1 + o(1))$ asymptotic representation for fixed $p \ge 1$
of $n^{-k} \mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p$. -/
theorem ae_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re =
        normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p * (1 + o n) :=
  (ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow
    hξ hmix hreg hτ hy).mono fun _ hω ↦ hω p hp

/-- Simultaneous almost sure complex-trace multiplicative $(1 + o(1))$ asymptotic representation
across all fixed orders $p \ge 1$ for $n^{-k} \mathrm{Tr}\, \widetilde{M}_{n,k,m}^p$. -/
theorem ae_forall_exists_isLittleO_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → ∃ o : ℕ+ → ℝ, (o =o[Filter.atTop] (1 : ℕ+ → ℝ)) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℂ) ^ k n) *
          (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace =
        (normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p : ℂ) *
          (1 + (o n : ℂ)) := by
  filter_upwards [ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow
    hξ hmix hreg hτ hy] with ω hω p hp
  obtain ⟨o, ho0, hoeq⟩ := hω p hp
  refine ⟨o, (Asymptotics.isLittleO_one_iff ℝ).mpr ho0, fun n ↦ ?_⟩
  rw [← coe_re_trace_normalizedTensorSampleCov_pow τ (fun α l b ↦ y n α l b ω) p,
    show (1 / ((n : ℕ) : ℂ) ^ k n) *
      ((((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re : ℝ) : ℂ) =
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re : ℝ) : ℂ) by
      push_cast; rfl, hoeq n]
  push_cast; rfl

/-- Per-order almost sure complex-trace multiplicative $(1 + o(1))$ asymptotic representation for
fixed $p \ge 1$ of $n^{-k} \mathrm{Tr}\, \widetilde{M}_{n,k,m}^p$. -/
theorem ae_exists_isLittleO_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, ∃ o : ℕ+ → ℝ, (o =o[Filter.atTop] (1 : ℕ+ → ℝ)) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℂ) ^ k n) *
          (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace =
        (normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p : ℂ) *
          (1 + (o n : ℂ)) :=
  (ae_forall_exists_isLittleO_trace_normalizedTensorSampleCov_pow
    hξ hmix hreg hτ hy).mono fun _ hω ↦ hω p hp

end NormalizedMomentAsymptotics

end Papers.arxiv_2610_33687

