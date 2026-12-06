module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20812.FunctionalField
public import Papers.arxiv_2601_20812.ParametricModels

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Effective Sample Size for Functional Spatial Data and Empirical Estimation

Formalization of the functional Effective Sample Size ($\mathrm{ESS}_{\mathcal{F}}$), its
fundamental theoretical properties, and its empirical and plug-in estimators from Section 3
(`sec:results`, Subsections 3.1–3.2) of:

- Alfredo Alegría, John Gómez, Jorge Mateu, and Ronny Vallejos,
  *Effective Sample Size for Functional Spatial Data*, `arXiv:2601.20812v1` (2026).

## Main declarations (in `Papers.arxiv_2601_20812`)

- `functionalESSOfTraceCov`, `functionalESS`, `functionalESSOfTraceCov_def`,
  `functionalESSOfTraceCov_apply`, `functionalESS_def`, `functionalESS_apply`,
  `functionalESS_eq_functionalESSOfTraceCov`, `functionalESSOfTraceCov_smul`:
  functional effective sample size
  $\mathrm{ESS}_{\mathcal{F}} = n^2 \sigma_{\mathrm{tr}}(0)
  (\sum_{i=1}^n \sum_{j=1}^n \sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_j\|))^{-1}$
  for isotropic `FunctionalSpace`-valued random fields.
- `functionalESSOfTraceCov_le_card`, `functionalESSOfTraceCov_bounds`,
  `functionalESS_bounds`, `functionalESS_ge_one_of_kernel_diag_le`:
  lower and upper bounds $1 \le \mathrm{ESS}_{\mathcal{F}} \le n$ under nonnegative
  trace-covariogram (both via Cauchy–Schwarz on `FunctionalSpace` and via pointwise kernel
  dominance $\sigma_h(t, t) \le \sigma_0(t, t)$).
- `functionalESS_eq_card_of_offDiag_zero`, `functionalESS_eq_card_of_kernel_diag_zero`,
  `functionalESS_eq_card_of_indepFun`, `functionalESS_eq_one_of_all_eq_zero`,
  `functionalESS_eq_one_of_kernel_diag_eq`:
  extreme-regime characterizations $\mathrm{ESS}_{\mathcal{F}} = n$ (uncorrelated curves) and
  $\mathrm{ESS}_{\mathcal{F}} = 1$ (constant pointwise covariance).
- `inv_functionalESS_succ`, `functionalESS_div_succ`, `functionalESS_lt_succ`,
  `functionalESS_lt_succ_of_indepFun`:
  strict increase $\mathrm{ESS}_{\mathcal{F}}^{(n+1)} > \mathrm{ESS}_{\mathcal{F}}^{(n)}$ when
  appending an uncorrelated or independent functional observation.
- `exists_nondegenerate_isotropicField_ess_bounds`:
  explicit non-degenerate isotropic `FunctionalSpace`-valued random field jointly satisfying all
  hypotheses of `functionalESS_bounds`.
- `sampleMeanFunc`, `lagNeighborhood`, `exactLagNeighborhood`, `empiricalTraceCov`,
  `empiricalTraceCov_eq_integral`, `empiricalTraceCovExact`, `empiricalTraceVariogram`,
  `empiricalTraceVariogram_nonneg`, `plugInFunctionalESS`, `plugInFunctionalESS_bounds`,
  `plugInFunctionalESSOfVariogram`, `plugInFunctionalESSOfVariogram_bounds`, and parametric
  instantiations `expPlugInESS_bounds`, `sphPlugInESS_bounds`, `gaussPlugInESS_bounds`.

## Source correspondence (`main.tex`, lines 311–428)

- Subsection 3.1: `functionalESSOfTraceCov`,
  `functionalESS`.
- Subsection 3.1 (lines 335–347): `functionalESSOfTraceCov_bounds`,
  `functionalESS_bounds`, `functionalESS_ge_one_of_kernel_diag_le`,
  `exists_nondegenerate_isotropicField_ess_bounds`.
- Subsection 3.1 (lines 350–357): `functionalESS_eq_card_of_offDiag_zero`,
  `functionalESS_eq_card_of_kernel_diag_zero`, `functionalESS_eq_card_of_indepFun`,
  `functionalESS_eq_one_of_all_eq_zero`, `functionalESS_eq_one_of_kernel_diag_eq`.
- Subsection 3.1 (lines 364–397): `inv_functionalESS_succ`, `functionalESS_div_succ`,
  `functionalESS_lt_succ`, `functionalESS_lt_succ_of_indepFun`.
- Subsection 3.2 (lines 402–428):
  `sampleMeanFunc`, `lagNeighborhood`, `exactLagNeighborhood`, `empiricalTraceCov`,
  `empiricalTraceCov_eq_integral`, `empiricalTraceVariogram`, `plugInFunctionalESS`,
  `plugInFunctionalESS_bounds`, `plugInFunctionalESSOfVariogram`,
  `plugInFunctionalESSOfVariogram_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_20812

open MeasureTheory Finset
open scoped InnerProductSpace

/-! ### Section 3.1: Definition and fundamental properties of functional ESS -/

section FunctionalESSDefinitionAndProperties

/-- Functional effective sample size associated with an isotropic trace-covariogram function
$\sigma_{\mathrm{tr}} : \mathbb{R} \to \mathbb{R}$ at spatial locations
$\bm{s}_1, \dots, \bm{s}_n \in \mathbb{R}^d$:
$\mathrm{ESS}_{\mathcal{F}} = n^2 \sigma_{\mathrm{tr}}(0)
\left(\sum_{i=1}^n \sum_{j=1}^n \sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_j\|)\right)^{-1}$. -/
noncomputable def functionalESSOfTraceCov {d n : ℕ} (σTr : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) ^ 2 * σTr 0 * (∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖)⁻¹

/-- Definitional characterization of `functionalESSOfTraceCov`. -/
theorem functionalESSOfTraceCov_def {d n : ℕ} (σTr : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    functionalESSOfTraceCov σTr s =
      (n : ℝ) ^ 2 * σTr 0 * (∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖)⁻¹ := by rfl

/-- Pointwise evaluation of `functionalESSOfTraceCov`. -/
@[grind =]
theorem functionalESSOfTraceCov_apply {d n : ℕ} (σTr : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    functionalESSOfTraceCov σTr s =
      (n : ℝ) ^ 2 * σTr 0 * (∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖)⁻¹ := by rfl

/-- Functional effective sample size $\mathrm{ESS}_{\mathcal{F}}$ of an isotropic
`FunctionalSpace`-valued random field $\chi$ at $\bm{s}_1, \dots, \bm{s}_n \in \mathbb{R}^d$:
$\mathrm{ESS}_{\mathcal{F}} = n^2 \sigma_{\mathrm{tr}}(0)
\left(\sum_{i=1}^n \sum_{j=1}^n \sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_j\|)\right)^{-1}$. -/
noncomputable def functionalESS {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  functionalESSOfTraceCov (isoTraceCov P χ) s

/-- Definitional characterization of `functionalESS`. -/
theorem functionalESS_def {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    functionalESS P χ s = functionalESSOfTraceCov (isoTraceCov P χ) s := by rfl

/-- Pointwise evaluation of `functionalESS`. -/
@[grind =]
theorem functionalESS_apply {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    functionalESS P χ s =
      (n : ℝ) ^ 2 * isoTraceCov P χ 0 *
        (∑ i : Fin n, ∑ j : Fin n, isoTraceCov P χ ‖s i - s j‖)⁻¹ := by rfl

/-- Scale invariance of `functionalESSOfTraceCov` under positive scaling `c • σTr` (`c ≠ 0`):
multiplying the trace-covariogram by a nonzero constant leaves $\mathrm{ESS}_{\mathcal{F}}$
unchanged. -/
theorem functionalESSOfTraceCov_smul {d n : ℕ} {c : ℝ} (hc : c ≠ 0) (σTr : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    functionalESSOfTraceCov (fun h ↦ c * σTr h) s = functionalESSOfTraceCov σTr s := by
  simp only [functionalESSOfTraceCov_apply, ← Finset.mul_sum, mul_inv]
  field_simp [hc]

/-- Permutation invariance of `functionalESSOfTraceCov` under relabeling of spatial locations. -/
theorem functionalESSOfTraceCov_perm {d n : ℕ} (σTr : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) (π : Equiv.Perm (Fin n)) :
    functionalESSOfTraceCov σTr (s ∘ π) = functionalESSOfTraceCov σTr s := by
  simp only [functionalESSOfTraceCov_apply, Function.comp_apply]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, σTr ‖s (π i) - s (π j)‖) = ∑ j : Fin n, σTr ‖s (π i) - s j‖ :=
    fun i ↦ Equiv.sum_comp π fun j ↦ σTr ‖s (π i) - s j‖
  simp_rw [hinner]
  rw [Equiv.sum_comp π fun i ↦ ∑ j : Fin n, σTr ‖s i - s j‖]

private lemma sum_traceCov_ge_card_mul_zero {d n : ℕ} (σTr : ℝ → ℝ)
    (hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ σTr h) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ) * σTr 0 ≤ ∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖ := by
  have hdiag : (∑ i : Fin n, σTr ‖s i - s i‖) = (n : ℝ) * σTr 0 := by
    simp [sub_self, norm_zero, Finset.sum_const, nsmul_eq_mul]
  rw [← hdiag]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.single_le_sum (f := fun j ↦ σTr ‖s i - s j‖)
      (fun j _ ↦ hσ_nn _ (norm_nonneg _)) (Finset.mem_univ i)

/-- Upper bound $\mathrm{ESS}_{\mathcal{F}} \le n$ whenever $0 < n$, $0 < \sigma_{\mathrm{tr}}(0)$,
and $\sigma_{\mathrm{tr}}(h) \ge 0$ for all $h \ge 0$. -/
theorem functionalESSOfTraceCov_le_card {d n : ℕ} (hn : 0 < n) (σTr : ℝ → ℝ)
    (hσ0 : 0 < σTr 0) (hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ σTr h)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    functionalESSOfTraceCov σTr s ≤ n := by
  rw [functionalESSOfTraceCov_apply]
  have hS_lower := sum_traceCov_ge_card_mul_zero σTr hσ_nn s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hS_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖ :=
    (mul_pos hn_pos hσ0).trans_le hS_lower
  rw [← div_eq_mul_inv, div_le_iff₀ hS_pos]
  calc (n : ℝ) ^ 2 * σTr 0
      = (n : ℝ) * ((n : ℝ) * σTr 0) := by ring
    _ ≤ (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖ :=
        mul_le_mul_of_nonneg_left hS_lower hn_pos.le

/-- Lower bound $1 \le \mathrm{ESS}_{\mathcal{F}}$ whenever $0 < n$, $0 < \sigma_{\mathrm{tr}}(0)$,
and $0 \le \sigma_{\mathrm{tr}}(h) \le \sigma_{\mathrm{tr}}(0)$ for all $h \ge 0$. -/
theorem one_le_functionalESSOfTraceCov {d n : ℕ} (hn : 0 < n) (σTr : ℝ → ℝ)
    (hσ0 : 0 < σTr 0) (hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ σTr h)
    (hσ_le : ∀ h : ℝ, 0 ≤ h → σTr h ≤ σTr 0)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ functionalESSOfTraceCov σTr s := by
  rw [functionalESSOfTraceCov_apply]
  have hS_lower := sum_traceCov_ge_card_mul_zero σTr hσ_nn s
  have hS_upper : (∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖) ≤ (n : ℝ) ^ 2 * σTr 0 := by
    calc (∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖)
        ≤ ∑ _ : Fin n, ∑ _ : Fin n, σTr 0 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hσ_le _ (norm_nonneg _)
      _ = (n : ℝ) ^ 2 * σTr 0 := by simp [sq, mul_assoc]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hS_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖ :=
    (mul_pos hn_pos hσ0).trans_le hS_lower
  rw [← div_eq_mul_inv, one_le_div hS_pos]
  exact hS_upper

/-- Combined bounds $1 \le \mathrm{ESS}_{\mathcal{F}} \le n$ for an abstract trace-covariogram
function satisfying $0 \le \sigma_{\mathrm{tr}}(h) \le \sigma_{\mathrm{tr}}(0)$ for $h \ge 0$. -/
theorem functionalESSOfTraceCov_bounds {d n : ℕ} (hn : 0 < n) (σTr : ℝ → ℝ)
    (hσ0 : 0 < σTr 0) (hσ_bounds : ∀ h : ℝ, 0 ≤ h → 0 ≤ σTr h ∧ σTr h ≤ σTr 0)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ functionalESSOfTraceCov σTr s ∧ functionalESSOfTraceCov σTr s ≤ n :=
  ⟨one_le_functionalESSOfTraceCov hn σTr hσ0
      (fun h hh ↦ (hσ_bounds h hh).1) (fun h hh ↦ (hσ_bounds h hh).2) s,
    functionalESSOfTraceCov_le_card hn σTr hσ0 (fun h hh ↦ (hσ_bounds h hh).1) s⟩

/-- Bounds $1 \le \mathrm{ESS}_{\mathcal{F}} \le n$ for an isotropic `FunctionalSpace`-valued
random field $\chi$ whose trace-covariogram is nonnegative ($\sigma_{\mathrm{tr}}(h) \ge 0$
for all $h \ge 0$) and nondegenerate ($\sigma_{\mathrm{tr}}(0) > 0$). -/
theorem functionalESS_bounds {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} [NeZero d] (hn : 0 < n)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsIsotropicFunctionalField P χ)
    (hσ0 : 0 < isoTraceCov P χ 0)
    (hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ isoTraceCov P χ h)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ functionalESS P χ s ∧ functionalESS P χ s ≤ n :=
  functionalESSOfTraceCov_bounds hn (isoTraceCov P χ) hσ0
    (fun h hh ↦ ⟨hσ_nn h hh, isoTraceCov_le_zero P χ hχ hh⟩) s

/-- Pointwise-kernel lower bound $1 \le \mathrm{ESS}_{\mathcal{F}}$: when the diagonal
kernels $\sigma_h(t, t)$ are integrable over $[0, 1]$, $\sigma_{\mathrm{tr}}(h) \ge 0$, and
$\sigma_{\|\bm{s}_i - \bm{s}_j\|}(t, t) \le \sigma_0(t, t)$ for all $t \in [0, 1]$, integrating
over $[0, 1]$ yields $\sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_j\|) \le \sigma_{\mathrm{tr}}(0)$
and hence $1 \le \mathrm{ESS}_{\mathcal{F}}$. -/
theorem functionalESS_ge_one_of_kernel_diag_le {d n : ℕ} (hn : 0 < n)
    (σKernel : ℝ → Set.Icc (0 : ℝ) 1 → ℝ) (σTr : ℝ → ℝ)
    (hσTr_eq : ∀ h : ℝ, 0 ≤ h → σTr h = ∫ t : Set.Icc (0 : ℝ) 1, σKernel h t ∂unitIntervalMeas)
    (hσKernel_int : ∀ h : ℝ, 0 ≤ h → Integrable (σKernel h) unitIntervalMeas)
    (hσKernel_le : ∀ h : ℝ, 0 ≤ h → ∀ t : Set.Icc (0 : ℝ) 1, σKernel h t ≤ σKernel 0 t)
    (hσ0 : 0 < σTr 0) (hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ σTr h)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ functionalESSOfTraceCov σTr s := by
  refine one_le_functionalESSOfTraceCov hn σTr hσ0 hσ_nn (fun h hh ↦ ?_) s
  rw [hσTr_eq h hh, hσTr_eq 0 le_rfl]
  exact integral_mono (hσKernel_int h hh) (hσKernel_int 0 le_rfl) (hσKernel_le h hh)

/-- Extreme regime (1): if all off-diagonal pairs have zero trace-covariogram
($\sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_j\|) = 0$ for all $i \ne j$), then
$\mathrm{ESS}_{\mathcal{F}} = n$. -/
theorem functionalESS_eq_card_of_offDiag_zero {d n : ℕ} (hn : 0 < n) (σTr : ℝ → ℝ)
    (hσ0 : σTr 0 ≠ 0) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (hoff : ∀ i j : Fin n, i ≠ j → σTr ‖s i - s j‖ = 0) :
    functionalESSOfTraceCov σTr s = n := by
  rw [functionalESSOfTraceCov_apply]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖) = (n : ℝ) * σTr 0 := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, σTr ‖s i - s j‖) = σTr 0 := fun i ↦
      (Finset.sum_eq_single i (fun j _ hj ↦ hoff i j hj.symm)
        (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)).trans (by simp [sub_self, norm_zero])
    simp [hrow, Finset.sum_const, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [hsum]
  field_simp

/-- Pointwise-kernel form of extreme regime (1): if the diagonal kernel
$\sigma_{\|\bm{s}_i - \bm{s}_j\|}(t, t) = 0$ for all $t \in [0, 1]$ and $i \ne j$, then
$\mathrm{ESS}_{\mathcal{F}} = n$. -/
theorem functionalESS_eq_card_of_kernel_diag_zero {d n : ℕ} (hn : 0 < n)
    (σKernel : ℝ → Set.Icc (0 : ℝ) 1 → ℝ) (σTr : ℝ → ℝ)
    (hσTr_eq : ∀ h : ℝ, 0 ≤ h → σTr h = ∫ t : Set.Icc (0 : ℝ) 1, σKernel h t ∂unitIntervalMeas)
    (hσ0 : σTr 0 ≠ 0) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (hoff : ∀ i j : Fin n, i ≠ j → ∀ t : Set.Icc (0 : ℝ) 1, σKernel ‖s i - s j‖ t = 0) :
    functionalESSOfTraceCov σTr s = n := by
  refine functionalESS_eq_card_of_offDiag_zero hn σTr hσ0 s fun i j hij ↦ ?_
  rw [hσTr_eq _ (norm_nonneg _)]
  simp [hoff i j hij]

/-- Extreme regime (2): if all pairs have trace-covariogram equal to the zero-lag value
($\sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_j\|) = \sigma_{\mathrm{tr}}(0)$ for all $i, j$),
then $\mathrm{ESS}_{\mathcal{F}} = 1$. -/
theorem functionalESS_eq_one_of_all_eq_zero {d n : ℕ} (hn : 0 < n) (σTr : ℝ → ℝ)
    (hσ0 : σTr 0 ≠ 0) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (hall : ∀ i j : Fin n, σTr ‖s i - s j‖ = σTr 0) :
    functionalESSOfTraceCov σTr s = 1 := by
  rw [functionalESSOfTraceCov_apply]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, σTr ‖s i - s j‖) = (n : ℝ) ^ 2 * σTr 0 := by
    simp [hall, Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [hsum, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 hn_ne) hσ0)]

/-- Pointwise-kernel form of extreme regime (2): if
$\sigma_{\|\bm{s}_i - \bm{s}_j\|}(t, t) = \sigma_0(t, t)$ for all $t \in [0, 1]$ and $i, j$, then
$\mathrm{ESS}_{\mathcal{F}} = 1$. -/
theorem functionalESS_eq_one_of_kernel_diag_eq {d n : ℕ} (hn : 0 < n)
    (σKernel : ℝ → Set.Icc (0 : ℝ) 1 → ℝ) (σTr : ℝ → ℝ)
    (hσTr_eq : ∀ h : ℝ, 0 ≤ h → σTr h = ∫ t : Set.Icc (0 : ℝ) 1, σKernel h t ∂unitIntervalMeas)
    (hσ0 : σTr 0 ≠ 0) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (hall : ∀ i j : Fin n, ∀ t : Set.Icc (0 : ℝ) 1, σKernel ‖s i - s j‖ t = σKernel 0 t) :
    functionalESSOfTraceCov σTr s = 1 := by
  refine functionalESS_eq_one_of_all_eq_zero hn σTr hσ0 s fun i j ↦ ?_
  rw [hσTr_eq _ (norm_nonneg _), hσTr_eq 0 le_rfl]
  exact integral_congr_ae (.of_forall (hall i j))

private lemma sum_fin_succ_double {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → α) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), f i j) =
      (∑ i : Fin n, ∑ j : Fin n, f i.castSucc j.castSucc) +
        (∑ i : Fin n, f i.castSucc (Fin.last n)) +
        (∑ j : Fin n, f (Fin.last n) j.castSucc) +
        f (Fin.last n) (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  have h1 : (∑ i : Fin n, ∑ j : Fin (n + 1), f i.castSucc j) =
      (∑ i : Fin n, ∑ j : Fin n, f i.castSucc j.castSucc) +
        ∑ i : Fin n, f i.castSucc (Fin.last n) := by
    simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  have h2 : (∑ j : Fin (n + 1), f (Fin.last n) j) =
      (∑ j : Fin n, f (Fin.last n) j.castSucc) + f (Fin.last n) (Fin.last n) :=
    Fin.sum_univ_castSucc _
  rw [h1, h2]
  abel

/-- Reciprocal identity when appending an uncorrelated observation $\bm{s}_{n+1}$
($\sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_{n+1}\|) = 0$ for all $i \in \mathrm{Fin}\,n$):
$\frac{1}{\mathrm{ESS}_{\mathcal{F}}^{(n+1)}} =
\frac{1}{(n+1)^2} \left( \frac{n^2}{\mathrm{ESS}_{\mathcal{F}}^{(n)}} + 1 \right)$. -/
theorem inv_functionalESS_succ {d n : ℕ} (hn : 0 < n) (σTr : ℝ → ℝ) (hσ0 : σTr 0 ≠ 0)
    (s : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (huncorr : ∀ i : Fin n, σTr ‖s i.castSucc - s (Fin.last n)‖ = 0) :
    (functionalESSOfTraceCov σTr s)⁻¹ =
      ((n + 1 : ℝ) ^ 2)⁻¹ *
        ((n : ℝ) ^ 2 * (functionalESSOfTraceCov σTr (s ∘ Fin.castSucc))⁻¹ + 1) := by
  have hsymm_uncorr : ∀ j : Fin n, σTr ‖s (Fin.last n) - s j.castSucc‖ = 0 := fun j ↦ by
    rw [norm_sub_rev]
    exact huncorr j
  have hsum_succ : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), σTr ‖s i - s j‖) =
      (∑ i : Fin n, ∑ j : Fin n, σTr ‖s i.castSucc - s j.castSucc‖) + σTr 0 := by
    rw [sum_fin_succ_double (fun i j ↦ σTr ‖s i - s j‖)]
    simp [huncorr, hsymm_uncorr, sub_self, norm_zero]
  simp only [functionalESSOfTraceCov_apply, Function.comp_apply, mul_inv, inv_inv, hsum_succ]
  set S : ℝ := ∑ i : Fin n, ∑ j : Fin n, σTr ‖s i.castSucc - s j.castSucc‖
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne, hσ0]
  push_cast
  ring

/-- Ratio identity when appending an uncorrelated observation $\bm{s}_{n+1}$:
$\frac{\mathrm{ESS}_{\mathcal{F}}^{(n)}}{\mathrm{ESS}_{\mathcal{F}}^{(n+1)}} =
\frac{n^2 + \mathrm{ESS}_{\mathcal{F}}^{(n)}}{(n + 1)^2}$. -/
theorem functionalESS_div_succ {d n : ℕ} (hn : 0 < n) (σTr : ℝ → ℝ)
    (hσ0 : 0 < σTr 0) (hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ σTr h)
    (s : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (huncorr : ∀ i : Fin n, σTr ‖s i.castSucc - s (Fin.last n)‖ = 0) :
    functionalESSOfTraceCov σTr (s ∘ Fin.castSucc) / functionalESSOfTraceCov σTr s =
      ((n : ℝ) ^ 2 + functionalESSOfTraceCov σTr (s ∘ Fin.castSucc)) / (n + 1 : ℝ) ^ 2 := by
  have hS_lower : (n : ℝ) * σTr 0 ≤
      ∑ i : Fin n, ∑ j : Fin n, σTr ‖(s ∘ Fin.castSucc) i - (s ∘ Fin.castSucc) j‖ :=
    sum_traceCov_ge_card_mul_zero σTr hσ_nn (s ∘ Fin.castSucc)
  have hE_pos : 0 < functionalESSOfTraceCov σTr (s ∘ Fin.castSucc) := by
    rw [functionalESSOfTraceCov_apply]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hS_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, σTr ‖s i.castSucc - s j.castSucc‖ :=
      (mul_pos hn_pos hσ0).trans_le hS_lower
    exact mul_pos (mul_pos (sq_pos_of_pos hn_pos) hσ0) (inv_pos.2 hS_pos)
  have hinv := inv_functionalESS_succ hn σTr hσ0.ne' s huncorr
  generalize functionalESSOfTraceCov σTr (s ∘ Fin.castSucc) = E at hE_pos hinv ⊢
  rw [div_eq_mul_inv, hinv]
  have hE_ne : E ≠ 0 := hE_pos.ne'
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hE_ne, hn1_ne]

/-- Strict monotonicity under adding an uncorrelated observation:
if $\sigma_{\mathrm{tr}}(h) \ge 0$ for all $h \ge 0$, $\sigma_{\mathrm{tr}}(0) > 0$, and
$\sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_{n+1}\|) = 0$ for all $i < n$, then
$\mathrm{ESS}_{\mathcal{F}}^{(n+1)} > \mathrm{ESS}_{\mathcal{F}}^{(n)}$. -/
theorem functionalESS_lt_succ {d n : ℕ} (hn : 0 < n) (σTr : ℝ → ℝ)
    (hσ0 : 0 < σTr 0) (hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ σTr h)
    (s : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (huncorr : ∀ i : Fin n, σTr ‖s i.castSucc - s (Fin.last n)‖ = 0) :
    functionalESSOfTraceCov σTr (s ∘ Fin.castSucc) < functionalESSOfTraceCov σTr s := by
  have hE_le : functionalESSOfTraceCov σTr (s ∘ Fin.castSucc) ≤ n :=
    functionalESSOfTraceCov_le_card hn σTr hσ0 hσ_nn (s ∘ Fin.castSucc)
  have hS_succ_pos : 0 < ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), σTr ‖s i - s j‖ :=
    (mul_pos (by positivity) hσ0).trans_le (sum_traceCov_ge_card_mul_zero σTr hσ_nn s)
  have hE_succ_pos : 0 < functionalESSOfTraceCov σTr s := by
    rw [functionalESSOfTraceCov_apply]
    exact mul_pos (mul_pos (by positivity) hσ0) (inv_pos.2 hS_succ_pos)
  have hdiv := functionalESS_div_succ hn σTr hσ0 hσ_nn s huncorr
  generalize functionalESSOfTraceCov σTr (s ∘ Fin.castSucc) = E_n at hE_le hdiv ⊢
  generalize functionalESSOfTraceCov σTr s = E_succ at hE_succ_pos hdiv ⊢
  have hratio : E_n / E_succ < 1 := by
    rw [hdiv, div_lt_one (by positivity)]
    have hn_sq : (n : ℝ) ^ 2 + E_n ≤ (n : ℝ) ^ 2 + n := add_le_add_right hE_le ((n : ℝ) ^ 2)
    linarith [show (n : ℝ) ^ 2 + n < (n + 1 : ℝ) ^ 2 by nlinarith]
  exact (div_lt_one hE_succ_pos).1 hratio

/-- Extreme regime (1) for an isotropic `FunctionalSpace`-valued random field: if observations
at distinct sample locations $\bm{s}_i, \bm{s}_j$ ($i \ne j$) are pairwise independent, then
$\mathrm{ESS}_{\mathcal{F}} = n$. -/
theorem functionalESS_eq_card_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} [NeZero d]
    (hn : 0 < n) (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsIsotropicFunctionalField P χ)
    (hσ0 : 0 < isoTraceCov P χ 0)
    (s : Fin n → EuclideanSpace ℝ (Fin d))
    (hind : ∀ i j : Fin n, i ≠ j →
      @ProbabilityTheory.IndepFun Ω FunctionalSpace FunctionalSpace _
        (borel FunctionalSpace) (borel FunctionalSpace) (χ (s i)) (χ (s j)) P) :
    functionalESS P χ s = n := by
  refine functionalESS_eq_card_of_offDiag_zero hn (isoTraceCov P χ) hσ0.ne' s fun i j hij ↦ ?_
  rw [← isoTraceCov_norm_sub_eq P χ hχ (s i) (s j)]
  exact traceCovPair_eq_zero_of_indepFun P χ
    (hχ.weaklyStationary.memLp (s i)) (hχ.weaklyStationary.memLp (s j)) (hind i j hij)

/-- Strict monotonicity under adding an independent observation for an isotropic
`FunctionalSpace`-valued random field: if $\sigma_{\mathrm{tr}}(h) \ge 0$ for all $h \ge 0$,
$\sigma_{\mathrm{tr}}(0) > 0$, and $\chi_{\bm{s}_{n+1}}$ is independent of $\chi_{\bm{s}_i}$ for
each $i < n$, then $\mathrm{ESS}_{\mathcal{F}}^{(n+1)} > \mathrm{ESS}_{\mathcal{F}}^{(n)}$. -/
theorem functionalESS_lt_succ_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} [NeZero d]
    (hn : 0 < n) (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    (hχ : IsIsotropicFunctionalField P χ)
    (hσ0 : 0 < isoTraceCov P χ 0)
    (hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ isoTraceCov P χ h)
    (s : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (hind : ∀ i : Fin n,
      @ProbabilityTheory.IndepFun Ω FunctionalSpace FunctionalSpace _
        (borel FunctionalSpace) (borel FunctionalSpace) (χ (s i.castSucc)) (χ (s (Fin.last n))) P) :
    functionalESS P χ (s ∘ Fin.castSucc) < functionalESS P χ s := by
  refine functionalESS_lt_succ hn (isoTraceCov P χ) hσ0 hσ_nn s fun i ↦ ?_
  rw [← isoTraceCov_norm_sub_eq P χ hχ (s i.castSucc) (s (Fin.last n))]
  exact traceCovPair_eq_zero_of_indepFun P χ
    (hχ.weaklyStationary.memLp (s i.castSucc))
    (hχ.weaklyStationary.memLp (s (Fin.last n))) (hind i)

/-- Joint non-vacuity witness for `functionalESS_bounds`: constructs an explicit non-degenerate
isotropic `FunctionalSpace`-valued random field $\chi$ on `(Set.Icc (0 : ℝ) 1, unitIntervalMeas)`
whose trace-covariogram satisfies $\sigma_{\mathrm{tr}}(0) > 0$ and $\sigma_{\mathrm{tr}}(h) \ge 0$
for all $h \ge 0$, yielding $1 \le \mathrm{ESS}_{\mathcal{F}} \le n$. -/
theorem exists_nondegenerate_isotropicField_ess_bounds {d n : ℕ} [NeZero d] (hn : 0 < n)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ (χ : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → FunctionalSpace),
      IsIsotropicFunctionalField unitIntervalMeas χ ∧
        0 < isoTraceCov unitIntervalMeas χ 0 ∧
        (∀ h : ℝ, 0 ≤ h → 0 ≤ isoTraceCov unitIntervalMeas χ h) ∧
        1 ≤ functionalESS unitIntervalMeas χ s ∧
        functionalESS unitIntervalMeas χ s ≤ n := by
  have huniv : unitIntervalMeas (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [unitIntervalMeas_def, comap_subtype_coe_apply measurableSet_Icc, Set.image_univ,
      Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Icc]
    norm_num
  let _ : IsProbabilityMeasure unitIntervalMeas := ⟨huniv⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : FunctionalSpace)
  let z : Set.Icc (0 : ℝ) 1 → ℝ := fun ω ↦ Real.cos (2 * Real.pi * ω.1)
  have hz_cont : Continuous z := by fun_prop
  let χ : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → FunctionalSpace :=
    fun _ ω ↦ z ω • v₀
  have hχ_memLp : ∀ x : EuclideanSpace ℝ (Fin d), MemLp (χ x) 2 unitIntervalMeas := fun _ ↦
    MemLp.of_bound (hz_cont.aestronglyMeasurable.smul_const v₀) ‖v₀‖ (.of_forall fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg v₀) (Real.abs_cos_le_one _))
  have hχ_iso : IsIsotropicFunctionalField unitIntervalMeas χ := by
    rw [isIsotropicFunctionalField_iff, isWeaklyStationaryFunctionalField_iff]
    refine ⟨⟨hχ_memLp, ⟨meanFunc unitIntervalMeas χ 0, fun _ ↦ by simp [meanFunc_apply, χ]⟩,
      fun _ _ _ _ _ ↦ by simp [covOperator_def, χ]⟩, fun _ _ _ _ _ ↦ by simp [covOperator_def, χ]⟩
  have hnc : ¬ ∃ c : FunctionalSpace, χ 0 =ᵐ[unitIntervalMeas] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have heq := (Continuous.ae_eq_iff_eq unitIntervalMeas
      (hz_cont.smul continuous_const) continuous_const).1 hc
    have h0 : v₀ = c := by
      have h := congrFun heq ⟨(0 : ℝ), le_rfl, zero_le_one⟩
      simpa [χ, z] using h
    have h1 : -v₀ = c := by
      have h := congrFun heq ⟨1 / 2, by norm_num, by norm_num⟩
      have hcos : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
        rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      change Real.cos (2 * Real.pi * (1 / 2 : ℝ)) • v₀ = c at h
      rw [hcos, neg_one_smul] at h
      exact h
    have hc0 : c = 0 := by
      have hcc : c = -c := by
        calc c = v₀ := h0.symm
          _ = -(-v₀) := (neg_neg v₀).symm
          _ = -c := congrArg Neg.neg h1
      have h2c : (2 : ℝ) • c = 0 := by
        calc (2 : ℝ) • c = c + c := two_smul ℝ c
          _ = c + -c := by nth_rw 2 [hcc]
          _ = 0 := add_neg_cancel c
      exact (smul_eq_zero.1 h2c).resolve_left (by norm_num)
    exact hv₀ (h0.trans hc0)
  have hσ0 : 0 < isoTraceCov unitIntervalMeas χ 0 := by
    rw [isoTraceCov_zero]
    exact traceCovPair_zero_pos_of_not_ae_const unitIntervalMeas χ (hχ_memLp 0) hnc
  have hσ_nn : ∀ h : ℝ, 0 ≤ h → 0 ≤ isoTraceCov unitIntervalMeas χ h := fun _ _ ↦ by
    rw [isoTraceCov_apply, traceCovPair_apply, meanFunc_apply, meanFunc_apply]
    exact integral_nonneg fun _ ↦ real_inner_self_nonneg
  obtain ⟨hlo, hhi⟩ := functionalESS_bounds hn unitIntervalMeas χ hχ_iso hσ0 hσ_nn s
  exact ⟨χ, hχ_iso, hσ0, hσ_nn, hlo, hhi⟩

end FunctionalESSDefinitionAndProperties

/-! ### Section 3.2: Empirical trace-covariogram and plug-in functional ESS -/

section EmpiricalTraceCovAndPlugInESS

/-- Sample mean function $\overline{\chi} = \frac{1}{n} \sum_{i=1}^n \chi_{\bm{s}_i} \in
\mathcal{H}$ for $n$ functional observations in `FunctionalSpace`. -/
noncomputable def sampleMeanFunc {n : ℕ} (x : Fin n → FunctionalSpace) : FunctionalSpace :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, x i

/-- Definitional characterization of `sampleMeanFunc`. -/
theorem sampleMeanFunc_def {n : ℕ} (x : Fin n → FunctionalSpace) :
    sampleMeanFunc x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by rfl

/-- Pointwise evaluation of `sampleMeanFunc`. -/
@[grind =]
theorem sampleMeanFunc_apply {n : ℕ} (x : Fin n → FunctionalSpace) :
    sampleMeanFunc x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by rfl

/-- If all $n$ observed curves ($0 < n$) equal a common curve $f \in \mathcal{H}$, then
$\overline{\chi} = f$. -/
theorem sampleMeanFunc_const {n : ℕ} (hn : 0 < n) (f : FunctionalSpace) :
    sampleMeanFunc (fun _ : Fin n ↦ f) = f := by
  rw [sampleMeanFunc_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n f, ← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'),
    one_smul]

/-- Lag neighborhood $N(h, \delta) = \{(i, j) : h - \delta < \|\bm{s}_i - \bm{s}_j\| < h + \delta\}$
of spatial index pairs whose pairwise distance lies within tolerance $\delta$ of $h$. -/
noncomputable def lagNeighborhood {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (h δ : ℝ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ h - δ < ‖s p.1 - s p.2‖ ∧ ‖s p.1 - s p.2‖ < h + δ

/-- Membership characterization for `lagNeighborhood`. -/
@[simp, grind =]
theorem mem_lagNeighborhood {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (h δ : ℝ) (p : Fin n × Fin n) :
    p ∈ lagNeighborhood s h δ ↔ h - δ < ‖s p.1 - s p.2‖ ∧ ‖s p.1 - s p.2‖ < h + δ := by
  simp [lagNeighborhood]

/-- Exact-lag pair set $N(h) = \{(i, j) : \|\bm{s}_i - \bm{s}_j\| = h\}$. -/
noncomputable def exactLagNeighborhood {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ℝ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ ‖s p.1 - s p.2‖ = h

/-- Membership characterization for `exactLagNeighborhood`. -/
@[simp, grind =]
theorem mem_exactLagNeighborhood {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (p : Fin n × Fin n) :
    p ∈ exactLagNeighborhood s h ↔ ‖s p.1 - s p.2‖ = h := by
  simp [exactLagNeighborhood]

/-- Empirical trace-covariogram at lag distance $h$ with tolerance $\delta$:
$\widehat{\sigma}_{\mathrm{tr}}(h) =
\frac{1}{|N(h, \delta)|} \sum_{(i, j) \in N(h, \delta)}
\langle \chi_{\bm{s}_i} - \overline{\chi}, \chi_{\bm{s}_j} - \overline{\chi} \rangle_{\mathcal{H}}$.
-/
noncomputable def empiricalTraceCov {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h δ : ℝ) : ℝ :=
  ((lagNeighborhood s h δ).card : ℝ)⁻¹ *
    (∑ p ∈ lagNeighborhood s h δ, ⟪x p.1 - sampleMeanFunc x, x p.2 - sampleMeanFunc x⟫_ℝ)

/-- Definitional characterization of `empiricalTraceCov`. -/
theorem empiricalTraceCov_def {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h δ : ℝ) :
    empiricalTraceCov s x h δ =
      ((lagNeighborhood s h δ).card : ℝ)⁻¹ *
        (∑ p ∈ lagNeighborhood s h δ, ⟪x p.1 - sampleMeanFunc x, x p.2 - sampleMeanFunc x⟫_ℝ) := by
  rfl

/-- Pointwise evaluation of `empiricalTraceCov`. -/
@[grind =]
theorem empiricalTraceCov_apply {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h δ : ℝ) :
    empiricalTraceCov s x h δ =
      ((lagNeighborhood s h δ).card : ℝ)⁻¹ *
        (∑ p ∈ lagNeighborhood s h δ, ⟪x p.1 - sampleMeanFunc x, x p.2 - sampleMeanFunc x⟫_ℝ) := by
  rfl

/-- Integral representation of `empiricalTraceCov` over `[0, 1]`:
$\widehat{\sigma}_{\mathrm{tr}}(h) =
\frac{1}{|N(h, \delta)|} \sum_{(i, j) \in N(h, \delta)}
\int_{[0, 1]} (\chi_{\bm{s}_i}(t) - \overline{\chi}(t))
(\chi_{\bm{s}_j}(t) - \overline{\chi}(t))\,\mathrm{d}t$. -/
theorem empiricalTraceCov_eq_integral {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h δ : ℝ) :
    empiricalTraceCov s x h δ =
      ((lagNeighborhood s h δ).card : ℝ)⁻¹ *
        (∑ p ∈ lagNeighborhood s h δ,
          ∫ t : Set.Icc (0 : ℝ) 1,
            (x p.1 - sampleMeanFunc x) t * (x p.2 - sampleMeanFunc x) t ∂unitIntervalMeas) := by
  rw [empiricalTraceCov_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- Exact-lag empirical trace-covariogram:
$\widehat{\sigma}_{\mathrm{tr}}^{(0)}(h) =
\frac{1}{|N(h)|} \sum_{(i, j) \in N(h)}
\langle \chi_{\bm{s}_i} - \overline{\chi}, \chi_{\bm{s}_j} - \overline{\chi} \rangle_{\mathcal{H}}$.
-/
noncomputable def empiricalTraceCovExact {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h : ℝ) : ℝ :=
  ((exactLagNeighborhood s h).card : ℝ)⁻¹ *
    (∑ p ∈ exactLagNeighborhood s h, ⟪x p.1 - sampleMeanFunc x, x p.2 - sampleMeanFunc x⟫_ℝ)

/-- Pointwise evaluation of `empiricalTraceCovExact`. -/
@[grind =]
theorem empiricalTraceCovExact_apply {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h : ℝ) :
    empiricalTraceCovExact s x h =
      ((exactLagNeighborhood s h).card : ℝ)⁻¹ *
        (∑ p ∈ exactLagNeighborhood s h,
          ⟪x p.1 - sampleMeanFunc x, x p.2 - sampleMeanFunc x⟫_ℝ) := by rfl

/-- At exact lag $h = 0$ when all sample locations $\bm{s}_1, \dots, \bm{s}_n$ are pairwise
distinct, $\widehat{\sigma}_{\mathrm{tr}}^{(0)}(0) =
\frac{1}{n} \sum_{i=1}^n \|\chi_{\bm{s}_i} - \overline{\chi}\|_{\mathcal{H}}^2 \ge 0$. -/
theorem empiricalTraceCovExact_zero_of_injective {d n : ℕ}
    {s : Fin n → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (x : Fin n → FunctionalSpace) :
    empiricalTraceCovExact s x 0 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleMeanFunc x‖ ^ 2 := by
  have hfilter : exactLagNeighborhood s 0 =
      Finset.univ.map ⟨fun i : Fin n ↦ (i, i), fun i j hij ↦ (Prod.mk.inj hij).1⟩ := by
    ext p
    simp only [mem_exactLagNeighborhood, norm_eq_zero, sub_eq_zero, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · intro hp
      exact ⟨p.1, Prod.ext rfl (hs hp)⟩
    · rintro ⟨i, rfl⟩
      rfl
  rw [empiricalTraceCovExact_apply, hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _

/-- Nonnegativity of $\widehat{\sigma}_{\mathrm{tr}}^{(0)}(0)$ for pairwise distinct sample
locations. -/
theorem empiricalTraceCovExact_zero_nonneg_of_injective {d n : ℕ}
    {s : Fin n → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (x : Fin n → FunctionalSpace) :
    0 ≤ empiricalTraceCovExact s x 0 := by
  rw [empiricalTraceCovExact_zero_of_injective hs]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical (semi) trace-variogram at lag distance $h$ with tolerance $\delta$:
$\widehat{\gamma}_{\mathrm{tr}}(h) =
\frac{1}{2 |N(h, \delta)|} \sum_{(i, j) \in N(h, \delta)}
\|\chi_{\bm{s}_i} - \chi_{\bm{s}_j}\|_{\mathcal{H}}^2$. -/
noncomputable def empiricalTraceVariogram {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((lagNeighborhood s h δ).card : ℝ)⁻¹ *
    (∑ p ∈ lagNeighborhood s h δ, ‖x p.1 - x p.2‖ ^ 2)

/-- Pointwise evaluation of `empiricalTraceVariogram`. -/
@[grind =]
theorem empiricalTraceVariogram_apply {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h δ : ℝ) :
    empiricalTraceVariogram s x h δ =
      (1 / 2 : ℝ) * ((lagNeighborhood s h δ).card : ℝ)⁻¹ *
        (∑ p ∈ lagNeighborhood s h δ, ‖x p.1 - x p.2‖ ^ 2) := by rfl

/-- Nonnegativity of `empiricalTraceVariogram`. -/
theorem empiricalTraceVariogram_nonneg {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin n → FunctionalSpace) (h δ : ℝ) :
    0 ≤ empiricalTraceVariogram s x h δ := by
  rw [empiricalTraceVariogram_apply]
  exact mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Plug-in estimator of the functional effective sample size associated with a fitted
trace-covariogram model $\widehat{\sigma}_{\mathrm{tr}} : \mathbb{R} \to \mathbb{R}$:
$\widehat{\mathrm{ESS}}_{\mathcal{F}} = n^2 \widehat{\sigma}_{\mathrm{tr}}(0)
\left(\sum_{i=1}^n \sum_{j=1}^n
\widehat{\sigma}_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_j\|)\right)^{-1}$. -/
noncomputable def plugInFunctionalESS {d n : ℕ} (sigmaHat : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  functionalESSOfTraceCov sigmaHat s

/-- Definitional characterization of `plugInFunctionalESS`. -/
theorem plugInFunctionalESS_def {d n : ℕ} (sigmaHat : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    plugInFunctionalESS sigmaHat s = functionalESSOfTraceCov sigmaHat s := by rfl

/-- Pointwise evaluation of `plugInFunctionalESS`. -/
@[grind =]
theorem plugInFunctionalESS_apply {d n : ℕ} (sigmaHat : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    plugInFunctionalESS sigmaHat s =
      (n : ℝ) ^ 2 * sigmaHat 0 *
        (∑ i : Fin n, ∑ j : Fin n, sigmaHat ‖s i - s j‖)⁻¹ := by rfl

/-- Bounds $1 \le \widehat{\mathrm{ESS}}_{\mathcal{F}} \le n$ for any fitted trace-covariogram
model satisfying $0 \le \widehat{\sigma}_{\mathrm{tr}}(h) \le \widehat{\sigma}_{\mathrm{tr}}(0)$
with $0 < \widehat{\sigma}_{\mathrm{tr}}(0)$ and $0 < n$. -/
theorem plugInFunctionalESS_bounds {d n : ℕ} (hn : 0 < n) (sigmaHat : ℝ → ℝ)
    (hσ0 : 0 < sigmaHat 0)
    (hσ_bounds : ∀ h : ℝ, 0 ≤ h →
      0 ≤ sigmaHat h ∧ sigmaHat h ≤ sigmaHat 0)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ plugInFunctionalESS sigmaHat s ∧ plugInFunctionalESS sigmaHat s ≤ n :=
  functionalESSOfTraceCov_bounds hn sigmaHat hσ0 hσ_bounds s

/-- Plug-in functional ESS bounds $1 \le \widehat{\mathrm{ESS}}_{\mathcal{F}} \le n$ for the
fitted Exponential trace-covariogram model $\widehat{\sigma}_{\mathrm{tr}}(h) =
\widehat{\sigma}^2 \exp(-h / \widehat{\alpha})$ with $\widehat{\sigma}^2 > 0, \widehat{\alpha} > 0$.
-/
theorem expPlugInESS_bounds {d n : ℕ} (hn : 0 < n) {sigmaSq alpha : ℝ}
    (hσ : 0 < sigmaSq) (hα : 0 < alpha) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ plugInFunctionalESS (expTraceCov sigmaSq alpha) s ∧
      plugInFunctionalESS (expTraceCov sigmaSq alpha) s ≤ n := by
  refine plugInFunctionalESS_bounds hn (expTraceCov sigmaSq alpha) ?_ (fun h hh ↦ ?_) s
  · simpa using hσ
  · rw [expTraceCov_zero]
    exact ⟨expTraceCov_nonneg hσ.le h, expTraceCov_le hσ.le hα hh⟩

/-- Plug-in functional ESS bounds $1 \le \widehat{\mathrm{ESS}}_{\mathcal{F}} \le n$ for the
fitted Spherical trace-covariogram model with $\widehat{\sigma}^2 > 0, \widehat{\alpha} > 0$. -/
theorem sphPlugInESS_bounds {d n : ℕ} (hn : 0 < n) {sigmaSq alpha : ℝ}
    (hσ : 0 < sigmaSq) (hα : 0 < alpha) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ plugInFunctionalESS (sphTraceCov sigmaSq alpha) s ∧
      plugInFunctionalESS (sphTraceCov sigmaSq alpha) s ≤ n := by
  refine plugInFunctionalESS_bounds hn (sphTraceCov sigmaSq alpha) ?_ (fun h hh ↦ ?_) s
  · rw [sphTraceCov_zero hα.le]
    exact hσ
  · rw [sphTraceCov_zero hα.le]
    exact ⟨sphTraceCov_nonneg hσ.le hα hh, sphTraceCov_le hσ.le hα hh⟩

/-- Plug-in functional ESS bounds $1 \le \widehat{\mathrm{ESS}}_{\mathcal{F}} \le n$ for the
fitted Gaussian trace-covariogram model $\widehat{\sigma}_{\mathrm{tr}}(h) =
\widehat{\sigma}^2 \exp(-h^2 / \widehat{\alpha}^2)$ with $\widehat{\sigma}^2 > 0$. -/
theorem gaussPlugInESS_bounds {d n : ℕ} (hn : 0 < n) {sigmaSq alpha : ℝ}
    (hσ : 0 < sigmaSq) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ plugInFunctionalESS (gaussTraceCov sigmaSq alpha) s ∧
      plugInFunctionalESS (gaussTraceCov sigmaSq alpha) s ≤ n := by
  refine plugInFunctionalESS_bounds hn (gaussTraceCov sigmaSq alpha) ?_ (fun h _ ↦ ?_) s
  · simpa using hσ
  · rw [gaussTraceCov_zero]
    exact ⟨gaussTraceCov_nonneg hσ.le h, gaussTraceCov_le hσ.le h⟩

/-- Plug-in functional ESS computed from a fitted trace-variogram model
$\widehat{\gamma}_{\mathrm{tr}} : \mathbb{R} \to \mathbb{R}$ and sill $\widehat{\sigma}^2$ via
$\widehat{\sigma}_{\mathrm{tr}}(h) = \widehat{\sigma}^2 - \widehat{\gamma}_{\mathrm{tr}}(h)$. -/
noncomputable def plugInFunctionalESSOfVariogram {d n : ℕ} (sigmaSq : ℝ) (gammaHat : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  plugInFunctionalESS (fun h ↦ sigmaSq - gammaHat h) s

/-- Pointwise evaluation of `plugInFunctionalESSOfVariogram`. -/
@[grind =]
theorem plugInFunctionalESSOfVariogram_apply {d n : ℕ} (sigmaSq : ℝ) (gammaHat : ℝ → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    plugInFunctionalESSOfVariogram sigmaSq gammaHat s =
      plugInFunctionalESS (fun h ↦ sigmaSq - gammaHat h) s := by rfl

/-- Bounds $1 \le \widehat{\mathrm{ESS}}_{\mathcal{F}} \le n$ for the variogram-based plug-in
estimator whenever $0 < n$, $0 < \widehat{\sigma}^2$, $\widehat{\gamma}_{\mathrm{tr}}(0) = 0$, and
$0 \le \widehat{\gamma}_{\mathrm{tr}}(h) \le \widehat{\sigma}^2$ for all $h \ge 0$. -/
theorem plugInFunctionalESSOfVariogram_bounds {d n : ℕ} (hn : 0 < n) {sigmaSq : ℝ}
    (hσ : 0 < sigmaSq) (gammaHat : ℝ → ℝ) (hγ0 : gammaHat 0 = 0)
    (hγ_bounds : ∀ h : ℝ, 0 ≤ h → 0 ≤ gammaHat h ∧ gammaHat h ≤ sigmaSq)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 ≤ plugInFunctionalESSOfVariogram sigmaSq gammaHat s ∧
      plugInFunctionalESSOfVariogram sigmaSq gammaHat s ≤ n := by
  refine plugInFunctionalESS_bounds hn (fun h ↦ sigmaSq - gammaHat h) ?_ (fun h hh ↦ ?_) s
  · simpa [hγ0] using hσ
  · simp only [hγ0, sub_zero]
    obtain ⟨hlo, hhi⟩ := hγ_bounds h hh
    exact ⟨sub_nonneg.2 hhi, sub_le_self sigmaSq hlo⟩

end EmpiricalTraceCovAndPlugInESS

end Papers.arxiv_2601_20812
