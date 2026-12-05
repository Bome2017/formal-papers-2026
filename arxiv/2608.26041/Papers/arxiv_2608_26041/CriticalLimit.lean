module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Fang, Feng Guo, Aman Mishra, P.
   Muthukumar, "Critical Norm Profiles for Finite-Prime Composition Operators on the Hardy Space
   of Dirichlet Series", arXiv:2608.26041 (v1), https://arxiv.org/abs/2608.26041. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26041.WeightedHankel
public import Papers.arxiv_2608_26041.CoefficientRealization

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Critical Boundary Scaling, Multivariate Hankel Limit, and Concentration Deficit

This module formalizes the critical boundary scaling $\sigma = 1/2 + \delta$,
$\boldsymbol{r} = \delta \boldsymbol{\rho}$ ($\delta > 0$, $\boldsymbol{\rho} \in B_d$) for
finite-prime composition operators on the Hardy space $\mathcal{H}^2$ of Dirichlet series, the
multivariate weighted Hankel operator $\mathcal{H}_{\boldsymbol{\rho}}$ on
$\ell^2(\mathbb{N}_0^d)$ and its contraction factorization bound, the uniform operator-norm
asymptotic $2\delta A_{\delta, \boldsymbol{\rho}} \to \mathcal{H}_{\boldsymbol{\rho}}$ as
$\delta \downarrow 0$, the exact one-prime critical norm profile, and the concentration deficit
inequality together with the complete characterization of equality cases in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2608.26041».normSimplex`, `Papers.«arxiv-2608.26041».totalMass`,
  `Papers.«arxiv-2608.26041».criticalSymbol`, `Papers.«arxiv-2608.26041».criticalCoeffOp`,
  `Papers.«arxiv-2608.26041».criticalGramOp`, `Papers.«arxiv-2608.26041».criticalCompositionOp`:
  normalized parameter simplex $B_d$, total mass $R_{\boldsymbol{\rho}}$, and critically scaled
  finite-prime operators.
- `Papers.«arxiv-2608.26041».multivariateHankelEntry`,
  `Papers.«arxiv-2608.26041».multivariateHankelOp`,
  `Papers.«arxiv-2608.26041».isSelfAdjoint_multivariateHankelOp`,
  `Papers.«arxiv-2608.26041».norm_multivariateHankelOp_le`: multivariate weighted Hankel operator
  $\mathcal{H}_{\boldsymbol{\rho}}$ on $\ell^2(\mathbb{N}_0^d)$ and its norm bound
  $\|\mathcal{H}_{\boldsymbol{\rho}}\| \le 2 / (1 + \sqrt{1 - R_{\boldsymbol{\rho}}^2})$.
- `Papers.«arxiv-2608.26041».exists_uniform_criticalGramOp_approx`,
  `Papers.«arxiv-2608.26041».tendsto_two_mul_criticalCompositionOp_norm_sq`: uniform $O(\delta)$
  Hilbert–Schmidt approximation of $2\delta A_{\delta, \boldsymbol{\rho}}$ by
  $\mathcal{H}_{\boldsymbol{\rho}}$ over $\boldsymbol{\rho} \in B_d$ and critical norm limit.
- `Papers.«arxiv-2608.26041».norm_multivariateHankelOp_fin_one`,
  `Papers.«arxiv-2608.26041».tendsto_onePrime_critical_norm_sq`: one-prime identification with the
  signed Hankel operator $\widetilde{H}_{\rho/2}$ and exact critical limit
  $2 / (1 + \sqrt{1 - \rho^2})$.
- `Papers.«arxiv-2608.26041».concentrationRatio`,
  `Papers.«arxiv-2608.26041».concentration_deficit_le`,
  `Papers.«arxiv-2608.26041».norm_multivariateHankelOp_eq_hankelNormProfile_iff`: concentration
  deficit lower bound and characterization of equality by support of cardinality at most one.

## Source correspondence

In `arXiv:2608.26041v1` (`Affine26Aug2026.tex`, Section 3):
- Equations (3.3)–(3.4): `normSimplex`, `totalMass`, `criticalSymbol`, `criticalCoeffOp`,
  `criticalGramOp`, `criticalCompositionOp`, `criticalGramOp_matrix_entry`,
  `norm_criticalCompositionOp_sq_eq_norm_criticalGramOp`.
- Equation (3.5) and Lemma 3.3: `multivariateHankelEntry`, `multivariateHankelOp`,
  `summable_multivariateHankel_row`, `multivariateHankelOp_apply`,
  `isSelfAdjoint_multivariateHankelOp`, `norm_multivariateHankelOp_zero`,
  `norm_multivariateHankelOp_le`, `norm_multivariateHankelOp_le_hankelNormProfile`.
- Theorem 3.4: `exists_uniform_criticalGramOp_approx`, `exists_iSup_criticalGramOp_approx`,
  `exists_sSup_criticalCompositionOp_approx`.
- Corollary 3.5: `tendsto_two_mul_criticalCompositionOp_norm_sq`,
  `tendsto_criticalCompositionOp_norm_sq_nhdsGT`.
- Corollary 3.6: `norm_multivariateHankelOp_fin_one`, `tendsto_onePrime_critical_norm_sq`,
  `tendsto_onePrime_critical_norm_sq_subtype`.
- Theorem 3.7 (lines 1684–1777): `concentrationRatio`, `concentration_deficit_le`,
  `norm_multivariateHankelOp_eq_hankelNormProfile_iff`,
  `norm_multivariateHankelOp_eq_hankelNormProfile_iff_card_le_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Finset Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2608_26041

/-! ### 1. Critical Scaling and Normalized Parameter Simplex `B_d` -/

/-- The normalized critical parameter simplex
$B_d = \{\boldsymbol{\rho} \in [0, 1]^d : \sum_{j=1}^d \rho_j \le 1\}$. -/
def normSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {ρ | (∀ j, 0 ≤ ρ j ∧ ρ j ≤ 1) ∧ ∑ j, ρ j ≤ 1}

/-- Unfolding lemma for `normSimplex`. -/
theorem normSimplex_def (d : ℕ) :
    normSimplex d = {ρ | (∀ j, 0 ≤ ρ j ∧ ρ j ≤ 1) ∧ ∑ j, ρ j ≤ 1} := by rfl

/-- Membership characterization for `normSimplex`. -/
@[simp, grind =]
theorem mem_normSimplex_iff {d : ℕ} {ρ : Fin d → ℝ} :
    ρ ∈ normSimplex d ↔ (∀ j, 0 ≤ ρ j ∧ ρ j ≤ 1) ∧ ∑ j, ρ j ≤ 1 := by rfl

/-- The zero vector belongs to `normSimplex d`. -/
theorem zero_mem_normSimplex (d : ℕ) : (0 : Fin d → ℝ) ∈ normSimplex d := by
  simp [mem_normSimplex_iff]

/-- The simplex `normSimplex d` is nonempty for every `d`. -/
theorem normSimplex_nonempty (d : ℕ) : (normSimplex d).Nonempty := ⟨0, zero_mem_normSimplex d⟩

/-- Total mass $R_{\boldsymbol{\rho}} = \sum_{j=1}^d \rho_j$ of a parameter vector
$\boldsymbol{\rho} : \mathrm{Fin}\,d \to \mathbb{R}$. -/
def totalMass {d : ℕ} (ρ : Fin d → ℝ) : ℝ := ∑ j, ρ j

/-- Unfolding lemma for `totalMass`. -/
theorem totalMass_def {d : ℕ} (ρ : Fin d → ℝ) : totalMass ρ = ∑ j, ρ j := by rfl

/-- The total mass of the zero vector is `0`. -/
@[simp]
theorem totalMass_zero {d : ℕ} : totalMass (0 : Fin d → ℝ) = 0 := by simp [totalMass]

/-- Every vector in `normSimplex d` has nonnegative total mass. -/
theorem totalMass_nonneg {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d) : 0 ≤ totalMass ρ :=
  Finset.sum_nonneg fun j _ ↦ (hρ.1 j).1

/-- Every vector in `normSimplex d` has total mass at most `1`. -/
theorem totalMass_le_one {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d) : totalMass ρ ≤ 1 :=
  hρ.2

/-- For $\boldsymbol{\rho} \in B_d$, the total mass vanishes iff $\boldsymbol{\rho} = 0$. -/
theorem totalMass_eq_zero_iff {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d) :
    totalMass ρ = 0 ↔ ρ = 0 := by
  rw [totalMass_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hρ.1 j).1]
  exact ⟨fun h ↦ funext fun j ↦ h j (Finset.mem_univ j), fun h j _ ↦ by rw [h]; rfl⟩

/-- For $\boldsymbol{\rho} \in B_d$, the total mass is strictly positive iff
$\boldsymbol{\rho} \neq \boldsymbol{0}$. -/
theorem totalMass_pos_iff {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d) :
    0 < totalMass ρ ↔ ρ ≠ 0 :=
  ⟨fun h h0 ↦ by rw [h0, totalMass_zero] at h; exact lt_irrefl 0 h,
    fun hne ↦ lt_of_le_of_ne (totalMass_nonneg hρ)
      (Ne.symm ((totalMass_eq_zero_iff hρ).not.mpr hne))⟩

private lemma critical_sigma_gt {δ : ℝ} (hδ : 0 < δ) : (1 / 2 : ℝ) < 1 / 2 + δ := by linarith

private lemma critical_smul_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (j : Fin d) : 0 ≤ (δ • ρ) j := mul_nonneg hδ.le (hρ.1 j).1

private lemma critical_smul_sum_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) : ∑ j, (δ • ρ) j ≤ (1 / 2 + δ) - 1 / 2 := by
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; nlinarith [hρ.2]

/-- The critically scaled finite-prime symbol
$\varphi_{\delta, \boldsymbol{\rho}}(s) =
\frac{1}{2} + \delta + \delta \sum_{j=1}^d \rho_j p_j^{-s}$. -/
def criticalSymbol {d : ℕ} (p : Fin d → ℕ) (δ : ℝ) (ρ : Fin d → ℝ) : ℂ → ℂ :=
  finitePrimeSymbol p (1 / 2 + δ) (δ • ρ)

/-- Unfolding lemma for `criticalSymbol`. -/
theorem criticalSymbol_def {d : ℕ} (p : Fin d → ℕ) (δ : ℝ) (ρ : Fin d → ℝ) :
    criticalSymbol p δ ρ = finitePrimeSymbol p (1 / 2 + δ) (δ • ρ) := by rfl

/-- Pointwise evaluation of `criticalSymbol`. -/
@[simp, grind =]
theorem criticalSymbol_apply {d : ℕ} (p : Fin d → ℕ) (δ : ℝ) (ρ : Fin d → ℝ) (s : ℂ) :
    criticalSymbol p δ ρ s =
      ((1 / 2 + δ : ℝ) : ℂ) + ∑ j : Fin d, ((δ * ρ j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
  rw [criticalSymbol_def, finitePrimeSymbol_def]; rfl

/-- Critically scaled finite-prime coefficient operator
$T_{\delta, \boldsymbol{\rho}} = T_{1/2 + \delta, \delta \boldsymbol{\rho}} :
\ell^2(\mathbb{N}^+) \to \ell^2(\mathbb{N}_0^d)$ for $\delta > 0$ and
$\boldsymbol{\rho} \in B_d$. -/
def criticalCoeffOp {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  coeffOp (1 / 2 + δ) (δ • ρ) (by exact critical_sigma_gt hδ)
    (by exact critical_smul_nonneg hδ hρ) (by exact critical_smul_sum_le hδ hρ)

/-- Unfolding lemma for `criticalCoeffOp`. -/
theorem criticalCoeffOp_def {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) :
    criticalCoeffOp δ hδ ρ hρ = coeffOp (1 / 2 + δ) (δ • ρ) (by exact critical_sigma_gt hδ)
      (by exact critical_smul_nonneg hδ hρ) (by exact critical_smul_sum_le hδ hρ) := by rfl

/-- Critically scaled output Gram operator
$A_{\delta, \boldsymbol{\rho}} = T_{\delta, \boldsymbol{\rho}} T_{\delta, \boldsymbol{\rho}}^*$ on
$\ell^2(\mathbb{N}_0^d)$. -/
def criticalGramOp {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  outputGramOp (1 / 2 + δ) (δ • ρ) (by exact critical_sigma_gt hδ)
    (by exact critical_smul_nonneg hδ hρ) (by exact critical_smul_sum_le hδ hρ)

/-- Unfolding lemma for `criticalGramOp` in terms of `outputGramOp`. -/
theorem criticalGramOp_def {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) :
    criticalGramOp δ hδ ρ hρ = outputGramOp (1 / 2 + δ) (δ • ρ) (by exact critical_sigma_gt hδ)
      (by exact critical_smul_nonneg hδ hρ) (by exact critical_smul_sum_le hδ hρ) := by rfl

/-- Factorization $A_{\delta, \boldsymbol{\rho}} =
T_{\delta, \boldsymbol{\rho}} T_{\delta, \boldsymbol{\rho}}^*$. -/
theorem criticalGramOp_eq_comp_adjoint {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) :
    criticalGramOp δ hδ ρ hρ =
      (criticalCoeffOp δ hδ ρ hρ).comp (criticalCoeffOp δ hδ ρ hρ).adjoint := by
  rw [criticalGramOp_def, outputGramOp_def, criticalCoeffOp_def]

/-- Critically scaled composition operator $C_{\varphi_{\delta, \boldsymbol{\rho}}}$ on
`HardyDirichletSpace` for distinct primes $p_1, \dots, p_d$, $\delta > 0$, and
$\boldsymbol{\rho} \in B_d$. -/
def criticalCompositionOp {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, Nat.Prime (p j))
    (hp_inj : Function.Injective p) (δ : ℝ) (hδ : 0 < δ) (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) : HardyDirichletSpace →L[ℂ] HardyDirichletSpace :=
  finitePrimeCompositionOp p hp hp_inj (1 / 2 + δ) (δ • ρ) (by exact critical_sigma_gt hδ)
    (by exact critical_smul_nonneg hδ hρ) (by exact critical_smul_sum_le hδ hρ)

/-- Unfolding lemma for `criticalCompositionOp`. -/
theorem criticalCompositionOp_def {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, Nat.Prime (p j))
    (hp_inj : Function.Injective p) (δ : ℝ) (hδ : 0 < δ) (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) :
    criticalCompositionOp p hp hp_inj δ hδ ρ hρ =
      finitePrimeCompositionOp p hp hp_inj (1 / 2 + δ) (δ • ρ) (by exact critical_sigma_gt hδ)
        (by exact critical_smul_nonneg hδ hρ) (by exact critical_smul_sum_le hδ hρ) := by rfl

/-- Matrix entries of the critically scaled Gram operator $A_{\delta, \boldsymbol{\rho}}$:
$(A_{\delta, \boldsymbol{\rho}})_{\alpha, \beta} =
\frac{\delta^{|\alpha|+|\beta|} \boldsymbol{\rho}^{\alpha+\beta}}{\alpha!\,\beta!}
\zeta^{(|\alpha|+|\beta|)}(1 + 2\delta)$. -/
theorem criticalGramOp_matrix_entry {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) (α β : Fin d → ℕ) :
    (criticalGramOp δ hδ ρ hρ (lp.single 2 β (1 : ℂ))) α =
      ((δ ^ (multiDeg α + multiDeg β) * multiPow ρ (α + β) /
          ((multiFact α : ℝ) * (multiFact β : ℝ)) : ℝ) : ℂ) *
        iteratedDeriv (multiDeg α + multiDeg β) riemannZeta (1 + 2 * (δ : ℂ)) := by
  rw [criticalGramOp_def, outputGramOp_matrix_entry, multiPow_smul, multiDeg_add]
  rw [show (2 : ℂ) * ((1 / 2 + δ : ℝ) : ℂ) = 1 + 2 * (δ : ℂ) by push_cast; ring]

/-- Norm identity
$\|C_{\varphi_{\delta, \boldsymbol{\rho}}}\|^2 = \|A_{\delta, \boldsymbol{\rho}}\|$ for distinct
primes $p_1, \dots, p_d$. -/
theorem norm_criticalCompositionOp_sq_eq_norm_criticalGramOp {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (δ : ℝ) (hδ : 0 < δ)
    (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    ‖criticalCompositionOp p hp hp_inj δ hδ ρ hρ‖ ^ 2 = ‖criticalGramOp δ hδ ρ hρ‖ := by
  rw [criticalCompositionOp_def, criticalGramOp_def,
    norm_finitePrimeCompositionOp_eq_norm_coeffOp, norm_outputGramOp_eq_sq]

/-! ### 2. Multivariate Weighted Hankel Operator `ℋ_ρ` and Contraction Factorization -/

/-- Matrix entry $(\mathcal{H}_{\boldsymbol{\rho}})_{\alpha, \beta} =
(-1)^{|\alpha|+|\beta|} \frac{(|\alpha|+|\beta|)!}{\alpha!\,\beta!}
\prod_{j=1}^d (\rho_j / 2)^{\alpha_j + \beta_j}$ of the multivariate weighted Hankel matrix. -/
def multivariateHankelEntry {d : ℕ} (ρ : Fin d → ℝ) (α β : Fin d → ℕ) : ℂ :=
  (-1 : ℂ) ^ (multiDeg α + multiDeg β) *
    ((((multiDeg α + multiDeg β).factorial : ℝ) / ((multiFact α : ℝ) * (multiFact β : ℝ)) *
      multiPow ((1 / 2 : ℝ) • ρ) (α + β) : ℝ) : ℂ)

/-- Unfolding lemma for `multivariateHankelEntry`. -/
theorem multivariateHankelEntry_def {d : ℕ} (ρ : Fin d → ℝ) (α β : Fin d → ℕ) :
    multivariateHankelEntry ρ α β = (-1 : ℂ) ^ (multiDeg α + multiDeg β) *
      ((((multiDeg α + multiDeg β).factorial : ℝ) / ((multiFact α : ℝ) * (multiFact β : ℝ)) *
        multiPow ((1 / 2 : ℝ) • ρ) (α + β) : ℝ) : ℂ) := by rfl

/-- Symmetry $(\mathcal{H}_{\boldsymbol{\rho}})_{\alpha, \beta} =
(\mathcal{H}_{\boldsymbol{\rho}})_{\beta, \alpha}$ of the multivariate Hankel matrix. -/
theorem multivariateHankelEntry_symm {d : ℕ} (ρ : Fin d → ℝ) (α β : Fin d → ℕ) :
    multivariateHankelEntry ρ α β = multivariateHankelEntry ρ β α := by
  simp only [multivariateHankelEntry, add_comm (multiDeg α) (multiDeg β),
    mul_comm (multiFact α : ℝ) (multiFact β : ℝ), add_comm α β]

/-- Complex conjugation leaves `multivariateHankelEntry` invariant since its entries are real. -/
theorem conj_multivariateHankelEntry {d : ℕ} (ρ : Fin d → ℝ) (α β : Fin d → ℕ) :
    starRingEnd ℂ (multivariateHankelEntry ρ α β) = multivariateHankelEntry ρ α β := by
  simp [multivariateHankelEntry]

private lemma multivariateHankelEntry_zero {d : ℕ} (α β : Fin d → ℕ) :
    multivariateHankelEntry (0 : Fin d → ℝ) α β = if α = 0 ∧ β = 0 then 1 else 0 := by
  rw [multivariateHankelEntry_def, smul_zero]; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp [multiDeg_zero, multiFact_zero, multiPow_zero]
  · have hex : ∃ j : Fin d, (α + β) j ≠ 0 := by
      by_contra! hall
      exact h ⟨funext fun j ↦ Nat.eq_zero_of_add_eq_zero_right (hall j),
        funext fun j ↦ Nat.eq_zero_of_add_eq_zero_left (hall j)⟩
    rcases hex with ⟨j₀, hj₀⟩
    have hmp : multiPow (0 : Fin d → ℝ) (α + β) = 0 := by
      rw [multiPow_def]; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (zero_pow hj₀)
    simp [hmp]

private lemma summable_norm_sq_lp_multi {d : ℕ} (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) :
    Summable fun α : Fin d → ℕ ↦ ‖x α‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)

private lemma tsum_norm_sq_lp_multi {d : ℕ} (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) :
    (∑' α : Fin d → ℕ, ‖x α‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x).symm
private lemma summable_norm_sq_lp_nat (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun k : ℕ ↦ ‖x k‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
private lemma tsum_norm_sq_lp_nat (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (∑' k : ℕ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x).symm
private lemma single_eq_smul_one_multi {d : ℕ} (α : Fin d → ℕ) (c : ℂ) :
    lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 α c = c • lp.single 2 α 1 := by
  ext β; simp [lp.single_apply, Pi.single_apply]
private lemma clm_lp_multi_ext_single {d : ℕ}
    {S T : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2}
    (h : ∀ α β : Fin d → ℕ, S (lp.single 2 β 1) α = T (lp.single 2 β 1) α) : S = T := by
  have hsingle : ∀ β : Fin d → ℕ, S (lp.single 2 β 1) = T (lp.single 2 β 1) :=
    fun β ↦ by ext α; exact h α β
  ext x α
  have hx : HasSum (fun β : Fin d → ℕ ↦
      x β • lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 β 1) x := by
    simpa only [← single_eq_smul_one_multi] using lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x
  rw [(hx.mapL S).unique (by simpa only [map_smul, hsingle] using hx.mapL T)]
private lemma clm_lp_multi_adjoint_single {d : ℕ}
    (T : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)
    (α β : Fin d → ℕ) :
    T.adjoint (lp.single 2 β 1) α = starRingEnd ℂ (T (lp.single 2 α 1) β) := by
  have h1 : ⟪lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 α 1, T.adjoint (lp.single 2 β 1)⟫_ℂ =
      T.adjoint (lp.single 2 β 1) α := by rw [lp.inner_single_left]; simp [RCLike.inner_apply]
  have h2 : ⟪T (lp.single 2 α 1), lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 β 1⟫_ℂ =
      starRingEnd ℂ (T (lp.single 2 α 1) β) := by
    rw [lp.inner_single_right]; simp [RCLike.inner_apply]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, h2]
private lemma sum_multiDegFinset_eq_pow {d : ℕ} (r : Fin d → ℝ) (N : ℕ) :
    ∑ α ∈ multiDegFinset d N, ((N.factorial : ℝ) / (multiFact α : ℝ)) * multiPow r α =
      (∑ j, r j) ^ N := by
  have hset : multiDegFinset d N = Finset.filter (fun α : Fin d → ℕ ↦ multiDeg α = N)
      (Fintype.piFinset fun _ ↦ Finset.range (N + 1)) := by
    ext α
    simp only [mem_multiDegFinset_iff, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun hN ↦ ⟨fun j ↦ ?_, hN⟩, And.right⟩
    have hj : α j ≤ ∑ i, α i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i)) (Finset.mem_univ j)
    rw [← multiDeg_def, hN] at hj; omega
  rw [hset, ← sum_multiDeg_eq_pow]
private lemma hasSum_multiDeg_fiberwise_local {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {d : ℕ} {f : (Fin d → ℕ) → E} {S : E} (hf : HasSum f S) :
    HasSum (fun M : ℕ ↦ ∑ β ∈ multiDegFinset d M, f β) S := by
  refine (hf.tsum_fiberwise multiDeg).congr_fun fun M ↦ ?_
  rw [show multiDeg ⁻¹' {M} = (multiDegFinset d M : Set (Fin d → ℕ)) by
    ext β; simp [mem_multiDegFinset_iff], Finset.tsum_subtype']
private def multinomialWeight {d : ℕ} (θ : Fin d → ℝ) (α : Fin d → ℕ) : ℝ :=
  (((multiDeg α).factorial : ℝ) / (multiFact α : ℝ)) * multiPow θ α
private lemma multinomialWeight_nonneg {d : ℕ} {θ : Fin d → ℝ} (hθ0 : ∀ j, 0 ≤ θ j)
    (α : Fin d → ℕ) : 0 ≤ multinomialWeight θ α :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (multiPow_nonneg hθ0 α)
private lemma sum_multinomialWeight_eq_one {d : ℕ} {θ : Fin d → ℝ} (hθ1 : ∑ j, θ j = 1)
    (N : ℕ) : ∑ α ∈ multiDegFinset d N, multinomialWeight θ α = 1 := by
  have h := sum_multiDegFinset_eq_pow θ N; rw [hθ1, one_pow] at h
  refine (Finset.sum_congr rfl fun α hα ↦ ?_).trans h
  simp only [multinomialWeight, mem_multiDegFinset_iff.mp hα]
private lemma sum_multinomialWeight_sq_le_one {d : ℕ} {θ : Fin d → ℝ} (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) (N : ℕ) :
    ∑ α ∈ multiDegFinset d N, multinomialWeight θ α ^ 2 ≤ 1 := by
  have h1 := sum_multinomialWeight_eq_one hθ1 N
  calc ∑ α ∈ multiDegFinset d N, multinomialWeight θ α ^ 2
      ≤ ∑ α ∈ multiDegFinset d N, multinomialWeight θ α * 1 := Finset.sum_le_sum fun α hα ↦ by
        have hle : multinomialWeight θ α ≤ 1 := by
          rw [← h1]; exact Finset.single_le_sum (fun β _ ↦ multinomialWeight_nonneg hθ0 β) hα
        rw [sq]; exact mul_le_mul_of_nonneg_left hle (multinomialWeight_nonneg hθ0 α)
    _ = 1 := by simpa using h1
private lemma multinomialContraction_layer_sq_le {d : ℕ} {θ : Fin d → ℝ} (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (N : ℕ) :
    ‖∑ α ∈ multiDegFinset d N, (multinomialWeight θ α : ℂ) * x α‖ ^ 2 ≤
      ∑ α ∈ multiDegFinset d N, ‖x α‖ ^ 2 := by
  have hnorm : ‖∑ α ∈ multiDegFinset d N, (multinomialWeight θ α : ℂ) * x α‖ ≤
      ∑ α ∈ multiDegFinset d N, multinomialWeight θ α * ‖x α‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun α _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (multinomialWeight_nonneg hθ0 α)])
  calc ‖∑ α ∈ multiDegFinset d N, (multinomialWeight θ α : ℂ) * x α‖ ^ 2
      ≤ (∑ α ∈ multiDegFinset d N, multinomialWeight θ α * ‖x α‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ α ∈ multiDegFinset d N, multinomialWeight θ α ^ 2) *
          (∑ α ∈ multiDegFinset d N, ‖x α‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * ∑ α ∈ multiDegFinset d N, ‖x α‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_multinomialWeight_sq_le_one hθ0 hθ1 N)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∑ α ∈ multiDegFinset d N, ‖x α‖ ^ 2 := one_mul _
private lemma multinomialContraction_sum_range_le {d : ℕ} {θ : Fin d → ℝ} (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (M : ℕ) :
    ∑ N ∈ Finset.range M,
      ‖∑ α ∈ multiDegFinset d N, (multinomialWeight θ α : ℂ) * x α‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint (multiDegFinset d) :=
    fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
      hij ((mem_multiDegFinset_iff.mp hi).symm.trans (mem_multiDegFinset_iff.mp hj))
  calc ∑ N ∈ Finset.range M, ‖∑ α ∈ multiDegFinset d N, (multinomialWeight θ α : ℂ) * x α‖ ^ 2
      ≤ ∑ N ∈ Finset.range M, ∑ α ∈ multiDegFinset d N, ‖x α‖ ^ 2 :=
        Finset.sum_le_sum fun N _ ↦ multinomialContraction_layer_sq_le hθ0 hθ1 x N
    _ = ∑ α ∈ (Finset.range M).biUnion (multiDegFinset d), ‖x α‖ ^ 2 :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' α : Fin d → ℕ, ‖x α‖ ^ 2 :=
        (summable_norm_sq_lp_multi x).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    _ = ‖x‖ ^ 2 := tsum_norm_sq_lp_multi x
private def multinomialContractionFun {d : ℕ} (θ : Fin d → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun N ↦ ∑ α ∈ multiDegFinset d N, (multinomialWeight θ α : ℂ) * x α, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
        (multinomialContraction_sum_range_le hθ0 hθ1 x))⟩
@[simp] private lemma multinomialContractionFun_apply {d : ℕ} (θ : Fin d → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (N : ℕ) :
    multinomialContractionFun θ hθ0 hθ1 x N =
      ∑ α ∈ multiDegFinset d N, (multinomialWeight θ α : ℂ) * x α := rfl
private def multinomialContraction {d : ℕ} (θ : Fin d → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := multinomialContractionFun θ hθ0 hθ1
      map_add' := fun x y ↦ by ext N; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext N
        simp only [multinomialContractionFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    1 (fun x ↦ by
      change ‖multinomialContractionFun θ hθ0 hθ1 x‖ ≤ 1 * ‖x‖; rw [one_mul]
      have hsum := summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
        (multinomialContraction_sum_range_le hθ0 hθ1 x)
      have hsq : ‖multinomialContractionFun θ hθ0 hθ1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← tsum_norm_sq_lp_nat]
        exact hsum.tsum_le_of_sum_range_le (multinomialContraction_sum_range_le hθ0 hθ1 x)
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs)
@[simp] private lemma multinomialContraction_apply {d : ℕ} (θ : Fin d → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (N : ℕ) :
    multinomialContraction θ hθ0 hθ1 x N =
      ∑ α ∈ multiDegFinset d N, (multinomialWeight θ α : ℂ) * x α := rfl
private lemma norm_multinomialContraction_le {d : ℕ} (θ : Fin d → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) : ‖multinomialContraction θ hθ0 hθ1‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
private lemma multinomialContraction_single {d : ℕ} (θ : Fin d → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) (α : Fin d → ℕ) :
    multinomialContraction θ hθ0 hθ1 (lp.single 2 α 1) =
      lp.single 2 (multiDeg α) (multinomialWeight θ α : ℂ) := by
  ext N; rw [multinomialContraction_apply, lp.single_apply]
  rcases eq_or_ne N (multiDeg α) with rfl | hN
  · rw [Pi.single_eq_same, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [lp.single_apply, Pi.single_eq_of_ne hβα]
    · intro hnot; exact absurd (mem_multiDegFinset_iff.mpr rfl) hnot
  · rw [Pi.single_eq_of_ne hN]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hβα : β ≠ α := fun h ↦ hN (h ▸ (mem_multiDegFinset_iff.mp hβ).symm)
    simp [lp.single_apply, Pi.single_eq_of_ne hβα]
private lemma multinomialContraction_adjoint_apply {d : ℕ} (θ : Fin d → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∑ j, θ j = 1) (y : lp (fun _ : ℕ ↦ ℂ) 2) (α : Fin d → ℕ) :
    (multinomialContraction θ hθ0 hθ1).adjoint y α =
      (multinomialWeight θ α : ℂ) * y (multiDeg α) := by
  have h1 : ⟪lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 α 1,
      (multinomialContraction θ hθ0 hθ1).adjoint y⟫_ℂ =
      (multinomialContraction θ hθ0 hθ1).adjoint y α := by
    rw [lp.inner_single_left]; simp [RCLike.inner_apply]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, multinomialContraction_single,
    lp.inner_single_left]
  simp [RCLike.inner_apply, mul_comm]
private def zeroCoordProjFun {d : ℕ} (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 := lp.single 2 0 (x 0)
@[simp] private lemma zeroCoordProjFun_apply {d : ℕ} (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)
    (α : Fin d → ℕ) : zeroCoordProjFun x α = if α = 0 then x 0 else 0 := by
  rw [zeroCoordProjFun, lp.single_apply, Pi.single_apply]
private def zeroCoordProjOp (d : ℕ) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := zeroCoordProjFun
      map_add' := fun x y ↦ by ext α; simp; split_ifs <;> simp
      map_smul' := fun c x ↦ by ext α; simp }
    1 (fun x ↦ by
      change ‖zeroCoordProjFun x‖ ≤ 1 * ‖x‖
      rw [zeroCoordProjFun, lp.norm_single two_pos, one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x 0)
@[simp] private lemma zeroCoordProjOp_apply (d : ℕ) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)
    (α : Fin d → ℕ) : zeroCoordProjOp d x α = if α = 0 then x 0 else 0 := zeroCoordProjFun_apply x α
private lemma entry_eq_factored {d : ℕ} {ρ : Fin d → ℝ} (hR : 0 < totalMass ρ)
    (α β : Fin d → ℕ) :
    let R := totalMass ρ
    let θ : Fin d → ℝ := fun j ↦ ρ j / R
    multivariateHankelEntry ρ α β = (multinomialWeight θ α : ℂ) *
      ((-1 : ℂ) ^ (multiDeg α + multiDeg β) *
        (Nat.choose (multiDeg α + multiDeg β) (multiDeg α) : ℂ) *
        ((R / 2 : ℝ) : ℂ) ^ (multiDeg α + multiDeg β) * (multinomialWeight θ β : ℂ)) := by
  intro R θ; set N := multiDeg α; set M := multiDeg β; have hR_ne : R ≠ 0 := hR.ne'
  have hρ_eq : ((1 / 2 : ℝ) • ρ) = (R / 2) • θ := by
    ext j; dsimp only [θ]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hR_ne]
  have hpow : multiPow ((1 / 2 : ℝ) • ρ) (α + β) =
      (R / 2) ^ (N + M) * (multiPow θ α * multiPow θ β) := by
    rw [hρ_eq, multiPow_smul, multiDeg_add, multiPow_add]
  have hchoose : ((N + M).choose N : ℝ) * (N.factorial : ℝ) * (M.factorial : ℝ) =
      ((N + M).factorial : ℝ) := by
    have hnat : (N + M).choose N * N.factorial * M.factorial = (N + M).factorial := by
      rw [mul_right_comm]
      simpa only [add_comm M N] using Nat.add_choose_mul_factorial_mul_factorial M N
    exact_mod_cast hnat
  rw [multivariateHankelEntry_def, hpow]; dsimp only [multinomialWeight, N, M]
  have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hfM : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hfα : (multiFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos α).ne'
  have hfβ : (multiFact β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos β).ne'
  have hreal : ((N + M).factorial : ℝ) / ((multiFact α : ℝ) * (multiFact β : ℝ)) *
      ((R / 2) ^ (N + M) * (multiPow θ α * multiPow θ β)) =
      ((N.factorial : ℝ) / (multiFact α : ℝ) * multiPow θ α) *
      ((N + M).choose N : ℝ) * (R / 2) ^ (N + M) *
      ((M.factorial : ℝ) / (multiFact β : ℝ) * multiPow θ β) := by rw [← hchoose]; field_simp
  rw [hreal]; push_cast; ring
private def toNormComplexLp {d : ℕ} (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  ⟨fun α ↦ (‖x α‖ : ℂ), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, norm_norm] using
      summable_norm_sq_lp_multi x)⟩
@[simp] private lemma toNormComplexLp_apply {d : ℕ} (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)
    (α : Fin d → ℕ) : toNormComplexLp x α = (‖x α‖ : ℂ) := rfl

/-- Absolute summability of every row of `multivariateHankelEntry ρ` against `x ∈ ℓ²(ℕ₀^d)`
for `ρ ∈ normSimplex d`. -/
theorem summable_multivariateHankel_row {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (α : Fin d → ℕ) :
    Summable fun β : Fin d → ℕ ↦ multivariateHankelEntry ρ α β * x β := by
  by_cases hR : 0 < totalMass ρ
  · set R := totalMass ρ
    let θ : Fin d → ℝ := fun j ↦ ρ j / R
    have hθ0 : ∀ j, 0 ≤ θ j := fun j ↦ div_nonneg (hρ.1 j).1 hR.le
    have hθ1 : ∑ j, θ j = 1 := by
      simp only [θ, ← Finset.sum_div, ← totalMass_def]; exact div_self hR.ne'
    have ht0 : 0 ≤ R / 2 := by positivity
    have ht1 : R / 2 ≤ 1 / 2 := by linarith [totalMass_le_one hρ]
    let u := multinomialContraction θ hθ0 hθ1 (toNormComplexLp x)
    have hu_sum := summable_weightedHankel_row ht0 ht1 u (multiDeg α)
    have hu_real : ∀ M : ℕ, u M =
        ((∑ β ∈ multiDegFinset d M, multinomialWeight θ β * ‖x β‖ : ℝ) : ℂ) := fun M ↦ by
      rw [multinomialContraction_apply]; simp [toNormComplexLp_apply]
    have hrow_r : Summable fun M : ℕ ↦
        ((multiDeg α + M).choose (multiDeg α) : ℝ) * (R / 2) ^ (multiDeg α + M) *
          ∑ β ∈ multiDegFinset d M, multinomialWeight θ β * ‖x β‖ := by
      refine hu_sum.norm.congr fun M ↦ ?_
      have hnn : 0 ≤ ∑ β ∈ multiDegFinset d M, multinomialWeight θ β * ‖x β‖ :=
        Finset.sum_nonneg fun β _ ↦ mul_nonneg (multinomialWeight_nonneg hθ0 β) (norm_nonneg _)
      rw [hu_real M, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht0, Complex.norm_real, Real.norm_of_nonneg hnn]
    set B : ℝ := multinomialWeight θ α * ∑' M : ℕ,
      ((multiDeg α + M).choose (multiDeg α) : ℝ) * (R / 2) ^ (multiDeg α + M) *
        ∑ β ∈ multiDegFinset d M, multinomialWeight θ β * ‖x β‖
    refine Summable.of_norm <| summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := B) fun F ↦ ?_
    let K : ℕ := F.sup multiDeg + 1
    have hsub : F ⊆ (Finset.range K).biUnion (multiDegFinset d) := fun β hβ ↦
      Finset.mem_biUnion.mpr ⟨multiDeg β,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hβ)), mem_multiDegFinset_iff.mpr rfl⟩
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint (multiDegFinset d) :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
        hij ((mem_multiDegFinset_iff.mp hi).symm.trans (mem_multiDegFinset_iff.mp hj))
    have hnorm_term : ∀ β : Fin d → ℕ, ‖multivariateHankelEntry ρ α β * x β‖ =
        multinomialWeight θ α * (((multiDeg α + multiDeg β).choose (multiDeg α) : ℝ) *
          (R / 2) ^ (multiDeg α + multiDeg β) * (multinomialWeight θ β * ‖x β‖)) := fun β ↦ by
      have hent : multivariateHankelEntry ρ α β = (multinomialWeight θ α : ℂ) *
          ((-1 : ℂ) ^ (multiDeg α + multiDeg β) *
            (Nat.choose (multiDeg α + multiDeg β) (multiDeg α) : ℂ) *
            ((R / 2 : ℝ) : ℂ) ^ (multiDeg α + multiDeg β) *
            (multinomialWeight θ β : ℂ)) := entry_eq_factored hR α β
      rw [norm_mul, hent, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (multinomialWeight_nonneg hθ0 α), Complex.norm_real,
        Real.norm_of_nonneg ht0, Complex.norm_real,
        Real.norm_of_nonneg (multinomialWeight_nonneg hθ0 β)]; ring
    calc ∑ β ∈ F, ‖multivariateHankelEntry ρ α β * x β‖
        ≤ ∑ β ∈ (Finset.range K).biUnion (multiDegFinset d),
            ‖multivariateHankelEntry ρ α β * x β‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = multinomialWeight θ α * ∑ M ∈ Finset.range K,
            ((multiDeg α + M).choose (multiDeg α) : ℝ) * (R / 2) ^ (multiDeg α + M) *
              ∑ β ∈ multiDegFinset d M, multinomialWeight θ β * ‖x β‖ := by
          rw [Finset.sum_biUnion hdisj, Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
          rw [hnorm_term β, mem_multiDegFinset_iff.mp hβ]
      _ ≤ B := mul_le_mul_of_nonneg_left
          (hrow_r.sum_le_tsum (Finset.range K) fun M _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
              (Finset.sum_nonneg fun β _ ↦
                mul_nonneg (multinomialWeight_nonneg hθ0 β) (norm_nonneg _)))
          (multinomialWeight_nonneg hθ0 α)
  · have hρ0 : ρ = 0 := (totalMass_eq_zero_iff hρ).mp
      (le_antisymm (not_lt.mp hR) (totalMass_nonneg hρ))
    subst hρ0; refine summable_of_ne_finset_zero (s := {0}) fun β hβ ↦ ?_
    simp [multivariateHankelEntry_zero, show β ≠ 0 by simpa using hβ]

/-- **Multivariate weighted Hankel operator $\mathcal{H}_{\boldsymbol{\rho}}$** on
$\ell^2(\mathbb{N}_0^d)$ for $\boldsymbol{\rho} \in B_d$, constructed via the multinomial
contraction factorization $V^* \widetilde{H}_{R_{\boldsymbol{\rho}}/2} V$ when
$R_{\boldsymbol{\rho}} > 0$ and coordinate-$0$ projection when $\boldsymbol{\rho} = \boldsymbol{0}$.
-/
def multivariateHankelOp {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  if hR : 0 < totalMass ρ then
    let V := multinomialContraction (fun j ↦ ρ j / totalMass ρ)
      (fun j ↦ div_nonneg (hρ.1 j).1 hR.le)
      (by simp only [← Finset.sum_div, ← totalMass_def]; exact div_self hR.ne')
    V.adjoint.comp ((signedHankelOp (totalMass ρ / 2) (by positivity)
      (by linarith [totalMass_le_one hρ])).comp V)
  else zeroCoordProjOp d

/-- Coordinatewise action of `multivariateHankelOp`:
$(\mathcal{H}_{\boldsymbol{\rho}} x)_\alpha =
\sum_{\beta \in \mathbb{N}_0^d} (\mathcal{H}_{\boldsymbol{\rho}})_{\alpha, \beta} x_\beta$. -/
@[simp, grind =]
theorem multivariateHankelOp_apply {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (α : Fin d → ℕ) :
    multivariateHankelOp ρ hρ x α =
      ∑' β : Fin d → ℕ, multivariateHankelEntry ρ α β * x β := by
  have hfib := hasSum_multiDeg_fiberwise_local (summable_multivariateHankel_row hρ x α).hasSum
  by_cases hR : 0 < totalMass ρ
  · have hop : multivariateHankelOp ρ hρ =
        (let V := multinomialContraction (fun j ↦ ρ j / totalMass ρ)
          (fun j ↦ div_nonneg (hρ.1 j).1 hR.le)
          (by simp only [← Finset.sum_div, ← totalMass_def]; exact div_self hR.ne')
        V.adjoint.comp ((signedHankelOp (totalMass ρ / 2) (by positivity)
          (by linarith [totalMass_le_one hρ])).comp V)) := by
      rw [multivariateHankelOp, dite_eq_left hR]
    set R := totalMass ρ; let θ : Fin d → ℝ := fun j ↦ ρ j / R
    have hθ0 : ∀ j, 0 ≤ θ j := fun j ↦ div_nonneg (hρ.1 j).1 hR.le
    have hθ1 : ∑ j, θ j = 1 := by
      simp only [θ, ← Finset.sum_div, ← totalMass_def]; exact div_self hR.ne'
    have ht0 : 0 ≤ R / 2 := by positivity
    have ht1 : R / 2 ≤ 1 / 2 := by linarith [totalMass_le_one hρ]
    rw [hop]; change (multinomialContraction θ hθ0 hθ1).adjoint
      (signedHankelOp (R / 2) ht0 ht1 (multinomialContraction θ hθ0 hθ1 x)) α = _
    rw [multinomialContraction_adjoint_apply, signedHankelOp_apply, ← tsum_mul_left]
    refine (hfib.unique ?_).symm
    refine ((summable_signedHankel_row ht0 ht1
      (multinomialContraction θ hθ0 hθ1 x) (multiDeg α)).mul_left
      (multinomialWeight θ α : ℂ)).hasSum.congr_fun fun M ↦ ?_
    rw [multinomialContraction_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hent : multivariateHankelEntry ρ α β = (multinomialWeight θ α : ℂ) *
        ((-1 : ℂ) ^ (multiDeg α + multiDeg β) *
          (Nat.choose (multiDeg α + multiDeg β) (multiDeg α) : ℂ) *
          ((R / 2 : ℝ) : ℂ) ^ (multiDeg α + multiDeg β) *
          (multinomialWeight θ β : ℂ)) := entry_eq_factored hR α β
    rw [hent, mem_multiDegFinset_iff.mp hβ]; ring
  · have hop : multivariateHankelOp ρ hρ = zeroCoordProjOp d := by
      rw [multivariateHankelOp, dite_eq_right hR]
    rw [hop]; have hρ0 : ρ = 0 := (totalMass_eq_zero_iff hρ).mp
      (le_antisymm (not_lt.mp hR) (totalMass_nonneg hρ))
    subst hρ0; rw [zeroCoordProjOp_apply, tsum_eq_single 0 fun β hβ ↦ by
      simp [multivariateHankelEntry_zero, hβ]]
    by_cases hα : α = 0 <;> simp [multivariateHankelEntry_zero, hα]

/-- Sequence-level unfolding of `multivariateHankelOp`. -/
theorem multivariateHankelOp_def {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) :
    ⇑(multivariateHankelOp ρ hρ x) =
      fun α : Fin d → ℕ ↦ ∑' β : Fin d → ℕ, multivariateHankelEntry ρ α β * x β :=
  funext (multivariateHankelOp_apply ρ hρ x)

/-- Matrix entries of `multivariateHankelOp` on the standard orthonormal basis of
$\ell^2(\mathbb{N}_0^d)$. -/
theorem multivariateHankelOp_matrix_entry {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (α β : Fin d → ℕ) :
    multivariateHankelOp ρ hρ (lp.single 2 β (1 : ℂ)) α = multivariateHankelEntry ρ α β := by
  rw [multivariateHankelOp_apply, tsum_eq_single β fun γ hγ ↦ by
    rw [lp.single_apply, Pi.single_eq_of_ne hγ, mul_zero]]
  rw [lp.single_apply, Pi.single_eq_same, mul_one]

/-- Inner-product matrix entry formula for `multivariateHankelOp`. -/
theorem inner_single_multivariateHankelOp_single {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (α β : Fin d → ℕ) :
    ⟪lp.single 2 α (1 : ℂ), multivariateHankelOp ρ hρ (lp.single 2 β (1 : ℂ))⟫_ℂ =
      multivariateHankelEntry ρ α β := by
  rw [lp.inner_single_left, multivariateHankelOp_matrix_entry]; simp [RCLike.inner_apply]

/-- For every $\boldsymbol{\rho} \in B_d$, $\mathcal{H}_{\boldsymbol{\rho}}$ is self-adjoint on
$\ell^2(\mathbb{N}_0^d)$. -/
theorem isSelfAdjoint_multivariateHankelOp {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    IsSelfAdjoint (multivariateHankelOp ρ hρ) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine clm_lp_multi_ext_single fun α β ↦ ?_
  rw [clm_lp_multi_adjoint_single, multivariateHankelOp_matrix_entry,
    multivariateHankelOp_matrix_entry, conj_multivariateHankelEntry, multivariateHankelEntry_symm]

/-- At $\boldsymbol{\rho} = \boldsymbol{0}$, $\mathcal{H}_{\boldsymbol{0}}$ is the rank-one
projection onto coordinate `0` and satisfies $\|\mathcal{H}_{\boldsymbol{0}}\| = 1$. -/
@[simp]
theorem norm_multivariateHankelOp_zero (d : ℕ) :
    ‖multivariateHankelOp (0 : Fin d → ℝ) (zero_mem_normSimplex d)‖ = 1 := by
  set H₀ := multivariateHankelOp (0 : Fin d → ℝ) (zero_mem_normSimplex d)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound H₀ zero_le_one fun x ↦ ?_
    have hx : H₀ x = lp.single 2 0 (x 0) := by
      ext α; rw [multivariateHankelOp_apply, lp.single_apply, Pi.single_apply,
        tsum_eq_single 0 fun β hβ ↦ by simp [multivariateHankelEntry_zero, hβ]]
      by_cases hα : α = 0 <;> simp [multivariateHankelEntry_zero, hα]
    rw [hx, lp.norm_single two_pos, one_mul]; exact lp.norm_apply_le_norm (by norm_num) x 0
  · let e₀ : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 := lp.single 2 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single two_pos]
    have hHe₀ : H₀ e₀ = e₀ := by
      ext α; rw [multivariateHankelOp_matrix_entry]
      simp [e₀, lp.single_apply, Pi.single_apply, multivariateHankelEntry_zero]
    have hle := H₀.le_opNorm e₀; rwa [hHe₀, he₀, mul_one] at hle

/-- **Contraction bound for the multivariate weighted Hankel operator**:
for every $\boldsymbol{\rho} \in B_d$,
$\|\mathcal{H}_{\boldsymbol{\rho}}\| \le \frac{2}{1 + \sqrt{1 - R_{\boldsymbol{\rho}}^2}}$. -/
theorem norm_multivariateHankelOp_le {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    ‖multivariateHankelOp ρ hρ‖ ≤ 2 / (1 + √(1 - totalMass ρ ^ 2)) := by
  unfold multivariateHankelOp; split_ifs with hR
  · set R := totalMass ρ
    let V := multinomialContraction (fun j ↦ ρ j / R)
      (fun j ↦ div_nonneg (hρ.1 j).1 hR.le)
      (by simp only [← Finset.sum_div, ← totalMass_def]; exact div_self hR.ne')
    have ht0 : 0 ≤ R / 2 := by positivity
    have ht1 : R / 2 ≤ 1 / 2 := by linarith [totalMass_le_one hρ]
    set S := signedHankelOp (R / 2) ht0 ht1
    have hV : ‖V‖ ≤ 1 := norm_multinomialContraction_le _ _ _
    have hVadj : ‖V.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hV
    calc ‖V.adjoint.comp (S.comp V)‖
        ≤ ‖V.adjoint‖ * ‖S.comp V‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖S‖ * ‖V‖) := mul_le_mul hVadj (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖S‖ * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hV (norm_nonneg S)) zero_le_one
      _ = ‖S‖ := by ring
      _ = 2 / (1 + √(1 - R ^ 2)) := by
          rw [norm_signedHankelOp (R / 2) ht0 ht1]; congr 3; ring
  · have hρ0 : ρ = 0 := (totalMass_eq_zero_iff hρ).mp
      (le_antisymm (not_lt.mp hR) (totalMass_nonneg hρ))
    subst hρ0; rw [totalMass_zero, show (2 : ℝ) / (1 + √(1 - 0 ^ 2)) = 1 by norm_num]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Reformulation of `norm_multivariateHankelOp_le` in terms of `hankelNormProfile (totalMass ρ)`.
-/
theorem norm_multivariateHankelOp_le_hankelNormProfile {d : ℕ} (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) :
    ‖multivariateHankelOp ρ hρ‖ ≤ hankelNormProfile (totalMass ρ) := by
  rw [hankelNormProfile_def]; exact norm_multivariateHankelOp_le ρ hρ

/-! ### 3. Uniform Critical Asymptotic and Operator Norm Limit -/

/-- Nonemptiness instance on the subtype `normSimplex d` for `⨆` bounds. -/
instance instNonemptyNormSimplex (d : ℕ) : Nonempty (normSimplex d) :=
  (normSimplex_nonempty d).to_subtype

private lemma holderConjugate_two_local :
    ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
  rw [Real.holderConjugate_iff]; norm_num
private lemma opNorm_le_of_entry_sq_sum {d : ℕ}
    (T : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)
    {b : (Fin d → ℕ) → (Fin d → ℕ) → ℝ} (hb0 : ∀ α β, 0 ≤ b α β)
    (hent : ∀ α β, ‖T (lp.single 2 β 1) α‖ ≤ b α β)
    (hrow : ∀ α, Summable fun β ↦ b α β ^ 2) {K : ℝ} (hK : 0 ≤ K)
    (hcol : ∀ F : Finset (Fin d → ℕ), ∑ α ∈ F, (∑' β, b α β ^ 2) ≤ K ^ 2) : ‖T‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound T hK fun x ↦ ?_
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  refine lp.norm_le_of_forall_sum_le h2 (mul_nonneg hK (norm_nonneg x)) fun F ↦ ?_
  rw [show (K * ‖x‖) ^ (2 : ℝ≥0∞).toReal = K ^ 2 * ‖x‖ ^ 2 by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]]
  have hcoord : ∀ α : Fin d → ℕ, ‖(T x) α‖ ^ 2 ≤ (∑' β, b α β ^ 2) * ‖x‖ ^ 2 := fun α ↦ by
    have hx : HasSum (fun β : Fin d → ℕ ↦
        x β • lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 β 1) x := by
      simpa only [← single_eq_smul_one_multi] using lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x
    let φ : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] ℂ :=
      (innerSL ℂ (lp.single (E := fun _ : (Fin d → ℕ) ↦ ℂ) 2 α 1)).comp T
    have hφ : ∀ y, φ y = (T y) α := fun y ↦ by
      change ⟪lp.single 2 α 1, T y⟫_ℂ = (T y) α
      rw [lp.inner_single_left]; simp [RCLike.inner_apply]
    have hsum_α : HasSum (fun β : Fin d → ℕ ↦ x β * (T (lp.single 2 β 1) α)) ((T x) α) := by
      rw [← hφ x]
      exact (hx.mapL φ).congr_fun fun β ↦
        ((φ.map_smul _ _).trans (by rw [hφ, smul_eq_mul])).symm
    let w : lp (fun _ : (Fin d → ℕ) ↦ ℝ) 2 := ⟨b α, memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (hb0 α _)] using hrow α)⟩
    have hw_sq : ‖w‖ ^ 2 = ∑' β, b α β ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, w, Real.norm_of_nonneg (hb0 α _)] using
        lp.norm_rpow_eq_tsum h2 w
    have hcs := lp.tsum_mul_le_mul_norm holderConjugate_two_local (lp.toNorm x) w
    have hwb' : Summable fun β ↦ ‖x β‖ * b α β := hcs.1.congr fun β ↦ by
      simp [w, Real.norm_of_nonneg (hb0 α β)]
    have hle1 : ‖(T x) α‖ ≤ ‖x‖ * ‖w‖ := by
      rw [← hsum_α.tsum_eq]
      calc ‖∑' β, x β * (T (lp.single 2 β 1) α)‖
          ≤ ∑' β, ‖x β * (T (lp.single 2 β 1) α)‖ := norm_tsum_le_tsum_norm hsum_α.summable.norm
        _ ≤ ∑' β, ‖x β‖ * b α β := hsum_α.summable.norm.tsum_le_tsum
            (fun β ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hent α β) (norm_nonneg _))
            hwb'
        _ = ∑' β, ‖(lp.toNorm x) β‖ * ‖w β‖ :=
            tsum_congr fun β ↦ by simp [w, Real.norm_of_nonneg (hb0 α β)]
        _ ≤ ‖lp.toNorm x‖ * ‖w‖ := hcs.2
        _ = ‖x‖ * ‖w‖ := by rw [lp.norm_toNorm]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2; rwa [mul_pow, hw_sq, mul_comm] at hsq
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    calc ∑ α ∈ F, ‖(T x) α‖ ^ 2 ≤ ∑ α ∈ F, (∑' β, b α β ^ 2) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun α _ ↦ hcoord α
      _ = (∑ α ∈ F, ∑' β, b α β ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ K ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (hcol F) (sq_nonneg _)
private lemma iteratedDeriv_inv_sub_one_local (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    iteratedDeriv m (fun w : ℂ ↦ (w - 1)⁻¹) z =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) / (z - 1) ^ (m + 1) := by
  induction m generalizing z with
  | zero => simp [div_eq_inv_mul]
  | succ m ih =>
    rw [iteratedDeriv_succ]; have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hd : HasDerivAt (fun y : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((y - 1) ^ (m + 1))⁻¹)
        ((-1 : ℂ) ^ m * (m.factorial : ℂ) *
          (-(((m + 1 : ℕ) : ℂ) * (z - 1) ^ (m + 1 - 1) * 1) / ((z - 1) ^ (m + 1)) ^ 2)) z :=
      ((((hasDerivAt_id z).sub_const (1 : ℂ)).pow (m + 1)).inv
        (pow_ne_zero _ hsub)).const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))
    have heq : iteratedDeriv m (fun w : ℂ ↦ (w - 1)⁻¹) =ᶠ[𝓝 z]
        fun y : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((y - 1) ^ (m + 1))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw; simp [ih hw, div_eq_mul_inv]
    rw [heq.deriv_eq, hd.deriv, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast; field_simp [hsub]; ring
private lemma criticalRemainder_matrix_entry {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (ρ : Fin d → ℝ)
    (hρ : ρ ∈ normSimplex d) (α β : Fin d → ℕ) :
    (((2 * δ : ℝ) • criticalGramOp δ hδ ρ hρ - multivariateHankelOp ρ hρ)
        (lp.single 2 β (1 : ℂ))) α =
      ((2 * δ * δ ^ (multiDeg α + multiDeg β) * multiPow ρ (α + β) /
          ((multiFact α : ℝ) * (multiFact β : ℝ)) : ℝ) : ℂ) *
        iteratedDeriv (multiDeg α + multiDeg β) riemannZeta₀ (1 + 2 * (δ : ℂ)) := by
  set m := multiDeg α + multiDeg β; set c : ℂ := 1 + 2 * (δ : ℂ)
  have hc_ne : c ≠ 1 := fun h ↦ by
    have hre : (c - 1).re = 0 := by rw [h, sub_self, zero_re]
    simp [c] at hre; linarith
  have heq_z : riemannZeta =ᶠ[𝓝 c] ((fun z : ℂ ↦ (z - 1)⁻¹) + riemannZeta₀) := by
    filter_upwards [isOpen_ne.mem_nhds hc_ne] with z hz; exact riemannZeta_eq_inv_sub_add hz
  have hf_cont : ContDiffAt ℂ m (fun z : ℂ ↦ (z - 1)⁻¹) c :=
    (DifferentiableOn.analyticAt (fun z (hz : z ∈ {w : ℂ | w ≠ 1}) ↦
      (((differentiableAt_id (𝕜 := ℂ)).sub_const (1 : ℂ)).inv
        (sub_ne_zero.mpr hz)).differentiableWithinAt)
      (isOpen_ne.mem_nhds hc_ne)).contDiffAt.of_le le_top
  have hzeta : iteratedDeriv m riemannZeta c =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) / (2 * (δ : ℂ)) ^ (m + 1) +
        iteratedDeriv m riemannZeta₀ c := by
    rw [heq_z.iteratedDeriv_eq, iteratedDeriv_add hf_cont
        (differentiable_riemannZeta₀.analyticAt c |>.contDiffAt.of_le le_top),
      iteratedDeriv_inv_sub_one_local m hc_ne, show c - 1 = 2 * (δ : ℂ) by simp [c]]
  change ((2 * δ : ℝ) • (criticalGramOp δ hδ ρ hρ (lp.single 2 β 1)) α) -
    multivariateHankelOp ρ hρ (lp.single 2 β 1) α = _
  rw [Complex.real_smul, criticalGramOp_matrix_entry, multivariateHankelOp_matrix_entry,
    multivariateHankelEntry_def, multiPow_smul, multiDeg_add]
  change ((2 * δ : ℝ) : ℂ) *
      (((δ ^ m * multiPow ρ (α + β) / ((multiFact α : ℝ) * (multiFact β : ℝ)) : ℝ) : ℂ) *
        iteratedDeriv m riemannZeta c) -
      (-1 : ℂ) ^ m * ((((m.factorial : ℝ) / ((multiFact α : ℝ) * (multiFact β : ℝ)) *
        ((1 / 2) ^ m * multiPow ρ (α + β)) : ℝ) : ℂ)) =
    ((2 * δ * δ ^ m * multiPow ρ (α + β) / ((multiFact α : ℝ) * (multiFact β : ℝ)) : ℝ) : ℂ) *
      iteratedDeriv m riemannZeta₀ c
  rw [hzeta, mul_add, mul_add]
  have hpole : ((2 * δ : ℝ) : ℂ) *
      (((δ ^ m * multiPow ρ (α + β) / ((multiFact α : ℝ) * (multiFact β : ℝ)) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ m * (m.factorial : ℂ) / (2 * (δ : ℂ)) ^ (m + 1))) =
      (-1 : ℂ) ^ m * ((((m.factorial : ℝ) / ((multiFact α : ℝ) * (multiFact β : ℝ)) *
        ((1 / 2) ^ m * multiPow ρ (α + β)) : ℝ) : ℂ)) := by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hfa : (multiFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos α).ne'
    have hfb : (multiFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos β).ne'
    push_cast; rw [pow_succ, mul_pow, div_pow, one_pow]; field_simp [hδc, hfa, hfb]
  rw [hpole]; push_cast; ring
private lemma exists_zetaZero_sphere_bound (η : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ η →
      ∀ z ∈ Metric.sphere (1 + 2 * (δ : ℂ)) (3 * η), ‖riemannZeta₀ z‖ ≤ M := by
  let K : Set ℂ := (fun p : ℝ × ℂ ↦ 1 + 2 * (p.1 : ℂ) + p.2) ''
    (Set.Icc 0 η ×ˢ Metric.sphere (0 : ℂ) (3 * η))
  have hK_comp : IsCompact K := (isCompact_Icc.prod (isCompact_sphere 0 (3 * η))).image
    (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := hK_comp.bddAbove_image
    differentiable_riemannZeta₀.continuous.norm.continuousOn
  refine ⟨max M₀ 1, by positivity, fun {δ} hδ0 hδη z hz ↦ ?_⟩
  have hzK : z ∈ K := ⟨(δ, z - (1 + 2 * (δ : ℂ))),
    ⟨⟨hδ0, hδη⟩, by simpa [mem_sphere_iff_norm] using hz⟩, by ring⟩
  exact (hM₀ ⟨z, hzK, rfl⟩).trans (le_max_left M₀ 1)
private lemma sum_deg_multinomial_sq_le {d : ℕ} {x : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j) (N : ℕ) :
    ∑ α ∈ multiDegFinset d N, (((N.factorial : ℝ) / (multiFact α : ℝ)) * multiPow x α) ^ 2 ≤
      (∑ j, x j) ^ (2 * N) := by
  let f : (Fin d → ℕ) → ℝ := fun α ↦ ((N.factorial : ℝ) / (multiFact α : ℝ)) * multiPow x α
  have hf0 : ∀ α, 0 ≤ f α := fun α ↦ mul_nonneg (by positivity) (multiPow_nonneg hx α)
  have h1 : ∑ α ∈ multiDegFinset d N, f α ^ 2 ≤ (∑ α ∈ multiDegFinset d N, f α) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun α hα ↦ ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun β _ ↦ hf0 β) hα) (hf0 α)
  exact h1.trans_eq (by rw [sum_multiDegFinset_eq_pow, pow_mul'])

/-- **Uniform critical operator-norm approximation**: for every $\eta > 0$, there exists
$C_\eta > 0$ such that for all $0 < \delta \le \eta$ and all $\boldsymbol{\rho} \in B_d$,
$\|2\delta A_{\delta, \boldsymbol{\rho}} - \mathcal{H}_{\boldsymbol{\rho}}\| \le C_\eta \delta$,
and consequently for any distinct primes $p_1, \dots, p_d$,
$|2\delta \|C_{\varphi_{\delta, \boldsymbol{\rho}}}\|^2 - \|\mathcal{H}_{\boldsymbol{\rho}}\|| \le
C_\eta \delta$. -/
theorem exists_uniform_criticalGramOp_approx (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C_η : ℝ, 0 < C_η ∧ ∀ (δ : ℝ) (hδ0 : 0 < δ), δ ≤ η →
      (∀ (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d),
        ‖(2 * δ : ℝ) • criticalGramOp δ hδ0 ρ hρ - multivariateHankelOp ρ hρ‖ ≤ C_η * δ) ∧
      (∀ (p : Fin d → ℕ) (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p)
          (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d),
        |2 * δ * ‖criticalCompositionOp p hp hp_inj δ hδ0 ρ hρ‖ ^ 2 -
          ‖multivariateHankelOp ρ hρ‖| ≤ C_η * δ) := by
  obtain ⟨M_η, hM_pos, hM_sphere⟩ := exists_zetaZero_sphere_bound η
  refine ⟨18 * M_η / 5, by positivity, fun δ hδ0 hδη ↦ ?_⟩
  have hmain : ∀ (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d),
      ‖(2 * δ : ℝ) • criticalGramOp δ hδ0 ρ hρ - multivariateHankelOp ρ hρ‖ ≤
        (18 * M_η / 5) * δ := fun ρ hρ ↦ by
    let x : Fin d → ℝ := (δ / (3 * η)) • ρ
    have hx0 : ∀ j, 0 ≤ x j := fun j ↦ mul_nonneg (by positivity) (hρ.1 j).1
    have hs_le : ∑ j, x j ≤ 1 / 3 := by
      simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← totalMass_def]
      have hR1 : totalMass ρ ≤ 1 := totalMass_le_one hρ
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have hs0 : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx0 j
    let u : (Fin d → ℕ) → ℝ := fun α ↦
      (((multiDeg α).factorial : ℝ) / (multiFact α : ℝ)) * multiPow x α
    have hu0 : ∀ α, 0 ≤ u α := fun α ↦ mul_nonneg (by positivity) (multiPow_nonneg hx0 α)
    let b : (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun α β ↦
      (2 * δ * M_η) * (((multiDeg α + multiDeg β).choose (multiDeg α) : ℝ) * u α * u β)
    have hb0 : ∀ α β, 0 ≤ b α β := fun α β ↦
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hu0 α)) (hu0 β))
    have hent : ∀ α β, ‖(((2 * δ : ℝ) • criticalGramOp δ hδ0 ρ hρ - multivariateHankelOp ρ hρ)
        (lp.single 2 β 1)) α‖ ≤ b α β := fun α β ↦ by
      rw [criticalRemainder_matrix_entry, norm_mul, Complex.norm_real]
      have hcauchy : ‖iteratedDeriv (multiDeg α + multiDeg β) riemannZeta₀ (1 + 2 * (δ : ℂ))‖ ≤
          ((multiDeg α + multiDeg β).factorial : ℝ) * M_η / (3 * η) ^ (multiDeg α + multiDeg β) :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (by positivity)
          differentiable_riemannZeta₀.diffContOnCl (hM_sphere hδ0.le hδη)
      have hterm_nn : 0 ≤ 2 * δ * δ ^ (multiDeg α + multiDeg β) * multiPow ρ (α + β) /
          ((multiFact α : ℝ) * (multiFact β : ℝ)) :=
        div_nonneg (mul_nonneg (by positivity) (multiPow_nonneg (fun j ↦ (hρ.1 j).1) _))
          (by positivity)
      rw [Real.norm_of_nonneg hterm_nn]
      refine (mul_le_mul_of_nonneg_left hcauchy hterm_nn).trans_eq ?_
      have hchoose : ((multiDeg α + multiDeg β).choose (multiDeg α) : ℝ) *
          ((multiDeg α).factorial : ℝ) * ((multiDeg β).factorial : ℝ) =
            ((multiDeg α + multiDeg β).factorial : ℝ) := by
        exact_mod_cast (by
          rw [mul_right_comm]
          simpa only [add_comm (multiDeg β) (multiDeg α)] using
            Nat.add_choose_mul_factorial_mul_factorial (multiDeg β) (multiDeg α) :
          (multiDeg α + multiDeg β).choose (multiDeg α) *
            (multiDeg α).factorial * (multiDeg β).factorial = (multiDeg α + multiDeg β).factorial)
      have hx_pow : multiPow x (α + β) =
          (δ / (3 * η)) ^ (multiDeg α + multiDeg β) * multiPow ρ (α + β) := by
        rw [multiPow_smul, multiDeg_add]
      have hx_ab : u α * u β = (((multiDeg α).factorial : ℝ) * ((multiDeg β).factorial : ℝ)) /
          ((multiFact α : ℝ) * (multiFact β : ℝ)) * multiPow x (α + β) := by
        dsimp only [u]; rw [multiPow_add]; ring
      dsimp only [b]; rw [mul_assoc _ (u α) (u β), hx_ab, hx_pow, div_pow, ← hchoose]
      have h3η : (3 * η) ^ (multiDeg α + multiDeg β) ≠ 0 := by positivity
      have hfa : (multiFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos α).ne'
      have hfb : (multiFact β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos β).ne'
      field_simp [h3η, hfa, hfb]
    have hgeom : HasSum (fun M : ℕ ↦ ((4 / 9 : ℝ)) ^ M) (9 / 5) := by
      convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num) using 1
      norm_num
    have h4s : 4 * (∑ j, x j) ^ 2 ≤ 4 / 9 := by nlinarith
    have hlayer_u : ∀ M : ℕ, ∑ β ∈ multiDegFinset d M, u β ^ 2 * 4 ^ M ≤ (4 / 9 : ℝ) ^ M :=
      fun M ↦ by
        rw [← Finset.sum_mul]
        have hu_eq : ∑ β ∈ multiDegFinset d M, u β ^ 2 = ∑ β ∈ multiDegFinset d M,
            (((M.factorial : ℝ) / (multiFact β : ℝ)) * multiPow x β) ^ 2 :=
          Finset.sum_congr rfl fun β hβ ↦ by dsimp only [u]; rw [mem_multiDegFinset_iff.mp hβ]
        rw [hu_eq]
        calc (∑ β ∈ multiDegFinset d M,
              (((M.factorial : ℝ) / (multiFact β : ℝ)) * multiPow x β) ^ 2) * 4 ^ M
            ≤ (∑ j, x j) ^ (2 * M) * 4 ^ M :=
              mul_le_mul_of_nonneg_right (sum_deg_multinomial_sq_le hx0 M) (by positivity)
          _ = (4 * (∑ j, x j) ^ 2) ^ M := by rw [pow_mul, mul_pow, mul_comm]
          _ ≤ (4 / 9 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) h4s M
    have hfin_u : ∀ F : Finset (Fin d → ℕ), ∑ β ∈ F, u β ^ 2 * 4 ^ multiDeg β ≤ 9 / 5 := fun F ↦ by
      let K : ℕ := F.sup multiDeg + 1
      have hsub : F ⊆ (Finset.range K).biUnion (multiDegFinset d) := fun β hβ ↦
        Finset.mem_biUnion.mpr ⟨multiDeg β,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hβ)),
          mem_multiDegFinset_iff.mpr rfl⟩
      have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint (multiDegFinset d) :=
        fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
          hij ((mem_multiDegFinset_iff.mp hi).symm.trans (mem_multiDegFinset_iff.mp hj))
      calc ∑ β ∈ F, u β ^ 2 * 4 ^ multiDeg β
          ≤ ∑ β ∈ (Finset.range K).biUnion (multiDegFinset d), u β ^ 2 * 4 ^ multiDeg β :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = ∑ M ∈ Finset.range K, ∑ β ∈ multiDegFinset d M, u β ^ 2 * 4 ^ M := by
            rw [Finset.sum_biUnion hdisj]
            exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun β hβ ↦ by
              rw [mem_multiDegFinset_iff.mp hβ]
        _ ≤ ∑ M ∈ Finset.range K, (4 / 9 : ℝ) ^ M := Finset.sum_le_sum fun M _ ↦ hlayer_u M
        _ ≤ 9 / 5 := (hgeom.summable.sum_le_tsum (Finset.range K)
            fun _ _ ↦ by positivity).trans_eq hgeom.tsum_eq
    have hchoose_sq : ∀ N M : ℕ, ((N + M).choose N : ℝ) ^ 2 ≤ 4 ^ N * 4 ^ M := fun N M ↦ by
      have hle : ((N + M).choose N : ℝ) ≤ (2 : ℝ) ^ (N + M) := by
        exact_mod_cast Nat.choose_le_two_pow (N + M) N
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2).trans_eq
        (by rw [← pow_mul, mul_comm _ 2, pow_mul, ← pow_add]; norm_num)
    have hb_fin : ∀ (α : Fin d → ℕ) (F : Finset (Fin d → ℕ)),
        ∑ β ∈ F, b α β ^ 2 ≤ (2 * δ * M_η) ^ 2 * (u α ^ 2 * 4 ^ multiDeg α) * (9 / 5) :=
      fun α F ↦ by
        calc ∑ β ∈ F, b α β ^ 2
            ≤ ∑ β ∈ F, (2 * δ * M_η) ^ 2 * (u α ^ 2 * 4 ^ multiDeg α) *
                (u β ^ 2 * 4 ^ multiDeg β) := Finset.sum_le_sum fun β _ ↦ by
              dsimp only [b]; have hc := hchoose_sq (multiDeg α) (multiDeg β)
              calc ((2 * δ * M_η) * (((multiDeg α + multiDeg β).choose (multiDeg α) : ℝ) *
                    u α * u β)) ^ 2
                  = (2 * δ * M_η) ^ 2 * u α ^ 2 * u β ^ 2 *
                      ((multiDeg α + multiDeg β).choose (multiDeg α) : ℝ) ^ 2 := by ring
                _ ≤ (2 * δ * M_η) ^ 2 * u α ^ 2 * u β ^ 2 *
                      (4 ^ multiDeg α * 4 ^ multiDeg β) := by gcongr
                _ = (2 * δ * M_η) ^ 2 * (u α ^ 2 * 4 ^ multiDeg α) *
                      (u β ^ 2 * 4 ^ multiDeg β) := by ring
          _ = (2 * δ * M_η) ^ 2 * (u α ^ 2 * 4 ^ multiDeg α) *
                ∑ β ∈ F, u β ^ 2 * 4 ^ multiDeg β := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * δ * M_η) ^ 2 * (u α ^ 2 * 4 ^ multiDeg α) * (9 / 5) :=
              mul_le_mul_of_nonneg_left (hfin_u F) (by positivity)
    have hrow : ∀ α, Summable fun β ↦ b α β ^ 2 := fun α ↦
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (hb_fin α)
    refine opNorm_le_of_entry_sq_sum _ hb0 hent hrow (by positivity) fun F ↦ ?_
    calc ∑ α ∈ F, ∑' β, b α β ^ 2
        ≤ ∑ α ∈ F, (2 * δ * M_η) ^ 2 * (u α ^ 2 * 4 ^ multiDeg α) * (9 / 5) :=
          Finset.sum_le_sum fun α _ ↦ (hrow α).tsum_le_of_sum_le (hb_fin α)
      _ = (2 * δ * M_η) ^ 2 * (9 / 5) * ∑ α ∈ F, u α ^ 2 * 4 ^ multiDeg α := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 * δ * M_η) ^ 2 * (9 / 5) * (9 / 5) :=
          mul_le_mul_of_nonneg_left (hfin_u F) (by positivity)
      _ = ((18 * M_η / 5) * δ) ^ 2 := by ring
  refine ⟨hmain, fun p hp hp_inj ρ hρ ↦ ?_⟩
  rw [norm_criticalCompositionOp_sq_eq_norm_criticalGramOp]
  rw [show 2 * δ * ‖criticalGramOp δ hδ0 ρ hρ‖ =
      ‖(2 * δ : ℝ) • criticalGramOp δ hδ0 ρ hρ‖ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]]
  exact (abs_norm_sub_norm_le _ _).trans (hmain ρ hρ)

/-- Indexed supremum (`⨆`) formulation of the uniform critical Gram-operator approximation over
`normSimplex d`, including explicit `BddAbove` verification. -/
theorem exists_iSup_criticalGramOp_approx (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C_η : ℝ, 0 < C_η ∧ ∀ (δ : ℝ) (hδ0 : 0 < δ), δ ≤ η →
      BddAbove (Set.range fun ρ : normSimplex d ↦
        ‖(2 * δ : ℝ) • criticalGramOp δ hδ0 ρ.1 ρ.2 - multivariateHankelOp ρ.1 ρ.2‖) ∧
      (⨆ ρ : normSimplex d,
        ‖(2 * δ : ℝ) • criticalGramOp δ hδ0 ρ.1 ρ.2 - multivariateHankelOp ρ.1 ρ.2‖) ≤
          C_η * δ := by
  obtain ⟨C_η, hC, hbound⟩ := exists_uniform_criticalGramOp_approx d hη
  refine ⟨C_η, hC, fun δ hδ0 hδη ↦ ?_⟩
  have hpt := (hbound δ hδ0 hδη).1
  exact ⟨⟨C_η * δ, by rintro _ ⟨ρ, rfl⟩; exact hpt ρ.1 ρ.2⟩, ciSup_le fun ρ ↦ hpt ρ.1 ρ.2⟩

/-- Supremum (`sSup` and `⨆`) formulation of the uniform critical composition-operator norm
approximation over `normSimplex d`, including explicit `Nonempty` and `BddAbove` verification. -/
theorem exists_sSup_criticalCompositionOp_approx {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) {η : ℝ} (hη : 0 < η) :
    ∃ C_η : ℝ, 0 < C_η ∧ ∀ (δ : ℝ) (hδ0 : 0 < δ), δ ≤ η →
      let S : Set ℝ := Set.range fun ρ : normSimplex d ↦
        |2 * δ * ‖criticalCompositionOp p hp hp_inj δ hδ0 ρ.1 ρ.2‖ ^ 2 -
          ‖multivariateHankelOp ρ.1 ρ.2‖|
      S.Nonempty ∧ BddAbove S ∧ sSup S ≤ C_η * δ ∧
        (⨆ ρ : normSimplex d,
          |2 * δ * ‖criticalCompositionOp p hp hp_inj δ hδ0 ρ.1 ρ.2‖ ^ 2 -
            ‖multivariateHankelOp ρ.1 ρ.2‖|) ≤ C_η * δ := by
  obtain ⟨C_η, hC, hbound⟩ := exists_uniform_criticalGramOp_approx d hη
  refine ⟨C_η, hC, fun δ hδ0 hδη ↦ ?_⟩; intro S
  have hpt : ∀ ρ : normSimplex d, |2 * δ * ‖criticalCompositionOp p hp hp_inj δ hδ0 ρ.1 ρ.2‖ ^ 2 -
      ‖multivariateHankelOp ρ.1 ρ.2‖| ≤ C_η * δ :=
    fun ρ ↦ (hbound δ hδ0 hδη).2 p hp hp_inj ρ.1 ρ.2
  have hne : S.Nonempty := Set.range_nonempty _
  exact ⟨hne, ⟨C_η * δ, by rintro _ ⟨ρ, rfl⟩; exact hpt ρ⟩,
    csSup_le hne (by rintro _ ⟨ρ, rfl⟩; exact hpt ρ), ciSup_le hpt⟩

/-- **Critical norm limit on `{δ : ℝ // 0 < δ}`**: for any distinct primes $p_1, \dots, p_d$ and
$\boldsymbol{\rho} \in B_d$, $2\delta \|C_{\varphi_{\delta, \boldsymbol{\rho}}}\|^2 \to
\|\mathcal{H}_{\boldsymbol{\rho}}\|$ as $\delta \downarrow 0$. -/
theorem tendsto_two_mul_criticalCompositionOp_norm_sq {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    Tendsto (fun δ : {δ : ℝ // 0 < δ} ↦
        2 * δ.1 * ‖criticalCompositionOp p hp hp_inj δ.1 δ.2 ρ hρ‖ ^ 2)
      (comap Subtype.val (𝓝 0)) (𝓝 ‖multivariateHankelOp ρ hρ‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_criticalGramOp_approx d one_pos
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [preimage_mem_comap (Metric.ball_mem_nhds (0 : ℝ)
    (lt_min one_pos (div_pos hε hC)))] with δ hδ
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos δ.2] at hδ
  rw [Real.dist_eq]
  exact ((hbound δ.1 δ.2 (lt_of_lt_of_le hδ (min_le_left _ _)).le).2 p hp hp_inj ρ hρ).trans_lt
    ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hδ (min_le_right _ _)) hC).trans_eq
      (mul_div_cancel₀ ε hC.ne'))

/-- Right-hand neighborhood (`𝓝[>] 0`) formulation of the critical norm limit
$2\delta \|C_{\varphi_{\delta, \boldsymbol{\rho}}}\|^2 \to \|\mathcal{H}_{\boldsymbol{\rho}}\|$. -/
theorem tendsto_criticalCompositionOp_norm_sq_nhdsGT {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d) :
    Tendsto (fun δ : ℝ ↦
        if h : 0 < δ then 2 * δ * ‖criticalCompositionOp p hp hp_inj δ h ρ hρ‖ ^ 2 else 0)
      (𝓝[>] 0) (𝓝 ‖multivariateHankelOp ρ hρ‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_criticalGramOp_approx d one_pos
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
    (lt_min one_pos (div_pos hε hC))), self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  simp only [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hδ0] at hδ
  rw [dite_eq_left hδ0, Real.dist_eq]
  exact ((hbound δ hδ0 (lt_of_lt_of_le hδ (min_le_left _ _)).le).2 p hp hp_inj ρ hρ).trans_lt
    ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hδ (min_le_right _ _)) hC).trans_eq
      (mul_div_cancel₀ ε hC.ne'))

/-! ### 4. One-Prime Case and Exact Critical Limit -/

private lemma norm_finitePrimeCompositionOp_congr {d : ℕ} (p : Fin d → ℕ)
    (hp₁ hp₂ : ∀ j, Nat.Prime (p j)) (hi₁ hi₂ : Function.Injective p)
    {σ₁ σ₂ : ℝ} {r₁ r₂ : Fin d → ℝ} (hσ : σ₁ = σ₂) (hr : r₁ = r₂)
    (hs₁ : 1 / 2 < σ₁) (hs₂ : 1 / 2 < σ₂) (hr0₁ : ∀ j, 0 ≤ r₁ j) (hr0₂ : ∀ j, 0 ≤ r₂ j)
    (hrs₁ : ∑ j, r₁ j ≤ σ₁ - 1 / 2) (hrs₂ : ∑ j, r₂ j ≤ σ₂ - 1 / 2) :
    ‖finitePrimeCompositionOp p hp₁ hi₁ σ₁ r₁ hs₁ hr0₁ hrs₁‖ =
      ‖finitePrimeCompositionOp p hp₂ hi₂ σ₂ r₂ hs₂ hr0₂ hrs₂‖ := by
  cases hσ; cases hr; rfl

/-- For $\rho \in [0, 1]$, the one-component vector `![ρ]` belongs to `normSimplex 1`. -/
theorem mem_normSimplex_fin_one {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ![ρ] ∈ normSimplex 1 := by
  rw [mem_normSimplex_iff]; exact ⟨Fin.forall_fin_one.mpr ⟨hρ.1, hρ.2⟩, by simpa using hρ.2⟩

private def finOneIndexEquiv : (Fin 1 → ℕ) ≃ ℕ :=
  ⟨fun α ↦ α 0, fun k ↦ ![k], fun α ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩

@[simp] private lemma finOneIndexEquiv_apply (α : Fin 1 → ℕ) : finOneIndexEquiv α = α 0 := rfl
@[simp] private lemma finOneIndexEquiv_symm_apply (k : ℕ) : finOneIndexEquiv.symm k = ![k] := rfl

/-- Canonical unitary equivalence $\ell^2(\mathbb{N}_0^1) \simeq_{\mathbb{C}} \ell^2(\mathbb{N}_0)$
sending $x$ to $k \mapsto x(![k])$. -/
def finOneLpEquiv : lp (fun _ : (Fin 1 → ℕ) ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun k ↦ x ![k], memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def,
      finOneIndexEquiv_symm_apply] using
      finOneIndexEquiv.symm.summable_iff.mpr (summable_norm_sq_lp_multi x))⟩
  invFun y := ⟨fun α ↦ y (α 0), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def, finOneIndexEquiv_apply]
      using finOneIndexEquiv.summable_iff.mpr (summable_norm_sq_lp_nat y))⟩
  left_inv x := by ext α; change x ![α 0] = x α; exact congrArg x (by ext i; fin_cases i; rfl)
  right_inv _ := by ext k; rfl
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' x := by
    have hsq : ‖(⟨fun k ↦ x ![k], memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def,
          finOneIndexEquiv_symm_apply] using
          finOneIndexEquiv.symm.summable_iff.mpr (summable_norm_sq_lp_multi x))⟩ :
        lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← tsum_norm_sq_lp_nat, ← tsum_norm_sq_lp_multi, ← finOneIndexEquiv.symm.tsum_eq]; rfl
    have hs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs

/-- Unitary equivalence between $\mathcal{H}_{![\rho]}$ on $\ell^2(\mathbb{N}_0^1)$ and
$\widetilde{H}_{\rho/2}$ on $\ell^2(\mathbb{N}_0)$. -/
theorem multivariateHankelOp_fin_one_eq_conj {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    multivariateHankelOp ![ρ] (mem_normSimplex_fin_one hρ) =
      (finOneLpEquiv.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin 1 → ℕ) ↦ ℂ) 2).comp
        ((signedHankelOp (ρ / 2) (by linarith [hρ.1]) (by linarith [hρ.2])).comp
          (finOneLpEquiv : lp (fun _ : (Fin 1 → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  ext x α; have hα : α = ![α 0] := by ext i; fin_cases i; rfl
  rw [multivariateHankelOp_apply]
  change (∑' β : Fin 1 → ℕ, multivariateHankelEntry ![ρ] α β * x β) =
    signedHankelOp (ρ / 2) (by linarith [hρ.1]) (by linarith [hρ.2]) (finOneLpEquiv x) (α 0)
  rw [signedHankelOp_apply, ← finOneIndexEquiv.symm.tsum_eq]; refine tsum_congr fun k ↦ ?_
  rw [finOneIndexEquiv_symm_apply, hα, multivariateHankelEntry_def]
  have hdeg : ∀ m : ℕ, multiDeg (![m] : Fin 1 → ℕ) = m := fun m ↦ by simp [multiDeg_def]
  have hfact : ∀ m : ℕ, multiFact (![m] : Fin 1 → ℕ) = m.factorial := fun m ↦ by
    simp [multiFact_def]
  have hpow : multiPow ((1 / 2 : ℝ) • ![ρ]) (![α 0] + ![k]) = (ρ / 2) ^ (α 0 + k) := by
    simp [multiPow_def, div_eq_inv_mul]
  have hchoose : ((α 0 + k).factorial : ℝ) / (((α 0).factorial : ℝ) * (k.factorial : ℝ)) =
      ((α 0 + k).choose (α 0) : ℝ) := by
    have hnat : (α 0 + k).choose (α 0) * ((α 0).factorial * k.factorial) = (α 0 + k).factorial := by
      rw [← mul_assoc, mul_right_comm]
      simpa only [add_comm k (α 0)] using Nat.add_choose_mul_factorial_mul_factorial k (α 0)
    rw [div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]; exact_mod_cast hnat.symm
  rw [hdeg, hdeg, hfact, hfact, hpow, hchoose]
  change _ = (-1 : ℂ) ^ (α 0 + k) * ↑((α 0 + k).choose (α 0)) * ↑(ρ / 2) ^ (α 0 + k) * x ![k]
  push_cast; ring

/-- Exact operator norm of $\mathcal{H}_{![\rho]}$ for $\rho \in [0, 1]$:
$\|\mathcal{H}_{![\rho]}\| = \|\widetilde{H}_{\rho/2}\| = \frac{2}{1 + \sqrt{1 - \rho^2}}$. -/
theorem norm_multivariateHankelOp_fin_one {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ‖multivariateHankelOp ![ρ] (mem_normSimplex_fin_one hρ)‖ =
      ‖signedHankelOp (ρ / 2) (by linarith [hρ.1]) (by linarith [hρ.2])‖ ∧
    ‖signedHankelOp (ρ / 2) (by linarith [hρ.1]) (by linarith [hρ.2])‖ =
      2 / (1 + √(1 - ρ ^ 2)) := by
  set S := signedHankelOp (ρ / 2) (by linarith [hρ.1]) (by linarith [hρ.2])
  set C := (finOneLpEquiv.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin 1 → ℕ) ↦ ℂ) 2).comp
    (S.comp (finOneLpEquiv : lp (fun _ : (Fin 1 → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
  refine ⟨by
    rw [multivariateHankelOp_fin_one_eq_conj hρ]
    exact le_antisymm
      (ContinuousLinearMap.opNorm_le_bound C (norm_nonneg S) fun x ↦ by
        change ‖finOneLpEquiv.symm (S (finOneLpEquiv x))‖ ≤ ‖S‖ * ‖x‖
        rw [finOneLpEquiv.symm.norm_map, ← finOneLpEquiv.norm_map x]; exact S.le_opNorm _)
      (ContinuousLinearMap.opNorm_le_bound S (norm_nonneg C) fun y ↦ by
        rw [show S y = finOneLpEquiv (C (finOneLpEquiv.symm y)) by simp [C],
          finOneLpEquiv.norm_map, ← finOneLpEquiv.symm.norm_map y]
        exact C.le_opNorm (finOneLpEquiv.symm y)), ?_⟩
  rw [norm_signedHankelOp (ρ / 2) (by linarith [hρ.1]) (by linarith [hρ.2])]; congr 3; ring

/-- **One-prime critical norm asymptotic on `{σ : ℝ // 1 / 2 < σ}`**: for $\rho \in [0, 1]$ and
$r = \rho(\sigma - 1/2)$, $(2\sigma - 1)\|C_{\sigma + r 2^{-s}}\|^2 \to \|\widetilde{H}_{\rho/2}\|
= \frac{2}{1 + \sqrt{1 - \rho^2}}$ as $\sigma \downarrow 1/2$. -/
theorem tendsto_onePrime_critical_norm_sq_subtype {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun σ : {σ : ℝ // 1 / 2 < σ} ↦
        (2 * σ.1 - 1) * ‖finitePrimeCompositionOp ![2] (by simp [Nat.prime_two])
          (Function.injective_of_subsingleton _) σ.1 ![ρ * (σ.1 - 1 / 2)] σ.2
          (Fin.forall_fin_one.mpr (mul_nonneg hρ.1 (by linarith [σ.2])))
          (by simpa using mul_le_of_le_one_left (by linarith [σ.2]) hρ.2)‖ ^ 2)
      (comap Subtype.val (𝓝 (1 / 2)))
      (𝓝 ‖signedHankelOp (ρ / 2) (by linarith [hρ.1]) (by linarith [hρ.2])‖) := by
  let shift : {σ : ℝ // 1 / 2 < σ} → {δ : ℝ // 0 < δ} :=
    fun σ ↦ ⟨σ.1 - 1 / 2, sub_pos.mpr σ.2⟩
  have hshift : Tendsto shift (comap Subtype.val (𝓝 (1 / 2))) (comap Subtype.val (𝓝 0)) := by
    rw [tendsto_comap_iff]
    have hc : Continuous (fun x : ℝ ↦ x - 1 / 2) := by fun_prop
    exact (by simpa using hc.tendsto (1 / 2) :
      Tendsto (fun x : ℝ ↦ x - 1 / 2) (𝓝 (1 / 2)) (𝓝 0)).comp tendsto_comap
  have hlim := (tendsto_two_mul_criticalCompositionOp_norm_sq ![2] (by simp [Nat.prime_two])
    (Function.injective_of_subsingleton _) ![ρ] (mem_normSimplex_fin_one hρ)).comp hshift
  rw [(norm_multivariateHankelOp_fin_one hρ).1] at hlim
  refine hlim.congr fun σ ↦ ?_
  dsimp only [Function.comp_apply, shift]
  rw [criticalCompositionOp_def, show 2 * (σ.1 - 1 / 2) = 2 * σ.1 - 1 by ring]
  congr 2
  exact norm_finitePrimeCompositionOp_congr ![2] _ _ _ _ (by ring)
    (by ext i; fin_cases i; simp [mul_comm]) _ _ _ _ _ _

/-- Right-hand neighborhood (`𝓝[>] (1 / 2)`) formulation of the one-prime critical norm asymptotic
to $2 / (1 + \sqrt{1 - \rho^2})$. -/
theorem tendsto_onePrime_critical_norm_sq {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun σ : ℝ ↦ if h : 1 / 2 < σ then
        (2 * σ - 1) * ‖finitePrimeCompositionOp ![2] (by simp [Nat.prime_two])
          (Function.injective_of_subsingleton _) σ ![ρ * (σ - 1 / 2)] h
          (Fin.forall_fin_one.mpr (mul_nonneg hρ.1 (by linarith)))
          (by simpa using mul_le_of_le_one_left (by linarith) hρ.2)‖ ^ 2 else 0)
      (𝓝[>] (1 / 2)) (𝓝 (2 / (1 + √(1 - ρ ^ 2)))) := by
  have hg : Tendsto (fun σ : ℝ ↦ σ - 1 / 2) (𝓝[>] (1 / 2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by fun_prop : Continuous fun x : ℝ ↦ x - 1 / 2).tendsto (1 / 2) |>.mono_left
        nhdsWithin_le_nhds |>.trans (by simp))
      (by filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 / 2 < σ); exact sub_pos.mpr hσ)
  have hlim := (tendsto_criticalCompositionOp_norm_sq_nhdsGT ![2] (by simp [Nat.prime_two])
    (Function.injective_of_subsingleton _) ![ρ] (mem_normSimplex_fin_one hρ)).comp hg
  rw [(norm_multivariateHankelOp_fin_one hρ).1, (norm_multivariateHankelOp_fin_one hρ).2] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 / 2 < σ)
  dsimp only [Function.comp_apply]
  have hδ : 0 < σ - 1 / 2 := sub_pos.mpr hσ
  rw [dite_eq_left hδ, dite_eq_left hσ, criticalCompositionOp_def,
    show 2 * (σ - 1 / 2) = 2 * σ - 1 by ring]
  congr 2
  exact norm_finitePrimeCompositionOp_congr ![2] _ _ _ _ (by ring)
    (by ext i; fin_cases i; simp [mul_comm]) _ _ _ _ _ _

/-! ### 5. Concentration Deficit and Characterization of Equality Cases -/

/-- The quadratic concentration ratio $Q(\boldsymbol{\rho}) =
(\sum_{j=1}^d \rho_j^2) / (\sum_{j=1}^d \rho_j)^2$. -/
def concentrationRatio {d : ℕ} (ρ : Fin d → ℝ) : ℝ :=
  (∑ j, ρ j ^ 2) / (∑ j, ρ j) ^ 2

/-- Unfolding lemma for `concentrationRatio`. -/
theorem concentrationRatio_def {d : ℕ} (ρ : Fin d → ℝ) :
    concentrationRatio ρ = (∑ j, ρ j ^ 2) / (∑ j, ρ j) ^ 2 := by rfl

private lemma tendsto_two_mul_zeta_re_nhdsGT :
    Tendsto (fun δ : ℝ ↦ 2 * δ * (riemannZeta (1 + 2 * (δ : ℂ))).re) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun δ : ℝ ↦ 1 + 2 * δ * (riemannZeta₀ (1 + 2 * (δ : ℂ))).re) := by
    have hz : Continuous (fun δ : ℝ ↦ (riemannZeta₀ (1 + 2 * (δ : ℂ))).re) :=
      Complex.continuous_re.comp (differentiable_riemannZeta₀.continuous.comp (by fun_prop))
    fun_prop
  have hlim : Tendsto (fun δ : ℝ ↦ 1 + 2 * δ * (riemannZeta₀ (1 + 2 * (δ : ℂ))).re)
      (𝓝[>] 0) (𝓝 1) := by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hc_ne : (1 + 2 * (δ : ℂ)) ≠ 1 := fun h ↦ by
    have hre : ((1 + 2 * (δ : ℂ)) - 1).re = 0 := by rw [h, sub_self, zero_re]
    simp at hre; linarith
  have hmul : ((2 * δ : ℝ) : ℂ) * riemannZeta (1 + 2 * (δ : ℂ)) =
      1 + ((2 * δ : ℝ) : ℂ) * riemannZeta₀ (1 + 2 * (δ : ℂ)) := by
    rw [riemannZeta_eq_inv_sub_add hc_ne, show (1 + 2 * (δ : ℂ)) - 1 = ((2 * δ : ℝ) : ℂ) by
      push_cast; ring, mul_add, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))]
  have hre := congrArg Complex.re hmul
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul] at hre
  exact hre.symm

/-- **Concentration deficit inequality**: for every $\boldsymbol{\rho} \in B_d$ with
$\boldsymbol{\rho} \neq \boldsymbol{0}$,
$\lambda(R_{\boldsymbol{\rho}}) - \|\mathcal{H}_{\boldsymbol{\rho}}\| \ge
(1 - Q(\boldsymbol{\rho}))(\lambda(R_{\boldsymbol{\rho}}) - 1)$. -/
theorem concentration_deficit_le {d : ℕ} {ρ : Fin d → ℝ} (hρ : ρ ∈ normSimplex d)
    (hρ_ne : ρ ≠ 0) :
    (1 - concentrationRatio ρ) * (hankelNormProfile (totalMass ρ) - 1) ≤
      hankelNormProfile (totalMass ρ) - ‖multivariateHankelOp ρ hρ‖ := by
  have hR : 0 < totalMass ρ := (totalMass_pos_iff hρ).mpr hρ_ne
  have hR1 : totalMass ρ ≤ 1 := totalMass_le_one hρ
  let p : Fin d → ℕ := fun j ↦ Nat.nth Nat.Prime j
  have hp : ∀ j, Nat.Prime (p j) :=
    fun j ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hp_inj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp Fin.val_injective
  have hR_mem : totalMass ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hR.le, hR1⟩
  have hlhs := tendsto_criticalCompositionOp_norm_sq_nhdsGT p hp hp_inj ρ hρ
  have h1p := tendsto_criticalCompositionOp_norm_sq_nhdsGT ![2] (by simp [Nat.prime_two])
    (Function.injective_of_subsingleton _) ![totalMass ρ] (mem_normSimplex_fin_one hR_mem)
  rw [(norm_multivariateHankelOp_fin_one hR_mem).1,
    (norm_multivariateHankelOp_fin_one hR_mem).2, ← hankelNormProfile_def] at h1p
  have hrhs := (tendsto_two_mul_zeta_re_nhdsGT.const_mul (1 - concentrationRatio ρ)).add
    (h1p.const_mul (concentrationRatio ρ))
  have hbound : ‖multivariateHankelOp ρ hρ‖ ≤
      (1 - concentrationRatio ρ) * 1 + concentrationRatio ρ * hankelNormProfile (totalMass ρ) := by
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [dite_eq_left hδ, dite_eq_left hδ]
    have hsum_pos : 0 < ∑ j, (δ • ρ) j := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← totalMass_def]; positivity
    have hsub := norm_finitePrimeCompositionOp_sq_le p hp hp_inj (1 / 2 + δ) (δ • ρ)
      (critical_sigma_gt hδ) (critical_smul_nonneg hδ hρ) (critical_smul_sum_le hδ hρ) hsum_pos
    have hQ : (∑ j, ((δ • ρ) j) ^ 2) / (∑ j, (δ • ρ) j) ^ 2 = concentrationRatio ρ := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, concentrationRatio_def]
      field_simp [hδ.ne']
    have h2σ : (2 : ℂ) * ((1 / 2 + δ : ℝ) : ℂ) = 1 + 2 * (δ : ℂ) := by push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * δ)
    rw [criticalCompositionOp_def, criticalCompositionOp_def]
    refine hmul.trans_eq ?_
    rw [hQ, h2σ]
    have hgoal : ∀ a b : ℝ, a = b →
        2 * δ * ((1 - concentrationRatio ρ) * (riemannZeta (1 + 2 * (δ : ℂ))).re +
          concentrationRatio ρ * a ^ 2) =
        (1 - concentrationRatio ρ) * (2 * δ * (riemannZeta (1 + 2 * (δ : ℂ))).re) +
          concentrationRatio ρ * (2 * δ * b ^ 2) := fun a b hab ↦ by subst hab; ring
    exact hgoal _ _ (norm_finitePrimeCompositionOp_congr ![2] _ _ _ _ rfl
      (by ext i; fin_cases i; simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, totalMass_def])
      _ _ _ _ _ _)
  linarith
private def singleCoordExtendLp {d : ℕ} (j₀ : Fin d) (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  ⟨Function.extend (fun k : ℕ ↦ Pi.single j₀ k) y 0, by
    have hinj : Function.Injective (fun k : ℕ ↦ Pi.single (M := fun _ : Fin d ↦ ℕ) j₀ k) :=
      Pi.single_injective (M := fun _ : Fin d ↦ ℕ) j₀
    refine memℓp_gen ?_
    rw [← hinj.summable_iff fun α hα ↦ by simp [Function.extend_apply' _ _ _ hα]]
    exact ((lp.memℓp y).summable (by simp)).congr fun k ↦ by
      simp [Function.comp_apply, hinj.extend_apply]⟩
@[simp] private lemma singleCoordExtendLp_apply {d : ℕ} (j₀ : Fin d)
    (y : lp (fun _ : ℕ ↦ ℂ) 2) (α : Fin d → ℕ) :
    singleCoordExtendLp j₀ y α = Function.extend (fun k : ℕ ↦ Pi.single j₀ k) y 0 α := rfl
private def singleCoordEmbedding {d : ℕ} (j₀ : Fin d) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 where
  toFun := singleCoordExtendLp j₀
  map_add' y₁ y₂ := by
    have hinj : Function.Injective (fun k : ℕ ↦ Pi.single (M := fun _ : Fin d ↦ ℕ) j₀ k) :=
      Pi.single_injective (M := fun _ : Fin d ↦ ℕ) j₀
    ext α; simp only [singleCoordExtendLp_apply, lp.coeFn_add]
    by_cases hα : ∃ k, Pi.single j₀ k = α
    · rcases hα with ⟨k, rfl⟩; rw [hinj.extend_apply]; simp [hinj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hα]; simp [Function.extend_apply' _ _ _ hα]
  map_smul' c y := by
    have hinj : Function.Injective (fun k : ℕ ↦ Pi.single (M := fun _ : Fin d ↦ ℕ) j₀ k) :=
      Pi.single_injective (M := fun _ : Fin d ↦ ℕ) j₀
    ext α; simp only [singleCoordExtendLp_apply, lp.coeFn_smul, RingHom.id_apply]
    by_cases hα : ∃ k, Pi.single j₀ k = α
    · rcases hα with ⟨k, rfl⟩; rw [hinj.extend_apply]; simp [hinj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hα]; simp [Function.extend_apply' _ _ _ hα]
  norm_map' y := by
    have hinj : Function.Injective (fun k : ℕ ↦ Pi.single (M := fun _ : Fin d ↦ ℕ) j₀ k) :=
      Pi.single_injective (M := fun _ : Fin d ↦ ℕ) j₀
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    refine Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only; rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2, ← hinj.tsum_eq]
    · exact tsum_congr fun k ↦ by simp [hinj.extend_apply]
    · intro α hα; rw [Set.mem_range]; by_contra hnot; apply hα
      simp [Function.extend_apply' _ _ _ hnot]
@[simp] private lemma singleCoordEmbedding_apply {d : ℕ} (j₀ : Fin d)
    (y : lp (fun _ : ℕ ↦ ℂ) 2) (α : Fin d → ℕ) :
    singleCoordEmbedding j₀ y α = Function.extend (fun k : ℕ ↦ Pi.single j₀ k) y 0 α := rfl
private lemma norm_eq_profile_of_support_subsingleton {d : ℕ} {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) (hsupp : ∀ i j : Fin d, ρ i ≠ 0 → ρ j ≠ 0 → i = j) :
    ‖multivariateHankelOp ρ hρ‖ = hankelNormProfile (totalMass ρ) := by
  by_cases hρ0 : ρ = 0
  · subst hρ0; rw [norm_multivariateHankelOp_zero, totalMass_zero, hankelNormProfile_zero]
  have hex : ∃ j₀ : Fin d, ρ j₀ ≠ 0 := by by_contra! hall; exact hρ0 (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hother : ∀ i : Fin d, i ≠ j₀ → ρ i = 0 := fun i hi ↦ by
    by_contra hne; exact hi (hsupp i j₀ hne hj₀)
  have hR_eq : totalMass ρ = ρ j₀ := by
    rw [totalMass_def, Finset.sum_eq_single j₀ (fun i _ hi ↦ hother i hi) (by simp)]
  have ht0 : 0 ≤ totalMass ρ / 2 := by linarith [(hρ.1 j₀).1, hR_eq]
  have ht1 : totalMass ρ / 2 ≤ 1 / 2 := by linarith [totalMass_le_one hρ]
  refine le_antisymm (norm_multivariateHankelOp_le_hankelNormProfile ρ hρ) ?_
  have hprof : hankelNormProfile (totalMass ρ) = ‖signedHankelOp (totalMass ρ / 2) ht0 ht1‖ := by
    rw [norm_signedHankelOp_eq_hankelNormProfile]; congr 1; ring
  rw [hprof]
  refine ContinuousLinearMap.opNorm_le_bound (signedHankelOp (totalMass ρ / 2) ht0 ht1)
    (norm_nonneg _) fun y ↦ ?_
  have hinj : Function.Injective (fun k : ℕ ↦ Pi.single (M := fun _ : Fin d ↦ ℕ) j₀ k) :=
    Pi.single_injective (M := fun _ : Fin d ↦ ℕ) j₀
  have hinter : multivariateHankelOp ρ hρ (singleCoordEmbedding j₀ y) =
      singleCoordEmbedding j₀ (signedHankelOp (totalMass ρ / 2) ht0 ht1 y) := by
    ext α; rw [multivariateHankelOp_apply, singleCoordEmbedding_apply]
    simp only [singleCoordEmbedding_apply]; rw [← hinj.tsum_eq]
    · by_cases hα : ∃ m : ℕ, Pi.single j₀ m = α
      · rcases hα with ⟨m, rfl⟩
        rw [hinj.extend_apply, signedHankelOp_apply]; refine tsum_congr fun k ↦ ?_
        rw [hinj.extend_apply, multivariateHankelEntry_def, multiDeg_single, multiDeg_single,
          multiFact_single, multiFact_single]
        have hpow : multiPow ((1 / 2 : ℝ) • ρ) (Pi.single j₀ m + Pi.single j₀ k) =
            (totalMass ρ / 2) ^ (m + k) := by
          rw [multiPow_def, Finset.prod_eq_single j₀]
          · simp [hR_eq, div_eq_inv_mul]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · simp
        have hchoose : ((m + k).factorial : ℝ) / ((m.factorial : ℝ) * (k.factorial : ℝ)) =
            ((m + k).choose m : ℝ) := by
          have hnat : (m + k).choose m * (m.factorial * k.factorial) = (m + k).factorial := by
            rw [← mul_assoc, mul_right_comm]
            simpa only [add_comm k m] using Nat.add_choose_mul_factorial_mul_factorial k m
          rw [div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))]; exact_mod_cast hnat.symm
        rw [hpow, hchoose]; push_cast; ring
      · rw [Function.extend_apply' _ _ _ hα, Pi.zero_apply]
        have hzero : ∀ k : ℕ, multivariateHankelEntry ρ α
            (Pi.single (M := fun _ : Fin d ↦ ℕ) j₀ k) = 0 := fun k ↦ by
          have hex_i : ∃ i : Fin d, i ≠ j₀ ∧ α i ≠ 0 := by
            by_contra! hall; exact hα ⟨α j₀, funext fun i ↦ by
              rcases eq_or_ne i j₀ with rfl | hi <;> simp [*, Pi.single_eq_of_ne]⟩
          rcases hex_i with ⟨i, hi_ne, hαi⟩
          have hmp : multiPow ((1 / 2 : ℝ) • ρ)
              (α + Pi.single (M := fun _ : Fin d ↦ ℕ) j₀ k) = 0 := by
            rw [multiPow_def]; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp only [Pi.smul_apply, smul_eq_mul, hother i hi_ne, mul_zero]
            exact zero_pow (by simpa [Pi.single_eq_of_ne hi_ne] using hαi)
          rw [multivariateHankelEntry_def, hmp, mul_zero, Complex.ofReal_zero, mul_zero]
        simp [hzero]
    · intro β hβ; rw [Set.mem_range]; by_contra hnot; apply hβ
      simp [Function.extend_apply' _ _ _ hnot]
  have hle := (multivariateHankelOp ρ hρ).le_opNorm (singleCoordEmbedding j₀ y)
  rwa [hinter, LinearIsometry.norm_map, LinearIsometry.norm_map] at hle

/-- **Characterization of equality in the multivariate Hankel norm bound**:
for $\boldsymbol{\rho} \in B_d$, $\|\mathcal{H}_{\boldsymbol{\rho}}\| =
\lambda(R_{\boldsymbol{\rho}})$ holds if and only if at most one component of $\boldsymbol{\rho}$
is nonzero. -/
theorem norm_multivariateHankelOp_eq_hankelNormProfile_iff {d : ℕ} {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) :
    ‖multivariateHankelOp ρ hρ‖ = hankelNormProfile (totalMass ρ) ↔
      ∀ i j : Fin d, ρ i ≠ 0 → ρ j ≠ 0 → i = j := by
  refine ⟨fun heq i j hi hj ↦ ?_, norm_eq_profile_of_support_subsingleton hρ⟩
  by_contra! hij
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ hi (by rw [h0]; rfl)
  have hR : 0 < totalMass ρ := (totalMass_pos_iff hρ).mpr hρ_ne
  have hR1 : totalMass ρ ≤ 1 := totalMass_le_one hρ
  have hdef := concentration_deficit_le hρ hρ_ne
  rw [heq, sub_self] at hdef
  have hprof_gt : 1 < hankelNormProfile (totalMass ρ) := by
    rw [hankelNormProfile_def]
    have hsqrt_lt : √(1 - totalMass ρ ^ 2) < 1 := (Real.sqrt_lt' one_pos).mpr (by nlinarith)
    rw [one_lt_div (by positivity)]; linarith
  have hQ_ge : 1 ≤ concentrationRatio ρ := by nlinarith
  have hri : 0 < ρ i := lt_of_le_of_ne (hρ.1 i).1 (Ne.symm hi)
  have hrj : 0 < ρ j := lt_of_le_of_ne (hρ.1 j).1 (Ne.symm hj)
  have hsum_lt : ∑ k, ρ k ^ 2 < (∑ k, ρ k) ^ 2 := by
    rw [sq (∑ k, ρ k), Finset.sum_mul]
    have hle_all : ∀ k ∈ Finset.univ, ρ k ^ 2 ≤ ρ k * ∑ l, ρ l := fun k _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun l _ ↦ (hρ.1 l).1) (Finset.mem_univ k)) (hρ.1 k).1
    have hlt_i : ρ i ^ 2 < ρ i * ∑ l, ρ l := by
      rw [sq]; refine mul_lt_mul_of_pos_left ?_ hri
      have hsplit := Finset.add_sum_erase Finset.univ ρ (Finset.mem_univ i)
      have hj_le : ρ j ≤ ∑ l ∈ Finset.univ.erase i, ρ l :=
        Finset.single_le_sum (fun l _ ↦ (hρ.1 l).1)
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      linarith
    exact Finset.sum_lt_sum hle_all ⟨i, Finset.mem_univ i, hlt_i⟩
  have hQ_lt : concentrationRatio ρ < 1 := by
    rw [concentrationRatio_def, div_lt_one (by rw [← totalMass_def]; positivity)]; exact hsum_lt
  linarith

/-- Cardinality reformulation of the equality characterization:
$\|\mathcal{H}_{\boldsymbol{\rho}}\| = \lambda(R_{\boldsymbol{\rho}})$ holds if and only if
`#(Finset.univ.filter fun j : Fin d ↦ ρ j ≠ 0) ≤ 1`. -/
theorem norm_multivariateHankelOp_eq_hankelNormProfile_iff_card_le_one {d : ℕ} {ρ : Fin d → ℝ}
    (hρ : ρ ∈ normSimplex d) :
    ‖multivariateHankelOp ρ hρ‖ = hankelNormProfile (totalMass ρ) ↔
      (Finset.univ.filter fun j : Fin d ↦ ρ j ≠ 0).card ≤ 1 := by
  rw [norm_multivariateHankelOp_eq_hankelNormProfile_iff hρ, Finset.card_le_one_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end Papers.arxiv_2608_26041
