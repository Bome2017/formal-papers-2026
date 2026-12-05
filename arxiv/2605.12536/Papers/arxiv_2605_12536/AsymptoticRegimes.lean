module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.PartitionedNetworks
public import Papers.arxiv_2605_12536.VariationalBayes
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real

/-!
# Path-Space Compression, MaxCal Free Energy, and Central Limit Regime

Formalization of Sections 5.2–5.4 of `arXiv:2605.12536v1` (see `Papers.arxiv_2605_12536.IsingLDP`
for Section 5.5), establishing the path-space compression interpretation of Maximum-Caliber (MaxCal)
deviation information, its equivalence to Helmholtz and Markov-blanket variational free energy, and
its asymptotic behavior in the Central Limit Theorem (CLT) regime:

1. **Information as path-space compression (Section 5.2)**:
   inverted geometric-mean product formulas for perplexity and cross-perplexity, point-mass and
   path-space shrinkage ratios $e^{\psi(\rho, \bm{P})} = \kappa(\bm{P}) /
   \mathrm{Perp}(\rho \times \bm{P}) = \mathrm{Perp}(\rho, \mu_{\bm{P}}) / \mathrm{Perp}(\rho)$,
   and integration compression-ratio identities.
2. **MaxCal deviations as free energy (Section 5.3)**:
   MaxCal internal energy $E_{\bm{P}}(x) = \log \kappa(\bm{P}) - h(x)$, Helmholtz free energy
   $\mathcal{F}_{\bm{P}}[\rho] = \psi(\rho, \bm{P})$, integration as a free-energy difference, and
   blanket-conditioned internal variational free energy
   $\mathcal{F}^{\mathrm{int}}[\rho \times \bm{P}_\gamma] =
   \mathcal{F}_{\bm{P}_\gamma}[\rho] - \log \hat{p}(\gamma)$.
3. **Central limit regime (Section 5.4)**:
   empirical Markov frequency distribution `cltEmpiricalDist`, Gaussian CLT likelihood model
   `cltEmpiricalPdf` derived from `multivariateGaussianPDF`, exact Gaussian negative log-density
   functionals `cltInfoGaussian`, `cltVFEGaussian`, and `cltIntegrationGaussian` under
   positive-definite covariances and $T + 1 > 0$, block-diagonal factorized partitioned VFE
   difference `cltVFE_sub_partition_eq` on $Y \oplus Z$, and literal Eq.
   `\label{freeEn_clt}`/`\label{info_clt}` reference forms.

## Main declarations

- `Papers.arxiv_2605_12536.perplexity_eq_prod_rpow_neg`,
  `Papers.arxiv_2605_12536.exp_stochasticInfo_eq_maxCalPartition_div_perplexity`,
  `Papers.arxiv_2605_12536.exp_partitionIntegration_eq`.
- `Papers.arxiv_2605_12536.maxCalInternalEnergy`, `Papers.arxiv_2605_12536.maxCalFreeEnergy`,
  `Papers.arxiv_2605_12536.maxCalFreeEnergy_eq_stochasticInfo`,
  `Papers.arxiv_2605_12536.internalBlanketVFE`,
  `Papers.arxiv_2605_12536.internalBlanketVFE_eq_maxCalFreeEnergy_sub_log`.
- `Papers.arxiv_2605_12536.cltEmpiricalDist`, `Papers.arxiv_2605_12536.cltEmpiricalPdf`,
  `Papers.arxiv_2605_12536.cltInfoGaussian`, `Papers.arxiv_2605_12536.cltVFEGaussian`,
  `Papers.arxiv_2605_12536.cltIntegrationGaussian`,
  `Papers.arxiv_2605_12536.cltInfo`, `Papers.arxiv_2605_12536.cltVFE`,
  `Papers.arxiv_2605_12536.cltVFELiteral`, `Papers.arxiv_2605_12536.cltIntegration`,
  `Papers.arxiv_2605_12536.cltVFE_sub_partition_eq`.

## Source correspondence

Corresponds to Sections 5.2–5.4 (`5-IIT-FEP/5_IIT_FEP.tex`) of `arXiv:2605.12536v1`:
`\label{perp}`,
`\label{freeEn_diff_clt_psi}`.

## Formalization notes

See `Papers/arxiv_2605_12536/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2605_12536/Errata.lean` for Section 5.4 CLT log-determinant
(`5_IIT_FEP.tex:710, 725-730, 766-770, 808`) discrepancies.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

/-! ### 4. Section 5.2: Information as Path-Space Compression -/

section PathSpaceCompression

variable {X X₁ X₂ Y Y₁ Y₂ : Type*}

/-- **Inverted geometric mean formula for perplexity**:
for any nonnegative distribution $\rho$ on a finite state space $X$,
$\mathrm{Perp}(\rho) = \prod_{x \in X} \rho(x)^{-\rho(x)}$. -/
theorem perplexity_eq_prod_rpow_neg [Fintype X] {ρ : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x) :
    perplexity ρ = ∏ x : X, (ρ x) ^ (-ρ x) := by
  rw [perplexity_def, finiteShannonEntropy_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hx : ρ x = 0
  · simp [hx]
  · have hpos : 0 < ρ x := lt_of_le_of_ne (hρ x) (Ne.symm hx)
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring

/-- **Inverted geometric mean formula for cross-perplexity** (Section 5.2.1):
for any distribution $\rho$ and strictly positive model $\mu > 0$ on $X$,
$\mathrm{Perp}(\rho, \mu) = \prod_{x \in X} \mu(x)^{-\rho(x)}$. -/
theorem crossPerplexity_eq_prod_rpow_neg [Fintype X] (ρ : X → ℝ) {μ : X → ℝ}
    (hμ : ∀ x, 0 < μ x) :
    crossPerplexity ρ μ = ∏ x : X, (μ x) ^ (-ρ x) := by
  rw [crossPerplexity_def, finiteCrossEntropy_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Real.rpow_def_of_pos (hμ x)]
  congr 1
  ring

/-- The stochastic information of a Dirac point-mass input $\delta_x$ equals
$-\log \mu_{\bm{P}}(x) = \log \kappa(\bm{P}) - h(x)$ (Section 5.2.3). -/
theorem stochasticInfo_pi_single [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty X]
    {P : Matrix X Y ℝ} (hP : IsStochasticMatrix P) (x : X) :
    stochasticInfo (Pi.single x (1 : ℝ)) P = -Real.log (maxCalInputDist P x) := by
  have hcond : condPathEntropy (Pi.single x (1 : ℝ)) P = rowCondEntropy P x := by
    rw [condPathEntropy_def,
      Fintype.sum_eq_single x (fun x' hx' ↦ by simp [hx']), Pi.single_eq_same, one_mul]
  rw [stochasticInfo_eq_log_sub (ρ := Pi.single x (1 : ℝ))
      (fun y ↦ by by_cases hy : y = x <;> simp [hy]) hP,
    finiteShannonEntropy_pi_single, sub_zero, hcond, log_maxCalInputDist P x]
  ring

/-- **Point-mass path-space shrinkage identity** (Section 5.2.3):
$$e^{\psi(\delta_x, \bm{P})} = \frac{1}{\mu_{\bm{P}}(x)} = \frac{\kappa(\bm{P})}{\mathrm{PP}(x)}.$$
-/
theorem exp_stochasticInfo_pi_single [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty X]
    {P : Matrix X Y ℝ} (hP : IsStochasticMatrix P) (x : X) :
    Real.exp (stochasticInfo (Pi.single x (1 : ℝ)) P) = (maxCalInputDist P x)⁻¹ ∧
    Real.exp (stochasticInfo (Pi.single x (1 : ℝ)) P) =
      maxCalPartition P / stateCondPerplexity P x := by
  rw [stochasticInfo_pi_single hP x, Real.exp_neg,
    Real.exp_log (maxCalInputDist_pos P x)]
  refine ⟨rfl, ?_⟩
  rw [maxCalInputDist_eq_stateCondPerplexity_div, inv_div]

/-- The perplexity of the unconstrained MaxCal path ensemble $\mu_{\bm{P}} \times \bm{P}$ equals
$\kappa(\bm{P})$ (Section 5.2.2). -/
theorem perplexity_pathEnsemble_maxCalInputDist [Fintype X] [Fintype Y] [Nonempty X]
    {P : Matrix X Y ℝ} (hP : IsStochasticMatrix P) :
    perplexity (pathEnsemble (maxCalInputDist P) P) = maxCalPartition P := by
  rw [perplexity_def, ← pathEntropy_def, pathEntropy_maxCalInputDist hP,
    Real.exp_log (maxCalPartition_pos P)]

/-- Perplexity chain rule for a transition network: for any nonnegative distribution $\rho$ and
row-stochastic transition matrix $\bm{P}$,
$\mathrm{Perp}(\rho \times \bm{P}) = \mathrm{Perp}(\rho) \cdot \mathrm{PP}(\rho, \bm{P})$. -/
theorem perplexity_pathEnsemble_eq_mul [Fintype X] [Fintype Y] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hP : IsStochasticMatrix P) :
    perplexity (pathEnsemble ρ P) = perplexity ρ * condPerplexity ρ P := by
  rw [perplexity_def, ← pathEntropy_def, pathEntropy_eq_add hρ hP, Real.exp_add,
    perplexity_def, condPerplexity_def]

/-- **Path-space shrinkage ratio for exponentiated information**:
$$e^{\psi(\rho, \bm{P})} = \frac{\kappa(\bm{P})}{\mathrm{Perp}(\rho \times \bm{P})}.$$ -/
theorem exp_stochasticInfo_eq_maxCalPartition_div_perplexity
    [Fintype X] [Fintype Y] [Nonempty X] (ρ : X → ℝ) {P : Matrix X Y ℝ}
    (hP : IsStochasticMatrix P) :
    Real.exp (stochasticInfo ρ P) =
      maxCalPartition P / perplexity (pathEnsemble ρ P) := by
  rw [stochasticInfo_def, Real.exp_sub, pathEntropy_maxCalInputDist hP,
    Real.exp_log (maxCalPartition_pos P), pathEntropy_def, perplexity_def]

/-- **Cross-perplexity ratio for exponentiated information** (Section 5.2.3, Eq. 5.13):
$$e^{\psi(\rho, \bm{P})} = \frac{\mathrm{Perp}(\rho, \mu_{\bm{P}})}{\mathrm{Perp}(\rho)}.$$ -/
theorem exp_stochasticInfo_eq_crossPerplexity_div_perplexity
    [Fintype X] [Fintype Y] [Nonempty X] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    Real.exp (stochasticInfo ρ P) =
      crossPerplexity ρ (maxCalInputDist P) / perplexity ρ := by
  rw [stochasticInfo_eq_crossEntropy_sub hρ hP, Real.exp_sub, crossPerplexity_def, perplexity_def]

/-- **Integration compression-ratio identities** (Section 5.2.4, Eq. 5.14):
$$e^{\phi^{\mathcal{P}}(\rho, \bm{P})} =
\frac{\kappa(\bm{P})}{\kappa(\bm{P}^\rho_{\mathcal{P}})} \cdot
\frac{\mathrm{Perp}(\rho \times \bm{P}^\rho_{\mathcal{P}})}{\mathrm{Perp}(\rho \times \bm{P})} =
\frac{\kappa(\bm{P})}{\kappa(\bm{P}^\rho_{\mathcal{P}})} \cdot
\frac{\mathrm{PP}(\rho, \bm{P}^\rho_{\mathcal{P}})}{\mathrm{PP}(\rho, \bm{P})}.$$ -/
theorem exp_partitionIntegration_eq [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X₁] [Nonempty X₂] {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    Real.exp (partitionIntegration ρ P) =
      (maxCalPartition P / maxCalPartition (partitionedMatrix ρ P)) *
        (perplexity (pathEnsemble ρ (partitionedMatrix ρ P)) /
          perplexity (pathEnsemble ρ P)) ∧
    Real.exp (partitionIntegration ρ P) =
      (maxCalPartition P / maxCalPartition (partitionedMatrix ρ P)) *
        (condPerplexity ρ (partitionedMatrix ρ P) / condPerplexity ρ P) := by
  have hP_part := isStochasticMatrix_partitionedMatrix hρ hP
  have h1 : Real.exp (partitionIntegration ρ P) =
      (maxCalPartition P / maxCalPartition (partitionedMatrix ρ P)) *
        (perplexity (pathEnsemble ρ (partitionedMatrix ρ P)) /
          perplexity (pathEnsemble ρ P)) := by
    rw [partitionIntegration_def, partitionedInfo_def, Real.exp_sub,
      exp_stochasticInfo_eq_maxCalPartition_div_perplexity ρ hP,
      exp_stochasticInfo_eq_maxCalPartition_div_perplexity ρ hP_part,
      div_div_eq_mul_div]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, perplexity_pathEnsemble_eq_mul hρ.nonneg hP_part,
    perplexity_pathEnsemble_eq_mul hρ.nonneg hP, mul_div_mul_left _ _ (perplexity_pos ρ).ne']

/-- **Positivity criterion for integration in conditional perplexity terms** (Section 5.2.4):
$$\phi^{\mathcal{P}}(\rho, \bm{P}) > 0 \iff
\frac{\mathrm{PP}(\rho, \bm{P}^\rho_{\mathcal{P}})}{\mathrm{PP}(\rho, \bm{P})} >
\frac{\kappa(\bm{P}^\rho_{\mathcal{P}})}{\kappa(\bm{P})}.$$ -/
theorem partitionIntegration_pos_iff_condPerplexity_div_gt
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Nonempty X₁] [Nonempty X₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    0 < partitionIntegration ρ P ↔
      maxCalPartition (partitionedMatrix ρ P) / maxCalPartition P <
        condPerplexity ρ (partitionedMatrix ρ P) / condPerplexity ρ P := by
  have hκ := maxCalPartition_pos P
  have hκ_part := maxCalPartition_pos (partitionedMatrix ρ P)
  have hPP : 0 < condPerplexity ρ P := Real.exp_pos _
  rw [← Real.exp_lt_exp, Real.exp_zero, (exp_partitionIntegration_eq hρ hP).2,
    div_mul_div_comm, one_lt_div (mul_pos hκ_part hPP), div_lt_div_iff₀ hκ hPP]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end PathSpaceCompression

/-! ### 5. Section 5.3: MaxCal Deviations as Free Energy -/

section MaxCalFreeEnergy

variable {X X₁ X₂ Y Y₁ Y₂ : Type*}

/-- The MaxCal internal energy function
$E_{\bm{P}}(x) = \log \kappa(\bm{P}) - h(x)$. -/
def maxCalInternalEnergy [Fintype X] [Fintype Y] (P : Matrix X Y ℝ) (x : X) : ℝ :=
  Real.log (maxCalPartition P) - rowCondEntropy P x

/-- Unfolding lemma for `maxCalInternalEnergy`. -/
lemma maxCalInternalEnergy_def [Fintype X] [Fintype Y] (P : Matrix X Y ℝ) (x : X) :
    maxCalInternalEnergy P x = Real.log (maxCalPartition P) - rowCondEntropy P x := by rfl

@[grind =]
lemma maxCalInternalEnergy_apply [Fintype X] [Fintype Y] (P : Matrix X Y ℝ) (x : X) :
    maxCalInternalEnergy P x = Real.log (maxCalPartition P) - rowCondEntropy P x := by rfl

/-- The MaxCal internal energy equals $-\log \mu_{\bm{P}}(x)$. -/
theorem maxCalInternalEnergy_eq_neg_log_maxCalInputDist [Fintype X] [Fintype Y] [Nonempty X]
    (P : Matrix X Y ℝ) (x : X) :
    maxCalInternalEnergy P x = -Real.log (maxCalInputDist P x) := by
  rw [maxCalInternalEnergy_def, log_maxCalInputDist P x]; ring

/-- The MaxCal Helmholtz free energy functional
$\mathcal{F}_{\bm{P}}[\rho] = \sum_{x \in X} \rho(x) E_{\bm{P}}(x) - \mathcal{H}(\rho)$. -/
def maxCalFreeEnergy [Fintype X] [Fintype Y] (P : Matrix X Y ℝ) (ρ : X → ℝ) : ℝ :=
  (∑ x : X, ρ x * maxCalInternalEnergy P x) - finiteShannonEntropy ρ

/-- Unfolding lemma for `maxCalFreeEnergy`. -/
lemma maxCalFreeEnergy_def [Fintype X] [Fintype Y] (P : Matrix X Y ℝ) (ρ : X → ℝ) :
    maxCalFreeEnergy P ρ =
      (∑ x : X, ρ x * maxCalInternalEnergy P x) - finiteShannonEntropy ρ := by rfl

/-- **MaxCal free energy equals stochastic information**:
$\mathcal{F}_{\bm{P}}[\rho] = \psi(\rho, \bm{P})$. -/
theorem maxCalFreeEnergy_eq_stochasticInfo [Fintype X] [Fintype Y] [Nonempty X]
    {ρ : X → ℝ} {P : Matrix X Y ℝ} (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    maxCalFreeEnergy P ρ = stochasticInfo ρ P := by
  rw [maxCalFreeEnergy_def, stochasticInfo_eq_log_sub hρ.nonneg hP, condPathEntropy_def]
  simp_rw [maxCalInternalEnergy_def, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hρ.sum_eq_one, one_mul]
  ring

/-- **Integration as a MaxCal free-energy difference** (Section 5.3, Eq. 5.16):
$\phi^{\mathcal{P}}(\rho, \bm{P}) =
\mathcal{F}_{\bm{P}}[\rho] - \mathcal{F}_{\bm{P}^\rho_{\mathcal{P}}}[\rho]$. -/
theorem partitionIntegration_eq_maxCalFreeEnergy_sub
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Nonempty X₁] [Nonempty X₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    partitionIntegration ρ P =
      maxCalFreeEnergy P ρ - maxCalFreeEnergy (partitionedMatrix ρ P) ρ := by
  have hP_part := isStochasticMatrix_partitionedMatrix hρ hP
  rw [maxCalFreeEnergy_eq_stochasticInfo hρ hP, maxCalFreeEnergy_eq_stochasticInfo hρ hP_part,
    partitionIntegration_def, partitionedInfo_def]

/-- The blanket-conditioned internal variational free energy functional
$$\mathcal{F}^{\mathrm{int}}[\rho \times \bm{P}_\gamma; \hat{p}(\gamma)] =
\mathbb{E}_{\rho \times \bm{P}_\gamma}[-\log(\hat{p}(\gamma)(\mu_{\bm{P}_\gamma} \times
\bm{P}_\gamma))] -
\mathbb{E}_{\rho \times \bm{P}_\gamma}[-\log(\rho \times \bm{P}_\gamma)]$$
(Section 5.3, Eq. 5.17). -/
def internalBlanketVFE [Fintype X] [Fintype Y] (P_γ : Matrix X Y ℝ) (p_γ : ℝ) (ρ : X → ℝ) : ℝ :=
  finiteCrossEntropy (pathEnsemble ρ P_γ)
    (fun xy ↦ p_γ * pathEnsemble (maxCalInputDist P_γ) P_γ xy) -
    finiteShannonEntropy (pathEnsemble ρ P_γ)

/-- Unfolding lemma for `internalBlanketVFE`. -/
lemma internalBlanketVFE_def [Fintype X] [Fintype Y]
    (P_γ : Matrix X Y ℝ) (p_γ : ℝ) (ρ : X → ℝ) :
    internalBlanketVFE P_γ p_γ ρ =
      finiteCrossEntropy (pathEnsemble ρ P_γ)
        (fun xy ↦ p_γ * pathEnsemble (maxCalInputDist P_γ) P_γ xy) -
        finiteShannonEntropy (pathEnsemble ρ P_γ) := by rfl

/-- **Blanket-conditioned internal variational free energy identity** (Section 5.3, Eq. 5.17):
for any input probability distribution $\rho$, blanket-conditioned row-stochastic transition matrix
$\bm{P}_\gamma$, and blanket trajectory probability $\hat{p}(\gamma) > 0$,
$\mathcal{F}^{\mathrm{int}}[\rho \times \bm{P}_\gamma; \hat{p}(\gamma)] =
\mathcal{F}_{\bm{P}_\gamma}[\rho] - \log \hat{p}(\gamma)$. -/
theorem internalBlanketVFE_eq_maxCalFreeEnergy_sub_log [Fintype X] [Fintype Y] [Nonempty X]
    {P_γ : Matrix X Y ℝ} {p_γ : ℝ} {ρ : X → ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P_γ) (hp_γ : 0 < p_γ) :
    internalBlanketVFE P_γ p_γ ρ = maxCalFreeEnergy P_γ ρ - Real.log p_γ := by
  rw [internalBlanketVFE_def, maxCalFreeEnergy_eq_stochasticInfo hρ hP,
    stochasticInfo_eq_crossEntropy_sub hρ hP, ← pathEntropy_def,
    pathEntropy_eq_add hρ.nonneg hP, finiteCrossEntropy_def, finiteCrossEntropy_def,
    condPathEntropy_def, Fintype.sum_prod_type]
  have hrow : ∀ x : X,
      (∑ y : Y, pathEnsemble ρ P_γ (x, y) *
        Real.log (p_γ * pathEnsemble (maxCalInputDist P_γ) P_γ (x, y))) =
      ρ x * Real.log p_γ + ρ x * Real.log (maxCalInputDist P_γ x) -
        ρ x * rowCondEntropy P_γ x := fun x ↦ by
    have hμ : maxCalInputDist P_γ x ≠ 0 := maxCalInputDist_ne_zero P_γ x
    have hterm : ∀ y : Y,
        ρ x * P_γ x y * Real.log (p_γ * (maxCalInputDist P_γ x * P_γ x y)) =
          (ρ x * Real.log p_γ) * P_γ x y +
            (ρ x * Real.log (maxCalInputDist P_γ x)) * P_γ x y +
            ρ x * (P_γ x y * Real.log (P_γ x y)) := fun y ↦ by
      by_cases hPxy : P_γ x y = 0
      · simp [hPxy]
      · rw [Real.log_mul hp_γ.ne' (mul_ne_zero hμ hPxy), Real.log_mul hμ hPxy]
        ring
    simp_rw [pathEnsemble_apply, hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hP.row_sum x, mul_one, mul_one, ← Finset.mul_sum, rowCondEntropy_def,
      finiteShannonEntropy_def]
    ring
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hρ.sum_eq_one, one_mul]
  ring

end MaxCalFreeEnergy

/-! ### 6. Section 5.4: Information at the Central Limit -/

section CentralLimitRegime

variable {X Y Z B B_y B_z : Type*}

/-- The quadratic precision-weighted prediction error $\epsilon^\top \Sigma^{-1} \epsilon$
associated with covariance matrix $\Sigma$ and error vector $\epsilon$. -/
def gaussianPrecisionQuadForm [Fintype X] [DecidableEq X]
    (S_mat : Matrix X X ℝ) (ε : X → ℝ) : ℝ :=
  dotProduct ε (S_mat⁻¹.mulVec ε)

/-- Unfolding lemma for `gaussianPrecisionQuadForm`. -/
lemma gaussianPrecisionQuadForm_def [Fintype X] [DecidableEq X]
    (S_mat : Matrix X X ℝ) (ε : X → ℝ) :
    gaussianPrecisionQuadForm S_mat ε = dotProduct ε (S_mat⁻¹.mulVec ε) := by rfl

/-- When covariance $\Sigma$ is positive definite, `gaussianPrecisionQuadForm Σ ε` is
nonnegative. -/
theorem gaussianPrecisionQuadForm_nonneg [Fintype X] [DecidableEq X]
    {S_mat : Matrix X X ℝ} (hS : S_mat.PosDef) (ε : X → ℝ) :
    0 ≤ gaussianPrecisionQuadForm S_mat ε := by
  have hinv : S_mat⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS
  rw [gaussianPrecisionQuadForm_def]
  simpa only [star_trivial] using hinv.posSemidef.dotProduct_mulVec_nonneg ε

/-- Normalized empirical state distribution
$\rho^T(x) = \frac{1}{T + 1} \sum_{t=0}^T \mathbf{1}\{\gamma_t = x\}$ along a $(T+1)$-step
trajectory $\gamma : \mathrm{Fin}(T + 1) \to X$ (`5_IIT_FEP.tex:689`). -/
def cltEmpiricalDist [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X) (x : X) : ℝ :=
  (∑ t : Fin (T + 1), if γ t = x then (1 : ℝ) else 0) / ((T : ℝ) + 1)

/-- Unfolding lemma for `cltEmpiricalDist`. -/
lemma cltEmpiricalDist_def [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X) (x : X) :
    cltEmpiricalDist T γ x =
      (∑ t : Fin (T + 1), if γ t = x then (1 : ℝ) else 0) / ((T : ℝ) + 1) := by rfl

/-- For every trajectory $\gamma : \mathrm{Fin}(T + 1) \to X$, `cltEmpiricalDist T γ` is a
probability distribution on $X$. -/
theorem isProbDist_cltEmpiricalDist [Fintype X] [DecidableEq X] (T : ℕ) (γ : Fin (T + 1) → X) :
    IsProbDist (cltEmpiricalDist T γ) := by
  have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num) hT.le, ?_⟩
  simp_rw [cltEmpiricalDist_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hpt : ∀ t : Fin (T + 1), (∑ x : X, if γ t = x then (1 : ℝ) else 0) = 1 := fun t ↦ by simp
  simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]
  exact div_self hT.ne'

/-- Asymptotic Gaussian CLT likelihood model
$\hat{p}_{\mathrm{clt}}(\rho) = \mathcal{N}(\rho; \pi, \frac{1}{T+1}\Sigma_x)$ on
$\mathbb{R}^{|X|}$ (`5_IIT_FEP.tex:691-710`). -/
def cltEmpiricalPdf [Fintype X] [DecidableEq X] (T : ℝ)
    (π : X → ℝ) (S_x : Matrix X X ℝ) (ρ : X → ℝ) : ℝ :=
  multivariateGaussianPDF π ((T + 1)⁻¹ • S_x) ρ

/-- Unfolding lemma for `cltEmpiricalPdf`. -/
lemma cltEmpiricalPdf_def [Fintype X] [DecidableEq X] (T : ℝ)
    (π : X → ℝ) (S_x : Matrix X X ℝ) (ρ : X → ℝ) :
    cltEmpiricalPdf T π S_x ρ = multivariateGaussianPDF π ((T + 1)⁻¹ • S_x) ρ := by rfl

/-- When $T + 1 > 0$ and $\Sigma_x$ is positive definite, `cltEmpiricalPdf T π S_x ρ > 0`. -/
theorem cltEmpiricalPdf_pos [Fintype X] [DecidableEq X] {T : ℝ} (hT : 0 < T + 1)
    (π : X → ℝ) {S_x : Matrix X X ℝ} (hS_x : S_x.PosDef) (ρ : X → ℝ) :
    0 < cltEmpiricalPdf T π S_x ρ :=
  multivariateGaussianPDF_pos π (hS_x.smul (inv_pos.mpr hT)) ρ

private lemma inv_smul_posDef [Fintype X] [DecidableEq X] {c : ℝ} (hc : c ≠ 0)
    {S : Matrix X X ℝ} (hS : S.PosDef) :
    (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ (IsUnit.mk0 S.det hS.det_pos.ne')]

private lemma multivariateGaussianPDF_zero_shift [Fintype X] [DecidableEq X]
    (μ : X → ℝ) (S : Matrix X X ℝ) (x : X → ℝ) :
    multivariateGaussianPDF 0 S (x - μ) = multivariateGaussianPDF μ S x := by
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ S) _,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ S) _]
  have h0 : WithLp.toLp 2 (0 : X → ℝ) = 0 := rfl
  have hsub : WithLp.toLp 2 (x - μ) = WithLp.toLp 2 x - WithLp.toLp 2 μ := rfl
  rw [h0, hsub, sub_zero]

/-- Block-diagonal concatenation $\mathrm{diag}(\Sigma_y, \Sigma_z)$ of two positive-definite
covariance matrices on $Y \oplus Z$ is positive definite. -/
theorem posDef_fromBlocks_zero [Finite Y] [Finite Z]
    {S_y : Matrix Y Y ℝ} {S_z : Matrix Z Z ℝ} (hS_y : S_y.PosDef) (hS_z : S_z.PosDef) :
    (Matrix.fromBlocks S_y 0 0 S_z).PosDef := by
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hS_y.isHermitian.eq, hS_z.isHermitian.eq]
  · let xL : Y → ℝ := fun y ↦ x (Sum.inl y)
    let xR : Z → ℝ := fun z ↦ x (Sum.inr z)
    have hL_row : ∀ y : Y,
        ((Matrix.fromBlocks S_y 0 0 S_z).mulVec x) (Sum.inl y) = (S_y.mulVec xL) y := fun y ↦ by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_sum_type]
      simp [Matrix.fromBlocks, xL]
    have hR_row : ∀ z : Z,
        ((Matrix.fromBlocks S_y 0 0 S_z).mulVec x) (Sum.inr z) = (S_z.mulVec xR) z := fun z ↦ by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_sum_type]
      simp [Matrix.fromBlocks, xR]
    have hquad :
        star x ⬝ᵥ ((Matrix.fromBlocks S_y 0 0 S_z) *ᵥ x) =
          star xL ⬝ᵥ (S_y *ᵥ xL) + star xR ⬝ᵥ (S_z *ᵥ xR) := by
      simp only [star_trivial]
      rw [dotProduct, Fintype.sum_sum_type]
      simp_rw [hL_row, hR_row]
      rfl
    rw [hquad]
    have hnnL : 0 ≤ star xL ⬝ᵥ (S_y *ᵥ xL) := hS_y.posSemidef.dotProduct_mulVec_nonneg xL
    have hnnR : 0 ≤ star xR ⬝ᵥ (S_z *ᵥ xR) := hS_z.posSemidef.dotProduct_mulVec_nonneg xR
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rcases i with y | z
    · have hneL : xL ≠ 0 := Function.ne_iff.mpr ⟨y, hi⟩
      linarith [hS_y.dotProduct_mulVec_pos hneL]
    · have hneR : xR ≠ 0 := Function.ne_iff.mpr ⟨z, hi⟩
      linarith [hS_z.dotProduct_mulVec_pos hneR]

/-- Inverse of a block-diagonal positive-definite matrix is block-diagonal. -/
theorem inv_fromBlocks_zero [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    {S_y : Matrix Y Y ℝ} {S_z : Matrix Z Z ℝ} (hS_y : S_y.PosDef) (hS_z : S_z.PosDef) :
    (Matrix.fromBlocks S_y 0 0 S_z)⁻¹ = Matrix.fromBlocks S_y⁻¹ 0 0 S_z⁻¹ := by
  rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff S_y 0 S_z (iff_of_true hS_y.isUnit hS_z.isUnit)]
  simp

/-- Precision quadratic form additivity across a block-diagonal positive-definite covariance
$\mathrm{diag}(\Sigma_y, \Sigma_z)$ on $Y \oplus Z$. -/
theorem gaussianPrecisionQuadForm_fromBlocks_zero [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] {S_y : Matrix Y Y ℝ} {S_z : Matrix Z Z ℝ}
    (hS_y : S_y.PosDef) (hS_z : S_z.PosDef) (ε_y : Y → ℝ) (ε_z : Z → ℝ) :
    gaussianPrecisionQuadForm (Matrix.fromBlocks S_y 0 0 S_z) (Sum.elim ε_y ε_z) =
      gaussianPrecisionQuadForm S_y ε_y + gaussianPrecisionQuadForm S_z ε_z := by
  rw [gaussianPrecisionQuadForm_def, inv_fromBlocks_zero hS_y hS_z]
  have hL : ∀ y : Y,
      ((Matrix.fromBlocks S_y⁻¹ 0 0 S_z⁻¹).mulVec (Sum.elim ε_y ε_z)) (Sum.inl y) =
        (S_y⁻¹.mulVec ε_y) y := fun y ↦ by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.fromBlocks]
  have hR : ∀ z : Z,
      ((Matrix.fromBlocks S_y⁻¹ 0 0 S_z⁻¹).mulVec (Sum.elim ε_y ε_z)) (Sum.inr z) =
        (S_z⁻¹.mulVec ε_z) z := fun z ↦ by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.fromBlocks]
  rw [dotProduct, Fintype.sum_sum_type]
  simp_rw [Sum.elim_inl, Sum.elim_inr, hL, hR]
  rfl

/-- Exact multivariate Gaussian negative log-density $-\log \mathcal{N}(\rho^T; \pi,
\frac{1}{T+1}\Sigma_x)$ from `5_IIT_FEP.tex:710`, derived from `multivariateGaussianPDF`. -/
def cltInfoGaussian [Fintype X] [DecidableEq X] (T : ℝ)
    (S_x : Matrix X X ℝ) (ε_x : X → ℝ) : ℝ :=
  -Real.log (multivariateGaussianPDF 0 ((T + 1)⁻¹ • S_x) ε_x)

/-- Unfolding lemma for `cltInfoGaussian`. -/
lemma cltInfoGaussian_def [Fintype X] [DecidableEq X] (T : ℝ)
    (S_x : Matrix X X ℝ) (ε_x : X → ℝ) :
    cltInfoGaussian T S_x ε_x =
      -Real.log (multivariateGaussianPDF 0 ((T + 1)⁻¹ • S_x) ε_x) := by rfl

/-- Connection between `cltInfoGaussian` and `-Real.log (cltEmpiricalPdf T π S_x ρ)` for
error vector $\epsilon_x = \rho - \pi$ (`5_IIT_FEP.tex:710, 743`). -/
theorem cltInfoGaussian_sub_eq_neg_log_cltEmpiricalPdf [Fintype X] [DecidableEq X]
    (T : ℝ) (π : X → ℝ) (S_x : Matrix X X ℝ) (ρ : X → ℝ) :
    cltInfoGaussian T S_x (ρ - π) = -Real.log (cltEmpiricalPdf T π S_x ρ) := by
  rw [cltInfoGaussian_def, cltEmpiricalPdf_def, multivariateGaussianPDF_zero_shift]

/-- Expansion of `cltInfoGaussian` under $T + 1 > 0$ and $\Sigma_x \succ 0$:
$$\psi_{\mathrm{clt}}^{\mathrm{gauss}} = \frac{|X|}{2}\log(2\pi) +
\frac{1}{2}\log|\Sigma_x| - \frac{|X|}{2}\log(T+1) +
\frac{T+1}{2}\epsilon_x^\top \Sigma_x^{-1} \epsilon_x.$$ -/
theorem cltInfoGaussian_eq [Fintype X] [DecidableEq X] {T : ℝ} (hT : 0 < T + 1)
    {S_x : Matrix X X ℝ} (hS_x : S_x.PosDef) (ε_x : X → ℝ) :
    cltInfoGaussian T S_x ε_x =
      ((Fintype.card X : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / 2) * Real.log S_x.det -
        ((Fintype.card X : ℝ) / 2) * Real.log (T + 1) +
        ((T + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x := by
  have hinv_pos : 0 < (T + 1)⁻¹ := inv_pos.mpr hT
  have hS_smul : ((T + 1)⁻¹ • S_x).PosDef := hS_x.smul hinv_pos
  have hpow_pos : 0 < (T + 1)⁻¹ ^ Fintype.card X := pow_pos hinv_pos _
  have hinv_eq : ((T + 1)⁻¹ • S_x)⁻¹ = (T + 1) • S_x⁻¹ := by
    rw [inv_smul_posDef hinv_pos.ne' hS_x, inv_inv]
  have hquad :
      dotProduct (ε_x - 0) (((T + 1)⁻¹ • S_x)⁻¹.mulVec (ε_x - 0)) =
        (T + 1) * gaussianPrecisionQuadForm S_x ε_x := by
    rw [sub_zero, hinv_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      gaussianPrecisionQuadForm_def]
  rw [cltInfoGaussian_def, neg_log_multivariateGaussianPDF 0 hS_smul ε_x, hquad,
    Matrix.det_smul, Real.log_mul hpow_pos.ne' hS_x.det_pos.ne', Real.log_pow, Real.log_inv]
  ring

/-- Exact Gaussian CLT Variational Free Energy
$-\log\bigl(\mathcal{N}(\rho^T; \pi, \frac{1}{T+1}\Sigma_x)
\mathcal{N}(b; f(\rho^T), \Sigma_b)\bigr)$ from `5_IIT_FEP.tex:710`, derived from
`multivariateGaussianPDF`. -/
def cltVFEGaussian [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (T : ℝ) (S_x : Matrix X X ℝ) (S_b : Matrix B B ℝ) (ε_x : X → ℝ) (ε_b : B → ℝ) : ℝ :=
  -Real.log (multivariateGaussianPDF 0 ((T + 1)⁻¹ • S_x) ε_x *
    multivariateGaussianPDF 0 S_b ε_b)

/-- Unfolding lemma for `cltVFEGaussian`. -/
lemma cltVFEGaussian_def [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (T : ℝ) (S_x : Matrix X X ℝ) (S_b : Matrix B B ℝ) (ε_x : X → ℝ) (ε_b : B → ℝ) :
    cltVFEGaussian T S_x S_b ε_x ε_b =
      -Real.log (multivariateGaussianPDF 0 ((T + 1)⁻¹ • S_x) ε_x *
        multivariateGaussianPDF 0 S_b ε_b) := by rfl

/-- Exact decomposition $\mathcal{F}^{\mathrm{clt, gauss}}_V = \psi_{\mathrm{clt}}^{\mathrm{gauss}}
+ \frac{1}{2}\epsilon_b^\top \Sigma_b^{-1} \epsilon_b + \frac{1}{2}\log|\Sigma_b| +
\frac{|B|}{2}\log(2\pi)$ under $T + 1 > 0$ and $\Sigma_x, \Sigma_b \succ 0$. -/
theorem cltVFEGaussian_eq_cltInfoGaussian_add [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] {T : ℝ} (hT : 0 < T + 1)
    {S_x : Matrix X X ℝ} (hS_x : S_x.PosDef) {S_b : Matrix B B ℝ} (hS_b : S_b.PosDef)
    (ε_x : X → ℝ) (ε_b : B → ℝ) :
    cltVFEGaussian T S_x S_b ε_x ε_b =
      cltInfoGaussian T S_x ε_x +
        (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
        (1 / 2) * Real.log S_b.det +
        ((Fintype.card B : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have hx_pos := multivariateGaussianPDF_pos 0 (hS_x.smul (inv_pos.mpr hT)) ε_x
  have hb_pos := multivariateGaussianPDF_pos 0 hS_b ε_b
  rw [cltVFEGaussian_def, Real.log_mul hx_pos.ne' hb_pos.ne', neg_add, ← cltInfoGaussian_def,
    ← gaussianLayerNLL_def, gaussianLayerNLL_eq hS_b ε_b, gaussianPrecisionQuadForm_def]
  ring

/-- Exact Gaussian CLT integration $\phi^{\mathcal{P}, \mathrm{gauss}}_{\mathrm{clt}} =
\psi_{\mathrm{clt}}^{\mathrm{gauss}}(\Sigma_x, \epsilon_x) -
\psi_{\mathrm{clt}}^{\mathrm{gauss}}(\Sigma^{\rho}_{\mathcal{P}}, \epsilon^{\mathcal{P}}_x)$,
where the $(T+1)^{-|X|}$ scaling cancels between full and partitioned terms. -/
def cltIntegrationGaussian [Fintype X] [DecidableEq X] (T : ℝ)
    (S_x S_part : Matrix X X ℝ) (ε_x ε_part : X → ℝ) : ℝ :=
  cltInfoGaussian T S_x ε_x - cltInfoGaussian T S_part ε_part

/-- Unfolding lemma for `cltIntegrationGaussian`. -/
lemma cltIntegrationGaussian_def [Fintype X] [DecidableEq X] (T : ℝ)
    (S_x S_part : Matrix X X ℝ) (ε_x ε_part : X → ℝ) :
    cltIntegrationGaussian T S_x S_part ε_x ε_part =
      cltInfoGaussian T S_x ε_x - cltInfoGaussian T S_part ε_part := by rfl

/-- Closed-form expression for `cltIntegrationGaussian` under $T + 1 > 0$ and
$\Sigma_x, \Sigma^{\rho}_{\mathcal{P}} \succ 0$:
$$\phi^{\mathcal{P}, \mathrm{gauss}}_{\mathrm{clt}} =
\frac{1}{2}\log|\Sigma_x (\Sigma^{\rho}_{\mathcal{P}})^{-1}| +
\frac{T+1}{2}\left(\epsilon_x^\top \Sigma_x^{-1} \epsilon_x -
(\epsilon^{\mathcal{P}}_x)^\top (\Sigma^{\rho}_{\mathcal{P}})^{-1}
\epsilon^{\mathcal{P}}_x\right).$$ -/
theorem cltIntegrationGaussian_eq [Fintype X] [DecidableEq X] {T : ℝ} (hT : 0 < T + 1)
    {S_x S_part : Matrix X X ℝ} (hS_x : S_x.PosDef) (hS_part : S_part.PosDef)
    (ε_x ε_part : X → ℝ) :
    cltIntegrationGaussian T S_x S_part ε_x ε_part =
      (1 / 2) * Real.log (S_x * S_part⁻¹).det +
        ((T + 1) / 2) *
          (gaussianPrecisionQuadForm S_x ε_x - gaussianPrecisionQuadForm S_part ε_part) := by
  rw [cltIntegrationGaussian_def, cltInfoGaussian_eq hT hS_x, cltInfoGaussian_eq hT hS_part,
    Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv,
    Real.log_div hS_x.det_pos.ne' hS_part.det_pos.ne']
  ring

/-- Additivity of `cltInfoGaussian` across a block-diagonal partitioned covariance
$\Sigma^{\rho}_{\mathcal{P}} = \mathrm{diag}(\Sigma_y, \Sigma_z)$ on $Y \oplus Z$
(`5_IIT_FEP.tex:778`). -/
theorem cltInfoGaussian_fromBlocks_zero [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    {T : ℝ} (hT : 0 < T + 1) {S_y : Matrix Y Y ℝ} {S_z : Matrix Z Z ℝ}
    (hS_y : S_y.PosDef) (hS_z : S_z.PosDef) (ε_y : Y → ℝ) (ε_z : Z → ℝ) :
    cltInfoGaussian T (Matrix.fromBlocks S_y 0 0 S_z) (Sum.elim ε_y ε_z) =
      cltInfoGaussian T S_y ε_y + cltInfoGaussian T S_z ε_z := by
  have hS_part := posDef_fromBlocks_zero hS_y hS_z
  rw [cltInfoGaussian_eq hT hS_part, cltInfoGaussian_eq hT hS_y, cltInfoGaussian_eq hT hS_z,
    Matrix.det_fromBlocks_zero₂₁, Real.log_mul hS_y.det_pos.ne' hS_z.det_pos.ne',
    gaussianPrecisionQuadForm_fromBlocks_zero hS_y hS_z, Fintype.card_sum, Nat.cast_add]
  ring

/-- **Partitioned CLT Variational Free Energy difference identity** (`\label{freeEn_diff_clt_psi}`,
`5_IIT_FEP.tex:778-825`): on partitioned state space $X = Y \oplus Z$ with block-diagonal
partitioned covariance $\Sigma^{\rho}_{\mathcal{P}} = \mathrm{diag}(\Sigma_y, \Sigma_z)$ and
error $\epsilon^{\mathcal{P}}_x = \mathrm{Sum.elim}\;\epsilon_y\;\epsilon_z$, the Gaussian VFE
difference $\mathcal{F}^{\mathrm{clt, gauss}}_V(Y \oplus Z, B) -
\mathcal{F}^{\mathrm{clt, gauss}}_V(Y, B_y) - \mathcal{F}^{\mathrm{clt, gauss}}_V(Z, B_z)$
decomposes into `cltIntegrationGaussian` plus the blanket prediction error, log-determinant, and
dimension differences (with no auxiliary hypothesis on `cltInfo`). -/
theorem cltVFE_sub_partition_eq [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    [Fintype B] [DecidableEq B] [Fintype B_y] [DecidableEq B_y]
    [Fintype B_z] [DecidableEq B_z] {T : ℝ} (hT : 0 < T + 1)
    {S_x : Matrix (Y ⊕ Z) (Y ⊕ Z) ℝ} {S_y : Matrix Y Y ℝ} {S_z : Matrix Z Z ℝ}
    {S_b : Matrix B B ℝ} {S_by : Matrix B_y B_y ℝ} {S_bz : Matrix B_z B_z ℝ}
    (hS_x : S_x.PosDef) (hS_y : S_y.PosDef) (hS_z : S_z.PosDef)
    (hS_b : S_b.PosDef) (hS_by : S_by.PosDef) (hS_bz : S_bz.PosDef)
    (ε_x : Y ⊕ Z → ℝ) (ε_y : Y → ℝ) (ε_z : Z → ℝ)
    (ε_b : B → ℝ) (ε_by : B_y → ℝ) (ε_bz : B_z → ℝ) :
    cltVFEGaussian T S_x S_b ε_x ε_b -
      cltVFEGaussian T S_y S_by ε_y ε_by -
      cltVFEGaussian T S_z S_bz ε_z ε_bz =
      cltIntegrationGaussian T S_x (Matrix.fromBlocks S_y 0 0 S_z) ε_x (Sum.elim ε_y ε_z) +
        (1 / 2) * (gaussianPrecisionQuadForm S_b ε_b -
          gaussianPrecisionQuadForm S_by ε_by - gaussianPrecisionQuadForm S_bz ε_bz) +
        (1 / 2) * (Real.log S_b.det - Real.log S_by.det - Real.log S_bz.det) +
        (1 / 2) * ((Fintype.card B : ℝ) - (Fintype.card B_y : ℝ) - (Fintype.card B_z : ℝ)) *
          Real.log (2 * Real.pi) := by
  rw [cltVFEGaussian_eq_cltInfoGaussian_add hT hS_x hS_b ε_x ε_b,
    cltVFEGaussian_eq_cltInfoGaussian_add hT hS_y hS_by ε_y ε_by,
    cltVFEGaussian_eq_cltInfoGaussian_add hT hS_z hS_bz ε_z ε_bz,
    cltIntegrationGaussian_def, cltInfoGaussian_fromBlocks_zero hT hS_y hS_z ε_y ε_z]
  ring

/-- Central-limit (CLT) information literal Eq. `\label{info_clt}` (`5_IIT_FEP.tex:760`):
$$\psi_{\mathrm{clt}}(\delta(\rho)) = \frac{|X|}{2}\log(2\pi) + \frac{1}{2(T+1)}\log|\Sigma_x| +
\frac{T+1}{2}\epsilon_x^\top \Sigma_x^{-1} \epsilon_x.$$
See `cltInfoGaussian` for the exact Gaussian negative log-density
$-\log \mathcal{N}(\rho^T; \pi, \frac{1}{T+1}\Sigma_x)$ and `Errata.lean` for the determinant
exponent comparison. -/
def cltInfo [Fintype X] [DecidableEq X] (T : ℝ) (S_x : Matrix X X ℝ) (ε_x : X → ℝ) : ℝ :=
  ((Fintype.card X : ℝ) / 2) * Real.log (2 * Real.pi) +
    (1 / (2 * (T + 1))) * Real.log S_x.det +
    ((T + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x

/-- Unfolding lemma for `cltInfo`. -/
lemma cltInfo_def [Fintype X] [DecidableEq X] (T : ℝ) (S_x : Matrix X X ℝ) (ε_x : X → ℝ) :
    cltInfo T S_x ε_x =
      ((Fintype.card X : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / (2 * (T + 1))) * Real.log S_x.det +
        ((T + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x := by rfl

/-- Central-limit VFE functional matching literal Eq. `\label{freeEn_clt_psi}`
(`5_IIT_FEP.tex:808`) and `\label{info_clt}` (`5_IIT_FEP.tex:760`). See `cltVFELiteral` for
`\label{freeEn_clt}` (`5_IIT_FEP.tex:729`) and `cltVFEGaussian` for exact Gaussian NLL. -/
def cltVFE [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (T : ℝ) (S_x : Matrix X X ℝ) (S_b : Matrix B B ℝ) (ε_x : X → ℝ) (ε_b : B → ℝ) : ℝ :=
  (((Fintype.card X : ℝ) + (Fintype.card B : ℝ)) / 2) * Real.log (2 * Real.pi) +
    (1 / 2) * Real.log S_b.det +
    (1 / (2 * (T + 1))) * Real.log S_x.det +
    (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
    ((T + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x

/-- Unfolding lemma for `cltVFE`. -/
lemma cltVFE_def [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (T : ℝ) (S_x : Matrix X X ℝ) (S_b : Matrix B B ℝ) (ε_x : X → ℝ) (ε_b : B → ℝ) :
    cltVFE T S_x S_b ε_x ε_b =
      (((Fintype.card X : ℝ) + (Fintype.card B : ℝ)) / 2) * Real.log (2 * Real.pi) +
        (1 / 2) * Real.log S_b.det +
        (1 / (2 * (T + 1))) * Real.log S_x.det +
        (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
        ((T + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x := by rfl

/-- Literal Eq. (`\label{freeEn_clt}`, `5_IIT_FEP.tex:729`) with determinant factor
$\frac{1}{2}\log\lvert \Sigma_b \Sigma_x^{(T+1)}\rvert =
\frac{1}{2}\log(|\Sigma_b| \cdot |\Sigma_x|^{T+1})$. -/
def cltVFELiteral [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (T : ℕ) (S_x : Matrix X X ℝ) (S_b : Matrix B B ℝ) (ε_x : X → ℝ) (ε_b : B → ℝ) : ℝ :=
  (((Fintype.card X : ℝ) + (Fintype.card B : ℝ)) / 2) * Real.log (2 * Real.pi) +
    (1 / 2) * Real.log (S_b.det * S_x.det ^ (T + 1)) +
    (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
    (((T : ℝ) + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x

/-- Unfolding lemma for `cltVFELiteral`. -/
lemma cltVFELiteral_def [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (T : ℕ) (S_x : Matrix X X ℝ) (S_b : Matrix B B ℝ) (ε_x : X → ℝ) (ε_b : B → ℝ) :
    cltVFELiteral T S_x S_b ε_x ε_b =
      (((Fintype.card X : ℝ) + (Fintype.card B : ℝ)) / 2) * Real.log (2 * Real.pi) +
        (1 / 2) * Real.log (S_b.det * S_x.det ^ (T + 1)) +
        (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
        (((T : ℝ) + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x := by rfl

/-- **CLT VFE decomposition for literal `\label{freeEn_clt_psi}`** under $T + 1 > 0$ and
$\Sigma_x, \Sigma_b \succ 0$. -/
theorem cltVFE_eq_cltInfo_add [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    {T : ℝ} (hT : 0 < T + 1) {S_x : Matrix X X ℝ} (hS_x : S_x.PosDef)
    {S_b : Matrix B B ℝ} (hS_b : S_b.PosDef) (ε_x : X → ℝ) (ε_b : B → ℝ) :
    cltVFE T S_x S_b ε_x ε_b =
      cltInfo T S_x ε_x +
        (1 / 2) * gaussianPrecisionQuadForm S_b ε_b +
        (1 / 2) * Real.log S_b.det +
        ((Fintype.card B : ℝ) / 2) * Real.log (2 * Real.pi) ∧
      0 ≤ ((T + 1) / 2) * gaussianPrecisionQuadForm S_x ε_x ∧
      0 ≤ (1 / 2) * gaussianPrecisionQuadForm S_b ε_b := by
  refine ⟨by rw [cltVFE_def, cltInfo_def]; ring, ?_, ?_⟩
  · exact mul_nonneg (div_nonneg hT.le (by norm_num))
      (gaussianPrecisionQuadForm_nonneg hS_x ε_x)
  · exact mul_nonneg (by norm_num) (gaussianPrecisionQuadForm_nonneg hS_b ε_b)

/-- Central-limit integration $\phi^{\mathcal{P}}_{\mathrm{clt}} =
\psi_{\mathrm{clt}} - \psi^{\mathcal{P}}_{\mathrm{clt}}$ for literal Eq. `\label{integration_clt}`
(`5_IIT_FEP.tex:781-801`). -/
def cltIntegration [Fintype X] [DecidableEq X] (T : ℝ)
    (S_x S_part : Matrix X X ℝ) (ε_x ε_part : X → ℝ) : ℝ :=
  cltInfo T S_x ε_x - cltInfo T S_part ε_part

/-- Unfolding lemma for `cltIntegration`. -/
lemma cltIntegration_def [Fintype X] [DecidableEq X] (T : ℝ)
    (S_x S_part : Matrix X X ℝ) (ε_x ε_part : X → ℝ) :
    cltIntegration T S_x S_part ε_x ε_part =
      cltInfo T S_x ε_x - cltInfo T S_part ε_part := by rfl

/-- Explicit formula for `cltIntegration` under $T + 1 > 0$ and positive-definite covariances
$\Sigma_x, \Sigma^{\rho}_{\mathcal{P}} \succ 0$, together with its
exact relation to `cltIntegrationGaussian`. -/
theorem cltIntegration_eq [Fintype X] [DecidableEq X] {T : ℝ} (hT : 0 < T + 1)
    {S_x S_part : Matrix X X ℝ} (hS_x : S_x.PosDef) (hS_part : S_part.PosDef)
    (ε_x ε_part : X → ℝ) :
    cltIntegration T S_x S_part ε_x ε_part =
      (1 / (2 * (T + 1))) * Real.log (S_x * S_part⁻¹).det +
        ((T + 1) / 2) *
          (gaussianPrecisionQuadForm S_x ε_x - gaussianPrecisionQuadForm S_part ε_part) ∧
      cltIntegration T S_x S_part ε_x ε_part =
        cltIntegrationGaussian T S_x S_part ε_x ε_part -
          (T / (2 * (T + 1))) * Real.log (S_x * S_part⁻¹).det := by
  have hmain :
      cltIntegration T S_x S_part ε_x ε_part =
        (1 / (2 * (T + 1))) * Real.log (S_x * S_part⁻¹).det +
          ((T + 1) / 2) *
            (gaussianPrecisionQuadForm S_x ε_x - gaussianPrecisionQuadForm S_part ε_part) := by
    rw [cltIntegration_def, cltInfo_def, cltInfo_def, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', ← div_eq_mul_inv, Real.log_div hS_x.det_pos.ne' hS_part.det_pos.ne']
    ring
  refine ⟨hmain, ?_⟩
  rw [hmain, cltIntegrationGaussian_eq hT hS_x hS_part ε_x ε_part]
  have hT1 : T + 1 ≠ 0 := hT.ne'
  field_simp [hT1]
  ring

end CentralLimitRegime

end Papers.arxiv_2605_12536

end
