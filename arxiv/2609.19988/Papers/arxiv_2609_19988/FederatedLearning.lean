module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yaiza Bermudez, Samir M. Perlaza, and
Iñaki Esnaola, "Equivalence Between Nested Gibbs Measures and Log-Linear Combinations of Gibbs
Measures", arXiv:2609.19988 (v1), https://arxiv.org/abs/2609.19988v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_19988.LogLinear

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# One-Shot Federated Learning via Log-Linear Combinations of Gibbs Measures (`arXiv:2609.19988v1`)

Formalization of Section 4 (`Applications in One-Shot Federated Learning`: aggregated dataset
$\mathbf{z}_0$, empirical risk $\mathsf{L}_m$, $K$-client normalized log-linear combinations,
Gibbs representation, variational minimization, general ratio theorem $\alpha_k / \lambda_k =
n_k / (n_0 \lambda_0)$, Corollary 2, and a real-line quadratic-loss witness) of Bermudez,
Perlaza, and Esnaola (`arXiv:2609.19988v1`).

## Main declarations

- **Aggregated datasets and empirical risk**:
  - `Papers.arxiv_2609_19988.aggregateDataset`,
    `Papers.arxiv_2609_19988.aggregateDataset_def`,
    `Papers.arxiv_2609_19988.aggregateDataset_apply`,
    `Papers.arxiv_2609_19988.sum_aggregateDataset`.
  - `Papers.arxiv_2609_19988.empiricalRisk`,
    `Papers.arxiv_2609_19988.empiricalRisk_def`,
    `Papers.arxiv_2609_19988.empiricalRisk_apply`,
    `Papers.arxiv_2609_19988.empiricalRisk_nonneg`,
    `Papers.arxiv_2609_19988.measurable_empiricalRisk`,
    `Papers.arxiv_2609_19988.sum_mul_empiricalRisk_eq`,
    `Papers.arxiv_2609_19988.empiricalRisk_aggregateDataset`.
- **$K$-client normalized log-linear combination and effective objective**:
  - `Papers.arxiv_2609_19988.logLinearPartitionFamily`,
    `Papers.arxiv_2609_19988.logLinearPartitionFamily_def`,
    `Papers.arxiv_2609_19988.logLinearPartitionFamily_of_not_ae_pos`,
    `Papers.arxiv_2609_19988.logLinearPartitionFamily_nonneg`,
    `Papers.arxiv_2609_19988.logLinearPartitionFamily_of_not_integrable`,
    `Papers.arxiv_2609_19988.ae_pos_rnDeriv_of_logLinearPartitionFamily_pos`.
  - `Papers.arxiv_2609_19988.logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_def`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_of_not_ae_pos`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_absolutelyContinuous`,
    `Papers.arxiv_2609_19988.isProbabilityMeasure_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.rnDeriv_logLinearCombinationFamily_self`,
    `Papers.arxiv_2609_19988.support_logLinearCombinationFamily_eq`.
  - `Papers.arxiv_2609_19988.IsLogLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLogLinearCombinationFamily_def`,
    `Papers.arxiv_2609_19988.isLogLinearCombinationFamily_iff`,
    `Papers.arxiv_2609_19988.IsLogLinearCombinationFamily.ae_pos_rnDeriv_of_neg`,
    `Papers.arxiv_2609_19988.IsLogLinearCombinationFamily.ref_absolutelyContinuous_client_of_neg`,
    `Papers.arxiv_2609_19988.isLogLinearCombinationFamily_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLogLinearCombinationFamily_iff_eq_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.IsLogLinearCombinationFamily.unique`,
    `Papers.arxiv_2609_19988.IsLogLinearCombinationFamily.ae_support_rnDeriv_eq`.
  - `Papers.arxiv_2609_19988.logLinearPartitionFamily_two_eq`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_two_eq`,
    `Papers.arxiv_2609_19988.isLogLinearCombinationFamily_two_iff`.
  - `Papers.arxiv_2609_19988.federatedEffectiveObjective`,
    `Papers.arxiv_2609_19988.federatedEffectiveObjective_def`,
    `Papers.arxiv_2609_19988.federatedEffectiveObjective_apply`,
    `Papers.arxiv_2609_19988.measurable_federatedEffectiveObjective`.
- **Gibbs representation and variational minimization**:
  - `Papers.arxiv_2609_19988.integrable_rnDeriv_prod_rpow_iff_integrable_exp`,
    `Papers.arxiv_2609_19988.logLinearPartitionFamily_pos_iff`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.rnDeriv_logLinearCombinationFamily_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.ae_support_rnDeriv_logLinearCombinationFamily_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_of_isLogLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLogLinearCombinationFamily_gibbsMeasure`,
    `Papers.arxiv_2609_19988.klDiv_logLinearCombinationFamily_gibbsMeasure_eq_zero`.
  - `Papers.arxiv_2609_19988.isGibbsMinimizer_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_iff_eq_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_klDiv_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_toReal_klDiv_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.federated_integrable_of_bounded_loss`.
- **General ratio theorem and Corollary 2**:
  - `Papers.arxiv_2609_19988.federatedEffectiveObjective_eq_of_ratio`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_eq_centralized_of_ratio`,
    `Papers.arxiv_2609_19988.rnDeriv_logLinearCombinationFamily_eq_centralized_of_ratio`,
  `Papers.arxiv_2609_19988.ae_support_rnDeriv_logLinearCombinationFamily_eq_centralized_of_ratio`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_logLinearCombinationFamily_centralized_of_ratio`,
    `Papers.arxiv_2609_19988.klDiv_logLinearCombinationFamily_centralized_eq_zero_of_ratio`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_centralized_of_ratio`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_centralized_of_ratio`.
  - `Papers.arxiv_2609_19988.logLinearCombinationFamily_eq_centralized`,
    `Papers.arxiv_2609_19988.rnDeriv_logLinearCombinationFamily_eq_centralized`,
    `Papers.arxiv_2609_19988.ae_support_rnDeriv_logLinearCombinationFamily_eq_centralized`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_logLinearCombinationFamily_centralized`,
    `Papers.arxiv_2609_19988.klDiv_logLinearCombinationFamily_centralized_eq_zero`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_centralized`.
  (Concrete real-line witnesses and negative exponent-domain checks live in
  `Papers/arxiv_2609_19988/FederatedLearningWitnesses.lean`.)

## Source correspondence

- Section 4 in `ArXiv_BERMUDEZ_ITW2026.tex`:
  - Datasets and empirical risk: `Papers.arxiv_2609_19988.aggregateDataset`,
    `Papers.arxiv_2609_19988.empiricalRisk`,
    `Papers.arxiv_2609_19988.empiricalRisk_aggregateDataset`.
  - $K$-client aggregation:
    `Papers.arxiv_2609_19988.logLinearPartitionFamily`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.IsLogLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.federatedEffectiveObjective`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_logLinearCombinationFamily`.
  - Variational minimization:
    `Papers.arxiv_2609_19988.isGibbsMinimizer_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_klDiv_logLinearCombinationFamily`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_toReal_klDiv_logLinearCombinationFamily`.
  - Corollary 2 and general ratio condition:
    `Papers.arxiv_2609_19988.federatedEffectiveObjective_eq_of_ratio`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_eq_centralized_of_ratio`,
    `Papers.arxiv_2609_19988.logLinearCombinationFamily_eq_centralized`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_centralized`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2609_19988

open MeasureTheory

/-! ### Aggregated datasets and empirical risk -/

section DatasetsAndRisk

/-- Concatenation of $K$ local training datasets $\mathbf{z}_1, \ldots, \mathbf{z}_K$ of lengths
$n_1, \ldots, n_K$ into a single dataset $\mathbf{z}_0$ of length $n_0 = \sum_k n_k$. -/
def aggregateDataset {K : ℕ} {n : Fin K → ℕ} {Z : Type*} (z : ∀ k : Fin K, Fin (n k) → Z) :
    Fin (∑ k, n k) → Z :=
  fun idx ↦ let p := finSigmaFinEquiv.symm idx; z p.1 p.2

/-- Defining formula for `Papers.arxiv_2609_19988.aggregateDataset`. -/
theorem aggregateDataset_def {K : ℕ} {n : Fin K → ℕ} {Z : Type*}
    (z : ∀ k : Fin K, Fin (n k) → Z) :
    aggregateDataset z = fun idx ↦ let p := finSigmaFinEquiv.symm idx; z p.1 p.2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_19988.aggregateDataset`. -/
@[simp, grind =]
theorem aggregateDataset_apply {K : ℕ} {n : Fin K → ℕ} {Z : Type*}
    (z : ∀ k : Fin K, Fin (n k) → Z) (idx : Fin (∑ k, n k)) :
    aggregateDataset z idx = z (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 :=
  rfl

/-- Summing any map over the aggregated dataset decomposes into the double sum over clients and
local data points. -/
theorem sum_aggregateDataset {K : ℕ} {n : Fin K → ℕ} {Z β : Type*} [AddCommMonoid β]
    (z : ∀ k : Fin K, Fin (n k) → Z) (f : Z → β) :
    ∑ idx : Fin (∑ k, n k), f (aggregateDataset z idx) =
      ∑ k : Fin K, ∑ i : Fin (n k), f (z k i) := by
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [aggregateDataset_apply]
  rw [Equiv.symm_apply_apply]

/-- The **empirical risk** $\mathsf{L}_m(\mathbf{z}, \theta) = \frac{1}{m} \sum_{i=1}^m
\ell(x_i, y_i, \theta)$ induced by $\theta \in M$ on an $m$-length dataset $\mathbf{z}$. -/
noncomputable def empiricalRisk {X Y M : Type*} (m : ℕ) (loss : (X × Y) × M → ℝ)
    (p : (Fin m → X × Y) × M) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, loss (p.1 i, p.2)

/-- Defining formula for `Papers.arxiv_2609_19988.empiricalRisk`. -/
theorem empiricalRisk_def {X Y M : Type*} (m : ℕ) (loss : (X × Y) × M → ℝ) :
    empiricalRisk m loss = fun p : (Fin m → X × Y) × M ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, loss (p.1 i, p.2) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_19988.empiricalRisk`. -/
@[simp, grind =]
theorem empiricalRisk_apply {X Y M : Type*} (m : ℕ) (loss : (X × Y) × M → ℝ)
    (p : (Fin m → X × Y) × M) :
    empiricalRisk m loss p = (m : ℝ)⁻¹ * ∑ i : Fin m, loss (p.1 i, p.2) :=
  rfl

/-- Nonnegativity of the empirical risk whenever the pointwise loss is nonnegative. -/
theorem empiricalRisk_nonneg {X Y M : Type*} {m : ℕ} {loss : (X × Y) × M → ℝ}
    (hloss : ∀ q, 0 ≤ loss q) (p : (Fin m → X × Y) × M) : 0 ≤ empiricalRisk m loss p := by
  rw [empiricalRisk_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun i _ ↦ hloss (p.1 i, p.2))

/-- Joint measurability of `empiricalRisk m loss` when `loss` is measurable. -/
@[fun_prop]
theorem measurable_empiricalRisk {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] (m : ℕ) {loss : (X × Y) × M → ℝ} (hloss : Measurable loss) :
    Measurable (empiricalRisk m loss) := by
  rw [empiricalRisk_def]; fun_prop

/-- Scaling the empirical risk by the sample size $m$ recovers the sum of pointwise losses. -/
theorem sum_mul_empiricalRisk_eq {X Y M : Type*} (m : ℕ) (loss : (X × Y) × M → ℝ)
    (p : (Fin m → X × Y) × M) :
    (m : ℝ) * empiricalRisk m loss p = ∑ i : Fin m, loss (p.1 i, p.2) := by
  rw [empiricalRisk_apply]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_mul]

/-- The centralized empirical risk on the aggregated dataset equals the sample-size weighted
average of the local client empirical risks. -/
theorem empiricalRisk_aggregateDataset {K : ℕ} {n : Fin K → ℕ} {X Y M : Type*}
    (hn : ∀ k, 0 < n k) (loss : (X × Y) × M → ℝ) (z : ∀ k : Fin K, Fin (n k) → X × Y)
    (θ : M) :
    empiricalRisk (∑ k, n k) loss (aggregateDataset z, θ) =
      ∑ k : Fin K, ((n k : ℝ) / ((∑ j, n j : ℕ) : ℝ)) * empiricalRisk (n k) loss (z k, θ) := by
  rw [empiricalRisk_apply, sum_aggregateDataset z (fun d ↦ loss (d, θ))]
  simp_rw [empiricalRisk_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnk : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k).ne'
  have hsum_pos : 0 < ∑ j, n j :=
    lt_of_lt_of_le (hn k) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
  have hsum_ne : ((∑ j, n j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsum_pos.ne'
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hnk, hsum_ne]

end DatasetsAndRisk

/-! ### K-client normalized log-linear combination and effective objective -/

section LogLinearFamilyDefs

variable {M : Type*} [MeasurableSpace M]

/-- Normalizing integral $\int \prod_{k=1}^K \left(\frac{\mathrm{d}P_k}{\mathrm{d}Q_k}(\theta)
\right)^{\alpha_k}\,\mathrm{d}Q(\theta)$ for the $K$-client normalized log-linear combination.
Evaluates to $0$ when some $\alpha_k < 0$ fails $0 < \frac{\mathrm{d}P_k}{\mathrm{d}Q_k}$ $Q$-almost
everywhere (where $0^{\alpha_k} = +\infty$ prevents real-power evaluation). -/
noncomputable def logLinearPartitionFamily {K : ℕ} (α : Fin K → ℝ) (Qclient : Fin K → Measure M)
    (Q : Measure M) (P : Fin K → Measure M) : ℝ :=
  by
    classical
    exact if (∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ) then
      ∫ θ, (∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) ∂Q
    else 0

/-- Defining formula for `Papers.arxiv_2609_19988.logLinearPartitionFamily` when negative powers
have $Q$-a.e. positive Radon–Nikodym derivatives. -/
theorem logLinearPartitionFamily_def {K : ℕ} (α : Fin K → ℝ) (Qclient : Fin K → Measure M)
    (Q : Measure M) (P : Fin K → Measure M)
    (hpos : ∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ) :
    logLinearPartitionFamily α Qclient Q P =
      ∫ θ, (∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) ∂Q := by
  classical
  unfold logLinearPartitionFamily
  split_ifs
  rfl

/-- When $\alpha_k < 0$ and $0 < \frac{\mathrm{d}P_k}{\mathrm{d}Q_k}$ fails on a $Q$-nonnull set,
`logLinearPartitionFamily` evaluates to the guarded default value $0$. -/
theorem logLinearPartitionFamily_of_not_ae_pos {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {k : Fin K}
    (hα : α k < 0) (hnot : ¬ ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ) :
    logLinearPartitionFamily α Qclient Q P = 0 := by
  classical
  unfold logLinearPartitionFamily
  split_ifs with h
  · exact absurd (h k hα) hnot
  · rfl

/-- The $K$-client log-linear partition integral is always nonnegative. -/
theorem logLinearPartitionFamily_nonneg {K : ℕ} (α : Fin K → ℝ) (Qclient : Fin K → Measure M)
    (Q : Measure M) (P : Fin K → Measure M) : 0 ≤ logLinearPartitionFamily α Qclient Q P := by
  classical
  unfold logLinearPartitionFamily
  split_ifs
  · exact integral_nonneg fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  · exact le_rfl

/-- When the unnormalized $K$-client log-linear product is not $Q$-integrable,
`logLinearPartitionFamily` takes the default value $0$. -/
theorem logLinearPartitionFamily_of_not_integrable {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M}
    (hZ : ¬ Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q) :
    logLinearPartitionFamily α Qclient Q P = 0 := by
  classical
  unfold logLinearPartitionFamily
  split_ifs
  · exact integral_undef hZ
  · rfl

/-- Positivity of `logLinearPartitionFamily` implies that every negative exponent satisfies
$0 < \frac{\mathrm{d}P_k}{\mathrm{d}Q_k}$ $Q$-almost everywhere. -/
theorem ae_pos_rnDeriv_of_logLinearPartitionFamily_pos {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M}
    (hZ_pos : 0 < logLinearPartitionFamily α Qclient Q P) :
    ∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ := by
  intro k hα
  by_contra hnot
  rw [logLinearPartitionFamily_of_not_ae_pos hα hnot] at hZ_pos
  exact lt_irrefl 0 hZ_pos

private lemma measurable_prod_rpow_rnDeriv {K : ℕ} (α : Fin K → ℝ) (Qclient : Fin K → Measure M)
    (P : Fin K → Measure M) :
    Measurable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) :=
  Finset.measurable_prod _ fun k _ ↦
    ((Measure.measurable_rnDeriv (P k) (Qclient k)).ennreal_toReal.pow_const (α k))

/-- Canonical $(\alpha, Q_{\mathrm{client}}, Q)$-normalized log-linear combination of a $K$-tuple
of measures $P_1, \ldots, P_K$. Evaluates to $0$ if the normalizing constant vanishes, fails to
be $Q$-integrable, or has a divergent negative power on a $Q$-nonnull set. -/
noncomputable def logLinearCombinationFamily {K : ℕ} (α : Fin K → ℝ) (Qclient : Fin K → Measure M)
    (Q : Measure M) (P : Fin K → Measure M) : Measure M :=
  Q.withDensity fun θ ↦ ENNReal.ofReal
    ((∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
      logLinearPartitionFamily α Qclient Q P)

/-- Defining formula for `Papers.arxiv_2609_19988.logLinearCombinationFamily`. -/
theorem logLinearCombinationFamily_def {K : ℕ} (α : Fin K → ℝ) (Qclient : Fin K → Measure M)
    (Q : Measure M) (P : Fin K → Measure M) :
    logLinearCombinationFamily α Qclient Q P =
      Q.withDensity fun θ ↦ ENNReal.ofReal
        ((∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
          logLinearPartitionFamily α Qclient Q P) := rfl

/-- When $\alpha_k < 0$ fails $0 < \frac{\mathrm{d}P_k}{\mathrm{d}Q_k}$ $Q$-almost everywhere,
`logLinearCombinationFamily` evaluates to the zero measure. -/
theorem logLinearCombinationFamily_of_not_ae_pos {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {k : Fin K}
    (hα : α k < 0) (hnot : ¬ ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ) :
    logLinearCombinationFamily α Qclient Q P = 0 := by
  rw [logLinearCombinationFamily_def, logLinearPartitionFamily_of_not_ae_pos hα hnot]
  simp

/-- Every $K$-client normalized log-linear combination is absolutely continuous with respect to
$Q$. -/
theorem logLinearCombinationFamily_absolutelyContinuous {K : ℕ} (α : Fin K → ℝ)
    (Qclient : Fin K → Measure M) (Q : Measure M) (P : Fin K → Measure M) :
    logLinearCombinationFamily α Qclient Q P ≪ Q :=
  withDensity_absolutelyContinuous _ _

/-- When the unnormalized $K$-client log-linear product is $Q$-integrable with strictly positive
integral and negative exponents have $Q$-a.e. positive Radon–Nikodym derivatives,
`logLinearCombinationFamily α Qclient Q P` is a probability measure. -/
theorem isProbabilityMeasure_logLinearCombinationFamily {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M}
    (hpos : ∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ)
    (hZ_pos : 0 < logLinearPartitionFamily α Qclient Q P)
    (hZ_int : Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q) :
    IsProbabilityMeasure (logLinearCombinationFamily α Qclient Q P) := by
  refine ⟨?_⟩
  rw [logLinearCombinationFamily_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_nonneg : ∀ θ, 0 ≤ (∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
      logLinearPartitionFamily α Qclient Q P := fun _ ↦
    div_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hZ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hZ_int.div_const _) (ae_of_all _ h_nonneg),
    integral_div, ← logLinearPartitionFamily_def α Qclient Q P hpos, div_self hZ_pos.ne',
    ENNReal.ofReal_one]

/-- When $Q$ is $\sigma$-finite, the Radon–Nikodym derivative of
`logLinearCombinationFamily α Qclient Q P` with respect to $Q$ equals the normalized product of
powers of Radon–Nikodym derivatives $Q$-almost everywhere. -/
theorem rnDeriv_logLinearCombinationFamily_self {K : ℕ} (α : Fin K → ℝ)
    (Qclient : Fin K → Measure M) (Q : Measure M) (P : Fin K → Measure M) [SigmaFinite Q] :
    (logLinearCombinationFamily α Qclient Q P).rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal
      ((∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
        logLinearPartitionFamily α Qclient Q P) := by
  rw [logLinearCombinationFamily_def]
  exact Measure.rnDeriv_withDensity Q
    (((measurable_prod_rpow_rnDeriv α Qclient P).div_const _).ennreal_ofReal)

/-- When the normalizing constant is strictly positive and the product weight is strictly positive
$Q$-almost everywhere, `logLinearCombinationFamily α Qclient Q P` has the same topological support
as $Q$. -/
theorem support_logLinearCombinationFamily_eq [TopologicalSpace M] {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M}
    (hZ_pos : 0 < logLinearPartitionFamily α Qclient Q P)
    (hpos : ∀ᵐ θ ∂Q, 0 < ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) :
    (logLinearCombinationFamily α Qclient Q P).support = Q.support := by
  rw [logLinearCombinationFamily_def]
  refine Measure.support_withDensity_eq
    (((measurable_prod_rpow_rnDeriv α Qclient P).div_const _).ennreal_ofReal.aemeasurable)
    (hpos.mono fun θ hθ ↦ (ENNReal.ofReal_pos.mpr (div_pos hθ hZ_pos)).ne')

/-- A probability measure $S$ is a **$K$-client $(\alpha, Q_{\mathrm{client}}, Q)$-normalized
log-linear combination** of $P_1, \ldots, P_K$ if each $\alpha_k \neq 0$, every $Q_k$ and $Q$ are
$\sigma$-finite, each $P_k$ is a probability measure with $P_k \ll Q_k$ and $Q \ll Q_k$, for each
$\alpha_k < 0$ we have $0 < \frac{\mathrm{d}P_k}{\mathrm{d}Q_k}$ $Q$-almost everywhere (so
negative powers are genuinely well-defined $Q$-a.e. rather than hitting `Real.zero_rpow`), the
normalizing integral is finite and strictly positive, $S \ll Q$, and
$\frac{\mathrm{d}S}{\mathrm{d}Q}(\theta) =
\left(\prod_{k=1}^K \left(\frac{\mathrm{d}P_k}{\mathrm{d}Q_k}(\theta)\right)^{\alpha_k}\right) / Z$
$Q$-almost everywhere. -/
def IsLogLinearCombinationFamily {K : ℕ} (α : Fin K → ℝ) (Qclient : Fin K → Measure M)
    (Q : Measure M) (P : Fin K → Measure M) (S : Measure M) : Prop :=
  (∀ k, α k ≠ 0) ∧ (∀ k, SigmaFinite (Qclient k)) ∧ SigmaFinite Q ∧
    (∀ k, IsProbabilityMeasure (P k)) ∧ (∀ k, P k ≪ Qclient k) ∧ (∀ k, Q ≪ Qclient k) ∧
    (∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ) ∧
    0 < logLinearPartitionFamily α Qclient Q P ∧
    Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q ∧
    IsProbabilityMeasure S ∧ S ≪ Q ∧ S.rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal
      ((∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
        logLinearPartitionFamily α Qclient Q P)

/-- Defining characterization of `Papers.arxiv_2609_19988.IsLogLinearCombinationFamily`. -/
theorem isLogLinearCombinationFamily_def {K : ℕ} (α : Fin K → ℝ) (Qclient : Fin K → Measure M)
    (Q : Measure M) (P : Fin K → Measure M) (S : Measure M) :
    IsLogLinearCombinationFamily α Qclient Q P S ↔
      (∀ k, α k ≠ 0) ∧ (∀ k, SigmaFinite (Qclient k)) ∧ SigmaFinite Q ∧
        (∀ k, IsProbabilityMeasure (P k)) ∧ (∀ k, P k ≪ Qclient k) ∧ (∀ k, Q ≪ Qclient k) ∧
        (∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ) ∧
        0 < logLinearPartitionFamily α Qclient Q P ∧
        Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q ∧
        IsProbabilityMeasure S ∧ S ≪ Q ∧ S.rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal
          ((∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
            logLinearPartitionFamily α Qclient Q P) := Iff.rfl

/-- Simp characterization unfolding `Papers.arxiv_2609_19988.IsLogLinearCombinationFamily`. -/
@[simp, grind =]
theorem isLogLinearCombinationFamily_iff {K : ℕ} {α : Fin K → ℝ} {Qclient : Fin K → Measure M}
    {Q : Measure M} {P : Fin K → Measure M} {S : Measure M} :
    IsLogLinearCombinationFamily α Qclient Q P S ↔
      (∀ k, α k ≠ 0) ∧ (∀ k, SigmaFinite (Qclient k)) ∧ SigmaFinite Q ∧
        (∀ k, IsProbabilityMeasure (P k)) ∧ (∀ k, P k ≪ Qclient k) ∧ (∀ k, Q ≪ Qclient k) ∧
        (∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ) ∧
        0 < logLinearPartitionFamily α Qclient Q P ∧
        Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q ∧
        IsProbabilityMeasure S ∧ S ≪ Q ∧ S.rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal
          ((∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
            logLinearPartitionFamily α Qclient Q P) := Iff.rfl

theorem IsLogLinearCombinationFamily.alpha_ne_zero {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) (k : Fin K) : α k ≠ 0 := hS.1 k

theorem IsLogLinearCombinationFamily.sigmaFinite_client {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) (k : Fin K) : SigmaFinite (Qclient k) :=
  hS.2.1 k

theorem IsLogLinearCombinationFamily.sigmaFinite {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) : SigmaFinite Q := hS.2.2.1

theorem IsLogLinearCombinationFamily.isProbabilityMeasure_client {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) (k : Fin K) :
    IsProbabilityMeasure (P k) := hS.2.2.2.1 k

theorem IsLogLinearCombinationFamily.absolutelyContinuous_client {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) (k : Fin K) : P k ≪ Qclient k :=
  hS.2.2.2.2.1 k

theorem IsLogLinearCombinationFamily.ref_absolutelyContinuous_client {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) (k : Fin K) : Q ≪ Qclient k :=
  hS.2.2.2.2.2.1 k

theorem IsLogLinearCombinationFamily.ae_pos_rnDeriv_of_neg {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) {k : Fin K} (hα : α k < 0) :
    ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ :=
  hS.2.2.2.2.2.2.1 k hα

theorem IsLogLinearCombinationFamily.ref_absolutelyContinuous_client_of_neg {K : ℕ}
    {α : Fin K → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M}
    {S : Measure M} (hS : IsLogLinearCombinationFamily α Qclient Q P S) {k : Fin K}
    (hα : α k < 0) : Q ≪ P k := by
  have : SigmaFinite (Qclient k) := hS.sigmaFinite_client k
  have : IsProbabilityMeasure (P k) := hS.isProbabilityMeasure_client k
  refine Measure.AbsolutelyContinuous.mk fun s hs hmPk ↦ ?_
  have h0 : (Qclient k).withDensity ((P k).rnDeriv (Qclient k)) s = 0 := by
    rw [Measure.withDensity_rnDeriv_eq (P k) (Qclient k) (hS.absolutelyContinuous_client k), hmPk]
  rw [withDensity_apply _ hs,
    lintegral_eq_zero_iff (Measure.measurable_rnDeriv (P k) (Qclient k))] at h0
  have h_ae_s : ∀ᵐ θ ∂Q.restrict s, (P k).rnDeriv (Qclient k) θ = 0 :=
    ((hS.ref_absolutelyContinuous_client k).restrict s).ae_le h0
  have hpos_s : ∀ᵐ θ ∂Q.restrict s, 0 < (P k).rnDeriv (Qclient k) θ :=
    ae_restrict_of_ae (hS.ae_pos_rnDeriv_of_neg hα)
  have hfalse : ∀ᵐ θ ∂Q.restrict s, False := by
    filter_upwards [h_ae_s, hpos_s] with θ h0 hpos
    exact hpos.ne' h0
  rw [ae_iff] at hfalse
  simpa [Measure.restrict_apply hs] using hfalse

theorem IsLogLinearCombinationFamily.logLinearPartitionFamily_pos {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) :
    0 < logLinearPartitionFamily α Qclient Q P := hS.2.2.2.2.2.2.2.1

theorem IsLogLinearCombinationFamily.integrable {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) :
    Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q :=
  hS.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombinationFamily.isProbabilityMeasure {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) : IsProbabilityMeasure S :=
  hS.2.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombinationFamily.absolutelyContinuous {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) : S ≪ Q := hS.2.2.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombinationFamily.rnDeriv_ae_eq {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) :
    S.rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal
      ((∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
        logLinearPartitionFamily α Qclient Q P) := hS.2.2.2.2.2.2.2.2.2.2.2

/-- The reference measure $Q$ of a $K$-client normalized log-linear combination is nonzero. -/
theorem IsLogLinearCombinationFamily.neZero {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) : NeZero Q := by
  refine ⟨fun hQ ↦ ?_⟩
  have hS0 : S = 0 := Measure.absolutelyContinuous_zero_iff.mp (hQ ▸ hS.absolutelyContinuous)
  have : IsProbabilityMeasure S := hS.isProbabilityMeasure
  exact one_ne_zero (by simpa [hS0] using (measure_univ (μ := S)).symm : (1 : ℝ≥0∞) = 0)

/-- Any $K$-client normalized log-linear combination $S$ coincides with
`logLinearCombinationFamily`. -/
theorem IsLogLinearCombinationFamily.eq_logLinearCombinationFamily {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) :
    S = logLinearCombinationFamily α Qclient Q P := by
  have : SigmaFinite Q := hS.sigmaFinite
  have : IsProbabilityMeasure S := hS.isProbabilityMeasure
  rw [← Measure.withDensity_rnDeriv_eq S Q hS.absolutelyContinuous, logLinearCombinationFamily_def]
  exact withDensity_congr_ae hS.rnDeriv_ae_eq

/-- Uniqueness of $K$-client $(\alpha, Q_{\mathrm{client}}, Q)$-normalized log-linear
combinations. -/
theorem IsLogLinearCombinationFamily.unique {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S₁ S₂ : Measure M}
    (hS₁ : IsLogLinearCombinationFamily α Qclient Q P S₁)
    (hS₂ : IsLogLinearCombinationFamily α Qclient Q P S₂) : S₁ = S₂ :=
  hS₁.eq_logLinearCombinationFamily.trans hS₂.eq_logLinearCombinationFamily.symm

/-- Under the standing hypotheses (including $Q$-a.e. positivity when exponents are negative),
`logLinearCombinationFamily α Qclient Q P` satisfies `IsLogLinearCombinationFamily`. -/
theorem isLogLinearCombinationFamily_logLinearCombinationFamily {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M}
    (hα : ∀ k, α k ≠ 0) (hQ_sf : ∀ k, SigmaFinite (Qclient k)) [SigmaFinite Q]
    (hP_prob : ∀ k, IsProbabilityMeasure (P k)) (hP_ac : ∀ k, P k ≪ Qclient k)
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hpos : ∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ)
    (hZ_pos : 0 < logLinearPartitionFamily α Qclient Q P)
    (hZ_int : Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q) :
    IsLogLinearCombinationFamily α Qclient Q P (logLinearCombinationFamily α Qclient Q P) :=
  ⟨hα, hQ_sf, inferInstance, hP_prob, hP_ac, hQQ, hpos, hZ_pos, hZ_int,
    isProbabilityMeasure_logLinearCombinationFamily hpos hZ_pos hZ_int,
    logLinearCombinationFamily_absolutelyContinuous α Qclient Q P,
    rnDeriv_logLinearCombinationFamily_self α Qclient Q P⟩

/-- Equivalence characterizing `IsLogLinearCombinationFamily α Qclient Q P S` as equality with
`logLinearCombinationFamily α Qclient Q P`. -/
theorem isLogLinearCombinationFamily_iff_eq_logLinearCombinationFamily {K : ℕ} {α : Fin K → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hα : ∀ k, α k ≠ 0) (hQ_sf : ∀ k, SigmaFinite (Qclient k)) [SigmaFinite Q]
    (hP_prob : ∀ k, IsProbabilityMeasure (P k)) (hP_ac : ∀ k, P k ≪ Qclient k)
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hpos : ∀ k, α k < 0 → ∀ᵐ θ ∂Q, 0 < (P k).rnDeriv (Qclient k) θ)
    (hZ_pos : 0 < logLinearPartitionFamily α Qclient Q P)
    (hZ_int : Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q) :
    IsLogLinearCombinationFamily α Qclient Q P S ↔
      S = logLinearCombinationFamily α Qclient Q P :=
  ⟨fun hS ↦ hS.eq_logLinearCombinationFamily,
    fun hS ↦ hS ▸ isLogLinearCombinationFamily_logLinearCombinationFamily
      hα hQ_sf hP_prob hP_ac hQQ hpos hZ_pos hZ_int⟩

/-- On a hereditarily Lindelöf space, the Radon–Nikodym formula of a $K$-client normalized
log-linear combination holds $Q$-almost everywhere on `Q.support`. -/
theorem IsLogLinearCombinationFamily.ae_support_rnDeriv_eq [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {K : ℕ} {α : Fin K → ℝ} {Qclient : Fin K → Measure M}
    {Q : Measure M} {P : Fin K → Measure M} {S : Measure M}
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) :
    ∀ᵐ θ ∂Q, θ ∈ Q.support → S.rnDeriv Q θ = ENNReal.ofReal
      ((∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) /
        logLinearPartitionFamily α Qclient Q P) :=
  ae_support_iff_ae.mpr hS.rnDeriv_ae_eq

/-- At $K = 2$, the family normalizing integral coincides with `logLinearPartition`. -/
theorem logLinearPartitionFamily_two_eq (α : Fin 2 → ℝ) (Qclient : Fin 2 → Measure M)
    (Q : Measure M) (P : Fin 2 → Measure M) :
    logLinearPartitionFamily α Qclient Q P =
      logLinearPartition (α 0) (α 1) (Qclient 0) (Qclient 1) Q (P 0) (P 1) := by
  by_cases h0 : α 0 < 0 → ∀ᵐ θ ∂Q, 0 < (P 0).rnDeriv (Qclient 0) θ
  · by_cases h1 : α 1 < 0 → ∀ᵐ θ ∂Q, 0 < (P 1).rnDeriv (Qclient 1) θ
    · rw [logLinearPartitionFamily_def α Qclient Q P (Fin.forall_fin_two.mpr ⟨h0, h1⟩),
        logLinearPartition_def h0 h1]
      simp_rw [Fin.prod_univ_two]
    · simp only [not_imp] at h1
      rw [logLinearPartitionFamily_of_not_ae_pos (k := 1) h1.1 h1.2,
        logLinearPartition_of_not_ae_pos₂ h1.1 h1.2]
  · simp only [not_imp] at h0
    rw [logLinearPartitionFamily_of_not_ae_pos (k := 0) h0.1 h0.2,
      logLinearPartition_of_not_ae_pos₁ h0.1 h0.2]

/-- At $K = 2$, the family normalized log-linear combination coincides with
`logLinearCombination`. -/
theorem logLinearCombinationFamily_two_eq (α : Fin 2 → ℝ) (Qclient : Fin 2 → Measure M)
    (Q : Measure M) (P : Fin 2 → Measure M) :
    logLinearCombinationFamily α Qclient Q P =
      logLinearCombination (α 0) (α 1) (Qclient 0) (Qclient 1) Q (P 0) (P 1) := by
  rw [logLinearCombinationFamily_def, logLinearCombination_def, logLinearPartitionFamily_two_eq]
  simp_rw [Fin.prod_univ_two]

/-- At $K = 2$, `IsLogLinearCombinationFamily` is equivalent to `IsLogLinearCombination`. -/
theorem isLogLinearCombinationFamily_two_iff (α : Fin 2 → ℝ) (Qclient : Fin 2 → Measure M)
    (Q : Measure M) (P : Fin 2 → Measure M) (S : Measure M) :
    IsLogLinearCombinationFamily α Qclient Q P S ↔
      IsLogLinearCombination (α 0) (α 1) (Qclient 0) (Qclient 1) Q (P 0) (P 1) S := by
  simp only [isLogLinearCombinationFamily_iff, isLogLinearCombination_iff,
    Fin.forall_fin_two, Fin.prod_univ_two, logLinearPartitionFamily_two_eq]
  tauto

end LogLinearFamilyDefs

/-! ### Federated effective objective function -/

section FederatedEffectiveObjective

/-- The **federated effective objective function**
$\sum_{k=1}^K \frac{\alpha_k}{\lambda_k} \mathsf{L}_{n_k}(\mathbf{z}_k, \theta)$ combining the
local client empirical risks weighted by $\alpha_k / \lambda_k$. -/
noncomputable def federatedEffectiveObjective {K : ℕ} {X Y M : Type*} (α lam : Fin K → ℝ)
    (n : Fin K → ℕ) (loss : (X × Y) × M → ℝ)
    (p : (∀ k : Fin K, Fin (n k) → X × Y) × M) : ℝ :=
  ∑ k : Fin K, (α k / lam k) * empiricalRisk (n k) loss (p.1 k, p.2)

/-- Defining formula for `Papers.arxiv_2609_19988.federatedEffectiveObjective`. -/
theorem federatedEffectiveObjective_def {K : ℕ} {X Y M : Type*} (α lam : Fin K → ℝ)
    (n : Fin K → ℕ) (loss : (X × Y) × M → ℝ) :
    federatedEffectiveObjective α lam n loss =
      fun p : (∀ k : Fin K, Fin (n k) → X × Y) × M ↦
        ∑ k : Fin K, (α k / lam k) * empiricalRisk (n k) loss (p.1 k, p.2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_19988.federatedEffectiveObjective`. -/
@[simp, grind =]
theorem federatedEffectiveObjective_apply {K : ℕ} {X Y M : Type*} (α lam : Fin K → ℝ)
    (n : Fin K → ℕ) (loss : (X × Y) × M → ℝ) (p : (∀ k : Fin K, Fin (n k) → X × Y) × M) :
    federatedEffectiveObjective α lam n loss p =
      ∑ k : Fin K, (α k / lam k) * empiricalRisk (n k) loss (p.1 k, p.2) := rfl

/-- Joint measurability of `federatedEffectiveObjective` when `loss` is measurable. -/
@[fun_prop]
theorem measurable_federatedEffectiveObjective {K : ℕ} {X Y M : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace M] (α lam : Fin K → ℝ) (n : Fin K → ℕ)
    {loss : (X × Y) × M → ℝ} (hloss : Measurable loss) :
    Measurable (federatedEffectiveObjective α lam n loss) := by
  rw [federatedEffectiveObjective_def]
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_empiricalRisk (n k) hloss).comp
      (((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd)).const_mul _

end FederatedEffectiveObjective

/-! ### Gibbs representation, relative entropy, and variational minimization -/

section FederatedGibbs

variable {K : ℕ} {X Y M : Type*} [MeasurableSpace M]

private lemma inv_prod_rpow_gibbsPartition_pos {n : Fin K → ℕ} {loss : (X × Y) × M → ℝ}
    {Qclient : Fin K → Measure M} {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y}
    {P : Fin K → Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k)) :
    0 < (∏ k : Fin K,
      gibbsPartition (Qclient k) (lam k)⁻¹ (fun θ ↦ empiricalRisk (n k) loss (z k, θ)) ^
        α k)⁻¹ :=
  inv_pos.mpr (Finset.prod_pos fun k _ ↦
    Real.rpow_pos_of_pos (hP k).gibbsPartition_pos (α k))

private lemma ae_rnDeriv_prod_rpow_eq {n : Fin K → ℕ} {loss : (X × Y) × M → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {lam : Fin K → ℝ}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) =ᵐ[Q]
      fun θ ↦ (∏ k : Fin K,
        gibbsPartition (Qclient k) (lam k)⁻¹ (fun θ ↦ empiricalRisk (n k) loss (z k, θ)) ^
          α k)⁻¹ * Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ))) := by
  have h_ae : ∀ᵐ θ ∂Q, ∀ k : Fin K,
      (P k).rnDeriv (Qclient k) θ = ENNReal.ofReal
        (Real.exp (-((lam k)⁻¹ * empiricalRisk (n k) loss (z k, θ))) /
          gibbsPartition (Qclient k) (lam k)⁻¹ (fun θ ↦ empiricalRisk (n k) loss (z k, θ))) :=
    ae_all_iff.mpr fun k ↦ (hQQ k).ae_le (hP k).rnDeriv_ae_eq
  filter_upwards [h_ae] with θ hθ
  have hfac : ∀ k : Fin K,
      ((P k).rnDeriv (Qclient k) θ).toReal ^ α k =
        (gibbsPartition (Qclient k) (lam k)⁻¹ (fun θ ↦ empiricalRisk (n k) loss (z k, θ)) ^
          α k)⁻¹ * Real.exp (-((α k / lam k) * empiricalRisk (n k) loss (z k, θ))) := by
    intro k
    have hZpos := (hP k).gibbsPartition_pos
    rw [hθ k, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le),
      Real.div_rpow (Real.exp_pos _).le hZpos.le, ← Real.exp_mul, div_eq_inv_mul]
    congr 2; ring
  rw [Finset.prod_congr rfl fun k _ ↦ hfac k, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib, federatedEffectiveObjective_apply, inv_one, one_mul]

private lemma ae_pos_rnDeriv_of_isGibbsProbMeasure_fed {A B : Type*} [MeasurableSpace B]
    {h : A × B → ℝ} {Q₀ Q : Measure B} {lam : ℝ} {x : A} {P : Measure B}
    (hP : IsGibbsProbMeasure h Q₀ lam x P) (hQQ₀ : Q ≪ Q₀) :
    ∀ᵐ y ∂Q, 0 < P.rnDeriv Q₀ y := by
  have hZ_pos : 0 < gibbsPartition Q₀ lam⁻¹ (fun y ↦ h (x, y)) := hP.gibbsPartition_pos
  filter_upwards [hQQ₀.ae_le hP.rnDeriv_ae_eq] with y hy
  rw [hy, ENNReal.ofReal_pos]
  exact div_pos (Real.exp_pos _) hZ_pos

private lemma logLinearPartitionFamily_eq_mul_gibbsPartition {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    logLinearPartitionFamily α Qclient Q P =
      (∏ k : Fin K,
        gibbsPartition (Qclient k) (lam k)⁻¹ (fun θ ↦ empiricalRisk (n k) loss (z k, θ)) ^
          α k)⁻¹ *
        gibbsPartition Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) := by
  rw [logLinearPartitionFamily_def _ _ _ _
      (fun k _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_fed (hP k) (hQQ k)),
    integral_congr_ae (ae_rnDeriv_prod_rpow_eq α hP hQQ), integral_const_mul]
  simp only [inv_one, ← gibbsPartition_def]

/-- For $K$ client Gibbs probability measures $P_k$ with reference measures $Q_k$ dominating $Q$,
$Q$-integrability of the unnormalized $K$-client log-linear product weight is equivalent to
$Q$-integrability of the Boltzmann factor for `federatedEffectiveObjective`. -/
theorem integrable_rnDeriv_prod_rpow_iff_integrable_exp {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    Integrable (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q ↔
      Integrable (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ))))
        Q := by
  rw [integrable_congr (ae_rnDeriv_prod_rpow_eq α hP hQQ),
    integrable_const_mul_iff (inv_prod_rpow_gibbsPartition_pos α hP).ne'.isUnit]

/-- Against a nonzero reference measure $Q$ with $Q \ll Q_k$ for all $k$, the $K$-client
log-linear partition integral of client Gibbs probability measures is strictly positive if and only
if the combined Boltzmann factor is $Q$-integrable. -/
theorem logLinearPartitionFamily_pos_iff {n : Fin K → ℕ} {loss : (X × Y) × M → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q] {lam : Fin K → ℝ}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    0 < logLinearPartitionFamily α Qclient Q P ↔
      Integrable (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ))))
        Q := by
  rw [logLinearPartitionFamily_eq_mul_gibbsPartition α hP hQQ,
    mul_pos_iff_of_pos_left (inv_prod_rpow_gibbsPartition_pos α hP), gibbsPartition_pos_iff]
  simp only [inv_one]

/-- The $K$-client normalized log-linear combination of client Gibbs probability measures coincides
unconditionally with the Gibbs measure for `federatedEffectiveObjective` at regularization $1$
relative to $Q$. -/
theorem logLinearCombinationFamily_gibbsProbMeasure {n : Fin K → ℕ} {loss : (X × Y) × M → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {lam : Fin K → ℝ}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    logLinearCombinationFamily α Qclient Q P =
      gibbsMeasure Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) := by
  set H : M → ℝ := fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)
  by_cases hZ : Integrable (fun θ ↦ Real.exp (-(1⁻¹ * H θ))) Q
  · rcases eq_zero_or_neZero Q with rfl | hQ
    · simp [logLinearCombinationFamily_def]
    · have : SigmaFinite Q := sigmaFinite_of_integrable_exp hZ
      have hZ_int := (integrable_rnDeriv_prod_rpow_iff_integrable_exp α hP hQQ).mpr hZ
      have hZ_pos := (logLinearPartitionFamily_pos_iff α hP hQQ).mpr hZ
      have : IsProbabilityMeasure (logLinearCombinationFamily α Qclient Q P) :=
        isProbabilityMeasure_logLinearCombinationFamily
          (fun k _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_fed (hP k) (hQQ k)) hZ_pos hZ_int
      have : IsProbabilityMeasure (gibbsMeasure Q 1 H) :=
        isProbabilityMeasure_gibbsMeasure (by simpa using hZ)
      have hc := inv_prod_rpow_gibbsPartition_pos α hP
      have hrn : (logLinearCombinationFamily α Qclient Q P).rnDeriv Q =ᵐ[Q]
          (gibbsMeasure Q 1 H).rnDeriv Q := by
        filter_upwards [rnDeriv_logLinearCombinationFamily_self α Qclient Q P,
          rnDeriv_gibbsMeasure_self Q 1 H, ae_rnDeriv_prod_rpow_eq α hP hQQ] with θ hθ_l hθ_g hθ_w
        rw [hθ_l, hθ_g, logLinearPartitionFamily_eq_mul_gibbsPartition α hP hQQ, hθ_w, inv_one,
          one_mul, mul_div_mul_left _ _ hc.ne']
      rw [← Measure.withDensity_rnDeriv_eq (logLinearCombinationFamily α Qclient Q P) Q
          (logLinearCombinationFamily_absolutelyContinuous α Qclient Q P),
        ← Measure.withDensity_rnDeriv_eq (gibbsMeasure Q 1 H) Q
          (gibbsMeasure_absolutelyContinuous Q 1 H)]
      exact withDensity_congr_ae hrn
  · have hZ_not : ¬ Integrable
        (fun θ ↦ ∏ k : Fin K, ((P k).rnDeriv (Qclient k) θ).toReal ^ α k) Q := by
      rwa [integrable_rnDeriv_prod_rpow_iff_integrable_exp α hP hQQ]
    have hZ0 := logLinearPartitionFamily_of_not_integrable hZ_not
    have hZ_gibbs : ¬ Integrable (fun θ ↦ Real.exp (-(1 * H θ))) Q := by simpa using hZ
    rw [logLinearCombinationFamily_def, hZ0, gibbsMeasure_of_not_integrable hZ_gibbs]; simp

/-- Radon–Nikodym identity for the $K$-client normalized log-linear combination of client Gibbs
probability measures with respect to $Q$. -/
theorem rnDeriv_logLinearCombinationFamily_gibbsProbMeasure {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    (logLinearCombinationFamily α Qclient Q P).rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal
      (Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ))) /
        gibbsPartition Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))) := by
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ]
  simpa using rnDeriv_gibbsMeasure_self Q 1
    (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))

/-- On a hereditarily Lindelöf space, the Radon–Nikodym formula for the $K$-client normalized
log-linear combination of client Gibbs probability measures holds $Q$-almost everywhere on
`Q.support`. -/
theorem ae_support_rnDeriv_logLinearCombinationFamily_gibbsProbMeasure [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {n : Fin K → ℕ} {loss : (X × Y) × M → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} {lam : Fin K → ℝ}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    ∀ᵐ θ ∂Q, θ ∈ Q.support →
      (logLinearCombinationFamily α Qclient Q P).rnDeriv Q θ = ENNReal.ofReal
        (Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ))) /
          gibbsPartition Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))) :=
  ae_support_iff_ae.mpr (rnDeriv_logLinearCombinationFamily_gibbsProbMeasure α hP hQQ)

/-- When $Q \neq 0$, $Q \ll Q_k$ for all $k$, and the combined Boltzmann factor is $Q$-integrable,
`logLinearCombinationFamily α Qclient Q P` is a Gibbs probability measure for
`federatedEffectiveObjective` at regularization $1$ relative to $Q$. -/
theorem isGibbsProbMeasure_logLinearCombinationFamily {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q) :
    IsGibbsProbMeasure (federatedEffectiveObjective α lam n loss) Q 1 z
      (logLinearCombinationFamily α Qclient Q P) := by
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ]
  simpa only [inv_one] using isGibbsProbMeasure_gibbsMeasure one_ne_zero hZ

/-- Any $K$-client $(\alpha, Q_{\mathrm{client}}, Q)$-normalized log-linear combination $S$ of
client Gibbs probability measures $P_k$ is a Gibbs probability measure for
`federatedEffectiveObjective` at regularization $1$ relative to $Q$. -/
theorem isGibbsProbMeasure_of_isLogLinearCombinationFamily {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {lam α : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    {S : Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hS : IsLogLinearCombinationFamily α Qclient Q P S) :
    IsGibbsProbMeasure (federatedEffectiveObjective α lam n loss) Q 1 z S := by
  have : NeZero Q := hS.neZero
  have hZ := (integrable_rnDeriv_prod_rpow_iff_integrable_exp α hP
    hS.ref_absolutelyContinuous_client).mp hS.integrable
  rw [hS.eq_logLinearCombinationFamily]
  exact isGibbsProbMeasure_logLinearCombinationFamily α hP hS.ref_absolutelyContinuous_client hZ

/-- Under $\alpha_k \neq 0$, $\sigma$-finite $Q$, $Q \neq 0$, $Q \ll Q_k$, and $Q$-integrability
of the combined Boltzmann factor, the Gibbs measure for `federatedEffectiveObjective` at
regularization $1$ relative to $Q$ is a $K$-client normalized log-linear combination of the client
Gibbs probability measures. -/
theorem isLogLinearCombinationFamily_gibbsMeasure {n : Fin K → ℕ} {loss : (X × Y) × M → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} [SigmaFinite Q] [NeZero Q]
    {lam α : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hα : ∀ k, α k ≠ 0)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q) :
    IsLogLinearCombinationFamily α Qclient Q P
      (gibbsMeasure Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))) := by
  have hZ_int := (integrable_rnDeriv_prod_rpow_iff_integrable_exp α hP hQQ).mpr hZ
  have hZ_pos := (logLinearPartitionFamily_pos_iff α hP hQQ).mpr hZ
  rw [← logLinearCombinationFamily_gibbsProbMeasure α hP hQQ]
  exact isLogLinearCombinationFamily_logLinearCombinationFamily hα (fun k ↦ (hP k).sigmaFinite)
    (fun k ↦ (hP k).isProbabilityMeasure) (fun k ↦ (hP k).absolutelyContinuous) hQQ
    (fun k _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_fed (hP k) (hQQ k)) hZ_pos hZ_int

/-- The relative entropy between `logLinearCombinationFamily α Qclient Q P` and the Gibbs
measure for `federatedEffectiveObjective` at regularization $1$ relative to $Q$ vanishes. -/
theorem klDiv_logLinearCombinationFamily_gibbsMeasure_eq_zero {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    InformationTheory.klDiv (logLinearCombinationFamily α Qclient Q P)
      (gibbsMeasure Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))) = 0 := by
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ]; exact InformationTheory.klDiv_self _

/-! ### Variational minimization -/

/-- Value of the variational free energy at `logLinearCombinationFamily α Qclient Q P`. -/
theorem variationalFreeEnergy_logLinearCombinationFamily {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    variationalFreeEnergy Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
        (logLinearCombinationFamily α Qclient Q P) =
      (helmholtzFreeEnergy Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) :
        EReal) := by
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ] at hHg ⊢
  exact variationalFreeEnergy_gibbsMeasure one_pos (by simpa using hZ) hHg

/-- When `federatedEffectiveObjective` is integrable against
`logLinearCombinationFamily α Qclient Q P`, the $K$-client log-linear combination is a Gibbs
free-energy minimizer for `(federatedEffectiveObjective α lam n loss (z, ·), Q, 1)`. -/
theorem isGibbsMinimizer_logLinearCombinationFamily {n : Fin K → ℕ} {loss : (X × Y) × M → ℝ}
    {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q] {lam : Fin K → ℝ}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    IsGibbsMinimizer Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
      (logLinearCombinationFamily α Qclient Q P) := by
  simpa only [inv_one] using
    (isGibbsProbMeasure_logLinearCombinationFamily α hP hQQ hZ).isGibbsMinimizer one_pos hHg

/-- Equivalence characterizing Gibbs free-energy minimizers for `federatedEffectiveObjective` as
equality with `logLinearCombinationFamily α Qclient Q P`. -/
theorem isGibbsMinimizer_iff_eq_logLinearCombinationFamily {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    {R : Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    IsGibbsMinimizer Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) R ↔
      R = logLinearCombinationFamily α Qclient Q P := by
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ] at hHg ⊢
  exact isGibbsMinimizer_iff_eq_gibbsMeasure one_pos (by simpa using hZ) hHg

/-- **Variational principle on $\triangle_Q(\mathcal{M})$** for a general nonzero measure $Q$:
the minimum of `variationalFreeEnergy Q 1 (federatedEffectiveObjective ...)` over
$\{R \in \triangle_Q(\mathcal{M}) \mid \hat{h} \in L^1(R)\}$ is attained at
`logLinearCombinationFamily α Qclient Q P`. -/
theorem isLeast_variationalFreeEnergy_logLinearCombinationFamily {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    IsLeast
      ((variationalFreeEnergy Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))) ''
        {R : Measure M | IsProbabilityMeasure R ∧ R ≪ Q ∧
          Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) R})
      (variationalFreeEnergy Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
        (logLinearCombinationFamily α Qclient Q P)) := by
  rw [variationalFreeEnergy_logLinearCombinationFamily α hP hQQ hZ hHg]
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ] at hHg
  simpa only [inv_one] using
    isLeast_variationalFreeEnergy_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- **Probability-reference variational principle (`EReal` form)** for
`\label{EqApril26at20h06in2026Antibes}` (lines 600–611): when $Q$ is a probability measure, the
minimum of $\int \hat{h}(\theta)\,\mathrm{d}R(\theta) + D_{\mathrm{KL}}(R \Vert Q)$ over
$\{R \in \triangle_Q(\mathcal{M}) \mid \hat{h} \in L^1(R)\}$ is attained at
`logLinearCombinationFamily α Qclient Q P`. -/
theorem isLeast_integral_add_klDiv_logLinearCombinationFamily {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    [IsProbabilityMeasure Q] {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y}
    {P : Fin K → Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    IsLeast
      ((fun R : Measure M ↦
          ((∫ θ, federatedEffectiveObjective α lam n loss (z, θ) ∂R : ℝ) : EReal) +
            (InformationTheory.klDiv R Q : EReal)) ''
        {R : Measure M | IsProbabilityMeasure R ∧ R ≪ Q ∧
          Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) R})
      (((∫ θ, federatedEffectiveObjective α lam n loss (z, θ)
          ∂(logLinearCombinationFamily α Qclient Q P) : ℝ) : EReal) +
        (InformationTheory.klDiv (logLinearCombinationFamily α Qclient Q P) Q : EReal)) := by
  have : IsProbabilityMeasure (logLinearCombinationFamily α Qclient Q P) :=
    (isGibbsProbMeasure_logLinearCombinationFamily α hP hQQ hZ).isProbabilityMeasure
  have hval :
      ((∫ θ, federatedEffectiveObjective α lam n loss (z, θ)
          ∂(logLinearCombinationFamily α Qclient Q P) : ℝ) : EReal) +
        (InformationTheory.klDiv (logLinearCombinationFamily α Qclient Q P) Q : EReal) =
      (helmholtzFreeEnergy Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) :
        EReal) := by
    have hv := variationalFreeEnergy_inv_eq_integral_add_klDiv (Q := Q) 1 hHg
    rw [inv_one, EReal.coe_one, one_mul] at hv
    exact hv.symm.trans (variationalFreeEnergy_logLinearCombinationFamily α hP hQQ hZ hHg)
  rw [hval]
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ] at hHg
  simpa only [inv_one, EReal.coe_one, one_mul] using
    isLeast_integral_add_mul_klDiv_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- **Probability-reference variational principle (`ℝ` form)** for
`\label{EqApril26at20h06in2026Antibes}` (lines 600–611): when $Q$ is a probability measure, the
minimum of $\int \hat{h}(\theta)\,\mathrm{d}R(\theta) + D_{\mathrm{KL}}(R \Vert Q)$ over
$\{R \in \triangle_Q(\mathcal{M}) \mid \hat{h} \in L^1(R),\,
D_{\mathrm{KL}}(R \Vert Q) < \infty\}$ is attained at
`logLinearCombinationFamily α Qclient Q P`. -/
theorem isLeast_integral_add_toReal_klDiv_logLinearCombinationFamily {n : Fin K → ℕ}
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    [IsProbabilityMeasure Q] {lam : Fin K → ℝ} {z : ∀ k : Fin K, Fin (n k) → X × Y}
    {P : Fin K → Measure M} (α : Fin K → ℝ)
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    IsLeast
      ((fun R : Measure M ↦ ∫ θ, federatedEffectiveObjective α lam n loss (z, θ) ∂R +
          (InformationTheory.klDiv R Q).toReal) ''
        {R : Measure M | IsProbabilityMeasure R ∧ R ≪ Q ∧
          Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) R ∧
          InformationTheory.klDiv R Q ≠ ∞})
      (∫ θ, federatedEffectiveObjective α lam n loss (z, θ)
          ∂(logLinearCombinationFamily α Qclient Q P) +
        (InformationTheory.klDiv (logLinearCombinationFamily α Qclient Q P) Q).toReal) := by
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ] at hHg ⊢
  have : IsProbabilityMeasure
      (gibbsMeasure Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))) :=
    isProbabilityMeasure_gibbsMeasure (by simpa using hZ)
  have hne : InformationTheory.klDiv
      (gibbsMeasure Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))) Q ≠ ∞ :=
    klDiv_gibbsMeasure_ref_ne_top (by simpa using hZ) hHg
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy (Q := Q) one_ne_zero hZ
    (by simpa only [inv_one] using hHg) hne
  simp only [inv_one, one_mul, InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero,
    sub_eq_zero] at hgap
  rw [hgap]
  simpa only [inv_one, one_mul] using
    isLeast_integral_add_mul_toReal_klDiv_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- Bounded measurable loss integrability helper: against any finite reference measure $Q$, a
bounded measurable pointwise loss guarantees $Q$-integrability of the federated Boltzmann factor
and integrability of `federatedEffectiveObjective` against the corresponding Gibbs measure. -/
theorem federated_integrable_of_bounded_loss [MeasurableSpace X] [MeasurableSpace Y]
    (α lam : Fin K → ℝ) (n : Fin K → ℕ) {loss : (X × Y) × M → ℝ}
    (hloss : Measurable loss) (hC : ∃ C, ∀ p, |loss p| ≤ C) {Q : Measure M}
    [IsFiniteMeasure Q] (z : ∀ k : Fin K, Fin (n k) → X × Y) :
    Integrable (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q ∧
      Integrable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))
        (gibbsMeasure Q 1 (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ))) := by
  obtain ⟨C, hCp⟩ := hC
  have h_emp : ∀ k θ, |empiricalRisk (n k) loss (z k, θ)| ≤ max C 0 := by
    intro k θ; rw [empiricalRisk_apply]
    rcases eq_or_ne (n k) 0 with hnk0 | hnk
    · simp [hnk0]
    · have h0 : Fin (n k) := ⟨0, Nat.pos_of_ne_zero hnk⟩
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hCp (z k h0, θ))
      calc |(n k : ℝ)⁻¹ * ∑ i : Fin (n k), loss (z k i, θ)|
          = (n k : ℝ)⁻¹ * |∑ i : Fin (n k), loss (z k i, θ)| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        _ ≤ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), |loss (z k i, θ)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (n k : ℝ)⁻¹ * ∑ _i : Fin (n k), C := by gcongr with i; exact hCp (z k i, θ)
        _ = C := by simp [Nat.cast_ne_zero.mpr hnk]
        _ ≤ max C 0 := le_max_left _ _
  have h_bound : ∃ B, ∀ θ, |federatedEffectiveObjective α lam n loss (z, θ)| ≤ B := by
    refine ⟨(∑ k : Fin K, |α k / lam k|) * max C 0, fun θ ↦ ?_⟩
    rw [federatedEffectiveObjective_apply, Finset.sum_mul]
    calc |∑ k : Fin K, (α k / lam k) * empiricalRisk (n k) loss (z k, θ)|
        ≤ ∑ k : Fin K, |(α k / lam k) * empiricalRisk (n k) loss (z k, θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin K, |α k / lam k| * max C 0 := by
          gcongr with k; rw [abs_mul]; gcongr; exact h_emp k θ
  have hm : Measurable (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) :=
    (measurable_federatedEffectiveObjective α lam n hloss).comp
      (measurable_const.prodMk measurable_id)
  have hbound_neg : ∃ B, ∀ θ, |-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ))| ≤ B :=
    let ⟨B, hB⟩ := h_bound; ⟨B, fun θ ↦ by simpa using hB θ⟩
  exact ⟨(integrable_exp_of_bounded (hm.const_mul 1⁻¹).neg hbound_neg).2,
    (integrable_exp_of_bounded hm h_bound).1⟩

end FederatedGibbs

/-! ### General ratio theorem and Corollary 2 -/

section RatioObjective

/-- Under the ratio condition $\alpha_k / \lambda_k = n_k / (n_0 \lambda_0)$, the federated
effective objective coincides pointwise with $\lambda_0^{-1} \mathsf{L}_{n_0}(\mathbf{z}_0,
\theta)$. -/
theorem federatedEffectiveObjective_eq_of_ratio {K : ℕ} [NeZero K] {X Y M : Type*}
    {n : Fin K → ℕ} (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    (loss : (X × Y) × M → ℝ) (z : ∀ k : Fin K, Fin (n k) → X × Y) (θ : M) :
    federatedEffectiveObjective α lam n loss (z, θ) =
      lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ) := by
  rw [federatedEffectiveObjective_apply, empiricalRisk_aggregateDataset hn loss z θ, Finset.mul_sum]
  have hn₀ : ((∑ j, n j : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.sum_pos (fun j _ ↦ hn j) Finset.univ_nonempty).ne'
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hratio k]
  field_simp [hlam₀.ne', hn₀]

end RatioObjective

section CentralizedEquivalence

variable {K : ℕ} {X Y M : Type*} [MeasurableSpace M]

/-- Under the ratio condition $\alpha_k / \lambda_k = n_k / (n_0 \lambda_0)$, the $K$-client
normalized log-linear combination coincides unconditionally with the centralized Gibbs measure
trained on $\mathbf{z}_0$ with regularization $\lambda_0$. -/
theorem logLinearCombinationFamily_eq_centralized_of_ratio [NeZero K] {n : Fin K → ℕ}
    (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    logLinearCombinationFamily α Qclient Q P =
      gibbsMeasure Q lam₀⁻¹ (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)) := by
  rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ]
  have h_obj : (fun θ ↦ federatedEffectiveObjective α lam n loss (z, θ)) =
      fun θ ↦ lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ) :=
    funext fun θ ↦ federatedEffectiveObjective_eq_of_ratio hn hlam₀ hratio loss z θ
  rw [h_obj, ← gibbsMeasure_smul_temp Q lam₀⁻¹ 1, mul_one]

/-- Radon–Nikodym identity with respect to $Q$ for the centralized equivalence under the general
ratio condition. -/
theorem rnDeriv_logLinearCombinationFamily_eq_centralized_of_ratio [NeZero K] {n : Fin K → ℕ}
    (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    (logLinearCombinationFamily α Qclient Q P).rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal
      (Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) /
        gibbsPartition Q lam₀⁻¹
          (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) := by
  rw [logLinearCombinationFamily_eq_centralized_of_ratio hn hlam₀ hratio hP hQQ]
  exact rnDeriv_gibbsMeasure_self Q lam₀⁻¹ _

/-- On a hereditarily Lindelöf space, the centralized Radon–Nikodym identity under the general
ratio condition holds $Q$-almost everywhere on `Q.support`. -/
theorem ae_support_rnDeriv_logLinearCombinationFamily_eq_centralized_of_ratio [NeZero K]
    [TopologicalSpace M] [HereditarilyLindelofSpace M] {n : Fin K → ℕ} (hn : ∀ k, 0 < n k)
    {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    ∀ᵐ θ ∂Q, θ ∈ Q.support → (logLinearCombinationFamily α Qclient Q P).rnDeriv Q θ =
      ENNReal.ofReal
        (Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) /
          gibbsPartition Q lam₀⁻¹
            (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) :=
  ae_support_iff_ae.mpr
    (rnDeriv_logLinearCombinationFamily_eq_centralized_of_ratio hn hlam₀ hratio hP hQQ)

/-- Under the general ratio condition, $Q \neq 0$, and $Q$-integrability of the centralized
Boltzmann factor, `logLinearCombinationFamily α Qclient Q P` is an
$(\mathsf{L}_{n_0}, Q, \lambda_0)$-Gibbs probability measure at $\mathbf{z}_0$. -/
theorem isGibbsProbMeasure_logLinearCombinationFamily_centralized_of_ratio [NeZero K]
    {n : Fin K → ℕ} (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)))) Q) :
    IsGibbsProbMeasure (empiricalRisk (∑ j, n j) loss) Q lam₀ (aggregateDataset z)
      (logLinearCombinationFamily α Qclient Q P) := by
  rw [logLinearCombinationFamily_eq_centralized_of_ratio hn hlam₀ hratio hP hQQ]
  exact isGibbsProbMeasure_gibbsMeasure hlam₀.ne' hZ

/-- Under the general ratio condition, the Kullback–Leibler divergence from the server log-linear
combination to the centralized Gibbs measure vanishes. -/
theorem klDiv_logLinearCombinationFamily_centralized_eq_zero_of_ratio [NeZero K] {n : Fin K → ℕ}
    (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    InformationTheory.klDiv (logLinearCombinationFamily α Qclient Q P)
      (gibbsMeasure Q lam₀⁻¹ (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) =
      0 := by
  rw [logLinearCombinationFamily_eq_centralized_of_ratio hn hlam₀ hratio hP hQQ,
    InformationTheory.klDiv_self]

/-- Under the general ratio condition, the server log-linear combination is a Gibbs free-energy
minimizer for $\mathsf{L}_{n_0}(\mathbf{z}_0, \cdot)$ at regularization $\lambda_0 > 0$. -/
theorem isGibbsMinimizer_centralized_of_ratio [NeZero K] {n : Fin K → ℕ} (hn : ∀ k, 0 < n k)
    {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    IsGibbsMinimizer Q lam₀⁻¹ (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))
      (logLinearCombinationFamily α Qclient Q P) :=
  (isGibbsProbMeasure_logLinearCombinationFamily_centralized_of_ratio
    hn hlam₀ hratio hP hQQ hZ).isGibbsMinimizer hlam₀ hHg

/-- Under the general ratio condition, the server log-linear combination attains the minimum
centralized variational free energy over $\triangle_Q(\mathcal{M})$. -/
theorem isLeast_variationalFreeEnergy_centralized_of_ratio [NeZero K] {n : Fin K → ℕ}
    (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    IsLeast
      ((variationalFreeEnergy Q lam₀⁻¹
          (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) ''
        {R : Measure M | IsProbabilityMeasure R ∧ R ≪ Q ∧
          Integrable (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)) R})
      (variationalFreeEnergy Q lam₀⁻¹
        (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))
        (logLinearCombinationFamily α Qclient Q P)) := by
  rw [logLinearCombinationFamily_eq_centralized_of_ratio hn hlam₀ hratio hP hQQ] at hHg ⊢
  rw [variationalFreeEnergy_gibbsMeasure (inv_pos.2 hlam₀) hZ hHg]
  exact isLeast_variationalFreeEnergy_ac hlam₀ hZ hHg

private lemma ratio_of_inv_sampleSize {K : ℕ} {n : Fin K → ℕ} {α lam : Fin K → ℝ} {lam₀ : ℝ}
    (hlam : ∀ k, lam k = 1 / (n k : ℝ))
    (hα : ∀ k, α k = 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀)) :
    ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀) := by
  intro k; rw [hα k, hlam k, one_div, one_div, div_inv_eq_mul]; ring

/-- **Corollary 2**: when $\lambda_k = 1 / n_k$ and $\alpha_k = 1 / (n_0 \lambda_0)$ for some
$\lambda_0 > 0$, `logLinearCombinationFamily α Qclient Q P` coincides unconditionally with the
centralized Gibbs measure trained on $\mathbf{z}_0$. -/
theorem logLinearCombinationFamily_eq_centralized [NeZero K] {n : Fin K → ℕ} (hn : ∀ k, 0 < n k)
    {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : ∀ k, lam k = 1 / (n k : ℝ)) (hα : ∀ k, α k = 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    logLinearCombinationFamily α Qclient Q P =
      gibbsMeasure Q lam₀⁻¹ (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)) :=
  logLinearCombinationFamily_eq_centralized_of_ratio hn hlam₀
    (ratio_of_inv_sampleSize hlam hα) hP hQQ

/-- Radon–Nikodym identity with respect to $Q$ in Corollary 2. -/
theorem rnDeriv_logLinearCombinationFamily_eq_centralized [NeZero K] {n : Fin K → ℕ}
    (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : ∀ k, lam k = 1 / (n k : ℝ)) (hα : ∀ k, α k = 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    (logLinearCombinationFamily α Qclient Q P).rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal
      (Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) /
        gibbsPartition Q lam₀⁻¹
          (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) :=
  rnDeriv_logLinearCombinationFamily_eq_centralized_of_ratio hn hlam₀
    (ratio_of_inv_sampleSize hlam hα) hP hQQ

/-- On a hereditarily Lindelöf space, the Radon–Nikodym identity of Corollary 2 holds $Q$-almost
everywhere on `Q.support`. -/
theorem ae_support_rnDeriv_logLinearCombinationFamily_eq_centralized [NeZero K]
    [TopologicalSpace M] [HereditarilyLindelofSpace M] {n : Fin K → ℕ} (hn : ∀ k, 0 < n k)
    {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : ∀ k, lam k = 1 / (n k : ℝ)) (hα : ∀ k, α k = 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    ∀ᵐ θ ∂Q, θ ∈ Q.support → (logLinearCombinationFamily α Qclient Q P).rnDeriv Q θ =
      ENNReal.ofReal
        (Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) /
          gibbsPartition Q lam₀⁻¹
            (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) :=
  ae_support_rnDeriv_logLinearCombinationFamily_eq_centralized_of_ratio hn hlam₀
    (ratio_of_inv_sampleSize hlam hα) hP hQQ

/-- Under the hypotheses of Corollary 2, $Q \neq 0$, and $Q$-integrability of the centralized
Boltzmann factor, `logLinearCombinationFamily α Qclient Q P` is an
$(\mathsf{L}_{n_0}, Q, \lambda_0)$-Gibbs probability measure at $\mathbf{z}_0$. -/
theorem isGibbsProbMeasure_logLinearCombinationFamily_centralized [NeZero K] {n : Fin K → ℕ}
    (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : ∀ k, lam k = 1 / (n k : ℝ)) (hα : ∀ k, α k = 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)))) Q) :
    IsGibbsProbMeasure (empiricalRisk (∑ j, n j) loss) Q lam₀ (aggregateDataset z)
      (logLinearCombinationFamily α Qclient Q P) :=
  isGibbsProbMeasure_logLinearCombinationFamily_centralized_of_ratio hn hlam₀
    (ratio_of_inv_sampleSize hlam hα) hP hQQ hZ

/-- In Corollary 2, the Kullback–Leibler divergence from the server log-linear combination to the
centralized Gibbs measure vanishes. -/
theorem klDiv_logLinearCombinationFamily_centralized_eq_zero [NeZero K] {n : Fin K → ℕ}
    (hn : ∀ k, 0 < n k) {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : ∀ k, lam k = 1 / (n k : ℝ)) (hα : ∀ k, α k = 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M}
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k) :
    InformationTheory.klDiv (logLinearCombinationFamily α Qclient Q P)
      (gibbsMeasure Q lam₀⁻¹ (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) =
      0 :=
  klDiv_logLinearCombinationFamily_centralized_eq_zero_of_ratio hn hlam₀
    (ratio_of_inv_sampleSize hlam hα) hP hQQ

/-- In Corollary 2, the server log-linear combination is a Gibbs free-energy minimizer for
$\mathsf{L}_{n_0}(\mathbf{z}_0, \cdot)$ at regularization $\lambda_0 > 0$. -/
theorem isGibbsMinimizer_centralized [NeZero K] {n : Fin K → ℕ} (hn : ∀ k, 0 < n k)
    {α lam : Fin K → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : ∀ k, lam k = 1 / (n k : ℝ)) (hα : ∀ k, α k = 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀))
    {loss : (X × Y) × M → ℝ} {Qclient : Fin K → Measure M} {Q : Measure M} [NeZero Q]
    {z : ∀ k : Fin K, Fin (n k) → X × Y} {P : Fin K → Measure M}
    (hP : ∀ k, IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k))
    (hQQ : ∀ k, Q ≪ Qclient k)
    (hZ : Integrable
      (fun θ ↦ Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)))) Q)
    (hHg : Integrable (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))
      (logLinearCombinationFamily α Qclient Q P)) :
    IsGibbsMinimizer Q lam₀⁻¹ (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))
      (logLinearCombinationFamily α Qclient Q P) :=
  isGibbsMinimizer_centralized_of_ratio hn hlam₀ (ratio_of_inv_sampleSize hlam hα) hP hQQ hZ hHg

end CentralizedEquivalence

end Papers.arxiv_2609_19988
