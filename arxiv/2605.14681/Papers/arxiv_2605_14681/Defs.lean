module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Simone Warzel, "Lower
   bound on the mixing time of $p$-spin glasses", arXiv:2605.14681,
   https://arxiv.org/abs/2605.14681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.DobrushinPoincare
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Definitions and Structural Foundations for Mixing of $p$-Spin Glasses

Foundational definitions, Markov-chain properties, Gaussian disorder structure, covariance
computations, and energy-landscape event predicates for the mixing-time lower bound of Ising
$p$-spin glasses (`arXiv:2605.14681`, Kouraich–Warzel), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14681.criticalBeta`: critical inverse temperature $\sqrt{2 \log 2}$.
- `Papers.arxiv_2605_14681.IsSingleSpinFlipWalk`: single-spin-flip transition matrix condition.
- `Papers.arxiv_2605_14681.pSpinHamiltonian`,
  `Papers.arxiv_2605_14681.gibbsPartition`, `Papers.arxiv_2605_14681.gibbsDist`:
  pure $p$-spin glass Hamiltonian, partition function, and Gibbs probability distribution.
- `Papers.arxiv_2605_14681.standardGlauberMatrix`: standard discrete-time Glauber chain,
  identified with `ProbabilityTheory.heatBathScan`, together with reversibility, primitivity,
  nonnegative spectrum, and the general and specialized spectral-gap mixing-time bounds.
- `Papers.arxiv_2605_14681.IsStandardNormalDisorder`,
  `Papers.arxiv_2605_14681.canonicalDisorderMeasure`,
  `Papers.arxiv_2605_14681.covarianceProfile`: i.i.d. standard Gaussian couplings, joint
  Gaussianity of Hamiltonians and linear combinations, exact covariance identity, and a
  counterexample to the literal printed factor in the source covariance display.
- `Papers.arxiv_2605_14681.hammingBall`, `Papers.arxiv_2605_14681.hammingSphere`,
  `Papers.arxiv_2605_14681.hammingBallCard`, `Papers.arxiv_2605_14681.gaussianDecomp`,
  `Papers.arxiv_2605_14681.largeFluctuationSet`, `Papers.arxiv_2605_14681.inGoodEvent`,
  `Papers.arxiv_2605_14681.goodEvent`: Hamming geometry, Gaussian decomposition, large negative
  fluctuation set, and the good landscape event.

## Source correspondence

In `main.tex` (`arXiv:2605.14681`):
- Eq. `(1.1)` (`main.tex:155-157`): `gibbsPartition`, `gibbsDist`.
- Eq. `(1.2)` (`\label{eq:walk}`, `main.tex:160-162`):
  `sum_abs_isingSpin_sub_div_two_eq_hammingDist`, `IsSingleSpinFlipWalk`,
  `isSingleSpinFlipWalk_iff_sum_abs`.
- `main.tex:165`: `standardGlauberMatrix`, `standardGlauberMatrix_eq_heatBathScan`,
  `isStochasticMatrix_standardGlauberMatrix`, `isReversibleMeasure_standardGlauberMatrix`,
  `isStationaryMeasure_standardGlauberMatrix`, `isPrimitive_standardGlauberMatrix`,
  `nonneg_of_mem_spectrum_standardGlauberMatrix`.
- Eq. `(1.3)` (`\label{eq:pspin}`, `main.tex:166-168`): `pSpinHamiltonian`.
- Eq. `(1.4)` (`\label{eq:covariance}`, `main.tex:171-173`): `covarianceProfile`,
  `integral_pSpinHamiltonian_mul`, `not_integral_pSpinHamiltonian_mul_eq_div_two`.
- Eq. `(1.6)` (`\label{eq_spectral_gap_mixing_bound}`, `main.tex:201-204`):
  `mixingTime_quarter_ge_of_isReversible`, `mixingTime_quarter_le_of_isReversible`,
  `mixingTime_standardGlauberMatrix_quarter_ge`, `mixingTime_standardGlauberMatrix_quarter_le`,
  `log_inf'_gibbsDist_ge`.
- `main.tex:249`: `criticalBeta`.
- `main.tex:298`, `\label{eq:Gdec}` (`main.tex:313`), `\label{def:L}` (`main.tex:318`),
  `\label{def:G}` (`main.tex:323-329`): `hammingBall`, `hammingSphere`, `hammingBallCard`,
  `gaussianDecomp`, `largeFluctuationSet`, `inGoodEvent`, `goodEvent`.

## Formalization Notes

- **Covariance normalization factor in `main.tex` Eq. (`\label{eq:covariance}`, line 172)**:
  For `H(σ) = -N^(-(p-1)/2) ∑_{j_1,…,j_p} g_{j_1,…,j_p} σ_{j_1}⋯σ_{j_p}` with
  `d(σ, τ) = ∑_j |σ_j - τ_j|/2 ∈ {0, …, N}`, each coordinate product satisfies
  `σ_j τ_j = 1 - 2 · 1_{σ_j ≠ τ_j}`, so `∑_j σ_j τ_j = N - 2 d(σ, τ)` and
  `E[H(σ) H(τ)] = N (1 - 2 d(σ, τ) / N)^p` (hence `c_p(r) = (1 - 2r)^p`, matching the use of
  `c_p(r)` in `main.tex` Section 2), whereas the displayed middle expression in `main.tex:172`
  prints `(1 - d(σ, τ)/(2N))^p`. For every `p ≥ 1`, `N = 2`, and `d(σ, τ) = 1`, the actual
  covariance is `0`, while `2 (1 - 1/(2·2))^p = 2 (3/4)^p > 0`
  (`not_integral_pSpinHamiltonian_mul_eq_div_two`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14681

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal

/-! ### 1. Critical inverse temperature and spin-configuration geometry -/

section SpinGeometry

/-- Critical inverse temperature $\beta_c = \sqrt{2 \log 2}$. -/
noncomputable def criticalBeta : ℝ := √(2 * Real.log 2)

/-- Definitional unfolding of `criticalBeta`. -/
theorem criticalBeta_def : criticalBeta = √(2 * Real.log 2) := rfl

/-- The critical inverse temperature $\beta_c$ is strictly positive. -/
theorem criticalBeta_pos : 0 < criticalBeta :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- The critical inverse temperature $\beta_c$ is nonnegative. -/
theorem criticalBeta_nonneg : 0 ≤ criticalBeta := criticalBeta_pos.le

/-- The square of `criticalBeta` equals $2 \log 2$. -/
theorem criticalBeta_sq : criticalBeta ^ 2 = 2 * Real.log 2 :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

private lemma abs_isingSpin_sub_div_two (a b : Bool) :
    |isingSpin a - isingSpin b| / 2 = if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [isingSpin_def]

/-- Half the $\ell^1$ difference of Ising spin vectors equals the Hamming distance. -/
theorem sum_abs_isingSpin_sub_div_two_eq_hammingDist {N : ℕ} (σ τ : Fin N → Bool) :
    (∑ j : Fin N, |isingSpin (σ j) - isingSpin (τ j)| / 2) = (hammingDist σ τ : ℝ) := by
  simp_rw [abs_isingSpin_sub_div_two]
  simp only [hammingDist, Finset.card_filter, Nat.cast_sum, ne_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private lemma isingSpin_mul_eq (a b : Bool) :
    isingSpin a * isingSpin b = 1 - 2 * (if a ≠ b then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> norm_num [isingSpin_def]

/-- Spin overlap sum in terms of dimension $N$ and Hamming distance:
$\sum_{j} \sigma_j \tau_j = N - 2 d(\sigma, \tau)$. -/
theorem sum_isingSpin_mul_eq {N : ℕ} (σ τ : Fin N → Bool) :
    (∑ j : Fin N, isingSpin (σ j) * isingSpin (τ j)) =
      (N : ℝ) - 2 * (hammingDist σ τ : ℝ) := by
  simp_rw [isingSpin_mul_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    hammingDist, Finset.card_filter, Nat.cast_sum, ne_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Single-spin-flip transition-matrix property: $P(\sigma, \tau) = 0$ whenever
$d(\sigma, \tau) > 1$. -/
def IsSingleSpinFlipWalk {N : ℕ} (P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ) : Prop :=
  ∀ σ τ : Fin N → Bool, 1 < hammingDist σ τ → P σ τ = 0

/-- Definitional unfolding of `IsSingleSpinFlipWalk`. -/
theorem isSingleSpinFlipWalk_def {N : ℕ} (P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ) :
    IsSingleSpinFlipWalk P = (∀ σ τ : Fin N → Bool, 1 < hammingDist σ τ → P σ τ = 0) := rfl

/-- Characterization of `IsSingleSpinFlipWalk`. -/
@[simp, grind =]
theorem isSingleSpinFlipWalk_iff {N : ℕ} (P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ) :
    IsSingleSpinFlipWalk P ↔ ∀ σ τ : Fin N → Bool, 1 < hammingDist σ τ → P σ τ = 0 := Iff.rfl

/-- Equivalent formulation of `IsSingleSpinFlipWalk` using $\sum_j |\sigma_j - \tau_j| / 2$. -/
theorem isSingleSpinFlipWalk_iff_sum_abs {N : ℕ}
    (P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ) :
    IsSingleSpinFlipWalk P ↔
      ∀ σ τ : Fin N → Bool,
        1 < (∑ j : Fin N, |isingSpin (σ j) - isingSpin (τ j)| / 2) → P σ τ = 0 := by
  rw [isSingleSpinFlipWalk_iff]
  refine forall₂_congr fun σ τ ↦ ?_
  rw [sum_abs_isingSpin_sub_div_two_eq_hammingDist]
  exact_mod_cast Iff.rfl

end SpinGeometry

/-! ### 2. Pure $p$-spin Hamiltonian and Gibbs distribution -/

section HamiltonianAndGibbs

/-- Pure $p$-spin glass Hamiltonian
$H(\sigma) = -N^{-(p - 1) / 2} \sum_{j_1, \dots, j_p} g_{j_1, \dots, j_p} \sigma_{j_1} \cdots
\sigma_{j_p}$. -/
noncomputable def pSpinHamiltonian {N p : ℕ} (g : (Fin p → Fin N) → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  -((N : ℝ) ^ (((p : ℝ) - 1) / 2))⁻¹ *
    ∑ j : Fin p → Fin N, g j * ∏ k : Fin p, isingSpin (σ (j k))

/-- Definitional unfolding of `pSpinHamiltonian`. -/
theorem pSpinHamiltonian_def {N p : ℕ} (g : (Fin p → Fin N) → ℝ) (σ : Fin N → Bool) :
    pSpinHamiltonian g σ =
      -((N : ℝ) ^ (((p : ℝ) - 1) / 2))⁻¹ *
        ∑ j : Fin p → Fin N, g j * ∏ k : Fin p, isingSpin (σ (j k)) := rfl

/-- Gibbs partition function $Z_N(\beta) = \sum_{\sigma} \exp(-\beta H(\sigma))$. -/
noncomputable def gibbsPartition {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (-β * H σ)

/-- Definitional unfolding of `gibbsPartition`. -/
theorem gibbsPartition_def {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    gibbsPartition H β = ∑ σ : Fin N → Bool, Real.exp (-β * H σ) := rfl

/-- The Gibbs partition function is strictly positive. -/
theorem gibbsPartition_pos {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    0 < gibbsPartition H β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs probability distribution $\pi(\sigma) = Z_N(\beta)^{-1} \exp(-\beta H(\sigma))$. -/
noncomputable def gibbsDist {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ)
    (σ : Fin N → Bool) : ℝ :=
  (gibbsPartition H β)⁻¹ * Real.exp (-β * H σ)

/-- Definitional unfolding of `gibbsDist`. -/
theorem gibbsDist_def {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) (σ : Fin N → Bool) :
    gibbsDist H β σ = (gibbsPartition H β)⁻¹ * Real.exp (-β * H σ) := rfl

/-- Every Gibbs probability weight is strictly positive. -/
theorem gibbsDist_pos {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) (σ : Fin N → Bool) :
    0 < gibbsDist H β σ :=
  mul_pos (inv_pos.mpr (gibbsPartition_pos H β)) (Real.exp_pos _)

/-- Every Gibbs probability weight is nonnegative. -/
theorem gibbsDist_nonneg {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) (σ : Fin N → Bool) :
    0 ≤ gibbsDist H β σ := (gibbsDist_pos H β σ).le

/-- The Gibbs weights sum to $1$ over `Fin N → Bool`. -/
theorem sum_gibbsDist_eq_one {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    ∑ σ : Fin N → Bool, gibbsDist H β σ = 1 := by
  simp only [gibbsDist_def, ← Finset.mul_sum, ← gibbsPartition_def]
  exact inv_mul_cancel₀ (gibbsPartition_pos H β).ne'

/-- `gibbsDist H β` is a finite probability distribution on `Fin N → Bool`. -/
theorem isProbDist_gibbsDist {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    IsProbDist (gibbsDist H β) :=
  isProbDist_iff.mpr ⟨gibbsDist_nonneg H β, sum_gibbsDist_eq_one H β⟩

/-- Ratio of two Gibbs probabilities: $\pi(\tau) / \pi(\sigma) = \exp(\beta (H(\sigma) -
H(\tau)))$. -/
theorem gibbsDist_div_gibbsDist {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ)
    (σ τ : Fin N → Bool) :
    gibbsDist H β τ / gibbsDist H β σ = Real.exp (β * (H σ - H τ)) := by
  have hZ : gibbsPartition H β ≠ 0 := (gibbsPartition_pos H β).ne'
  rw [gibbsDist_def, gibbsDist_def, mul_div_mul_left _ _ (inv_ne_zero hZ), ← Real.exp_sub]
  congr 1; ring

/-- Uniform lower bound on $\log \min_\sigma \pi(\sigma)$ when $|H(\sigma)| \le M$ and $\beta \ge
0$. -/
theorem log_inf'_gibbsDist_ge {N : ℕ} (H : (Fin N → Bool) → ℝ) {β M : ℝ} (hβ : 0 ≤ β)
    (hM : ∀ σ : Fin N → Bool, |H σ| ≤ M) :
    -(2 * β * M + (N : ℝ) * Real.log 2) ≤
      Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β)) := by
  have hZ_le : gibbsPartition H β ≤ (2 : ℝ) ^ N * Real.exp (β * M) := by
    calc gibbsPartition H β
        = ∑ σ : Fin N → Bool, Real.exp (-β * H σ) := rfl
      _ ≤ ∑ _σ : Fin N → Bool, Real.exp (β * M) := by
          refine Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr ?_
          have hσ := (abs_le.mp (hM σ)).1
          nlinarith
      _ = (2 : ℝ) ^ N * Real.exp (β * M) := by
          simp [Finset.sum_const, Finset.card_univ]
  have hlow_pos : 0 < ((2 : ℝ) ^ N)⁻¹ * Real.exp (-(2 * β * M)) := by positivity
  have hinf_ge : ((2 : ℝ) ^ N)⁻¹ * Real.exp (-(2 * β * M)) ≤
      Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β) := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ ?_
    have hexp : Real.exp (-(β * M)) ≤ Real.exp (-β * H σ) := by
      refine Real.exp_le_exp.mpr ?_
      have hσ := (abs_le.mp (hM σ)).2
      nlinarith
    have hZ_inv : ((2 : ℝ) ^ N * Real.exp (β * M))⁻¹ ≤ (gibbsPartition H β)⁻¹ :=
      (inv_le_inv₀ (by positivity) (gibbsPartition_pos H β)).mpr hZ_le
    calc ((2 : ℝ) ^ N)⁻¹ * Real.exp (-(2 * β * M))
        = ((2 : ℝ) ^ N)⁻¹ * (Real.exp (-(β * M)) * Real.exp (-(β * M))) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = ((2 : ℝ) ^ N * Real.exp (β * M))⁻¹ * Real.exp (-(β * M)) := by
          rw [mul_inv, ← Real.exp_neg, mul_assoc]
      _ ≤ (gibbsPartition H β)⁻¹ * Real.exp (-β * H σ) :=
          mul_le_mul hZ_inv hexp (Real.exp_pos _).le (inv_nonneg.mpr (gibbsPartition_pos H β).le)
      _ = gibbsDist H β σ := rfl
  have hlog := Real.log_le_log hlow_pos hinf_ge
  have hlog_lhs : Real.log (((2 : ℝ) ^ N)⁻¹ * Real.exp (-(2 * β * M))) =
      -(2 * β * M + (N : ℝ) * Real.log 2) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_pow,
      Real.log_exp]
    ring
  linarith

end HamiltonianAndGibbs

/-! ### 3. Standard Glauber Markov chain and spectral-gap mixing bounds -/

section GlauberChain

/-- Standard discrete-time single-spin-flip Glauber Markov chain for a Hamiltonian $H$ at inverse
temperature $\beta$. -/
noncomputable def standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℝ :=
  Matrix.of fun σ τ ↦
    if σ = τ then
      1 - ∑ ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1),
        (N : ℝ)⁻¹ * (1 + Real.exp (β * (H ω - H σ)))⁻¹
    else if hammingDist σ τ = 1 then
      (N : ℝ)⁻¹ * (1 + Real.exp (β * (H τ - H σ)))⁻¹
    else 0

/-- Definitional unfolding of `standardGlauberMatrix`. -/
theorem standardGlauberMatrix_def {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    standardGlauberMatrix H β = Matrix.of fun σ τ ↦
      if σ = τ then
        1 - ∑ ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1),
          (N : ℝ)⁻¹ * (1 + Real.exp (β * (H ω - H σ)))⁻¹
      else if hammingDist σ τ = 1 then
        (N : ℝ)⁻¹ * (1 + Real.exp (β * (H τ - H σ)))⁻¹
      else 0 := rfl

/-- Entrywise evaluation of `standardGlauberMatrix`. -/
theorem standardGlauberMatrix_apply {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ)
    (σ τ : Fin N → Bool) :
    standardGlauberMatrix H β σ τ =
      if σ = τ then
        1 - ∑ ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1),
          (N : ℝ)⁻¹ * (1 + Real.exp (β * (H ω - H σ)))⁻¹
      else if hammingDist σ τ = 1 then
        (N : ℝ)⁻¹ * (1 + Real.exp (β * (H τ - H σ)))⁻¹
      else 0 := rfl

/-- Diagonal entry of `standardGlauberMatrix`. -/
@[simp, grind =]
theorem standardGlauberMatrix_diag {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ)
    (σ : Fin N → Bool) :
    standardGlauberMatrix H β σ σ =
      1 - ∑ ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1),
        (N : ℝ)⁻¹ * (1 + Real.exp (β * (H ω - H σ)))⁻¹ := by
  simp [standardGlauberMatrix_apply]

/-- Off-diagonal entry of `standardGlauberMatrix` at Hamming distance $1$. -/
theorem standardGlauberMatrix_of_hammingDist_eq_one {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ)
    {σ τ : Fin N → Bool} (hd : hammingDist σ τ = 1) :
    standardGlauberMatrix H β σ τ = (N : ℝ)⁻¹ * (1 + Real.exp (β * (H τ - H σ)))⁻¹ := by
  have hne : σ ≠ τ := fun h ↦ by subst h; simp at hd
  rw [standardGlauberMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  simp [hd]

/-- Off-diagonal entries of `standardGlauberMatrix` vanish when $d(\sigma, \tau) > 1$. -/
theorem standardGlauberMatrix_eq_zero_of_one_lt_hammingDist {N : ℕ} (H : (Fin N → Bool) → ℝ)
    (β : ℝ) {σ τ : Fin N → Bool} (hd : 1 < hammingDist σ τ) :
    standardGlauberMatrix H β σ τ = 0 := by
  have hne : σ ≠ τ := fun h ↦ by subst h; simp at hd
  rw [standardGlauberMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  simp [hd.ne']

/-- `standardGlauberMatrix H β` satisfies `IsSingleSpinFlipWalk`. -/
theorem isSingleSpinFlipWalk_standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    IsSingleSpinFlipWalk (standardGlauberMatrix H β) :=
  fun _ _ hd ↦ standardGlauberMatrix_eq_zero_of_one_lt_hammingDist H β hd

private lemma filter_hammingDist_eq_one_eq_image {N : ℕ} (σ : Fin N → Bool) :
    Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1) = Finset.univ.image (isingFlipSite σ) := by
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    hammingDist_eq_one_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩

/-- Every diagonal entry of `standardGlauberMatrix H β` is strictly positive. -/
theorem standardGlauberMatrix_diag_pos {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ)
    (σ : Fin N → Bool) : 0 < standardGlauberMatrix H β σ σ := by
  rw [standardGlauberMatrix_diag]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hfilt : Finset.univ.filter (fun ω : Fin 0 → Bool ↦ hammingDist σ ω = 1) = ∅ := by
      rw [filter_hammingDist_eq_one_eq_image]; simp
    rw [hfilt]; simp
  · have hsum_lt :
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1),
          (N : ℝ)⁻¹ * (1 + Real.exp (β * (H ω - H σ)))⁻¹) < 1 := by
      have hne : (Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1)).Nonempty := by
        rw [filter_hammingDist_eq_one_eq_image]
        exact ⟨isingFlipSite σ ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hterm : ∀ ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1),
          (N : ℝ)⁻¹ * (1 + Real.exp (β * (H ω - H σ)))⁻¹ < (N : ℝ)⁻¹ := fun ω _ ↦ by
        have hexp : 0 < Real.exp (β * (H ω - H σ)) := Real.exp_pos _
        have hlt1 : (1 + Real.exp (β * (H ω - H σ)))⁻¹ < 1 :=
          (inv_lt_one_of_one_lt₀ (by linarith))
        simpa using mul_lt_mul_of_pos_left hlt1 (inv_pos.mpr (Nat.cast_pos.mpr hN))
      have hcard : (Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1)).card = N := by
        rw [filter_hammingDist_eq_one_eq_image,
          Finset.card_image_of_injective _ (fun _ _ h ↦ isingFlipSite_injective_site h),
          Finset.card_univ, Fintype.card_fin]
      calc (∑ ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1),
              (N : ℝ)⁻¹ * (1 + Real.exp (β * (H ω - H σ)))⁻¹)
          < ∑ _ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1), (N : ℝ)⁻¹ :=
            Finset.sum_lt_sum_of_nonempty hne hterm
        _ = (N : ℝ) * (N : ℝ)⁻¹ := by simp [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
    linarith

/-- Every Hamming-distance-$1$ transition entry of `standardGlauberMatrix H β` is strictly
positive. -/
theorem standardGlauberMatrix_pos_of_hammingDist_eq_one {N : ℕ} (H : (Fin N → Bool) → ℝ)
    (β : ℝ) {σ τ : Fin N → Bool} (hd : hammingDist σ τ = 1) :
    0 < standardGlauberMatrix H β σ τ := by
  have hN : 0 < N := by
    have := hd ▸ hammingDist_le_card_fintype (x := σ) (y := τ)
    simp only [Fintype.card_fin] at this
    omega
  rw [standardGlauberMatrix_of_hammingDist_eq_one H β hd]
  positivity

/-- `standardGlauberMatrix H β` is a row-stochastic matrix. -/
theorem isStochasticMatrix_standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    IsStochasticMatrix (standardGlauberMatrix H β) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
  · by_cases hst : σ = τ
    · subst hst; exact (standardGlauberMatrix_diag_pos H β σ).le
    · rw [standardGlauberMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hst h).elim)]
      split_ifs <;> positivity
  · rw [← Finset.add_sum_erase Finset.univ (standardGlauberMatrix H β σ) (Finset.mem_univ σ),
      standardGlauberMatrix_diag]
    have hsub : Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1) ⊆ Finset.univ.erase σ := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ ω⟩
      subst h; simp at hω
    have hsum_off :
        ∑ τ ∈ Finset.univ.erase σ, standardGlauberMatrix H β σ τ =
          ∑ ω ∈ Finset.univ.filter (fun ω ↦ hammingDist σ ω = 1),
            (N : ℝ)⁻¹ * (1 + Real.exp (β * (H ω - H σ)))⁻¹ := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hhd : hammingDist σ ω = 1 := (Finset.mem_filter.mp hω).2
        exact standardGlauberMatrix_of_hammingDist_eq_one H β hhd
      · intro τ hτ hnot
        have hne : σ ≠ τ := (Finset.mem_erase.mp hτ).1.symm
        have hhd : hammingDist σ τ ≠ 1 := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, h⟩)
        rw [standardGlauberMatrix_apply]
        simp [hne, hhd]
    rw [hsum_off]; ring

/-- `standardGlauberMatrix H β` is reversible with respect to `gibbsDist H β`. -/
theorem isReversibleMeasure_standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    IsReversibleMeasure (standardGlauberMatrix H β) (gibbsDist H β) := by
  intro σ τ
  by_cases hst : σ = τ
  · subst hst; rfl
  · by_cases hd : hammingDist σ τ = 1
    · have hd' : hammingDist τ σ = 1 := by rwa [hammingDist_comm]
      rw [standardGlauberMatrix_of_hammingDist_eq_one H β hd,
        standardGlauberMatrix_of_hammingDist_eq_one H β hd',
        gibbsDist_def, gibbsDist_def]
      have hden1 : 1 + Real.exp (β * (H τ - H σ)) ≠ 0 := by positivity
      have hden2 : 1 + Real.exp (β * (H σ - H τ)) ≠ 0 := by positivity
      have hexp :
          Real.exp (-β * H σ) * (1 + Real.exp (β * (H σ - H τ))) =
            Real.exp (-β * H τ) * (1 + Real.exp (β * (H τ - H σ))) := by
        rw [mul_add, mul_add, mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
        have h1 : -β * H σ + β * (H σ - H τ) = -β * H τ := by ring
        have h2 : -β * H τ + β * (H τ - H σ) = -β * H σ := by ring
        rw [h1, h2, add_comm]
      calc (gibbsPartition H β)⁻¹ * Real.exp (-β * H σ) *
              ((N : ℝ)⁻¹ * (1 + Real.exp (β * (H τ - H σ)))⁻¹)
          = ((gibbsPartition H β)⁻¹ * (N : ℝ)⁻¹) *
              (Real.exp (-β * H σ) / (1 + Real.exp (β * (H τ - H σ)))) := by
            rw [div_eq_mul_inv]; ring
        _ = ((gibbsPartition H β)⁻¹ * (N : ℝ)⁻¹) *
              (Real.exp (-β * H τ) / (1 + Real.exp (β * (H σ - H τ)))) := by
            congr 1; exact (div_eq_div_iff hden1 hden2).mpr hexp
        _ = (gibbsPartition H β)⁻¹ * Real.exp (-β * H τ) *
              ((N : ℝ)⁻¹ * (1 + Real.exp (β * (H σ - H τ)))⁻¹) := by
            rw [div_eq_mul_inv]; ring
    · have hd' : hammingDist τ σ ≠ 1 := by rwa [hammingDist_comm]
      rw [standardGlauberMatrix_apply, standardGlauberMatrix_apply]
      simp [hst, Ne.symm hst, hd, hd']

/-- `gibbsDist H β` is stationary for `standardGlauberMatrix H β`. -/
theorem isStationaryMeasure_standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    IsStationaryMeasure (standardGlauberMatrix H β) (gibbsDist H β) :=
  (isReversibleMeasure_standardGlauberMatrix H β).isStationaryMeasure
    (isStochasticMatrix_standardGlauberMatrix H β)

/-- When $N > 0$, `standardGlauberMatrix H β` coincides with the random-scan heat-bath transition
matrix `ProbabilityTheory.heatBathScan (gibbsDist H β)`. -/
theorem standardGlauberMatrix_eq_heatBathScan {N : ℕ} (hN : 0 < N)
    (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    standardGlauberMatrix H β = heatBathScan (gibbsDist H β) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hoff : ∀ σ τ : Fin N → Bool, σ ≠ τ →
      standardGlauberMatrix H β σ τ = heatBathScan (gibbsDist H β) σ τ := by
    intro σ τ hne
    by_cases hd : hammingDist σ τ = 1
    · obtain ⟨i, rfl⟩ := hammingDist_eq_one_iff.mp hd
      have hupd : isingFlipSite σ i = Function.update σ i (!σ i) := rfl
      rw [standardGlauberMatrix_of_hammingDist_eq_one H β hd, hupd,
        heatBathScan_apply_update_of_ne (gibbsDist H β) σ i (by cases σ i <;> simp)]
      simp only [Fintype.card_fin, siteCondDist_def, siteCondMass_def, Fintype.sum_bool]
      have hmass :
          gibbsDist H β (Function.update σ i true) +
              gibbsDist H β (Function.update σ i false) =
            gibbsDist H β σ + gibbsDist H β (Function.update σ i (!σ i)) := by
        cases hσi : σ i
        · simp only [Bool.not_false]
          rw [show Function.update σ i false = σ from by rw [← hσi, Function.update_eq_self],
            add_comm]
        · simp only [Bool.not_true]
          rw [show Function.update σ i true = σ from by rw [← hσi, Function.update_eq_self]]
      rw [hmass]
      congr 1
      have hτ_pos : 0 < gibbsDist H β (Function.update σ i (!σ i)) := gibbsDist_pos H β _
      have hdiv : gibbsDist H β σ / gibbsDist H β (Function.update σ i (!σ i)) =
          Real.exp (β * (H (Function.update σ i (!σ i)) - H σ)) :=
        gibbsDist_div_gibbsDist H β _ _
      rw [← hdiv]
      have hsum_pos :
          0 < gibbsDist H β σ + gibbsDist H β (Function.update σ i (!σ i)) :=
        add_pos (gibbsDist_pos H β _) hτ_pos
      have hmul :
          (gibbsDist H β (Function.update σ i (!σ i)) /
              (gibbsDist H β σ + gibbsDist H β (Function.update σ i (!σ i)))) *
            (1 + gibbsDist H β σ / gibbsDist H β (Function.update σ i (!σ i))) = 1 := by
        field_simp [hτ_pos.ne', hsum_pos.ne']
        ring
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    · have hd2 : 2 ≤ hammingDist σ τ := by
        have hpos : 0 < hammingDist σ τ := hammingDist_pos.mpr hne
        omega
      rw [standardGlauberMatrix_eq_zero_of_one_lt_hammingDist H β hd2]
      exact (heatBathScan_apply_eq_zero_of_two_le_card_ne (gibbsDist H β)
        (by simpa [hammingDist, ne_comm] using hd2)).symm
  ext σ τ
  by_cases hst : σ = τ
  · subst hst
    have hr1 := (isStochasticMatrix_standardGlauberMatrix H β).row_sum σ
    have hr2 := (isStochasticMatrix_heatBathScan (gibbsDist_pos H β)).row_sum σ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ)] at hr1 hr2
    have heq : ∑ x ∈ Finset.univ.erase σ, standardGlauberMatrix H β σ x =
        ∑ x ∈ Finset.univ.erase σ, heatBathScan (gibbsDist H β) σ x :=
      Finset.sum_congr rfl fun x hx ↦ hoff σ x (Finset.mem_erase.mp hx).1.symm
    linarith
  · exact hoff σ τ hst

private lemma pow_standardGlauberMatrix_pos_of_hammingDist_le {N : ℕ}
    (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    ∀ n : ℕ, ∀ {σ τ : Fin N → Bool}, hammingDist σ τ ≤ n →
      0 < (standardGlauberMatrix H β ^ n) σ τ := by
  set P := standardGlauberMatrix H β
  have hnnP := (isStochasticMatrix_standardGlauberMatrix H β).nonneg
  intro n
  induction n with
  | zero =>
    intro σ τ hd
    rw [eq_of_hammingDist_eq_zero (Nat.le_zero.mp hd)]
    simp
  | succ n ih =>
    intro σ τ hd
    rw [pow_succ', Matrix.mul_apply]
    have hnnPn := ((isStochasticMatrix_standardGlauberMatrix H β).pow n).nonneg
    refine (Finset.sum_pos_iff_of_nonneg fun η _ ↦ mul_nonneg (hnnP σ η) (hnnPn η τ)).mpr ?_
    by_cases hst : σ = τ
    · subst hst
      exact ⟨σ, Finset.mem_univ σ,
        mul_pos (standardGlauberMatrix_diag_pos H β σ) (ih (by simp))⟩
    · obtain ⟨v, hv⟩ : ∃ v : Fin N, σ v ≠ τ v := by
        by_contra hall
        push Not at hall
        exact hst (funext hall)
      have hdec : hammingDist (isingFlipSite σ v) τ ≤ n := by
        have := hammingDist_isingFlipSite_add_one hv
        omega
      exact ⟨isingFlipSite σ v, Finset.mem_univ _,
        mul_pos (standardGlauberMatrix_pos_of_hammingDist_eq_one H β
          (hammingDist_isingFlipSite_self σ v)) (ih hdec)⟩

/-- `standardGlauberMatrix H β` is primitive for all $N, H, \beta$. -/
theorem isPrimitive_standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    (standardGlauberMatrix H β).IsPrimitive :=
  ⟨(isStochasticMatrix_standardGlauberMatrix H β).nonneg, N + 1, Nat.succ_pos N,
    fun _ _ ↦ pow_standardGlauberMatrix_pos_of_hammingDist_le H β (N + 1)
      (hammingDist_le_card_fintype.trans (by simp))⟩

/-- `standardGlauberMatrix H β` is irreducible for all $N, H, \beta$. -/
theorem isIrreducible_standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    (standardGlauberMatrix H β).IsIrreducible :=
  (isPrimitive_standardGlauberMatrix H β).isIrreducible

/-- `standardGlauberMatrix H β` is aperiodic for all $N, H, \beta$. -/
theorem isAperiodic_standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    (standardGlauberMatrix H β).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_standardGlauberMatrix H β)).2

/-- Every real eigenvalue of `standardGlauberMatrix H β` is nonnegative. -/
theorem nonneg_of_mem_spectrum_standardGlauberMatrix {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ)
    {r : ℝ} (hr : r ∈ spectrum ℝ (standardGlauberMatrix H β)) : 0 ≤ r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : standardGlauberMatrix H β = 1 := by
      ext σ τ
      have hst : σ = τ := Subsingleton.elim σ τ
      subst hst
      have hfilt : Finset.univ.filter (fun ω : Fin 0 → Bool ↦ hammingDist σ ω = 1) = ∅ := by
        rw [filter_hammingDist_eq_one_eq_image]; simp
      rw [standardGlauberMatrix_diag, hfilt]
      simp
    rw [h1] at hr
    by_cases hr1 : r = 1
    · subst hr1; exact zero_le_one
    · exfalso
      apply hr
      rw [resolventSet, Set.mem_ofPred_eq]
      have hu : IsUnit (r - 1) := (sub_ne_zero.mpr hr1).isUnit
      have hmap : algebraMap ℝ (Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℝ) (r - 1) =
          algebraMap ℝ (Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℝ) r - 1 := by
        rw [map_sub, map_one]
      rw [← hmap]
      exact hu.map (algebraMap ℝ _)
  · rw [standardGlauberMatrix_eq_heatBathScan hN] at hr
    exact nonneg_of_mem_spectrum_heatBathScan (gibbsDist_pos H β) hr

private lemma secondEigenvalue_eq_zero_of_subsingleton {S : Type*} [Fintype S] [DecidableEq S]
    [Subsingleton S] [Nonempty S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    P.secondEigenvalue = 0 := by
  have h1 : P = 1 := by
    ext x y
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    have hrow := hP.row_sum x
    rw [Fintype.sum_subsingleton _ x] at hrow
    simp [hrow]
  have hcp : P.charpoly = Polynomial.X - Polynomial.C 1 := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    rw [h1, ← Matrix.diagonal_one, Matrix.charpoly_diagonal, Fintype.prod_subsingleton _ x₀]
  have hset : {r : ℝ | (r ≠ 1 ∧ P.charpoly.IsRoot r) ∨
      (r = 1 ∧ 2 ≤ P.charpoly.rootMultiplicity 1)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨hr1, hroot⟩
      rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hroot
      exact hr1 hroot
    · rintro ⟨rfl, hm⟩
      rw [hcp, Polynomial.rootMultiplicity_X_sub_C] at hm
      simp at hm
  rw [Matrix.secondEigenvalue_def, hset, Real.sSup_empty]

/-- Lower bound on the $\frac{1}{4}$-mixing time of a reversible primitive stochastic Markov chain
with nonnegative real spectrum in terms of its second largest eigenvalue. -/
theorem mixingTime_quarter_ge_of_isReversible {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r) :
    Real.log 2 * ((1 - P.secondEigenvalue)⁻¹ - 1) ≤ (P.mixingTime π (1 / 4) : ℝ) := by
  by_cases hnt : Nontrivial S
  · have hstat : IsStationaryMeasure P π := hrev.isStationaryMeasure hP
    have hπ_pos := hπ.pos_of_isIrreducible_of_isStationaryMeasure hPrim.isIrreducible hstat
    have hAbs := Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg
      hP hrev hπ hπ_pos hspec
    have hbd := Matrix.relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime
      hP hPrim hrev hπ (by norm_num : (0 : ℝ) < 1 / 4)
    rw [Matrix.relaxationTime_def, Matrix.absSpectralGap_def, hAbs, one_div,
      show (2 * (1 / 4 : ℝ))⁻¹ = 2 by norm_num, mul_comm] at hbd
    exact hbd
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [secondEigenvalue_eq_zero_of_subsingleton hP]
    norm_num

/-- Upper bound on the $\frac{1}{4}$-mixing time of a reversible primitive stochastic Markov chain
with nonnegative real spectrum in terms of its second largest eigenvalue and $\min \pi$. -/
theorem mixingTime_quarter_le_of_isReversible {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r) :
    (P.mixingTime π (1 / 4) : ℝ) ≤
      (Real.log 4 - Real.log (Finset.univ.inf' Finset.univ_nonempty π)) /
        (1 - P.secondEigenvalue) := by
  by_cases hnt : Nontrivial S
  · have hstat : IsStationaryMeasure P π := hrev.isStationaryMeasure hP
    have hπ_pos := hπ.pos_of_isIrreducible_of_isStationaryMeasure hPrim.isIrreducible hstat
    have hAbs := Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg
      hP hrev hπ hπ_pos hspec
    have hm_pos : 0 < Finset.univ.inf' Finset.univ_nonempty π :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hπ_pos x
    have hbd := Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one
      hP hPrim hrev hπ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    rw [Matrix.relaxationTime_def, Matrix.absSpectralGap_def, hAbs,
      show ((1 / 4 : ℝ) * Finset.univ.inf' Finset.univ_nonempty π)⁻¹ =
        4 / Finset.univ.inf' Finset.univ_nonempty π by field_simp,
      Real.log_div (by norm_num) hm_pos.ne', one_div_mul_eq_div] at hbd
    exact hbd
  · rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨x₀⟩ := ‹Nonempty S›
    have hπ1 : ∀ x : S, π x = 1 := fun x ↦ by
      have hsum := hπ.sum_eq_one
      rw [Fintype.sum_subsingleton _ x] at hsum
      exact hsum
    have hinf1 : Finset.univ.inf' Finset.univ_nonempty π = 1 :=
      le_antisymm ((Finset.inf'_le π (Finset.mem_univ x₀)).trans_eq (hπ1 x₀))
        (Finset.le_inf' Finset.univ_nonempty π fun x _ ↦ (hπ1 x).ge)
    have hmix0 : P.mixingTime π (1 / 4) = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      change P.maxTvDist π 0 ≤ 1 / 4
      rw [Matrix.maxTvDist_eq_sup']
      refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
      have hrow : (P ^ 0) x = π := by
        ext y
        have hxy : x = y := Subsingleton.elim x y
        subst hxy
        simp [hπ1 x]
      rw [hrow, tvDistVec_self]
      norm_num
    rw [hmix0, hinf1, secondEigenvalue_eq_zero_of_subsingleton hP, Real.log_one, sub_zero,
      sub_zero, div_one, Nat.cast_zero]
    exact Real.log_nonneg (by norm_num)

/-- Spectral-gap lower bound on the $\frac{1}{4}$-mixing time of `standardGlauberMatrix H β`. -/
theorem mixingTime_standardGlauberMatrix_quarter_ge {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    Real.log 2 * ((1 - (standardGlauberMatrix H β).secondEigenvalue)⁻¹ - 1) ≤
      ((standardGlauberMatrix H β).mixingTime (gibbsDist H β) (1 / 4) : ℝ) :=
  mixingTime_quarter_ge_of_isReversible
    (isStochasticMatrix_standardGlauberMatrix H β)
    (isPrimitive_standardGlauberMatrix H β)
    (isReversibleMeasure_standardGlauberMatrix H β)
    (isProbDist_gibbsDist H β)
    (fun _ hr ↦ nonneg_of_mem_spectrum_standardGlauberMatrix H β hr)

/-- Spectral-gap upper bound on the $\frac{1}{4}$-mixing time of `standardGlauberMatrix H β`. -/
theorem mixingTime_standardGlauberMatrix_quarter_le {N : ℕ} (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    ((standardGlauberMatrix H β).mixingTime (gibbsDist H β) (1 / 4) : ℝ) ≤
      (Real.log 4 - Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β))) /
        (1 - (standardGlauberMatrix H β).secondEigenvalue) :=
  mixingTime_quarter_le_of_isReversible
    (isStochasticMatrix_standardGlauberMatrix H β)
    (isPrimitive_standardGlauberMatrix H β)
    (isReversibleMeasure_standardGlauberMatrix H β)
    (isProbDist_gibbsDist H β)
    (fun _ hr ↦ nonneg_of_mem_spectrum_standardGlauberMatrix H β hr)

end GlauberChain

/-! ### 4. Gaussian disorder, joint Gaussianity, covariance, and Eq. (1.3) counterexample -/

section GaussianDisorder

/-- Independent standard normal disorder couplings $g_{j_1, \dots, j_p} \sim \mathcal{N}(0, 1)$. -/
def IsStandardNormalDisorder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N p : ℕ}
    (g : Ω → (Fin p → Fin N) → ℝ) : Prop :=
  iIndepFun (fun j ω ↦ g ω j) μ ∧ ∀ j : Fin p → Fin N, HasLaw (fun ω ↦ g ω j) (gaussianReal 0 1) μ

/-- Definitional unfolding of `IsStandardNormalDisorder`. -/
theorem isStandardNormalDisorder_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N p : ℕ}
    (g : Ω → (Fin p → Fin N) → ℝ) :
    IsStandardNormalDisorder μ g =
      (iIndepFun (fun j ω ↦ g ω j) μ ∧
        ∀ j : Fin p → Fin N, HasLaw (fun ω ↦ g ω j) (gaussianReal 0 1) μ) := rfl

/-- Characterization of `IsStandardNormalDisorder`. -/
@[simp, grind =]
theorem isStandardNormalDisorder_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N p : ℕ}
    (g : Ω → (Fin p → Fin N) → ℝ) :
    IsStandardNormalDisorder μ g ↔
      iIndepFun (fun j ω ↦ g ω j) μ ∧
        ∀ j : Fin p → Fin N, HasLaw (fun ω ↦ g ω j) (gaussianReal 0 1) μ := Iff.rfl

/-- Coordinatewise independence extracted from `IsStandardNormalDisorder`. -/
theorem IsStandardNormalDisorder.indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ}
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g) :
    iIndepFun (fun j ω ↦ g ω j) μ := hg.1

/-- Coordinatewise standard-normal law extracted from `IsStandardNormalDisorder`. -/
theorem IsStandardNormalDisorder.hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ}
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g) (j : Fin p → Fin N) :
    HasLaw (fun ω ↦ g ω j) (gaussianReal 0 1) μ := hg.2 j

/-- Any measure supporting `IsStandardNormalDisorder` is a probability measure. -/
theorem IsStandardNormalDisorder.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) : IsProbabilityMeasure μ :=
  hg.indep.isProbabilityMeasure

/-- Canonical product Gaussian probability measure on disorder tensors `(Fin p → Fin N) → ℝ`. -/
noncomputable def canonicalDisorderMeasure (N p : ℕ) : Measure ((Fin p → Fin N) → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- Definitional unfolding of `canonicalDisorderMeasure`. -/
theorem canonicalDisorderMeasure_def (N p : ℕ) :
    canonicalDisorderMeasure N p = Measure.pi fun _ ↦ gaussianReal 0 1 := rfl

/-- The identity map on `canonicalDisorderMeasure N p` satisfies `IsStandardNormalDisorder`. -/
theorem isStandardNormalDisorder_canonicalDisorderMeasure (N p : ℕ) :
    IsStandardNormalDisorder (canonicalDisorderMeasure N p) id := by
  refine ⟨?_, fun j ↦ (measurePreserving_eval (fun _ : Fin p → Fin N ↦ gaussianReal 0 1) j).hasLaw⟩
  exact iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id

/-- Normalized $p$-spin covariance profile $c_p(r) = (1 - 2r)^p$. -/
def covarianceProfile (p : ℕ) (r : ℝ) : ℝ := (1 - 2 * r) ^ p

/-- Definitional unfolding of `covarianceProfile`. -/
theorem covarianceProfile_def (p : ℕ) (r : ℝ) : covarianceProfile p r = (1 - 2 * r) ^ p := rfl

/-- At overlap distance $r = 0$, the covariance profile evaluates to $1$. -/
@[simp, grind =]
theorem covarianceProfile_zero_right (p : ℕ) : covarianceProfile p 0 = 1 := by
  simp [covarianceProfile_def]

/-- At degree $p = 0$, the covariance profile evaluates to $1$. -/
@[simp, grind =]
theorem covarianceProfile_zero_left (r : ℝ) : covarianceProfile 0 r = 1 := by
  simp [covarianceProfile_def]

/-- For $r < 1/2$, `covarianceProfile p r` is strictly positive. -/
theorem covarianceProfile_pos {p : ℕ} {r : ℝ} (hr : r < 1 / 2) :
    0 < covarianceProfile p r := by
  rw [covarianceProfile_def]
  exact pow_pos (by linarith) p

/-- For $r \le 1/2$, `covarianceProfile p r` is nonnegative. -/
theorem covarianceProfile_nonneg {p : ℕ} {r : ℝ} (hr : r ≤ 1 / 2) :
    0 ≤ covarianceProfile p r := by
  rw [covarianceProfile_def]
  exact pow_nonneg (by linarith) p

/-- For $r \in (0, 1/2)$, `covarianceProfile p r` is strictly positive. -/
theorem covarianceProfile_pos_of_mem_Ioo {p : ℕ} {r : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) :
    0 < covarianceProfile p r :=
  covarianceProfile_pos hr.2

/-- For $p \ge 1$ and $r \in (0, 1/2)$, `covarianceProfile p r` is strictly less than $1$. -/
theorem covarianceProfile_lt_one_of_mem_Ioo {p : ℕ} (hp : 1 ≤ p) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (1 / 2)) : covarianceProfile p r < 1 := by
  rw [covarianceProfile_def]
  exact pow_lt_one₀ (by linarith [hr.1, hr.2]) (by linarith [hr.1, hr.2]) (by omega)

/-- For $r \in [0, 1]$, `|covarianceProfile p r| ≤ 1`. -/
theorem abs_covarianceProfile_le_one {p : ℕ} {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    |covarianceProfile p r| ≤ 1 := by
  rw [covarianceProfile_def, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩)

private noncomputable def pSpinHamiltonianLin (N p : ℕ) (σ : Fin N → Bool) :
    ((Fin p → Fin N) → ℝ) →ₗ[ℝ] ℝ where
  toFun g := pSpinHamiltonian g σ
  map_add' g₁ g₂ := by
    simp only [pSpinHamiltonian_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c g := by
    simp only [pSpinHamiltonian_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hmul :
        (∑ j : Fin p → Fin N, c * g j * ∏ k : Fin p, isingSpin (σ (j k))) =
          c * ∑ j : Fin p → Fin N, g j * ∏ k : Fin p, isingSpin (σ (j k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    ring

/-- The disorder tensor $g$ has a joint Gaussian law under `IsStandardNormalDisorder`. -/
theorem IsStandardNormalDisorder.hasGaussianLaw_disorder {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) : HasGaussianLaw g μ :=
  hg.indep.hasGaussianLaw fun j ↦ (hg.hasLaw j).hasGaussianLaw

/-- Any finite collection of $p$-spin energies has a joint Gaussian law. -/
theorem hasGaussianLaw_pSpinHamiltonian_pi {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ : ι → (Fin N → Bool)) :
    HasGaussianLaw (fun ω i ↦ pSpinHamiltonian (g ω) (σ i)) μ := by
  have := Fintype.ofFinite ι
  let L : ((Fin p → Fin N) → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i ↦ pSpinHamiltonianLin N p (σ i)
  exact hg.hasGaussianLaw_disorder.map L.toContinuousLinearMap

/-- Any single $p$-spin energy $H(\sigma)$ has a Gaussian law. -/
theorem hasGaussianLaw_pSpinHamiltonian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (σ : Fin N → Bool) :
    HasGaussianLaw (fun ω ↦ pSpinHamiltonian (g ω) σ) μ :=
  hg.hasGaussianLaw_disorder.map (pSpinHamiltonianLin N p σ).toContinuousLinearMap

/-- Any pair $(H(\sigma), H(\tau))$ of $p$-spin energies is jointly Gaussian. -/
theorem hasGaussianLaw_pSpinHamiltonian_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (σ τ : Fin N → Bool) :
    HasGaussianLaw (fun ω ↦ (pSpinHamiltonian (g ω) σ, pSpinHamiltonian (g ω) τ)) μ :=
  hg.hasGaussianLaw_disorder.map
    ((pSpinHamiltonianLin N p σ).prod (pSpinHamiltonianLin N p τ)).toContinuousLinearMap

/-- Any finite linear combination $\sum_{i \in s} a_i H(\sigma_i)$ is Gaussian. -/
theorem hasGaussianLaw_sum_mul_pSpinHamiltonian {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (s : Finset ι) (a : ι → ℝ) (σ : ι → (Fin N → Bool)) :
    HasGaussianLaw (fun ω ↦ ∑ i ∈ s, a i * pSpinHamiltonian (g ω) (σ i)) μ := by
  let L : ((Fin p → Fin N) → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ s, a i • pSpinHamiltonianLin N p (σ i)
  have hfun : ⇑L.toContinuousLinearMap ∘ g =
      fun ω ↦ ∑ i ∈ s, a i * pSpinHamiltonian (g ω) (σ i) := by
    ext ω
    change (∑ i ∈ s, a i • pSpinHamiltonianLin N p (σ i)) (g ω) = _
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [← hfun]
  exact hg.hasGaussianLaw_disorder.map L.toContinuousLinearMap

private lemma integral_disorder_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (j : Fin p → Fin N) : ∫ ω, g ω j ∂μ = 0 := by
  rw [(hg.hasLaw j).integral_eq, integral_id_gaussianReal]

private lemma memLp_two_disorder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ}
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (j : Fin p → Fin N) : MemLp (fun ω ↦ g ω j) 2 μ :=
  (hg.hasLaw j).memLp (memLp_id_gaussianReal 2)

private lemma integral_disorder_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (j₁ j₂ : Fin p → Fin N) :
    ∫ ω, g ω j₁ * g ω j₂ ∂μ = if j₁ = j₂ then 1 else 0 := by
  have := hg.isProbabilityMeasure
  have hm₁ := memLp_two_disorder hg j₁
  have hm₂ := memLp_two_disorder hg j₂
  by_cases h : j₁ = j₂
  · subst h
    simp only [↓reduceIte]
    have hvar : Var[fun ω ↦ g ω j₁; μ] = 1 := by
      rw [(hg.hasLaw j₁).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
    have hsq : Var[fun ω ↦ g ω j₁; μ] = ∫ ω, (g ω j₁) ^ 2 ∂μ :=
      variance_of_integral_eq_zero hm₁.aemeasurable (integral_disorder_eq_zero hg j₁)
    simpa [sq] using hsq.symm.trans hvar
  · simp only [h, ↓reduceIte]
    have hcov0 : cov[fun ω ↦ g ω j₁, fun ω ↦ g ω j₂; μ] = 0 :=
      (hg.indep.indepFun h).covariance_eq_zero hm₁ hm₂
    rw [covariance_eq_sub hm₁ hm₂] at hcov0
    change (∫ ω, g ω j₁ * g ω j₂ ∂μ) - (∫ ω, g ω j₁ ∂μ) * (∫ ω, g ω j₂ ∂μ) = 0 at hcov0
    rw [integral_disorder_eq_zero hg j₁, integral_disorder_eq_zero hg j₂,
      mul_zero, sub_zero] at hcov0
    exact hcov0

/-- Every $p$-spin energy $H(\sigma)$ has mean $0$. -/
theorem integral_pSpinHamiltonian_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (σ : Fin N → Bool) : ∫ ω, pSpinHamiltonian (g ω) σ ∂μ = 0 := by
  have := hg.isProbabilityMeasure
  simp only [pSpinHamiltonian_def, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    ((memLp_two_disorder hg j).integrable (by simp)).mul_const _]
  simp [integral_mul_const, integral_disorder_eq_zero hg]

/-- Exact $p$-spin covariance formula:
$\mathbb{E}[H(\sigma) H(\tau)] = N (1 - 2 d(\sigma, \tau) / N)^p$ for $N > 0$. -/
theorem integral_pSpinHamiltonian_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ τ : Fin N → Bool) :
    (∫ ω, pSpinHamiltonian (g ω) σ * pSpinHamiltonian (g ω) τ ∂μ) =
      (N : ℝ) * (1 - 2 * (hammingDist σ τ : ℝ) / (N : ℝ)) ^ p := by
  have := hg.isProbabilityMeasure
  let c : ℝ := -((N : ℝ) ^ (((p : ℝ) - 1) / 2))⁻¹
  let sσ : (Fin p → Fin N) → ℝ := fun j ↦ ∏ k : Fin p, isingSpin (σ (j k))
  let sτ : (Fin p → Fin N) → ℝ := fun j ↦ ∏ k : Fin p, isingSpin (τ (j k))
  have hexpand : ∀ ω, pSpinHamiltonian (g ω) σ * pSpinHamiltonian (g ω) τ =
      c ^ 2 * ∑ j₁ : Fin p → Fin N, ∑ j₂ : Fin p → Fin N,
        (sσ j₁ * sτ j₂) * (g ω j₁ * g ω j₂) := fun ω ↦ by
    simp only [pSpinHamiltonian_def, c, sσ, sτ]
    rw [show (-((N : ℝ) ^ (((p : ℝ) - 1) / 2))⁻¹ *
          ∑ j : Fin p → Fin N, g ω j * ∏ k : Fin p, isingSpin (σ (j k))) *
        (-((N : ℝ) ^ (((p : ℝ) - 1) / 2))⁻¹ *
          ∑ j : Fin p → Fin N, g ω j * ∏ k : Fin p, isingSpin (τ (j k))) =
        (-((N : ℝ) ^ (((p : ℝ) - 1) / 2))⁻¹) ^ 2 *
          ((∑ j₁ : Fin p → Fin N, g ω j₁ * ∏ k : Fin p, isingSpin (σ (j₁ k))) *
            (∑ j₂ : Fin p → Fin N, g ω j₂ * ∏ k : Fin p, isingSpin (τ (j₂ k)))) by ring]
    rw [Finset.sum_mul]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j₁ _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  simp_rw [hexpand, integral_const_mul]
  have hint : ∀ j₁ j₂ : Fin p → Fin N,
      Integrable (fun ω ↦ (sσ j₁ * sτ j₂) * (g ω j₁ * g ω j₂)) μ := fun j₁ j₂ ↦
    ((memLp_two_disorder hg j₁).integrable_mul (memLp_two_disorder hg j₂)).const_mul _
  rw [integral_finsetSum Finset.univ fun j₁ _ ↦
    integrable_finsetSum Finset.univ fun j₂ _ ↦ hint j₁ j₂]
  have hsum :
      (∑ j₁ : Fin p → Fin N,
        ∫ ω, (∑ j₂ : Fin p → Fin N, (sσ j₁ * sτ j₂) * (g ω j₁ * g ω j₂)) ∂μ) =
        ∑ j : Fin p → Fin N, sσ j * sτ j := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j₂ _ ↦ hint j₁ j₂]
    simp_rw [integral_const_mul, integral_disorder_mul hg]
    simp
  rw [hsum]
  have hprod : (∑ j : Fin p → Fin N, sσ j * sτ j) =
      ((N : ℝ) - 2 * (hammingDist σ τ : ℝ)) ^ p := by
    have hpow : (∑ j : Fin p → Fin N, ∏ k : Fin p, isingSpin (σ (j k)) * isingSpin (τ (j k))) =
        (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ p := by
      simpa using (Finset.sum_pow' (Finset.univ : Finset (Fin N))
        (fun i ↦ isingSpin (σ i) * isingSpin (τ i)) p).symm
    calc (∑ j : Fin p → Fin N, sσ j * sτ j)
        = ∑ j : Fin p → Fin N, ∏ k : Fin p, isingSpin (σ (j k)) * isingSpin (τ (j k)) :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.prod_mul_distrib).symm
      _ = (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ p := hpow
      _ = ((N : ℝ) - 2 * (hammingDist σ τ : ℝ)) ^ p := by rw [sum_isingSpin_mul_eq]
  rw [hprod]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hscale : (N : ℝ) - 2 * (hammingDist σ τ : ℝ) =
      (N : ℝ) * (1 - 2 * (hammingDist σ τ : ℝ) / (N : ℝ)) := by
    field_simp [hNpos.ne']
  rw [hscale, mul_pow]
  have hc2 : c ^ 2 * (N : ℝ) ^ p = (N : ℝ) := by
    dsimp only [c]
    rw [neg_sq, inv_pow, ← Real.rpow_natCast ((N : ℝ) ^ (((p : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le, ← Real.rpow_natCast (N : ℝ) p,
      ← Real.rpow_add hNpos]
    norm_num
  calc c ^ 2 * ((N : ℝ) ^ p * (1 - 2 * (hammingDist σ τ : ℝ) / (N : ℝ)) ^ p)
      = (c ^ 2 * (N : ℝ) ^ p) * (1 - 2 * (hammingDist σ τ : ℝ) / (N : ℝ)) ^ p := by ring
    _ = (N : ℝ) * (1 - 2 * (hammingDist σ τ : ℝ) / (N : ℝ)) ^ p := by rw [hc2]

/-- Exact $p$-spin covariance written with `covarianceProfile`. -/
theorem integral_pSpinHamiltonian_mul_eq_covarianceProfile {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ τ : Fin N → Bool) :
    (∫ ω, pSpinHamiltonian (g ω) σ * pSpinHamiltonian (g ω) τ ∂μ) =
      (N : ℝ) * covarianceProfile p ((hammingDist σ τ : ℝ) / (N : ℝ)) := by
  rw [covarianceProfile_def, ← mul_div_assoc]
  exact integral_pSpinHamiltonian_mul hN hg σ τ

/-- For $N > 0$, each $p$-spin energy $H(\sigma)$ has law $\mathcal{N}(0, N)$. -/
theorem hasLaw_pSpinHamiltonian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ : Fin N → Bool) :
    HasLaw (fun ω ↦ pSpinHamiltonian (g ω) σ) (gaussianReal 0 (N : ℝ≥0)) μ := by
  have hG := hasGaussianLaw_pSpinHamiltonian hg σ
  have hmean := integral_pSpinHamiltonian_eq_zero hg σ
  have hvar : Var[fun ω ↦ pSpinHamiltonian (g ω) σ; μ] = (N : ℝ) := by
    rw [variance_of_integral_eq_zero hG.aemeasurable hmean]
    simpa [sq] using integral_pSpinHamiltonian_mul hN hg σ σ
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hmean, hvar]
  congr 1
  ext; simp

/-- For $N > 0$, each negated $p$-spin energy $-H(\sigma)$ has law $\mathcal{N}(0, N)$. -/
theorem hasLaw_neg_pSpinHamiltonian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ : Fin N → Bool) :
    HasLaw (fun ω ↦ -pSpinHamiltonian (g ω) σ) (gaussianReal 0 (N : ℝ≥0)) μ := by
  change HasLaw (-fun ω ↦ pSpinHamiltonian (g ω) σ) (gaussianReal 0 (N : ℝ≥0)) μ
  simpa using gaussianReal_neg (hasLaw_pSpinHamiltonian hN hg σ)

/-- Exact variance of a finite weighted sum $\sum_{i \in s} a_i H(\sigma_i)$ for $N > 0$. -/
theorem variance_sum_mul_pSpinHamiltonian {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (s : Finset ι) (a : ι → ℝ) (σ : ι → (Fin N → Bool)) :
    Var[fun ω ↦ ∑ i ∈ s, a i * pSpinHamiltonian (g ω) (σ i); μ] =
      (N : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        a i * a j * covarianceProfile p ((hammingDist (σ i) (σ j) : ℝ) / (N : ℝ)) := by
  have := hg.isProbabilityMeasure
  have hmem : ∀ i ∈ s, MemLp (fun ω ↦ a i * pSpinHamiltonian (g ω) (σ i)) 2 μ := fun i _ ↦
    ((hasGaussianLaw_pSpinHamiltonian hg (σ i)).memLp (by simp)).const_mul (a i)
  rw [variance_fun_sum' hmem]
  have hcov : ∀ i j : ι,
      cov[fun ω ↦ a i * pSpinHamiltonian (g ω) (σ i),
        fun ω ↦ a j * pSpinHamiltonian (g ω) (σ j); μ] =
        (N : ℝ) * (a i * a j *
          covarianceProfile p ((hammingDist (σ i) (σ j) : ℝ) / (N : ℝ))) := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eq_sub ((hasGaussianLaw_pSpinHamiltonian hg (σ i)).memLp (by simp))
        ((hasGaussianLaw_pSpinHamiltonian hg (σ j)).memLp (by simp))]
    change a i * (a j * ((∫ ω, pSpinHamiltonian (g ω) (σ i) * pSpinHamiltonian (g ω) (σ j) ∂μ) -
      (∫ ω, pSpinHamiltonian (g ω) (σ i) ∂μ) * (∫ ω, pSpinHamiltonian (g ω) (σ j) ∂μ))) = _
    rw [integral_pSpinHamiltonian_eq_zero hg (σ i), integral_pSpinHamiltonian_eq_zero hg (σ j),
      mul_zero, sub_zero, integral_pSpinHamiltonian_mul_eq_covarianceProfile hN hg (σ i) (σ j)]
    ring
  simp_rw [hcov, ← Finset.mul_sum]

/-- Exact Gaussian law of any finite weighted sum $\sum_{i \in s} a_i H(\sigma_i)$ for $N > 0$. -/
theorem hasLaw_sum_mul_pSpinHamiltonian {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (s : Finset ι) (a : ι → ℝ) (σ : ι → (Fin N → Bool)) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * pSpinHamiltonian (g ω) (σ i))
      (gaussianReal 0
        ((N : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
          a i * a j * covarianceProfile p ((hammingDist (σ i) (σ j) : ℝ) / (N : ℝ))).toNNReal)
      μ := by
  have hG := hasGaussianLaw_sum_mul_pSpinHamiltonian hg s a σ
  have hmean : ∫ ω, (∑ i ∈ s, a i * pSpinHamiltonian (g ω) (σ i)) ∂μ = 0 := by
    rw [integral_finsetSum s fun i _ ↦
      ((hasGaussianLaw_pSpinHamiltonian hg (σ i)).integrable).const_mul (a i)]
    simp [integral_const_mul, integral_pSpinHamiltonian_eq_zero hg]
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hmean, variance_sum_mul_pSpinHamiltonian hN hg s a σ]

/-- Counterexample showing that for every $p \ge 1$ the literal printed expression
$N (1 - d(\sigma, \tau) / (2N))^p$ differs from $\mathbb{E}[H(\sigma) H(\tau)]$. -/
theorem not_integral_pSpinHamiltonian_mul_eq_div_two {p : ℕ} (hp : 1 ≤ p) :
    ∃ (σ τ : Fin 2 → Bool), hammingDist σ τ = 1 ∧
      (∫ ω, pSpinHamiltonian ω σ * pSpinHamiltonian ω τ ∂canonicalDisorderMeasure 2 p) ≠
        (2 : ℝ) * (1 - (hammingDist σ τ : ℝ) / (2 * (2 : ℝ))) ^ p := by
  let σ : Fin 2 → Bool := fun _ ↦ true
  let τ : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
  refine ⟨σ, τ, ?_, ?_⟩
  · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ σ i ≠ τ i) = {0} := by
      ext i; fin_cases i <;> simp [σ, τ]
    simp [hammingDist, hfilt]
  · have hd : hammingDist σ τ = 1 := by
      have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ σ i ≠ τ i) = {0} := by
        ext i; fin_cases i <;> simp [σ, τ]
      simp [hammingDist, hfilt]
    change (∫ ω, pSpinHamiltonian (id ω) σ * pSpinHamiltonian (id ω) τ
      ∂canonicalDisorderMeasure 2 p) ≠ _
    rw [integral_pSpinHamiltonian_mul (by norm_num)
      (isStandardNormalDisorder_canonicalDisorderMeasure 2 p) σ τ, hd]
    have hp0 : p ≠ 0 := by omega
    norm_num [zero_pow hp0]

end GaussianDisorder

/-! ### 5. Hamming balls and spheres, Gaussian decomposition, and good event -/

section LandscapeAndEvents

/-- Hamming ball $B_r(\sigma_0) = \{\sigma \mid d(\sigma, \sigma_0) \le r N\}$. -/
noncomputable def hammingBall {N : ℕ} (r : ℝ) (σ₀ : Fin N → Bool) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun σ ↦ (hammingDist σ σ₀ : ℝ) ≤ r * (N : ℝ)

/-- Hamming sphere $S_r(\sigma_0) = \{\sigma \mid d(\sigma, \sigma_0) = r N\}$. -/
noncomputable def hammingSphere {N : ℕ} (r : ℝ) (σ₀ : Fin N → Bool) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun σ ↦ (hammingDist σ σ₀ : ℝ) = r * (N : ℝ)

/-- Volume $|B_r|$ of any Hamming ball of radius $r N$ in $\{0, 1\}^N$. -/
noncomputable def hammingBallCard (N : ℕ) (r : ℝ) : ℕ :=
  (hammingBall r (fun _ : Fin N ↦ false)).card

/-- Definitional unfolding of `hammingBall`. -/
theorem hammingBall_def {N : ℕ} (r : ℝ) (σ₀ : Fin N → Bool) :
    hammingBall r σ₀ = Finset.univ.filter fun σ ↦ (hammingDist σ σ₀ : ℝ) ≤ r * (N : ℝ) := rfl

/-- Definitional unfolding of `hammingSphere`. -/
theorem hammingSphere_def {N : ℕ} (r : ℝ) (σ₀ : Fin N → Bool) :
    hammingSphere r σ₀ = Finset.univ.filter fun σ ↦ (hammingDist σ σ₀ : ℝ) = r * (N : ℝ) := rfl

/-- Definitional unfolding of `hammingBallCard`. -/
theorem hammingBallCard_def (N : ℕ) (r : ℝ) :
    hammingBallCard N r = (hammingBall r (fun _ : Fin N ↦ false)).card := rfl

/-- Membership characterization for `hammingBall`. -/
@[simp, grind =]
theorem mem_hammingBall_iff {N : ℕ} {r : ℝ} {σ₀ σ : Fin N → Bool} :
    σ ∈ hammingBall r σ₀ ↔ (hammingDist σ σ₀ : ℝ) ≤ r * (N : ℝ) := by
  simp [hammingBall]

/-- Membership characterization for `hammingSphere`. -/
@[simp, grind =]
theorem mem_hammingSphere_iff {N : ℕ} {r : ℝ} {σ₀ σ : Fin N → Bool} :
    σ ∈ hammingSphere r σ₀ ↔ (hammingDist σ σ₀ : ℝ) = r * (N : ℝ) := by
  simp [hammingSphere]

/-- Every Hamming sphere is contained in the Hamming ball of the same center and radius. -/
theorem hammingSphere_subset_hammingBall {N : ℕ} (r : ℝ) (σ₀ : Fin N → Bool) :
    hammingSphere r σ₀ ⊆ hammingBall r σ₀ := fun _ hσ ↦
  mem_hammingBall_iff.mpr (mem_hammingSphere_iff.mp hσ).le

private def xorSpinEquiv {N : ℕ} (σ₀ : Fin N → Bool) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun σ i := xor (σ i) (σ₀ i)
  invFun σ i := xor (σ i) (σ₀ i)
  left_inv σ := funext fun i ↦ by dsimp only; cases σ i <;> cases σ₀ i <;> simp
  right_inv σ := funext fun i ↦ by dsimp only; cases σ i <;> cases σ₀ i <;> simp

private lemma hammingDist_xorSpinEquiv {N : ℕ} (σ₀ σ : Fin N → Bool) :
    hammingDist (xorSpinEquiv σ₀ σ) (fun _ : Fin N ↦ false) = hammingDist σ σ₀ := by
  dsimp only [hammingDist, xorSpinEquiv]
  congr 1
  ext i
  cases h1 : σ i <;> cases h2 : σ₀ i <;> simp [h1, h2]

/-- Every Hamming ball $B_r(\sigma_0)$ has cardinality `hammingBallCard N r`. -/
@[simp]
theorem card_hammingBall {N : ℕ} (r : ℝ) (σ₀ : Fin N → Bool) :
    (hammingBall r σ₀).card = hammingBallCard N r := by
  rw [hammingBallCard]
  refine Finset.card_bij (fun σ _ ↦ xorSpinEquiv σ₀ σ) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_hammingBall_iff, hammingDist_xorSpinEquiv]
    exact mem_hammingBall_iff.mp hσ
  · intro _ _ _ _ h
    exact (xorSpinEquiv σ₀).injective h
  · intro τ hτ
    refine ⟨(xorSpinEquiv σ₀).symm τ, ?_, (xorSpinEquiv σ₀).apply_symm_apply τ⟩
    rw [mem_hammingBall_iff, ← hammingDist_xorSpinEquiv, (xorSpinEquiv σ₀).apply_symm_apply]
    exact mem_hammingBall_iff.mp hτ

/-- When $r N = k \in \mathbb{N}$, the Hamming sphere $S_r(\sigma_0)$ has cardinality
$\binom{N}{k}$. -/
theorem card_hammingSphere_eq_choose {N k : ℕ} {r : ℝ} (hkr : (k : ℝ) = r * (N : ℝ))
    (σ₀ : Fin N → Bool) : (hammingSphere r σ₀).card = N.choose k := by
  let toSet : (Fin N → Bool) → Finset (Fin N) := fun σ ↦ Finset.univ.filter fun i ↦ σ i = true
  have hbij : (hammingSphere r σ₀).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card := by
    refine Finset.card_bij (fun σ _ ↦ toSet (xorSpinEquiv σ₀ σ)) ?_ ?_ ?_
    · intro σ hσ
      have hhd : hammingDist (xorSpinEquiv σ₀ σ) (fun _ ↦ false) = k := by
        rw [hammingDist_xorSpinEquiv]
        exact_mod_cast (mem_hammingSphere_iff.mp hσ).trans hkr.symm
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      simpa [toSet, hammingDist] using hhd
    · intro σ₁ _ σ₂ _ h
      apply (xorSpinEquiv σ₀).injective
      ext i
      have hi := Finset.ext_iff.mp h i
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : xorSpinEquiv σ₀ σ₁ i <;> cases h2 : xorSpinEquiv σ₀ σ₂ i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      let τ : Fin N → Bool := fun i ↦ decide (i ∈ s)
      refine ⟨(xorSpinEquiv σ₀).symm τ, ?_, ?_⟩
      · rw [mem_hammingSphere_iff, ← hammingDist_xorSpinEquiv, (xorSpinEquiv σ₀).apply_symm_apply,
          ← hkr]
        have hhd : hammingDist τ (fun _ ↦ false) = k := by
          have hfilt : Finset.univ.filter (fun i : Fin N ↦ τ i ≠ false) = s := by
            ext i; simp [τ]
          rw [hammingDist, hfilt, hs.2]
        exact_mod_cast hhd
      · ext i
        rw [(xorSpinEquiv σ₀).apply_symm_apply]
        simp [toSet, τ]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Whenever $r N = k \le N$ for $k \in \mathbb{N}$, the Hamming sphere $S_r(\sigma_0)$ is
nonempty. -/
theorem hammingSphere_nonempty_of_eq_nat {N k : ℕ} {r : ℝ} (hkN : k ≤ N)
    (hkr : (k : ℝ) = r * (N : ℝ)) (σ₀ : Fin N → Bool) : (hammingSphere r σ₀).Nonempty :=
  Finset.card_pos.mp (by rw [card_hammingSphere_eq_choose hkr σ₀]; exact Nat.choose_pos hkN)

/-- Any Hamming ball of radius at least $1$ (i.e., $r \ge N^{-1}$) contains at least $2$ points. -/
theorem two_le_hammingBallCard_of_inv_le {N : ℕ} {r : ℝ} (hN : 0 < N) (hr : (N : ℝ)⁻¹ ≤ r) :
    2 ≤ hammingBallCard N r := by
  let σ₀ : Fin N → Bool := fun _ ↦ false
  let σ₁ : Fin N → Bool := isingFlipSite σ₀ ⟨0, hN⟩
  have h01 : σ₀ ≠ σ₁ := (isingFlipSite_ne_self σ₀ ⟨0, hN⟩).symm
  have h1le : (1 : ℝ) ≤ r * (N : ℝ) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc (1 : ℝ) = (N : ℝ)⁻¹ * (N : ℝ) := (inv_mul_cancel₀ hNpos.ne').symm
      _ ≤ r * (N : ℝ) := mul_le_mul_of_nonneg_right hr hNpos.le
  have hmem₀ : σ₀ ∈ hammingBall r σ₀ := by
    rw [mem_hammingBall_iff, hammingDist_self, Nat.cast_zero]; linarith
  have hmem₁ : σ₁ ∈ hammingBall r σ₀ := by
    rw [mem_hammingBall_iff, hammingDist_comm, hammingDist_isingFlipSite_self]; simpa using h1le
  have hsub : ({σ₀, σ₁} : Finset (Fin N → Bool)) ⊆ hammingBall r σ₀ := by
    intro ω hω
    rcases Finset.mem_insert.mp hω with rfl | hω'
    · exact hmem₀
    · rw [Finset.mem_singleton.mp hω']; exact hmem₁
  calc 2 = ({σ₀, σ₁} : Finset (Fin N → Bool)).card := (Finset.card_pair h01).symm
    _ ≤ (hammingBall r σ₀).card := Finset.card_le_card hsub
    _ = hammingBallCard N r := card_hammingBall r σ₀

/-- When $N > 0$ and $N^{-1} \le 2r$, any Hamming ball of radius $2 r N$ has at least $2$ points. -/
theorem two_le_hammingBallCard {N : ℕ} {r : ℝ} (hN : 0 < N) (hr : (N : ℝ)⁻¹ ≤ 2 * r) :
    2 ≤ hammingBallCard N (2 * r) :=
  two_le_hammingBallCard_of_inv_le hN hr

/-- Two Hamming balls $B_r(\sigma_0)$ and $B_r(\tau_0)$ are disjoint whenever
$2 r N < d(\sigma_0, \tau_0)$. -/
theorem disjoint_hammingBall_of_two_mul_lt {N : ℕ} {r : ℝ} {σ₀ τ₀ : Fin N → Bool}
    (hd : 2 * r * (N : ℝ) < (hammingDist σ₀ τ₀ : ℝ)) :
    Disjoint (hammingBall r σ₀) (hammingBall r τ₀) := by
  rw [Finset.disjoint_left]
  intro σ hσ hτ
  rw [mem_hammingBall_iff] at hσ hτ
  have htri : (hammingDist σ₀ τ₀ : ℝ) ≤ (hammingDist σ σ₀ : ℝ) + (hammingDist σ τ₀ : ℝ) := by
    exact_mod_cast hammingDist_triangle_left σ₀ τ₀ σ
  linarith

/-- Gaussian energy decomposition
$G_{\sigma_0}(\tau) = H(\tau) - H(\sigma_0) c_p(d(\sigma_0, \tau) / N)$. -/
noncomputable def gaussianDecomp {N : ℕ} (p : ℕ) (H : (Fin N → Bool) → ℝ)
    (σ₀ τ : Fin N → Bool) : ℝ :=
  H τ - H σ₀ * covarianceProfile p ((hammingDist σ₀ τ : ℝ) / (N : ℝ))

/-- Definitional unfolding of `gaussianDecomp`. -/
theorem gaussianDecomp_def {N : ℕ} (p : ℕ) (H : (Fin N → Bool) → ℝ) (σ₀ τ : Fin N → Bool) :
    gaussianDecomp p H σ₀ τ =
      H τ - H σ₀ * covarianceProfile p ((hammingDist σ₀ τ : ℝ) / (N : ℝ)) := rfl

private noncomputable def gaussianDecompLin (N p : ℕ) (σ₀ τ : Fin N → Bool) :
    ((Fin p → Fin N) → ℝ) →ₗ[ℝ] ℝ :=
  pSpinHamiltonianLin N p τ -
    covarianceProfile p ((hammingDist σ₀ τ : ℝ) / (N : ℝ)) • pSpinHamiltonianLin N p σ₀

private lemma gaussianDecompLin_apply (N p : ℕ) (σ₀ τ : Fin N → Bool)
    (g₀ : (Fin p → Fin N) → ℝ) :
    gaussianDecompLin N p σ₀ τ g₀ = gaussianDecomp p (pSpinHamiltonian g₀) σ₀ τ := by
  change pSpinHamiltonian g₀ τ -
      covarianceProfile p ((hammingDist σ₀ τ : ℝ) / (N : ℝ)) * pSpinHamiltonian g₀ σ₀ =
    gaussianDecomp p (pSpinHamiltonian g₀) σ₀ τ
  rw [gaussianDecomp_def]
  ring

/-- The pair $(H(\sigma_0), G_{\sigma_0}(\tau))$ is jointly Gaussian. -/
theorem hasGaussianLaw_pSpinHamiltonian_gaussianDecomp_pair {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ₀ τ : Fin N → Bool) :
    HasGaussianLaw
      (fun ω ↦ (pSpinHamiltonian (g ω) σ₀, gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ))
      μ := by
  let L := ((pSpinHamiltonianLin N p σ₀).prod (gaussianDecompLin N p σ₀ τ)).toContinuousLinearMap
  have hfun : ⇑L ∘ g =
      fun ω ↦ (pSpinHamiltonian (g ω) σ₀, gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ) := by
    ext ω
    · rfl
    · exact gaussianDecompLin_apply N p σ₀ τ (g ω)
  rw [← hfun]
  exact hg.hasGaussianLaw_disorder.map L

/-- Each decomposed increment $G_{\sigma_0}(\tau)$ has mean $0$. -/
theorem integral_gaussianDecomp_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (σ₀ τ : Fin N → Bool) :
    ∫ ω, gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ ∂μ = 0 := by
  simp only [gaussianDecomp_def]
  rw [integral_sub (hasGaussianLaw_pSpinHamiltonian hg τ).integrable
    ((hasGaussianLaw_pSpinHamiltonian hg σ₀).integrable.mul_const _),
    integral_mul_const, integral_pSpinHamiltonian_eq_zero hg τ,
    integral_pSpinHamiltonian_eq_zero hg σ₀, zero_mul, sub_zero]

/-- $H(\sigma_0)$ and $G_{\sigma_0}(\tau)$ have zero covariance. -/
theorem covariance_pSpinHamiltonian_gaussianDecomp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ₀ τ : Fin N → Bool) :
    cov[fun ω ↦ pSpinHamiltonian (g ω) σ₀,
      fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ; μ] = 0 := by
  have := hg.isProbabilityMeasure
  have hHσ₀ : MemLp (fun ω ↦ pSpinHamiltonian (g ω) σ₀) 2 μ :=
    (hasGaussianLaw_pSpinHamiltonian hg σ₀).memLp (by simp)
  have hHτ : MemLp (fun ω ↦ pSpinHamiltonian (g ω) τ) 2 μ :=
    (hasGaussianLaw_pSpinHamiltonian hg τ).memLp (by simp)
  let c : ℝ := covarianceProfile p ((hammingDist σ₀ τ : ℝ) / (N : ℝ))
  have hc : (fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ) =
      (fun ω ↦ pSpinHamiltonian (g ω) τ) - (fun ω ↦ pSpinHamiltonian (g ω) σ₀ * c) := rfl
  rw [hc, covariance_sub_right hHσ₀ hHτ (hHσ₀.mul_const c), covariance_mul_const_right,
    covariance_self hHσ₀.aemeasurable,
    covariance_eq_sub hHσ₀ hHτ, variance_of_integral_eq_zero hHσ₀.aemeasurable
      (integral_pSpinHamiltonian_eq_zero hg σ₀)]
  change ((∫ ω, pSpinHamiltonian (g ω) σ₀ * pSpinHamiltonian (g ω) τ ∂μ) -
      (∫ ω, pSpinHamiltonian (g ω) σ₀ ∂μ) * (∫ ω, pSpinHamiltonian (g ω) τ ∂μ)) -
    (∫ ω, (pSpinHamiltonian (g ω) σ₀) ^ 2 ∂μ) * c = 0
  rw [integral_pSpinHamiltonian_eq_zero hg σ₀, integral_pSpinHamiltonian_eq_zero hg τ,
    mul_zero, sub_zero, integral_pSpinHamiltonian_mul_eq_covarianceProfile hN hg σ₀ τ]
  have hsq : ∫ ω, (pSpinHamiltonian (g ω) σ₀) ^ 2 ∂μ = (N : ℝ) := by
    simpa [sq] using integral_pSpinHamiltonian_mul hN hg σ₀ σ₀
  rw [hsq]
  dsimp only [c]
  ring

/-- For $N > 0$, $H(\sigma_0)$ and $G_{\sigma_0}(\tau)$ are independent random variables. -/
theorem indepFun_pSpinHamiltonian_gaussianDecomp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ₀ τ : Fin N → Bool) :
    IndepFun (fun ω ↦ pSpinHamiltonian (g ω) σ₀)
      (fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ) μ :=
  (hasGaussianLaw_pSpinHamiltonian_gaussianDecomp_pair hg σ₀ τ).indepFun_of_covariance_eq_zero
    (covariance_pSpinHamiltonian_gaussianDecomp hN hg σ₀ τ)

/-- For $N > 0$, $G_{\sigma_0}(\tau)$ has law $\mathcal{N}(0, N (1 - c_p(d(\sigma_0, \tau) /
N)^2))$. -/
theorem hasLaw_gaussianDecomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} (hN : 0 < N) {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (σ₀ τ : Fin N → Bool) :
    HasLaw (fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ)
      (gaussianReal 0
        ((N : ℝ) * (1 - covarianceProfile p ((hammingDist σ₀ τ : ℝ) / (N : ℝ)) ^ 2)).toNNReal)
      μ := by
  have := hg.isProbabilityMeasure
  have hG : HasGaussianLaw (fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ) μ :=
    (hasGaussianLaw_pSpinHamiltonian_gaussianDecomp_pair hg σ₀ τ).snd
  have hmean := integral_gaussianDecomp_eq_zero hg σ₀ τ
  have hHσ₀ : MemLp (fun ω ↦ pSpinHamiltonian (g ω) σ₀) 2 μ :=
    (hasGaussianLaw_pSpinHamiltonian hg σ₀).memLp (by simp)
  have hHτ : MemLp (fun ω ↦ pSpinHamiltonian (g ω) τ) 2 μ :=
    (hasGaussianLaw_pSpinHamiltonian hg τ).memLp (by simp)
  let c : ℝ := covarianceProfile p ((hammingDist σ₀ τ : ℝ) / (N : ℝ))
  have hvar : Var[fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ; μ] =
      (N : ℝ) * (1 - c ^ 2) := by
    have hfun : (fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ) =
        (fun ω ↦ pSpinHamiltonian (g ω) τ) - (fun ω ↦ c * pSpinHamiltonian (g ω) σ₀) := by
      ext ω; simp [gaussianDecomp_def, c, mul_comm]
    rw [hfun, variance_sub hHτ (hHσ₀.const_mul c), variance_const_mul, covariance_const_mul_right,
      covariance_eq_sub hHτ hHσ₀]
    have hvarσ₀ : Var[fun ω ↦ pSpinHamiltonian (g ω) σ₀; μ] = (N : ℝ) := by
      rw [variance_of_integral_eq_zero hHσ₀.aemeasurable (integral_pSpinHamiltonian_eq_zero hg σ₀)]
      simpa [sq] using integral_pSpinHamiltonian_mul hN hg σ₀ σ₀
    have hvarτ : Var[fun ω ↦ pSpinHamiltonian (g ω) τ; μ] = (N : ℝ) := by
      rw [variance_of_integral_eq_zero hHτ.aemeasurable (integral_pSpinHamiltonian_eq_zero hg τ)]
      simpa [sq] using integral_pSpinHamiltonian_mul hN hg τ τ
    change Var[fun ω ↦ pSpinHamiltonian (g ω) τ; μ] -
        2 * (c * ((∫ ω, pSpinHamiltonian (g ω) τ * pSpinHamiltonian (g ω) σ₀ ∂μ) -
          (∫ ω, pSpinHamiltonian (g ω) τ ∂μ) * (∫ ω, pSpinHamiltonian (g ω) σ₀ ∂μ))) +
        c ^ 2 * Var[fun ω ↦ pSpinHamiltonian (g ω) σ₀; μ] = _
    rw [hvarσ₀, hvarτ, integral_pSpinHamiltonian_eq_zero hg τ,
      integral_pSpinHamiltonian_eq_zero hg σ₀, mul_zero, sub_zero,
      integral_pSpinHamiltonian_mul_eq_covarianceProfile hN hg τ σ₀, hammingDist_comm τ σ₀]
    change (N : ℝ) - 2 * (c * ((N : ℝ) * c)) + c ^ 2 * (N : ℝ) = (N : ℝ) * (1 - c ^ 2)
    ring
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hmean, hvar]

/-- Set of configurations with large negative energy fluctuation:
$\mathcal{L}_\varepsilon = \{\sigma \mid -H(\sigma) > \beta_c (1 - \varepsilon) N\}$. -/
noncomputable def largeFluctuationSet {N : ℕ} (ε : ℝ) (H : (Fin N → Bool) → ℝ) :
    Finset (Fin N → Bool) :=
  Finset.univ.filter fun σ ↦ criticalBeta * (1 - ε) * (N : ℝ) < -H σ

/-- Definitional unfolding of `largeFluctuationSet`. -/
theorem largeFluctuationSet_def {N : ℕ} (ε : ℝ) (H : (Fin N → Bool) → ℝ) :
    largeFluctuationSet ε H =
      Finset.univ.filter fun σ ↦ criticalBeta * (1 - ε) * (N : ℝ) < -H σ := rfl

/-- Membership characterization for `largeFluctuationSet`. -/
@[simp, grind =]
theorem mem_largeFluctuationSet_iff {N : ℕ} {ε : ℝ} {H : (Fin N → Bool) → ℝ}
    {σ : Fin N → Bool} :
    σ ∈ largeFluctuationSet ε H ↔ criticalBeta * (1 - ε) * (N : ℝ) < -H σ := by
  simp [largeFluctuationSet]

/-- Good energy-landscape event predicate $\mathcal{G}_{\varepsilon, \delta}(r)$ on a
Hamiltonian $H$. -/
def inGoodEvent {N : ℕ} (p : ℕ) (ε δ r : ℝ) (H : (Fin N → Bool) → ℝ) : Prop :=
  hammingBallCard N (2 * r) < (largeFluctuationSet ε H).card ∧
    ∀ σ₀ ∈ largeFluctuationSet ε H, ∀ τ ∈ hammingSphere r σ₀,
      -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p r)) ≤
        gaussianDecomp p H σ₀ τ

/-- Definitional unfolding of `inGoodEvent`. -/
theorem inGoodEvent_def {N : ℕ} (p : ℕ) (ε δ r : ℝ) (H : (Fin N → Bool) → ℝ) :
    inGoodEvent p ε δ r H =
      (hammingBallCard N (2 * r) < (largeFluctuationSet ε H).card ∧
        ∀ σ₀ ∈ largeFluctuationSet ε H, ∀ τ ∈ hammingSphere r σ₀,
          -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p r)) ≤
            gaussianDecomp p H σ₀ τ) := rfl

/-- Characterization of `inGoodEvent`. -/
@[simp, grind =]
theorem inGoodEvent_iff {N : ℕ} (p : ℕ) (ε δ r : ℝ) (H : (Fin N → Bool) → ℝ) :
    inGoodEvent p ε δ r H ↔
      hammingBallCard N (2 * r) < (largeFluctuationSet ε H).card ∧
        ∀ σ₀ ∈ largeFluctuationSet ε H, ∀ τ ∈ hammingSphere r σ₀,
          -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p r)) ≤
            gaussianDecomp p H σ₀ τ := Iff.rfl

/-- Characterization of `inGoodEvent` in terms of `Finset.inf'` over nonempty Hamming spheres. -/
theorem inGoodEvent_iff_inf' {N p : ℕ} {ε δ r : ℝ} {H : (Fin N → Bool) → ℝ}
    (hne : ∀ σ₀ : Fin N → Bool, (hammingSphere r σ₀).Nonempty) :
    inGoodEvent p ε δ r H ↔
      hammingBallCard N (2 * r) < (largeFluctuationSet ε H).card ∧
        ∀ σ₀ ∈ largeFluctuationSet ε H,
          -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p r)) ≤
            (hammingSphere r σ₀).inf' (hne σ₀) (gaussianDecomp p H σ₀) := by
  rw [inGoodEvent_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun σ₀ _ ↦ ?_
  exact (Finset.le_inf'_iff (hne σ₀) (gaussianDecomp p H σ₀)).symm

/-- Good energy-landscape event $\mathcal{G}_{\varepsilon, \delta}(r)$ as a measurable-space subset
of disorder realizations $\Omega$. -/
def goodEvent {Ω : Type*} {N p : ℕ} (ε δ r : ℝ) (g : Ω → (Fin p → Fin N) → ℝ) : Set Ω :=
  {ω | inGoodEvent p ε δ r (pSpinHamiltonian (g ω))}

/-- Definitional unfolding of `goodEvent`. -/
theorem goodEvent_def {Ω : Type*} {N p : ℕ} (ε δ r : ℝ) (g : Ω → (Fin p → Fin N) → ℝ) :
    goodEvent ε δ r g = {ω | inGoodEvent p ε δ r (pSpinHamiltonian (g ω))} := rfl

/-- Membership characterization for `goodEvent`. -/
@[simp, grind =]
theorem mem_goodEvent_iff {Ω : Type*} {N p : ℕ} {ε δ r : ℝ}
    {g : Ω → (Fin p → Fin N) → ℝ} {ω : Ω} :
    ω ∈ goodEvent ε δ r g ↔ inGoodEvent p ε δ r (pSpinHamiltonian (g ω)) := Iff.rfl

end LandscapeAndEvents

end Papers.arxiv_2605_14681
