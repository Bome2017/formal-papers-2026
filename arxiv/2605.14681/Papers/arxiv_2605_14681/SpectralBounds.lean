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

public import Papers.arxiv_2605_14681.MainTheorems

import PaperLib.Probability.MarkovChain.Unichain
import Papers.arxiv_2605_14681.Bottleneck

/-!
# Spectral Gap, Uniqueness, REM Limit, and Convolution Identities

Uniqueness of the stationary Gibbs distribution, random energy model (REM) covariance limit,
$t$-fold transition-kernel convolution identity and counterexample to `main.tex:183`, Holley–Stroock
Dirichlet spectral-gap lower bound and high-probability Hamiltonian bound, refutation of the
$p$-uniform exponential rate in `thm:main`, and repaired exponential spectral-gap upper bound
correcting the sign of $\ln \min \pi$ in `main.tex:204` (`arXiv:2605.14681`, Kouraich–Warzel),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14681.eq_of_isIrreducible_of_isStationaryMeasure`,
  `Papers.arxiv_2605_14681.eq_gibbsDist_of_isStationaryMeasure`,
  `Papers.arxiv_2605_14681.eq_gibbsDist_of_isStationaryMeasure_standardGlauberMatrix`:
  uniqueness of the stationary distribution (`main.tex:157`).
- `Papers.arxiv_2605_14681.tendsto_covarianceProfile_atTop_zero`,
  `Papers.arxiv_2605_14681.tendsto_integral_pSpinHamiltonian_mul_atTop_zero`:
  REM decorrelation limit as $p \to \infty$ (`main.tex:175`).
- `Papers.arxiv_2605_14681.vecMul_pow_succ_eq_sum_paths`,
  `Papers.arxiv_2605_14681.not_vecMul_pow_two_eq_printed_formula`:
  $t$-fold Markov convolution path expansion and counterexample to `main.tex:183`.
- `Papers.arxiv_2605_14681.l2Inner_sub_mulVec_eq_dirichlet`,
  `Papers.arxiv_2605_14681.exp_neg_le_one_sub_secondEigenvalue_standardGlauberMatrix`,
  `Papers.arxiv_2605_14681.mixingTime_standardGlauberMatrix_le_of_abs_le`,
  `Papers.arxiv_2605_14681.tendsto_measureReal_forall_abs_pSpinHamiltonian_le`:
  Holley–Stroock Dirichlet spectral-gap lower bound, deterministic mixing-time upper bound, and
  asymptotically full probability of $|H(\sigma)| \le 2 N$.
- `Papers.arxiv_2605_14681.not_thm_main_uniform_c`:
  counterexample to a $p$-uniform rate $c > 0$ in `thm:main` (`main.tex:192-194`).
- `Papers.arxiv_2605_14681.log_inf'_probDist_le`,
  `Papers.arxiv_2605_14681.not_log_inf'_gibbsDist_ge_of_nonneg`,
  `Papers.arxiv_2605_14681.tendsto_measureReal_one_sub_secondEigenvalue_le_exp`:
  sign correction for $\ln \min \pi$ and high-probability exponential spectral-gap upper bound
  (`main.tex:204`).

## Source correspondence

In `main.tex` (`arXiv:2605.14681`):
- `main.tex:157`: `eq_gibbsDist_of_isStationaryMeasure_standardGlauberMatrix`.
- `main.tex:175`: `tendsto_covarianceProfile_atTop_zero`,
  `tendsto_integral_pSpinHamiltonian_mul_atTop_zero`.
- `main.tex:182-184`: `vecMul_pow_succ_eq_sum_paths`, `not_vecMul_pow_two_eq_printed_formula`.
- `\label{thm:main}` (`main.tex:192-194`): `not_thm_main_uniform_c`.
- `main.tex:204`: `log_inf'_probDist_le`, `not_log_inf'_gibbsDist_ge_of_nonneg`,
  `tendsto_measureReal_one_sub_secondEigenvalue_le_exp`.

## Formalization Notes

- **Convolution index ordering in `main.tex:183`**: the printed display sums
  $\mu(\sigma_t) P(\sigma_t, \tau) P(\sigma_{t-1}, \sigma_t) \cdots P(\sigma_1, \sigma_2)$,
  which even at $t = 2$ differs from $\mu P^2$ and fails to normalize to $1$ for
  $N = 2, p = 2, \beta = 1$ (`not_vecMul_pow_two_eq_printed_formula`).
- **Quantifier order in `main.tex` (`\label{thm:main}`, lines 192–194)**: placing $\exists c > 0$
  before $\forall p \ge p_0$ fails for `standardGlauberMatrix` (`not_thm_main_uniform_c`).
- **Sign of $\ln \min_\sigma \pi(\sigma)$ in `main.tex:204`**: for every $N \ge 1$ and $C \ge 0$,
  $\ln \min_\sigma \pi(\sigma) \le -N \ln 2 < C N$ (`not_log_inf'_gibbsDist_ge_of_nonneg`);
  the intended lower bound is $\ln \min_\sigma \pi(\sigma) \ge -C N$, which holds with
  asymptotically full probability (`log_inf'_gibbsDist_ge`,
  `tendsto_measureReal_forall_abs_pSpinHamiltonian_le`) and yields the exponentially small
  spectral gap (`tendsto_measureReal_one_sub_secondEigenvalue_le_exp`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14681

open Finset MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators NNReal ENNReal Topology RealInnerProductSpace

/-! ### 1. Uniqueness of the stationary Gibbs distribution (`main.tex:157`) -/

section StationaryUniqueness

/-- Any two stationary probability distributions of an irreducible row-stochastic matrix on a
nonempty finite space coincide. -/
theorem eq_of_isIrreducible_of_isStationaryMeasure {S : Type*} [Fintype S]
    [Nonempty S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {π₁ π₂ : S → ℝ} (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂)
    (hstat₁ : IsStationaryMeasure P π₁) (hstat₂ : IsStationaryMeasure P π₂) :
    π₁ = π₂ := by
  classical
  have hU := hIrr.isUnichain hP
  exact (hU.eq_stationary hπ₁ hstat₁).trans (hU.eq_stationary hπ₂ hstat₂).symm

/-- Any stationary probability distribution of an irreducible single-spin-flip (or arbitrary
irreducible stochastic) chain preserving `gibbsDist H β` must equal `gibbsDist H β`. -/
theorem eq_gibbsDist_of_isStationaryMeasure {N : ℕ} {H : (Fin N → Bool) → ℝ} {β : ℝ}
    {P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hgibbs : IsStationaryMeasure P (gibbsDist H β))
    {π : (Fin N → Bool) → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) :
    π = gibbsDist H β :=
  eq_of_isIrreducible_of_isStationaryMeasure hP hIrr hπ (isProbDist_gibbsDist H β) hstat hgibbs

/-- `gibbsDist H β` is the unique stationary probability distribution of
`standardGlauberMatrix H β`. -/
theorem eq_gibbsDist_of_isStationaryMeasure_standardGlauberMatrix {N : ℕ}
    (H : (Fin N → Bool) → ℝ) (β : ℝ) {π : (Fin N → Bool) → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure (standardGlauberMatrix H β) π) :
    π = gibbsDist H β :=
  eq_gibbsDist_of_isStationaryMeasure (isStochasticMatrix_standardGlauberMatrix H β)
    (isIrreducible_standardGlauberMatrix H β) (isStationaryMeasure_standardGlauberMatrix H β)
    hπ hstat

end StationaryUniqueness

/-! ### 2. Random energy model (REM) limit (`main.tex:175`) -/

section REMLimit

/-- For normalized Hamming overlap $r \in (0, 1)$, the $p$-spin covariance profile converges to
$0$ as $p \to \infty$. -/
theorem tendsto_covarianceProfile_atTop_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℕ ↦ covarianceProfile p r) atTop (𝓝 0) := by
  simp_rw [covarianceProfile_def]
  refine tendsto_pow_atTop_nhds_zero_of_abs_lt_one ?_
  rw [abs_lt]
  exact ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- At antipodal overlap $r = 1$, `covarianceProfile p 1 = (-1) ^ p`. -/
theorem covarianceProfile_one (p : ℕ) : covarianceProfile p 1 = (-1 : ℝ) ^ p := by
  rw [covarianceProfile_def]
  norm_num

/-- REM decorrelation limit (`main.tex:175`): for any pair of configurations with
$0 < d(\sigma, \tau) < N$, $\mathbb{E}[H(\sigma) H(\tau)] \to 0$ as $p \to \infty$. -/
theorem tendsto_integral_pSpinHamiltonian_mul_atTop_zero {N : ℕ}
    (Ω : ℕ → Type*) [∀ p, MeasurableSpace (Ω p)] (μ : ∀ p, Measure (Ω p))
    (g : ∀ p, Ω p → (Fin p → Fin N) → ℝ) (hg : ∀ p, IsStandardNormalDisorder (μ p) (g p))
    {σ τ : Fin N → Bool} (hd0 : 0 < hammingDist σ τ) (hdN : hammingDist σ τ < N) :
    Tendsto (fun p ↦ ∫ ω, pSpinHamiltonian (g p ω) σ * pSpinHamiltonian (g p ω) τ ∂(μ p))
      atTop (𝓝 0) := by
  have hN : 0 < N := lt_trans hd0 hdN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : (hammingDist σ τ : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hd0) hN_pos, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hdN)⟩
  have heq (p : ℕ) :
      (∫ ω, pSpinHamiltonian (g p ω) σ * pSpinHamiltonian (g p ω) τ ∂(μ p)) =
        (N : ℝ) * covarianceProfile p ((hammingDist σ τ : ℝ) / (N : ℝ)) :=
    integral_pSpinHamiltonian_mul_eq_covarianceProfile hN (hg p) σ τ
  simp_rw [heq]
  simpa [mul_zero] using (tendsto_covarianceProfile_atTop_zero hr).const_mul (N : ℝ)

end REMLimit

/-! ### 3. $t$-fold convolution identity and `main.tex:183` counterexample -/

section ConvolutionAndErratum2

private def finSuccPathEquiv (S : Type*) (m : ℕ) :
    ((Fin (m + 1) → S) × S) ≃ (Fin (m + 2) → S) where
  toFun p := Fin.snoc p.1 p.2
  invFun σ := (Fin.init σ, σ (Fin.last (m + 1)))
  left_inv p := by
    ext
    · simp
    · simp
  right_inv σ := Fin.snoc_init_self σ

/-- Exact $(m + 1)$-fold Markov convolution expansion:
$(\mu P^{m + 1})(\tau) = \sum_{\sigma_0, \dots, \sigma_m}
\mu(\sigma_0) \left(\prod_{k = 0}^{m - 1} P(\sigma_k, \sigma_{k + 1})\right) P(\sigma_m, \tau)$. -/
theorem vecMul_pow_succ_eq_sum_paths {S : Type*} [Fintype S] [DecidableEq S]
    (μ : S → ℝ) (P : Matrix S S ℝ) :
    ∀ (m : ℕ) (τ : S),
      (μ ᵥ* P ^ (m + 1)) τ =
        ∑ σ : Fin (m + 1) → S,
          μ (σ 0) * (∏ k : Fin m, P (σ k.castSucc) (σ k.succ)) * P (σ (Fin.last m)) τ := by
  intro m
  induction m with
  | zero =>
    intro τ
    conv_lhs => rw [zero_add, pow_one]
    have hprod : ∀ σ : Fin (0 + 1) → S,
        (∏ k : Fin 0, P (σ k.castSucc) (σ k.succ)) = 1 := fun _ ↦ Finset.prod_empty
    simp_rw [hprod, mul_one]
    have hlast : Fin.last 0 = 0 := rfl
    simp_rw [hlast]
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) S).symm]
    simp [Matrix.vecMul, dotProduct]
  | succ m ih =>
    intro τ
    have hstep : (μ ᵥ* P ^ (m + 2)) τ = ∑ y : S, (μ ᵥ* P ^ (m + 1)) y * P y τ := by
      rw [show m + 2 = (m + 1) + 1 by rfl, pow_succ, ← Matrix.vecMul_vecMul]
      rfl
    rw [hstep]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hprod_sum :
        (∑ σ : Fin (m + 1) → S, ∑ y : S,
          (μ (σ 0) * (∏ k : Fin m, P (σ k.castSucc) (σ k.succ)) * P (σ (Fin.last m)) y) *
            P y τ) =
          ∑ p : (Fin (m + 1) → S) × S,
            (μ (p.1 0) * (∏ k : Fin m, P (p.1 k.castSucc) (p.1 k.succ)) *
              P (p.1 (Fin.last m)) p.2) * P p.2 τ :=
      (Fintype.sum_prod_type (fun p : (Fin (m + 1) → S) × S ↦
        (μ (p.1 0) * (∏ k : Fin m, P (p.1 k.castSucc) (p.1 k.succ)) *
          P (p.1 (Fin.last m)) p.2) * P p.2 τ)).symm
    rw [hprod_sum]
    refine Fintype.sum_equiv (finSuccPathEquiv S m) _ _ fun p ↦ ?_
    rcases p with ⟨σ, y⟩
    dsimp only [finSuccPathEquiv, Equiv.coe_fn_mk]
    have h0 : Fin.snoc (α := fun _ ↦ S) σ y 0 = σ 0 := by simp
    have hlast : Fin.snoc (α := fun _ ↦ S) σ y (Fin.last (m + 1)) = y := by simp
    have hprod :
        (∏ k : Fin (m + 1),
          P (Fin.snoc (α := fun _ ↦ S) σ y k.castSucc)
            (Fin.snoc (α := fun _ ↦ S) σ y k.succ)) =
          (∏ k : Fin m, P (σ k.castSucc) (σ k.succ)) * P (σ (Fin.last m)) y := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [h0, hlast, hprod]
    ring

/-- Two-step convolution specialization:
$(\mu P^2)(\tau) = \sum_{\sigma_1, \sigma_2} \mu(\sigma_1) P(\sigma_1, \sigma_2) P(\sigma_2, \tau)$.
-/
theorem vecMul_pow_two_eq_sum {S : Type*} [Fintype S] [DecidableEq S]
    (μ : S → ℝ) (P : Matrix S S ℝ) (τ : S) :
    (μ ᵥ* P ^ 2) τ = ∑ σ₁ : S, ∑ σ₂ : S, μ σ₁ * P σ₁ σ₂ * P σ₂ τ := by
  rw [vecMul_pow_succ_eq_sum_paths μ P 1 τ]
  let e : (S × S) ≃ (Fin 2 → S) :=
    { toFun := fun p k ↦ if k = 0 then p.1 else p.2
      invFun := fun σ ↦ (σ 0, σ 1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun σ ↦ funext fun k ↦ by fin_cases k <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  simp [e, Fin.last]

private lemma pSpinHamiltonian_fin2_unit_coupling (σ : Fin 2 → Bool) :
    pSpinHamiltonian (fun j : Fin 2 → Fin 2 ↦ if j 0 = 0 ∧ j 1 = 1 then (1 : ℝ) else 0) σ =
      -(Real.sqrt 2)⁻¹ * (isingSpin (σ 0) * isingSpin (σ 1)) := by
  let g : (Fin 2 → Fin 2) → ℝ := fun j ↦ if j 0 = 0 ∧ j 1 = 1 then 1 else 0
  change pSpinHamiltonian g σ = -(Real.sqrt 2)⁻¹ * (isingSpin (σ 0) * isingSpin (σ 1))
  rw [pSpinHamiltonian_def]
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p k ↦ if k = 0 then p.1 else p.2
      invFun := fun j ↦ (j 0, j 1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun j ↦ funext fun k ↦ by fin_cases k <;> simp }
  have hsum : (∑ j : Fin 2 → Fin 2, g j * ∏ k : Fin 2, isingSpin (σ (j k))) =
      isingSpin (σ 0) * isingSpin (σ 1) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [g, e]
  have h2 : ((2 : ℕ) : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) = Real.sqrt 2 := by
    rw [Nat.cast_ofNat, show ((2 : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  rw [hsum, h2]

/-- Counterexample to the literal $t$-fold convolution formula printed in `main.tex:183` at
$t = 2$: taking $N = 2$, $p = 2$, $\beta = 1$, $H(\sigma) = -2^{-1/2} \sigma_0 \sigma_1$,
$P = \mathrm{standardGlauberMatrix}\ H\ 1$, and Dirac initial law $\mu = \delta_{(+,+)}$,
the printed formula sums over $\tau$ to $1 - (1 + e^{\sqrt{2}})^{-1} + (1 + e^{-\sqrt{2}})^{-1}
> 1$, so it neither equals $\mu P^2$ nor defines a probability distribution. -/
theorem not_vecMul_pow_two_eq_printed_formula :
    ∃ (g : (Fin 2 → Fin 2) → ℝ) (μ : (Fin 2 → Bool) → ℝ),
      let H := pSpinHamiltonian g
      let P := standardGlauberMatrix H 1
      let printed : (Fin 2 → Bool) → ℝ :=
        fun τ ↦ ∑ σ₁ : Fin 2 → Bool, ∑ σ₂ : Fin 2 → Bool, μ σ₂ * P σ₂ τ * P σ₁ σ₂
      IsProbDist μ ∧ IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic ∧
        IsStationaryMeasure P (gibbsDist H 1) ∧ IsSingleSpinFlipWalk P ∧
        printed ≠ (μ ᵥ* P ^ 2) ∧ ¬ IsProbDist printed := by
  let g : (Fin 2 → Fin 2) → ℝ := fun j ↦ if j 0 = 0 ∧ j 1 = 1 then 1 else 0
  let σ₀ : Fin 2 → Bool := fun _ ↦ true
  let μ : (Fin 2 → Bool) → ℝ := Pi.single σ₀ (1 : ℝ)
  let H := pSpinHamiltonian g
  let P := standardGlauberMatrix H 1
  let printed : (Fin 2 → Bool) → ℝ :=
    fun τ ↦ ∑ σ₁ : Fin 2 → Bool, ∑ σ₂ : Fin 2 → Bool, μ σ₂ * P σ₂ τ * P σ₁ σ₂
  have hP := isStochasticMatrix_standardGlauberMatrix H 1
  have hμ : IsProbDist μ := isProbDist_pi_single σ₀
  have hsum_gt : 1 < ∑ τ : Fin 2 → Bool, printed τ := by
    have hprinted_sum : ∑ τ : Fin 2 → Bool, printed τ = ∑ σ₁ : Fin 2 → Bool, P σ₁ σ₀ := by
      dsimp only [printed]
      have hτ (σ₁ σ₂ : Fin 2 → Bool) :
          ∑ τ : Fin 2 → Bool, μ σ₂ * P σ₂ τ * P σ₁ σ₂ = μ σ₂ * P σ₁ σ₂ := by
        calc ∑ τ : Fin 2 → Bool, μ σ₂ * P σ₂ τ * P σ₁ σ₂
            = ∑ τ : Fin 2 → Bool, (μ σ₂ * P σ₁ σ₂) * P σ₂ τ :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (μ σ₂ * P σ₁ σ₂) * ∑ τ : Fin 2 → Bool, P σ₂ τ := (Finset.mul_sum _ _ _).symm
          _ = μ σ₂ * P σ₁ σ₂ := by rw [hP.row_sum σ₂, mul_one]
      calc ∑ τ : Fin 2 → Bool, ∑ σ₁ : Fin 2 → Bool, ∑ σ₂ : Fin 2 → Bool,
              μ σ₂ * P σ₂ τ * P σ₁ σ₂
          = ∑ σ₁ : Fin 2 → Bool, ∑ σ₂ : Fin 2 → Bool, ∑ τ : Fin 2 → Bool,
              μ σ₂ * P σ₂ τ * P σ₁ σ₂ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ σ₁ : Fin 2 → Bool, ∑ σ₂ : Fin 2 → Bool, μ σ₂ * P σ₁ σ₂ := by
            refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ hτ σ₁ σ₂
        _ = ∑ σ₁ : Fin 2 → Bool, P σ₁ σ₀ := by
            refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
            simp [μ, Pi.single_apply, ite_mul]
    rw [hprinted_sum]
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun σ ↦ (σ 0, σ 1)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun σ ↦ funext fun i ↦ by fin_cases i <;> simp }
    let σ₁₀ : Fin 2 → Bool := e (false, true)
    let σ₀₁ : Fin 2 → Bool := e (true, false)
    let σ₀₀ : Fin 2 → Bool := e (false, false)
    have hH_tt : H σ₀ = -(Real.sqrt 2)⁻¹ := by
      simpa [H, σ₀, isingSpin_def] using pSpinHamiltonian_fin2_unit_coupling σ₀
    have hH_ft : H σ₁₀ = (Real.sqrt 2)⁻¹ := by
      simpa [H, σ₁₀, e, isingSpin_def] using pSpinHamiltonian_fin2_unit_coupling σ₁₀
    have hH_tf : H σ₀₁ = (Real.sqrt 2)⁻¹ := by
      simpa [H, σ₀₁, e, isingSpin_def] using pSpinHamiltonian_fin2_unit_coupling σ₀₁
    have hhd_ft : hammingDist σ₀ σ₁₀ = 1 := by
      have hf : Finset.univ.filter (fun i : Fin 2 ↦ σ₀ i ≠ σ₁₀ i) = {0} := by
        ext i; fin_cases i <;> simp [σ₀, σ₁₀, e]
      simp [hammingDist, hf]
    have hhd_tf : hammingDist σ₀ σ₀₁ = 1 := by
      have hf : Finset.univ.filter (fun i : Fin 2 ↦ σ₀ i ≠ σ₀₁ i) = {1} := by
        ext i; fin_cases i <;> simp [σ₀, σ₀₁, e]
      simp [hammingDist, hf]
    have hhd_ff : hammingDist σ₀₀ σ₀ = 2 := by
      have hf : Finset.univ.filter (fun i : Fin 2 ↦ σ₀₀ i ≠ σ₀ i) = Finset.univ := by
        ext i; fin_cases i <;> simp [σ₀, σ₀₀, e]
      simp [hammingDist, hf]
    have hfilt : Finset.univ.filter (fun ω ↦ hammingDist σ₀ ω = 1) = {σ₁₀, σ₀₁} := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hhd
        obtain ⟨i, rfl⟩ := hammingDist_eq_one_iff.mp hhd
        fin_cases i
        · left; ext j; fin_cases j <;> simp [σ₀, σ₁₀, e]
        · right; ext j; fin_cases j <;> simp [σ₀, σ₀₁, e]
      · rintro (rfl | rfl)
        · exact hhd_ft
        · exact hhd_tf
    have hne_pair : σ₁₀ ≠ σ₀₁ := fun h ↦ by
      have h0 := congrFun h 0
      simp [σ₁₀, σ₀₁, e] at h0
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2inv : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      calc 2 * (Real.sqrt 2)⁻¹
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
            rw [Real.mul_self_sqrt (by norm_num)]
        _ = Real.sqrt 2 := by field_simp [hsqrt_pos.ne']
    have hdiag : P σ₀ σ₀ = 1 - (1 + Real.exp (Real.sqrt 2))⁻¹ := by
      dsimp only [P]
      rw [standardGlauberMatrix_diag, hfilt, Finset.sum_pair hne_pair, hH_tt, hH_ft, hH_tf]
      have harg : 1 * ((Real.sqrt 2)⁻¹ - -(Real.sqrt 2)⁻¹) = Real.sqrt 2 := by
        rw [one_mul, sub_neg_eq_add, ← two_mul, h2inv]
      rw [harg]
      norm_num
      ring
    have hP_nb : ∀ σ : Fin 2 → Bool, hammingDist σ₀ σ = 1 → H σ = (Real.sqrt 2)⁻¹ →
        P σ σ₀ = (2 : ℝ)⁻¹ * (1 + Real.exp (-Real.sqrt 2))⁻¹ := by
      intro σ hhd hHσ
      dsimp only [P]
      rw [standardGlauberMatrix_of_hammingDist_eq_one H 1 (by rw [hammingDist_comm]; exact hhd),
        hH_tt, hHσ]
      have harg : 1 * (-(Real.sqrt 2)⁻¹ - (Real.sqrt 2)⁻¹) = -Real.sqrt 2 := by
        rw [one_mul, sub_eq_add_neg, ← neg_add, ← two_mul, h2inv]
      rw [harg]
      norm_num
    have hP_ft : P σ₁₀ σ₀ = (2 : ℝ)⁻¹ * (1 + Real.exp (-Real.sqrt 2))⁻¹ :=
      hP_nb σ₁₀ hhd_ft hH_ft
    have hP_tf : P σ₀₁ σ₀ = (2 : ℝ)⁻¹ * (1 + Real.exp (-Real.sqrt 2))⁻¹ :=
      hP_nb σ₀₁ hhd_tf hH_tf
    have hP_ff : P σ₀₀ σ₀ = 0 := by
      dsimp only [P]
      exact standardGlauberMatrix_eq_zero_of_one_lt_hammingDist H 1 (by omega)
    have hsum_col : ∑ σ₁ : Fin 2 → Bool, P σ₁ σ₀ =
        1 - (1 + Real.exp (Real.sqrt 2))⁻¹ + (1 + Real.exp (-Real.sqrt 2))⁻¹ := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool]
      have he_tt : e (true, true) = σ₀ := by ext i; fin_cases i <;> simp [e, σ₀]
      change (P (e (true, true)) σ₀ + P (e (true, false)) σ₀) +
          (P (e (false, true)) σ₀ + P (e (false, false)) σ₀) = _
      rw [he_tt, hdiag, hP_tf, hP_ft, hP_ff]
      ring
    have hexp_lt : Real.exp (-Real.sqrt 2) < Real.exp (Real.sqrt 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hinv_lt : (1 + Real.exp (Real.sqrt 2))⁻¹ < (1 + Real.exp (-Real.sqrt 2))⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
    rw [hsum_col]
    linarith
  refine ⟨g, μ, hμ, hP, isIrreducible_standardGlauberMatrix H 1,
    isAperiodic_standardGlauberMatrix H 1, isStationaryMeasure_standardGlauberMatrix H 1,
    isSingleSpinFlipWalk_standardGlauberMatrix H 1, ?_, ?_⟩
  · have hpow_sum : ∑ τ : Fin 2 → Bool, (μ ᵥ* P ^ 2) τ = 1 :=
      ((hP.pow 2).vecMul_isProbDist hμ).sum_eq_one
    intro heq
    rw [heq, hpow_sum] at hsum_gt
    exact lt_irrefl 1 hsum_gt
  · intro hp
    linarith [hp.sum_eq_one]

end ConvolutionAndErratum2

/-! ### 4. Holley–Stroock Dirichlet spectral gap and high-probability Hamiltonian bound -/

section DirichletAndHamiltonianBound

/-- Reversible Dirichlet form identity:
$\langle f, (I - P) f \rangle_\pi = \frac{1}{2} \sum_{x, y} \pi(x) P(x, y) (f(x) - f(y))^2$. -/
theorem l2Inner_sub_mulVec_eq_dirichlet {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (f : S → ℝ) :
    l2Inner π f (f - P *ᵥ f) =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2 := by
  have hexpand : ∀ x y : S, π x * P x y * (f x - f y) ^ 2 =
      π x * P x y * f x ^ 2 + π x * P x y * f y ^ 2 - 2 * (π x * (f x * (P x y * f y))) := by
    intro x y; ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ x : S, ∑ y : S, π x * P x y * f x ^ 2) = l2Inner π f f := by
    rw [l2Inner_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc ∑ y : S, π x * P x y * f x ^ 2
        = ∑ y : S, (π x * f x ^ 2) * P x y := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (π x * f x ^ 2) * ∑ y : S, P x y := (Finset.mul_sum _ _ _).symm
      _ = π x * (f x * f x) := by rw [hP.row_sum x, mul_one]; ring
  have h2 : (∑ x : S, ∑ y : S, π x * P x y * f y ^ 2) = l2Inner π f f := by
    rw [Finset.sum_comm, l2Inner_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc ∑ x : S, π x * P x y * f y ^ 2
        = ∑ x : S, (π y * f y ^ 2) * P y x := Finset.sum_congr rfl fun x _ ↦ by
          rw [hrev x y]; ring
      _ = (π y * f y ^ 2) * ∑ x : S, P y x := (Finset.mul_sum _ _ _).symm
      _ = π y * (f y * f y) := by rw [hP.row_sum y, mul_one]; ring
  have h3 : (∑ x : S, ∑ y : S, 2 * (π x * (f x * (P x y * f y)))) =
      2 * l2Inner π f (P *ᵥ f) := by
    rw [l2Inner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [h1, h2, h3]
  have hlhs : l2Inner π f (f - P *ᵥ f) = l2Inner π f f - l2Inner π f (P *ᵥ f) := by
    simp only [l2Inner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hlhs]
  ring

/-- Holley–Stroock spectral-gap lower bound for `standardGlauberMatrix H β`: whenever $N > 0$,
$\beta \ge 0$, and $|H(\sigma)| \le M$ for all $\sigma$,
$\frac{1}{N} \exp(-2 \beta M) \le 1 - \lambda_2(\mathrm{standardGlauberMatrix}\ H\ \beta)$. -/
theorem exp_neg_le_one_sub_secondEigenvalue_standardGlauberMatrix {N : ℕ} (hN : 0 < N)
    {H : (Fin N → Bool) → ℝ} {β M : ℝ} (hβ : 0 ≤ β) (hM : ∀ σ : Fin N → Bool, |H σ| ≤ M) :
    (1 / (N : ℝ)) * Real.exp (-(2 * β * M)) ≤
      1 - (standardGlauberMatrix H β).secondEigenvalue := by
  let P := standardGlauberMatrix H β
  let π := gibbsDist H β
  have hP : IsStochasticMatrix P := isStochasticMatrix_standardGlauberMatrix H β
  have hrev : IsReversibleMeasure P π := isReversibleMeasure_standardGlauberMatrix H β
  have hπ_prob : IsProbDist π := isProbDist_gibbsDist H β
  have hπ : ∀ σ, 0 < π σ := gibbsDist_pos H β
  have : Nontrivial (Fin N → Bool) := by
    refine ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ ?_⟩⟩
    have h0 := congrFun h ⟨0, hN⟩
    simp at h0
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Matrix.meanZeroFin_nonempty hπ_prob)
    (Matrix.meanZeroEigenvalues hP hrev hπ)
  have hsec_eq : P.secondEigenvalue = Matrix.meanZeroEigenvalues hP hrev hπ j := by
    rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ, hj]
  set uVec : EuclideanSpace ℝ (Fin N → Bool) :=
    (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ (Fin N → Bool))
  have hmul_id (σ : Fin N → Bool) : Real.sqrt (π σ) * (uVec σ / Real.sqrt (π σ)) = uVec σ :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ σ)).ne'
  let f : (Fin N → Bool) → ℝ := fun σ ↦ uVec σ / Real.sqrt (π σ)
  have hf_ne : f ≠ 0 := fun hf ↦ by
    have hu0 : uVec = 0 := by
      ext σ
      change uVec.ofLp σ = 0
      have hfσ : uVec.ofLp σ / Real.sqrt (π σ) = 0 := congrFun hf σ
      rw [← hmul_id σ, hfσ, mul_zero]
    have hnorm : ‖uVec‖ = 1 :=
      (Matrix.meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j
    simp [hu0] at hnorm
  have hf_mean : l2Inner π f (fun _ ↦ 1) = 0 := by
    refine (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mp ?_
    rw [show (WithLp.toLp 2 (fun σ ↦ Real.sqrt (π σ) * f σ) :
        EuclideanSpace ℝ (Fin N → Bool)) = uVec by ext σ; exact hmul_id σ]
    exact (Matrix.meanZeroEigenvectorBasis hP hrev hπ j).2
  have hPf : P *ᵥ f = P.secondEigenvalue • f := by
    rw [hsec_eq, Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul_id]
    exact Matrix.mulVec_meanZeroEigenvectorBasis hP hrev hπ j
  obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.mp hf_ne
  have hf_pos : 0 < l2Inner π f f :=
    Finset.sum_pos' (fun σ _ ↦ mul_nonneg (hπ σ).le (mul_self_nonneg _))
      ⟨σ₀, Finset.mem_univ σ₀, mul_pos (hπ σ₀) (mul_self_pos.mpr hσ₀)⟩
  have hdir_eig : l2Inner π f (f - P *ᵥ f) = (1 - P.secondEigenvalue) * l2Inner π f f := by
    rw [hPf]
    simp only [l2Inner_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let H0 : (Fin N → Bool) → ℝ := fun _ ↦ 0
  let P₀ := standardGlauberMatrix H0 0
  let u : (Fin N → Bool) → ℝ := fun _ ↦ ((2 : ℝ) ^ N)⁻¹
  have hu_part : gibbsPartition H0 0 = (2 : ℝ) ^ N := by
    rw [gibbsPartition_def]
    simp [H0]
  have hu_eq : gibbsDist H0 0 = u := by
    ext σ
    rw [gibbsDist_def, hu_part]
    simp [H0, u]
  have hP₀ : IsStochasticMatrix P₀ := isStochasticMatrix_standardGlauberMatrix H0 0
  have hrev₀ : IsReversibleMeasure P₀ u := hu_eq ▸ isReversibleMeasure_standardGlauberMatrix H0 0
  have hu_prob : IsProbDist u := hu_eq ▸ isProbDist_gibbsDist H0 0
  have hu_pos : ∀ σ, 0 < u σ := fun _ ↦ by positivity
  let m : ℝ := l2Inner u f (fun _ ↦ 1)
  let f₀ : (Fin N → Bool) → ℝ := fun σ ↦ f σ - m
  have hf₀_mean : l2Inner u f₀ (fun _ ↦ 1) = 0 := by
    rw [l2Inner_def]
    dsimp only [f₀]
    simp_rw [mul_one, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hu_prob.sum_eq_one, one_mul]
    dsimp only [m]
    simp_rw [l2Inner_def, mul_one]
    rw [sub_self]
  have hgap₀ := one_div_le_one_sub_secondEigenvalue_uniformGlauber hN
  have hray₀ := one_sub_secondEigenvalue_mul_l2Inner_le hP₀ hrev₀ hu_prob hu_pos hf₀_mean
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hvar_u_pos : 0 ≤ l2Inner u f₀ f₀ := l2Inner_self_nonneg hu_prob.nonneg f₀
  have hray₀' : (1 / (N : ℝ)) * l2Inner u f₀ f₀ ≤ l2Inner u f₀ (f₀ - P₀ *ᵥ f₀) :=
    (mul_le_mul_of_nonneg_right hgap₀ hvar_u_pos).trans hray₀
  let Z : ℝ := gibbsPartition H β
  have hZ_pos : 0 < Z := gibbsPartition_pos H β
  have hπ_le : ∀ σ : Fin N → Bool, π σ ≤ Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M) * u σ := by
    intro σ
    have hHσ : -β * H σ ≤ β * M := by
      have := (abs_le.mp (hM σ)).1
      nlinarith
    have hexp : Real.exp (-β * H σ) ≤ Real.exp (β * M) := Real.exp_le_exp.mpr hHσ
    have h2u : (2 : ℝ) ^ N * u σ = 1 := by
      dsimp only [u]
      exact mul_inv_cancel₀ (by positivity)
    calc π σ = Z⁻¹ * Real.exp (-β * H σ) := rfl
      _ ≤ Z⁻¹ * Real.exp (β * M) := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hZ_pos.le)
      _ = Z⁻¹ * ((2 : ℝ) ^ N * u σ) * Real.exp (β * M) := by rw [h2u, mul_one]
      _ = Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M) * u σ := by ring
  have hvar_cmp : l2Inner π f f ≤ Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M) * l2Inner u f₀ f₀ := by
    have hshift : l2Inner π f f ≤ l2Inner π f₀ f₀ := by
      have hexp_eq : l2Inner π f₀ f₀ =
          l2Inner π f f - 2 * m * l2Inner π f (fun _ ↦ 1) + m ^ 2 * ∑ σ, π σ := by
        have hpt (σ : Fin N → Bool) :
            π σ * (f₀ σ * f₀ σ) =
              π σ * (f σ * f σ) - 2 * m * (π σ * (f σ * 1)) + m ^ 2 * π σ := by
          dsimp only [f₀]
          ring
        rw [l2Inner_def, l2Inner_def, l2Inner_def]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hexp_eq, hf_mean, hπ_prob.sum_eq_one, mul_zero, sub_zero, mul_one]
      linarith [sq_nonneg m]
    refine hshift.trans ?_
    rw [l2Inner_def, l2Inner_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hsq : 0 ≤ f₀ σ * f₀ σ := mul_self_nonneg _
    calc π σ * (f₀ σ * f₀ σ)
        ≤ (Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M) * u σ) * (f₀ σ * f₀ σ) :=
          mul_le_mul_of_nonneg_right (hπ_le σ) hsq
      _ = Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M) * (u σ * (f₀ σ * f₀ σ)) := by ring
  have hedge_cmp : ∀ σ τ : Fin N → Bool,
      u σ * P₀ σ τ * (f₀ σ - f₀ τ) ^ 2 ≤
        (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)) * (π σ * P σ τ * (f σ - f τ) ^ 2) := by
    intro σ τ
    have hdiff : f₀ σ - f₀ τ = f σ - f τ := by dsimp only [f₀]; ring
    rw [hdiff]
    by_cases hd : hammingDist σ τ = 1
    · have hP₀_val : u σ * P₀ σ τ = ((2 : ℝ) ^ N)⁻¹ * (2 * (N : ℝ))⁻¹ := by
        dsimp only [P₀, u]
        rw [standardGlauberMatrix_of_hammingDist_eq_one H0 0 hd]
        norm_num [H0]
      have hP_val : π σ * P σ τ =
          Z⁻¹ * (N : ℝ)⁻¹ * (Real.exp (β * H σ) + Real.exp (β * H τ))⁻¹ := by
        dsimp only [π, P]
        rw [gibbsDist_def, standardGlauberMatrix_of_hammingDist_eq_one H β hd]
        have hden : 1 + Real.exp (β * (H τ - H σ)) ≠ 0 := by positivity
        have hexp_eq : Real.exp (-β * H σ) * (1 + Real.exp (β * (H τ - H σ)))⁻¹ =
            (Real.exp (β * H σ) + Real.exp (β * H τ))⁻¹ := by
          have hs : Real.exp (-β * H σ) = (Real.exp (β * H σ))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          have ht : Real.exp (β * H σ) * Real.exp (β * (H τ - H σ)) = Real.exp (β * H τ) := by
            rw [← Real.exp_add]; congr 1; ring
          have hpos1 : Real.exp (β * H σ) + Real.exp (β * H τ) ≠ 0 := by positivity
          calc Real.exp (-β * H σ) * (1 + Real.exp (β * (H τ - H σ)))⁻¹
              = (Real.exp (β * H σ) * (1 + Real.exp (β * (H τ - H σ))))⁻¹ := by
                rw [hs, mul_inv]
            _ = (Real.exp (β * H σ) + Real.exp (β * H τ))⁻¹ := by
                rw [mul_add, mul_one, ht]
        calc Z⁻¹ * Real.exp (-β * H σ) * ((N : ℝ)⁻¹ * (1 + Real.exp (β * (H τ - H σ)))⁻¹)
            = Z⁻¹ * (N : ℝ)⁻¹ * (Real.exp (-β * H σ) * (1 + Real.exp (β * (H τ - H σ)))⁻¹) := by
              ring
          _ = Z⁻¹ * (N : ℝ)⁻¹ * (Real.exp (β * H σ) + Real.exp (β * H τ))⁻¹ := by
              rw [hexp_eq]
      have hsum_exp : Real.exp (β * H σ) + Real.exp (β * H τ) ≤ 2 * Real.exp (β * M) := by
        have h1 : β * H σ ≤ β * M := mul_le_mul_of_nonneg_left (abs_le.mp (hM σ)).2 hβ
        have h2 : β * H τ ≤ β * M := mul_le_mul_of_nonneg_left (abs_le.mp (hM τ)).2 hβ
        linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
      have hinv_ge : (2 * Real.exp (β * M))⁻¹ ≤ (Real.exp (β * H σ) + Real.exp (β * H τ))⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr hsum_exp
      have hP_ge : Z⁻¹ * (2 * (N : ℝ))⁻¹ * Real.exp (-(β * M)) ≤ π σ * P σ τ := by
        rw [hP_val]
        calc Z⁻¹ * (2 * (N : ℝ))⁻¹ * Real.exp (-(β * M))
            = Z⁻¹ * (N : ℝ)⁻¹ * (2 * Real.exp (β * M))⁻¹ := by
              rw [mul_inv, mul_inv, Real.exp_neg]; ring
          _ ≤ Z⁻¹ * (N : ℝ)⁻¹ * (Real.exp (β * H σ) + Real.exp (β * H τ))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      have hedge : u σ * P₀ σ τ ≤ (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)) * (π σ * P σ τ) := by
        calc u σ * P₀ σ τ
            = ((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M) *
                (Z⁻¹ * (2 * (N : ℝ))⁻¹ * Real.exp (-(β * M))) := by
              rw [hP₀_val, Real.exp_neg]
              field_simp [hZ_pos.ne']
          _ ≤ (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)) * (π σ * P σ τ) :=
              mul_le_mul_of_nonneg_left hP_ge (by positivity)
      calc u σ * P₀ σ τ * (f σ - f τ) ^ 2
          ≤ (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)) * (π σ * P σ τ) * (f σ - f τ) ^ 2 :=
            mul_le_mul_of_nonneg_right hedge (sq_nonneg _)
        _ = (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)) * (π σ * P σ τ * (f σ - f τ) ^ 2) := by
            ring
    · by_cases hst : σ = τ
      · subst hst; simp
      · have hgt1 : 1 < hammingDist σ τ := by
          have hpos : 0 < hammingDist σ τ := hammingDist_pos.mpr hst
          omega
        have hP₀0 : P₀ σ τ = 0 := standardGlauberMatrix_eq_zero_of_one_lt_hammingDist H0 0 hgt1
        have hP0 : P σ τ = 0 := standardGlauberMatrix_eq_zero_of_one_lt_hammingDist H β hgt1
        simp [hP₀0, hP0]
  have hdir_cmp : l2Inner u f₀ (f₀ - P₀ *ᵥ f₀) ≤
      (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)) * l2Inner π f (f - P *ᵥ f) := by
    rw [l2Inner_sub_mulVec_eq_dirichlet hP₀ hrev₀ f₀, l2Inner_sub_mulVec_eq_dirichlet hP hrev f,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ ↦ hedge_cmp σ τ
  have hpoincare : l2Inner π f f ≤
      (N : ℝ) * Real.exp (2 * β * M) * l2Inner π f (f - P *ᵥ f) := by
    have hmul_const : (Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M)) *
        ((N : ℝ) * (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M))) =
        (N : ℝ) * Real.exp (2 * β * M) := by
      have h2ne : (2 : ℝ) ^ N ≠ 0 := by positivity
      calc (Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M)) *
              ((N : ℝ) * (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)))
          = (Z⁻¹ * Z) * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N)⁻¹) * (N : ℝ) *
              (Real.exp (β * M) * Real.exp (β * M)) := by ring
        _ = (N : ℝ) * Real.exp (2 * β * M) := by
            rw [inv_mul_cancel₀ hZ_pos.ne', mul_inv_cancel₀ h2ne, one_mul, one_mul,
              ← Real.exp_add, show β * M + β * M = 2 * β * M by ring]
    have hstep1 : l2Inner u f₀ f₀ ≤ (N : ℝ) * l2Inner u f₀ (f₀ - P₀ *ᵥ f₀) := by
      calc l2Inner u f₀ f₀ = (N : ℝ) * ((1 / (N : ℝ)) * l2Inner u f₀ f₀) := by
            field_simp [hNpos.ne']
        _ ≤ (N : ℝ) * l2Inner u f₀ (f₀ - P₀ *ᵥ f₀) :=
            mul_le_mul_of_nonneg_left hray₀' hNpos.le
    calc l2Inner π f f
        ≤ (Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M)) * l2Inner u f₀ f₀ := hvar_cmp
      _ ≤ (Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M)) *
            ((N : ℝ) * ((((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)) *
              l2Inner π f (f - P *ᵥ f))) :=
          mul_le_mul_of_nonneg_left
            (hstep1.trans (mul_le_mul_of_nonneg_left hdir_cmp hNpos.le)) (by positivity)
      _ = ((Z⁻¹ * (2 : ℝ) ^ N * Real.exp (β * M)) *
            ((N : ℝ) * (((2 : ℝ) ^ N)⁻¹ * Z * Real.exp (β * M)))) *
            l2Inner π f (f - P *ᵥ f) := by ring
      _ = (N : ℝ) * Real.exp (2 * β * M) * l2Inner π f (f - P *ᵥ f) := by rw [hmul_const]
  rw [hdir_eig, ← mul_assoc] at hpoincare
  have h1 : 1 ≤ (N : ℝ) * Real.exp (2 * β * M) * (1 - P.secondEigenvalue) := by
    by_contra hlt
    push Not at hlt
    have hcontr : (N : ℝ) * Real.exp (2 * β * M) * (1 - P.secondEigenvalue) * l2Inner π f f <
        1 * l2Inner π f f := mul_lt_mul_of_pos_right hlt hf_pos
    linarith
  have hpos_coef : 0 < (N : ℝ) * Real.exp (2 * β * M) := by positivity
  calc (1 / (N : ℝ)) * Real.exp (-(2 * β * M))
      = ((N : ℝ) * Real.exp (2 * β * M))⁻¹ := by
        rw [mul_inv, one_div, Real.exp_neg]
    _ ≤ 1 - P.secondEigenvalue := (inv_le_iff_one_le_mul₀ hpos_coef).mpr (by linarith)

/-- Deterministic mixing-time upper bound for `standardGlauberMatrix H β` whenever $N > 0$,
$\beta \ge 0$, and $|H(\sigma)| \le M$ for all $\sigma$. -/
theorem mixingTime_standardGlauberMatrix_le_of_abs_le {N : ℕ} (hN : 0 < N)
    {H : (Fin N → Bool) → ℝ} {β M : ℝ} (hβ : 0 ≤ β) (hM : ∀ σ : Fin N → Bool, |H σ| ≤ M) :
    ((standardGlauberMatrix H β).mixingTime (gibbsDist H β) (1 / 4) : ℝ) ≤
      (Real.log 4 + 2 * β * M + (N : ℝ) * Real.log 2) * (N : ℝ) * Real.exp (2 * β * M) := by
  have hmix := mixingTime_standardGlauberMatrix_quarter_le H β
  have hlog_min := log_inf'_gibbsDist_ge H hβ hM
  have hgap := exp_neg_le_one_sub_secondEigenvalue_standardGlauberMatrix hN hβ hM
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hgap_pos : 0 < 1 - (standardGlauberMatrix H β).secondEigenvalue :=
    lt_of_lt_of_le (by positivity) hgap
  have hnum_le : Real.log 4 - Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β)) ≤
      Real.log 4 + 2 * β * M + (N : ℝ) * Real.log 2 := by
    linarith
  have hnum_nn : 0 ≤ Real.log 4 -
      Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β)) := by
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β) :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ gibbsDist_pos H β σ
    have hinf_le1 : Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β) ≤ 1 :=
      (isProbDist_gibbsDist H β).inf'_le_one
    have hlog_le0 : Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β)) ≤ 0 :=
      Real.log_nonpos hinf_pos.le hinf_le1
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hdiv : (Real.log 4 - Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β))) /
      (1 - (standardGlauberMatrix H β).secondEigenvalue) ≤
      (Real.log 4 + 2 * β * M + (N : ℝ) * Real.log 2) /
        ((1 / (N : ℝ)) * Real.exp (-(2 * β * M))) :=
    div_le_div₀ (by linarith) hnum_le (by positivity) hgap
  refine hmix.trans (hdiv.trans_eq ?_)
  rw [div_eq_mul_inv, mul_inv, inv_div, div_one, Real.exp_neg, inv_inv]
  ring

private lemma gaussianQ_eq_measureReal_pSpinHamiltonian_gt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ} (hN : 0 < N)
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    (σ : Fin N → Bool) (u : ℝ) :
    μ.real {ω | u * Real.sqrt (N : ℝ) < pSpinHamiltonian (g ω) σ} =
      ProbabilityTheory.gaussianQ u := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hX := hasLaw_pSpinHamiltonian hN hg σ
  let c : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have hscaled : HasLaw (fun ω ↦ c * pSpinHamiltonian (g ω) σ) (gaussianReal 0 1) μ := by
    have hmul := gaussianReal_const_mul hX c
    have hc_var : NNReal.mk (c ^ 2) (sq_nonneg c) * (N : ℝ≥0) = 1 := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one, c, inv_pow,
        Real.sq_sqrt hN_pos.le]
      exact inv_mul_cancel₀ hN_pos.ne'
    rwa [mul_zero, hc_var] at hmul
  have hset : {ω | u * Real.sqrt (N : ℝ) < pSpinHamiltonian (g ω) σ} =
      {ω | u < c * pSpinHamiltonian (g ω) σ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, c]
    rw [mul_comm u]
    exact (lt_inv_mul_iff₀ hs_pos).symm
  rw [hset, hscaled.measureReal_eq (p := fun x ↦ u < x) measurableSet_Ioi,
    ProbabilityTheory.gaussianQ_eq_measureReal_Ioi u]
  rfl

/-- Null-measurability of the bounded-energy event `∀ σ, |H(σ)| ≤ M`. -/
theorem nullMeasurableSet_forall_abs_pSpinHamiltonian_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (M : ℝ) :
    NullMeasurableSet {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g ω) σ| ≤ M} μ := by
  have heq : {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g ω) σ| ≤ M} =
      ⋂ σ : Fin N → Bool, {ω | M < |pSpinHamiltonian (g ω) σ|}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_lt]
  rw [heq]
  refine NullMeasurableSet.iInter fun σ ↦ ?_
  have hX : AEMeasurable (fun ω ↦ |pSpinHamiltonian (g ω) σ|) μ :=
    continuous_abs.measurable.comp_aemeasurable (hasGaussianLaw_pSpinHamiltonian hg σ).aemeasurable
  have hm : NullMeasurableSet {ω | M < hX.mk _ ω} μ :=
    (measurableSet_lt measurable_const hX.measurable_mk).nullMeasurableSet
  refine (hm.congr ?_).compl
  filter_upwards [hX.ae_eq_mk] with ω hω
  simp only [hω]

/-- Uniform high-probability bound: for any $p \in \mathbb{N}$ and $p$-spin Gaussian disorder,
$\lim_{N \to \infty} \mathbb{P}(\forall \sigma,\ |H(\sigma)| \le 2 N) = 1$. -/
theorem tendsto_measureReal_forall_abs_pSpinHamiltonian_le (p : ℕ)
    (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ) (hg : ∀ N, IsStandardNormalDisorder (μ N) (g N)) :
    Tendsto (fun N ↦ (μ N).real
      {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)}) atTop (𝓝 1) := by
  have hcompl_lim : Tendsto (fun N ↦ (μ N).real
      {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)}ᶜ)
      atTop (𝓝 0) := by
    have hbase : 2 / Real.exp 2 < 1 := by
      have hexp : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hpos : 0 < Real.exp 2 := Real.exp_pos 2
      rw [div_lt_one hpos]
      linarith
    have hlim : Tendsto (fun N : ℕ ↦ 2 * (2 / Real.exp 2) ^ N) atTop (𝓝 0) := by
      have hp0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase
      simpa [mul_zero] using hp0.const_mul (2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have := (hg N).isProbabilityMeasure
    have hN_pos : 0 < N := by omega
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hunion : {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)}ᶜ =
        ⋃ σ : Fin N → Bool, {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, not_forall, not_le]
    have hsigma (σ : Fin N → Bool) :
        (μ N).real {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|} ≤
          2 * Real.exp (-2 * (N : ℝ)) := by
      have hsub : {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|} ⊆
          {ω | 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) < pSpinHamiltonian (g N ω) σ} ∪
            {ω | 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) < -pSpinHamiltonian (g N ω) σ} := by
        intro ω hω
        have hmul : 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = 2 * (N : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt hN_real.le]
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmul]
        exact lt_abs.mp hω
      have hpos_m := gaussianQ_eq_measureReal_pSpinHamiltonian_gt hN_pos (hg N) σ
        (2 * Real.sqrt (N : ℝ))
      have hneg_m := gaussianQ_eq_measureReal_neg_pSpinHamiltonian_gt hN_pos (hg N) σ
        (2 * Real.sqrt (N : ℝ))
      have hu_pos : 0 < 2 * Real.sqrt (N : ℝ) := by positivity
      have hq := gaussianQ_le_inv_sqrt_two_pi_mul_exp hu_pos
      have hden_ge : 1 ≤ Real.sqrt (2 * Real.pi) * (2 * Real.sqrt (N : ℝ)) := by
        have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
        have hsN : 1 ≤ Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
        nlinarith
      have hinv_le : (Real.sqrt (2 * Real.pi) * (2 * Real.sqrt (N : ℝ)))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hden_ge
      have hexp_eq : Real.exp (-(2 * Real.sqrt (N : ℝ)) ^ 2 / 2) = Real.exp (-2 * (N : ℝ)) := by
        congr 1
        rw [mul_pow, Real.sq_sqrt hN_real.le]
        ring
      have hq_le : ProbabilityTheory.gaussianQ (2 * Real.sqrt (N : ℝ)) ≤
          Real.exp (-2 * (N : ℝ)) := by
        calc ProbabilityTheory.gaussianQ (2 * Real.sqrt (N : ℝ))
            ≤ (Real.sqrt (2 * Real.pi) * (2 * Real.sqrt (N : ℝ)))⁻¹ *
                Real.exp (-(2 * Real.sqrt (N : ℝ)) ^ 2 / 2) := hq
          _ ≤ 1 * Real.exp (-2 * (N : ℝ)) := by
              rw [hexp_eq]
              exact mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
          _ = Real.exp (-2 * (N : ℝ)) := one_mul _
      calc (μ N).real {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|}
          ≤ (μ N).real ({ω | 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) <
                pSpinHamiltonian (g N ω) σ} ∪
              {ω | 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) <
                -pSpinHamiltonian (g N ω) σ}) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (μ N).real {ω | 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) <
                pSpinHamiltonian (g N ω) σ} +
              (μ N).real {ω | 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) <
                -pSpinHamiltonian (g N ω) σ} := measureReal_union_le _ _
        _ = 2 * ProbabilityTheory.gaussianQ (2 * Real.sqrt (N : ℝ)) := by
            rw [hpos_m, hneg_m]; ring
        _ ≤ 2 * Real.exp (-2 * (N : ℝ)) := by linarith
    have hunion_le : (μ N).real
        (⋃ σ : Fin N → Bool, {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|}) ≤
        ∑ σ : Fin N → Bool, (μ N).real {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|} := by
      calc (μ N).real (⋃ σ : Fin N → Bool, {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|})
          = (∑ _σ : Fin N → Bool, (0 : ℝ)) +
              (μ N).real (⋃ σ ∈ (Finset.univ : Finset (Fin N → Bool)),
                {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|}) := by
            simp
        _ ≤ ∑ σ : Fin N → Bool,
              (μ N).real {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|} := by
            rw [Finset.sum_const_zero, zero_add]
            simpa using measureReal_biUnion_finset_le (Finset.univ : Finset (Fin N → Bool))
              fun σ ↦ {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|}
    have hpow_eq : (2 : ℝ) ^ N * (2 * Real.exp (-2 * (N : ℝ))) = 2 * (2 / Real.exp 2) ^ N := by
      have hexp_pow : Real.exp (-2 * (N : ℝ)) = (Real.exp 2)⁻¹ ^ N := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp_pow, div_eq_mul_inv, mul_pow]
      ring
    calc (μ N).real {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)}ᶜ
        = (μ N).real (⋃ σ : Fin N → Bool, {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|}) := by
          rw [hunion]
      _ ≤ ∑ σ : Fin N → Bool, (μ N).real {ω | 2 * (N : ℝ) < |pSpinHamiltonian (g N ω) σ|} :=
          hunion_le
      _ ≤ ∑ _σ : Fin N → Bool, (2 * Real.exp (-2 * (N : ℝ))) :=
          Finset.sum_le_sum fun σ _ ↦ hsigma σ
      _ = (2 : ℝ) ^ N * (2 * Real.exp (-2 * (N : ℝ))) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * (2 / Real.exp 2) ^ N := hpow_eq
  have hres := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_lim
  rw [sub_zero] at hres
  refine hres.congr fun N ↦ ?_
  have := (hg N).isProbabilityMeasure
  have hnull := (nullMeasurableSet_forall_abs_pSpinHamiltonian_le (hg N) (2 * (N : ℝ))).compl
  have heq : {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)}ᶜᶜ =
      {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)} := compl_compl _
  rw [← heq, probReal_compl_eq_one_sub₀ hnull, compl_compl]

end DirichletAndHamiltonianBound

/-! ### 5. Counterexample to $p$-uniform exponent in `thm:main` (`main.tex:192–194`) -/

section UniformRateCounterexample

private lemma log_div_self_le_two_div_sqrt {p : ℕ} (hp : 1 ≤ p) :
    Real.log (p : ℝ) / (p : ℝ) ≤ 2 / Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hlog_sqrt : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) :=
    (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  have hlog_p : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
    calc Real.log (p : ℝ) = Real.log (Real.sqrt (p : ℝ) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt (p : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (p : ℝ) := by linarith
  calc Real.log (p : ℝ) / (p : ℝ)
      ≤ (2 * Real.sqrt (p : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right hlog_p hp_pos.le
    _ = 2 / Real.sqrt (p : ℝ) := by
        conv_lhs => rhs; rw [← Real.mul_self_sqrt hp_pos.le]
        field_simp [hs_pos.ne']

private lemma tendsto_poly_exp_neg_zero {a b c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ (a + b * (N : ℝ)) * (N : ℝ) * Real.exp (-((N : ℝ) * c))) atTop (𝓝 0) := by
  have hpow2 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hlim : Tendsto (fun N : ℕ ↦ (|a| + |b| + 1) * (c ^ 2)⁻¹ *
      ((c * (N : ℝ)) ^ 2 * Real.exp (-(c * N)))) atTop (𝓝 0) := by
    have hcomp := (hpow2.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul
      ((|a| + |b| + 1) * (c ^ 2)⁻¹)
    simpa [mul_zero] using hcomp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  have hpoly : |(a + b * (N : ℝ)) * (N : ℝ)| ≤ (|a| + |b| + 1) * (N : ℝ) ^ 2 := by
    have h1 : |a + b * (N : ℝ)| ≤ |a| + |b| * (N : ℝ) := by
      calc |a + b * (N : ℝ)| ≤ |a| + |b * (N : ℝ)| := abs_add_le _ _
        _ = |a| + |b| * (N : ℝ) := by rw [abs_mul, hNabs]
    have h2 : |a| + |b| * (N : ℝ) ≤ (|a| + |b| + 1) * (N : ℝ) := by
      nlinarith [abs_nonneg a, abs_nonneg b]
    calc |(a + b * (N : ℝ)) * (N : ℝ)|
        = |a + b * (N : ℝ)| * (N : ℝ) := by rw [abs_mul, hNabs]
      _ ≤ (|a| + |b| * (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
      _ ≤ ((|a| + |b| + 1) * (N : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg N)
      _ = (|a| + |b| + 1) * (N : ℝ) ^ 2 := by ring
  have hcoeff :
      (|a| + |b| + 1) * (c ^ 2)⁻¹ * (c * (N : ℝ)) ^ 2 = (|a| + |b| + 1) * (N : ℝ) ^ 2 := by
    have hc0 : c ≠ 0 := hc.ne'
    field_simp [hc0]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    ← mul_assoc _ ((c * N) ^ 2), hcoeff, show -((N : ℝ) * c) = -(c * (N : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

/-- Counterexample refuting the quantifier order in `main.tex` (`\label{thm:main}`, lines 192–194):
no constant $c > 0$ independent of $p$ can serve as a uniform exponential mixing-time lower-bound
rate for `standardGlauberMatrix` for all $p \ge p_0$ and all $\beta > C \frac{\ln p}{p}$. -/
theorem not_thm_main_uniform_c :
    ¬ (∃ c > 0, ∃ C > 0, ∃ p₀ : ℕ,
      ∀ p ≥ p₀, ∀ β > C * (Real.log (p : ℝ) / (p : ℝ)),
        Tendsto (fun N ↦ (canonicalDisorderMeasure N p).real {ω |
          Real.exp ((N : ℝ) * c) ≤
            ((standardGlauberMatrix (pSpinHamiltonian ω) β).mixingTime
              (gibbsDist (pSpinHamiltonian ω) β) (1 / 4) : ℝ)})
          atTop (𝓝 1)) := by
  rintro ⟨c, hc_pos, C, hC_pos, p₀, hmain⟩
  have hlim_p : Tendsto (fun p : ℕ ↦ 4 * ((C + 1) * (2 / Real.sqrt (p : ℝ)))) atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun p : ℕ ↦ Real.sqrt (p : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun p : ℕ ↦ (Real.sqrt (p : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_atTop
    simpa [div_eq_mul_inv, mul_zero] using ((hinv.const_mul 2).const_mul (C + 1)).const_mul 4
  have hev_p : ∀ᶠ p : ℕ in atTop, 4 * ((C + 1) * (2 / Real.sqrt (p : ℝ))) < c / 2 :=
    hlim_p.eventually (gt_mem_nhds (by positivity : 0 < c / 2))
  obtain ⟨p, hp⟩ := eventually_atTop.mp (hev_p.and (eventually_ge_atTop (max p₀ 2)))
  obtain ⟨hp_lt, hp_ge⟩ := hp p le_rfl
  have hp_ge_p0 : p₀ ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp2 : 2 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hp1 : 1 ≤ p := by omega
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
  let β : ℝ := (C + 1) * (Real.log (p : ℝ) / (p : ℝ))
  have hβ_gt : C * (Real.log (p : ℝ) / (p : ℝ)) < β := by
    have hfrac : 0 < Real.log (p : ℝ) / (p : ℝ) := div_pos hlog_pos hp_pos
    dsimp only [β]
    nlinarith
  have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hβ_gt
  have h4β_lt : 4 * β < c / 2 := by
    have hle := log_div_self_le_two_div_sqrt hp1
    have hle' : 4 * ((C + 1) * (Real.log (p : ℝ) / (p : ℝ))) ≤
        4 * ((C + 1) * (2 / Real.sqrt (p : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num)
    exact lt_of_le_of_lt hle' hp_lt
  have hE_lim := hmain p hp_ge_p0 β hβ_gt
  have hF_lim := tendsto_measureReal_forall_abs_pSpinHamiltonian_le p
    (fun N ↦ (Fin p → Fin N) → ℝ) (fun N ↦ canonicalDisorderMeasure N p)
    (fun _ ↦ id) (fun N ↦ isStandardNormalDisorder_canonicalDisorderMeasure N p)
  have hpoly_lim : Tendsto (fun N : ℕ ↦
      (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * (N : ℝ) *
        Real.exp (-((N : ℝ) * (c / 2)))) atTop (𝓝 0) :=
    tendsto_poly_exp_neg_zero (by positivity : 0 < c / 2)
  have hev_poly : ∀ᶠ N : ℕ in atTop,
      (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * (N : ℝ) *
        Real.exp (-((N : ℝ) * (c / 2))) < 1 :=
    hpoly_lim.eventually (gt_mem_nhds zero_lt_one)
  have hE_ge_half : ∀ᶠ N : ℕ in atTop,
      (3 / 4 : ℝ) < (canonicalDisorderMeasure N p).real {ω |
        Real.exp ((N : ℝ) * c) ≤
          ((standardGlauberMatrix (pSpinHamiltonian ω) β).mixingTime
            (gibbsDist (pSpinHamiltonian ω) β) (1 / 4) : ℝ)} :=
    hE_lim.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  have hF_ge_half : ∀ᶠ N : ℕ in atTop,
      (3 / 4 : ℝ) < (canonicalDisorderMeasure N p).real
        {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian ω σ| ≤ 2 * (N : ℝ)} :=
    hF_lim.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  obtain ⟨N, hN_poly, hN_E, hN_F, hN1⟩ :=
    (hev_poly.and (hE_ge_half.and (hF_ge_half.and (eventually_ge_atTop 1)))).exists
  have := (isStandardNormalDisorder_canonicalDisorderMeasure N p).isProbabilityMeasure
  have hN_pos : 0 < N := by omega
  have hsub : {ω : (Fin p → Fin N) → ℝ | Real.exp ((N : ℝ) * c) ≤
        ((standardGlauberMatrix (pSpinHamiltonian ω) β).mixingTime
          (gibbsDist (pSpinHamiltonian ω) β) (1 / 4) : ℝ)} ⊆
      {ω : (Fin p → Fin N) → ℝ |
        ∀ σ : Fin N → Bool, |pSpinHamiltonian ω σ| ≤ 2 * (N : ℝ)}ᶜ := by
    intro ω hω hF
    rw [Set.mem_ofPred_eq] at hω hF
    have hup := mixingTime_standardGlauberMatrix_le_of_abs_le hN_pos hβ_pos.le hF
    have hexp4β : Real.exp (2 * β * (2 * (N : ℝ))) ≤ Real.exp ((N : ℝ) * (c / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have hlog4_nn : 0 ≤ Real.log 4 + (4 * β + Real.log 2) * (N : ℝ) := by
      have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      positivity
    have hsplit : Real.exp ((N : ℝ) * c) =
        Real.exp ((N : ℝ) * (c / 2)) * Real.exp ((N : ℝ) * (c / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hlt_exp :
        (Real.log 4 + 2 * β * (2 * (N : ℝ)) + (N : ℝ) * Real.log 2) * (N : ℝ) *
            Real.exp (2 * β * (2 * (N : ℝ))) <
          Real.exp ((N : ℝ) * c) := by
      calc (Real.log 4 + 2 * β * (2 * (N : ℝ)) + (N : ℝ) * Real.log 2) * (N : ℝ) *
              Real.exp (2 * β * (2 * (N : ℝ)))
          ≤ (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * (N : ℝ) *
              Real.exp ((N : ℝ) * (c / 2)) := by
            rw [show Real.log 4 + 2 * β * (2 * (N : ℝ)) + (N : ℝ) * Real.log 2 =
              Real.log 4 + (4 * β + Real.log 2) * (N : ℝ) by ring]
            exact mul_le_mul_of_nonneg_left hexp4β (mul_nonneg hlog4_nn (Nat.cast_nonneg N))
        _ = ((Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * (N : ℝ) *
              Real.exp (-((N : ℝ) * (c / 2)))) * Real.exp ((N : ℝ) * c) := by
            rw [hsplit, Real.exp_neg]
            have hne : Real.exp ((N : ℝ) * (c / 2)) ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hne]
        _ < 1 * Real.exp ((N : ℝ) * c) :=
            mul_lt_mul_of_pos_right hN_poly (Real.exp_pos _)
        _ = Real.exp ((N : ℝ) * c) := one_mul _
    linarith
  have hmono := measureReal_mono (μ := canonicalDisorderMeasure N p) hsub (measure_ne_top _ _)
  have hF_null : NullMeasurableSet
      {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian ω σ| ≤ 2 * (N : ℝ)}
      (canonicalDisorderMeasure N p) :=
    nullMeasurableSet_forall_abs_pSpinHamiltonian_le
      (isStandardNormalDisorder_canonicalDisorderMeasure N p) (2 * (N : ℝ))
  have hcompl_eq : (canonicalDisorderMeasure N p).real
      {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian ω σ| ≤ 2 * (N : ℝ)}ᶜ =
      1 - (canonicalDisorderMeasure N p).real
        {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian ω σ| ≤ 2 * (N : ℝ)} :=
    probReal_compl_eq_one_sub₀ hF_null
  linarith

end UniformRateCounterexample

/-! ### 6. Sign of $\ln \min \pi$ and exponential spectral-gap upper bound (`main.tex:204`) -/

section SpectralGapUpperBound

/-- Upper bound on $\ln \min_\sigma \pi(\sigma)$ for any strictly positive probability distribution
on $\{0, 1\}^N$: $\ln \min_\sigma \pi(\sigma) \le -N \ln 2$. -/
theorem log_inf'_probDist_le {N : ℕ} {π : (Fin N → Bool) → ℝ}
    (hπ : IsProbDist π) (hpos : ∀ σ, 0 < π σ) :
    Real.log (Finset.univ.inf' Finset.univ_nonempty π) ≤ -((N : ℝ) * Real.log 2) := by
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty π :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ hpos σ
  have hsum : (2 : ℝ) ^ N * Finset.univ.inf' Finset.univ_nonempty π ≤ 1 := by
    calc (2 : ℝ) ^ N * Finset.univ.inf' Finset.univ_nonempty π
        = ∑ _σ : Fin N → Bool, Finset.univ.inf' Finset.univ_nonempty π := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ σ : Fin N → Bool, π σ :=
          Finset.sum_le_sum fun σ _ ↦ Finset.inf'_le π (Finset.mem_univ σ)
      _ = 1 := hπ.sum_eq_one
  have hmin_le : Finset.univ.inf' Finset.univ_nonempty π ≤ ((2 : ℝ) ^ N)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  have hlog := Real.log_le_log hmin_pos hmin_le
  rwa [Real.log_inv, Real.log_pow] at hlog

/-- Refutation of the literal sign printed in `main.tex:204`: for every $N \ge 1$ and $C \ge 0$,
$\ln \min_\sigma \pi(\sigma) \ge C N$ fails for every Gibbs distribution on $\{0, 1\}^N$. -/
theorem not_log_inf'_gibbsDist_ge_of_nonneg {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C)
    (H : (Fin N → Bool) → ℝ) (β : ℝ) :
    ¬ ((N : ℝ) * C ≤ Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β))) := by
  have hle := log_inf'_probDist_le (isProbDist_gibbsDist H β) (gibbsDist_pos H β)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro hge
  linarith [mul_pos hNpos hlog2, mul_nonneg hNpos.le hC]

/-- Repaired high-probability exponential spectral-gap upper bound (`main.tex:204`): there exist
$C > 0$ and $p_0 \ge 1$ such that for all $p \ge p_0$, there exists $c > 0$ such that for all
$\beta > C \frac{\ln p}{p}$, $\lim_{N \to \infty} \mathbb{P}(1 - \lambda_2 \le e^{-N c}) = 1$. -/
theorem tendsto_measureReal_one_sub_secondEigenvalue_le_exp :
    ∃ C > 0, ∃ p₀ : ℕ, 1 ≤ p₀ ∧
      ∀ p ≥ p₀, ∃ c > 0, ∀ β > C * (Real.log (p : ℝ) / (p : ℝ)),
        ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
          (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ),
          (∀ N, IsStandardNormalDisorder (μ N) (g N)) →
          Tendsto (fun N ↦ (μ N).real {ω |
            1 - (standardGlauberMatrix (pSpinHamiltonian (g N ω)) β).secondEigenvalue ≤
              Real.exp (-((N : ℝ) * c))})
            atTop (𝓝 1) := by
  obtain ⟨C, hC_pos, p₀, hp₀, hmain⟩ := exists_mixingTime_standardGlauberMatrix_ge_exp_of_gt
  refine ⟨C, hC_pos, p₀, hp₀, fun p hp ↦ ?_⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hmain p hp
  refine ⟨c₀ / 2, half_pos hc₀_pos, fun β hβ Ω _ μ g hg ↦ ?_⟩
  have hβ_pos : 0 < β := by
    have hp1 : 1 ≤ p := le_trans hp₀ hp
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
    have hdiv_nn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) := div_nonneg hlog_nn (Nat.cast_nonneg p)
    exact lt_of_le_of_lt (mul_nonneg hC_pos.le hdiv_nn) hβ
  have hE_lim := hc₀ β hβ Ω μ g hg
  have hF_lim := tendsto_measureReal_forall_abs_pSpinHamiltonian_le p Ω μ g hg
  have hF_compl_lim : Tendsto (fun N ↦ (μ N).real
      {ω | ∀ σ : Fin N → Bool, |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)}ᶜ)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hF_lim
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    have := (hg N).isProbabilityMeasure
    exact (probReal_compl_eq_one_sub₀
      (nullMeasurableSet_forall_abs_pSpinHamiltonian_le (hg N) (2 * (N : ℝ)))).symm
  have hpoly_lim : Tendsto (fun N : ℕ ↦
      (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * (N : ℝ) *
        Real.exp (-((N : ℝ) * (c₀ / 2)))) atTop (𝓝 0) :=
    tendsto_poly_exp_neg_zero (half_pos hc₀_pos)
  have hev_poly : ∀ᶠ N : ℕ in atTop,
      (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * (N : ℝ) *
        Real.exp (-((N : ℝ) * (c₀ / 2))) ≤ 1 :=
    hpoly_lim.eventually ((gt_mem_nhds zero_lt_one).mono fun _ h ↦ h.le)
  have hlow_lim : Tendsto (fun N ↦
      (μ N).real {ω | Real.exp ((N : ℝ) * c₀) ≤
        ((standardGlauberMatrix (pSpinHamiltonian (g N ω)) β).mixingTime
          (gibbsDist (pSpinHamiltonian (g N ω)) β) (1 / 4) : ℝ)} -
      (μ N).real {ω | ∀ σ : Fin N → Bool,
        |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)}ᶜ) atTop (𝓝 1) := by
    simpa using hE_lim.sub hF_compl_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_poly] with N hN1 hpoly
    have := (hg N).isProbabilityMeasure
    have hN_pos : 0 < N := by omega
    let E : Set (Ω N) := {ω | Real.exp ((N : ℝ) * c₀) ≤
      ((standardGlauberMatrix (pSpinHamiltonian (g N ω)) β).mixingTime
        (gibbsDist (pSpinHamiltonian (g N ω)) β) (1 / 4) : ℝ)}
    let F : Set (Ω N) := {ω | ∀ σ : Fin N → Bool,
      |pSpinHamiltonian (g N ω) σ| ≤ 2 * (N : ℝ)}
    let G : Set (Ω N) := {ω |
      1 - (standardGlauberMatrix (pSpinHamiltonian (g N ω)) β).secondEigenvalue ≤
        Real.exp (-((N : ℝ) * (c₀ / 2)))}
    have hinter : E ∩ F ⊆ G := by
      rintro ω ⟨hωE, hωF⟩
      rw [Set.mem_ofPred_eq] at hωE hωF ⊢
      let H := pSpinHamiltonian (g N ω)
      let P := standardGlauberMatrix H β
      have hmix := mixingTime_standardGlauberMatrix_quarter_le H β
      have hlog := log_inf'_gibbsDist_ge H hβ_pos.le hωF
      have hgap_pos : 0 < 1 - P.secondEigenvalue :=
        sub_pos.mpr (Matrix.secondEigenvalue_lt_one_of_isPrimitive
          (isStochasticMatrix_standardGlauberMatrix H β) (isPrimitive_standardGlauberMatrix H β))
      have hnum_le : Real.log 4 - Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β)) ≤
          Real.log 4 + (4 * β + Real.log 2) * (N : ℝ) := by
        linarith
      have hdiv_le : Real.exp ((N : ℝ) * c₀) ≤
          (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) / (1 - P.secondEigenvalue) := by
        calc Real.exp ((N : ℝ) * c₀) ≤ (P.mixingTime (gibbsDist H β) (1 / 4) : ℝ) := hωE
          _ ≤ (Real.log 4 - Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β))) /
                (1 - P.secondEigenvalue) := hmix
          _ ≤ (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) / (1 - P.secondEigenvalue) :=
              div_le_div_of_nonneg_right hnum_le hgap_pos.le
      have hgap_le : 1 - P.secondEigenvalue ≤
          (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * Real.exp (-((N : ℝ) * c₀)) := by
        have h1 := (le_div_iff₀ hgap_pos).mp hdiv_le
        have h2 := (le_div_iff₀ (Real.exp_pos ((N : ℝ) * c₀))).mpr
          (mul_comm (Real.exp ((N : ℝ) * c₀)) (1 - P.secondEigenvalue) ▸ h1)
        rwa [div_eq_mul_inv, ← Real.exp_neg] at h2
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hsplit : Real.exp (-((N : ℝ) * c₀)) =
          Real.exp (-((N : ℝ) * (c₀ / 2))) * Real.exp (-((N : ℝ) * (c₀ / 2))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hlog4_nn : 0 ≤ Real.log 4 + (4 * β + Real.log 2) * (N : ℝ) := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
        positivity
      calc 1 - P.secondEigenvalue
          ≤ ((Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * (N : ℝ) *
              Real.exp (-((N : ℝ) * (c₀ / 2)))) * Real.exp (-((N : ℝ) * (c₀ / 2))) := by
            refine hgap_le.trans ?_
            rw [hsplit]
            have : Real.log 4 + (4 * β + Real.log 2) * (N : ℝ) ≤
                (Real.log 4 + (4 * β + Real.log 2) * (N : ℝ)) * (N : ℝ) :=
              le_mul_of_one_le_right hlog4_nn hN1_real
            nlinarith [Real.exp_pos (-((N : ℝ) * (c₀ / 2)))]
        _ ≤ 1 * Real.exp (-((N : ℝ) * (c₀ / 2))) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
        _ = Real.exp (-((N : ℝ) * (c₀ / 2))) := one_mul _
    have hsub : E ⊆ G ∪ Fᶜ := fun ω hωE ↦ by
      by_cases hωF : ω ∈ F
      · exact Or.inl (hinter ⟨hωE, hωF⟩)
      · exact Or.inr hωF
    have hmono := (measureReal_mono (μ := μ N) hsub (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := μ N) G Fᶜ)
    change (μ N).real E - (μ N).real Fᶜ ≤ (μ N).real G
    linarith
  · exact Eventually.of_forall fun N ↦ by
      have := (hg N).isProbabilityMeasure
      exact measureReal_le_one

end SpectralGapUpperBound

end Papers.arxiv_2605_14681
