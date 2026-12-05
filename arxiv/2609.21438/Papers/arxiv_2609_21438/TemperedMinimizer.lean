module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21438.WeightedSobolev

import all Papers.arxiv_2609_21438.WeightedSobolev
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Squarefree

/-!
# Tempered Energy Functional and Existence of Minimizing States (Theorem 2)

Formalization of Sections 5.3 and 5.4 of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum
Markov Processes* (`arXiv:2609.21438v1`): the tempered energy functional
$\mathcal{E}_\sigma[\psi]$, a priori bounds, strict negativity of the infimum
$\mathcal{E}_{\sigma,0} < 0$, weak sequential
compactness of the closed unit ball in `FockSpace`, continuity of $\mathcal{E}_\sigma$ under weak
convergence, and **Theorem 2**: existence of a unit-norm minimizer in
$\mathbb{H}_{\mathrm{SP}}^{\odot N}$.
-/

public section

namespace Papers.arxiv_2609_21438

open Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real Topology

private lemma boseHubbardDiagCoeff_eq (U μ : ℝ) (n : ℕ+) :
    boseHubbardDiagCoeff U μ n =
      (U / 2) * (factorSqSum n : ℝ) - (U / 2 + μ) * (omegaTotal n : ℝ) := by
  rw [boseHubbardDiagCoeff_eq_sum_primes, factorSqSum_eq_sum_primeFactors,
    omegaTotal_eq_sum_factorization, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

private lemma memℓp_of_summable_norm_sq {x : ℕ+ → ℂ} (hx : Summable fun n : ℕ+ ↦ ‖x n‖ ^ 2) :
    Memℓp x 2 := by
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]; simpa using hx

private lemma summable_fockToWeightedNeg_norm_sq {σ : ℝ} (hσ : 0 ≤ σ) (ψ : FockSpace) :
    Summable fun n : ℕ+ ↦ ‖ψ n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
  (weightedSpace_summable_norm_sq (-σ) (fockToWeightedNeg hσ ψ)).congr fun n ↦ by
    rw [fockToWeightedNeg_apply]; ring_nf

private lemma tendsto_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : E)))
  | insert x t hx ih =>
    have hadd := (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hx] using hadd

/-! ### Section 1: Tempered Bose--Hubbard Expectation and Tempered Energy Functional -/

/-- Tempered diagonal Bose--Hubbard expectation
$\langle \psi | \mathcal{H}_0 | \psi \rangle_{-\sigma}$ on $\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
noncomputable def temperedBoseHubbard (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ)
    (ψ : particleSubspace N) : ℝ :=
  (⟪fockToWeightedNeg hσ ψ.1, fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re

/-- Tempered energy functional $\mathcal{E}_\sigma[\psi] =
\langle \psi | \mathcal{H}_0 | \psi \rangle_{-\sigma} - \frac{t}{4}\|\psi \odot \psi\|_{-\sigma}^2$
on $\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
noncomputable def temperedEnergy (U μ t σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ)
    (ψ : particleSubspace N) : ℝ :=
  temperedBoseHubbard U μ σ hσ N ψ - (t / 4) * ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2

theorem temperedBoseHubbard_def (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ) (ψ : particleSubspace N) :
    temperedBoseHubbard U μ σ hσ N ψ =
      (⟪fockToWeightedNeg hσ ψ.1,
        fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re := by rfl

theorem temperedEnergy_def (U μ t σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ) (ψ : particleSubspace N) :
    temperedEnergy U μ t σ hσ N ψ =
      temperedBoseHubbard U μ σ hσ N ψ - (t / 4) * ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2 := by rfl

theorem temperedSymMul_eq {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    temperedSymMul hσ hψ hφ = fockToWeightedNeg hσ (symMulFock hψ hφ) := by rfl

@[simp]
theorem temperedSymMul_apply {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) (m : ℕ+) :
    (temperedSymMul hσ hψ hφ m).val = dirichletProd ψ φ m := by
  rw [temperedSymMul_eq, fockToWeightedNeg_apply, symMulFock_apply]

private lemma inner_weightedNeg_boseHubbard_term (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ)
    (ψ : particleSubspace N) (n : ℕ+) :
    ⟪fockToWeightedNeg hσ ψ.1 n,
      fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1 n⟫_ℂ =
      (((boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) : ℝ) : ℂ) := by
  change star (fockToWeightedNeg hσ ψ.1 n).val *
      (fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1 n).val *
      (((n : ℝ) ^ (2 * -σ) : ℝ) : ℂ) = _
  rw [fockToWeightedNeg_apply, fockToWeightedNeg_apply, boseHubbardOnParticle_apply,
    show 2 * -σ = -2 * σ by ring]
  calc star (ψ.1 n) * ((boseHubbardDiagCoeff U μ n : ℂ) * ψ.1 n) *
          (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ)
      = (boseHubbardDiagCoeff U μ n : ℂ) * (star (ψ.1 n) * ψ.1 n) *
          (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := by ring
    _ = (((boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_mul, Complex.ofReal_mul]

/-- The tempered Bose--Hubbard inner product $\langle \psi | \mathcal{H}_0 | \psi \rangle_{-\sigma}$
is real, equal to `(temperedBoseHubbard U μ σ hσ N ψ : ℂ)`. -/
theorem inner_fockToWeightedNeg_boseHubbard (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ)
    (ψ : particleSubspace N) :
    ⟪fockToWeightedNeg hσ ψ.1, fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ =
      (temperedBoseHubbard U μ σ hσ N ψ : ℂ) := by
  have hsum : HasSum
      (fun n : ℕ+ ↦ (((boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) : ℝ) : ℂ))
      ⟪fockToWeightedNeg hσ ψ.1, fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ :=
    (lp.hasSum_inner (fockToWeightedNeg hσ ψ.1)
      (fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1)).congr_fun
      fun n ↦ (inner_weightedNeg_boseHubbard_term U μ σ hσ N ψ n).symm
  have hre' : HasSum (fun n : ℕ+ ↦ boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ))
      (temperedBoseHubbard U μ σ hσ N ψ) :=
    (hsum.mapL Complex.reCLM).congr_fun fun n ↦ by rw [Complex.reCLM_apply, Complex.ofReal_re]
  exact hsum.unique (hre'.mapL Complex.ofRealCLM)

private lemma hasSum_temperedBoseHubbard (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ)
    (ψ : particleSubspace N) :
    HasSum (fun n : ℕ+ ↦ boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ))
      (temperedBoseHubbard U μ σ hσ N ψ) := by
  have hsum : HasSum
      (fun n : ℕ+ ↦ (((boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) : ℝ) : ℂ))
      ⟪fockToWeightedNeg hσ ψ.1, fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ :=
    (lp.hasSum_inner (fockToWeightedNeg hσ ψ.1)
      (fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1)).congr_fun
      fun n ↦ (inner_weightedNeg_boseHubbard_term U μ σ hσ N ψ n).symm
  exact (hsum.mapL Complex.reCLM).congr_fun fun n ↦ by rw [Complex.reCLM_apply, Complex.ofReal_re]

/-- Series expansion of $\langle \psi | \mathcal{H}_0 | \psi \rangle_{-\sigma}$. -/
theorem temperedBoseHubbard_eq_tsum (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ) (ψ : particleSubspace N) :
    temperedBoseHubbard U μ σ hσ N ψ =
      ∑' n : ℕ+, boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
  (hasSum_temperedBoseHubbard U μ σ hσ N ψ).tsum_eq.symm

/-- Summability of the weighted $Q(n)$ series on $\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
theorem summable_factorSqSum_weighted {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} (ψ : particleSubspace N) :
    Summable fun n : ℕ+ ↦ (factorSqSum n : ℝ) * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_fockToWeightedNeg_norm_sq hσ ψ.1).mul_left ((N : ℝ) ^ 2))
  by_cases hn : omegaTotal n = N
  · have hq : (factorSqSum n : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast hn ▸ factorSqSum_le_sq_omegaTotal n
    calc (factorSqSum n : ℝ) * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
        = (factorSqSum n : ℝ) * (‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) := by ring
      _ ≤ (N : ℝ) ^ 2 * (‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
  · simp [(mem_particleSubspace_iff N ψ.1).mp ψ.2 n hn]

/-- Decomposition of $\langle \psi | \mathcal{H}_0 | \psi \rangle_{-\sigma}$ into negative and
positive parts. -/
theorem temperedBoseHubbard_eq_decomp (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ) (ψ : particleSubspace N) :
    temperedBoseHubbard U μ σ hσ N ψ =
      -(N : ℝ) * (U / 2 + μ) * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 +
        (U / 2) * ∑' n : ℕ+, (factorSqSum n : ℝ) * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  rw [temperedBoseHubbard_eq_tsum, norm_fockToWeightedNeg_sq, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((summable_fockToWeightedNeg_norm_sq hσ ψ.1).mul_left _)
      ((summable_factorSqSum_weighted hσ ψ).mul_left _)]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : omegaTotal n = N
  · rw [boseHubbardDiagCoeff_eq, hn]; ring
  · simp [(mem_particleSubspace_iff N ψ.1).mp ψ.2 n hn]

theorem temperedSymMul_comm {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    temperedSymMul hσ hψ hφ = temperedSymMul hσ hφ hψ := by
  rw [temperedSymMul_eq, temperedSymMul_eq, symMulFock_comm]

theorem temperedSymMul_add_left {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ₁ ψ₂ φ : FockSpace}
    (hψ₁ : ψ₁ ∈ particleSubspace N) (hψ₂ : ψ₂ ∈ particleSubspace N)
    (hφ : φ ∈ particleSubspace N) :
    temperedSymMul hσ ((particleSubspace N).add_mem hψ₁ hψ₂) hφ =
      temperedSymMul hσ hψ₁ hφ + temperedSymMul hσ hψ₂ hφ := by
  rw [temperedSymMul_eq, temperedSymMul_eq, temperedSymMul_eq, symMulFock_add_left, map_add]

theorem temperedSymMul_add_right {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ φ₁ φ₂ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ₁ : φ₁ ∈ particleSubspace N)
    (hφ₂ : φ₂ ∈ particleSubspace N) :
    temperedSymMul hσ hψ ((particleSubspace N).add_mem hφ₁ hφ₂) =
      temperedSymMul hσ hψ hφ₁ + temperedSymMul hσ hψ hφ₂ := by
  rw [temperedSymMul_comm hσ hψ ((particleSubspace N).add_mem hφ₁ hφ₂),
    temperedSymMul_add_left hσ hφ₁ hφ₂ hψ, temperedSymMul_comm hσ hφ₁ hψ,
    temperedSymMul_comm hσ hφ₂ hψ]

theorem temperedSymMul_smul_left {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} (c : ℂ) {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    temperedSymMul hσ ((particleSubspace N).smul_mem c hψ) hφ =
      c • temperedSymMul hσ hψ hφ := by
  ext m
  have hval : ((c • temperedSymMul hσ hψ hφ) m).val = c * (temperedSymMul hσ hψ hφ m).val := rfl
  rw [temperedSymMul_apply, hval, temperedSymMul_apply, dirichletProd_eq_tsum_fiber,
    dirichletProd_eq_tsum_fiber, ← tsum_mul_left]
  exact tsum_congr fun p ↦ by
    change (c * ψ p.1.1) * φ p.1.2 = c * (ψ p.1.1 * φ p.1.2)
    ring

theorem temperedSymMul_smul_right {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} (c : ℂ) {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    temperedSymMul hσ hψ ((particleSubspace N).smul_mem c hφ) =
      c • temperedSymMul hσ hψ hφ := by
  rw [temperedSymMul_comm, temperedSymMul_smul_left, temperedSymMul_comm]

theorem temperedBoseHubbard_smul (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ) (c : ℂ)
    (ψ : particleSubspace N) :
    temperedBoseHubbard U μ σ hσ N (c • ψ) = ‖c‖ ^ 2 * temperedBoseHubbard U μ σ hσ N ψ := by
  rw [temperedBoseHubbard_eq_tsum, temperedBoseHubbard_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  change boseHubbardDiagCoeff U μ n * ‖c * ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) = _
  rw [norm_mul, mul_pow]; ring

theorem temperedEnergy_smul (U μ t σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ) (c : ℂ) (ψ : particleSubspace N) :
    temperedEnergy U μ t σ hσ N (c • ψ) =
      ‖c‖ ^ 2 * temperedBoseHubbard U μ σ hσ N ψ -
        (t / 4) * ‖c‖ ^ 4 * ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2 := by
  rw [temperedEnergy, temperedBoseHubbard_smul]
  have hprod : temperedSymMul hσ (c • ψ).2 (c • ψ).2 =
      (c * c) • temperedSymMul hσ ψ.2 ψ.2 := by
    rw [show (c • ψ).2 = (particleSubspace N).smul_mem c ψ.2 from rfl,
      temperedSymMul_smul_left, temperedSymMul_smul_right, smul_smul]
  rw [hprod, norm_smul, norm_mul, mul_pow, mul_pow]; ring

@[simp]
theorem temperedEnergy_zero (U μ t σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ) :
    temperedEnergy U μ t σ hσ N 0 = 0 := by
  have h := temperedEnergy_smul U μ t σ hσ N 0 0
  simpa using h

/-- Uniform tempered product bound: for $\|\psi\| = 1$ in
$\mathbb{H}_{\mathrm{SP}}^{\odot N}$ and $\sigma \ge 0$,
$\|\psi \odot \psi\|_{-\sigma}^2 \le \binom{2N}{N}$. -/
theorem norm_temperedSymMul_sq_le_choose {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ}
    (ψ : particleSubspace N) (hnorm : ‖ψ.1‖ = 1) :
    ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2 ≤ (Nat.choose (2 * N) N : ℝ) := by
  have h1 := norm_temperedSymMul_sq_le hσ ψ.2 ψ.2
  have hle : ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 ≤ 1 := by
    have h0 := norm_fockToWeightedNeg_le hσ ψ.1
    rw [hnorm] at h0
    nlinarith [norm_nonneg (fockToWeightedNeg hσ ψ.1)]
  have hsq : ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ‖fockToWeightedNeg hσ ψ.1‖]
  calc ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2
      ≤ (Nat.choose (2 * N) N : ℝ) *
          (‖fockToWeightedNeg hσ ψ.1‖ ^ 2 * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2) := by linarith
    _ ≤ (Nat.choose (2 * N) N : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = (Nat.choose (2 * N) N : ℝ) := mul_one _

/-- **A priori bounds on the tempered energy functional**: for $U \ge 0$,
$\mu \ge 0$, $t > 0$, $\sigma \ge 0$, and $\|\psi\| = 1$ in $\mathbb{H}_{\mathrm{SP}}^{\odot N}$,
$-N(U/2 + \mu) - \frac{t}{4}\binom{2N}{N} \le \mathcal{E}_\sigma[\psi] \le N^2 U / 2$. -/
theorem temperedEnergy_bounds {U μ t σ : ℝ} (hU : 0 ≤ U) (hμ : 0 ≤ μ) (ht : 0 < t)
    (hσ : 0 ≤ σ) {N : ℕ} (ψ : particleSubspace N) (hnorm : ‖ψ.1‖ = 1) :
    -(N : ℝ) * (U / 2 + μ) - (t / 4) * (Nat.choose (2 * N) N : ℝ) ≤
      temperedEnergy U μ t σ hσ N ψ ∧
    temperedEnergy U μ t σ hσ N ψ ≤ (N : ℝ) ^ 2 * U / 2 := by
  have hnorm_neg : ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 ≤ 1 := by
    have h0 := norm_fockToWeightedNeg_le hσ ψ.1
    rw [hnorm] at h0
    nlinarith [norm_nonneg (fockToWeightedNeg hσ ψ.1)]
  have hQ_nonneg : 0 ≤ ∑' n : ℕ+, (factorSqSum n : ℝ) * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
    tsum_nonneg fun _ ↦ by positivity
  have hQ_le : (∑' n : ℕ+, (factorSqSum n : ℝ) * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) ≤
      (N : ℝ) ^ 2 * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 := by
    rw [norm_fockToWeightedNeg_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_factorSqSum_weighted hσ ψ)
      ((summable_fockToWeightedNeg_norm_sq hσ ψ.1).mul_left _)
    by_cases hn : omegaTotal n = N
    · have hq : (factorSqSum n : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast hn ▸ factorSqSum_le_sq_omegaTotal n
      calc (factorSqSum n : ℝ) * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
          = (factorSqSum n : ℝ) * (‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) := by ring
        _ ≤ (N : ℝ) ^ 2 * (‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
    · simp [(mem_particleSubspace_iff N ψ.1).mp ψ.2 n hn]
  have hsym := norm_temperedSymMul_sq_le_choose hσ ψ hnorm
  rw [temperedEnergy, temperedBoseHubbard_eq_decomp]
  have hNUm : 0 ≤ (N : ℝ) * (U / 2 + μ) := by positivity
  constructor
  · have h1 : -(N : ℝ) * (U / 2 + μ) ≤ -(N : ℝ) * (U / 2 + μ) * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 := by
      have : (N : ℝ) * (U / 2 + μ) * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 ≤ (N : ℝ) * (U / 2 + μ) * 1 :=
        mul_le_mul_of_nonneg_left hnorm_neg hNUm
      linarith
    nlinarith
  · have h1 : -(N : ℝ) * (U / 2 + μ) * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 ≤ 0 := by
      have : 0 ≤ (N : ℝ) * (U / 2 + μ) * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 := by positivity
      linarith
    have h2 : (U / 2) * ∑' n : ℕ+, (factorSqSum n : ℝ) * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
        (N : ℝ) ^ 2 * U / 2 := by
      have h3 : (N : ℝ) ^ 2 * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (N : ℝ)]
      nlinarith
    nlinarith [sq_nonneg ‖temperedSymMul hσ ψ.2 ψ.2‖]

/-! ### Section 2: Strict Negativity of the Infimum and Nonvanishing Symmetric Product -/

private noncomputable def nthPrimePNat (j : ℕ) : ℕ+ :=
  ⟨Nat.nth Nat.Prime j, (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).pos⟩

private lemma nthPrimePNat_prime (j : ℕ) : ((nthPrimePNat j : ℕ+) : ℕ).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

private lemma nthPrimePNat_strictMono : StrictMono (fun j : ℕ ↦ (nthPrimePNat j : ℕ)) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- For every $N \in \mathbb{N}$, there exists a squarefree $n \in \mathbb{N}^+$ with
$\Omega(n) = N$ (namely, the product of the first $N$ primes). -/
theorem exists_squarefree_omegaTotal (N : ℕ) :
    ∃ n : ℕ+, omegaTotal n = N ∧ Squarefree (n : ℕ) := by
  have haux : ∀ k : ℕ, ∃ n : ℕ+, omegaTotal n = k ∧ Squarefree (n : ℕ) ∧
      ∀ p : ℕ, p.Prime → p ∣ (n : ℕ) → p < (nthPrimePNat k : ℕ) := by
    intro k
    induction k with
    | zero =>
      exact ⟨1, omegaTotal_one, squarefree_one, fun p hp hd ↦
        absurd (Nat.dvd_one.mp hd) hp.ne_one⟩
    | succ m ih =>
      obtain ⟨n, hω, hsq, hlt⟩ := ih
      let q : ℕ+ := nthPrimePNat m
      have hqp : (q : ℕ).Prime := nthPrimePNat_prime m
      have hcop : Nat.Coprime (n : ℕ) (q : ℕ) :=
        hqp.coprime_iff_not_dvd.mpr (fun hd ↦ (hlt (q : ℕ) hqp hd).false) |>.symm
      refine ⟨n * q, ?_, ?_, ?_⟩
      · rw [omegaTotal_mul, hω, (omegaTotal_eq_one_iff q).mpr hqp]
      · rw [PNat.mul_coe, Nat.squarefree_mul hcop]
        exact ⟨hsq, hqp.squarefree⟩
      · intro p hp hd
        rw [PNat.mul_coe] at hd
        rcases hp.dvd_mul.mp hd with hdn | hdq
        · exact (hlt p hp hdn).trans (nthPrimePNat_strictMono (Nat.lt_succ_self m))
        · rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hdq]
          exact nthPrimePNat_strictMono (Nat.lt_succ_self m)
  obtain ⟨n, hω, hsq, _⟩ := haux N
  exact ⟨n, hω, hsq⟩

/-- **Strict negativity of the tempered energy infimum**: for $U \ge 0$, $\mu \ge 0$, $t > 0$,
$\sigma \ge 0$, and every $N \in \mathbb{N}$, $\mathcal{E}_{\sigma,0} < 0$. -/
theorem temperedEnergy_inf_neg {U μ t σ : ℝ} (hU : 0 ≤ U) (hμ : 0 ≤ μ) (ht : 0 < t)
    (hσ : 0 ≤ σ) (N : ℕ) :
    sInf { E : ℝ | ∃ ψ : particleSubspace N, ‖ψ.1‖ = 1 ∧
      E = temperedEnergy U μ t σ hσ N ψ } < 0 := by
  obtain ⟨n, hω, hsq⟩ := exists_squarefree_omegaTotal N
  let ψ : particleSubspace N := ⟨ket n, (ket_mem_particleSubspace_iff n N).mpr hω⟩
  have hnorm : ‖ψ.1‖ = 1 := norm_ket n
  have hH0 : temperedBoseHubbard U μ σ hσ N ψ ≤ 0 := by
    rw [temperedBoseHubbard_eq_tsum, tsum_eq_single n]
    · have hq : factorSqSum n = N := hω ▸ (factorSqSum_eq_omegaTotal_iff_squarefree n).mpr hsq
      have hcoeff : boseHubbardDiagCoeff U μ n = -μ * (N : ℝ) := by
        rw [boseHubbardDiagCoeff_eq, hq, hω]; ring
      rw [hcoeff]
      have h1 : 0 ≤ μ * (N : ℝ) * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by positivity
      linarith
    · intro m hm; simp [ψ, ket_apply, hm]
  have hsym_pos : 0 < ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2 := by
    have hval : (temperedSymMul hσ ψ.2 ψ.2 (n * n)).val = 1 := by
      rw [temperedSymMul_apply, congrFun (dirichletProd_ket n n) (n * n), ket_apply]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hle := (weightedSpace_summable_norm_sq (-σ) (temperedSymMul hσ ψ.2 ψ.2)).le_tsum
      (n * n) fun _ _ ↦ by positivity
    rw [weightedSpace_norm_sq]
    refine lt_of_lt_of_le ?_ hle
    rw [hval, norm_one, one_pow, one_mul]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (n * n).pos) _
  have hE_neg : temperedEnergy U μ t σ hσ N ψ < 0 := by
    rw [temperedEnergy]; nlinarith
  have hbdd : BddBelow { E : ℝ | ∃ φ : particleSubspace N, ‖φ.1‖ = 1 ∧
      E = temperedEnergy U μ t σ hσ N φ } :=
    ⟨-(N : ℝ) * (U / 2 + μ) - (t / 4) * (Nat.choose (2 * N) N : ℝ), by
      rintro E ⟨φ, hφ, rfl⟩; exact (temperedEnergy_bounds hU hμ ht hσ φ hφ).1⟩
  exact lt_of_le_of_lt (csInf_le hbdd ⟨ψ, hnorm, rfl⟩) hE_neg

/-- Any nonzero state $\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$ has nonzero tempered symmetric
square $\psi \odot \psi \neq 0$ (evaluating at $m^2$ where $m = \min \mathrm{supp}(\psi)$). -/
theorem temperedSymMul_self_ne_zero {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hne : ψ ≠ 0) :
    temperedSymMul hσ hψ hψ ≠ 0 := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : 0 < k, ψ ⟨k, hk⟩ ≠ 0 := by
    by_contra h; push Not at h
    apply hne; ext n; exact h (n : ℕ) n.pos
  let mNat := Nat.find hex
  have hm_spec : ∃ hk : 0 < mNat, ψ ⟨mNat, hk⟩ ≠ 0 := Nat.find_spec hex
  let m : ℕ+ := ⟨mNat, hm_spec.1⟩
  have hm_ne : ψ m ≠ 0 := hm_spec.2
  have hm_min : ∀ k : ℕ+, (k : ℕ) < (m : ℕ) → ψ k = 0 := fun k hk ↦ by
    by_contra hk_ne
    exact Nat.find_min hex hk ⟨k.pos, hk_ne⟩
  have hsq : dirichletProd ψ ψ (m * m) = ψ m * ψ m := by
    rw [dirichletProd_eq_tsum_fiber, tsum_eq_single (⟨(m, m), rfl⟩ : MulFiber (m * m))]
    rintro ⟨⟨a, b⟩, hab⟩ hne_p
    have hmul : (a : ℕ) * (b : ℕ) = (m : ℕ) * (m : ℕ) := congrArg PNat.val hab
    rcases lt_trichotomy (a : ℕ) (m : ℕ) with hlt | heq | hgt
    · rw [hm_min a hlt, zero_mul]
    · have ha : a = m := PNat.eq heq
      have hb : b = m := PNat.eq (Nat.eq_of_mul_eq_mul_left m.pos (heq ▸ hmul))
      exact absurd (Subtype.ext (Prod.ext ha hb)) hne_p
    · have hblt : (b : ℕ) < (m : ℕ) := by
        by_contra hge; push Not at hge
        have : (m : ℕ) * (m : ℕ) < (a : ℕ) * (b : ℕ) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hgt m.pos)
            (Nat.mul_le_mul_left (a : ℕ) hge)
        omega
      rw [hm_min b hblt, mul_zero]
  intro h0
  have hcoord : (temperedSymMul hσ hψ hψ (m * m)).val = 0 := by
    rw [h0, lp.coeFn_zero, Pi.zero_apply, weightedCoeff_val_zero]
  rw [temperedSymMul_apply, hsq] at hcoord
  exact mul_ne_zero hm_ne hm_ne hcoord

/-! ### Section 3: Weak Sequential Compactness and Continuity of $\mathcal{E}_\sigma$ -/

private lemma exists_subseq_coord (ψ : ℕ → FockSpace) (hbdd : ∀ k, ‖ψ k‖ ≤ 1)
    (s : ℕ → ℕ) (n : ℕ+) :
    ∃ (ρ : ℕ → ℕ) (z : ℂ), StrictMono ρ ∧
      Tendsto (fun k ↦ ψ (s (ρ k)) n) atTop (𝓝 z) := by
  have hmem : ∀ k, ψ (s k) n ∈ Metric.closedBall (0 : ℂ) 1 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lp.norm_apply_le_norm (by norm_num) (ψ (s k)) n).trans (hbdd (s k))
  obtain ⟨z, _, ρ, hρ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).isSeqCompact hmem
  exact ⟨ρ, z, hρ, hlim⟩

/-- **Weak sequential compactness of the closed unit ball in `FockSpace`**: every sequence
$(\psi_k)$ with $\|\psi_k\| \le 1$ admits a weakly convergent subsequence $\psi_{\phi(k)}
\rightharpoonup \psi_\infty$ with $\|\psi_\infty\| \le 1$. -/
theorem exists_weaklyConverges_subseq (ψ : ℕ → FockSpace) (hbdd : ∀ k, ‖ψ k‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (ψlim : FockSpace),
      StrictMono φ ∧ ‖ψlim‖ ≤ 1 ∧ WeaklyConverges (ψ ∘ φ) ψlim := by
  let step : ∀ (m : ℕ) (s : ℕ → ℕ),
      { p : (ℕ → ℕ) × ℂ // StrictMono p.1 ∧
        Tendsto (fun k ↦ ψ (s (p.1 k)) ⟨m + 1, Nat.succ_pos m⟩) atTop (𝓝 p.2) } :=
    fun m s ↦
      let h := exists_subseq_coord ψ hbdd s ⟨m + 1, Nat.succ_pos m⟩
      ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩
  let sub : ℕ → ℕ → ℕ := Nat.rec id fun m s ↦ s ∘ (step m s).1.1
  have hsub_mono : ∀ m, StrictMono (sub m) := by
    intro m; induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (step m (sub m)).2.1
  have hsub_tendsto : ∀ (m : ℕ) (n : ℕ+), (n : ℕ) = m + 1 →
      Tendsto (fun k ↦ ψ (sub (m + 1) k) n) atTop (𝓝 (step m (sub m)).1.2) := by
    intro m n hn
    have hEq : n = ⟨m + 1, Nat.succ_pos m⟩ := PNat.eq hn
    rw [hEq]; exact (step m (sub m)).2.2
  have hsub_tail : ∀ {m k}, m ≤ k → ∀ i, ∃ j, i ≤ j ∧ sub k i = sub m j := by
    intro m k
    induction k with
    | zero => intro hmk i; exact ⟨i, le_rfl, by rw [Nat.le_zero.mp hmk]⟩
    | succ k ih =>
      intro hmk i
      by_cases heq : m = k + 1
      · exact ⟨i, le_rfl, by rw [heq]⟩
      · have hstep_le : i ≤ (step k (sub k)).1.1 i := (step k (sub k)).2.1.id_le i
        obtain ⟨j, hj, hEq⟩ := ih (by omega) ((step k (sub k)).1.1 i)
        exact ⟨j, hstep_le.trans hj, hEq⟩
  let φ : ℕ → ℕ := fun k ↦ sub k k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    hsub_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) ((step k (sub k)).2.1.id_le (k + 1)))
  let x : ℕ+ → ℂ := fun n ↦ (step ((n : ℕ) - 1) (sub ((n : ℕ) - 1))).1.2
  have hcoord : ∀ n : ℕ+, Tendsto (fun k ↦ ψ (φ k) n) atTop (𝓝 (x n)) := fun n ↦ by
    have ht := hsub_tendsto ((n : ℕ) - 1) n (Nat.sub_add_cancel n.pos).symm
    rw [Filter.tendsto_atTop'] at ht ⊢
    intro U hU
    obtain ⟨J, hJ⟩ := ht U hU
    refine ⟨max (((n : ℕ) - 1) + 1) J, fun k hk ↦ ?_⟩
    obtain ⟨j, hjk, hEq⟩ := hsub_tail ((le_max_left _ _).trans hk) k
    have hjJ : J ≤ j := ((le_max_right _ _).trans hk).trans hjk
    change ψ (sub k k) n ∈ U
    rw [hEq]
    exact hJ j hjJ
  have hfin_le : ∀ S : Finset ℕ+, ∑ n ∈ S, ‖x n‖ ^ 2 ≤ 1 := fun S ↦ by
    have ht : Tendsto (fun k ↦ ∑ n ∈ S, ‖ψ (φ k) n‖ ^ 2) atTop (𝓝 (∑ n ∈ S, ‖x n‖ ^ 2)) :=
      tendsto_finset_sum_aux S fun n _ ↦ (hcoord n).norm.pow 2
    refine le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
    have hsum_le := (fock_summable_norm_sq (ψ (φ k))).sum_le_tsum S fun _ _ ↦ sq_nonneg _
    rw [← fock_norm_sq_eq_tsum] at hsum_le
    have h1 : ‖ψ (φ k)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ (φ k)), hbdd (φ k)]
    exact hsum_le.trans h1
  have hx_sum : Summable fun n : ℕ+ ↦ ‖x n‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  let ψlim : FockSpace := ⟨x, memℓp_of_summable_norm_sq hx_sum⟩
  have hlim_norm : ‖ψlim‖ ≤ 1 := by
    have hsq : ‖ψlim‖ ^ 2 ≤ 1 := by
      rw [fock_norm_sq_eq_tsum]
      exact le_of_tendsto hx_sum.hasSum (Eventually.of_forall hfin_le)
    nlinarith [norm_nonneg ψlim]
  refine ⟨φ, ψlim, hφ_mono, hlim_norm, ?_⟩
  change ∀ u : FockSpace, Tendsto (fun k ↦ ⟪u, ψ (φ k)⟫_ℂ) atTop (𝓝 ⟪u, ψlim⟫_ℂ)
  intro u
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.mp (hasSum_ket_repr u) (ε / 4) (by positivity)).exists
  let uS : FockSpace := ∑ n ∈ S, u n • ket n
  have hdist_u : ‖u - uS‖ < ε / 4 := by
    simpa [uS, dist_eq_norm, norm_sub_rev] using hS
  have hfin_lim : Tendsto (fun k ↦ ⟪uS, ψ (φ k) - ψlim⟫_ℂ) atTop (𝓝 0) := by
    have hrew : ∀ k, ⟪uS, ψ (φ k) - ψlim⟫_ℂ = ∑ n ∈ S, star (u n) * (ψ (φ k) n - ψlim n) :=
      fun k ↦ by
        simp only [uS, sum_inner, inner_smul_left, inner_ket_left, lp.coeFn_sub, Pi.sub_apply]
        rfl
    simp_rw [hrew]
    have hsum := tendsto_finset_sum_aux S
      (f := fun n k ↦ star (u n) * (ψ (φ k) n - ψlim n)) (a := fun _ ↦ (0 : ℂ)) fun n _ ↦ by
        have h0 : Tendsto (fun k ↦ ψ (φ k) n - ψlim n) atTop (𝓝 0) := by
          have ht := (hcoord n).sub (tendsto_const_nhds (x := x n))
          rw [sub_self] at ht; exact ht
        have hm := (tendsto_const_nhds (x := star (u n))).mul h0
        rw [mul_zero] at hm; exact hm
    rwa [Finset.sum_const_zero] at hsum
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 2) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : ‖⟪uS, ψ (φ k) - ψlim⟫_ℂ‖ < ε / 2 := by
    simpa [dist_zero_right] using hK k hk
  have h2 : ‖⟪u - uS, ψ (φ k) - ψlim⟫_ℂ‖ < ε / 2 := by
    have hdiff_le : ‖ψ (φ k) - ψlim‖ ≤ 2 := by
      linarith [norm_sub_le (ψ (φ k)) ψlim, hbdd (φ k), hlim_norm]
    calc ‖⟪u - uS, ψ (φ k) - ψlim⟫_ℂ‖
        ≤ ‖u - uS‖ * ‖ψ (φ k) - ψlim‖ := norm_inner_le_norm _ _
      _ ≤ ‖u - uS‖ * 2 := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
      _ < (ε / 4) * 2 := by linarith
      _ = ε / 2 := by ring
  change dist ⟪u, ψ (φ k)⟫_ℂ ⟪u, ψlim⟫_ℂ < ε
  rw [dist_eq_norm, ← inner_sub_right,
    show u = (u - uS) + uS by abel, inner_add_left]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma norm_fockToWeightedNeg_boseHubbard_le (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ)
    (u : particleSubspace N) :
    ‖fockToWeightedNeg hσ (boseHubbardOnParticle U μ N u).1‖ ≤
      ((|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ)) *
        ‖fockToWeightedNeg hσ u.1‖ := by
  set C : ℝ := (|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ)
  have hC : 0 ≤ C := by positivity
  have hsq : ‖fockToWeightedNeg hσ (boseHubbardOnParticle U μ N u).1‖ ^ 2 ≤
      (C * ‖fockToWeightedNeg hσ u.1‖) ^ 2 := by
    rw [norm_fockToWeightedNeg_sq, mul_pow, norm_fockToWeightedNeg_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (summable_fockToWeightedNeg_norm_sq hσ _)
      ((summable_fockToWeightedNeg_norm_sq hσ u.1).mul_left _)
    rw [boseHubbardOnParticle_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hn : omegaTotal n = N
    · have hq : (factorSqSum n : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast hn ▸ factorSqSum_le_sq_omegaTotal n
      have h1 : |U / 2 + μ| ≤ |U| / 2 + |μ| := by
        simpa [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] using abs_add_le (U / 2) μ
      have habs : |boseHubbardDiagCoeff U μ n| ≤ C := by
        rw [boseHubbardDiagCoeff_eq, hn]
        have htri := abs_sub ((U / 2) * (factorSqSum n : ℝ)) ((U / 2 + μ) * (N : ℝ))
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          Nat.abs_cast, Nat.abs_cast] at htri
        dsimp only [C]; nlinarith [abs_nonneg U, Nat.cast_nonneg (α := ℝ) N]
      have habs_sq : |boseHubbardDiagCoeff U μ n| ^ 2 ≤ C ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc |boseHubbardDiagCoeff U μ n| ^ 2 * ‖u.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
          = |boseHubbardDiagCoeff U μ n| ^ 2 * (‖u.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) := by ring
        _ ≤ C ^ 2 * (‖u.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) :=
            mul_le_mul_of_nonneg_right habs_sq (by positivity)
    · simp [(mem_particleSubspace_iff N u.1).mp u.2 n hn]
  nlinarith [norm_nonneg (fockToWeightedNeg hσ (boseHubbardOnParticle U μ N u).1),
    mul_nonneg hC (norm_nonneg (fockToWeightedNeg hσ u.1))]

/-- Continuity of the tempered Bose--Hubbard expectation under weak convergence in `FockSpace`. -/
theorem tendsto_temperedBoseHubbard_of_weaklyConverges {U μ σ : ℝ} (hσ : 0 < σ) {N : ℕ}
    {ψ : ℕ → particleSubspace N} {ψlim : FockSpace}
    (hweak : WeaklyConverges (fun k ↦ (ψ k).1) ψlim) :
    ∃ hlim : ψlim ∈ particleSubspace N,
      Tendsto (fun k ↦ temperedBoseHubbard U μ σ hσ.le N (ψ k)) atTop
        (𝓝 (temperedBoseHubbard U μ σ hσ.le N ⟨ψlim, hlim⟩)) := by
  have hlim : ψlim ∈ particleSubspace N :=
    particleSubspace_weakly_closed (fun k ↦ (ψ k).2) hweak
  refine ⟨hlim, ?_⟩
  let limSub : particleSubspace N := ⟨ψlim, hlim⟩
  have ht1 : Tendsto (fun k ↦ fockToWeightedNeg hσ.le (ψ k).1) atTop
      (𝓝 (fockToWeightedNeg hσ.le limSub.1)) :=
    tendsto_fockToWeightedNeg_of_weaklyConverges hweak hσ
  have ht2 : Tendsto (fun k ↦ fockToWeightedNeg hσ.le (boseHubbardOnParticle U μ N (ψ k)).1)
      atTop (𝓝 (fockToWeightedNeg hσ.le (boseHubbardOnParticle U μ N limSub).1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C : ℝ := (|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ)
    have hdiff := (tendsto_iff_norm_sub_tendsto_zero.mp ht1).const_mul C
    rw [mul_zero] at hdiff
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdiff
    have hlin : fockToWeightedNeg hσ.le (boseHubbardOnParticle U μ N (ψ k)).1 -
        fockToWeightedNeg hσ.le (boseHubbardOnParticle U μ N limSub).1 =
        fockToWeightedNeg hσ.le (boseHubbardOnParticle U μ N (ψ k - limSub)).1 := by
      rw [← map_sub]; congr 1
      exact (congrArg Subtype.val (map_sub (boseHubbardOnParticle U μ N) (ψ k) limSub)).symm
    rw [hlin, ← map_sub]
    exact norm_fockToWeightedNeg_boseHubbard_le U μ σ hσ.le N (ψ k - limSub)
  exact Complex.continuous_re.continuousAt.tendsto.comp (ht1.inner ht2)

/-- Continuity of the tempered energy functional $\mathcal{E}_\sigma$ under weak convergence in
`FockSpace` (Section 5.4, `\label{quad_conv}` and `\label{lin_conv}`). -/
theorem tendsto_temperedEnergy_of_weaklyConverges {U μ t σ : ℝ} (hσ : 0 < σ) {N : ℕ}
    {ψ : ℕ → particleSubspace N} {ψlim : FockSpace}
    (hweak : WeaklyConverges (fun k ↦ (ψ k).1) ψlim) :
    ∃ hlim : ψlim ∈ particleSubspace N,
      Tendsto (fun k ↦ temperedEnergy U μ t σ hσ.le N (ψ k)) atTop
        (𝓝 (temperedEnergy U μ t σ hσ.le N ⟨ψlim, hlim⟩)) := by
  obtain ⟨hlim, hH0⟩ := tendsto_temperedBoseHubbard_of_weaklyConverges (U := U) (μ := μ) hσ hweak
  obtain ⟨_, hprod⟩ := lemma_weak_conv_prod (fun k ↦ (ψ k).2) hweak hσ
  refine ⟨hlim, ?_⟩
  exact hH0.sub ((hprod.norm.pow 2).const_mul (t / 4))

/-! ### Section 4: Theorem 2 — Existence of an Energy-Minimizing State -/

/-- **Theorem 2**: for $U \ge 0$, $\mu \ge 0$, $t > 0$, $\sigma > 0$,
and $N \in \mathbb{N}$, the tempered energy functional $\mathcal{E}_\sigma$ attains its infimum on
the unit sphere of $\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
theorem theorem_minimizer {U μ t σ : ℝ} (hU : 0 ≤ U) (hμ : 0 ≤ μ) (ht : 0 < t)
    (hσ : 0 < σ) (N : ℕ) :
    ∃ ψ : particleSubspace N, ‖ψ.1‖ = 1 ∧
      temperedEnergy U μ t σ hσ.le N ψ =
        sInf { E : ℝ | ∃ φ : particleSubspace N, ‖φ.1‖ = 1 ∧
          E = temperedEnergy U μ t σ hσ.le N φ } := by
  let Eset : Set ℝ :=
    { E : ℝ | ∃ φ : particleSubspace N, ‖φ.1‖ = 1 ∧ E = temperedEnergy U μ t σ hσ.le N φ }
  let E₀ : ℝ := sInf Eset
  have hne : Eset.Nonempty := by
    obtain ⟨n, hω, _⟩ := exists_squarefree_omegaTotal N
    exact ⟨_, ⟨ket n, (ket_mem_particleSubspace_iff n N).mpr hω⟩, norm_ket n, rfl⟩
  have hbdd : BddBelow Eset :=
    ⟨-(N : ℝ) * (U / 2 + μ) - (t / 4) * (Nat.choose (2 * N) N : ℝ), by
      rintro E ⟨φ, hφ, rfl⟩; exact (temperedEnergy_bounds hU hμ ht hσ.le φ hφ).1⟩
  have hE₀_neg : E₀ < 0 := temperedEnergy_inf_neg hU hμ ht hσ.le N
  have hex_seq : ∀ k : ℕ, ∃ φ : particleSubspace N, ‖φ.1‖ = 1 ∧
      temperedEnergy U μ t σ hσ.le N φ < E₀ + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨E, ⟨φ, hφ, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (by linarith : E₀ < E₀ + 1 / ((k : ℝ) + 1))
    exact ⟨φ, hφ, hlt⟩
  choose ψseq hψnorm hψlt using hex_seq
  have hseq_lim : Tendsto (fun k ↦ temperedEnergy U μ t σ hσ.le N (ψseq k)) atTop (𝓝 E₀) := by
    have hupper : Tendsto (fun k : ℕ ↦ E₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (E₀ + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ csInf_le hbdd ⟨ψseq k, hψnorm k, rfl⟩) (fun k ↦ (hψlt k).le)
  obtain ⟨φ, ψlim, hφ_mono, hlim_le, hweak⟩ :=
    exists_weaklyConverges_subseq (fun k ↦ (ψseq k).1) (fun k ↦ (hψnorm k).le)
  obtain ⟨hlim, hE_sub⟩ :=
    tendsto_temperedEnergy_of_weaklyConverges (U := U) (μ := μ) (t := t) hσ
      (ψ := fun k ↦ ψseq (φ k)) hweak
  have hE_eq : temperedEnergy U μ t σ hσ.le N ⟨ψlim, hlim⟩ = E₀ :=
    tendsto_nhds_unique hE_sub (hseq_lim.comp hφ_mono.tendsto_atTop)
  have hlim_ne : ψlim ≠ 0 := by
    intro h0
    have hsub0 : (⟨ψlim, hlim⟩ : particleSubspace N) = 0 := Subtype.ext h0
    rw [hsub0, temperedEnergy_zero] at hE_eq
    linarith
  have hlim_pos : 0 < ‖ψlim‖ := norm_pos_iff.mpr hlim_ne
  have hlim_eq : ‖ψlim‖ = 1 := by
    by_contra hne1
    have hlt1 : ‖ψlim‖ < 1 := lt_of_le_of_ne hlim_le hne1
    set c : ℝ := (‖ψlim‖ ^ 2)⁻¹
    have hc_gt : 1 < c := by
      have hsq_lt : ‖ψlim‖ ^ 2 < 1 := by nlinarith
      exact (one_lt_inv₀ (sq_pos_of_pos hlim_pos)).mpr hsq_lt
    let ψ' : particleSubspace N := ((Real.sqrt c : ℝ) : ℂ) • ⟨ψlim, hlim⟩
    have hnorm' : ‖ψ'.1‖ = 1 := by
      change ‖((Real.sqrt c : ℝ) : ℂ) • ψlim‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_inv, Real.sqrt_sq hlim_pos.le, inv_mul_cancel₀ hlim_pos.ne']
    set A : ℝ := temperedBoseHubbard U μ σ hσ.le N ⟨ψlim, hlim⟩
    set B : ℝ := (t / 4) * ‖temperedSymMul hσ.le hlim hlim‖ ^ 2
    have hB_pos : 0 < B :=
      mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr
        (temperedSymMul_self_ne_zero hσ.le hlim hlim_ne)))
    have hE' : temperedEnergy U μ t σ hσ.le N ψ' = A * c - B * c ^ 2 := by
      have hnorm_sc : ‖((Real.sqrt c : ℝ) : ℂ)‖ ^ 2 = c := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by linarith : 0 ≤ c)]
      have hsc := temperedEnergy_smul U μ t σ hσ.le N ((Real.sqrt c : ℝ) : ℂ) ⟨ψlim, hlim⟩
      have hnorm_sc4 : ‖((Real.sqrt c : ℝ) : ℂ)‖ ^ 4 = c ^ 2 := by
        calc ‖((Real.sqrt c : ℝ) : ℂ)‖ ^ 4 = (‖((Real.sqrt c : ℝ) : ℂ)‖ ^ 2) ^ 2 := by ring
          _ = c ^ 2 := by rw [hnorm_sc]
      rw [show ψ' = ((Real.sqrt c : ℝ) : ℂ) • ⟨ψlim, hlim⟩ from rfl, hsc, hnorm_sc, hnorm_sc4]
      dsimp only [A, B]; ring
    have hAB : A - B = E₀ := hE_eq
    have hstrict : A * c - B * c ^ 2 < E₀ := by
      have hid : A * c - B * c ^ 2 - (A - B) = (c - 1) * ((A - B) - B * c) := by ring
      have hneg : (c - 1) * ((A - B) - B * c) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
      linarith
    have hge : E₀ ≤ temperedEnergy U μ t σ hσ.le N ψ' :=
      csInf_le hbdd ⟨ψ', hnorm', rfl⟩
    linarith
  exact ⟨⟨ψlim, hlim⟩, hlim_eq, hE_eq⟩

/-- Direct minimality formulation of Theorem 2. -/
theorem theorem_minimizer_le {U μ t σ : ℝ} (hU : 0 ≤ U) (hμ : 0 ≤ μ) (ht : 0 < t)
    (hσ : 0 < σ) (N : ℕ) :
    ∃ ψ : particleSubspace N, ‖ψ.1‖ = 1 ∧
      ∀ φ : particleSubspace N, ‖φ.1‖ = 1 →
        temperedEnergy U μ t σ hσ.le N ψ ≤ temperedEnergy U μ t σ hσ.le N φ := by
  obtain ⟨ψ, hnorm, hEq⟩ := theorem_minimizer hU hμ ht hσ N
  refine ⟨ψ, hnorm, fun φ hφ ↦ ?_⟩
  rw [hEq]
  refine csInf_le ⟨-(N : ℝ) * (U / 2 + μ) - (t / 4) * (Nat.choose (2 * N) N : ℝ), ?_⟩ ⟨φ, hφ, rfl⟩
  rintro E ⟨u, hu, rfl⟩
  exact (temperedEnergy_bounds hU hμ ht hσ.le u hu).1

end Papers.arxiv_2609_21438
