module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Disorder transfer for the
   critical SK overlap law", arXiv:2609.14273, https://arxiv.org/abs/2609.14273. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14273.CriticalTransfer
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Critical Spin-Glass Susceptibility Law and Moments (Corollary 2)

Formalizes Section 5 and Corollary 2
of Pei (`arXiv:2609.14273`), proving the two-replica identity
$\chi_{\mathrm{SG},N}^J = N \langle R_{12}^2 \rangle_J$, identifying
the rescaled susceptibility $S_N^J = N^{-1/3} \chi_{\mathrm{SG},N}^J$ as the second moment
$\int x^2 \, \mu_N^J(dx)$, establishing $W_1$ convergence
$\mathrm{Law}_\nu(S_N^J) \to \mathrm{Law}(S_*)$ under `\label{eq:inputs}`, and upgrading to $W_p$
and $p$-th moment convergence for every finite $p \ge 1$
under the Gaussian exponential moment bound (`\label{eq:exponential-input}` and finite $N_0$).

## Main declarations

* `Papers.arxiv_2609_14273.spinGlassSusceptibility_eq_mul_twoReplicaOverlapSqExpect`:
  two-replica representation $\chi_{\mathrm{SG},N}^J = N \langle R_{12}^2 \rangle_J$.
* `Papers.arxiv_2609_14273.rescaledSusceptibility_eq_integral_sq`: identification
  $S_N^J = \int x^2 \, \mu_N^J(dx)$ for $N \ge 1$.
* `Papers.arxiv_2609_14273.rescaledSusceptibilityLawNu`,
  `Papers.arxiv_2609_14273.secondMomentLaw`: finite-volume law $\mathrm{Law}_\nu(S_N^J)$ and
  limiting law $\mathrm{Law}(S_*)$ of $S_* = \int x^2 \, \mu_*(dx)$.
* `susceptibility_law_and_moments`: Corollary 2, proving $W_1$ convergence under
  `\label{eq:inputs}` and $W_p$
  plus $p$-th moment convergence for every $p \ge 1$ under `\label{eq:exponential-input}`.

## Source correspondence

* `sk-note.tex`:
  - Section 5 (`\label{sec:susceptibility}`, lines 460--528) and Corollary 2
    (`\label{cor:susceptibility}`, lines 477--512):
    `spinGlassSusceptibility_eq_mul_twoReplicaOverlapSqExpect`,
    `rescaledSusceptibility_eq_integral_sq`, `rescaledSusceptibilityLawNu`,
    `secondMomentLaw`, `susceptibility_law_and_moments`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_14273

local instance instFactOneLeTwoSusceptibility : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactTwoNeTopSusceptibility : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- Two-replica representation:
$\chi_{\mathrm{SG},N}^J = \frac{1}{N} \sum_{i,j=1}^N \langle \sigma_i \sigma_j \rangle_J^2 =
N \langle R_{12}^2 \rangle_J$. -/
theorem spinGlassSusceptibility_eq_mul_twoReplicaOverlapSqExpect (N : ℕ) (J : Coupling N) :
    spinGlassSusceptibility N J = (N : ℝ) * twoReplicaOverlapSqExpect N J := by
  by_cases hN : N = 0
  · subst hN
    simp [spinGlassSusceptibility_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [spinGlassSusceptibility_def, twoReplicaOverlapSqExpect_def]
  have hsq2 : ∀ σ : Fin 2 → SpinConfig N,
      pSpinOverlap (σ 0) (σ 1) ^ 2 =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        (isingSpin (σ 0 i) * isingSpin (σ 0 j)) *
          (isingSpin (σ 1 i) * isingSpin (σ 1 j)) := fun σ ↦ by
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin, mul_pow]
    congr 1
    rw [sq, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [Function.comp_def]; ring
  simp_rw [hsq2]
  rw [replicaExpect_smul]
  have hpref : (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by
    field_simp [hNpos.ne']
  rw [← mul_assoc, hpref]
  congr 1
  simp only [replicaExpect_def, sq, Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext i
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp (finTwoArrowEquiv (SpinConfig N)).symm, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← Equiv.sum_comp (Equiv.piUnique fun _ : Fin 1 ↦ SpinConfig N).symm]
  simp only [Equiv.piUnique_symm_apply, uniqueElim_const, Fin.prod_univ_one]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.piUnique fun _ : Fin 1 ↦ SpinConfig N).symm]
  simp only [Equiv.piUnique_symm_apply, uniqueElim_const]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ by ring

theorem rescaledSusceptibility_nonneg (N : ℕ) (J : Coupling N) :
    0 ≤ rescaledSusceptibility N J := by
  rw [rescaledSusceptibility_def, spinGlassSusceptibility_eq_mul_twoReplicaOverlapSqExpect]
  have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h2 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have h3 : 0 ≤ twoReplicaOverlapSqExpect N J := twoReplicaOverlapSqExpect_nonneg N J
  positivity

theorem rescaledSusceptibility_le_rpow (N : ℕ) (J : Coupling N) :
    rescaledSusceptibility N J ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
  by_cases hN : N = 0
  · subst hN
    simp [rescaledSusceptibility_def, spinGlassSusceptibility_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [rescaledSusceptibility_def, spinGlassSusceptibility_eq_mul_twoReplicaOverlapSqExpect]
  calc (N : ℝ) ^ (-(1 / 3 : ℝ)) * ((N : ℝ) * twoReplicaOverlapSqExpect N J)
      ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) * ((N : ℝ) * 1) := by
        gcongr
        exact twoReplicaOverlapSqExpect_le_one N J
    _ = (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := by simp
    _ = (N : ℝ) ^ (-(1 / 3 : ℝ) + 1) := (Real.rpow_add hNpos _ _).symm
    _ = (N : ℝ) ^ (2 / 3 : ℝ) := by norm_num

/-- For every $N \ge 1$, the rescaled susceptibility $S_N^J$ equals the second moment
$\int x^2 \, \mu_N^J(dx)$ of the quenched overlap law. -/
theorem rescaledSusceptibility_eq_integral_sq {N : ℕ} (hN : 1 ≤ N) (J : Coupling N) :
    rescaledSusceptibility N J =
      ∫ x : ℝ, x ^ 2 ∂((quenchedOverlapLaw N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le zero_lt_one hN
  rw [rescaledSusceptibility_def, spinGlassSusceptibility_eq_mul_twoReplicaOverlapSqExpect,
    quenchedOverlapLaw_def, integral_quenchedOverlapMeasure, twoReplicaOverlapSqExpect_def]
  simp_rw [mul_pow]
  rw [replicaExpect_smul, ← mul_assoc]
  have hpow : (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    calc (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ)
        = (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := by simp
      _ = (N : ℝ) ^ (-(1 / 3 : ℝ) + 1) := (Real.rpow_add hNpos _ _).symm
      _ = (N : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ)) := by norm_num
      _ = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
          rw [Real.rpow_mul_natCast hNpos.le]
  rw [hpow]

/-- For every $N \ge 1$, $S_N^J = W_2(\mu_N^J, \delta_0)^2$. -/
theorem rescaledSusceptibility_eq_dist_sq {N : ℕ} (hN : 1 ≤ N) (J : Coupling N) :
    rescaledSusceptibility N J = dist (quenchedOverlapLaw N J) diracZeroW2 ^ 2 := by
  have h1 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd0 : edist (quenchedOverlapLaw N J) diracZeroW2 =
      eLpNorm (fun y : ℝ ↦ edist (0 : ℝ) y) 2
        ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
    rw [WassersteinSpace.edist_def, wassersteinEDist_comm measurable_edist,
      quenchedOverlapLaw_def, diracZeroW2_coe,
      wassersteinEDist_dirac_left measurable_edist 2 (0 : ℝ) _]
  have hpow : (edist (quenchedOverlapLaw N J) diracZeroW2 ^ (2 : ℕ)).toReal =
      dist (quenchedOverlapLaw N J) diracZeroW2 ^ 2 := by
    rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hdist_int : dist (quenchedOverlapLaw N J) diracZeroW2 ^ 2 =
      ∫ y : ℝ, y ^ 2 ∂((quenchedOverlapLaw N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
    rw [← hpow, hd0, ← ENNReal.rpow_natCast,
      show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal from rfl,
      eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist_right.aemeasurable]
    have hint2 : Integrable (fun y : ℝ ↦ y ^ 2)
        ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
      have := WassersteinSpace.integrable_dist_rpow (quenchedOverlapLaw N J) (0 : ℝ)
      rw [quenchedOverlapLaw_def] at this
      simpa using this
    rw [quenchedOverlapLaw_def,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        hint2.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  rw [rescaledSusceptibility_eq_integral_sq hN J, hdist_int]

private lemma continuous_sum_univ {N : ℕ} {ι : Type*} [Fintype ι] {f : ι → Coupling N → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun J ↦ ∑ i : ι, f i J) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih

@[fun_prop]
theorem continuous_rescaledSusceptibility (N : ℕ) :
    Continuous (rescaledSusceptibility N) := by
  have hfun : rescaledSusceptibility N = fun J ↦
      (N : ℝ) ^ (-(1 / 3 : ℝ)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (replicaExpect N 1 J fun σ ↦ isingSpin (σ 0 i) * isingSpin (σ 0 j)) ^ 2) := by
    ext J; rw [rescaledSusceptibility_def, spinGlassSusceptibility_def]
  rw [hfun]
  exact continuous_const.mul (continuous_const.mul (continuous_sum_univ fun i ↦
    continuous_sum_univ fun j ↦ (continuous_replicaExpect N 1 _).pow 2))

/-- Law of the rescaled susceptibility $S_N^J$ under coupling marginal $\nu$. -/
noncomputable def rescaledSusceptibilityLawNu (N : ℕ) (ν : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ :=
  (iidDisorder N ν).map (rescaledSusceptibility N)

lemma rescaledSusceptibilityLawNu_coe (N : ℕ) (ν : ProbabilityMeasure ℝ) :
    ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)).map
        (rescaledSusceptibility N) := by
  rw [rescaledSusceptibilityLawNu, ProbabilityMeasure.toMeasure_map]

@[fun_prop]
lemma continuous_dist_diracZeroW2_sq :
    Continuous (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2) :=
  (continuous_id.dist continuous_const).pow 2

/-- Law of the limiting susceptibility $S_* = \int x^2 \, \mu_*(dx)$ when $\mu_* \sim \zeta_*$. -/
noncomputable def secondMomentLaw (ζ : WassersteinSpace 2 (WassersteinSpace 2 ℝ)) :
    ProbabilityMeasure ℝ :=
  (ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)).map
    (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2)

lemma secondMomentLaw_coe (ζ : WassersteinSpace 2 (WassersteinSpace 2 ℝ)) :
    ((secondMomentLaw ζ : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)).map
        (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2) := by
  rw [secondMomentLaw, ProbabilityMeasure.toMeasure_map]

theorem rescaledSusceptibilityLawNu_eq_secondMomentLaw {N : ℕ} (hN : 1 ≤ N)
    (ν : ProbabilityMeasure ℝ) :
    rescaledSusceptibilityLawNu N ν = secondMomentLaw (outerOverlapLawNu N ν) := by
  ext s hs
  rw [rescaledSusceptibilityLawNu_coe, secondMomentLaw_coe, outerOverlapLawNu_coe,
    Measure.map_map continuous_dist_diracZeroW2_sq.measurable
      (continuous_quenchedOverlapLaw N).measurable,
    Measure.map_apply (continuous_rescaledSusceptibility N).measurable hs,
    Measure.map_apply
      (continuous_dist_diracZeroW2_sq.comp (continuous_quenchedOverlapLaw N)).measurable hs]
  congr 1
  ext J
  simp [rescaledSusceptibility_eq_dist_sq hN J]

/-- Corollary 2: Susceptibility law and moments.
1. Under the Gaussian overlap convergence assumption `\label{eq:inputs}`, for any bounded
   symmetric variance-one coupling law $\nu$, $\mathrm{Law}_\nu(S_N^J)$ converges weakly and in
   $W_1$ to $\mathrm{Law}(S_*)$, and $\mathbb{E}_\nu[S_N^J] \to \mathbb{E}[S_*]$.
2. If in addition there exist $c > 0$, $M < \infty$, and $N_0 \ge 2$ such that
   $\sup_{N \ge N_0} \mathbb{E}_G\langle e^{c N^{1/3} |R_{12}|}\rangle \le M$
   (`\label{eq:exponential-input}` and finite-$N_0$ remark), then
   $\sup_{N \ge 2} \mathbb{E}_\nu \int e^{c|x|} \, \mu_N^J(dx) < \infty$, and for every finite
   $p \ge 1$,
   $W_p(\mathrm{Law}_\nu(S_N^J), \mathrm{Law}(S_*)) \to 0$ and
   $\mathbb{E}_\nu[(S_N^J)^p] \to \mathbb{E}[S_*^p] < \infty$. -/
theorem susceptibility_law_and_moments
    {ζ_star : WassersteinSpace 2 (WassersteinSpace 2 ℝ)}
    (h_input : Tendsto outerOverlapLawGaussian atTop (𝓝 ζ_star))
    {b : ℝ} {ν : ProbabilityMeasure ℝ} (hν : IsBoundedSymmetricUnitVar b ν) :
    (Tendsto (fun N ↦ rescaledSusceptibilityLawNu N ν) atTop (𝓝 (secondMomentLaw ζ_star)) ∧
      Tendsto
        (fun N ↦ ∫ s : ℝ, s
          ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ))
        atTop
        (𝓝 (∫ s : ℝ, s ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ))) ∧
      Tendsto
        (fun N ↦ wassersteinEDist 1
          ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)
          ((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ))
        atTop (𝓝 0)) ∧
    (∀ {c M : ℝ} {N₀ : ℕ}, 0 < c → 2 ≤ N₀ →
      (∀ N : ℕ, N₀ ≤ N →
        (∫ J : Coupling N, replicaExpect N 2 J
            (fun σ ↦ Real.exp (c * (N : ℝ) ^ (1 / 3 : ℝ) * |pSpinOverlap (σ 0) (σ 1)|))
            ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) ≤ M) →
      (∃ M' : ℝ, ∀ N : ℕ, 2 ≤ N →
        (∫ J : Coupling N,
            (∫ x : ℝ, Real.exp (c * |x|)
              ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ))
            ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) ≤ M') ∧
      (∀ {p : ℝ}, 1 ≤ p →
        Tendsto
          (fun N ↦ wassersteinEDist (ENNReal.ofReal p)
            ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)
            ((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ))
          atTop (𝓝 0) ∧
        Tendsto
          (fun N ↦ ∫ s : ℝ, s ^ p
            ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ))
          atTop
          (𝓝 (∫ s : ℝ, s ^ p
            ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ))))) := by
  have h_crit := critical_limit_transfer h_input hν
  have hcont_d2 : Continuous (fun μ : WassersteinSpace 2 ℝ ↦ dist μ diracZeroW2 ^ 2) :=
    continuous_dist_diracZeroW2_sq
  have hweak_star :
      Tendsto (fun N ↦ secondMomentLaw (outerOverlapLawNu N ν)) atTop
        (𝓝 (secondMomentLaw ζ_star)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hweak_outer : Tendsto
        (fun N ↦ (outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)))
        atTop (𝓝 (ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ))) :=
      (WassersteinSpace.continuous_toProbabilityMeasure.tendsto ζ_star).comp h_crit
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hweak_outer
    let f_comp : BoundedContinuousFunction (WassersteinSpace 2 ℝ) ℝ :=
      ⟨⟨fun μ ↦ f (dist μ diracZeroW2 ^ 2), f.continuous.comp hcont_d2⟩,
        2 * ‖f‖, fun μ₁ μ₂ ↦ by
          rw [Real.dist_eq]
          calc |f (dist μ₁ diracZeroW2 ^ 2) - f (dist μ₂ diracZeroW2 ^ 2)|
              ≤ |f (dist μ₁ diracZeroW2 ^ 2)| + |f (dist μ₂ diracZeroW2 ^ 2)| := abs_sub _ _
            _ ≤ ‖f‖ + ‖f‖ := add_le_add
                  ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _))
                  ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _))
            _ = 2 * ‖f‖ := by ring⟩
    have heq_f : ∀ ζ : WassersteinSpace 2 (WassersteinSpace 2 ℝ),
        (∫ s : ℝ, f s ∂((secondMomentLaw ζ : ProbabilityMeasure ℝ) : Measure ℝ)) =
        ∫ μ : WassersteinSpace 2 ℝ, f_comp μ
          ∂((ζ : ProbabilityMeasure (WassersteinSpace 2 ℝ)) : Measure (WassersteinSpace 2 ℝ)) :=
      fun ζ ↦ by
        rw [secondMomentLaw_coe, integral_map hcont_d2.measurable.aemeasurable
          f.continuous.aestronglyMeasurable]
        rfl
    simp_rw [heq_f]
    exact hweak_outer f_comp
  have hweak_S : Tendsto (fun N ↦ rescaledSusceptibilityLawNu N ν) atTop
      (𝓝 (secondMomentLaw ζ_star)) := by
    refine hweak_star.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (rescaledSusceptibilityLawNu_eq_secondMomentLaw hN ν).symm
  have hmean_S : Tendsto
      (fun N ↦ ∫ s : ℝ, s ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ))
      atTop (𝓝 (∫ s : ℝ, s ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ))) := by
    have h_outer_mom : Tendsto
        (fun N ↦ ∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
          ∂((outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)))
        atTop
        (𝓝 (∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
          ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)))) := by
      have hlim0 :=
        (WassersteinSpace.continuous_integral_dist_rpow
          (p := 2) diracZeroW2).continuousAt.tendsto.comp h_crit
      simpa only [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] using hlim0
    have h_star_eq :
        (∫ s : ℝ, s ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) =
        ∫ μ : WassersteinSpace 2 ℝ, dist μ diracZeroW2 ^ 2
          ∂((ζ_star : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
            Measure (WassersteinSpace 2 ℝ)) := by
      rw [secondMomentLaw_coe,
        integral_map (f := fun s : ℝ ↦ s) hcont_d2.measurable.aemeasurable
          aestronglyMeasurable_id]
    rw [h_star_eq]
    refine h_outer_mom.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [rescaledSusceptibilityLawNu_eq_secondMomentLaw hN ν, secondMomentLaw_coe,
      integral_map (f := fun s : ℝ ↦ s) hcont_d2.measurable.aemeasurable
        aestronglyMeasurable_id]
  have hW1_S : Tendsto
      (fun N ↦ wassersteinEDist 1
        ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)
        ((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ))
      atTop (𝓝 0) := by
    have h_nonneg_star : ∀ᵐ s : ℝ ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ),
        0 ≤ s := by
      rw [secondMomentLaw_coe,
        ae_map_iff hcont_d2.measurable.aemeasurable (measurableSet_Ici (a := (0 : ℝ)))]
      exact ae_of_all _ fun μ ↦ sq_nonneg _
    have hint_star : Integrable (fun s : ℝ ↦ s)
        ((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ) := by
      rw [secondMomentLaw_coe]
      refine integrable_map_measure (g := fun s : ℝ ↦ s)
        aestronglyMeasurable_id hcont_d2.aemeasurable |>.mpr ?_
      simpa [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] using
        (WassersteinSpace.integrable_dist_rpow (p := 2) ζ_star diracZeroW2)
    have h_eq_star :
        (∫⁻ s : ℝ, edist (0 : ℝ) s ^ (1 : ℝ≥0∞).toReal
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) =
        ENNReal.ofReal
          (∫ s : ℝ, s ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_star h_nonneg_star]
      refine lintegral_congr_ae ?_
      filter_upwards [h_nonneg_star] with s hs
      rw [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg hs]
    have h_lint : Tendsto
        (fun N ↦ ∫⁻ s : ℝ, edist (0 : ℝ) s ^ (1 : ℝ≥0∞).toReal
          ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ))
        atTop
        (𝓝 (∫⁻ s : ℝ, edist (0 : ℝ) s ^ (1 : ℝ≥0∞).toReal
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ))) := by
      have h_eq_N : ∀ N : ℕ,
          (∫⁻ s : ℝ, edist (0 : ℝ) s ^ (1 : ℝ≥0∞).toReal
            ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) =
          ENNReal.ofReal
            (∫ s : ℝ, s ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) :=
        fun N ↦ by
          have h_nonneg_N :
              ∀ᵐ s : ℝ ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ),
                0 ≤ s := by
            rw [rescaledSusceptibilityLawNu_coe,
              ae_map_iff (continuous_rescaledSusceptibility N).measurable.aemeasurable
                (measurableSet_Ici (a := (0 : ℝ)))]
            exact ae_of_all _ fun J ↦ rescaledSusceptibility_nonneg N J
          have hint_N : Integrable (fun s : ℝ ↦ s)
              ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
            rw [rescaledSusceptibilityLawNu_coe]
            refine integrable_map_measure (g := fun s : ℝ ↦ s)
              aestronglyMeasurable_id (continuous_rescaledSusceptibility N).aemeasurable |>.mpr ?_
            exact Integrable.of_bound
              (continuous_rescaledSusceptibility N).aestronglyMeasurable
              ((N : ℝ) ^ (2 / 3 : ℝ)) (ae_of_all _ fun J ↦ by
                dsimp only [Function.comp_def]
                rw [Real.norm_of_nonneg (rescaledSusceptibility_nonneg N J)]
                exact rescaledSusceptibility_le_rpow N J)
          rw [ofReal_integral_eq_lintegral_ofReal hint_N h_nonneg_N]
          refine lintegral_congr_ae ?_
          filter_upwards [h_nonneg_N] with s hs
          rw [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist, Real.dist_eq, zero_sub, abs_neg,
            abs_of_nonneg hs]
      simp_rw [h_eq_N, h_eq_star]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmean_S
    have h_fin_star1 :
        (∫⁻ s : ℝ, edist (0 : ℝ) s ^ (1 : ℝ≥0∞).toReal
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) ≠ ∞ := by
      rw [h_eq_star]
      exact ENNReal.ofReal_ne_top
    exact tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
      one_ne_zero ENNReal.one_ne_top hweak_S (0 : ℝ) h_fin_star1 h_lint
  refine ⟨⟨hweak_S, hmean_S, hW1_S⟩, ?_⟩
  intro c M N₀ hc hN₀ h_exp
  obtain ⟨_, L_2b, _, hL_2b_nonneg, _, hpos_2b⟩ := finite_volume_comparison 2 b
  let M_all : ℝ := max M (Real.exp (c * (N₀ : ℝ) ^ (1 / 3 : ℝ)))
  have hM_all : ∀ N : ℕ, 2 ≤ N →
      (∫ J : Coupling N, replicaExpect N 2 J
          (fun σ ↦ Real.exp (c * (N : ℝ) ^ (1 / 3 : ℝ) * |pSpinOverlap (σ 0) (σ 1)|))
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) ≤
        M_all := fun N hN ↦ by
    by_cases hge : N₀ ≤ N
    · exact (h_exp N hge).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      calc (∫ J : Coupling N, replicaExpect N 2 J
              (fun σ ↦ Real.exp (c * (N : ℝ) ^ (1 / 3 : ℝ) * |pSpinOverlap (σ 0) (σ 1)|))
              ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)))
          ≤ ∫ _ : Coupling N, Real.exp (c * (N₀ : ℝ) ^ (1 / 3 : ℝ))
              ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ replicaExpect_nonneg fun _ ↦
                Real.exp_nonneg _) (integrable_const _) (ae_of_all _ fun J ↦ ?_)
            calc replicaExpect N 2 J
                    (fun σ ↦ Real.exp (c * (N : ℝ) ^ (1 / 3 : ℝ) * |pSpinOverlap (σ 0) (σ 1)|))
                ≤ replicaExpect N 2 J (fun _ ↦ Real.exp (c * (N₀ : ℝ) ^ (1 / 3 : ℝ))) := by
                  refine replicaExpect_mono fun σ ↦ Real.exp_le_exp.mpr ?_
                  have hR : |pSpinOverlap (σ 0) (σ 1)| ≤ 1 := abs_pSpinOverlap_le_one (σ 0) (σ 1)
                  have hN_le : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N₀ : ℝ) ^ (1 / 3 : ℝ) :=
                    Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast le_of_not_ge hge)
                      (by norm_num)
                  calc c * (N : ℝ) ^ (1 / 3 : ℝ) * |pSpinOverlap (σ 0) (σ 1)|
                      ≤ c * (N : ℝ) ^ (1 / 3 : ℝ) * 1 :=
                        mul_le_mul_of_nonneg_left hR (by positivity)
                    _ = c * (N : ℝ) ^ (1 / 3 : ℝ) := mul_one _
                    _ ≤ c * (N₀ : ℝ) ^ (1 / 3 : ℝ) :=
                        mul_le_mul_of_nonneg_left hN_le hc.le
              _ = Real.exp (c * (N₀ : ℝ) ^ (1 / 3 : ℝ)) := replicaExpect_const N 2 J _
        _ = Real.exp (c * (N₀ : ℝ) ^ (1 / 3 : ℝ)) := by simp
  let M_exp : ℝ := Real.exp L_2b * M_all
  have hM_exp_pos : 0 < M_exp := by
    have : 0 < M_all := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    positivity
  have h_trans_exp : ∀ N : ℕ, 2 ≤ N →
      (∫ J : Coupling N,
          (∫ x : ℝ, Real.exp (c * |x|)
            ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ))
          ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) ≤
        M_exp := fun N hN ↦ by
    let A_exp : (Fin 2 → SpinConfig N) → ℝ :=
      fun σ ↦ Real.exp (c * (N : ℝ) ^ (1 / 3 : ℝ) * |pSpinOverlap (σ 0) (σ 1)|)
    have hrew : ∀ (μ_dis : ProbabilityMeasure (Coupling N)),
        (∫ J : Coupling N,
          (∫ x : ℝ, Real.exp (c * |x|)
            ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ))
          ∂((μ_dis : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) =
        ∫ J : Coupling N, replicaExpect N 2 J A_exp
          ∂((μ_dis : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := fun μ_dis ↦ by
      refine integral_congr_ae (ae_of_all _ fun J ↦ ?_)
      dsimp only [A_exp]
      rw [integral_quenchedOverlapMeasure]
      congr 1
      ext σ
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
      ring_nf
    rw [hrew (iidDisorder N ν)]
    have hpos := (hpos_2b hN hν (A := A_exp) (fun _ ↦ Real.exp_nonneg _)).2
    exact hpos.trans (mul_le_mul_of_nonneg_left (hM_all N hN) (Real.exp_nonneg _))
  have h_unif_mom : ∀ (k : ℝ), 1 ≤ k →
      ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ N : ℕ, 2 ≤ N →
        (∫ s : ℝ, s ^ k
          ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) ≤ C_k := by
    intro k hk
    let m : ℕ := ⌈2 * k⌉₊
    have hm_ge : 2 * k ≤ (m : ℝ) := Nat.le_ceil (2 * k)
    let C_k : ℝ := 1 + ((Nat.factorial m : ℝ) / c ^ m) * M_exp
    refine ⟨C_k, by positivity, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 2) hN
    rw [rescaledSusceptibilityLawNu_coe,
      integral_map (f := fun s : ℝ ↦ s ^ k)
        (continuous_rescaledSusceptibility N).measurable.aemeasurable
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ k)).aestronglyMeasurable)]
    have hint_qm : ∀ (J : Coupling N) (f : ℝ → ℝ),
        Integrable f ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) :=
      fun J f ↦ by
      rw [quenchedOverlapMeasure_def, ProbabilityMeasure.coe_mk]
      exact integrable_sum_measure
        (fun σ ↦ Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)
        Summable.of_finite
    have h_jensen : ∀ J : Coupling N,
        (rescaledSusceptibility N J) ^ k ≤
        ∫ x : ℝ, |x| ^ (2 * k)
          ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := fun J ↦ by
      rw [rescaledSusceptibility_eq_integral_sq hN1 J, quenchedOverlapLaw_def]
      set u : ℝ := ∫ x : ℝ, x ^ 2
        ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ)
      have hu_nonneg : 0 ≤ u := integral_nonneg fun _ ↦ sq_nonneg _
      rcases eq_or_lt_of_le hu_nonneg with hu0 | hu_pos
      · rw [← hu0, Real.zero_rpow (by linarith)]
        exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _
      · have h_lin : ∀ x : ℝ,
            u ^ k * (1 + k * (x ^ 2 / u - 1)) ≤ |x| ^ (2 * k) := fun x ↦ by
          have ht_nonneg : 0 ≤ x ^ 2 / u := div_nonneg (sq_nonneg x) hu_pos.le
          have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
          have hbern : 1 + k * (x ^ 2 / u - 1) ≤ (x ^ 2 / u) ^ k := by
            have hw1 : 0 ≤ 1 / k := by positivity
            have hw2 : 0 ≤ 1 - 1 / k := by
              have : 1 / k ≤ 1 := div_le_one_of_le₀ hk hk_pos.le
              linarith
            have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
              (Real.rpow_nonneg ht_nonneg k) zero_le_one (by ring)
            rw [← Real.rpow_mul ht_nonneg, mul_one_div_cancel hk_pos.ne', Real.rpow_one,
              Real.one_rpow, mul_one] at hy
            have hmul_k := mul_le_mul_of_nonneg_left hy hk_pos.le
            have hsimp : k * (1 / k * (x ^ 2 / u) ^ k + (1 - 1 / k) * 1) =
                (x ^ 2 / u) ^ k + (k - 1) := by
              field_simp [hk_pos.ne']
            linarith
          rw [Real.div_rpow (sq_nonneg x) hu_pos.le] at hbern
          have huk_pos : 0 < u ^ k := Real.rpow_pos_of_pos hu_pos k
          have hmul := mul_le_mul_of_nonneg_left hbern huk_pos.le
          rw [mul_div_cancel₀ _ huk_pos.ne'] at hmul
          have hx2k : (x ^ 2) ^ k = |x| ^ (2 * k) := by
            rw [← sq_abs, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
            norm_num
          rwa [hx2k] at hmul
        have h_int_lin :
            (∫ x : ℝ, u ^ k * (1 + k * (x ^ 2 / u - 1))
              ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ)) = u ^ k := by
          have hrew : ∀ x : ℝ,
              u ^ k * (1 + k * (x ^ 2 / u - 1)) =
              (u ^ k - u ^ k * k) + (u ^ k * k * u⁻¹) * x ^ 2 := fun x ↦ by
            rw [div_eq_mul_inv]; ring
          simp_rw [hrew]
          rw [integral_add (integrable_const _) ((hint_qm J _).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
          change (u ^ k - u ^ k * k) + u ^ k * k * u⁻¹ * u = u ^ k
          field_simp [hu_pos.ne']
          ring
        calc u ^ k
            = ∫ x : ℝ, u ^ k * (1 + k * (x ^ 2 / u - 1))
                ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) :=
              h_int_lin.symm
          _ ≤ ∫ x : ℝ, |x| ^ (2 * k)
                ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) :=
              integral_mono (hint_qm J _) (hint_qm J _) h_lin
    have h_pt_exp : ∀ x : ℝ,
        |x| ^ (2 * k) ≤ 1 + ((Nat.factorial m : ℝ) / c ^ m) * Real.exp (c * |x|) := fun x ↦ by
      have hx_pow : |x| ^ (2 * k) ≤ 1 + |x| ^ m := by
        rcases le_total |x| 1 with hx1 | hx1
        · calc |x| ^ (2 * k) ≤ (1 : ℝ) ^ (2 * k) :=
                Real.rpow_le_rpow (abs_nonneg x) hx1 (by linarith)
            _ = 1 := Real.one_rpow _
            _ ≤ 1 + |x| ^ m := le_add_of_nonneg_right (pow_nonneg (abs_nonneg x) m)
        · calc |x| ^ (2 * k) ≤ |x| ^ (m : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1 hm_ge
            _ = |x| ^ m := Real.rpow_natCast |x| m
            _ ≤ 1 + |x| ^ m := le_add_of_nonneg_left zero_le_one
      have hexp_m : (c * |x|) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (c * |x|) :=
        (Finset.single_le_sum (fun i _ ↦ by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
          (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
      have hfac_pos : (0 : ℝ) < Nat.factorial m := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hcm_pos : 0 < c ^ m := pow_pos hc m
      have hxm_le : |x| ^ m ≤ ((Nat.factorial m : ℝ) / c ^ m) * Real.exp (c * |x|) := by
        rw [div_le_iff₀ hfac_pos] at hexp_m
        calc |x| ^ m = ((c * |x|) ^ m) / c ^ m := by
              rw [mul_pow, mul_div_cancel_left₀ _ hcm_pos.ne']
          _ ≤ (Real.exp (c * |x|) * (Nat.factorial m : ℝ)) / c ^ m :=
              div_le_div_of_nonneg_right hexp_m hcm_pos.le
          _ = ((Nat.factorial m : ℝ) / c ^ m) * Real.exp (c * |x|) := by ring
      linarith
    have hint_J1 : Integrable (fun J : Coupling N ↦ (rescaledSusceptibility N J) ^ k)
        ((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) :=
      Integrable.of_bound
        ((continuous_rescaledSusceptibility N).rpow_const
          fun _ ↦ Or.inr (by linarith : 0 ≤ k)).aestronglyMeasurable
        (((N : ℝ) ^ (2 / 3 : ℝ)) ^ k) (ae_of_all _ fun J ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (rescaledSusceptibility_nonneg N J) _)]
          exact Real.rpow_le_rpow (rescaledSusceptibility_nonneg N J)
            (rescaledSusceptibility_le_rpow N J) (by linarith))
    have hint_J2 : Integrable
        (fun J : Coupling N ↦ ∫ x : ℝ, Real.exp (c * |x|)
          ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ))
        ((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
      have hrew_cont :
          (fun J : Coupling N ↦ ∫ x : ℝ, Real.exp (c * |x|)
            ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ)) =
          fun J : Coupling N ↦ replicaExpect N 2 J fun σ ↦
            Real.exp (c * |(N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)|) := by
        ext J; exact integral_quenchedOverlapMeasure N J _
      rw [hrew_cont]
      exact Integrable.of_bound (continuous_replicaExpect N 2 _).aestronglyMeasurable
        (obsSupNorm _) (ae_of_all _ fun J ↦ by
          rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N 2 J _)
    calc (∫ J : Coupling N, (rescaledSusceptibility N J) ^ k
            ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)))
        ≤ ∫ J : Coupling N,
            (1 + ((Nat.factorial m : ℝ) / c ^ m) *
              ∫ x : ℝ, Real.exp (c * |x|)
                ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ))
            ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
          refine integral_mono hint_J1 ((integrable_const 1).add (hint_J2.const_mul _)) fun J ↦ ?_
          refine (h_jensen J).trans ?_
          calc (∫ x : ℝ, |x| ^ (2 * k)
                  ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ))
              ≤ ∫ x : ℝ, (1 + ((Nat.factorial m : ℝ) / c ^ m) * Real.exp (c * |x|))
                  ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) :=
                integral_mono (hint_qm J _) ((integrable_const 1).add ((hint_qm J _).const_mul _))
                  h_pt_exp
            _ = 1 + ((Nat.factorial m : ℝ) / c ^ m) *
                  ∫ x : ℝ, Real.exp (c * |x|)
                    ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
                rw [integral_add (integrable_const 1) ((hint_qm J _).const_mul _),
                  integral_const, probReal_univ, one_smul, integral_const_mul]
      _ = 1 + ((Nat.factorial m : ℝ) / c ^ m) *
            ∫ J : Coupling N,
              (∫ x : ℝ, Real.exp (c * |x|)
                ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ))
              ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
          rw [integral_add (integrable_const 1) (hint_J2.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ 1 + ((Nat.factorial m : ℝ) / c ^ m) * M_exp := by
          gcongr
          exact h_trans_exp N hN
  refine ⟨⟨M_exp, h_trans_exp⟩, ?_⟩
  intro p hp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨C_p1, hCp1_nonneg, hCp1⟩ := h_unif_mom (p + 1) (by linarith)
  have h_nonneg_N : ∀ N : ℕ,
      ∀ᵐ s : ℝ ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ), 0 ≤ s := by
    intro N
    rw [rescaledSusceptibilityLawNu_coe,
      ae_map_iff (continuous_rescaledSusceptibility N).measurable.aemeasurable
        (measurableSet_Ici (a := (0 : ℝ)))]
    exact ae_of_all _ fun J ↦ rescaledSusceptibility_nonneg N J
  have h_nonneg_star :
      ∀ᵐ s : ℝ ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ), 0 ≤ s := by
    rw [secondMomentLaw_coe,
      ae_map_iff hcont_d2.measurable.aemeasurable (measurableSet_Ici (a := (0 : ℝ)))]
    exact ae_of_all _ fun μ ↦ sq_nonneg _
  have h_lint_p : Tendsto
      (fun N ↦ ∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
        ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ))
      atTop
      (𝓝 (∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
        ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ))) := by
    refine tendsto_lintegral_edist_rpow hp_pos hweak_S (0 : ℝ) ?_
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨1, eventually_of_mem (Ici_mem_atTop 2) fun N _ ↦ le_top⟩
    let ε_r : ℝ := ε.toReal
    have hε_r_pos : 0 < ε_r := ENNReal.toReal_pos hε.ne' hε_top.ne
    let R_val : ℝ := max 1 ((C_p1 + 1) / ε_r)
    have hR_pos : 0 < R_val := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    refine ⟨Real.toNNReal R_val, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hint_p1 : Integrable (fun s : ℝ ↦ s ^ (p + 1))
        ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
      rw [rescaledSusceptibilityLawNu_coe]
      refine integrable_map_measure (g := fun s : ℝ ↦ s ^ (p + 1))
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)).aestronglyMeasurable)
        (continuous_rescaledSusceptibility N).aemeasurable |>.mpr ?_
      exact Integrable.of_bound
        ((continuous_rescaledSusceptibility N).rpow_const
          fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)).aestronglyMeasurable
        (((N : ℝ) ^ (2 / 3 : ℝ)) ^ (p + 1)) (ae_of_all _ fun J ↦ by
          dsimp only [Function.comp_def]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (rescaledSusceptibility_nonneg N J) _)]
          exact Real.rpow_le_rpow (rescaledSusceptibility_nonneg N J)
            (rescaledSusceptibility_le_rpow N J) (by linarith))
    have hset_le :
        (∫⁻ s in {s : ℝ | Real.toNNReal R_val < nndist (0 : ℝ) s},
          edist (0 : ℝ) s ^ p
          ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) ≤
        ENNReal.ofReal
          (R_val⁻¹ * ∫ s : ℝ, s ^ (p + 1)
            ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) := by
      have hmeas_ball : MeasurableSet {s : ℝ | Real.toNNReal R_val < nndist (0 : ℝ) s} :=
        measurableSet_lt measurable_const (continuous_const.nndist continuous_id).measurable
      rw [← lintegral_indicator hmeas_ball]
      have hdom_lint :
          (∫⁻ s : ℝ,
            {s : ℝ | Real.toNNReal R_val < nndist (0 : ℝ) s}.indicator
              (fun s ↦ edist (0 : ℝ) s ^ p) s
            ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) ≤
          ∫⁻ s : ℝ, ENNReal.ofReal (R_val⁻¹ * s ^ (p + 1))
            ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [h_nonneg_N N] with s hs
        by_cases hmem : Real.toNNReal R_val < nndist (0 : ℝ) s
        · rw [Set.indicator_of_mem hmem, edist_dist, Real.dist_eq, zero_sub, abs_neg,
            abs_of_nonneg hs, ENNReal.ofReal_rpow_of_nonneg hs hp_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hR_lt : R_val < s := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal R_val hR_pos.le,
              coe_nndist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs] at hmem
            exact hmem
          have hp1_eq : s ^ (p + 1) = s ^ p * s := Real.rpow_add_one (by linarith) p
          calc R_val⁻¹ * s ^ (p + 1)
              = s ^ p * (s * R_val⁻¹) := by rw [hp1_eq]; ring
            _ ≥ s ^ p * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs p)
                rw [← div_eq_mul_inv, one_le_div hR_pos]
                exact hR_lt.le
            _ = s ^ p := mul_one _
        · rw [Set.indicator_of_notMem hmem]
          exact zero_le
      refine hdom_lint.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_p1.const_mul _)
        (by filter_upwards [h_nonneg_N N] with s hs
            exact mul_nonneg (inv_nonneg.mpr hR_pos.le) (Real.rpow_nonneg hs _)),
        integral_const_mul]
    calc (∫⁻ s in {s : ℝ | Real.toNNReal R_val < nndist (0 : ℝ) s},
            edist (0 : ℝ) s ^ p
            ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ))
        ≤ ENNReal.ofReal
            (R_val⁻¹ * ∫ s : ℝ, s ^ (p + 1)
              ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) := hset_le
      _ ≤ ENNReal.ofReal (R_val⁻¹ * C_p1) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hCp1 N hN) (inv_nonneg.mpr hR_pos.le))
      _ ≤ ENNReal.ofReal ε_r := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hR_ge : (C_p1 + 1) / ε_r ≤ R_val := le_max_right 1 _
          rw [inv_mul_eq_div, div_le_iff₀ hR_pos]
          have hmul := (div_le_iff₀ hε_r_pos).mp hR_ge
          linarith
      _ = ε := ENNReal.ofReal_toReal hε_top.ne
  have h_fin_star :
      (∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
        ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) ≠ ∞ := by
    have h_lim_le :
        (∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) ≤
        ENNReal.ofReal (C_p1 + 1) := by
      refine le_of_tendsto' h_lint_p fun N ↦ ?_
      by_cases hN2 : 2 ≤ N
      · have hint_p : Integrable (fun s : ℝ ↦ s ^ p)
            ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
          rw [rescaledSusceptibilityLawNu_coe]
          refine integrable_map_measure (g := fun s : ℝ ↦ s ^ p)
            ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable)
            (continuous_rescaledSusceptibility N).aemeasurable |>.mpr ?_
          exact Integrable.of_bound
            ((continuous_rescaledSusceptibility N).rpow_const
              fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
            (((N : ℝ) ^ (2 / 3 : ℝ)) ^ p) (ae_of_all _ fun J ↦ by
              dsimp only [Function.comp_def]
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (rescaledSusceptibility_nonneg N J) _)]
              exact Real.rpow_le_rpow (rescaledSusceptibility_nonneg N J)
                (rescaledSusceptibility_le_rpow N J) hp_pos.le)
        have hint_p1 : Integrable (fun s : ℝ ↦ s ^ (p + 1))
            ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
          rw [rescaledSusceptibilityLawNu_coe]
          refine integrable_map_measure (g := fun s : ℝ ↦ s ^ (p + 1))
            ((continuous_id.rpow_const
              fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)).aestronglyMeasurable)
            (continuous_rescaledSusceptibility N).aemeasurable |>.mpr ?_
          exact Integrable.of_bound
            ((continuous_rescaledSusceptibility N).rpow_const
              fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)).aestronglyMeasurable
            (((N : ℝ) ^ (2 / 3 : ℝ)) ^ (p + 1)) (ae_of_all _ fun J ↦ by
              dsimp only [Function.comp_def]
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (rescaledSusceptibility_nonneg N J) _)]
              exact Real.rpow_le_rpow (rescaledSusceptibility_nonneg N J)
                (rescaledSusceptibility_le_rpow N J) (by linarith))
        have h_lint_N :
            (∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
              ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) =
            ENNReal.ofReal
              (∫ s : ℝ, s ^ p
                ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_p
            (by filter_upwards [h_nonneg_N N] with s hs; exact Real.rpow_nonneg hs p)]
          refine lintegral_congr_ae ?_
          filter_upwards [h_nonneg_N N] with s hs
          rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs,
            ENNReal.ofReal_rpow_of_nonneg hs hp_pos.le]
        rw [h_lint_N]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (∫ s : ℝ, s ^ p
                ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ))
            ≤ ∫ s : ℝ, (1 + s ^ (p + 1))
                ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
              refine integral_mono_ae hint_p ((integrable_const 1).add hint_p1) ?_
              filter_upwards [h_nonneg_N N] with s hs
              rcases le_total s 1 with hs1 | hs1
              · calc s ^ p ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow hs hs1 hp_pos.le
                  _ = 1 := Real.one_rpow p
                  _ ≤ 1 + s ^ (p + 1) := le_add_of_nonneg_right (Real.rpow_nonneg hs _)
              · calc s ^ p ≤ s ^ (p + 1) :=
                      Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
                  _ ≤ 1 + s ^ (p + 1) := le_add_of_nonneg_left zero_le_one
          _ = 1 + ∫ s : ℝ, s ^ (p + 1)
                ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
              rw [integral_add (integrable_const 1) hint_p1, integral_const,
                probReal_univ, one_smul]
          _ ≤ 1 + C_p1 := add_le_add_right (hCp1 N hN2) 1
          _ = C_p1 + 1 := add_comm 1 C_p1
      · interval_cases N
        · have h0 : rescaledSusceptibility 0 = fun _ ↦ 0 := by
            ext J; simp [rescaledSusceptibility_def, spinGlassSusceptibility_def]
          rw [rescaledSusceptibilityLawNu_coe, h0,
            lintegral_map (measurable_edist_right.pow_const _) measurable_const]
          simp [ENNReal.zero_rpow_of_pos hp_pos]
        · have h1_le : ∀ J : Coupling 1, rescaledSusceptibility 1 J ≤ 1 := fun J ↦ by
            simpa using rescaledSusceptibility_le_rpow 1 J
          calc (∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
                  ∂((rescaledSusceptibilityLawNu 1 ν : ProbabilityMeasure ℝ) : Measure ℝ))
              = ∫⁻ J : Coupling 1, edist (0 : ℝ) (rescaledSusceptibility 1 J) ^ p
                  ∂((iidDisorder 1 ν : ProbabilityMeasure (Coupling 1)) :
                    Measure (Coupling 1)) := by
                rw [rescaledSusceptibilityLawNu_coe,
                  lintegral_map (measurable_edist_right.pow_const _)
                    (continuous_rescaledSusceptibility 1).measurable]
            _ ≤ ∫⁻ _ : Coupling 1, 1
                  ∂((iidDisorder 1 ν : ProbabilityMeasure (Coupling 1)) :
                    Measure (Coupling 1)) := by
                refine lintegral_mono fun J ↦ ?_
                rw [edist_dist, Real.dist_eq, zero_sub, abs_neg,
                  abs_of_nonneg (rescaledSusceptibility_nonneg 1 J),
                  ENNReal.ofReal_rpow_of_nonneg (rescaledSusceptibility_nonneg 1 J) hp_pos.le]
                calc ENNReal.ofReal (rescaledSusceptibility 1 J ^ p)
                    ≤ ENNReal.ofReal ((1 : ℝ) ^ p) :=
                      ENNReal.ofReal_le_ofReal
                        (Real.rpow_le_rpow (rescaledSusceptibility_nonneg 1 J)
                          (h1_le J) hp_pos.le)
                  _ = 1 := by simp [Real.one_rpow]
            _ = 1 := by simp
            _ ≤ ENNReal.ofReal (C_p1 + 1) := by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by linarith)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_lim_le
  refine ⟨?_, ?_⟩
  · have h_lint_eq :
        (fun N ↦ ∫⁻ s : ℝ, edist (0 : ℝ) s ^ (ENNReal.ofReal p).toReal
          ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ)) =
        fun N ↦ ∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
          ∂((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
      ext N; simp [ENNReal.toReal_ofReal hp_pos.le]
    have h_star_eq :
        (∫⁻ s : ℝ, edist (0 : ℝ) s ^ (ENNReal.ofReal p).toReal
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) =
        ∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ) := by
      simp [ENNReal.toReal_ofReal hp_pos.le]
    have h_fin_star' :
        (∫⁻ s : ℝ, edist (0 : ℝ) s ^ (ENNReal.ofReal p).toReal
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) ≠ ∞ := by
      rwa [h_star_eq]
    refine tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
      hp_ne_zero hp_ne_top hweak_S (0 : ℝ) h_fin_star' ?_
    rwa [h_lint_eq, h_star_eq]
  · have h_toReal := (ENNReal.continuousAt_toReal h_fin_star).tendsto.comp h_lint_p
    have h_star_toReal :
        (∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)).toReal =
        ∫ s : ℝ, s ^ p ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ) := by
      have hint_sp : Integrable (fun s : ℝ ↦ s ^ p)
          ((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ) := by
        refine ⟨(continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable, ?_⟩
        have h_eq :
            (∫⁻ s : ℝ, ‖s ^ p‖ₑ
              ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) =
            ∫⁻ s : ℝ, edist (0 : ℝ) s ^ p
              ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_nonneg_star] with s hs
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hs p),
            edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs,
            ENNReal.ofReal_rpow_of_nonneg hs hp_pos.le]
        change (∫⁻ s : ℝ, ‖s ^ p‖ₑ
          ∂((secondMomentLaw ζ_star : ProbabilityMeasure ℝ) : Measure ℝ)) < ∞
        rw [h_eq]
        exact lt_top_iff_ne_top.mpr h_fin_star
      rw [integral_eq_lintegral_of_nonneg_ae
        (by filter_upwards [h_nonneg_star] with s hs; exact Real.rpow_nonneg hs p)
        hint_sp.aestronglyMeasurable]
      refine congrArg ENNReal.toReal (lintegral_congr_ae ?_)
      filter_upwards [h_nonneg_star] with s hs
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs,
        ENNReal.ofReal_rpow_of_nonneg hs hp_pos.le]
    rw [h_star_toReal] at h_toReal
    refine h_toReal.congr fun N ↦ ?_
    have hint_p : Integrable (fun s : ℝ ↦ s ^ p)
        ((rescaledSusceptibilityLawNu N ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
      rw [rescaledSusceptibilityLawNu_coe]
      refine integrable_map_measure (g := fun s : ℝ ↦ s ^ p)
        ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable)
        (continuous_rescaledSusceptibility N).aemeasurable |>.mpr ?_
      exact Integrable.of_bound
        ((continuous_rescaledSusceptibility N).rpow_const
          fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
        (((N : ℝ) ^ (2 / 3 : ℝ)) ^ p) (ae_of_all _ fun J ↦ by
          dsimp only [Function.comp_def]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (rescaledSusceptibility_nonneg N J) _)]
          exact Real.rpow_le_rpow (rescaledSusceptibility_nonneg N J)
            (rescaledSusceptibility_le_rpow N J) hp_pos.le)
    rw [integral_eq_lintegral_of_nonneg_ae
      (by filter_upwards [h_nonneg_N N] with s hs; exact Real.rpow_nonneg hs p)
      hint_p.aestronglyMeasurable]
    refine congrArg ENNReal.toReal (lintegral_congr_ae ?_)
    filter_upwards [h_nonneg_N N] with s hs
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs,
      ENNReal.ofReal_rpow_of_nonneg hs hp_pos.le]

end Papers.arxiv_2609_14273
