module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.CentralPath
public import Papers.arxiv_2608_17830.IPMAlgorithm
public import Papers.arxiv_2608_17830.DecoupledBounds
public import PaperLib.Optimization.InteriorPoint.InfeasibleComplexity

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polynomial Convergence of the Infeasible IPM for Decoupled Inner Constraints (`A_I = 0`)

Formalization of Section 3.3.1 (Theorem 3.8 and Remark 3.9) and Appendix C completion for
Stefano Cipolla, Oliver Stein, and Alain Zemkoho, *A single loop method for quadratic minmax
optimization* (`arXiv:2608.17830`), building on `Papers.arxiv_2608_17830.DecoupledBounds`:

- **Minimum `O((n + m)⁻²)` stepsize & neighborhood preservation**: `minPolyStepsize`,
  `minPolyStepsize_pos`, `minPolyStepsize_le_one`, `minPolyStepsize_ge_div_sq`,
  `isAdmissibleAlphaNInf_of_le_minPolyStepsize`, `dualityMeasure_step_le_of_poly`,
  `IsAlg1StepNInfWithSigmaBound`, `residuals_eq_prod_of_alg1`, and `nuSeq_le_beta_ratio_of_alg1`.
- **Theorem 3.8 & Remark 3.9**:
  `polynomial_convergence_AI_eq_zero`, `polynomial_convergence_AI_eq_zero_of_lt_one`, and
  `residuals_le_of_dualityMeasure_le_eps`.
- **Non-vacuity & Erratum counterexamples**: `decoupledBoxTestProblem`,
  `exists_polynomial_convergence_witness`, `polyConv_sigmaMax_stall_counterexample`, and
  `polyConv_eps_ge_one_counterexample`.

## Formalization Notes

- In Algorithm 1 (`alg:ipm`) and Theorem 3.8 (`th:polynomial_conv`), taking `σ_k = σ_max` can yield
  `Δz^k ⬝ᵥ Δs^k > 0`, making the Armijo condition `(3.16)` fail for every `α > 0`, forcing
  `α_k = 0`, and stalling `μ^k = μ^0 > ε` (`polyConv_sigmaMax_stall_counterexample`); restricting
  to `σ_k ∈ [σ_min, σ_mid]` with `σ_mid < σ_max` and `ε < 1` (`polyConv_eps_ge_one_counterexample`)
  repairs the complexity guarantee.
-/

public section

open Matrix Set Optimization.InteriorPoint
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

/-! ### 4. Minimum `O((n + m)⁻²)` Stepsize, Neighborhood Preservation, and Residual Ratios -/

section StepsizeAndPreservation

/-- Minimum polynomial-complexity stepsize `α_min = O((n + m)⁻²)` preserving
`𝒩_{-∞}(γ̲, β)` and ensuring Armijo decrease when `σ_k ∈ [σ_min, σ_mid]` with
`σ_mid < σ_max`. -/
@[expose] noncomputable def minPolyStepsize
    (gammaUnder sigmaMin sigmaMid sigmaMax omega N : ℝ) : ℝ :=
  min (sigmaMin * (1 - gammaUnder) / (2 * (omega * N) ^ 2))
    (min ((sigmaMax - sigmaMid) / (omega * N) ^ 2) 1)

theorem minPolyStepsize_def (gammaUnder sigmaMin sigmaMid sigmaMax omega N : ℝ) :
    minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax omega N =
      min (sigmaMin * (1 - gammaUnder) / (2 * (omega * N) ^ 2))
        (min ((sigmaMax - sigmaMid) / (omega * N) ^ 2) 1) := rfl

theorem minPolyStepsize_pos {gammaUnder sigmaMin sigmaMid sigmaMax omega N : ℝ}
    (hγ1 : gammaUnder < 1) (hσMin : 0 < sigmaMin) (hσMax : sigmaMid < sigmaMax)
    (hω : 0 < omega) (hN : 0 < N) :
    0 < minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax omega N := by
  rw [minPolyStepsize_def]
  exact lt_min (div_pos (mul_pos hσMin (sub_pos.mpr hγ1)) (by positivity))
    (lt_min (div_pos (sub_pos.mpr hσMax) (sq_pos_of_pos (mul_pos hω hN))) zero_lt_one)

theorem minPolyStepsize_le_one (gammaUnder sigmaMin sigmaMid sigmaMax omega N : ℝ) :
    minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax omega N ≤ 1 := by
  rw [minPolyStepsize_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)

theorem minPolyStepsize_ge_div_sq {gammaUnder sigmaMin sigmaMid sigmaMax omega N : ℝ}
    (hN : 1 ≤ N) :
    min (sigmaMin * (1 - gammaUnder) / (2 * omega ^ 2))
        (min ((sigmaMax - sigmaMid) / omega ^ 2) 1) / N ^ 2 ≤
      minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax omega N := by
  have hN2_ge1 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hN2_pos : 0 < N ^ 2 := pow_pos (lt_of_lt_of_le zero_lt_one hN) 2
  rw [minPolyStepsize_def]
  refine le_min ?_ (le_min ?_ ?_)
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hN2_pos.le).trans_eq
      (by rw [div_div]; ring_nf)
  · exact (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      hN2_pos.le).trans_eq (by rw [div_div]; ring_nf)
  · exact (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      hN2_pos.le).trans (div_le_one_of_le₀ hN2_ge1 hN2_pos.le)

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma polyStep_comp_armijo_bounds
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    {gammaUnder sigmaMin sigma sigmaMid sigmaMax omega t : ℝ}
    (hγ0 : 0 < gammaUnder) (hγ1 : gammaUnder < 1) (hσMin : 0 < sigmaMin)
    (hσlo : sigmaMin ≤ sigma) (hσhi : sigma ≤ sigmaMid)
    (hω : 0 < omega) (hxs : ∀ k, 0 < z k ∧ 0 < s k)
    (hcomp_nbhd : ∀ k, gammaUnder * dualityMeasure z s ≤ z k * s k)
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds)
    (hdxds : ∀ k, |dz k * ds k| ≤ (omega * ((n + m : ℕ) : ℝ)) ^ 2 * dualityMeasure z s)
    (hdot : |dz ⬝ᵥ ds| ≤ (omega * ((n + m : ℕ) : ℝ)) ^ 2 * dualityMeasure z s)
    (ht0 : 0 ≤ t)
    (ht : t ≤ minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax omega ((n + m : ℕ) : ℝ)) :
    0 < dualityMeasure (z + t • dz) (s + t • ds) ∧
      (∀ k, gammaUnder * dualityMeasure (z + t • dz) (s + t • ds) ≤
        (z + t • dz) k * (s + t • ds) k) ∧
      IsArmijoStep sigmaMax z s dz ds t ∧
      (1 - t) * dualityMeasure z s ≤ dualityMeasure (z + t • dz) (s + t • ds) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  set N : ℝ := ((n + m : ℕ) : ℝ); set M2 : ℝ := omega * N; set μ := dualityMeasure z s
  have hμ_pos : 0 < μ := dualityMeasure_pos (fun k ↦ (hxs k).1) (fun k ↦ (hxs k).2)
  have hN_ge1 : (1 : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n)
      (Nat.le_add_right n m))
  have hN_pos : 0 < N := by linarith
  have hM2_pos : 0 < M2 := mul_pos hω hN_pos
  have ht_le_one : t ≤ 1 := ht.trans (minPolyStepsize_le_one _ _ _ _ _ _)
  rw [minPolyStepsize_def] at ht
  have ht1 := (le_div_iff₀ (by positivity : 0 < 2 * M2 ^ 2)).mp (ht.trans (min_le_left _ _))
  have ht2 := (le_div_iff₀ (sq_pos_of_pos hM2_pos)).mp
    (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hQavg : |(dz ⬝ᵥ ds) / N| ≤ M2 ^ 2 * μ := by
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    exact hdot.trans (le_mul_of_one_le_right (mul_nonneg (sq_nonneg M2) hμ_pos.le) hN_ge1)
  have hμ' := P.dualityMeasure_step hstep t
  change dualityMeasure (z + t • dz) (s + t • ds) =
    (1 + t * (sigma - 1)) * μ + t ^ 2 * ((dz ⬝ᵥ ds) / N) at hμ'
  have htM2_half : t * M2 ^ 2 ≤ sigma / 2 := by
    have := mul_le_mul hσlo (by linarith : 1 - gammaUnder ≤ 1)
      (sub_pos.mpr hγ1).le (hσMin.le.trans hσlo)
    linarith
  have hμ'_ge_half : (1 - t + t * (sigma / 2)) * μ ≤ dualityMeasure (z + t • dz) (s + t • ds) := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hQavg).1 (sq_nonneg t)
    have h2 : t ^ 2 * M2 ^ 2 * μ ≤ t * (sigma / 2) * μ := by
      calc t ^ 2 * M2 ^ 2 * μ = t * (t * M2 ^ 2) * μ := by ring
      _ ≤ t * (sigma / 2) * μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htM2_half ht0) hμ_pos.le
    rw [hμ']; linarith
  have hσ_pos : 0 < sigma := hσMin.trans_le hσlo
  have hμ'_pos : 0 < dualityMeasure (z + t • dz) (s + t • ds) := by
    rcases eq_or_lt_of_le ht_le_one with rfl | ht_lt
    · have : 0 < (1 - 1 + 1 * (sigma / 2)) * μ := by nlinarith
      linarith
    · exact lt_of_lt_of_le (mul_pos (by nlinarith) hμ_pos) hμ'_ge_half
  have hμ'_ge_lin : (1 - t) * μ ≤ dualityMeasure (z + t • dz) (s + t • ds) := by
    have : 0 ≤ t * (sigma / 2) * μ := by positivity
    linarith
  have hlower : ∀ k, gammaUnder * dualityMeasure (z + t • dz) (s + t • ds) ≤
      (z + t • dz) k * (s + t • ds) k := fun k ↦ by
    have hcoord := P.compl_prod_step hstep t k
    have htri : |dz k * ds k - gammaUnder * ((dz ⬝ᵥ ds) / N)| ≤
        |dz k * ds k| + gammaUnder * |(dz ⬝ᵥ ds) / N| := by
      simpa only [abs_mul, abs_of_pos hγ0] using
        abs_sub (dz k * ds k) (gammaUnder * ((dz ⬝ᵥ ds) / N))
    have hdiff_abs := htri.trans (add_le_add (hdxds k) (mul_le_mul_of_nonneg_left hQavg hγ0.le))
    have hquad_neg : -(2 * M2 ^ 2 * μ) ≤ dz k * ds k - gammaUnder * ((dz ⬝ᵥ ds) / N) := by
      have : gammaUnder * (M2 ^ 2 * μ) ≤ 1 * (M2 ^ 2 * μ) :=
        mul_le_mul_of_nonneg_right hγ1.le (by positivity)
      linarith [(abs_le.mp hdiff_abs).1]
    have ht2_bound : t ^ 2 * (2 * M2 ^ 2 * μ) ≤ (1 - gammaUnder) * t * sigma * μ := by
      have h1γ_nn : 0 ≤ 1 - gammaUnder := (sub_pos.mpr hγ1).le
      have hσ_mul : sigmaMin * (1 - gammaUnder) * μ ≤ (1 - gammaUnder) * sigma * μ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hμ_pos.le
      calc t ^ 2 * (2 * M2 ^ 2 * μ) = t * (t * (2 * M2 ^ 2) * μ) := by ring
      _ ≤ t * (sigmaMin * (1 - gammaUnder) * μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 hμ_pos.le) ht0
      _ ≤ t * ((1 - gammaUnder) * sigma * μ) := mul_le_mul_of_nonneg_left hσ_mul ht0
      _ = (1 - gammaUnder) * t * sigma * μ := by ring
    have hnbhd_low : 0 ≤ (1 - t) * (z k * s k - gammaUnder * μ) :=
      mul_nonneg (sub_nonneg.mpr ht_le_one) (sub_nonneg.mpr (hcomp_nbhd k))
    have hdiff_eq : (z + t • dz) k * (s + t • ds) k -
        gammaUnder * dualityMeasure (z + t • dz) (s + t • ds) =
        (1 - t) * (z k * s k - gammaUnder * μ) + (1 - gammaUnder) * t * sigma * μ +
          t ^ 2 * (dz k * ds k - gammaUnder * ((dz ⬝ᵥ ds) / N)) := by rw [hcoord, hμ']; ring
    have := mul_le_mul_of_nonneg_left hquad_neg (sq_nonneg t)
    linarith
  have harmijo : IsArmijoStep sigmaMax z s dz ds t := by
    rw [isArmijoStep_iff, hμ']
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hQavg).2 (sq_nonneg t)
    have h2 : t * (t * M2 ^ 2) * μ ≤ t * (sigmaMax - sigmaMid) * μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 ht0) hμ_pos.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith : sigma + (sigmaMax - sigmaMid) ≤ sigmaMax) hμ_pos.le) ht0
    nlinarith [show t * (t * M2 ^ 2) * μ = t ^ 2 * (M2 ^ 2 * μ) from by ring]
  exact ⟨hμ'_pos, hlower, harmijo, hμ'_ge_lin⟩

/-- Every stepsize `α ∈ [0, minPolyStepsize]` is admissible (`IsAdmissibleAlphaNInf`) when `A_I = 0`
and the Newton direction satisfies the `ω (n + m)` second-order bounds. -/
theorem isAdmissibleAlphaNInf_of_le_minPolyStepsize
    {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMin sigma sigmaMid sigmaMax omega α : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hγ0 : 0 < gammaUnder) (hγ1 : gammaUnder < 1) (hβ : 0 ≤ beta) (hmu0 : 0 < mu0)
    (hσMin : 0 < sigmaMin) (hσlo : sigmaMin ≤ sigma) (hσhi : sigma ≤ sigmaMid)
    (hω : 0 < omega)
    (hnbhd : P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 z lam s)
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds)
    (hdxds : ∀ k, |dz k * ds k| ≤ (omega * ((n + m : ℕ) : ℝ)) ^ 2 * dualityMeasure z s)
    (hdot : |dz ⬝ᵥ ds| ≤ (omega * ((n + m : ℕ) : ℝ)) ^ 2 * dualityMeasure z s)
    (hα0 : 0 ≤ α)
    (hα : α ≤ minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax omega ((n + m : ℕ) : ℝ)) :
    P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds α := by
  have hxs : ∀ k, 0 < z k ∧ 0 < s k := fun k ↦ ⟨hnbhd.1 k, hnbhd.2.1 k⟩
  have hmain := P.polyStep_comp_armijo_bounds hγ0 hγ1 hσMin hσlo hσhi hω hxs hnbhd.2.2.2
    hstep hdxds hdot hα0 hα
  have hα_le_one : α ≤ 1 := hα.trans (minPolyStepsize_le_one _ _ _ _ _ _)
  have hpos_all : ∀ k, 0 < (z + α • dz) k ∧ 0 < (s + α • ds) k := fun k ↦ by
    have hpos_z : 0 < (z + α • dz) k := by
      by_contra hle
      have hzle : (z + α • dz) k ≤ 0 := not_lt.mp hle
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzle
      have hdz_neg : dz k < 0 := by
        by_contra hdz0; linarith [(hxs k).1, mul_nonneg hα0 (not_lt.mp hdz0)]
      set t := -z k / dz k
      have ht0 : 0 ≤ t := (div_pos_of_neg_of_neg (neg_lt_zero.mpr (hxs k).1) hdz_neg).le
      have htα : t ≤ α := by
        simpa only [t, neg_div, div_neg] using
          (div_le_iff₀ (neg_pos.mpr hdz_neg)).mpr (by linarith : z k ≤ α * (-dz k))
      have hsub := P.polyStep_comp_armijo_bounds hγ0 hγ1 hσMin hσlo hσhi hω hxs hnbhd.2.2.2
        hstep hdxds hdot ht0 (htα.trans hα)
      have hzero : (z + t • dz) k = 0 := by
        simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := hdz_neg.ne; field_simp; ring
      have hprod := lt_of_lt_of_le (mul_pos hγ0 hsub.1) (hsub.2.1 k)
      rw [hzero, zero_mul] at hprod; exact lt_irrefl 0 hprod
    exact ⟨hpos_z, pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hγ0 hmain.1) (hmain.2.1 k))
      hpos_z.le⟩
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα_le_one
  have hres_eq : Sum.elim (P.residualB (z + α • dz))
      (P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds)) =
      (1 - α) • Sum.elim (P.residualB z) (P.residualC z lam s) := by
    rw [P.residualB_step hstep α, P.residualC_step hstep α]; ext (j | k) <;> rfl
  have hres_bd : vecNorm
      (Sum.elim (P.residualB (z + α • dz))
        (P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds))) ≤
      (Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta *
        dualityMeasure (z + α • dz) (s + α • ds) := by
    rw [hres_eq, vecNorm_smul, abs_of_nonneg h1α]
    have hcoeff_nn : 0 ≤ (Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hmu0.le) hβ
    calc (1 - α) * vecNorm (Sum.elim (P.residualB z) (P.residualC z lam s))
        ≤ (1 - α) * ((Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta *
            dualityMeasure z s) := mul_le_mul_of_nonneg_left hnbhd.2.2.1 h1α
      _ = ((Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta) *
          ((1 - α) * dualityMeasure z s) := by ring
      _ ≤ ((Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta) *
          dualityMeasure (z + α • dz) (s + α • ds) :=
          mul_le_mul_of_nonneg_left hmain.2.2.2 hcoeff_nn
  refine ⟨⟨hα0, hα_le_one⟩, ?_, hmain.2.2.1⟩
  rw [P.inNInfNbhd_iff]
  exact ⟨fun k ↦ (hpos_all k).1, fun k ↦ (hpos_all k).2, hres_bd, hmain.2.1⟩

private lemma maxAlphaNInf_eq_sSup {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ} :
    P.maxAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds =
      sSup {α | P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax
        z lam s dz dlam ds α} := rfl

/-- If `α₀` is admissible, then `α₀ ≤ maxAlphaNInf`. -/
theorem le_maxAlphaNInf_of_isAdmissibleAlphaNInf
    {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax α₀ : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hAdm : P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax
      z lam s dz dlam ds α₀) :
    α₀ ≤ P.maxAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds := by
  rw [P.maxAlphaNInf_eq_sSup]; exact le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hAdm

/-- One-step duality measure contraction `μ(α) ≤ (1 - (1 - σ_max) α_min) μ` whenever `α ≥ α_min`
satisfies the Armijo condition (`0 ≤ μ` and `σ_max ≤ 1`). -/
theorem dualityMeasure_step_le_of_poly
    {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax α αMin : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hσMax : sigmaMax ≤ 1) (hμ_nn : 0 ≤ dualityMeasure z s) (hαMin : αMin ≤ α)
    (hAdm : P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax
      z lam s dz dlam ds α) :
    dualityMeasure (z + α • dz) (s + α • ds) ≤
      (1 - (1 - sigmaMax) * αMin) * dualityMeasure z s := by
  have hArm := isArmijoStep_iff.mp hAdm.2.2
  have h1σ : 0 ≤ 1 - sigmaMax := sub_nonneg.mpr hσMax
  exact hArm.trans (mul_le_mul_of_nonneg_right (by nlinarith) hμ_nn)

/-- Algorithm 1 step relation with centering parameter restricted to `[σ_min, σ_mid]` (`σ_mid <
σ_max`), matching the polynomial-complexity regime of Theorem 3.8. -/
@[expose] def IsAlg1StepNInfWithSigmaBound (gammaUnder beta rB0Norm rC0Norm mu0 sigmaMin sigmaMid
    sigmaMax : ℝ) (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) (zNext : Fin n ⊕ Fin m → ℝ)
    (lamNext : Fin p ⊕ Fin q → ℝ) (sNext : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∃ sigma ∈ Set.Icc sigmaMin sigmaMid, ∃ dz dlam ds,
    P.IsIPMNewtonStep z lam s sigma dz dlam ds ∧
      let α := P.maxAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds
      P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax
        z lam s dz dlam ds α ∧
      zNext = z + α • dz ∧ lamNext = lam + α • dlam ∧ sNext = s + α • ds

theorem isAlg1StepNInfWithSigmaBound_iff {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMin sigmaMid
    sigmaMax : ℝ} {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {zNext : Fin n ⊕ Fin m → ℝ} {lamNext : Fin p ⊕ Fin q → ℝ} {sNext : Fin n ⊕ Fin m → ℝ} :
    P.IsAlg1StepNInfWithSigmaBound gammaUnder beta rB0Norm rC0Norm mu0 sigmaMin sigmaMid sigmaMax
      z lam s zNext lamNext sNext ↔
      ∃ sigma ∈ Set.Icc sigmaMin sigmaMid, ∃ dz dlam ds,
        P.IsIPMNewtonStep z lam s sigma dz dlam ds ∧
          let α := P.maxAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds
          P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax
            z lam s dz dlam ds α ∧
          zNext = z + α • dz ∧ lamNext = lam + α • dlam ∧ sNext = s + α • ds := Iff.rfl

theorem IsAlg1StepNInfWithSigmaBound.isAlg1StepNInf
    {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMin sigmaMid sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {zNext : Fin n ⊕ Fin m → ℝ} {lamNext : Fin p ⊕ Fin q → ℝ} {sNext : Fin n ⊕ Fin m → ℝ}
    (hMid : sigmaMid ≤ sigmaMax)
    (h : P.IsAlg1StepNInfWithSigmaBound gammaUnder beta rB0Norm rC0Norm mu0
      sigmaMin sigmaMid sigmaMax z lam s zNext lamNext sNext) :
    P.IsAlg1StepNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMin sigmaMax
      z lam s zNext lamNext sNext := by
  rcases h with ⟨σ, hσ, dz, dlam, ds, hNewt, hAdm, hz, hl, hs⟩
  exact ⟨σ, ⟨hσ.1, hσ.2.trans hMid⟩, dz, dlam, ds, hNewt, hAdm, hz, hl, hs⟩

/-- Along an Algorithm 1 trajectory, the primal-dual residuals scale as `(r_b^k, r_c^k) = ν_k
(r_b⁰, r_c⁰)` with `ν_k = ∏_{j < k} (1 - α_j) ∈ [0, 1]` and `ν_k ≤ β μ_k / μ₀`
(`MinMax.tex:2527-2530`). -/
theorem residuals_eq_prod_of_alg1
    {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {sSeq : ℕ → Fin n ⊕ Fin m → ℝ} {σSeq αSeq : ℕ → ℝ}
    {dzSeq : ℕ → Fin n ⊕ Fin m → ℝ} {dlamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {dsSeq : ℕ → Fin n ⊕ Fin m → ℝ}
    (hα : ∀ k, αSeq k ∈ Set.Icc 0 1)
    (hNewt : ∀ k, P.IsIPMNewtonStep (zSeq k) (lamSeq k) (sSeq k)
      (σSeq k) (dzSeq k) (dlamSeq k) (dsSeq k))
    (hzStep : ∀ k, zSeq (k + 1) = zSeq k + αSeq k • dzSeq k)
    (hlStep : ∀ k, lamSeq (k + 1) = lamSeq k + αSeq k • dlamSeq k)
    (hsStep : ∀ k, sSeq (k + 1) = sSeq k + αSeq k • dsSeq k) (k : ℕ) :
    let ν := ∏ j ∈ Finset.range k, (1 - αSeq j)
    ν ∈ Set.Icc 0 1 ∧
      P.residualB (zSeq k) = ν • P.residualB (zSeq 0) ∧
      P.residualC (zSeq k) (lamSeq k) (sSeq k) = ν • P.residualC (zSeq 0) (lamSeq 0) (sSeq 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨⟨hν0, hν1⟩, hB, hC⟩
    have hprod_eq : ∏ j ∈ Finset.range (k + 1), (1 - αSeq j) =
        (1 - αSeq k) * ∏ j ∈ Finset.range k, (1 - αSeq j) := by
      rw [Finset.prod_range_succ, mul_comm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hprod_eq]; exact mul_nonneg (sub_nonneg.mpr (hα k).2) hν0
    · rw [hprod_eq]; exact (mul_le_of_le_one_left hν0 (by linarith [(hα k).1])).trans hν1
    · rw [hzStep k, P.residualB_step (hNewt k) (αSeq k), hB, smul_smul, ← hprod_eq]
    · rw [hzStep k, hlStep k, hsStep k, P.residualC_step (hNewt k) (αSeq k), hC, smul_smul,
        ← hprod_eq]

/-- Residual ratio bound `ν_k ≤ β μ_k / μ₀` for Algorithm 1 when `A_I = 0`, handling both
infeasible (`0 < ‖(r_b⁰, r_c⁰)‖`) and feasible (`r_b⁰ = 0, r_c⁰ = 0`) initial points via
Lemma 3.8. -/
theorem nuSeq_le_beta_ratio_of_alg1 (hAI : P.AI = 0)
    {gammaUnder beta : ℝ} (hβ : 1 ≤ beta)
    {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {sSeq : ℕ → Fin n ⊕ Fin m → ℝ} {σSeq αSeq : ℕ → ℝ}
    {dzSeq : ℕ → Fin n ⊕ Fin m → ℝ} {dlamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {dsSeq : ℕ → Fin n ⊕ Fin m → ℝ}
    (hσ0 : ∀ k, 0 ≤ σSeq k) (hα : ∀ k, αSeq k ∈ Set.Icc 0 1)
    (hNewt : ∀ k, P.IsIPMNewtonStep (zSeq k) (lamSeq k) (sSeq k)
      (σSeq k) (dzSeq k) (dlamSeq k) (dsSeq k))
    (hzStep : ∀ k, zSeq (k + 1) = zSeq k + αSeq k • dzSeq k)
    (hlStep : ∀ k, lamSeq (k + 1) = lamSeq k + αSeq k • dlamSeq k)
    (hsStep : ∀ k, sSeq (k + 1) = sSeq k + αSeq k • dsSeq k)
    (hNbhd : ∀ k, P.InNInfNbhd gammaUnder beta
      (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
      (dualityMeasure (zSeq 0) (sSeq 0)) (zSeq k) (lamSeq k) (sSeq k)) (k : ℕ) :
    (∏ j ∈ Finset.range k, (1 - αSeq j)) ≤
      beta * (dualityMeasure (zSeq k) (sSeq k) / dualityMeasure (zSeq 0) (sSeq 0)) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  set rB0 := vecNorm (P.residualB (zSeq 0))
  set rC0 := vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0))
  set R0 := Real.sqrt (rB0 ^ 2 + rC0 ^ 2); set mu0 := dualityMeasure (zSeq 0) (sSeq 0)
  have hmu0_pos : 0 < mu0 := dualityMeasure_pos (hNbhd 0).1 (hNbhd 0).2.1
  by_cases hR0_pos : 0 < R0
  · obtain ⟨⟨hν0, _⟩, hB_eq, hC_eq⟩ := P.residuals_eq_prod_of_alg1 hα hNewt hzStep hlStep hsStep k
    set ν := ∏ j ∈ Finset.range k, (1 - αSeq j)
    have hSum_norm :
        vecNorm (Sum.elim (P.residualB (zSeq 0)) (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0))) =
          R0 := by rw [← Real.sqrt_sq (vecNorm_nonneg _), vecNorm_sumElim_sq]
    have hRes_elim : Sum.elim (P.residualB (zSeq k)) (P.residualC (zSeq k) (lamSeq k) (sSeq k)) =
        ν • Sum.elim (P.residualB (zSeq 0)) (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)) := by
      rw [hB_eq, hC_eq]; ext (j | i) <;> rfl
    have hLHS :
        vecNorm (Sum.elim (P.residualB (zSeq k)) (P.residualC (zSeq k) (lamSeq k) (sSeq k))) =
          ν * R0 := by rw [hRes_elim, vecNorm_smul, abs_of_nonneg hν0, hSum_norm]
    have hRHS := (hNbhd k).2.2.1; rw [hLHS] at hRHS
    exact le_of_mul_le_mul_left (hRHS.trans_eq (by ring) |>.trans_eq' (mul_comm ν R0)) hR0_pos
  · have hr_sq : rB0 ^ 2 + rC0 ^ 2 = 0 := by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2)
        (le_antisymm (not_lt.mp hR0_pos) (Real.sqrt_nonneg _))
      rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at hsq
    have hresB0 : P.residualB (zSeq 0) = 0 := vecNorm_eq_zero_iff.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg rC0]) (sq_nonneg rB0)))
    have hresC0 : P.residualC (zSeq 0) (lamSeq 0) (sSeq 0) = 0 := vecNorm_eq_zero_iff.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg rB0]) (sq_nonneg rC0)))
    have hμ_ge : ∀ t, (∏ j ∈ Finset.range t, (1 - αSeq j)) * mu0 ≤
        dualityMeasure (zSeq t) (sSeq t) := fun t ↦ by
      induction t with
      | zero => simp [mu0]
      | succ t ih =>
        obtain ⟨_, hBt, hCt⟩ := P.residuals_eq_prod_of_alg1 hα hNewt hzStep hlStep hsStep t
        have hNt := P.isIPMNewtonStep_iff.mp (hNewt t)
        have hdot_nn := P.dotProduct_nonneg_of_homog_of_AI_eq_zero hAI
          (by rw [hNt.2.1, hBt, hresB0, smul_zero, neg_zero])
          (by rw [hNt.1, hCt, hresC0, smul_zero, neg_zero])
        have hμ_step := P.dualityMeasure_step (hNewt t) (αSeq t)
        rw [← hzStep t, ← hsStep t] at hμ_step
        have hμt_nn := dualityMeasure_nonneg (fun j ↦ ((hNbhd t).1 j).le)
          (fun j ↦ ((hNbhd t).2.1 j).le)
        have h1 : 0 ≤ αSeq t * σSeq t * dualityMeasure (zSeq t) (sSeq t) :=
          mul_nonneg (mul_nonneg (hα t).1 (hσ0 t)) hμt_nn
        have h2 : 0 ≤ αSeq t ^ 2 * ((dzSeq t ⬝ᵥ dsSeq t) / ((n + m : ℕ) : ℝ)) :=
          mul_nonneg (sq_nonneg _) (div_nonneg hdot_nn (Nat.cast_nonneg _))
        have hstep_ge : (1 - αSeq t) * dualityMeasure (zSeq t) (sSeq t) ≤
            dualityMeasure (zSeq (t + 1)) (sSeq (t + 1)) := by
          linarith [show (1 + αSeq t * (σSeq t - 1)) * dualityMeasure (zSeq t) (sSeq t) =
            (1 - αSeq t) * dualityMeasure (zSeq t) (sSeq t) +
              αSeq t * σSeq t * dualityMeasure (zSeq t) (sSeq t) from by ring]
        rw [Finset.prod_range_succ]
        calc ((∏ j ∈ Finset.range t, (1 - αSeq j)) * (1 - αSeq t)) * mu0
            = (1 - αSeq t) * ((∏ j ∈ Finset.range t, (1 - αSeq j)) * mu0) := by ring
        _ ≤ (1 - αSeq t) * dualityMeasure (zSeq t) (sSeq t) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα t).2)
        _ ≤ dualityMeasure (zSeq (t + 1)) (sSeq (t + 1)) := hstep_ge
    have hμk_nn := dualityMeasure_nonneg (fun j ↦ ((hNbhd k).1 j).le)
      (fun j ↦ ((hNbhd k).2.1 j).le)
    exact ((le_div_iff₀ hmu0_pos).mpr (hμ_ge k)).trans
      (le_mul_of_one_le_left (div_nonneg hμk_nn hmu0_pos.le) hβ)

end StepsizeAndPreservation

/-! ### 5. Polynomial Convergence (Theorem 3.8) and Residual Bounds (Remark 3.9) -/

section Theorem38AndRemark39

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma alg1_geometric_contraction (hAI : P.AI = 0)
    {gammaUnder beta sigmaMin sigmaMid sigmaMax ζ : ℝ}
    {zStar sStar : Fin n ⊕ Fin m → ℝ} {lamStar : Fin p ⊕ Fin q → ℝ}
    {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {sSeq : ℕ → Fin n ⊕ Fin m → ℝ}
    (hγ0 : 0 < gammaUnder) (hγ1 : gammaUnder < 1) (hβ : 1 ≤ beta)
    (hσMin : 0 < sigmaMin) (hσMid : sigmaMin ≤ sigmaMid)
    (hσMax1 : sigmaMid < sigmaMax) (hσMax2 : sigmaMax < 1) (hζ : 0 < ζ)
    (hKKT : P.ipmHatF zStar lamStar sStar = 0)
    (hStar : ∀ k, 0 ≤ zStar k ∧ 0 ≤ sStar k)
    (hStarNorm : vecNorm (Sum.elim zStar sStar) ≤ ζ)
    (hz0 : zSeq 0 = fun _ ↦ ζ) (hlam0 : lamSeq 0 = 0) (hs0 : sSeq 0 = fun _ ↦ ζ)
    (hAlg : ∀ k, P.IsAlg1StepNInfWithSigmaBound gammaUnder beta
      (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
      (dualityMeasure (zSeq 0) (sSeq 0)) sigmaMin sigmaMid sigmaMax
      (zSeq k) (lamSeq k) (sSeq k) (zSeq (k + 1)) (lamSeq (k + 1)) (sSeq (k + 1))) :
    let ω := polyOmega gammaUnder beta
    let c0 := min (sigmaMin * (1 - gammaUnder) / (2 * ω ^ 2))
      (min ((sigmaMax - sigmaMid) / ω ^ 2) 1)
    let r := (1 - sigmaMax) * c0 / ((n + m : ℕ) : ℝ) ^ 2
    0 < r ∧ r < 1 ∧
      (∀ k, P.InNInfNbhd gammaUnder beta
        (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
        (dualityMeasure (zSeq 0) (sSeq 0)) (zSeq k) (lamSeq k) (sSeq k)) ∧
      ∀ k, dualityMeasure (zSeq (k + 1)) (sSeq (k + 1)) ≤
        (1 - r) * dualityMeasure (zSeq k) (sSeq k) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  set N : ℝ := ((n + m : ℕ) : ℝ)
  have hN_ge1 : (1 : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n)
      (Nat.le_add_right n m))
  set ω := polyOmega gammaUnder beta; have hω : 0 < ω := polyOmega_pos hγ0 (by linarith)
  set c0 := min (sigmaMin * (1 - gammaUnder) / (2 * ω ^ 2))
    (min ((sigmaMax - sigmaMid) / ω ^ 2) 1)
  have hc0_pos : 0 < c0 := lt_min (div_pos (mul_pos hσMin (sub_pos.mpr hγ1)) (by positivity))
    (lt_min (div_pos (sub_pos.mpr hσMax1) (sq_pos_of_pos hω)) zero_lt_one)
  have hc0_le1 : c0 ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_pos : 0 < (1 - sigmaMax) * c0 / N ^ 2 :=
    div_pos (mul_pos (sub_pos.mpr hσMax2) hc0_pos) (sq_pos_of_pos (by linarith))
  have hr_lt1 : (1 - sigmaMax) * c0 / N ^ 2 < 1 := by
    have hdiv : (1 - sigmaMax) * c0 / N ^ 2 ≤ (1 - sigmaMax) * c0 :=
      div_le_self (mul_nonneg (sub_pos.mpr hσMax2).le hc0_pos.le) (one_le_pow₀ hN_ge1)
    nlinarith
  choose σSeq hσSeq dzSeq dlamSeq dsSeq hNewt hAdm hzStep hlStep hsStep using hAlg
  let αSeq : ℕ → ℝ := fun k ↦ P.maxAlphaNInf gammaUnder beta
    (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
    (dualityMeasure (zSeq 0) (sSeq 0)) sigmaMax (zSeq k) (lamSeq k) (sSeq k)
    (dzSeq k) (dlamSeq k) (dsSeq k)
  have hNbhd : ∀ k, P.InNInfNbhd gammaUnder beta
      (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
      (dualityMeasure (zSeq 0) (sSeq 0)) (zSeq k) (lamSeq k) (sSeq k) := fun k ↦ by
    induction k with
    | zero =>
      rw [hz0, hlam0, hs0]
      refine P.inNInfNbhd_init (fun _ ↦ hζ) (fun _ ↦ hζ) hβ fun _ ↦ ?_
      rw [dualityMeasure_const]; nlinarith [sq_nonneg ζ]
    | succ k _ => rw [hzStep k, hlStep k, hsStep k]; exact (hAdm k).2.1
  refine ⟨hr_pos, hr_lt1, hNbhd, fun k ↦ ?_⟩
  have hα_mem : ∀ j, αSeq j ∈ Set.Icc 0 1 := fun j ↦ (hAdm j).1
  have hν_prop := P.residuals_eq_prod_of_alg1 hα_mem hNewt hzStep hlStep hsStep k
  have hν_rat := P.nuSeq_le_beta_ratio_of_alg1 hAI hβ
    (fun j ↦ hσMin.le.trans (hσSeq j).1) hα_mem hNewt hzStep hlStep hsStep hNbhd k
  rw [hz0, hlam0, hs0] at hν_prop
  rw [hz0, hs0] at hν_rat
  have hN2 := P.appendixC_N2_bound hAI (hNewt k) hν_prop.2.1 hν_prop.2.2 hKKT hζ hβ
    hγ0 hγ1.le (hσMin.le.trans (hσSeq k).1) ((hσSeq k).2.trans (hσMax1.le.trans hσMax2.le))
    hν_prop.1.1 hν_prop.1.2 hν_rat (fun j ↦ ⟨(hNbhd k).1 j, (hNbhd k).2.1 j⟩)
    (hNbhd k).2.2.2 hStar hStarNorm
  have hμ0_pos : 0 < dualityMeasure (zSeq 0) (sSeq 0) :=
    dualityMeasure_pos (hNbhd 0).1 (hNbhd 0).2.1
  have hαMin_le : minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax ω N ≤ αSeq k :=
    P.le_maxAlphaNInf_of_isAdmissibleAlphaNInf
      (P.isAdmissibleAlphaNInf_of_le_minPolyStepsize hγ0 hγ1 (by linarith) hμ0_pos
        hσMin (hσSeq k).1 (hσSeq k).2 hω (hNbhd k) (hNewt k) hN2.2.2.1 hN2.2.2.2
        (minPolyStepsize_pos hγ1 hσMin hσMax1 hω (by linarith)).le le_rfl)
  have hstep_le := P.dualityMeasure_step_le_of_poly hσMax2.le
    (dualityMeasure_nonneg (fun j ↦ ((hNbhd k).1 j).le) (fun j ↦ ((hNbhd k).2.1 j).le))
    hαMin_le (hAdm k)
  rw [← hzStep k, ← hsStep k] at hstep_le
  have hmin_ge : c0 / N ^ 2 ≤ minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax ω N :=
    minPolyStepsize_ge_div_sq hN_ge1
  have hμk_nn := dualityMeasure_nonneg (fun j ↦ ((hNbhd k).1 j).le) (fun j ↦ ((hNbhd k).2.1 j).le)
  have h1σ : 0 ≤ 1 - sigmaMax := (sub_pos.mpr hσMax2).le
  calc dualityMeasure (zSeq (k + 1)) (sSeq (k + 1))
      ≤ (1 - (1 - sigmaMax) * minPolyStepsize gammaUnder sigmaMin sigmaMid sigmaMax ω N) *
          dualityMeasure (zSeq k) (sSeq k) := hstep_le
    _ ≤ (1 - (1 - sigmaMax) * c0 / N ^ 2) * dualityMeasure (zSeq k) (sSeq k) :=
          mul_le_mul_of_nonneg_right
            (by nlinarith [show (1 - sigmaMax) * c0 / N ^ 2 = (1 - sigmaMax) * (c0 / N ^ 2) from
              by ring]) hμk_nn

/-- **Theorem 3.8 (`th:polynomial_conv`, `MinMax.tex:1653-1666`)**: when `A_I = 0`, for any
target accuracy `0 < ε ≤ 1 / 2` and box starting point `(z⁰, λ⁰, s⁰) = (ζ e, 0, ζ e)` with
`‖(z*, s*)‖₂ ≤ ζ` and `ζ² ≤ C / ε^κ`, Algorithm 1 with `σ_k ∈ [σ_min, σ_mid]`
(`σ_mid < σ_max < 1`) produces `μ^k ≤ ε` in `K ≤ M (n + m)² |log ε|` iterations, with `M > 0`
explicitly independent of `n, m, p, q, ζ, ε`. -/
theorem polynomial_convergence_AI_eq_zero
    {gammaUnder beta sigmaMin sigmaMid sigmaMax C kappa : ℝ}
    (hγ0 : 0 < gammaUnder) (hγ1 : gammaUnder < 1) (hβ : 1 ≤ beta)
    (hσMin : 0 < sigmaMin) (hσMid : sigmaMin ≤ sigmaMid)
    (hσMax1 : sigmaMid < sigmaMax) (hσMax2 : sigmaMax < 1) (hC : 0 < C) (hκ : 0 < kappa) :
    ∃ M > 0, ∀ {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q), P.AI = 0 →
      ∀ {eps ζ : ℝ} {zStar sStar : Fin n ⊕ Fin m → ℝ} {lamStar : Fin p ⊕ Fin q → ℝ}
        {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
        {sSeq : ℕ → Fin n ⊕ Fin m → ℝ},
        0 < eps → eps ≤ 1 / 2 → 0 < ζ →
        P.ipmHatF zStar lamStar sStar = 0 →
        (∀ k, 0 ≤ zStar k ∧ 0 ≤ sStar k) →
        vecNorm (Sum.elim zStar sStar) ≤ ζ →
        ζ ^ 2 ≤ C / eps ^ kappa →
        zSeq 0 = (fun _ ↦ ζ) → lamSeq 0 = 0 → sSeq 0 = (fun _ ↦ ζ) →
        (∀ k, P.IsAlg1StepNInfWithSigmaBound gammaUnder beta
          (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
          (dualityMeasure (zSeq 0) (sSeq 0)) sigmaMin sigmaMid sigmaMax
          (zSeq k) (lamSeq k) (sSeq k) (zSeq (k + 1)) (lamSeq (k + 1)) (sSeq (k + 1))) →
        ∃ K : ℕ, (K : ℝ) ≤ M * ((n + m : ℕ) : ℝ) ^ 2 * |Real.log eps| ∧
          ∀ k ≥ K, dualityMeasure (zSeq k) (sSeq k) ≤ eps := by
  let ω := polyOmega gammaUnder beta; have hω : 0 < ω := polyOmega_pos hγ0 (by linarith)
  let c0 := min (sigmaMin * (1 - gammaUnder) / (2 * ω ^ 2))
    (min ((sigmaMax - sigmaMid) / ω ^ 2) 1)
  have hc0_pos : 0 < c0 := lt_min (div_pos (mul_pos hσMin (sub_pos.mpr hγ1)) (by positivity))
    (lt_min (div_pos (sub_pos.mpr hσMax1) (sq_pos_of_pos hω)) zero_lt_one)
  let rUnit := (1 - sigmaMax) * c0; have hrUnit : 0 < rUnit := mul_pos (sub_pos.mpr hσMax2) hc0_pos
  let C' := max 1 C; have hC'_ge1 : 1 ≤ C' := le_max_left 1 C
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let κ' := kappa + Real.log C' / Real.log 2
  have hκ'_pos : 0 < κ' := by
    have : 0 ≤ Real.log C' / Real.log 2 := div_nonneg (Real.log_nonneg hC'_ge1) hlog2.le; linarith
  refine ⟨(κ' + 1) / rUnit + 1 / (rUnit * Real.log 2), by positivity, ?_⟩
  intro n m p q P hAI eps ζ zStar sStar lamStar zSeq lamSeq sSeq
    heps0 heps_half hζ hKKT hStar hStarNorm hζ_bd hz0 hlam0 hs0 hAlg
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have heps1 : eps < 1 := by linarith
  obtain ⟨hr0, hr1, _, hdecay⟩ := P.alg1_geometric_contraction hAI hγ0 hγ1 hβ hσMin hσMid
    hσMax1 hσMax2 hζ hKKT hStar hStarNorm hz0 hlam0 hs0 hAlg
  have habs_log : Real.log 2 ≤ |Real.log eps| := by
    rw [abs_of_neg (Real.log_neg heps0 heps1)]
    have h1 : Real.log eps ≤ Real.log (1 / 2) := Real.log_le_log heps0 heps_half
    rw [one_div, Real.log_inv] at h1; linarith
  have hμ0_le : dualityMeasure (zSeq 0) (sSeq 0) ≤ eps ^ (-κ') := by
    rw [hz0, hs0, dualityMeasure_const]
    have h1 : ζ ^ 2 ≤ C' * eps ^ (-kappa) := by
      rw [Real.rpow_neg heps0.le, ← div_eq_mul_inv]
      exact hζ_bd.trans (div_le_div_of_nonneg_right (le_max_right 1 C)
        (Real.rpow_pos_of_pos heps0 _).le)
    have h2 : C' ≤ eps ^ (-(Real.log C' / Real.log 2)) := by
      rw [Real.rpow_def_of_pos heps0]
      have hC'_pos : 0 < C' := lt_max_of_lt_right hC
      nth_rw 1 [← Real.exp_log hC'_pos]
      apply Real.exp_le_exp.mpr
      have hmul : (Real.log C' / Real.log 2) * Real.log 2 ≤
          (Real.log C' / Real.log 2) * (-Real.log eps) :=
        mul_le_mul_of_nonneg_left (by rwa [abs_of_neg (Real.log_neg heps0 heps1)] at habs_log)
          (div_nonneg (Real.log_nonneg hC'_ge1) hlog2.le)
      have hne : Real.log 2 ≠ 0 := hlog2.ne'
      have heq : (Real.log C' / Real.log 2) * Real.log 2 = Real.log C' := by field_simp
      linarith
    calc ζ ^ 2 ≤ C' * eps ^ (-kappa) := h1
      _ ≤ eps ^ (-(Real.log C' / Real.log 2)) * eps ^ (-kappa) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos heps0 _).le
      _ = eps ^ (-κ') := by rw [← Real.rpow_add heps0]; congr 1; dsimp only [κ']; ring
  set r := rUnit / ((n + m : ℕ) : ℝ) ^ 2
  let K := Nat.ceil (((κ' + 1) * |Real.log eps|) / r)
  refine ⟨K, ?_, fun k hk ↦
    armijo_geometric_iter_bound (μ := fun t ↦ dualityMeasure (zSeq t) (sSeq t))
      heps0 heps1 hr0 hr1 hμ0_le hdecay hk⟩
  have hN_ge1 : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n)
      (Nat.le_add_right n m))
  have hN2_ge1 : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ 2 := one_le_pow₀ hN_ge1
  have hK_lt : (K : ℝ) ≤ ((κ' + 1) * |Real.log eps|) / r + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hdiv_eq : ((κ' + 1) * |Real.log eps|) / r =
      ((κ' + 1) / rUnit) * ((n + m : ℕ) : ℝ) ^ 2 * |Real.log eps| := by
    dsimp only [r]; have := hrUnit.ne'; field_simp
  have h1_le : (1 : ℝ) ≤
      (1 / (rUnit * Real.log 2)) * ((n + m : ℕ) : ℝ) ^ 2 * |Real.log eps| := by
    have : 1 ≤ ((n + m : ℕ) : ℝ) ^ 2 * (|Real.log eps| / Real.log 2) := by
      have : 1 ≤ |Real.log eps| / Real.log 2 := (one_le_div hlog2).mpr habs_log; nlinarith
    calc (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ 2 * (|Real.log eps| / Real.log 2) := this
      _ ≤ (1 / rUnit) * (((n + m : ℕ) : ℝ) ^ 2 * (|Real.log eps| / Real.log 2)) := by
          have hc : c0 ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
          have hr : rUnit ≤ 1 := by nlinarith [sub_pos.mpr hσMax2]
          have : 1 ≤ 1 / rUnit := (one_le_div hrUnit).mpr hr
          nlinarith [sq_nonneg ((n + m : ℕ) : ℝ), div_nonneg (abs_nonneg (Real.log eps)) hlog2.le]
      _ = (1 / (rUnit * Real.log 2)) * ((n + m : ℕ) : ℝ) ^ 2 * |Real.log eps| := by
          have := hrUnit.ne'; have := hlog2.ne'; field_simp
  linarith [show (((κ' + 1) / rUnit + 1 / (rUnit * Real.log 2)) * ((n + m : ℕ) : ℝ) ^ 2 *
    |Real.log eps|) = ((κ' + 1) / rUnit) * ((n + m : ℕ) : ℝ) ^ 2 * |Real.log eps| +
      (1 / (rUnit * Real.log 2)) * ((n + m : ℕ) : ℝ) ^ 2 * |Real.log eps| from by ring]

/-- **Theorem 3.8 (`0 < ε < 1` form)**: extends `polynomial_convergence_AI_eq_zero` to every
`0 < ε < 1` with `K ≤ M₁ (n + m)² |log ε| + M₂ (n + m)²`. -/
theorem polynomial_convergence_AI_eq_zero_of_lt_one
    {gammaUnder beta sigmaMin sigmaMid sigmaMax C kappa : ℝ}
    (hγ0 : 0 < gammaUnder) (hγ1 : gammaUnder < 1) (hβ : 1 ≤ beta)
    (hσMin : 0 < sigmaMin) (hσMid : sigmaMin ≤ sigmaMid)
    (hσMax1 : sigmaMid < sigmaMax) (hσMax2 : sigmaMax < 1) (hC : 0 < C) (hκ : 0 < kappa) :
    ∃ M₁ > 0, ∃ M₂ > 0, ∀ {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q), P.AI = 0 →
      ∀ {eps ζ : ℝ} {zStar sStar : Fin n ⊕ Fin m → ℝ} {lamStar : Fin p ⊕ Fin q → ℝ}
        {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
        {sSeq : ℕ → Fin n ⊕ Fin m → ℝ},
        0 < eps → eps < 1 → 0 < ζ →
        P.ipmHatF zStar lamStar sStar = 0 →
        (∀ k, 0 ≤ zStar k ∧ 0 ≤ sStar k) →
        vecNorm (Sum.elim zStar sStar) ≤ ζ →
        ζ ^ 2 ≤ C / eps ^ kappa →
        zSeq 0 = (fun _ ↦ ζ) → lamSeq 0 = 0 → sSeq 0 = (fun _ ↦ ζ) →
        (∀ k, P.IsAlg1StepNInfWithSigmaBound gammaUnder beta
          (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
          (dualityMeasure (zSeq 0) (sSeq 0)) sigmaMin sigmaMid sigmaMax
          (zSeq k) (lamSeq k) (sSeq k) (zSeq (k + 1)) (lamSeq (k + 1)) (sSeq (k + 1))) →
        ∃ K : ℕ, (K : ℝ) ≤ M₁ * ((n + m : ℕ) : ℝ) ^ 2 * |Real.log eps| +
            M₂ * ((n + m : ℕ) : ℝ) ^ 2 ∧
          ∀ k ≥ K, dualityMeasure (zSeq k) (sSeq k) ≤ eps := by
  obtain ⟨M, hM, hMain⟩ := polynomial_convergence_AI_eq_zero hγ0 hγ1 hβ hσMin hσMid
    hσMax1 hσMax2 hC hκ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨M, hM, M * Real.log 2, mul_pos hM hlog2, ?_⟩
  intro n m p q P hAI eps ζ zStar sStar lamStar zSeq lamSeq sSeq
    heps0 heps1 hζ hKKT hStar hStarNorm hζ_bd hz0 hlam0 hs0 hAlg
  let eps' := min eps (1 / 2)
  have heps'0 : 0 < eps' := lt_min heps0 (by norm_num)
  have heps'1 : eps' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hζ_bd' : ζ ^ 2 ≤ C / eps' ^ kappa := hζ_bd.trans (div_le_div_of_nonneg_left hC.le
    (Real.rpow_pos_of_pos heps'0 _) (Real.rpow_le_rpow heps'0.le (min_le_left _ _) hκ.le))
  obtain ⟨K, hK_bd, hK_eps⟩ := hMain P hAI heps'0 (min_le_right _ _) hζ hKKT hStar hStarNorm
    hζ_bd' hz0 hlam0 hs0 hAlg
  have hlog_le : |Real.log eps'| ≤ |Real.log eps| + Real.log 2 := by
    rw [abs_of_neg (Real.log_neg heps'0 heps'1), abs_of_neg (Real.log_neg heps0 heps1)]
    rcases le_total eps (1 / 2) with hle | hge
    · simp only [eps', min_eq_left hle]; linarith
    · simp only [eps', min_eq_right hge, one_div, Real.log_inv, neg_neg]
      linarith [Real.log_neg heps0 heps1]
  refine ⟨K, hK_bd.trans ?_, fun k hk ↦ (hK_eps k hk).trans (min_le_left _ _)⟩
  have hN2_nn : (0 : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hM.le hN2_nn]

/-- **Remark 3.9 (`MinMax.tex:1668`)**: for any iterate `(z, λ, s) ∈ 𝒩_{-∞}(γ̲, β)` satisfying
`μ ≤ ε`, both primal and dual residuals satisfy `‖(r_b, r_c)‖ ≤ M_res ε` (`O(ε)`). -/
theorem residuals_le_of_dualityMeasure_le_eps
    {gammaUnder beta rB0Norm rC0Norm mu0 eps : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (hβ : 0 ≤ beta) (hmu0 : 0 < mu0)
    (hnbhd : P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 z lam s)
    (hμ : dualityMeasure z s ≤ eps) :
    vecNorm (Sum.elim (P.residualB z) (P.residualC z lam s)) ≤
        ((Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta) * eps ∧
      vecNorm (P.residualB z) ≤
        ((Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta) * eps ∧
      vecNorm (P.residualC z lam s) ≤
        ((Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta) * eps ∧
      z ⬝ᵥ s ≤ ((n + m : ℕ) : ℝ) * eps := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hcoeff_nn : 0 ≤ (Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hmu0.le) hβ
  have hsum := hnbhd.2.2.1.trans (mul_le_mul_of_nonneg_left hμ hcoeff_nn)
  refine ⟨hsum, (vecNorm_left_le_sumElim _ _).trans hsum,
    (vecNorm_right_le_sumElim _ _).trans hsum, ?_⟩
  have hN_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n) (Nat.le_add_right n m)
  rw [dualityMeasure_eq_div, div_le_iff₀ hN_pos] at hμ; linarith

end Theorem38AndRemark39

/-! ### 6. Non-Vacuity Witness and Erratum Counterexamples (`σ_k = σ_max` and `ε ≥ 1`) -/

section NonVacuityAndErrata

/-- Decoupled (`A_I = 0`) quadratic minmax problem on `ℝ² × ℝ²` used to instantiate Theorem 3.8
and witness the `σ_k = σ_max` and `ε ≥ 1` errata. -/
@[expose] noncomputable def decoupledBoxTestProblem : QuadraticMinMaxProblem 2 2 1 1 where
  Q11 := 1
  Q22 := 1
  Q12 := 0
  cx := 0
  cy := 0
  AO := !![1, 1]
  bO := fun _ ↦ 2
  AI := 0
  BI := !![1, 1]
  bI := fun _ ↦ 2
  Q11_posSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
    · simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  Q22_posSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
    · simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  p_lt_n := by decide
  q_lt_m := by decide
  nonempty_S := by
    intro _ _
    refine ⟨fun _ ↦ 1, ⟨funext fun i ↦ ?_, fun _ ↦ zero_le_one⟩, fun y' hy' ↦ ?_⟩
    · fin_cases i; simp [dotProduct, Fin.sum_univ_two]; norm_num
    · have hy_sum : y' 0 + y' 1 = 2 := by
        simpa [Matrix.zero_mulVec, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy'.1 0
      simp only [Matrix.zero_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
        mul_zero, zero_mul, add_zero]
      nlinarith [sq_nonneg (y' 0 - 1), sq_nonneg (y' 1 - 1)]

private lemma dbox_Q11 : decoupledBoxTestProblem.Q11 = 1 := rfl
private lemma dbox_Q22 : decoupledBoxTestProblem.Q22 = 1 := rfl
private lemma dbox_Q12 : decoupledBoxTestProblem.Q12 = 0 := rfl
private lemma dbox_cx : decoupledBoxTestProblem.cx = 0 := rfl
private lemma dbox_cy : decoupledBoxTestProblem.cy = 0 := rfl
private lemma dbox_AO : decoupledBoxTestProblem.AO = !![1, 1] := rfl
private lemma dbox_bO : decoupledBoxTestProblem.bO = fun _ ↦ 2 := rfl
private lemma dbox_AI : decoupledBoxTestProblem.AI = 0 := rfl
private lemma dbox_BI : decoupledBoxTestProblem.BI = !![1, 1] := rfl
private lemma dbox_bI : decoupledBoxTestProblem.bI = fun _ ↦ 2 := rfl

private lemma decoupledBox_init_newton_step (σ : ℝ) :
    decoupledBoxTestProblem.IsIPMNewtonStep (fun _ ↦ 2) 0 (fun _ ↦ 2) σ
      (fun _ ↦ -1) (Sum.elim (fun _ ↦ 2 * σ) (fun _ ↦ -2 * σ)) (fun _ ↦ 2 * σ - 1) := by
  have hμ : dualityMeasure (fun _ : Fin 2 ⊕ Fin 2 ↦ (2 : ℝ)) (fun _ ↦ 2) = 4 := by
    rw [dualityMeasure_const]; norm_num
  rw [decoupledBoxTestProblem.isIPMNewtonStep_iff]
  refine ⟨funext fun k ↦ ?_, funext fun j ↦ ?_, fun k ↦ ?_⟩
  · rcases k with i | i <;> fin_cases i <;>
      simp [hatQ_def, hatC_def, hatAT_def, residualC_def, dbox_Q11, dbox_Q22, dbox_Q12, dbox_cx,
        dbox_cy, dbox_AO, dbox_AI, dbox_BI, Matrix.fromBlocks_mulVec, mulVec, dotProduct] <;> ring
  · rcases j with i | i <;> fin_cases i <;>
      simp [jointA_def, jointB_def, residualB_def, dbox_AO, dbox_bO, dbox_AI, dbox_BI, dbox_bI,
        Matrix.fromBlocks_mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [hμ]; ring

private lemma decoupledBox_succ_newton_step (k : ℕ) :
    decoupledBoxTestProblem.IsIPMNewtonStep (fun _ ↦ 1)
      (Sum.elim (fun _ ↦ 2 / (2 : ℝ) ^ k - 1) (fun _ ↦ 1 - 2 / (2 : ℝ) ^ k))
      (fun _ ↦ 2 / (2 : ℝ) ^ k) (1 / 2)
      0 (Sum.elim (fun _ ↦ -(1 / (2 : ℝ) ^ k)) (fun _ ↦ 1 / (2 : ℝ) ^ k))
      (fun _ ↦ -(1 / (2 : ℝ) ^ k)) := by
  have hμ : dualityMeasure (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2 / (2 : ℝ) ^ k) =
      2 / (2 : ℝ) ^ k := by
    rw [dualityMeasure_eq_div, dotProduct]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [decoupledBoxTestProblem.isIPMNewtonStep_iff]
  refine ⟨funext fun u ↦ ?_, funext fun j ↦ ?_, fun u ↦ ?_⟩
  · rcases u with i | i <;> fin_cases i <;>
      simp [hatQ_def, hatC_def, hatAT_def, residualC_def, dbox_Q11, dbox_Q22, dbox_Q12, dbox_cx,
        dbox_cy, dbox_AO, dbox_AI, dbox_BI, Matrix.fromBlocks_mulVec, mulVec, dotProduct]
  · rcases j with i | i <;> fin_cases i <;>
      simp [jointA_def, jointB_def, residualB_def, dbox_AO, dbox_bO, dbox_AI, dbox_BI, dbox_bI,
        Matrix.fromBlocks_mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [hμ, Pi.zero_apply]; ring

private lemma decoupledBox_succ_residuals_zero (t : ℕ) :
    let P := decoupledBoxTestProblem
    let z1 : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 1
    let lam1 : Fin 1 ⊕ Fin 1 → ℝ :=
      Sum.elim (fun _ ↦ 2 / (2 : ℝ) ^ t - 1) (fun _ ↦ 1 - 2 / (2 : ℝ) ^ t)
    let s1 : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 2 / (2 : ℝ) ^ t
    P.residualB z1 = 0 ∧ P.residualC z1 lam1 s1 = 0 := by
  intro P z1 lam1 s1
  refine ⟨funext fun j ↦ ?_, funext fun u ↦ ?_⟩
  · rcases j with i | i <;> fin_cases i <;>
      simp [P, z1, residualB_def, jointA_def, jointB_def, dbox_AO, dbox_bO, dbox_AI, dbox_BI,
        dbox_bI, Matrix.fromBlocks_mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rcases u with i | i <;> fin_cases i <;>
      simp [P, z1, lam1, s1, residualC_def, hatQ_def, hatC_def, hatAT_def, dbox_Q11, dbox_Q22,
        dbox_Q12, dbox_cx, dbox_cy, dbox_AO, dbox_AI, dbox_BI, Matrix.fromBlocks_mulVec, mulVec,
        dotProduct]

private lemma maxAlphaNInf_eq_one_of_adm {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax : ℝ}
    {z : Fin 2 ⊕ Fin 2 → ℝ} {lam : Fin 1 ⊕ Fin 1 → ℝ} {s : Fin 2 ⊕ Fin 2 → ℝ}
    {dz : Fin 2 ⊕ Fin 2 → ℝ} {dlam : Fin 1 ⊕ Fin 1 → ℝ} {ds : Fin 2 ⊕ Fin 2 → ℝ}
    (hAdm : decoupledBoxTestProblem.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0
      sigmaMax z lam s dz dlam ds 1) :
    decoupledBoxTestProblem.maxAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax
      z lam s dz dlam ds = 1 :=
  le_antisymm (csSup_le ⟨1, hAdm⟩ fun _ h ↦ h.1.2)
    (decoupledBoxTestProblem.le_maxAlphaNInf_of_isAdmissibleAlphaNInf hAdm)

/-- **Non-vacuity witness for Theorem 3.8**: on `decoupledBoxTestProblem` (`A_I = 0`), starting at
`(2 e, 0, 2 e)` with `ζ = 2`, the closed-form Algorithm 1 trajectory with `σ_k = 1 / 2` and
`α_k = 1` satisfies every hypothesis of `polynomial_convergence_AI_eq_zero` and achieves
`μ^k = 4 / 2^k → 0`. -/
theorem exists_polynomial_convergence_witness :
    let P := decoupledBoxTestProblem
    ∃ (zStar sStar : Fin 2 ⊕ Fin 2 → ℝ) (lamStar : Fin 1 ⊕ Fin 1 → ℝ)
      (zSeq : ℕ → Fin 2 ⊕ Fin 2 → ℝ) (lamSeq : ℕ → Fin 1 ⊕ Fin 1 → ℝ)
      (sSeq : ℕ → Fin 2 ⊕ Fin 2 → ℝ),
      P.AI = 0 ∧ P.ipmHatF zStar lamStar sStar = 0 ∧
      (∀ k, 0 ≤ zStar k ∧ 0 ≤ sStar k) ∧
      vecNorm (Sum.elim zStar sStar) ≤ 2 ∧
      (∀ k, P.IsAlg1StepNInfWithSigmaBound (1 / 2) 1
        (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
        (dualityMeasure (zSeq 0) (sSeq 0)) (1 / 4) (1 / 2) (3 / 4)
        (zSeq k) (lamSeq k) (sSeq k) (zSeq (k + 1)) (lamSeq (k + 1)) (sSeq (k + 1))) ∧
      ∀ k, dualityMeasure (zSeq k) (sSeq k) = 4 / (2 : ℝ) ^ k := by
  let P := decoupledBoxTestProblem
  let zStar : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 1
  let lamStar : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
  let sStar : Fin 2 ⊕ Fin 2 → ℝ := 0
  let zSeq : ℕ → Fin 2 ⊕ Fin 2 → ℝ | 0 => fun _ ↦ 2 | _ + 1 => fun _ ↦ 1
  let lamSeq : ℕ → Fin 1 ⊕ Fin 1 → ℝ
    | 0 => 0
    | k + 1 => Sum.elim (fun _ ↦ 2 / (2 : ℝ) ^ k - 1) (fun _ ↦ 1 - 2 / (2 : ℝ) ^ k)
  let sSeq : ℕ → Fin 2 ⊕ Fin 2 → ℝ | 0 => fun _ ↦ 2 | k + 1 => fun _ ↦ 2 / (2 : ℝ) ^ k
  have hμSeq : ∀ k, dualityMeasure (zSeq k) (sSeq k) = 4 / (2 : ℝ) ^ k := fun k ↦ by
    cases k with
    | zero => rw [dualityMeasure_const]; norm_num
    | succ k =>
      rw [dualityMeasure_eq_div, dotProduct]
      simp only [zSeq, sSeq, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num; rw [pow_succ']; ring
  have hSuccNbhd : ∀ t, P.InNInfNbhd (1 / 2) 1
      (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
      (dualityMeasure (zSeq 0) (sSeq 0)) (zSeq (t + 1)) (lamSeq (t + 1)) (sSeq (t + 1)) :=
    fun t ↦ by
      rw [P.inNInfNbhd_iff, hμSeq (t + 1), hμSeq 0]
      have hres := decoupledBox_succ_residuals_zero t
      have hsum0 : Sum.elim (P.residualB (zSeq (t + 1)))
          (P.residualC (zSeq (t + 1)) (lamSeq (t + 1)) (sSeq (t + 1))) = 0 := by
        rw [hres.1, hres.2]; ext (j | u) <;> rfl
      rw [hsum0, vecNorm_zero]
      refine ⟨fun _ ↦ by simp [zSeq], fun _ ↦ by simp [sSeq], by positivity,
        fun _ ↦ ?_⟩
      dsimp only [zSeq, sSeq]; rw [pow_succ']
      have hpos : (0 : ℝ) < 2 / (2 : ℝ) ^ t := by positivity
      linarith [show (4 : ℝ) / (2 * (2 : ℝ) ^ t) = 2 / (2 : ℝ) ^ t by ring]
  refine ⟨zStar, sStar, lamStar, zSeq, lamSeq, sSeq, rfl, ?_, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    ?_, fun k ↦ ?_, hμSeq⟩
  · ext (k | j | k)
    · rcases k with i | i <;> fin_cases i <;>
        simp [ipmHatF_def, zStar, lamStar, sStar, hatQ_def, hatC_def, hatAT_def, dbox_Q11, dbox_Q22,
          dbox_Q12, dbox_cx, dbox_cy, dbox_AO, dbox_AI, dbox_BI, Matrix.fromBlocks_mulVec,
          Matrix.one_mulVec, mulVec, dotProduct]
    · rcases j with i | i <;> fin_cases i <;>
        simp [ipmHatF_def, zStar, jointA_def, jointB_def, dbox_AO, dbox_bO, dbox_AI, dbox_BI,
          dbox_bI, Matrix.fromBlocks_mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · simp [ipmHatF_def, sStar]
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [vecNorm_sq, dotProduct]
    simp only [zStar, sStar, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num
  · cases k with
    | zero =>
      let dz0 : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ -1
      let dlam0 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
      let ds0 : Fin 2 ⊕ Fin 2 → ℝ := 0
      have hz1 : zSeq 0 + (1 : ℝ) • dz0 = zSeq 1 := by ext u; dsimp [zSeq, dz0]; norm_num
      have hl1 : lamSeq 0 + (1 : ℝ) • dlam0 = lamSeq 1 := by
        ext (i | i) <;> dsimp [lamSeq, dlam0] <;> norm_num
      have hs1 : sSeq 0 + (1 : ℝ) • ds0 = sSeq 1 := by ext u; dsimp [sSeq, ds0]; norm_num
      have h1_adm : P.IsAdmissibleAlphaNInf (1 / 2) 1
          (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
          (dualityMeasure (zSeq 0) (sSeq 0)) (3 / 4) (zSeq 0) (lamSeq 0) (sSeq 0)
          dz0 dlam0 ds0 1 :=
        ⟨⟨zero_le_one, le_rfl⟩, by rw [hz1, hl1, hs1]; exact hSuccNbhd 0,
          by rw [isArmijoStep_iff, hz1, hs1, hμSeq 1, hμSeq 0]; norm_num⟩
      have hα_eq := maxAlphaNInf_eq_one_of_adm h1_adm
      refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, dz0, dlam0, ds0, ?_, ?_, ?_, ?_, ?_⟩
      · have hraw := decoupledBox_init_newton_step (1 / 2)
        have hdl : Sum.elim (fun _ : Fin 1 ↦ 2 * (1 / 2 : ℝ)) (fun _ : Fin 1 ↦ -2 * (1 / 2 : ℝ)) =
            dlam0 := by ext (i | i) <;> dsimp [dlam0] <;> norm_num
        have hds : (fun _ : Fin 2 ⊕ Fin 2 ↦ 2 * (1 / 2 : ℝ) - 1) = ds0 := by
          ext u; dsimp [ds0]; norm_num
        rw [hdl, hds] at hraw; exact hraw
      · rw [hα_eq]; exact h1_adm
      · rw [hα_eq, hz1]
      · rw [hα_eq, hl1]
      · rw [hα_eq, hs1]
    | succ k =>
      let dzk : Fin 2 ⊕ Fin 2 → ℝ := 0
      let dlamk : Fin 1 ⊕ Fin 1 → ℝ :=
        Sum.elim (fun _ ↦ -(1 / (2 : ℝ) ^ k)) (fun _ ↦ 1 / (2 : ℝ) ^ k)
      let dsk : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ -(1 / (2 : ℝ) ^ k)
      have hzk : zSeq (k + 1) + (1 : ℝ) • dzk = zSeq (k + 2) := by ext u; dsimp [zSeq, dzk]; ring
      have hlk : lamSeq (k + 1) + (1 : ℝ) • dlamk = lamSeq (k + 2) := by
        ext (i | i) <;> dsimp [lamSeq, dlamk] <;> rw [pow_succ'] <;> ring
      have hsk : sSeq (k + 1) + (1 : ℝ) • dsk = sSeq (k + 2) := by
        ext u; dsimp [sSeq, dsk]; rw [pow_succ']; ring
      have h1_adm : P.IsAdmissibleAlphaNInf (1 / 2) 1
          (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
          (dualityMeasure (zSeq 0) (sSeq 0)) (3 / 4) (zSeq (k + 1)) (lamSeq (k + 1)) (sSeq (k + 1))
          dzk dlamk dsk 1 :=
        ⟨⟨zero_le_one, le_rfl⟩, by rw [hzk, hlk, hsk]; exact hSuccNbhd (k + 1),
          by rw [isArmijoStep_iff, hzk, hsk, hμSeq (k + 2), hμSeq (k + 1), pow_succ']
             have hpos : (0 : ℝ) < 4 / (2 : ℝ) ^ (k + 1) := by positivity
             linarith [show (4 : ℝ) / (2 * (2 : ℝ) ^ (k + 1)) =
               (1 / 2) * (4 / (2 : ℝ) ^ (k + 1)) by ring]⟩
      have hα_eq := maxAlphaNInf_eq_one_of_adm h1_adm
      refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, dzk, dlamk, dsk,
        decoupledBox_succ_newton_step k, ?_, ?_, ?_, ?_⟩
      · rw [hα_eq]; exact h1_adm
      · rw [hα_eq, hzk]
      · rw [hα_eq, hlk]
      · rw [hα_eq, hsk]

/-- **Erratum counterexample (`σ_k = σ_max` stalling)**: on `decoupledBoxTestProblem` (`A_I = 0`)
starting at `(2 e, 0, 2 e)`, choosing `σ_k = σ_max = 1 / 4` gives `Δz^k ⬝ᵥ Δs^k = 2 > 0`, so the
Armijo condition `(3.16)` fails for every `α > 0`, forcing `maxAlphaNInf = 0` and stalling
`μ^k = 4 > ε` for all `k`. -/
theorem polyConv_sigmaMax_stall_counterexample :
    let P := decoupledBoxTestProblem
    ∃ (zSeq : ℕ → Fin 2 ⊕ Fin 2 → ℝ) (lamSeq : ℕ → Fin 1 ⊕ Fin 1 → ℝ)
      (sSeq : ℕ → Fin 2 ⊕ Fin 2 → ℝ),
      P.AI = 0 ∧
      (∀ k, P.IsAlg1StepNInf (1 / 2) 1
        (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
        (dualityMeasure (zSeq 0) (sSeq 0)) (1 / 8) (1 / 4)
        (zSeq k) (lamSeq k) (sSeq k) (zSeq (k + 1)) (lamSeq (k + 1)) (sSeq (k + 1))) ∧
      ∀ k, (1 / 2 : ℝ) < dualityMeasure (zSeq k) (sSeq k) := by
  let P := decoupledBoxTestProblem
  let z0 : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 2
  let lam0 : Fin 1 ⊕ Fin 1 → ℝ := 0
  let s0 : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 2
  let dz : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ -1
  let dlam : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ -1 / 2)
  let ds : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ -1 / 2
  have hμ0 : dualityMeasure z0 s0 = 4 := by rw [dualityMeasure_const]; norm_num
  have hnbhd0 : P.InNInfNbhd (1 / 2) 1
      (vecNorm (P.residualB z0)) (vecNorm (P.residualC z0 lam0 s0))
      (dualityMeasure z0 s0) z0 lam0 s0 := by
    refine P.inNInfNbhd_init (fun _ ↦ zero_lt_two) (fun _ ↦ zero_lt_two) le_rfl fun _ ↦ ?_
    rw [hμ0]; norm_num
  have hNewt : P.IsIPMNewtonStep z0 lam0 s0 (1 / 4) dz dlam ds := by
    have hraw := decoupledBox_init_newton_step (1 / 4)
    have hdl : Sum.elim (fun _ : Fin 1 ↦ 2 * (1 / 4 : ℝ)) (fun _ : Fin 1 ↦ -2 * (1 / 4 : ℝ)) =
        dlam := by ext (i | i) <;> dsimp [dlam] <;> norm_num
    have hds : (fun _ : Fin 2 ⊕ Fin 2 ↦ 2 * (1 / 4 : ℝ) - 1) = ds := by
      ext u; dsimp [ds]; norm_num
    rw [hdl, hds] at hraw; exact hraw
  have hdot : dz ⬝ᵥ ds = 2 := by
    simp only [dz, ds, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hno_pos_α : ∀ α, P.IsAdmissibleAlphaNInf (1 / 2) 1
      (vecNorm (P.residualB z0)) (vecNorm (P.residualC z0 lam0 s0))
      (dualityMeasure z0 s0) (1 / 4) z0 lam0 s0 dz dlam ds α → α ≤ 0 := fun α hAdm ↦ by
    have harm := isArmijoStep_iff.mp hAdm.2.2
    have hstep := P.dualityMeasure_step hNewt α
    rw [hstep, hμ0, hdot] at harm
    by_contra hpos
    have : 0 < (1 / 2 : ℝ) * α ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (not_le.mp hpos))
    linarith
  have h0_adm := P.isAdmissibleAlphaNInf_zero (sigmaMax := 1 / 4) dz dlam ds hnbhd0
  have hα_zero : P.maxAlphaNInf (1 / 2) 1
      (vecNorm (P.residualB z0)) (vecNorm (P.residualC z0 lam0 s0))
      (dualityMeasure z0 s0) (1 / 4) z0 lam0 s0 dz dlam ds = 0 :=
    le_antisymm (csSup_le ⟨0, h0_adm⟩ hno_pos_α) (P.le_maxAlphaNInf_of_isAdmissibleAlphaNInf h0_adm)
  refine ⟨fun _ ↦ z0, fun _ ↦ lam0, fun _ ↦ s0, rfl, fun _ ↦ ?_, fun _ ↦ by rw [hμ0]; norm_num⟩
  refine ⟨1 / 4, ⟨by norm_num, le_rfl⟩, dz, dlam, ds, hNewt, ?_, ?_, ?_, ?_⟩
  · rw [hα_zero]; exact h0_adm
  · rw [hα_zero, zero_smul, add_zero]
  · rw [hα_zero, zero_smul, add_zero]
  · rw [hα_zero, zero_smul, add_zero]

/-- **Erratum counterexample (`ε ≥ 1`)**: when `ε = 1` (violating `ε < 1`), `|log ε| = 0`, so
any bound `K ≤ M (n + m)² |log ε|` forces `K = 0` while `μ^0 = 4 > ε`. -/
theorem polyConv_eps_ge_one_counterexample (M : ℝ) :
    let P := decoupledBoxTestProblem
    ∃ (zStar sStar : Fin 2 ⊕ Fin 2 → ℝ) (lamStar : Fin 1 ⊕ Fin 1 → ℝ)
      (zSeq : ℕ → Fin 2 ⊕ Fin 2 → ℝ) (lamSeq : ℕ → Fin 1 ⊕ Fin 1 → ℝ)
      (sSeq : ℕ → Fin 2 ⊕ Fin 2 → ℝ),
      P.AI = 0 ∧ P.ipmHatF zStar lamStar sStar = 0 ∧
      (∀ k, 0 ≤ zStar k ∧ 0 ≤ sStar k) ∧
      vecNorm (Sum.elim zStar sStar) ≤ 2 ∧
      (∀ k, P.IsAlg1StepNInfWithSigmaBound (1 / 2) 1
        (vecNorm (P.residualB (zSeq 0))) (vecNorm (P.residualC (zSeq 0) (lamSeq 0) (sSeq 0)))
        (dualityMeasure (zSeq 0) (sSeq 0)) (1 / 4) (1 / 2) (3 / 4)
        (zSeq k) (lamSeq k) (sSeq k) (zSeq (k + 1)) (lamSeq (k + 1)) (sSeq (k + 1))) ∧
      ¬ ∃ K : ℕ, (K : ℝ) ≤ M * ((2 + 2 : ℕ) : ℝ) ^ 2 * |Real.log 1| ∧
        ∀ k ≥ K, dualityMeasure (zSeq k) (sSeq k) ≤ 1 := by
  obtain ⟨zStar, sStar, lamStar, zSeq, lamSeq, sSeq, hAI, hKKT, hStar, hNorm, hAlg, hμ⟩ :=
    exists_polynomial_convergence_witness
  refine ⟨zStar, sStar, lamStar, zSeq, lamSeq, sSeq, hAI, hKKT, hStar, hNorm, hAlg, ?_⟩
  rintro ⟨K, hK_le, hK_eps⟩
  rw [Real.log_one, abs_zero, mul_zero] at hK_le
  have h0 := hK_eps 0 (by have := Nat.cast_nonpos.mp hK_le; omega)
  rw [hμ 0] at h0; norm_num at h0

end NonVacuityAndErrata

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
