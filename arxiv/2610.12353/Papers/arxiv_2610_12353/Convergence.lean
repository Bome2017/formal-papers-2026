module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Parham Oveissi and Ankit Goel, "Asymptotically Vanishing Excitation Without Loss of Parameter
Convergence", arXiv:2610.12353 (v1), https://arxiv.org/abs/2610.12353. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.MartingaleNoise
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2610_12353.Stochastic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Almost-Sure Convergence under Self-Regulating Excitation and Numerical Benchmarks

This module proves the main convergence theorem (Theorem `\label{thm:self_regulating}`), the
superlinear-exponent ratio reversal of Example `\label{ex:beta_sweep}`, the complete third-order
LTI joint witness from Example `\label{ex:three_case}` on an explicit infinite Rademacher product
probability space, and a stable second-order non-minimal counterexample illustrating the necessity
of the coprimality (minimality) hypothesis in Proposition `\label{prop:information_bound}` and
Theorem `\label{thm:self_regulating}`.

## Main declarations

* `Papers.«arxiv-2610.12353».SISOPlant.selfRegulating_convergence`:
  **Theorem `\label{thm:self_regulating}`** — under the hypotheses of
  Proposition `\label{prop:information_bound}`, almost surely:
  1. $\sigma_k \to 0$,
  2. $p_k = \lambda_{\max}(P_k) \to 0$,
  3. $\lambda_{\min}(\mathcal{F}_k) \to \infty$,
  4. $\hat\theta_k \to \theta$,
  5. $\sigma_k / p_k \to \infty$.
* `Papers.«arxiv-2610.12353».selfRegulatingSigma_div_tendsto_zero_of_one_lt`:
  **Example `\label{ex:beta_sweep}`** sharpness — when $\beta > 1$ (such as $\beta = 1.2$ or
  $\beta = 1.8$) and $p_k \to 0$ with $p_k > 0$, the amplitude-to-covariance ratio satisfies
  $\sigma_k / p_k = (\sigma_0 / p_0^\beta) p_k^{\beta - 1} \to 0$, reversing the $\beta < 1$
  divergence.
* `Papers.«arxiv-2610.12353».exampleThreeCasePlant`,
  `Papers.«arxiv-2610.12353».exampleThreeCasePlant_isStable`,
  `Papers.«arxiv-2610.12353».exampleThreeCasePlant_isMinimal`,
  `Papers.«arxiv-2610.12353».exists_exampleThreeCase_selfRegulating_model`:
  **Example `\label{ex:three_case}`** — constructs the third-order plant
  $$G(q) = \frac{0.5 q^2 - 0.2 q + 0.1}{q^3 - 0.8 q^2 - 0.03 q + 0.09}$$
  with poles at $0.5, 0.6, -0.3$, nominal two-tone multisine input
  $\bar u_k = \sin(0.3 k) + \sin(0.75 k + 0.4)$, initial covariance $P_0 = 10 I_6$,
  $\sigma_0 = 0.5$, $\beta = 0.8$, and an explicit infinite Rademacher product probability space
  satisfying all hypotheses and almost-sure convergence conclusions of
  Proposition `\label{prop:information_bound}` and Theorem `\label{thm:self_regulating}`.
* `Papers.«arxiv-2610.12353».exists_nonminimal_counterexample`:
  compiled-source discrepancy counterexample on a stable second-order plant with a pole-zero
  cancellation at $q = 1/2$, showing that without `SISOPlant.IsMinimal`, the conclusions of
  Proposition `\label{prop:information_bound}` and Theorem `\label{thm:self_regulating}` fail on
  every sample path.

## Source correspondence

Corresponds to `2026_09_13_main.tex`:
* Theorem `\label{thm:self_regulating}` and Appendix `\label{proof:self_regulating}`:
  `Papers.«arxiv-2610.12353».SISOPlant.selfRegulating_convergence`.
* Section V, Example `\label{ex:three_case}`: `Papers.«arxiv-2610.12353».exampleThreeCasePlant`,
  `Papers.«arxiv-2610.12353».exists_exampleThreeCase_selfRegulating_model`.
* Section V, Example `\label{ex:beta_sweep}`:
  `Papers.«arxiv-2610.12353».selfRegulatingSigma_div_tendsto_zero_of_one_lt`.
* See `README.md#formalization-notes` and
  `Papers.«arxiv-2610.12353».exists_nonminimal_counterexample` for the omitted minimality
  hypothesis in Proposition `\label{prop:information_bound}` and
  Theorem `\label{thm:self_regulating}`.
-/

@[expose] public section

namespace Papers.arxiv_2610_12353

open Filter Finset Matrix MeasureTheory Polynomial ProbabilityTheory Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

private lemma isHermitian_maxEigenvalue_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

/-! ### Windowed Martingale Strong Law and Theorem `\label{thm:self_regulating}` -/

section MainTheorem

private noncomputable def blockFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℋ : Filtration ℕ mΩ) (K N : ℕ) : Filtration ℕ mΩ where
  seq j := ℋ (K + j * N - 1)
  mono' i j hij := ℋ.mono (by have := Nat.mul_le_mul_right N hij; omega)
  le' j := ℋ.le (K + j * N - 1)

private lemma ae_tendsto_centered_block_sum {Ω m : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype m] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ mΩ) {φ : ℕ → Ω → m → ℝ}
    (hφ_meas_prev : ∀ k, 1 ≤ k → ∀ p, Measurable[ℋ (k - 1)] (fun ω ↦ φ k ω p))
    {B : ℝ} (hB_pos : 0 < B) (hφ_bdd : ∀ k ω, φ k ω ⬝ᵥ φ k ω ≤ B)
    (K N : ℕ) (hK : 1 ≤ K) (hN : 1 ≤ N) (p q : m) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.range (r + 1),
          ((fisherInfo (fun t ↦ φ t ω) (K + (j + 1) * N) -
              fisherInfo (fun t ↦ φ t ω) (K + j * N)) p q -
            condExpMatrix μ (ℋ (K + j * N - 1))
              (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (K + (j + 1) * N) -
                fisherInfo (fun t ↦ φ t ω') (K + j * N)) ω p q))
        atTop (𝓝 0) := by
  let 𝒢 := blockFiltration ℋ K N
  have hφ_entry : ∀ k ω a, |φ k ω a| ≤ Real.sqrt B := fun k ω a ↦ by
    have h1 : φ k ω a * φ k ω a ≤ φ k ω ⬝ᵥ φ k ω :=
      Finset.single_le_sum (f := fun b ↦ φ k ω b * φ k ω b)
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ a)
    rw [← Real.sqrt_sq_eq_abs, sq]
    exact Real.sqrt_le_sqrt (h1.trans (hφ_bdd k ω))
  let Δ : ℕ → Ω → ℝ := fun j ω ↦
    (fisherInfo (fun t ↦ φ t ω) (K + (j + 1) * N) -
      fisherInfo (fun t ↦ φ t ω) (K + j * N)) p q
  have hΔ_eq : ∀ j ω,
      Δ j ω = ∑ i ∈ Finset.Ico (K + j * N) (K + (j + 1) * N), φ i ω p * φ i ω q := fun j ω ↦ by
    have hle : K + j * N ≤ K + (j + 1) * N :=
      Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.le_succ j)) K
    dsimp only [Δ]
    rw [fisherInfo_sub_of_le (fun t ↦ φ t ω) hle, Matrix.sum_apply]
    rfl
  have hΔ_bdd : ∀ j ω, |Δ j ω| ≤ (N : ℝ) * B := fun j ω ↦ by
    rw [hΔ_eq j ω]
    have hcard : (Finset.Ico (K + j * N) (K + (j + 1) * N)).card = N := by
      rw [Nat.card_Ico]; ring_nf; omega
    calc |∑ i ∈ Finset.Ico (K + j * N) (K + (j + 1) * N), φ i ω p * φ i ω q|
        ≤ ∑ i ∈ Finset.Ico (K + j * N) (K + (j + 1) * N), |φ i ω p * φ i ω q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico (K + j * N) (K + (j + 1) * N), B := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          calc |φ i ω p| * |φ i ω q| ≤ Real.sqrt B * Real.sqrt B :=
                mul_le_mul (hφ_entry i ω p) (hφ_entry i ω q) (abs_nonneg _) (Real.sqrt_nonneg B)
            _ = B := Real.mul_self_sqrt hB_pos.le
      _ = (N : ℝ) * B := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hΔ_meas : ∀ j, Measurable[𝒢 (j + 1)] (Δ j) := fun j ↦ by
    rw [funext (hΔ_eq j)]
    refine Finset.measurable_sum _ fun i hi ↦ ?_
    have hi_bounds := Finset.mem_Ico.mp hi
    have hi1 : 1 ≤ i := by omega
    have hle_filt : ℋ (i - 1) ≤ 𝒢 (j + 1) := ℋ.mono (by omega)
    exact ((hφ_meas_prev i hi1 p).mono hle_filt le_rfl).mul
      ((hφ_meas_prev i hi1 q).mono hle_filt le_rfl)
  have hΔ_int : ∀ j, Integrable (Δ j) μ := fun j ↦
    Integrable.mono' (integrable_const ((N : ℝ) * B))
      ((hΔ_meas j).mono (𝒢.le (j + 1)) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hΔ_bdd j ω)
  let d : ℕ → Ω → ℝ := fun j ω ↦ Δ j ω - μ[Δ j | 𝒢 j] ω
  have hd_meas : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (d j) := fun j ↦
    (hΔ_meas j).stronglyMeasurable.sub
      (stronglyMeasurable_condExp.mono (𝒢.mono (Nat.le_succ j)))
  have hd_int : ∀ j, Integrable (d j) μ := fun j ↦
    (hΔ_int j).sub integrable_condExp
  have hd_md : IsMartingaleDifference d 𝒢 μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨hd_meas, hd_int, fun j ↦ ?_⟩
    have hself := condExp_of_stronglyMeasurable (𝒢.le j)
      stronglyMeasurable_condExp (integrable_condExp (μ := μ) (m := 𝒢 j) (f := Δ j))
    filter_upwards [condExp_sub (hΔ_int j) integrable_condExp (𝒢 j)] with ω hsub
    change μ[Δ j - μ[Δ j | 𝒢 j] | 𝒢 j] ω = 0
    rw [hsub, Pi.sub_apply, congrFun hself ω, sub_self]
  have hcond_bdd : ∀ j, ∀ᵐ ω ∂μ, |μ[Δ j | 𝒢 j] ω| ≤ (N : ℝ) * B := fun j ↦ by
    have h1 := condExp_mono (m := 𝒢 j) (integrable_const (-((N : ℝ) * B))) (hΔ_int j)
      (ae_of_all _ fun ω ↦ (abs_le.mp (hΔ_bdd j ω)).1)
    have h2 := condExp_mono (m := 𝒢 j) (hΔ_int j) (integrable_const ((N : ℝ) * B))
      (ae_of_all _ fun ω ↦ (abs_le.mp (hΔ_bdd j ω)).2)
    rw [condExp_const (𝒢.le j)] at h1 h2
    filter_upwards [h1, h2] with ω hlo hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hd_ae_bdd : ∀ j, ∀ᵐ ω ∂μ, ‖d j ω‖ ≤ 2 * ((N : ℝ) * B) := fun j ↦ by
    filter_upwards [hcond_bdd j] with ω hc
    rw [Real.norm_eq_abs]
    have htri := abs_sub (Δ j ω) (μ[Δ j | 𝒢 j] ω)
    have hb := hΔ_bdd j ω
    linarith
  have hd_L2 : ∀ j, MemLp (d j) 2 μ := fun j ↦
    memLp_of_bounded (a := -2 * ((N : ℝ) * B)) (b := 2 * ((N : ℝ) * B))
      ((hd_ae_bdd j).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs] at hω
        exact ⟨by linarith [(abs_le.mp hω).1], (abs_le.mp hω).2⟩)
      ((hd_meas j).mono (𝒢.le (j + 1))).aestronglyMeasurable 2
  have hd_var_bdd : ∃ C : ℝ, ∀ j, ∫ ω, ‖d j ω‖ ^ 2 ∂μ ≤ C := by
    refine ⟨(2 * ((N : ℝ) * B)) ^ 2, fun j ↦ ?_⟩
    have hsq_le : ∀ᵐ ω ∂μ, ‖d j ω‖ ^ 2 ≤ (2 * ((N : ℝ) * B)) ^ 2 :=
      (hd_ae_bdd j).mono fun ω hω ↦
        sq_le_sq' (by linarith [norm_nonneg (d j ω), hB_pos]) hω
    calc ∫ ω, ‖d j ω‖ ^ 2 ∂μ
        ≤ ∫ _ω, (2 * ((N : ℝ) * B)) ^ 2 ∂μ :=
          integral_mono_ae (hd_L2 j).integrable_norm_pow' (integrable_const _) hsq_le
      _ = (2 * ((N : ℝ) * B)) ^ 2 := by simp [probReal_univ]
  filter_upwards [hd_md.ae_tendsto_inv_succ_smul_martingaleSum_zero hd_L2 hd_var_bdd] with ω hω
  have hshift : Tendsto
      (fun r : ℕ ↦ ((((r + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) + 1)) *
        ((((r + 1 : ℕ) : ℝ) + 1)⁻¹ • martingaleSum d (r + 1) ω))
      atTop (𝓝 0) := by
    have hrat : Tendsto (fun r : ℕ ↦ (((r + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun r : ℕ ↦ 1 + ((r : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      refine h1.congr fun r ↦ ?_
      have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      push_cast
      field_simp [hpos.ne']
    simpa only [Function.comp_apply, mul_zero] using hrat.mul (hω.comp (tendsto_add_atTop_nat 1))
  refine hshift.congr fun r ↦ ?_
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr2 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
  simp only [martingaleSum_def, smul_eq_mul, d, Δ, condExpMatrix_apply]
  have hmul : (((r + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) + 1) *
      ((((r + 1 : ℕ) : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (r + 1),
          ((fisherInfo (fun t ↦ φ t ω) (K + (k + 1) * N) -
              fisherInfo (fun t ↦ φ t ω) (K + k * N)) p q -
            μ[fun ω' ↦ (fisherInfo (fun t ↦ φ t ω') (K + (k + 1) * N) -
              fisherInfo (fun t ↦ φ t ω') (K + k * N)) p q | 𝒢 k] ω)) =
      ((r : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (r + 1),
          ((fisherInfo (fun t ↦ φ t ω) (K + (k + 1) * N) -
              fisherInfo (fun t ↦ φ t ω) (K + k * N)) p q -
            μ[fun ω' ↦ (fisherInfo (fun t ↦ φ t ω') (K + (k + 1) * N) -
              fisherInfo (fun t ↦ φ t ω') (K + k * N)) p q | 𝒢 k] ω) := by
    field_simp [hr1.ne', hr2.ne']
  exact hmul

/-- **Theorem `\label{thm:self_regulating}`**: under the hypotheses of
Proposition `\label{prop:information_bound}`, almost surely:
1. $\sigma_k \to 0$,
2. $p_k = \lambda_{\max}(P_k) \to 0$,
3. $\lambda_{\min}(\mathcal{F}_k) \to \infty$,
4. $\hat\theta_k \to \theta$,
5. $\sigma_k / p_k \to \infty$. -/
theorem SISOPlant.selfRegulating_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (G : SISOPlant n) (hG_stable : G.IsStable) (hG_minimal : G.IsMinimal)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℋ : Filtration ℕ mΩ)
    (P₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hP₀ : P₀.PosDef)
    (θ₀ : Fin n ⊕ Fin n → ℝ)
    (uBar : ℕ → ℝ) (Mu : ℝ) (hMu : 0 ≤ Mu) (huBar : ∀ k, |uBar k| ≤ Mu)
    (w : ℕ → Ω → ℝ) (wBar : ℝ) (hwBar : 0 < wBar) (hw_bdd : ∀ k ω, |w k ω| ≤ wBar)
    (hw_meas : ∀ k, Measurable[ℋ k] (w k))
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_var : ∀ k, ∫ ω, w k ω ^ 2 ∂μ = 1)
    (hw_indep : ∀ k, Indep (MeasurableSpace.comap (w (k + 1)) inferInstance) (ℋ k) μ)
    (σ₀ β : ℝ) (hσ₀ : 0 < σ₀) (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : ℕ → Ω → ℝ) (φ : ℕ → Ω → Fin n ⊕ Fin n → ℝ)
    (σ : ℕ → Ω → ℝ)
    (hφ_def : ∀ k ω, φ k ω = regressorVec n (fun t ↦ u t ω) (G.output (fun t ↦ u t ω)) k)
    (hσ_def : ∀ k ω,
      σ k ω = selfRegulatingSigma σ₀
        (@rlsCovMaxEig _ _ _ ⟨Sum.inl ⟨0, hG_minimal.1⟩⟩ P₀ hP₀ (fun t ↦ φ t ω) 0) β
        (@rlsCovMaxEig _ _ _ ⟨Sum.inl ⟨0, hG_minimal.1⟩⟩ P₀ hP₀ (fun t ↦ φ t ω) k))
    (hu_def : ∀ k ω, u k ω = uBar k + σ k ω * w k ω) :
    have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hG_minimal.1⟩⟩
    ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ σ k ω) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (fisherInfo_isHermitian (fun t ↦ φ t ω) k).minEigenvalue) atTop atTop ∧
      Tendsto (rlsEstimate P₀ θ₀ (fun t ↦ φ t ω) (G.output (fun t ↦ u t ω)))
        atTop (𝓝 G.paramVec) ∧
      Tendsto (fun k ↦ σ k ω / rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k) atTop atTop := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hG_minimal.1⟩⟩
  obtain ⟨⟨B, hB_pos, hφ_bdd⟩, ⟨c, hc_pos, hinfo⟩⟩ :=
    G.selfRegulating_info_bound hG_stable hG_minimal μ ℋ P₀ hP₀ uBar Mu hMu huBar
      w wBar hwBar hw_bdd hw_meas hw_mean hw_var hw_indep σ₀ β hσ₀ hβ0 hβ1 u φ σ
      hφ_def hσ_def hu_def
  obtain ⟨_, hφ_meas_prev, _, _, _⟩ :=
    selfRegulating_adapted G hG_minimal.1 ℋ P₀ hP₀ uBar w hw_meas σ₀ β u φ σ hφ_def hσ_def hu_def
  let N : ℕ := 2 * n + 1
  have hN_pos : 1 ≤ N := by omega
  let p₀ : ℝ := rlsCovMaxEig hP₀ (fun _ ↦ 0) 0
  have hp₀_eq : ∀ ψ, rlsCovMaxEig hP₀ ψ 0 = p₀ := fun _ ↦ rfl
  have hp₀_pos : 0 < p₀ := rlsCovMaxEig_pos hP₀ _ 0
  have hall_info : ∀ᵐ ω ∂μ, ∀ k : ℕ, 1 ≤ k →
      (c * σ (k - 1) ω ^ 2) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ≤
        condExpMatrix μ (ℋ (k - 1))
          (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (k + N) - fisherInfo (fun t ↦ φ t ω') k) ω := by
    rw [ae_all_iff]
    intro k
    by_cases hk : 1 ≤ k
    · exact (hinfo k hk).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ (hk h).elim
  have hall_slln : ∀ᵐ ω ∂μ, ∀ K : ℕ, 1 ≤ K →
      ∀ pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
        Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹ *
          ∑ j ∈ Finset.range (r + 1),
            ((fisherInfo (fun t ↦ φ t ω) (K + (j + 1) * N) -
                fisherInfo (fun t ↦ φ t ω) (K + j * N)) pq.1 pq.2 -
              condExpMatrix μ (ℋ (K + j * N - 1))
                (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (K + (j + 1) * N) -
                  fisherInfo (fun t ↦ φ t ω') (K + j * N)) ω pq.1 pq.2))
          atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro K
    by_cases hK : 1 ≤ K
    · have hpq := ae_all_iff.mpr fun pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) ↦
        ae_tendsto_centered_block_sum μ ℋ hφ_meas_prev hB_pos hφ_bdd K N hK hN_pos pq.1 pq.2
      exact hpq.mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ (hK h).elim
  filter_upwards [hall_info, hall_slln] with ω hω_info hω_slln
  let pSeq : ℕ → ℝ := rlsCovMaxEig hP₀ (fun t ↦ φ t ω)
  obtain ⟨pInf, hpInf_nn, hp_tend⟩ := exists_tendsto_rlsCovMaxEig hP₀ (fun t ↦ φ t ω)
  have hpInf_zero : pInf = 0 := by
    by_contra hp_ne
    have hpInf_pos : 0 < pInf := lt_of_le_of_ne hpInf_nn (Ne.symm hp_ne)
    let σBar : ℝ := σ₀ * (pInf / p₀) ^ β
    have hσBar_pos : 0 < σBar := mul_pos hσ₀ (Real.rpow_pos_of_pos (div_pos hpInf_pos hp₀_pos) β)
    have hσ_tend : Tendsto (fun k ↦ σ k ω) atTop (𝓝 σBar) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ σ₀ * (x / p₀) ^ β) pInf := by
        refine continuousAt_const.mul ?_
        exact (continuousAt_id.div_const p₀).rpow continuousAt_const
          (Or.inl (div_pos hpInf_pos hp₀_pos).ne')
      refine (hcont.tendsto.comp hp_tend).congr fun k ↦ ?_
      simp only [Function.comp_apply, hσ_def k ω, hp₀_eq, selfRegulatingSigma_def]
    have hσ_sq_tend : Tendsto (fun k ↦ σ (k - 1) ω ^ 2) atTop (𝓝 (σBar ^ 2)) := by
      have hshift : Tendsto (fun k : ℕ ↦ σ (k - 1) ω) atTop (𝓝 σBar) :=
        hσ_tend.comp (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.sub_le_sub_right hab 1)
          fun b ↦ ⟨b + 1, by omega⟩)
      exact hshift.pow 2
    have hhalf_pos : 0 < σBar ^ 2 / 2 := by positivity
    have hlt_sq : σBar ^ 2 / 2 < σBar ^ 2 := half_lt_self (sq_pos_of_pos hσBar_pos)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (hσ_sq_tend.eventually (le_mem_nhds hlt_sq))
    let K : ℕ := max 1 K₀
    have hK1 : 1 ≤ K := le_max_left _ _
    have hσ_lb : ∀ k ≥ K, σBar ^ 2 / 2 ≤ σ (k - 1) ω ^ 2 :=
      fun k hk ↦ hK₀ k ((le_max_right 1 K₀).trans hk)
    -- Block grid t_j = K + j * N
    let S : ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun r ↦
      ∑ j ∈ Finset.range (r + 1),
        ((fisherInfo (fun t ↦ φ t ω) (K + (j + 1) * N) -
            fisherInfo (fun t ↦ φ t ω) (K + j * N)) -
          condExpMatrix μ (ℋ (K + j * N - 1))
            (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (K + (j + 1) * N) -
              fisherInfo (fun t ↦ φ t ω') (K + j * N)) ω)
    have hS_norm_tend : Tendsto (fun r : ℕ ↦ ‖((r : ℝ) + 1)⁻¹ • S r‖) atTop (𝓝 0) := by
      have hentry_tend : ∀ pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
          Tendsto (fun r : ℕ ↦ ‖(((r : ℝ) + 1)⁻¹ • S r) pq.1 pq.2‖) atTop (𝓝 0) := fun pq ↦ by
        have h := (hω_slln K hK1 pq).norm
        rw [norm_zero] at h
        exact h.congr fun r ↦ by
          simp only [S, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
            Finset.mul_sum]
      have hsup_tend : Tendsto (fun r : ℕ ↦
          (Fintype.card (Fin n ⊕ Fin n) : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty
              (fun pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) ↦
                ‖(((r : ℝ) + 1)⁻¹ • S r) pq.1 pq.2‖)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let Mcard : ℝ := max 1 (Fintype.card (Fin n ⊕ Fin n) : ℝ)
        have hMc_pos : 0 < Mcard := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hε' : 0 < ε / (2 * Mcard) := div_pos hε (by positivity)
        have hall_r : ∀ pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
            ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ‖(((r : ℝ) + 1)⁻¹ • S r) pq.1 pq.2‖ < ε / (2 * Mcard) :=
          fun pq ↦ by
            obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (hentry_tend pq) (ε / (2 * Mcard)) hε'
            exact ⟨R, fun r hr ↦ by simpa [Real.dist_eq] using hR r hr⟩
        choose R hR using hall_r
        let Rmax : ℕ := Finset.univ.sup R
        refine ⟨Rmax, fun r hr ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          ((norm_nonneg _).trans (Finset.le_sup'
            (fun pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) ↦
              ‖(((r : ℝ) + 1)⁻¹ • S r) pq.1 pq.2‖)
            (Finset.mem_univ (Classical.arbitrary _, Classical.arbitrary _)))))]
        have hsup_lt : Finset.univ.sup' Finset.univ_nonempty
            (fun pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) ↦
              ‖(((r : ℝ) + 1)⁻¹ • S r) pq.1 pq.2‖) < ε / (2 * Mcard) := by
          rw [Finset.sup'_lt_iff]
          intro pq _
          exact hR pq r ((Finset.le_sup (Finset.mem_univ pq)).trans hr)
        calc (Fintype.card (Fin n ⊕ Fin n) : ℝ) *
              Finset.univ.sup' Finset.univ_nonempty
                (fun pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) ↦
                  ‖(((r : ℝ) + 1)⁻¹ • S r) pq.1 pq.2‖)
            ≤ Mcard * (ε / (2 * Mcard)) :=
              mul_le_mul (le_max_right _ _) hsup_lt.le
                ((norm_nonneg _).trans (Finset.le_sup'
                  (fun pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) ↦
                    ‖(((r : ℝ) + 1)⁻¹ • S r) pq.1 pq.2‖)
                  (Finset.mem_univ (Classical.arbitrary _, Classical.arbitrary _)))) hMc_pos.le
          _ = ε / 2 := by field_simp [hMc_pos.ne']
          _ < ε := half_lt_self hε
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun r ↦ l2_opNorm_le_card_mul_sup'_entry _) hsup_tend
    have htele : ∀ r : ℕ,
        fisherInfo (fun t ↦ φ t ω) (K + (r + 1) * N) =
          fisherInfo (fun t ↦ φ t ω) K +
            (∑ j ∈ Finset.range (r + 1),
              condExpMatrix μ (ℋ (K + j * N - 1))
                (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (K + (j + 1) * N) -
                  fisherInfo (fun t ↦ φ t ω') (K + j * N)) ω) + S r := by
      intro r
      dsimp only [S]
      rw [Finset.sum_sub_distrib]
      have hsum_inc : ∑ j ∈ Finset.range (r + 1),
          (fisherInfo (fun t ↦ φ t ω) (K + (j + 1) * N) -
            fisherInfo (fun t ↦ φ t ω) (K + j * N)) =
          fisherInfo (fun t ↦ φ t ω) (K + (r + 1) * N) -
            fisherInfo (fun t ↦ φ t ω) K := by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, ihr]
          abel
      rw [hsum_inc]
      abel
    have hdrift : ∀ r : ℕ,
        ((r : ℝ) + 1) * (c * (σBar ^ 2 / 2)) - ‖S r‖ ≤
          (fisherInfo_isHermitian (fun t ↦ φ t ω) (K + (r + 1) * N)).minEigenvalue := by
      intro r
      obtain ⟨i₀, hi₀⟩ :=
        (fisherInfo_isHermitian (fun t ↦ φ t ω) (K + (r + 1) * N))
          |>.isLeast_range_eigenvalues_minEigenvalue.1
      let v := (fisherInfo_isHermitian (fun t ↦ φ t ω) (K + (r + 1) * N)).eigenvectorBasis i₀
      have hv_norm : ‖v‖ = 1 :=
        (fisherInfo_isHermitian (fun t ↦ φ t ω) (K + (r + 1) * N)).eigenvectorBasis.norm_eq_one i₀
      have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
        rw [← hsq, hv_norm, one_pow]
      have hquad_eig : v.ofLp ⬝ᵥ (fisherInfo (fun t ↦ φ t ω) (K + (r + 1) * N) *ᵥ v.ofLp) =
          (fisherInfo_isHermitian (fun t ↦ φ t ω) (K + (r + 1) * N)).minEigenvalue := by
        rw [(fisherInfo_isHermitian (fun t ↦ φ t ω) (K + (r + 1) * N)).mulVec_eigenvectorBasis i₀,
          dotProduct_smul, hv_dot, smul_eq_mul, mul_one, hi₀]
      rw [← hquad_eig, htele r, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
        dotProduct_add]
      have hFK_nn : 0 ≤ v.ofLp ⬝ᵥ (fisherInfo (fun t ↦ φ t ω) K *ᵥ v.ofLp) := by
        have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (fisherInfo_posSemidef (fun t ↦ φ t ω) K)).2 v.ofLp
        simpa only [star_trivial] using hpsd
      have hcond_ge : ((r : ℝ) + 1) * (c * (σBar ^ 2 / 2)) ≤
          v.ofLp ⬝ᵥ ((∑ j ∈ Finset.range (r + 1),
            condExpMatrix μ (ℋ (K + j * N - 1))
              (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (K + (j + 1) * N) -
                fisherInfo (fun t ↦ φ t ω') (K + j * N)) ω) *ᵥ v.ofLp) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        calc ((r : ℝ) + 1) * (c * (σBar ^ 2 / 2))
            = ∑ _j ∈ Finset.range (r + 1), c * (σBar ^ 2 / 2) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          _ ≤ ∑ j ∈ Finset.range (r + 1),
                v.ofLp ⬝ᵥ (condExpMatrix μ (ℋ (K + j * N - 1))
                  (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (K + (j + 1) * N) -
                    fisherInfo (fun t ↦ φ t ω') (K + j * N)) ω *ᵥ v.ofLp) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hkj : K ≤ K + j * N := Nat.le_add_right K (j * N)
              have hkj1 : 1 ≤ K + j * N := hK1.trans hkj
              have hstep_eq : (K + j * N) + N = K + (j + 1) * N := by ring
              have hloew := hω_info (K + j * N) hkj1
              rw [hstep_eq] at hloew
              have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
                (Matrix.le_iff.mp hloew)).2 v.ofLp
              simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                dotProduct_sub, dotProduct_smul, hv_dot, smul_eq_mul, mul_one, sub_nonneg] at hpsd
              exact (mul_le_mul_of_nonneg_left (hσ_lb (K + j * N) hkj) hc_pos.le).trans hpsd
      have hS_abs : -‖S r‖ ≤ v.ofLp ⬝ᵥ (S r *ᵥ v.ofLp) := by
        have hin : v.ofLp ⬝ᵥ (S r *ᵥ v.ofLp) =
            @inner ℝ _ _ v ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S r)) v) := by
          exact (Matrix.inner_toEuclideanCLM (S r) v v).symm
        rw [hin]
        have hcs := abs_real_inner_le_norm v ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S r)) v)
        have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (S r)).le_opNorm v
        rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm, mul_one] at hop
        have hle : |@inner ℝ _ _ v ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S r)) v)| ≤ ‖S r‖ :=
          hcs.trans (by rw [hv_norm, one_mul]; exact hop)
        exact (abs_le.mp hle).1
      linarith
    have heig_subseq_top : Tendsto
        (fun r : ℕ ↦ (fisherInfo_isHermitian (fun t ↦ φ t ω) (K + (r + 1) * N)).minEigenvalue)
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      have hpos_drift : 0 < c * (σBar ^ 2 / 2) := mul_pos hc_pos hhalf_pos
      obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hS_norm_tend
        (c * (σBar ^ 2 / 4)) (by positivity)
      obtain ⟨R₂, hR₂⟩ := exists_nat_gt (max 0 M / (c * (σBar ^ 2 / 4)))
      refine eventually_atTop.mpr ⟨max R₁ R₂, fun r hr ↦ ?_⟩
      have hr1 : R₁ ≤ r := (le_max_left _ _).trans hr
      have hr2 : R₂ ≤ r := (le_max_right _ _).trans hr
      have hSr_small : ‖S r‖ ≤ ((r : ℝ) + 1) * (c * (σBar ^ 2 / 4)) := by
        have h1 := hR₁ r hr1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1))] at h1
        have hpos_r : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hmul := mul_lt_mul_of_pos_left h1 hpos_r
        rw [← mul_assoc, mul_inv_cancel₀ hpos_r.ne', one_mul] at hmul
        exact hmul.le
      have hM_lt : M ≤ ((r : ℝ) + 1) * (c * (σBar ^ 2 / 4)) := by
        have hpos_q : 0 < c * (σBar ^ 2 / 4) := by positivity
        have hlt : max 0 M / (c * (σBar ^ 2 / 4)) < (r : ℝ) + 1 :=
          hR₂.trans (by exact_mod_cast Nat.lt_succ_of_le hr2)
        have hmul := (div_lt_iff₀ hpos_q).mp hlt
        exact (le_max_right 0 M).trans hmul.le
      have hd := hdrift r
      nlinarith
    have hp_subseq_zero : Tendsto (fun r : ℕ ↦ pSeq (K + (r + 1) * N)) atTop (𝓝 0) := by
      refine squeeze_zero (fun r ↦ (rlsCovMaxEig_pos hP₀ _ _).le)
        (fun r ↦ rlsCovMaxEig_le_inv_add_minEigenvalue hP₀ (fun t ↦ φ t ω) (K + (r + 1) * N)) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop heig_subseq_top)
    have hsub_tend_pInf : Tendsto (fun r : ℕ ↦ pSeq (K + (r + 1) * N)) atTop (𝓝 pInf) := by
      refine hp_tend.comp (tendsto_atTop.mpr fun b ↦ ?_)
      refine eventually_atTop.mpr ⟨b, fun r hr ↦ ?_⟩
      calc b ≤ r := hr
        _ ≤ (r + 1) * 1 := by omega
        _ ≤ (r + 1) * N := Nat.mul_le_mul_left (r + 1) hN_pos
        _ ≤ K + (r + 1) * N := Nat.le_add_left _ _
    have heq0 : pInf = 0 := tendsto_nhds_unique hsub_tend_pInf hp_subseq_zero
    exact hp_ne heq0
  -- With pInf = 0 established, deduce all five almost-sure limits
  rw [hpInf_zero] at hp_tend
  have h1_sigma : Tendsto (fun k ↦ σ k ω) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k ↦ σ₀ * (pSeq k / p₀) ^ β) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun k ↦ pSeq k / p₀) atTop (𝓝 0) := by
        simpa only [zero_div] using hp_tend.div_const p₀
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ β) 0 :=
        Real.continuousAt_rpow_const 0 β (Or.inr hβ0.le)
      simpa only [Function.comp_apply, Real.zero_rpow hβ0.ne', mul_zero] using
        (hcont.tendsto.comp hdiv).const_mul σ₀
    exact hrpow.congr fun k ↦ by
      rw [hσ_def k ω, hp₀_eq, selfRegulatingSigma_def]
  have h3_eig : Tendsto
      (fun k ↦ (fisherInfo_isHermitian (fun t ↦ φ t ω) k).minEigenvalue) atTop atTop := by
    have hinv_top : Tendsto (fun k ↦ (pSeq k)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero <|
        tendsto_nhdsWithin_iff.mpr ⟨hp_tend, Eventually.of_forall fun k ↦
          rlsCovMaxEig_pos hP₀ (fun t ↦ φ t ω) k⟩
    refine tendsto_atTop_mono
      (fun k ↦ minEigenvalue_fisherInfo_ge_inv_sub hP₀ (fun t ↦ φ t ω) k) ?_
    exact hinv_top.atTop_add tendsto_const_nhds
  have h4_theta : Tendsto
      (rlsEstimate P₀ θ₀ (fun t ↦ φ t ω) (G.output (fun t ↦ u t ω))) atTop (𝓝 G.paramVec) := by
    have hy_eq : G.output (fun t ↦ u t ω) = fun i ↦ φ i ω ⬝ᵥ G.paramVec := by
      ext i; rw [hφ_def i ω, G.output_eq_dotProduct_paramVec]
    rw [hy_eq]
    exact tendsto_rlsEstimate_of_tendsto_rlsCovMaxEig_zero hP₀ θ₀ G.paramVec
      (fun t ↦ φ t ω) hp_tend
  have h5_ratio : Tendsto (fun k ↦ σ k ω / pSeq k) atTop atTop := by
    have hident : ∀ k, σ k ω / pSeq k = (σ₀ / p₀ ^ β) * (pSeq k / 1) ^ (β - 1) := fun k ↦ by
      have hpk_pos : 0 < pSeq k := rlsCovMaxEig_pos hP₀ (fun t ↦ φ t ω) k
      rw [hσ_def k ω, hp₀_eq, selfRegulatingSigma_def, div_one,
        Real.div_rpow hpk_pos.le hp₀_pos.le, Real.rpow_sub hpk_pos, Real.rpow_one]
      field_simp [hp₀_pos.ne', hpk_pos.ne', (Real.rpow_pos_of_pos hp₀_pos β).ne']
    have hpow_top : Tendsto (fun k ↦ (pSeq k) ^ (β - 1)) atTop atTop := by
      have hinv_top : Tendsto (fun k ↦ (pSeq k)⁻¹) atTop atTop :=
        Filter.Tendsto.inv_tendsto_nhdsGT_zero <|
          tendsto_nhdsWithin_iff.mpr ⟨hp_tend, Eventually.of_forall fun k ↦
            rlsCovMaxEig_pos hP₀ (fun t ↦ φ t ω) k⟩
      have hrp := (tendsto_rpow_atTop (by linarith : 0 < 1 - β)).comp hinv_top
      refine hrp.congr fun k ↦ ?_
      have hpk_pos : 0 < pSeq k := rlsCovMaxEig_pos hP₀ (fun t ↦ φ t ω) k
      simp only [Function.comp_apply]
      rw [Real.inv_rpow hpk_pos.le, ← Real.rpow_neg hpk_pos.le]
      congr 1; ring
    have hc_ratio_pos : 0 < σ₀ / p₀ ^ β := div_pos hσ₀ (Real.rpow_pos_of_pos hp₀_pos β)
    refine (Tendsto.const_mul_atTop hc_ratio_pos hpow_top).congr fun k ↦ ?_
    rw [hident k, div_one]
  exact ⟨h1_sigma, hp_tend, h3_eig, h4_theta, h5_ratio⟩

end MainTheorem

/-! ### Example `\label{ex:beta_sweep}`: Ratio Reversal for $\beta > 1$ -/

section BetaSweep

/-- **Example `\label{ex:beta_sweep}` sharpness ($\beta > 1$)**: when $\sigma_0 > 0, p_0 > 0,
\beta > 1$ (e.g., $\beta = 1.2$ or $\beta = 1.8$ as in Example `\label{ex:beta_sweep}`) and
$p_k > 0$ satisfies $p_k \to 0$, the ratio $\sigma_k / p_k = (\sigma_0 / p_0^\beta) p_k^{\beta - 1}$
is strictly positive at every step yet converges to $0$ rather than $+\infty$, showing that the
excitation amplitude vanishes faster than the covariance measure when $\beta > 1$. -/
theorem selfRegulatingSigma_div_tendsto_zero_of_one_lt {σ₀ p₀ β : ℝ}
    (hσ₀ : 0 < σ₀) (hp₀ : 0 < p₀) (hβ : 1 < β)
    {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_zero : Tendsto p atTop (𝓝 0)) :
    (∀ k, 0 < selfRegulatingSigma σ₀ p₀ β (p k) / p k) ∧
      Tendsto (fun k ↦ selfRegulatingSigma σ₀ p₀ β (p k) / p k) atTop (𝓝 0) := by
  refine ⟨fun k ↦ div_pos (selfRegulatingSigma_pos hσ₀ hp₀ (hp_pos k)) (hp_pos k), ?_⟩
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (β - 1)) 0 :=
    Real.continuousAt_rpow_const 0 (β - 1) (Or.inr hβ1.le)
  have hrpow : Tendsto (fun k ↦ (σ₀ / p₀ ^ β) * (p k) ^ (β - 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.zero_rpow hβ1.ne', mul_zero] using
      (hcont.tendsto.comp hp_zero).const_mul (σ₀ / p₀ ^ β)
  refine hrpow.congr fun k ↦ ?_
  have hpk := hp_pos k
  rw [selfRegulatingSigma_def, Real.div_rpow hpk.le hp₀.le, Real.rpow_sub hpk, Real.rpow_one]
  field_simp [hp₀.ne', hpk.ne', (Real.rpow_pos_of_pos hp₀ β).ne']

end BetaSweep

/-! ### Example `\label{ex:three_case}`: Third-Order LTI Plant and Joint Model Witness -/

section ExampleThreeCase

/-- The third-order discrete-time SISO LTI plant from **Example `\label{ex:three_case}`**:
$$G(q) = \frac{0.5 q^2 - 0.2 q + 0.1}{q^3 - 0.8 q^2 - 0.03 q + 0.09},$$
with poles at $0.5$, $0.6$, and $-0.3$. -/
noncomputable def exampleThreeCasePlant : SISOPlant 3 where
  a := ![-4 / 5, -3 / 100, 9 / 100]
  b := ![1 / 2, -1 / 5, 1 / 10]

/-- Exact partial-fraction closed form of the causal impulse response of `exampleThreeCasePlant`
for $d \ge 1$:
$$g_d = -\frac{25}{16} \left(\frac{1}{2}\right)^{d-1} + \frac{16}{9} \left(\frac{3}{5}\right)^{d-1}
  + \frac{41}{144} \left(-\frac{3}{10}\right)^{d-1}.$$ -/
theorem exampleThreeCasePlant_impulse_eq (d : ℕ) :
    exampleThreeCasePlant.impulse d =
      if d = 0 then 0
      else (-25 / 16 : ℝ) * (1 / 2 : ℝ) ^ (d - 1) +
        (16 / 9 : ℝ) * (3 / 5 : ℝ) ^ (d - 1) +
        (41 / 144 : ℝ) * (-3 / 10 : ℝ) ^ (d - 1) := by
  induction d using Nat.strong_induction_on with | ind d ih =>
    match d with
    | 0 => simp [SISOPlant.impulse_zero]
    | 1 =>
      rw [exampleThreeCasePlant.impulse_succ 0, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, le_refl, ↓reduceIte, Nat.sub_zero,
        SISOPlant.impulse_zero, mul_zero]
      simp only [exampleThreeCasePlant]
      norm_num
    | 2 =>
      have h1 := ih 1 (by omega)
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero] at h1
      rw [exampleThreeCasePlant.impulse_succ 1, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_le, le_refl, Nat.sub_zero,
        Nat.sub_self, h1, SISOPlant.impulse_zero]
      simp only [exampleThreeCasePlant]
      norm_num
    | 3 =>
      have h1 := ih 1 (by omega)
      have h2 := ih 2 (by omega)
      simp only [Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte] at h1 h2
      rw [exampleThreeCasePlant.impulse_succ 2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_le, le_refl, Nat.sub_zero,
        Nat.sub_self, show (1 : ℕ) ≤ 2 by omega, show 2 - 1 = 1 by omega,
        h1, h2, SISOPlant.impulse_zero]
      simp only [exampleThreeCasePlant]
      norm_num
    | k + 4 =>
      have hk1 := ih (k + 3) (by omega)
      have hk2 := ih (k + 2) (by omega)
      have hk3 := ih (k + 1) (by omega)
      have hne3 : k + 3 ≠ 0 := by omega
      have hne2 : k + 2 ≠ 0 := by omega
      have hne1 : k + 1 ≠ 0 := by omega
      have hne4 : k + 4 ≠ 0 := by omega
      simp only [hne3, hne2, hne1, ↓reduceIte] at hk1 hk2 hk3
      rw [exampleThreeCasePlant.impulse_succ (k + 3), Fin.sum_univ_three, Fin.sum_univ_three]
      have hc0 : (0 : ℕ) ≤ k + 3 := by omega
      have hc1 : (1 : ℕ) ≤ k + 3 := by omega
      have hc2 : (2 : ℕ) ≤ k + 3 := by omega
      have hn0 : (0 : ℕ) ≠ k + 3 := by omega
      have hn1 : (1 : ℕ) ≠ k + 3 := by omega
      have hn2 : (2 : ℕ) ≠ k + 3 := by omega
      have hs0 : k + 3 - 0 = k + 3 := by omega
      have hs1 : k + 3 - 1 = k + 2 := by omega
      have hs2 : k + 3 - 2 = k + 1 := by omega
      have hs3 : k + 4 - 1 = k + 3 := by omega
      have hs4 : k + 2 - 1 = k + 1 := by omega
      have hs5 : k + 1 - 1 = k := by omega
      simp only [hne4, Fin.val_zero, Fin.val_one, Fin.val_two, hc0, hc1, hc2, hn0, hn1, hn2,
        ↓reduceIte, hs0, hs1, hs2, hs3, hk1, hk2, hk3, hs4, hs5]
      simp only [exampleThreeCasePlant, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, pow_succ]
      ring

/-- The third-order plant from Example `\label{ex:three_case}` is asymptotically (BIBO) stable. -/
theorem exampleThreeCasePlant_isStable : exampleThreeCasePlant.IsStable := by
  rw [SISOPlant.isStable_def, ← summable_nat_add_iff 1]
  have hs1 : Summable (fun k : ℕ ↦ (25 / 16 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs2 : Summable (fun k : ℕ ↦ (16 / 9 : ℝ) * (3 / 5 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs3 : Summable (fun k : ℕ ↦ (41 / 144 : ℝ) * (3 / 10 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) ((hs1.add hs2).add hs3)
  rw [exampleThreeCasePlant_impulse_eq (k + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have ht1 := abs_add_le ((-25 / 16 : ℝ) * (1 / 2 : ℝ) ^ k + (16 / 9 : ℝ) * (3 / 5 : ℝ) ^ k)
    ((41 / 144 : ℝ) * (-3 / 10 : ℝ) ^ k)
  have ht2 := abs_add_le ((-25 / 16 : ℝ) * (1 / 2 : ℝ) ^ k) ((16 / 9 : ℝ) * (3 / 5 : ℝ) ^ k)
  have ha1 : |(-25 / 16 : ℝ) * (1 / 2 : ℝ) ^ k| = (25 / 16 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have ha2 : |(16 / 9 : ℝ) * (3 / 5 : ℝ) ^ k| = (16 / 9 : ℝ) * (3 / 5 : ℝ) ^ k := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]; norm_num
  have ha3 : |(41 / 144 : ℝ) * (-3 / 10 : ℝ) ^ k| = (41 / 144 : ℝ) * (3 / 10 : ℝ) ^ k := by
    rw [abs_mul, abs_pow]
    have h310 : |(-3 / 10 : ℝ)| = 3 / 10 := by norm_num
    rw [h310]; norm_num
  linarith

/-- The third-order plant from Example `\label{ex:three_case}` is minimal (coprime numerator and
denominator polynomials). -/
theorem exampleThreeCasePlant_isMinimal : exampleThreeCasePlant.IsMinimal := by
  refine ⟨by norm_num, ?_⟩
  have hA : exampleThreeCasePlant.denomPoly =
      X ^ 3 + C (-4 / 5 : ℝ) * X ^ 2 + C (-3 / 100 : ℝ) * X + C (9 / 100 : ℝ) := by
    rw [SISOPlant.denomPoly_def]
    simp only [exampleThreeCasePlant, Fin.sum_univ_three, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hsub1 : (3 : ℕ) - 1 - 0 = 2 := rfl
    have hsub2 : (3 : ℕ) - 1 - 1 = 1 := rfl
    have hsub3 : (3 : ℕ) - 1 - 2 = 0 := rfl
    rw [hsub1, hsub2, hsub3, pow_one, pow_zero, mul_one]
    ring
  have hB : exampleThreeCasePlant.numerPoly =
      C (1 / 2 : ℝ) * X ^ 2 + C (-1 / 5 : ℝ) * X + C (1 / 10 : ℝ) := by
    rw [SISOPlant.numerPoly_def]
    simp only [exampleThreeCasePlant, Fin.sum_univ_three, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hsub1 : (3 : ℕ) - 1 - 0 = 2 := rfl
    have hsub2 : (3 : ℕ) - 1 - 1 = 1 := rfl
    have hsub3 : (3 : ℕ) - 1 - 2 = 0 := rfl
    rw [hsub1, hsub2, hsub3, pow_one, pow_zero, mul_one]
  refine ⟨C (975 / 82 : ℝ) * X + C (35 / 82 : ℝ),
    C (-975 / 41 : ℝ) * X ^ 2 + C (355 / 41 : ℝ) * X + C (1577 / 164 : ℝ), ?_⟩
  rw [hA, hB]
  have hident :
      (C (975 / 82 : ℝ) * X + C (35 / 82 : ℝ)) *
        (X ^ 3 + C (-4 / 5 : ℝ) * X ^ 2 + C (-3 / 100 : ℝ) * X + C (9 / 100 : ℝ)) +
      (C (-975 / 41 : ℝ) * X ^ 2 + C (355 / 41 : ℝ) * X + C (1577 / 164 : ℝ)) *
        (C (1 / 2 : ℝ) * X ^ 2 + C (-1 / 5 : ℝ) * X + C (1 / 10 : ℝ)) =
      C (975 / 82 + (-975 / 41) * (1 / 2) : ℝ) * X ^ 4 +
      C ((975 / 82) * (-4 / 5) + 35 / 82 + (-975 / 41) * (-1 / 5) +
          (355 / 41) * (1 / 2) : ℝ) * X ^ 3 +
      C ((975 / 82) * (-3 / 100) + (35 / 82) * (-4 / 5) + (-975 / 41) * (1 / 10) +
          (355 / 41) * (-1 / 5) + (1577 / 164) * (1 / 2) : ℝ) * X ^ 2 +
      C ((975 / 82) * (9 / 100) + (35 / 82) * (-3 / 100) + (355 / 41) * (1 / 10) +
          (1577 / 164) * (-1 / 5) : ℝ) * X +
      C ((35 / 82) * (9 / 100) + (1577 / 164) * (1 / 10) : ℝ) := by
    simp only [map_add, map_mul]
    ring
  rw [hident]
  norm_num

/-! #### Infinite Rademacher Product Space and Closed-Loop Recursion -/

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private noncomputable def rademacherVal : Bool → ℝ
  | true => 1
  | false => -1

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

/-- Infinite product probability measure of i.i.d. Rademacher variables on `ℕ → Bool`. -/
private noncomputable def rademacherSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)

private instance : IsProbabilityMeasure rademacherSeqMeasure := by
  dsimp only [rademacherSeqMeasure]; infer_instance

private noncomputable def rademacherProcess (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  rademacherVal (ω k)

private lemma stronglyMeasurable_rademacherProcess (k : ℕ) :
    StronglyMeasurable (rademacherProcess k) := by
  have hm : Measurable (rademacherProcess k) :=
    (measurable_of_countable rademacherVal).comp (measurable_pi_apply k)
  exact hm.stronglyMeasurable

private lemma rademacherProcess_properties :
    let μ := rademacherSeqMeasure
    let ℋ := Filtration.natural rademacherProcess stronglyMeasurable_rademacherProcess
    (∀ k ω, |rademacherProcess k ω| ≤ 1) ∧
    (∀ k, Measurable[ℋ k] (rademacherProcess k)) ∧
    (∀ k, ∫ ω, rademacherProcess k ω ∂μ = 0) ∧
    (∀ k, ∫ ω, rademacherProcess k ω ^ 2 ∂μ = 1) ∧
    (∀ k, Indep (MeasurableSpace.comap (rademacherProcess (k + 1)) inferInstance) (ℋ k) μ) := by
  intro μ ℋ
  have hb : ∀ k ω, |rademacherProcess k ω| ≤ 1 := fun k ω ↦ by
    dsimp only [rademacherProcess]; cases ω k <;> simp [rademacherVal]
  have hm : ∀ k, Measurable[ℋ k] (rademacherProcess k) := fun k ↦ by
    have hle : MeasurableSpace.comap (rademacherProcess k) inferInstance ≤ ℋ k := by
      dsimp only [ℋ, Filtration.natural]
      exact le_iSup₂_of_le k le_rfl le_rfl
    exact (comap_measurable (rademacherProcess k)).mono hle le_rfl
  have hindep_all : iIndepFun rademacherProcess μ :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinMeasure)
      (X := fun _ b ↦ rademacherVal b) (fun _ ↦ measurable_of_countable _)
  have hindep_step : ∀ k,
      Indep (MeasurableSpace.comap (rademacherProcess (k + 1)) inferInstance) (ℋ k) μ :=
    fun k ↦ hindep_all.indep_comap_natural_of_lt stronglyMeasurable_rademacherProcess
      (Nat.lt_succ_self k)
  have hlaw : ∀ k, μ.map (Function.eval k) = fairCoinMeasure :=
    fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairCoinMeasure) k
  have hmean : ∀ k, ∫ ω, rademacherProcess k ω ∂μ = 0 := fun k ↦ by
    have heq : ∫ ω, rademacherVal (ω k) ∂μ = ∫ b, rademacherVal b ∂(μ.map (Function.eval k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_countable rademacherVal).aestronglyMeasurable).symm
    change ∫ ω, rademacherVal (ω k) ∂μ = 0
    rw [heq, hlaw k, integral_fairCoinMeasure, rademacherVal, rademacherVal]
    norm_num
  have hvar : ∀ k, ∫ ω, rademacherProcess k ω ^ 2 ∂μ = 1 := fun k ↦ by
    have hval1 : ∀ ω, rademacherProcess k ω ^ 2 = 1 := fun ω ↦ by
      dsimp only [rademacherProcess]; cases ω k <;> simp [rademacherVal]
    simp_rw [hval1]
    simp [probReal_univ]
  exact ⟨hb, hm, hmean, hvar, hindep_step⟩

/-- Closed-loop recursive construction of the input trajectory $u_k(\omega)$ under self-regulating
excitation for any `SISOPlant n` ($n > 0$). -/
noncomputable def closedLoopInput {n : ℕ} (G : SISOPlant n) (hn : 0 < n)
    (P₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hP₀ : P₀.PosDef)
    (uBar : ℕ → ℝ) (w : ℕ → ℝ) (σ₀ β : ℝ) : ℕ → ℝ
  | 0 =>
    have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
    let p₀ := rlsCovMaxEig hP₀ (fun _ ↦ 0) 0
    uBar 0 + selfRegulatingSigma σ₀ p₀ β p₀ * w 0
  | k + 1 =>
    have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
    let uPrev : ℕ → ℝ := fun t ↦ if _ : t ≤ k then closedLoopInput G hn P₀ hP₀ uBar w σ₀ β t else 0
    let φPrev : ℕ → Fin n ⊕ Fin n → ℝ := fun t ↦ regressorVec n uPrev (G.output uPrev) t
    let p₀ := rlsCovMaxEig hP₀ φPrev 0
    let pk := rlsCovMaxEig hP₀ φPrev (k + 1)
    uBar (k + 1) + selfRegulatingSigma σ₀ p₀ β pk * w (k + 1)
termination_by k => k

private lemma closedLoopInput_fixedPoint {n : ℕ} (G : SISOPlant n) (hn : 0 < n)
    (P₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hP₀ : P₀.PosDef)
    (uBar : ℕ → ℝ) (w : ℕ → ℝ) (σ₀ β : ℝ) :
    let u := closedLoopInput G hn P₀ hP₀ uBar w σ₀ β
    let φ := fun k ↦ regressorVec n u (G.output u) k
    let σ := fun k ↦ selfRegulatingSigma σ₀
      (@rlsCovMaxEig _ _ _ ⟨Sum.inl ⟨0, hn⟩⟩ P₀ hP₀ φ 0) β
      (@rlsCovMaxEig _ _ _ ⟨Sum.inl ⟨0, hn⟩⟩ P₀ hP₀ φ k)
    ∀ k, u k = uBar k + σ k * w k := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  intro u φ σ k
  have hout_causal : ∀ (u₁ u₂ : ℕ → ℝ) (t : ℕ), (∀ s < t, u₁ s = u₂ s) →
      G.output u₁ t = G.output u₂ t := by
    intro u₁ u₂ t hu
    rw [G.output_eq_sum_impulse, G.output_eq_sum_impulse]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hu l (Finset.mem_range.mp hl)]
  have hreg_causal : ∀ (u₁ u₂ : ℕ → ℝ) (t : ℕ), (∀ s < t, u₁ s = u₂ s) →
      regressorVec n u₁ (G.output u₁) t = regressorVec n u₂ (G.output u₂) t := by
    intro u₁ u₂ t hu
    ext (j | j) <;> simp only [regressorVec_inl, regressorVec_inr] <;> split_ifs with hj
    · rw [hout_causal u₁ u₂ (t - 1 - j.1) (fun s hs ↦ hu s (by omega))]
    · rfl
    · exact hu (t - 1 - j.1) (by omega)
    · rfl
  have hcov_causal : ∀ (φ₁ φ₂ : ℕ → Fin n ⊕ Fin n → ℝ) (m : ℕ),
      (∀ t < m, φ₁ t = φ₂ t) → rlsCov P₀ φ₁ m = rlsCov P₀ φ₂ m := by
    intro φ₁ φ₂ m
    induction m with
    | zero => intro _; simp [rlsCov_zero]
    | succ m ihm =>
      intro hφ
      rw [rlsCov_succ, rlsCov_succ, ihm (fun t ht ↦ hφ t (Nat.lt_succ_of_lt ht)),
        hφ m (Nat.lt_succ_self m)]
  have heig_causal : ∀ (φ₁ φ₂ : ℕ → Fin n ⊕ Fin n → ℝ) (m : ℕ),
      (∀ t < m, φ₁ t = φ₂ t) → rlsCovMaxEig hP₀ φ₁ m = rlsCovMaxEig hP₀ φ₂ m := by
    intro φ₁ φ₂ m hφ
    rw [rlsCovMaxEig_def, rlsCovMaxEig_def]
    exact isHermitian_maxEigenvalue_eq (hcov_causal φ₁ φ₂ m hφ) _ _
  cases k with
  | zero =>
    dsimp only [u, σ]
    rw [closedLoopInput]
    rfl
  | succ k =>
    dsimp only [u, σ]
    rw [closedLoopInput]
    let uPrev : ℕ → ℝ :=
      fun t ↦ if _ : t ≤ k then closedLoopInput G hn P₀ hP₀ uBar w σ₀ β t else 0
    let φPrev : ℕ → Fin n ⊕ Fin n → ℝ := fun t ↦ regressorVec n uPrev (G.output uPrev) t
    have hφ_agree : ∀ t < k + 2, φPrev t = φ t := fun t ht ↦
      hreg_causal uPrev u t fun s hs ↦ by
        have hsk : s ≤ k := by omega
        simp [uPrev, u, hsk]
    have hp0_eq : rlsCovMaxEig hP₀ φPrev 0 = rlsCovMaxEig hP₀ φ 0 := rfl
    have hpk_eq : rlsCovMaxEig hP₀ φPrev (k + 1) = rlsCovMaxEig hP₀ φ (k + 1) :=
      heig_causal φPrev φ (k + 1) (fun t ht ↦ hφ_agree t (by omega))
    rw [hp0_eq, hpk_eq]

/-- **Joint intended-domain non-vacuity and Example `\label{ex:three_case}` Case 3 theorem**:
the third-order system $G(q) = \frac{0.5 q^2 - 0.2 q + 0.1}{q^3 - 0.8 q^2 - 0.03 q + 0.09}$,
two-tone multisine nominal input $\bar u_k = \sin(0.3 k) + \sin(0.75 k + 0.4)$, initial covariance
$P_0 = 10 I_6$, $\hat\theta_0 = 0$, $\sigma_0 = 0.5$, and $\beta = 0.8$ on the infinite Rademacher
product probability space jointly satisfy every hypothesis of
Proposition `\label{prop:information_bound}` and Theorem `\label{thm:self_regulating}`, yielding
almost-sure parameter convergence $\hat\theta_k \to \theta$ with vanishing excitation
$\sigma_k \to 0$ and $\sigma_k / p_k \to \infty$. -/
theorem exists_exampleThreeCase_selfRegulating_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℋ : Filtration ℕ mΩ)
      (P₀ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) (hP₀ : P₀.PosDef)
      (uBar : ℕ → ℝ) (w : ℕ → Ω → ℝ)
      (u : ℕ → Ω → ℝ) (φ : ℕ → Ω → Fin 3 ⊕ Fin 3 → ℝ) (σ : ℕ → Ω → ℝ),
      exampleThreeCasePlant.IsStable ∧
      exampleThreeCasePlant.IsMinimal ∧
      P₀ = (10 : ℝ) • 1 ∧
      (∀ k, uBar k = Real.sin (3 / 10 * (k : ℝ)) + Real.sin (3 / 4 * (k : ℝ) + 2 / 5)) ∧
      (∀ k, |uBar k| ≤ 2) ∧
      (∀ k ω, |w k ω| ≤ 1) ∧
      (∀ k, Measurable[ℋ k] (w k)) ∧
      (∀ k, ∫ ω, w k ω ∂μ = 0) ∧
      (∀ k, ∫ ω, w k ω ^ 2 ∂μ = 1) ∧
      (∀ k, Indep (MeasurableSpace.comap (w (k + 1)) inferInstance) (ℋ k) μ) ∧
      (∀ k ω, φ k ω = regressorVec 3 (fun t ↦ u t ω)
        (exampleThreeCasePlant.output (fun t ↦ u t ω)) k) ∧
      (∀ k ω, σ k ω = selfRegulatingSigma (1 / 2)
        (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) 0) (4 / 5)
        (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k)) ∧
      (∀ k ω, u k ω = uBar k + σ k ω * w k ω) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun k ↦ σ k ω) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (fisherInfo_isHermitian (fun t ↦ φ t ω) k).minEigenvalue)
          atTop atTop ∧
        Tendsto (rlsEstimate P₀ 0 (fun t ↦ φ t ω)
          (exampleThreeCasePlant.output (fun t ↦ u t ω)))
          atTop (𝓝 exampleThreeCasePlant.paramVec) ∧
        Tendsto (fun k ↦ σ k ω / rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k) atTop atTop) := by
  let Ω := ℕ → Bool
  let μ := rademacherSeqMeasure
  let ℋ := Filtration.natural rademacherProcess stronglyMeasurable_rademacherProcess
  let P₀ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := (10 : ℝ) • 1
  have hP₀ : P₀.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10)
  let uBar : ℕ → ℝ := fun k ↦ Real.sin (3 / 10 * (k : ℝ)) + Real.sin (3 / 4 * (k : ℝ) + 2 / 5)
  have huBar_bdd : ∀ k, |uBar k| ≤ 2 := fun k ↦ by
    dsimp only [uBar]
    linarith [abs_add_le (Real.sin (3 / 10 * (k : ℝ))) (Real.sin (3 / 4 * (k : ℝ) + 2 / 5)),
      Real.abs_sin_le_one (3 / 10 * (k : ℝ)), Real.abs_sin_le_one (3 / 4 * (k : ℝ) + 2 / 5)]
  obtain ⟨hw_bdd, hw_meas, hw_mean, hw_var, hw_indep⟩ := rademacherProcess_properties
  let u : ℕ → Ω → ℝ := fun k ω ↦
    closedLoopInput exampleThreeCasePlant (by norm_num) P₀ hP₀ uBar
      (fun t ↦ rademacherProcess t ω) (1 / 2) (4 / 5) k
  let φ : ℕ → Ω → Fin 3 ⊕ Fin 3 → ℝ := fun k ω ↦
    regressorVec 3 (fun t ↦ u t ω) (exampleThreeCasePlant.output (fun t ↦ u t ω)) k
  let σ : ℕ → Ω → ℝ := fun k ω ↦
    selfRegulatingSigma (1 / 2) (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) 0) (4 / 5)
      (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k)
  have hu_def : ∀ k ω, u k ω = uBar k + σ k ω * rademacherProcess k ω := fun k ω ↦
    closedLoopInput_fixedPoint exampleThreeCasePlant (by norm_num) P₀ hP₀ uBar
      (fun t ↦ rademacherProcess t ω) (1 / 2) (4 / 5) k
  have hconv := exampleThreeCasePlant.selfRegulating_convergence
    exampleThreeCasePlant_isStable exampleThreeCasePlant_isMinimal
    μ ℋ P₀ hP₀ 0 uBar 2 (by norm_num) huBar_bdd
    rademacherProcess 1 one_pos hw_bdd hw_meas hw_mean hw_var hw_indep
    (1 / 2) (4 / 5) (by norm_num) (by norm_num) (by norm_num)
    u φ σ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hu_def
  exact ⟨Ω, inferInstance, μ, inferInstance, ℋ, P₀, hP₀, uBar, rademacherProcess, u, φ, σ,
    exampleThreeCasePlant_isStable, exampleThreeCasePlant_isMinimal, rfl,
    fun _ ↦ rfl, huBar_bdd, hw_bdd, hw_meas, hw_mean, hw_var, hw_indep,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, hu_def, hconv⟩

end ExampleThreeCase

/-! ### Non-Minimal Counterexample for Source Discrepancies (`README.md#formalization-notes`) -/

section NonMinimalCounterexample

/-- Second-order asymptotically stable SISO plant with a pole-zero cancellation at $q = 1/2$:
$$G(q) = \frac{q - 1/2}{(q - 1/2)(q - 1/4)} = \frac{q - 1/2}{q^2 - \frac{3}{4} q + \frac{1}{8}},$$
which has distinct stable poles at $1/2$ and $1/4$ and nonzero numerator coefficients
$b_1 = 1, b_2 = -1/2$, yet is non-minimal as a second-order representation. -/
noncomputable def nonMinimalStablePlant : SISOPlant 2 where
  a := ![-3 / 4, 1 / 8]
  b := ![1, -1 / 2]

/-- Exact impulse response of `nonMinimalStablePlant`: $g_0 = 0$ and $g_d = (1/4)^{d-1}$ for
$d \ge 1$. -/
theorem nonMinimalStablePlant_impulse_eq (d : ℕ) :
    nonMinimalStablePlant.impulse d = if d = 0 then 0 else (1 / 4 : ℝ) ^ (d - 1) := by
  induction d using Nat.strong_induction_on with | ind d ih =>
    match d with
    | 0 => simp [SISOPlant.impulse_zero]
    | 1 =>
      rw [nonMinimalStablePlant.impulse_succ 0, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, le_refl, ↓reduceIte, Nat.sub_zero,
        SISOPlant.impulse_zero, mul_zero]
      simp only [nonMinimalStablePlant]
      norm_num
    | 2 =>
      have h1 := ih 1 (by omega)
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero] at h1
      rw [nonMinimalStablePlant.impulse_succ 1, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_le, le_refl, Nat.sub_zero, Nat.sub_self,
        h1, SISOPlant.impulse_zero]
      simp only [nonMinimalStablePlant]
      norm_num
    | k + 3 =>
      have hk1 := ih (k + 2) (by omega)
      have hk2 := ih (k + 1) (by omega)
      have hne2 : k + 2 ≠ 0 := by omega
      have hne1 : k + 1 ≠ 0 := by omega
      have hne3 : k + 3 ≠ 0 := by omega
      simp only [hne2, hne1, ↓reduceIte] at hk1 hk2
      rw [nonMinimalStablePlant.impulse_succ (k + 2), Fin.sum_univ_two, Fin.sum_univ_two]
      have hc0 : (0 : ℕ) ≤ k + 2 := by omega
      have hc1 : (1 : ℕ) ≤ k + 2 := by omega
      have hn0 : (0 : ℕ) ≠ k + 2 := by omega
      have hn1 : (1 : ℕ) ≠ k + 2 := by omega
      have hs0 : k + 2 - 0 = k + 2 := by omega
      have hs1 : k + 2 - 1 = k + 1 := by omega
      have hs2 : k + 3 - 1 = k + 2 := by omega
      have hs3 : k + 1 - 1 = k := by omega
      simp only [hne3, Fin.val_zero, Fin.val_one, hc0, hc1, hn0, hn1, ↓reduceIte,
        hs0, hs1, hs2, hk1, hk2, hs3]
      simp only [nonMinimalStablePlant, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        pow_succ]
      ring

/-- `nonMinimalStablePlant` is asymptotically (BIBO) stable, has distinct stable poles in $(-1, 1)$
and nonzero numerator coefficients, yet fails `IsMinimal` and causes the regressor sequence to lie
in a proper subspace $v^\top \phi_k = 0$ for all $k \in \mathbb{N}$ and all inputs $u$, refuting
Proposition `\label{prop:information_bound}` and Theorem `\label{thm:self_regulating}` when the
minimality hypothesis is omitted. -/
theorem exists_nonminimal_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℋ : Filtration ℕ mΩ)
      (P₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hP₀ : P₀.PosDef)
      (uBar : ℕ → ℝ) (w : ℕ → Ω → ℝ)
      (u : ℕ → Ω → ℝ) (φ : ℕ → Ω → Fin 2 ⊕ Fin 2 → ℝ) (σ : ℕ → Ω → ℝ)
      (v : Fin 2 ⊕ Fin 2 → ℝ),
      nonMinimalStablePlant.IsStable ∧
      ¬ nonMinimalStablePlant.IsMinimal ∧
      v ≠ 0 ∧
      (∀ k, |uBar k| ≤ 0) ∧
      (∀ k ω, |w k ω| ≤ 1) ∧
      (∀ k, Measurable[ℋ k] (w k)) ∧
      (∀ k, ∫ ω, w k ω ∂μ = 0) ∧
      (∀ k, ∫ ω, w k ω ^ 2 ∂μ = 1) ∧
      (∀ k, Indep (MeasurableSpace.comap (w (k + 1)) inferInstance) (ℋ k) μ) ∧
      (∀ k ω, φ k ω = regressorVec 2 (fun t ↦ u t ω)
        (nonMinimalStablePlant.output (fun t ↦ u t ω)) k) ∧
      (∀ k ω, σ k ω = selfRegulatingSigma 1
        (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) 0) (1 / 2)
        (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k)) ∧
      (∀ k ω, u k ω = uBar k + σ k ω * w k ω) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
        ∀ᵐ ω ∂μ,
          (c * σ (k - 1) ω ^ 2) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ≤
            condExpMatrix μ (ℋ (k - 1))
              (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (k + 5) -
                fisherInfo (fun t ↦ φ t ω') k) ω) ∧
      (∀ ω,
        (∀ k, (fisherInfo_isHermitian (fun t ↦ φ t ω) k).minEigenvalue = 0) ∧
        (∀ k, 1 ≤ rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k) ∧
        (∀ k, 1 ≤ σ k ω) ∧
        ¬ Tendsto (rlsEstimate P₀ 0 (fun t ↦ φ t ω)
          (nonMinimalStablePlant.output (fun t ↦ u t ω)))
          atTop (𝓝 nonMinimalStablePlant.paramVec)) := by
  have hstable : nonMinimalStablePlant.IsStable := by
    rw [SISOPlant.isStable_def, ← summable_nat_add_iff 1]
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).congr
      fun k ↦ ?_
    rw [nonMinimalStablePlant_impulse_eq (k + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hout_red : ∀ (inp : ℕ → ℝ) (t : ℕ),
      nonMinimalStablePlant.output inp (t + 1) =
        (1 / 4 : ℝ) * nonMinimalStablePlant.output inp t + inp t := by
    intro inp t
    rw [nonMinimalStablePlant.output_eq_sum_impulse inp (t + 1),
      nonMinimalStablePlant.output_eq_sum_impulse inp t]
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, nonMinimalStablePlant_impulse_eq 1]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : l < t := Finset.mem_range.mp hl
    have hne1 : t + 1 - l ≠ 0 := by omega
    have hne2 : t - l ≠ 0 := by omega
    rw [nonMinimalStablePlant_impulse_eq (t + 1 - l), nonMinimalStablePlant_impulse_eq (t - l)]
    simp only [hne1, hne2, ↓reduceIte]
    have hsub : t + 1 - l - 1 = (t - l - 1) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  -- Null vector v = (-1, 1/4, 0, -1): vᵀ φ_k = y_{k-1} - (1/4) y_{k-2} - u_{k-2} = 0 for all k!
  let v : Fin 2 ⊕ Fin 2 → ℝ
    | Sum.inl 0 => -1
    | Sum.inl 1 => 1 / 4
    | Sum.inr 0 => 0
    | Sum.inr 1 => -1
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 (Sum.inr 1)
    norm_num [v] at this
  have hv_dot_zero : ∀ (inp : ℕ → ℝ) (k : ℕ),
      v ⬝ᵥ regressorVec 2 inp (nonMinimalStablePlant.output inp) k = 0 := by
    intro inp k
    rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [v, regressorVec_inl, regressorVec_inr, Fin.val_zero, Fin.val_one, zero_mul,
      zero_add]
    match k with
    | 0 => simp
    | 1 => simp [SISOPlant.output_zero]
    | m + 2 =>
      have h0 : 0 < m + 2 := by omega
      have h1 : 1 < m + 2 := by omega
      have hs0 : m + 2 - 1 - 0 = m + 1 := by omega
      have hs1 : m + 2 - 1 - 1 = m := by omega
      simp only [h0, h1, ↓reduceIte, hs0, hs1]
      rw [hout_red inp m]
      ring
  have hnot_min : ¬ nonMinimalStablePlant.IsMinimal := by
    intro hmin
    have hc0 : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → nonMinimalStablePlant.channelCoeff v d = 0 := by
      intro d hd1 hd4
      have hsplit := nonMinimalStablePlant.dotProduct_regressor_split v
        (fun t ↦ if t = 0 then 1 else 0) 0 d
      rw [hv_dot_zero _ d] at hsplit
      have hpast0 : (fun t ↦ if t < 0 then (if t = 0 then (1 : ℝ) else 0) else 0) =
          fun _ ↦ 0 := by ext t; simp
      rw [hpast0, hv_dot_zero _ d, zero_add] at hsplit
      have hsum : ∑ l ∈ Finset.Ico 0 d,
          nonMinimalStablePlant.channelCoeff v (d - l) * (if l = 0 then 1 else 0) =
          nonMinimalStablePlant.channelCoeff v d := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro l _ hl0; simp [hl0]
        · intro hnot; exact (hnot (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim
      linarith
    exact hv_ne (nonMinimalStablePlant.eq_zero_of_forall_channelCoeff_eq_zero hmin hc0)
  let Ω := ℕ → Bool
  let μ := rademacherSeqMeasure
  let ℋ := Filtration.natural rademacherProcess stronglyMeasurable_rademacherProcess
  let P₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 1
  have hP₀ : P₀.PosDef := Matrix.PosDef.one
  let uBar : ℕ → ℝ := fun _ ↦ 0
  obtain ⟨hw_bdd, hw_meas, hw_mean, hw_var, hw_indep⟩ := rademacherProcess_properties
  let u : ℕ → Ω → ℝ := fun k ω ↦
    closedLoopInput nonMinimalStablePlant (by norm_num) P₀ hP₀ uBar
      (fun t ↦ rademacherProcess t ω) 1 (1 / 2) k
  let φ : ℕ → Ω → Fin 2 ⊕ Fin 2 → ℝ := fun k ω ↦
    regressorVec 2 (fun t ↦ u t ω) (nonMinimalStablePlant.output (fun t ↦ u t ω)) k
  let σ : ℕ → Ω → ℝ := fun k ω ↦
    selfRegulatingSigma 1 (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) 0) (1 / 2)
      (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k)
  have hu_def : ∀ k ω, u k ω = uBar k + σ k ω * rademacherProcess k ω := fun k ω ↦
    closedLoopInput_fixedPoint nonMinimalStablePlant (by norm_num) P₀ hP₀ uBar
      (fun t ↦ rademacherProcess t ω) 1 (1 / 2) k
  have hv_φ_zero : ∀ k ω, v ⬝ᵥ φ k ω = 0 := fun k ω ↦ hv_dot_zero (fun t ↦ u t ω) k
  have hF_mulVec_zero : ∀ k ω, fisherInfo (fun t ↦ φ t ω) k *ᵥ v = 0 := by
    intro k ω
    rw [fisherInfo_def, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_comm (φ i ω) v, hv_φ_zero i ω,
      zero_smul]
  have hv_vv_pos : 0 < v ⬝ᵥ v := by
    rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [v]
  have hp0_eq_one : ∀ ψ, rlsCovMaxEig hP₀ ψ 0 = 1 := fun ψ ↦ by
    simp [rlsCovMaxEig_def, rlsCov_zero, P₀, Matrix.IsHermitian.maxEigenvalue_one]
  have hpath : ∀ ω,
      (∀ k, (fisherInfo_isHermitian (fun t ↦ φ t ω) k).minEigenvalue = 0) ∧
      (∀ k, 1 ≤ rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k) ∧
      (∀ k, 1 ≤ σ k ω) ∧
      ¬ Tendsto (rlsEstimate P₀ 0 (fun t ↦ φ t ω)
        (nonMinimalStablePlant.output (fun t ↦ u t ω)))
        atTop (𝓝 nonMinimalStablePlant.paramVec) := by
    intro ω
    have heig0 : ∀ k, (fisherInfo_isHermitian (fun t ↦ φ t ω) k).minEigenvalue = 0 := fun k ↦ by
      have hnn := (fisherInfo_isHermitian (fun t ↦ φ t ω) k).posSemidef_iff_minEigenvalue_nonneg.mp
        (fisherInfo_posSemidef (fun t ↦ φ t ω) k)
      have hq := (fisherInfo_isHermitian (fun t ↦ φ t ω) k).minEigenvalue_mul_dotProduct_le v
      rw [hF_mulVec_zero k ω, dotProduct_zero] at hq
      exact le_antisymm (nonpos_of_mul_nonpos_left hq hv_vv_pos) hnn
    have hpk_ge1 : ∀ k, 1 ≤ rlsCovMaxEig hP₀ (fun t ↦ φ t ω) k := fun k ↦ by
      rw [rlsCovMaxEig_eq_inv_minEigenvalue_inv]
      have hinv_v : (rlsCov P₀ (fun t ↦ φ t ω) k)⁻¹ *ᵥ v = v := by
        rw [rlsCov_inv_eq_add_fisherInfo hP₀ (fun t ↦ φ t ω) k, Matrix.add_mulVec,
          hF_mulVec_zero k ω, add_zero]
        simp [P₀]
      have hq :=
        (rlsCov_posDef hP₀ (fun t ↦ φ t ω) k).inv.isHermitian.minEigenvalue_mul_dotProduct_le v
      rw [hinv_v] at hq
      have hmin_le1 : (rlsCov_posDef hP₀ (fun t ↦ φ t ω) k).inv.isHermitian.minEigenvalue ≤ 1 :=
        le_of_mul_le_mul_right (by linarith) hv_vv_pos
      simpa only [inv_one] using
        inv_anti₀ (rlsCov_posDef hP₀ (fun t ↦ φ t ω) k).inv.minEigenvalue_pos hmin_le1
    have hσ_ge1 : ∀ k, 1 ≤ σ k ω := fun k ↦ by
      dsimp only [σ]
      rw [hp0_eq_one, selfRegulatingSigma_def, div_one, one_mul]
      exact Real.one_le_rpow (hpk_ge1 k) (by norm_num)
    have hnot_conv : ¬ Tendsto (rlsEstimate P₀ 0 (fun t ↦ φ t ω)
        (nonMinimalStablePlant.output (fun t ↦ u t ω)))
        atTop (𝓝 nonMinimalStablePlant.paramVec) := by
      have hPv : ∀ k, rlsCov P₀ (fun t ↦ φ t ω) k *ᵥ v = v := by
        intro k
        have hinv_v : (rlsCov P₀ (fun t ↦ φ t ω) k)⁻¹ *ᵥ v = v := by
          rw [rlsCov_inv_eq_add_fisherInfo hP₀ (fun t ↦ φ t ω) k, Matrix.add_mulVec,
            hF_mulVec_zero k ω, add_zero]
          simp [P₀]
        have hdet : IsUnit (rlsCov P₀ (fun t ↦ φ t ω) k).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp (rlsCov_posDef hP₀ (fun t ↦ φ t ω) k).isUnit
        calc rlsCov P₀ (fun t ↦ φ t ω) k *ᵥ v
            = rlsCov P₀ (fun t ↦ φ t ω) k *ᵥ ((rlsCov P₀ (fun t ↦ φ t ω) k)⁻¹ *ᵥ v) := by
                rw [hinv_v]
          _ = (rlsCov P₀ (fun t ↦ φ t ω) k * (rlsCov P₀ (fun t ↦ φ t ω) k)⁻¹) *ᵥ v := by
                rw [Matrix.mulVec_mulVec]
          _ = v := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      have hv_est_zero : ∀ k,
          v ⬝ᵥ rlsEstimate P₀ 0 (fun t ↦ φ t ω)
            (nonMinimalStablePlant.output (fun t ↦ u t ω)) k = 0 := by
        intro k
        have hy_eq : nonMinimalStablePlant.output (fun t ↦ u t ω) =
            fun i ↦ φ i ω ⬝ᵥ nonMinimalStablePlant.paramVec := by
          ext i; exact nonMinimalStablePlant.output_eq_dotProduct_paramVec (fun t ↦ u t ω) i
        rw [hy_eq]
        have herr := rlsEstimate_sub_eq hP₀ 0 nonMinimalStablePlant.paramVec (fun t ↦ φ t ω) k
        have hsymm : (rlsCov P₀ (fun t ↦ φ t ω) k)ᵀ = rlsCov P₀ (fun t ↦ φ t ω) k := by
          have hH := (rlsCov_posDef hP₀ (fun t ↦ φ t ω) k).isHermitian
          rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
        have hdot_err : v ⬝ᵥ (rlsEstimate P₀ 0 (fun t ↦ φ t ω)
            (fun i ↦ φ i ω ⬝ᵥ nonMinimalStablePlant.paramVec) k -
            nonMinimalStablePlant.paramVec) =
            - (v ⬝ᵥ nonMinimalStablePlant.paramVec) := by
          rw [herr]
          have hP0_inv : P₀⁻¹ = 1 := by simp [P₀]
          rw [hP0_inv, Matrix.mul_one, dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
            hPv k, zero_sub, dotProduct_neg]
        rw [dotProduct_sub] at hdot_err
        linarith
      have hv_theta : v ⬝ᵥ nonMinimalStablePlant.paramVec = 41 / 32 := by
        rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [v, SISOPlant.paramVec_inl, SISOPlant.paramVec_inr, nonMinimalStablePlant,
          Fin.isValue]
        norm_num
      intro hconv
      have hcont : Continuous (fun x : Fin 2 ⊕ Fin 2 → ℝ ↦ v ⬝ᵥ x) := by
        change Continuous (fun x : Fin 2 ⊕ Fin 2 → ℝ ↦ ∑ i, v i * x i)
        have hsum : ∀ (s : Finset (Fin 2 ⊕ Fin 2)),
            Continuous (fun x : Fin 2 ⊕ Fin 2 → ℝ ↦ ∑ i ∈ s, v i * x i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (continuous_const.mul (continuous_apply a)).add ih
        exact hsum Finset.univ
      have hlim := (hcont.tendsto _).comp hconv
      have hzero_lim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
          (𝓝 (v ⬝ᵥ nonMinimalStablePlant.paramVec)) :=
        hlim.congr fun k ↦ hv_est_zero k
      have heq := tendsto_nhds_unique tendsto_const_nhds hzero_lim
      rw [hv_theta] at heq
      norm_num at heq
    exact ⟨heig0, hpk_ge1, hσ_ge1, hnot_conv⟩
  have hrefute_info : ¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ᵐ ω ∂μ,
        (c * σ (k - 1) ω ^ 2) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ≤
          condExpMatrix μ (ℋ (k - 1))
            (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (k + 5) -
              fisherInfo (fun t ↦ φ t ω') k) ω := by
    rintro ⟨c, hc_pos, hinfo⟩
    have hae := hinfo 1 le_rfl
    let ΔF : Ω → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      fun ω' ↦ fisherInfo (fun t ↦ φ t ω') 6 - fisherInfo (fun t ↦ φ t ω') 1
    have hΔFv : ∀ ω', ΔF ω' *ᵥ v = 0 := fun ω' ↦ by
      dsimp only [ΔF]
      rw [Matrix.sub_mulVec, hF_mulVec_zero 6 ω', hF_mulVec_zero 1 ω', sub_self]
    have hΔF_int : ∀ p q, Integrable (fun ω' ↦ ΔF ω' p q) μ := by
      obtain ⟨_, _, _, hφ_m, _⟩ :=
        selfRegulating_adapted nonMinimalStablePlant (by norm_num) ℋ P₀ hP₀ uBar
          rademacherProcess hw_meas 1 (1 / 2) u φ σ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hu_def
      have hu_all_le1 : ∀ t ω', |u t ω'| ≤ 1 := fun t ω' ↦ by
        have hpk_eq1 : rlsCovMaxEig hP₀ (fun s ↦ φ s ω') t = 1 :=
          le_antisymm
            ((rlsCovMaxEig_antitone hP₀ (fun s ↦ φ s ω') (Nat.zero_le t)).trans_eq (hp0_eq_one _))
            ((hpath ω').2.1 t)
        have hσ_eq1 : σ t ω' = 1 := by
          dsimp only [σ]; rw [hp0_eq_one, hpk_eq1, selfRegulatingSigma_def]; norm_num
        rw [hu_def t ω', hσ_eq1]; simpa [uBar] using hw_bdd t ω'
      let B2 : ℝ := 2 * ((∑' d, |nonMinimalStablePlant.impulse d|) ^ 2 + 1) * 1 ^ 2
      have hB2_nn : 0 ≤ B2 := by positivity
      intro p q
      have hmeas : Measurable (fun ω' ↦ ΔF ω' p q) := by
        have hfun : (fun ω' ↦ ΔF ω' p q) =
            fun ω' ↦ ∑ i ∈ Finset.Ico 1 6, φ i ω' p * φ i ω' q := by
          ext ω'; dsimp only [ΔF]
          rw [fisherInfo_sub_of_le (fun t ↦ φ t ω') (by norm_num : 1 ≤ 6), Matrix.sum_apply]
          rfl
        rw [hfun]
        exact Finset.measurable_sum _ fun i _ ↦
          ((hφ_m i p).mono (ℋ.le i) le_rfl).mul ((hφ_m i q).mono (ℋ.le i) le_rfl)
      refine Integrable.mono' (integrable_const (5 * B2)) hmeas.aestronglyMeasurable
        (ae_of_all _ fun ω' ↦ ?_)
      rw [Real.norm_eq_abs]
      have hsum_eq : ΔF ω' p q = ∑ i ∈ Finset.Ico 1 6, φ i ω' p * φ i ω' q := by
        dsimp only [ΔF]
        rw [fisherInfo_sub_of_le (fun t ↦ φ t ω') (by norm_num : 1 ≤ 6), Matrix.sum_apply]
        rfl
      rw [hsum_eq]
      calc |∑ i ∈ Finset.Ico 1 6, φ i ω' p * φ i ω' q|
          ≤ ∑ i ∈ Finset.Ico 1 6, |φ i ω' p * φ i ω' q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Ico 1 6, B2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hnorm := nonMinimalStablePlant.regressor_norm_sq_le_of_isStable hstable
              zero_le_one (fun t ↦ hu_all_le1 t ω') i
            have hp_le : |φ i ω' p| ≤ Real.sqrt B2 := by
              have h1 : φ i ω' p * φ i ω' p ≤ φ i ω' ⬝ᵥ φ i ω' :=
                Finset.single_le_sum (f := fun r ↦ φ i ω' r * φ i ω' r)
                  (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ p)
              rw [← Real.sqrt_sq_eq_abs, sq]; exact Real.sqrt_le_sqrt (h1.trans hnorm)
            have hq_le : |φ i ω' q| ≤ Real.sqrt B2 := by
              have h1 : φ i ω' q * φ i ω' q ≤ φ i ω' ⬝ᵥ φ i ω' :=
                Finset.single_le_sum (f := fun r ↦ φ i ω' r * φ i ω' r)
                  (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ q)
              rw [← Real.sqrt_sq_eq_abs, sq]; exact Real.sqrt_le_sqrt (h1.trans hnorm)
            rw [abs_mul]
            exact (mul_le_mul hp_le hq_le (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
              (Real.mul_self_sqrt hB2_nn)
        _ = 5 * B2 := by norm_num
    have hint_lhs_le : ∀ᵐ ω ∂μ,
        c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (condExpMatrix μ (ℋ 0) ΔF ω *ᵥ v) := by
      filter_upwards [hae] with ω hω
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hω)).2 v
      simp only [Nat.sub_self, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
      have hσ0_ge1 : 1 ≤ σ 0 ω ^ 2 := by
        have h1 := (hpath ω).2.2.1 0
        nlinarith
      have hle : c * (v ⬝ᵥ v) ≤ c * σ 0 ω ^ 2 * (v ⬝ᵥ v) := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hσ0_ge1 hc_pos.le) hv_vv_pos.le
        simpa only [mul_one] using hmul
      exact hle.trans hpsd
    have hquad_int : Integrable (fun ω ↦ v ⬝ᵥ (condExpMatrix μ (ℋ 0) ΔF ω *ᵥ v)) μ := by
      have hfun : (fun ω ↦ v ⬝ᵥ (condExpMatrix μ (ℋ 0) ΔF ω *ᵥ v)) =
          fun ω ↦ ∑ p, ∑ q, (v p * v q) * μ[fun ω' ↦ ΔF ω' p q | ℋ 0] ω := by
        ext ω; simp only [dotProduct, Matrix.mulVec, condExpMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfun]
      exact integrable_finsetSum _ fun p _ ↦
        integrable_finsetSum _ fun q _ ↦ integrable_condExp.const_mul _
    have hint_zero : ∫ ω, v ⬝ᵥ (condExpMatrix μ (ℋ 0) ΔF ω *ᵥ v) ∂μ = 0 := by
      have hfun : (fun ω ↦ v ⬝ᵥ (condExpMatrix μ (ℋ 0) ΔF ω *ᵥ v)) =
          fun ω ↦ ∑ p, ∑ q, (v p * v q) * μ[fun ω' ↦ ΔF ω' p q | ℋ 0] ω := by
        ext ω; simp only [dotProduct, Matrix.mulVec, condExpMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hraw : ∫ ω', (∑ p, ∑ q, (v p * v q) * ΔF ω' p q) ∂μ = 0 := by
        have h0 : (fun ω' ↦ ∑ p, ∑ q, (v p * v q) * ΔF ω' p q) = fun _ ↦ 0 := by
          ext ω'
          have heq : ∑ p, ∑ q, (v p * v q) * ΔF ω' p q = v ⬝ᵥ (ΔF ω' *ᵥ v) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [heq, hΔFv ω', dotProduct_zero]
        rw [h0, integral_zero]
      rw [hfun, integral_finsetSum _ fun p _ ↦
        integrable_finsetSum _ fun q _ ↦ integrable_condExp.const_mul _]
      have hpull : ∑ p, ∫ ω, ∑ q, (v p * v q) * μ[fun ω' ↦ ΔF ω' p q | ℋ 0] ω ∂μ =
          ∑ p, ∑ q, (v p * v q) * ∫ ω', ΔF ω' p q ∂μ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_finsetSum _ fun q _ ↦ integrable_condExp.const_mul _]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [integral_const_mul, integral_condExp (ℋ.le 0)]
      rw [hpull]
      have hraw2 : ∫ ω', (∑ p, ∑ q, (v p * v q) * ΔF ω' p q) ∂μ =
          ∑ p, ∑ q, (v p * v q) * ∫ ω', ΔF ω' p q ∂μ := by
        rw [integral_finsetSum _ fun p _ ↦
          integrable_finsetSum _ fun q _ ↦ (hΔF_int p q).const_mul _]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_finsetSum _ fun q _ ↦ (hΔF_int p q).const_mul _]
        exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
      linarith
    have hint_ge := integral_mono_ae (integrable_const (c * (v ⬝ᵥ v))) hquad_int hint_lhs_le
    rw [hint_zero, integral_const] at hint_ge
    simp only [probReal_univ, one_smul] at hint_ge
    linarith [mul_pos hc_pos hv_vv_pos]
  exact ⟨Ω, inferInstance, μ, inferInstance, ℋ, P₀, hP₀, uBar, rademacherProcess, u, φ, σ, v,
    hstable, hnot_min, hv_ne, fun _ ↦ by simp [uBar], hw_bdd, hw_meas, hw_mean, hw_var, hw_indep,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, hu_def, hrefute_info, hpath⟩

end NonMinimalCounterexample

end Papers.arxiv_2610_12353
