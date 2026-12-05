module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2609_28336.Causal
public import Papers.arxiv_2609_28336.CausalExamples
public import Papers.arxiv_2609_28336.CausalModel
public import Papers.arxiv_2609_28336.GaussianWarmupKnown

import Mathlib.LinearAlgebra.Matrix.PosDef
import Papers.arxiv_2609_28336.Basic
import Papers.arxiv_2609_28336.ConfidenceIntervals
import Papers.arxiv_2609_28336.GaussianGeneralLower
import Papers.arxiv_2609_28336.GaussianWarmup
import Papers.arxiv_2609_28336.GaussianWarmupAdaptive

/-!
# Causal Inference Gaussian Examples (`main.tex:788–817`)

Companion to `Papers/arxiv_2609_28336/CausalExamples.lean` formalizing Examples 2 and 3 of
Section 4 (`main.tex:788–817`) of Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- Example 2 (`causalGaussianClass`, `main.tex:788–798`): bivariate Gaussians with unknown positive
  definite covariance satisfying `|Σ i j| ≤ σ_max ^ 2`, product closure
  (`causalGaussianClass_hprod`), finite-sample and asymptotic `liminf` minimax lower bounds
  (`causal_gaussian_lb`, `causal_gaussian_lb_liminf`, `causal_gaussian_lb_liminf_unconfounded`),
  and matching adaptive Minkowski-difference upper bound (`causal_gaussian_ub`).
- Example 3 (`causalDiagGaussianClass`, `main.tex:799–808`): bivariate Gaussians with known
  diagonal covariance `Matrix.diagonal ![v₀, v₁]`, product closure
  (`causalDiagGaussianClass_hprod`), minimax lower bounds (`causal_diag_gaussian_lb`,
  `causal_diag_gaussian_lb_unconfounded`), and consistent logarithmic adaptive upper bound
  (`causal_diag_gaussian_ub`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_28336

section LocalHelpers

private lemma causal_eps_mem_epsFull' {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : ((1 - η) * q, η) ∈ epsFull := by
  rw [mem_epsFull_iff]
  exact ⟨mul_nonneg (sub_nonneg.mpr hη1) hq0, hη0, by nlinarith⟩

private lemma epsSet_half_le_logb8' {n : ℕ} {α ε₁ ε₂ : ℝ} (hα0 : 0 < α)
    (hε : (ε₁, ε₂) ∈ epsSet n (α / 2)) :
    ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / (α / 2)) / n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : Real.logb 2 (8 / (α / 2)) ≤ Real.logb 2 (24 / (α / 2)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr; norm_num)
  exact (mem_epsSet_iff.mp hε).2.2.trans (by gcongr)

private lemma integral_id_normalDist' (θ σ : ℝ) : ∫ x, x ∂(normalDist θ σ) = θ := by
  change ∫ x, x ∂gaussianReal θ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = θ
  exact integral_id_gaussianReal

private lemma liminf_ofReal_le' {f : ℕ → ℝ} {a : ℝ} {g : ℕ → ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 a)) (hle : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (f n) ≤ g n) :
    ENNReal.ofReal a ≤ liminf g atTop := by
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal (f n)) atTop (𝓝 (ENNReal.ofReal a)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf
  rw [← h1.liminf_eq]
  exact liminf_le_liminf hle

private lemma ciClassNonparamRand_subset_gaussian' {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)}
    {S : Set ℝ} {E : Set (ℝ × ℝ)} (hsub : ∀ θ : ℝ, ∀ σ ∈ S, normalDist θ σ ∈ PSet) :
    ciClassNonparamRand n α PSet E ⊆ ciClassGaussianRand n α S E := by
  intro ci hci θ σ hσ ε₁ ε₂ hε M hM
  have hcov := hci (normalDist θ σ) (hsub θ σ hσ) inferInstance ε₁ ε₂ hε M hM
  rwa [integral_id_normalDist'] at hcov

private lemma minimaxLengthGaussianRand_le_nonparamRand' {n : ℕ} {α σ ε₁ ε₂ : ℝ}
    {PSetCov PSetLen : Set (Measure ℝ)} {S : Set ℝ} {E : Set (ℝ × ℝ)}
    (hcov : ∀ θ : ℝ, ∀ s ∈ S, normalDist θ s ∈ PSetCov)
    (hlen : ∀ θ : ℝ, normalDist θ σ ∈ PSetLen) :
    minimaxLengthGaussianRand n α (ciClassGaussianRand n α S E) σ ε₁ ε₂ ≤
      minimaxLengthNonparamRand n α PSetLen (ciClassNonparamRand n α PSetCov E) ε₁ ε₂ := by
  rw [minimaxLengthGaussianRand_def, minimaxLengthNonparamRand_def]
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, le_trans ?_ hinf⟩
  refine le_iInf₂ fun ci hci ↦
    (iInf₂_le ci (ciClassNonparamRand_subset_gaussian' hcov hci)).trans ?_
  exact iSup_le fun θ ↦
    le_iSup_of_le (normalDist θ σ) (le_iSup_of_le (hlen θ) (le_iSup_of_le inferInstance le_rfl))

private lemma causal_minimax_le_of_marginal_lengths' {n : ℕ} {α q η R₀ R₁ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    {PSet : Set (Measure (ℝ × ℝ))} {I : Set (ℝ × ℝ)} {ci₀ ci₁ : ConfidenceInterval n}
    (hci : ciDiff ci₀ ci₁ ∈ ciClassATE n α PSet I)
    (hlen₀ : ∀ P ∈ PSet, IsProbabilityMeasure P →
      ∀ M₀ ∈ realisableModel (P.map Prod.fst) ((1 - η) * q) η,
        ENNReal.ofReal (1 - α / 4) ≤
          (Measure.pi fun _ : Fin n ↦ M₀) {z | ci₀.length z ≤ ENNReal.ofReal R₀})
    (hlen₁ : ∀ P ∈ PSet, IsProbabilityMeasure P →
      ∀ M₁ ∈ realisableModel (P.map Prod.snd) ((1 - η) * (1 - q)) η,
        ENNReal.ofReal (1 - α / 4) ≤
          (Measure.pi fun _ : Fin n ↦ M₁) {z | ci₁.length z ≤ ENNReal.ofReal R₁}) :
    (∀ P ∈ PSet, IsProbabilityMeasure P → ∀ M ∈ causalRealisableModel P q η,
      ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciDiff ci₀ ci₁).length z ≤ ENNReal.ofReal (R₀ + R₁)}) ∧
    minimaxLengthATE n α PSet (ciClassATE n α PSet I) q η ≤ ENNReal.ofReal (R₀ + R₁) := by
  have hcov : ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ M ∈ causalRealisableModel P q η,
      ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciDiff ci₀ ci₁).length z ≤ ENNReal.ofReal (R₀ + R₁)} := fun P hP hPp M hM ↦
    ciDiff_prob_length_le_add hα0 (by linarith) hR₀ hR₁ hM
      (hlen₀ P hP hPp _ (causalRealisableModel_map_fst hM))
      (hlen₁ P hP hPp _ (causalRealisableModel_map_snd hM))
  refine ⟨hcov, minimaxLengthATE_le_of_ci hα0 hα1 (add_nonneg hR₀ hR₁) hci
    fun P hP hPp M hM ↦ (ENNReal.ofReal_le_ofReal (by linarith)).trans (hcov P hP hPp M hM)⟩

private lemma tendsto_one_div_sqrt_nat :
    Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end LocalHelpers

/-! ### 4. Example 2: Gaussian with Unknown Covariance (`causalGaussianClass`,
`main.tex:788–798`) -/

section Example2UnknownCovarianceGaussian

/-- Bivariate Gaussian class $\mathcal{P}_{2,\mathrm{G}}$ with unknown positive definite
covariance matrix satisfying `|S i j| ≤ σ_max ^ 2` (`main.tex:789`, unit-corrected). -/
@[expose] def causalGaussianClass (σ_max : ℝ) : Set (Measure (ℝ × ℝ)) :=
  {P | ∃ (θ : ℝ × ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
    S.PosDef ∧ (∀ i j : Fin 2, |S i j| ≤ σ_max ^ 2) ∧ P = bivariateGaussian θ S}

lemma causalGaussianClass_def (σ_max : ℝ) :
    causalGaussianClass σ_max =
      {P | ∃ (θ : ℝ × ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
        S.PosDef ∧ (∀ i j : Fin 2, |S i j| ≤ σ_max ^ 2) ∧ P = bivariateGaussian θ S} :=
  rfl

@[simp] lemma mem_causalGaussianClass_iff {σ_max : ℝ} {P : Measure (ℝ × ℝ)} :
    P ∈ causalGaussianClass σ_max ↔
      ∃ (θ : ℝ × ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
        S.PosDef ∧ (∀ i j : Fin 2, |S i j| ≤ σ_max ^ 2) ∧ P = bivariateGaussian θ S :=
  Iff.rfl

/-- Marginal product closure of `causalGaussianClass σ_max`. -/
lemma causalGaussianClass_hprod (σ_max : ℝ) :
    ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' causalGaussianClass σ_max,
      ∀ P₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' causalGaussianClass σ_max,
        P₀.prod P₁ ∈ causalGaussianClass σ_max := by
  rintro _ ⟨_, ⟨θ₀, S₀, hS₀, hbd₀, rfl⟩, rfl⟩ _ ⟨_, ⟨θ₁, S₁, hS₁, hbd₁, rfl⟩, rfl⟩
  have h0pos : 0 < S₀ 0 0 := hS₀.diag_pos
  have h1pos : 0 < S₁ 1 1 := hS₁.diag_pos
  dsimp only
  rw [bivariateGaussian_map_fst θ₀ hS₀.posSemidef, bivariateGaussian_map_snd θ₁ hS₁.posSemidef,
    bivariateGaussian_diagonal_eq_prod (θ₀.1, θ₁.2) h0pos.le h1pos.le]
  refine ⟨(θ₀.1, θ₁.2), Matrix.diagonal ![S₀ 0 0, S₁ 1 1], ?_, ?_, rfl⟩
  · exact Matrix.posDef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨h0pos, h1pos⟩)
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa using hbd₀ 0 0
    · simpa [abs_zero] using sq_nonneg σ_max
    · simpa [abs_zero] using sq_nonneg σ_max
    · simpa using hbd₁ 1 1

lemma causalGaussianClass_fst_sub {σ σ_max : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ σ_max) (θ : ℝ) :
    normalDist θ σ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' causalGaussianClass σ_max := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ ^ 2, σ ^ 2]
  refine ⟨bivariateGaussian (θ, 0) S, ⟨(θ, 0), S, ?_, ?_, rfl⟩, ?_⟩
  · exact Matrix.posDef_diagonal_iff.mpr
      (Fin.forall_fin_two.mpr ⟨sq_pos_of_pos hσ, sq_pos_of_pos hσ⟩)
  · intro i j
    have hsq : σ ^ 2 ≤ σ_max ^ 2 :=
      sq_le_sq' (by linarith [hσ.trans_le hσ_le]) hσ_le
    fin_cases i <;> fin_cases j <;> simp [S, abs_of_nonneg, sq_nonneg, hsq]
  · have hS : S.PosSemidef :=
      Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨sq_nonneg σ, sq_nonneg σ⟩)
    dsimp only
    rw [bivariateGaussian_map_fst (θ, 0) hS]
    simp [S, Real.sqrt_sq hσ.le]

lemma causalGaussianClass_snd_sub {σ σ_max : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ σ_max) (θ : ℝ) :
    normalDist θ σ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' causalGaussianClass σ_max := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ ^ 2, σ ^ 2]
  refine ⟨bivariateGaussian (0, θ) S, ⟨(0, θ), S, ?_, ?_, rfl⟩, ?_⟩
  · exact Matrix.posDef_diagonal_iff.mpr
      (Fin.forall_fin_two.mpr ⟨sq_pos_of_pos hσ, sq_pos_of_pos hσ⟩)
  · intro i j
    have hsq : σ ^ 2 ≤ σ_max ^ 2 :=
      sq_le_sq' (by linarith [hσ.trans_le hσ_le]) hσ_le
    fin_cases i <;> fin_cases j <;> simp [S, abs_of_nonneg, sq_nonneg, hsq]
  · have hS : S.PosSemidef :=
      Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨sq_nonneg σ, sq_nonneg σ⟩)
    dsimp only
    rw [bivariateGaussian_map_snd (0, θ) hS]
    simp [S, Real.sqrt_sq hσ.le]

lemma causalGaussianClass_map_fst_mem_Ioc {σ_max : ℝ} (hσ : 0 < σ_max)
    {P : Measure (ℝ × ℝ)} (hP : P ∈ causalGaussianClass σ_max) :
    ∃ θ : ℝ, ∃ σ ∈ Set.Ioc 0 σ_max, P.map Prod.fst = normalDist θ σ := by
  rcases mem_causalGaussianClass_iff.mp hP with ⟨θ, S, hS, hbd, rfl⟩
  have h0pos : 0 < S 0 0 := hS.diag_pos
  have hsq : Real.sqrt (S 0 0) ≤ σ_max :=
    Real.sqrt_le_iff.mpr ⟨hσ.le, (le_abs_self (S 0 0)).trans (hbd 0 0)⟩
  exact ⟨θ.1, Real.sqrt (S 0 0), ⟨Real.sqrt_pos.mpr h0pos, hsq⟩,
    bivariateGaussian_map_fst θ hS.posSemidef⟩

lemma causalGaussianClass_map_snd_mem_Ioc {σ_max : ℝ} (hσ : 0 < σ_max)
    {P : Measure (ℝ × ℝ)} (hP : P ∈ causalGaussianClass σ_max) :
    ∃ θ : ℝ, ∃ σ ∈ Set.Ioc 0 σ_max, P.map Prod.snd = normalDist θ σ := by
  rcases mem_causalGaussianClass_iff.mp hP with ⟨θ, S, hS, hbd, rfl⟩
  have h1pos : 0 < S 1 1 := hS.diag_pos
  have hsq : Real.sqrt (S 1 1) ≤ σ_max :=
    Real.sqrt_le_iff.mpr ⟨hσ.le, (le_abs_self (S 1 1)).trans (hbd 1 1)⟩
  exact ⟨θ.2, Real.sqrt (S 1 1), ⟨Real.sqrt_pos.mpr h1pos, hsq⟩,
    bivariateGaussian_map_snd θ hS.posSemidef⟩

/-- Non-vacuity witness showing `causalGaussianClass σ_max` contains genuinely correlated
bivariate Gaussian distributions. -/
lemma causalGaussianClass_nonempty_correlated {σ_max : ℝ} (hσ : 0 < σ_max) :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![σ_max ^ 2, σ_max ^ 2 / 2], ![σ_max ^ 2 / 2, σ_max ^ 2]]
    bivariateGaussian (1, 3) S ∈ causalGaussianClass σ_max ∧
      cov[Prod.fst, Prod.snd; bivariateGaussian (1, 3) S] = σ_max ^ 2 / 2 := by
  intro S
  have hS_herm : S.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS_pos : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ Matrix.mulVec S x =
        σ_max ^ 2 * ((x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2) := by
      simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hpos : 0 < (x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 2)]
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    positivity
  have hbd : ∀ i j : Fin 2, |S i j| ≤ σ_max ^ 2 := fun i j ↦ by
    have hsq : 0 ≤ σ_max ^ 2 := sq_nonneg σ_max
    fin_cases i <;> fin_cases j <;>
      simp [S, abs_of_nonneg, hsq, div_nonneg hsq zero_le_two]
  exact ⟨⟨(1, 3), S, hS_pos, hbd, rfl⟩,
    by rw [bivariateGaussian_covariance (1, 3) hS_pos.posSemidef]; simp [S]⟩

/-- Finite-sample minimax lower bound for the unknown-covariance Gaussian causal class
(`main.tex:789–792`). -/
theorem causal_gaussian_lb {n : ℕ} (hn : 1 ≤ n) {α σ_max q η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 9) (hσ : 0 < σ_max)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ENNReal.ofReal ((3 / 176 : ℝ) * σ_max * max
      (max (1 / Real.sqrt n + η + (1 - η) * q)
        (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
      (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
        (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1))) ≤
      minimaxLengthATE n α (causalGaussianClass σ_max)
        (ciClassATE n α (causalGaussianClass σ_max) (causalParamSet n)) q η := by
  let σ₀ : ℝ := (9 / 11 : ℝ) * σ_max
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; positivity
  have hσ₀_int : σ₀ ≤ (9 / 11 : ℝ) * σ_max := le_rfl
  have hσ₀_le : σ₀ ≤ σ_max := by dsimp [σ₀]; linarith
  have hmarg : ∀ {PSet : Set (Measure ℝ)}
      (hsub : ∀ θ : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ) σ_max, normalDist θ s ∈ PSet)
      {q' : ℝ}, 0 < q' → q' < 1 →
      ENNReal.ofReal ((3 / 176 : ℝ) * σ_max * max
        (1 / Real.sqrt n + η + (1 - η) * q')
        (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q')))) - 1)) ≤
        minimaxLengthNonparamRand n α PSet
          (ciClassNonparamRand n α PSet (epsPrimeSet n)) ((1 - η) * q') η := by
    intro PSet hsub q' hq0' hq1'
    by_cases hmem : ((1 - η) * q', η) ∈ epsPrimeSet n
    · have hlb := (prop_all_unknown_lb_interior_rand hn hσ₀_pos hσ₀_int hmem hα0 hα1).trans
        (minimaxLengthGaussianRand_le_nonparamRand' hsub (fun θ ↦ hsub θ σ₀ ⟨hσ₀_pos, hσ₀_le⟩))
      have heq1 : (1 / 48 : ℝ) * σ₀ = (3 / 176 : ℝ) * σ_max := by dsimp [σ₀]; ring
      have heq2 : 1 / Real.sqrt n + (1 - η) * q' + η = 1 / Real.sqrt n + η + (1 - η) * q' := by
        ring
      have heq3 : 1 - (1 - η) * q' - η = (1 - η) * (1 - q') := by ring
      simpa only [heq1, heq2, heq3] using hlb
    · rw [mem_epsPrimeSet_iff] at hmem
      have hge : 1 - 1 / (2 * (n : ℝ)) ≤ (1 - η) * q' + η := by
        by_contra hlt
        exact hmem ⟨mul_nonneg (sub_nonneg.mpr hη1.le) hq0'.le, hη0, (not_le.mp hlt).le⟩
      have htop := minimaxLengthNonparamRand_eq_top_of_ge hn hα0
        (one_sub_one_div_two_mul_pow_ge_half hn) (by linarith)
        (causal_eps_mem_epsFull' hq0'.le hq1'.le hη0 hη1.le) hge
        (fun θ ↦ ⟨normalDist θ σ₀, hsub θ σ₀ ⟨hσ₀_pos, hσ₀_le⟩, inferInstance,
          integral_id_normalDist' θ σ₀⟩)
        ⟨normalDist 0 σ₀, hsub 0 σ₀ ⟨hσ₀_pos, hσ₀_le⟩, inferInstance⟩
      rw [htop]
      exact le_top
  have h1 := prop_ATE_lower_bound (n := n) (α := α) (causalGaussianClass_hprod σ_max)
    hq0.le hq1.le hη0 hη1.le
  have hfst := hmarg (fun θ s hs ↦ causalGaussianClass_fst_sub hs.1 hs.2 θ) hq0 hq1
  have hsnd := hmarg (fun θ s hs ↦ causalGaussianClass_snd_sub hs.1 hs.2 θ)
    (sub_pos.mpr hq1) (sub_lt_self 1 hq0)
  rw [show 1 - (1 - q) = q by ring] at hsnd
  have hmax : max
      ((3 / 176 : ℝ) * σ_max * max (1 / Real.sqrt n + η + (1 - η) * q)
        (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1))
      ((3 / 176 : ℝ) * σ_max * max (1 / Real.sqrt n + η + (1 - η) * (1 - q))
        (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1)) =
      (3 / 176 : ℝ) * σ_max * max
        (max (1 / Real.sqrt n + η + (1 - η) * q)
          (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
        (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
          (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1)) := by
    rw [← mul_max_of_nonneg _ _ (by positivity)]
    congr 1
    exact max_max_max_comm _ _ _ _
  rw [← hmax, ENNReal.ofReal_max]
  exact (max_le_max hfst hsnd).trans h1

/-- Asymptotic `liminf` minimax lower bound for `causalGaussianClass` (`main.tex:791–792`). -/
theorem causal_gaussian_lb_liminf {α σ_max q η : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 9)
    (hσ : 0 < σ_max) (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ENNReal.ofReal ((3 / 176 : ℝ) * σ_max * max
      (max (η + (1 - η) * q) (η + (1 - η) * (1 - q)))
      (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
        (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1))) ≤
      liminf (fun n : ℕ ↦ minimaxLengthATE n α (causalGaussianClass σ_max)
        (ciClassATE n α (causalGaussianClass σ_max) (causalParamSet n)) q η) atTop := by
  have hten : Tendsto (fun n : ℕ ↦ (3 / 176 : ℝ) * σ_max * max
      (max (1 / Real.sqrt n + η + (1 - η) * q)
        (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
      (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
        (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1))) atTop
      (𝓝 ((3 / 176 : ℝ) * σ_max * max
        (max (η + (1 - η) * q) (η + (1 - η) * (1 - q)))
        (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
          (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1)))) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n + η + (1 - η) * q) atTop
        (𝓝 (η + (1 - η) * q)) := by
      simpa [add_assoc] using (tendsto_one_div_sqrt_nat.add tendsto_const_nhds).add
        tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n + η + (1 - η) * (1 - q)) atTop
        (𝓝 (η + (1 - η) * (1 - q))) := by
      simpa [add_assoc] using (tendsto_one_div_sqrt_nat.add tendsto_const_nhds).add
        tendsto_const_nhds
    exact ((h1.max h2).max tendsto_const_nhds).const_mul _
  exact liminf_ofReal_le' hten ((eventually_ge_atTop 1).mono fun _ hn ↦
    causal_gaussian_lb hn hα0 hα1 hσ hq0 hq1 hη0 hη1)

/-- Unconfounded specialization (`η = 0`) of `causal_gaussian_lb_liminf` (`main.tex:796–798`),
confirming at least constant minimax length `(3 / 352) * σ_max` even without confounding. -/
theorem causal_gaussian_lb_liminf_unconfounded {α σ_max q : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 9)
    (hσ : 0 < σ_max) (hq0 : 0 < q) (hq1 : q < 1) :
    ENNReal.ofReal ((3 / 352 : ℝ) * σ_max) ≤
      ENNReal.ofReal ((3 / 176 : ℝ) * σ_max * max (max q (1 - q))
        (max (Real.sqrt (Real.log (1 / (1 - q))) - 1)
          (Real.sqrt (Real.log (1 / q)) - 1))) ∧
    ENNReal.ofReal ((3 / 176 : ℝ) * σ_max * max (max q (1 - q))
      (max (Real.sqrt (Real.log (1 / (1 - q))) - 1)
        (Real.sqrt (Real.log (1 / q)) - 1))) ≤
      liminf (fun n : ℕ ↦ minimaxLengthATE n α (causalGaussianClass σ_max)
        (ciClassATE n α (causalGaussianClass σ_max) (causalParamSet n)) q 0) atTop := by
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ?_⟩
  · have hmax : 1 / 2 ≤ max q (1 - q) := by linarith [le_max_left q (1 - q), le_max_right q (1 - q)]
    have hmax' : 1 / 2 ≤ max (max q (1 - q))
        (max (Real.sqrt (Real.log (1 / (1 - q))) - 1) (Real.sqrt (Real.log (1 / q)) - 1)) :=
      hmax.trans (le_max_left _ _)
    nlinarith
  · simpa using causal_gaussian_lb_liminf hα0 hα1 hσ hq0 hq1 le_rfl zero_lt_one

/-- Matching Minkowski-difference adaptive upper bound for `causalGaussianClass` (`main.tex:816`).
-/
theorem causal_gaussian_ub :
    ∃ C > (0 : ℝ), ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∃ C_d > (0 : ℝ),
      ∀ {n : ℕ}, 1 ≤ n → C / n ≤ α → ∀ {σ_max : ℝ}, 0 < σ_max →
        ∃ ci ∈ ciClassATE n α (causalGaussianClass σ_max) (causalEpsSet n (α / 2)),
          ∀ {q η : ℝ}, (q, η) ∈ causalEpsSet n (α / 2) →
            (∀ P ∈ causalGaussianClass σ_max, ∀ M ∈ causalRealisableModel P q η,
              ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
                {z | ci.length z ≤ ENNReal.ofReal (C_d * σ_max * (max
                  (max (1 / Real.sqrt n + η + (1 - η) * q)
                    (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
                  (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
                    (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1))))}) ∧
            minimaxLengthATE n α (causalGaussianClass σ_max)
              (ciClassATE n α (causalGaussianClass σ_max) (causalEpsSet n (α / 2))) q η ≤
              ENNReal.ofReal (C_d * σ_max * (max
                (max (1 / Real.sqrt n + η + (1 - η) * q)
                  (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
                (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
                  (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1)))) := by
  obtain ⟨hcov, C, C', hC, hC', hlen⟩ := prop_all_unknown_ub
  refine ⟨2 * C, by positivity, fun {α} hα0 hα1 ↦ ?_⟩
  let K : ℝ := max 1 (Real.sqrt (Real.log (8 / α)))
  have hK1 : 1 ≤ K := le_max_left _ _
  let C_d : ℝ := 2 * C' * K
  have hCd_pos : 0 < C_d := by dsimp [C_d]; positivity
  refine ⟨C_d, hCd_pos, fun {n} hn hα_lo {σ_max} hσ ↦ ?_⟩
  have hci₀ : ciWarmupInter n σ_max (α / 2) ∈
      ciClassNonparam n (α / 2)
        ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' causalGaussianClass σ_max)
        (epsSet n (α / 2)) := by
    rw [mem_ciClassNonparam_iff]
    rintro _ ⟨P, hP, rfl⟩ _ ε₁ ε₂ hε M₀ hM₀
    obtain ⟨θ, σ, hσ_mem, hPeq⟩ := causalGaussianClass_map_fst_mem_Ioc hσ hP
    dsimp only at hM₀ ⊢
    rw [hPeq] at hM₀ ⊢
    rw [integral_id_normalDist']
    exact hcov hn hσ_mem.1 hσ_mem.2 (half_pos hα0) (by linarith) (mem_epsSet_iff.mp hε).1
      (mem_epsSet_iff.mp hε).2.1 (epsSet_half_le_logb8' hα0 hε) hM₀
  have hci₁ : ciWarmupInter n σ_max (α / 2) ∈
      ciClassNonparam n (α / 2)
        ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' causalGaussianClass σ_max)
        (epsSet n (α / 2)) := by
    rw [mem_ciClassNonparam_iff]
    rintro _ ⟨P, hP, rfl⟩ _ ε₁ ε₂ hε M₁ hM₁
    obtain ⟨θ, σ, hσ_mem, hPeq⟩ := causalGaussianClass_map_snd_mem_Ioc hσ hP
    dsimp only at hM₁ ⊢
    rw [hPeq] at hM₁ ⊢
    rw [integral_id_normalDist']
    exact hcov hn hσ_mem.1 hσ_mem.2 (half_pos hα0) (by linarith) (mem_epsSet_iff.mp hε).1
      (mem_epsSet_iff.mp hε).2.1 (epsSet_half_le_logb8' hα0 hε) hM₁
  have hci : ciDiff (ciWarmupInter n σ_max (α / 2)) (ciWarmupInter n σ_max (α / 2)) ∈
      ciClassATE n α (causalGaussianClass σ_max) (causalEpsSet n (α / 2)) :=
    ciDiff_mem_ciClassATE_of_marginals (E₀ := epsSet n (α / 2)) (E₁ := epsSet n (α / 2))
      (fun _ _ h ↦ (mem_causalEpsSet_iff.mp h).2.2.2.2.1)
      (fun _ _ h ↦ (mem_causalEpsSet_iff.mp h).2.2.2.2.2) hci₀ hci₁
  refine ⟨_, hci, fun {q η} hqη ↦ ?_⟩
  rcases mem_causalEpsSet_iff.mp hqη with ⟨hq0, hq1, hη0, hη1, hε0, hε1⟩
  have hε0' := mem_epsSet_iff.mp hε0
  have hε1' := mem_epsSet_iff.mp hε1
  have hαC : C / n ≤ α / 2 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hn_pos] at hα_lo ⊢
    linarith
  have hlog8 : Real.log (4 / (α / 2)) = Real.log (8 / α) := by ring_nf
  let R : ℝ := (C_d / 2) * σ_max * max
    (max (1 / Real.sqrt n + η + (1 - η) * q)
      (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
    (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
      (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1))
  have hrate_nn : 0 ≤ max
      (max (1 / Real.sqrt n + η + (1 - η) * q)
        (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
      (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
        (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1)) :=
    le_max_of_le_left (le_max_of_le_left (by positivity))
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hsq_le : ∀ {q' : ℝ}, 0 ≤ q' → q' ≤ 1 →
      max (Real.sqrt (Real.log (4 / (α / 2)) / n) + (1 - η) * q' + η)
        (Real.sqrt (Real.log (1 / (1 - (1 - η) * q' - η))) - 1) ≤
      K * max (1 / Real.sqrt n + η + (1 - η) * q')
        (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q')))) - 1) := by
    intro q' hq0' hq1'
    let r' := max (1 / Real.sqrt n + η + (1 - η) * q')
      (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q')))) - 1)
    have hr'_nn : 0 ≤ r' := le_max_of_le_left (by positivity)
    have hlog8_nn : 0 ≤ Real.log (8 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
    have h1 : Real.sqrt (Real.log (4 / (α / 2)) / n) + (1 - η) * q' + η ≤
        K * (1 / Real.sqrt n + η + (1 - η) * q') := by
      have hdiv : Real.sqrt (Real.log (8 / α) / n) =
          Real.sqrt (Real.log (8 / α)) * (1 / Real.sqrt n) := by
        rw [Real.sqrt_div hlog8_nn, div_eq_mul_one_div]
      have ha : Real.sqrt (Real.log (8 / α)) * (1 / Real.sqrt n) ≤ K * (1 / Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hb : η + (1 - η) * q' ≤ K * (η + (1 - η) * q') :=
        le_mul_of_one_le_left (by positivity) hK1
      rw [hlog8, hdiv]
      linarith
    have h2 : Real.sqrt (Real.log (1 / (1 - (1 - η) * q' - η))) - 1 ≤ K * r' := by
      rw [show 1 - (1 - η) * q' - η = (1 - η) * (1 - q') by ring]
      exact (le_max_right _ _).trans (le_mul_of_one_le_left hr'_nn hK1)
    exact max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hK1))) h2
  have hR_le_fst :
      C' * σ_max * max (Real.sqrt (Real.log (4 / (α / 2)) / n) + (1 - η) * q + η)
        (Real.sqrt (Real.log (1 / (1 - (1 - η) * q - η))) - 1) ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left (hsq_le hq0 hq1) (by positivity : 0 ≤ C' * σ_max)
    have h2 : max (1 / Real.sqrt n + η + (1 - η) * q)
          (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1) ≤
        max (max (1 / Real.sqrt n + η + (1 - η) * q)
            (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
          (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
            (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1)) :=
      max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    calc C' * σ_max * max (Real.sqrt (Real.log (4 / (α / 2)) / n) + (1 - η) * q + η)
          (Real.sqrt (Real.log (1 / (1 - (1 - η) * q - η))) - 1)
        ≤ C' * σ_max * (K * max (1 / Real.sqrt n + η + (1 - η) * q)
            (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)) := h1
      _ = (C_d / 2) * σ_max * max (1 / Real.sqrt n + η + (1 - η) * q)
            (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1) := by dsimp [C_d]; ring
      _ ≤ R := mul_le_mul_of_nonneg_left h2 (by dsimp [C_d]; positivity)
  have hR_le_snd :
      C' * σ_max * max (Real.sqrt (Real.log (4 / (α / 2)) / n) + (1 - η) * (1 - q) + η)
        (Real.sqrt (Real.log (1 / (1 - (1 - η) * (1 - q) - η))) - 1) ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left (hsq_le (sub_nonneg.mpr hq1) (sub_le_self 1 hq0))
      (by positivity : 0 ≤ C' * σ_max)
    rw [show 1 - (1 - q) = q by ring] at h1
    have h2 : max (1 / Real.sqrt n + η + (1 - η) * (1 - q))
          (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1) ≤
        max (max (1 / Real.sqrt n + η + (1 - η) * q)
            (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
          (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
            (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1)) :=
      max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    calc C' * σ_max * max (Real.sqrt (Real.log (4 / (α / 2)) / n) + (1 - η) * (1 - q) + η)
          (Real.sqrt (Real.log (1 / (1 - (1 - η) * (1 - q) - η))) - 1)
        ≤ C' * σ_max * (K * max (1 / Real.sqrt n + η + (1 - η) * (1 - q))
            (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1)) := h1
      _ = (C_d / 2) * σ_max * max (1 / Real.sqrt n + η + (1 - η) * (1 - q))
            (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1) := by dsimp [C_d]; ring
      _ ≤ R := mul_le_mul_of_nonneg_left h2 (by dsimp [C_d]; positivity)
  have hbridge := causal_minimax_le_of_marginal_lengths' hα0.le hα1 hR_nn hR_nn hci
    (fun P hP _ M₀ hM₀ ↦ by
      obtain ⟨θ, σ, hσ_mem, hPeq⟩ := causalGaussianClass_map_fst_mem_Ioc hσ hP
      rw [hPeq] at hM₀
      have hres := hlen hn hσ_mem.1 hσ_mem.2 hαC (by linarith) hε0'.1 hε0'.2.1
        (epsSet_half_le_logb8' hα0 hε0) hM₀
      rw [show α / 2 / 2 = α / 4 by ring] at hres
      exact hres.trans
        (measure_mono fun _ (hz : _ ≤ _) ↦ hz.trans (ENNReal.ofReal_le_ofReal hR_le_fst)))
    (fun P hP _ M₁ hM₁ ↦ by
      obtain ⟨θ, σ, hσ_mem, hPeq⟩ := causalGaussianClass_map_snd_mem_Ioc hσ hP
      rw [hPeq] at hM₁
      have hres := hlen hn hσ_mem.1 hσ_mem.2 hαC (by linarith) hε1'.1 hε1'.2.1
        (epsSet_half_le_logb8' hα0 hε1) hM₁
      rw [show α / 2 / 2 = α / 4 by ring] at hres
      exact hres.trans
        (measure_mono fun _ (hz : _ ≤ _) ↦ hz.trans (ENNReal.ofReal_le_ofReal hR_le_snd)))
  have hsum : R + R = C_d * σ_max * (max
      (max (1 / Real.sqrt n + η + (1 - η) * q)
        (1 / Real.sqrt n + η + (1 - η) * (1 - q)))
      (max (Real.sqrt (Real.log (1 / ((1 - η) * (1 - q)))) - 1)
        (Real.sqrt (Real.log (1 / ((1 - η) * q))) - 1))) := by
    dsimp [R]; ring
  rw [← hsum]
  exact ⟨fun P hP M hM ↦ by
      have : IsProbabilityMeasure P := by
        rcases mem_causalGaussianClass_iff.mp hP with ⟨_, _, _, _, rfl⟩
        infer_instance
      exact hbridge.1 P hP this M hM,
    hbridge.2⟩

end Example2UnknownCovarianceGaussian

/-! ### 5. Example 3: Gaussian with Known Diagonal Covariance (`causalDiagGaussianClass`,
`main.tex:799–808`) -/

section Example3KnownDiagonalGaussian

/-- Bivariate Gaussian class $\mathcal{P}_{\Sigma,\mathrm{G}}$ with known diagonal covariance
matrix `Matrix.diagonal ![v₀, v₁]` (`main.tex:799`), where `v₀, v₁` are variances (`σ₀ = √v₀`,
`σ₁ = √v₁`). -/
@[expose] def causalDiagGaussianClass (v₀ v₁ : ℝ) : Set (Measure (ℝ × ℝ)) :=
  {P | ∃ θ : ℝ × ℝ, P = bivariateGaussian θ (Matrix.diagonal ![v₀, v₁])}

lemma causalDiagGaussianClass_def (v₀ v₁ : ℝ) :
    causalDiagGaussianClass v₀ v₁ =
      {P | ∃ θ : ℝ × ℝ, P = bivariateGaussian θ (Matrix.diagonal ![v₀, v₁])} := rfl

@[simp] lemma mem_causalDiagGaussianClass_iff {v₀ v₁ : ℝ} {P : Measure (ℝ × ℝ)} :
    P ∈ causalDiagGaussianClass v₀ v₁ ↔
      ∃ θ : ℝ × ℝ, P = bivariateGaussian θ (Matrix.diagonal ![v₀, v₁]) := Iff.rfl

lemma causalDiagGaussianClass_map_fst_eq {v₀ v₁ : ℝ} (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' causalDiagGaussianClass v₀ v₁ =
      {P | ∃ θ : ℝ, P = normalDist θ (Real.sqrt v₀)} := by
  have hS : (Matrix.diagonal ![v₀, v₁]).PosSemidef :=
    Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨hv₀, hv₁⟩)
  ext μ
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨θ.1, ?_⟩
    dsimp only; rw [bivariateGaussian_map_fst θ hS]; simp
  · rintro ⟨θ, rfl⟩
    refine ⟨bivariateGaussian (θ, 0) (Matrix.diagonal ![v₀, v₁]), ⟨(θ, 0), rfl⟩, ?_⟩
    dsimp only; rw [bivariateGaussian_map_fst (θ, 0) hS]; simp

lemma causalDiagGaussianClass_map_snd_eq {v₀ v₁ : ℝ} (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' causalDiagGaussianClass v₀ v₁ =
      {P | ∃ θ : ℝ, P = normalDist θ (Real.sqrt v₁)} := by
  have hS : (Matrix.diagonal ![v₀, v₁]).PosSemidef :=
    Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨hv₀, hv₁⟩)
  ext μ
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨θ.2, ?_⟩
    dsimp only; rw [bivariateGaussian_map_snd θ hS]; simp
  · rintro ⟨θ, rfl⟩
    refine ⟨bivariateGaussian (0, θ) (Matrix.diagonal ![v₀, v₁]), ⟨(0, θ), rfl⟩, ?_⟩
    dsimp only; rw [bivariateGaussian_map_snd (0, θ) hS]; simp

/-- Marginal product closure of `causalDiagGaussianClass v₀ v₁`. -/
lemma causalDiagGaussianClass_hprod {v₀ v₁ : ℝ} (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' causalDiagGaussianClass v₀ v₁,
      ∀ P₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' causalDiagGaussianClass v₀ v₁,
        P₀.prod P₁ ∈ causalDiagGaussianClass v₀ v₁ := by
  rw [causalDiagGaussianClass_map_fst_eq hv₀ hv₁, causalDiagGaussianClass_map_snd_eq hv₀ hv₁]
  rintro _ ⟨θ₀, rfl⟩ _ ⟨θ₁, rfl⟩
  exact ⟨(θ₀, θ₁), bivariateGaussian_diagonal_eq_prod (θ₀, θ₁) hv₀ hv₁⟩

/-- Finite-sample minimax lower bound for the known-diagonal-covariance Gaussian causal class
(`main.tex:799–803`), expressed in the true marginal standard deviations `√v₀, √v₁`. -/
theorem causal_diag_gaussian_lb {n : ℕ} (hn : 1 ≤ n) {α v₀ v₁ q η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 9) (hv₀ : 0 < v₀) (hv₁ : 0 < v₁)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ENNReal.ofReal ((1 / 500 : ℝ) * max
      (Real.sqrt v₀ * (1 / Real.sqrt n +
        Real.log (1 / ((1 - η) * (1 - q))) /
          Real.sqrt (max 1 (Real.log ((n : ℝ) * (η + (1 - η) * q) ^ 2)))))
      (Real.sqrt v₁ * (1 / Real.sqrt n +
        Real.log (1 / ((1 - η) * q)) /
          Real.sqrt (max 1 (Real.log ((n : ℝ) * (η + (1 - η) * (1 - q)) ^ 2)))))) ≤
      minimaxLengthATE n α (causalDiagGaussianClass v₀ v₁)
        (ciClassATE n α (causalDiagGaussianClass v₀ v₁) (causalParamSet n)) q η := by
  have hmarg : ∀ {s : ℝ} (hs : 0 < s) {q' : ℝ}, 0 < q' → q' < 1 →
      ENNReal.ofReal ((1 / 500 : ℝ) * (s * (1 / Real.sqrt n +
        Real.log (1 / ((1 - η) * (1 - q'))) /
          Real.sqrt (max 1 (Real.log ((n : ℝ) * (η + (1 - η) * q') ^ 2)))))) ≤
        minimaxLengthNonparamRand n α {P | ∃ θ : ℝ, P = normalDist θ s}
          (ciClassNonparamRand n α {P | ∃ θ : ℝ, P = normalDist θ s} (epsPrimeSet n))
          ((1 - η) * q') η := by
    intro s hs q' hq0' hq1'
    let PSetS : Set (Measure ℝ) := {P | ∃ θ : ℝ, P = normalDist θ s}
    change _ ≤ minimaxLengthNonparamRand n α PSetS
      (ciClassNonparamRand n α PSetS (epsPrimeSet n)) ((1 - η) * q') η
    have hcov : ∀ θ : ℝ, ∀ t ∈ ({s} : Set ℝ), normalDist θ t ∈ PSetS := by
      rintro θ _ rfl; exact ⟨θ, rfl⟩
    by_cases hmem : ((1 - η) * q', η) ∈ epsPrimeSet n
    · have hlb := (prop_unknown_eps_q_lb_rand hn hs hmem hα0 hα1).trans
        (minimaxLengthGaussianRand_le_nonparamRand' (PSetCov := PSetS) (PSetLen := PSetS) hcov
          (fun θ ↦ ⟨θ, rfl⟩))
      have heq1 : 1 - (1 - η) * q' - η = (1 - η) * (1 - q') := by ring
      have heq2 : (1 - η) * q' + η = η + (1 - η) * q' := by ring
      simpa only [heq1, heq2, mul_assoc] using hlb
    · rw [mem_epsPrimeSet_iff] at hmem
      have hge : 1 - 1 / (2 * (n : ℝ)) ≤ (1 - η) * q' + η := by
        by_contra hlt
        exact hmem ⟨mul_nonneg (sub_nonneg.mpr hη1.le) hq0'.le, hη0, (not_le.mp hlt).le⟩
      have htop := minimaxLengthNonparamRand_eq_top_of_ge (PSetCov := PSetS) (PSetLen := PSetS)
        hn hα0 (one_sub_one_div_two_mul_pow_ge_half hn) (by linarith)
        (causal_eps_mem_epsFull' hq0'.le hq1'.le hη0 hη1.le) hge
        (fun θ ↦ ⟨normalDist θ s, ⟨θ, rfl⟩, inferInstance, integral_id_normalDist' θ s⟩)
        ⟨normalDist 0 s, ⟨0, rfl⟩, inferInstance⟩
      rw [htop]
      exact le_top
  have h1 := prop_ATE_lower_bound (n := n) (α := α)
    (causalDiagGaussianClass_hprod hv₀.le hv₁.le) hq0.le hq1.le hη0 hη1.le
  rw [causalDiagGaussianClass_map_fst_eq hv₀.le hv₁.le,
    causalDiagGaussianClass_map_snd_eq hv₀.le hv₁.le] at h1
  have hfst := hmarg (Real.sqrt_pos.mpr hv₀) hq0 hq1
  have hsnd := hmarg (Real.sqrt_pos.mpr hv₁) (sub_pos.mpr hq1) (sub_lt_self 1 hq0)
  rw [show 1 - (1 - q) = q by ring] at hsnd
  rw [mul_max_of_nonneg _ _ (by norm_num), ENNReal.ofReal_max]
  exact (max_le_max hfst hsnd).trans h1

/-- Unconfounded specialization (`η = 0`) of `causal_diag_gaussian_lb` (`main.tex:806`). -/
theorem causal_diag_gaussian_lb_unconfounded {n : ℕ} (hn : 1 ≤ n) {α v₀ v₁ q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 9) (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hq0 : 0 < q) (hq1 : q < 1) :
    ENNReal.ofReal ((1 / 500 : ℝ) * max
      (Real.sqrt v₀ * (1 / Real.sqrt n +
        Real.log (1 / (1 - q)) / Real.sqrt (max 1 (Real.log ((n : ℝ) * q ^ 2)))))
      (Real.sqrt v₁ * (1 / Real.sqrt n +
        Real.log (1 / q) / Real.sqrt (max 1 (Real.log ((n : ℝ) * (1 - q) ^ 2)))))) ≤
      minimaxLengthATE n α (causalDiagGaussianClass v₀ v₁)
        (ciClassATE n α (causalDiagGaussianClass v₀ v₁) (causalParamSet n)) q 0 := by
  simpa using causal_diag_gaussian_lb hn hα0 hα1 hv₀ hv₁ hq0 hq1 le_rfl zero_lt_one

/-- Consistent adaptive Minkowski-difference upper bound for `causalDiagGaussianClass`
(`main.tex:816`): achieves the optimal logarithmic minimax rate across both coordinates. -/
theorem causal_diag_gaussian_ub {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n → ∀ {α : ℝ}, 0 < α → α ≤ 1 → C / n ≤ α →
      ∃ ci ∈ ciClassATE n α (causalDiagGaussianClass v₀ v₁) (causalEpsSet n (α / 2)),
        ∀ {q η : ℝ}, (q, η) ∈ causalEpsSet n (α / 2) →
          (∀ P ∈ causalDiagGaussianClass v₀ v₁, ∀ M ∈ causalRealisableModel P q η,
            ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
              {z | ci.length z ≤ ENNReal.ofReal (cWarmup (α / 2) *
                (Real.sqrt v₀ * (1 / Real.sqrt n +
                  Real.log (1 / ((1 - η) * (1 - q))) /
                    Real.sqrt (max 1 (Real.log (n * (η + (1 - η) * q) ^ 2)))) +
                Real.sqrt v₁ * (1 / Real.sqrt n +
                  Real.log (1 / ((1 - η) * q)) /
                    Real.sqrt (max 1 (Real.log (n * (η + (1 - η) * (1 - q)) ^ 2))))))}) ∧
          minimaxLengthATE n α (causalDiagGaussianClass v₀ v₁)
            (ciClassATE n α (causalDiagGaussianClass v₀ v₁) (causalEpsSet n (α / 2))) q η ≤
            ENNReal.ofReal (cWarmup (α / 2) *
              (Real.sqrt v₀ * (1 / Real.sqrt n +
                Real.log (1 / ((1 - η) * (1 - q))) /
                  Real.sqrt (max 1 (Real.log (n * (η + (1 - η) * q) ^ 2)))) +
              Real.sqrt v₁ * (1 / Real.sqrt n +
                Real.log (1 / ((1 - η) * q)) /
                  Real.sqrt (max 1 (Real.log (n * (η + (1 - η) * (1 - q)) ^ 2)))))) := by
  obtain ⟨hcov, C, hC, hlen⟩ := prop_known_sigma_unknown_eps_general
  refine ⟨2 * C, by positivity, fun {n} hn {α} hα0 hα1 hα_lo ↦ ?_⟩
  let s₀ : ℝ := Real.sqrt v₀
  let s₁ : ℝ := Real.sqrt v₁
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hv₀
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr hv₁
  have hci₀ : ciWarmupInter n s₀ (α / 2) ∈
      ciClassNonparam n (α / 2)
        ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' causalDiagGaussianClass v₀ v₁)
        (epsSet n (α / 2)) := by
    rw [mem_ciClassNonparam_iff, causalDiagGaussianClass_map_fst_eq hv₀.le hv₁.le]
    rintro _ ⟨θ, rfl⟩ _ ε₁ ε₂ hε M₀ hM₀
    rw [integral_id_normalDist']
    exact hcov hn hs₀ (half_pos hα0) (by linarith) (mem_epsSet_iff.mp hε).1
      (mem_epsSet_iff.mp hε).2.1 (epsSet_half_le_logb8' hα0 hε) hM₀
  have hci₁ : ciWarmupInter n s₁ (α / 2) ∈
      ciClassNonparam n (α / 2)
        ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' causalDiagGaussianClass v₀ v₁)
        (epsSet n (α / 2)) := by
    rw [mem_ciClassNonparam_iff, causalDiagGaussianClass_map_snd_eq hv₀.le hv₁.le]
    rintro _ ⟨θ, rfl⟩ _ ε₁ ε₂ hε M₁ hM₁
    rw [integral_id_normalDist']
    exact hcov hn hs₁ (half_pos hα0) (by linarith) (mem_epsSet_iff.mp hε).1
      (mem_epsSet_iff.mp hε).2.1 (epsSet_half_le_logb8' hα0 hε) hM₁
  have hci : ciDiff (ciWarmupInter n s₀ (α / 2)) (ciWarmupInter n s₁ (α / 2)) ∈
      ciClassATE n α (causalDiagGaussianClass v₀ v₁) (causalEpsSet n (α / 2)) :=
    ciDiff_mem_ciClassATE_of_marginals (E₀ := epsSet n (α / 2)) (E₁ := epsSet n (α / 2))
      (fun _ _ h ↦ (mem_causalEpsSet_iff.mp h).2.2.2.2.1)
      (fun _ _ h ↦ (mem_causalEpsSet_iff.mp h).2.2.2.2.2) hci₀ hci₁
  refine ⟨_, hci, fun {q η} hqη ↦ ?_⟩
  rcases mem_causalEpsSet_iff.mp hqη with ⟨hq0, hq1, hη0, hη1, hε0, hε1⟩
  have hε0' := mem_epsSet_iff.mp hε0
  have hε1' := mem_epsSet_iff.mp hε1
  have hαC : C / n ≤ α / 2 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hn_pos] at hα_lo ⊢
    linarith
  have hcW : 0 ≤ cWarmup (α / 2) := (zero_lt_one.trans_le (one_le_cWarmup (α / 2))).le
  have hS : (Matrix.diagonal ![v₀, v₁]).PosSemidef :=
    Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨hv₀.le, hv₁.le⟩)
  let R₀ : ℝ := cWarmup (α / 2) * s₀ * (1 / Real.sqrt n +
    Real.log (1 / ((1 - η) * (1 - q))) /
      Real.sqrt (max 1 (Real.log (n * (η + (1 - η) * q) ^ 2))))
  let R₁ : ℝ := cWarmup (α / 2) * s₁ * (1 / Real.sqrt n +
    Real.log (1 / ((1 - η) * q)) /
      Real.sqrt (max 1 (Real.log (n * (η + (1 - η) * (1 - q)) ^ 2))))
  have h1e0 : 0 < (1 - η) * (1 - q) := by
    have hlog := epsSet_half_le_logb8' hα0 hε0
    have hn_pos : (0 : ℝ) < n := by positivity
    have h4 : 0 < 4 * Real.logb 2 (8 / (α / 2)) / n := by
      have h8 : 1 < 8 / (α / 2) := by rw [one_lt_div (half_pos hα0)]; linarith
      have : 0 < Real.logb 2 (8 / (α / 2)) :=
        Real.logb_pos (by norm_num) h8
      positivity
    linarith [show (1 - η) * (1 - q) = 1 - ((1 - η) * q + η) by ring]
  have h1e1 : 0 < (1 - η) * q := by
    have hlog := epsSet_half_le_logb8' hα0 hε1
    have hn_pos : (0 : ℝ) < n := by positivity
    have h4 : 0 < 4 * Real.logb 2 (8 / (α / 2)) / n := by
      have h8 : 1 < 8 / (α / 2) := by rw [one_lt_div (half_pos hα0)]; linarith
      have : 0 < Real.logb 2 (8 / (α / 2)) :=
        Real.logb_pos (by norm_num) h8
      positivity
    linarith [show (1 - η) * q = 1 - ((1 - η) * (1 - q) + η) by ring]
  have hR₀ : 0 ≤ R₀ := by
    have hl0 : 0 ≤ Real.log (1 / ((1 - η) * (1 - q))) :=
      Real.log_nonneg ((one_le_div h1e0).mpr (by nlinarith))
    dsimp [R₀]; positivity
  have hR₁ : 0 ≤ R₁ := by
    have hl1 : 0 ≤ Real.log (1 / ((1 - η) * q)) :=
      Real.log_nonneg ((one_le_div h1e1).mpr (by nlinarith))
    dsimp [R₁]; positivity
  have hsum : R₀ + R₁ = cWarmup (α / 2) *
      (s₀ * (1 / Real.sqrt n + Real.log (1 / ((1 - η) * (1 - q))) /
        Real.sqrt (max 1 (Real.log (n * (η + (1 - η) * q) ^ 2)))) +
      s₁ * (1 / Real.sqrt n + Real.log (1 / ((1 - η) * q)) /
        Real.sqrt (max 1 (Real.log (n * (η + (1 - η) * (1 - q)) ^ 2))))) := by
    dsimp [R₀, R₁]; ring
  have hbridge := causal_minimax_le_of_marginal_lengths' hα0.le hα1 hR₀ hR₁ hci
    (fun P hP _ M₀ hM₀ ↦ by
      rcases mem_causalDiagGaussianClass_iff.mp hP with ⟨θ, rfl⟩
      rw [bivariateGaussian_map_fst θ hS] at hM₀
      have hres := hlen hn hs₀ hαC (by linarith) hε0'.1 hε0'.2.1
        (epsSet_half_le_logb8' hα0 hε0) hM₀
      have heq1 : 1 - (1 - η) * q - η = (1 - η) * (1 - q) := by ring
      have heq2 : (1 - η) * q + η = η + (1 - η) * q := by ring
      have heqα : α / 2 / 2 = α / 4 := by ring
      simpa only [heq1, heq2, heqα, s₀] using hres)
    (fun P hP _ M₁ hM₁ ↦ by
      rcases mem_causalDiagGaussianClass_iff.mp hP with ⟨θ, rfl⟩
      rw [bivariateGaussian_map_snd θ hS] at hM₁
      have hres := hlen hn hs₁ hαC (by linarith) hε1'.1 hε1'.2.1
        (epsSet_half_le_logb8' hα0 hε1) hM₁
      have heq1 : 1 - (1 - η) * (1 - q) - η = (1 - η) * q := by ring
      have heq2 : (1 - η) * (1 - q) + η = η + (1 - η) * (1 - q) := by ring
      have heqα : α / 2 / 2 = α / 4 := by ring
      simpa only [heq1, heq2, heqα, s₁] using hres)
  rw [← hsum]
  exact ⟨fun P hP M hM ↦ by
      have : IsProbabilityMeasure P := by
        rcases mem_causalDiagGaussianClass_iff.mp hP with ⟨_, rfl⟩
        infer_instance
      exact hbridge.1 P hP this M hM,
    hbridge.2⟩

end Example3KnownDiagonalGaussian

end Papers.arxiv_2609_28336

end
