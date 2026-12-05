module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Convergence Rate
   Analysis of SOAP with Arbitrary Orthogonal Projection Matrices", arXiv:2604.21616,
   https://arxiv.org/abs/2604.21616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21616.LyapunovDescent
public import Papers.arxiv_2604_21616.SecondMoment
public import Papers.arxiv_2604_21616.SOAPReduction

/-!
# Convergence Rate of SOAP and Generalized SOAP (Theorem 1)

Complete formalization of Theorem 1 (`\label{main-theorem}`, `\label{rate2}` in
`SOAP.tex`, lines 233–246 and 357–381) for Generalized SOAP
(Algorithm 2) and original SOAP (Algorithm 1). Stochastic intended-domain non-vacuity witnesses and
the standalone Lemma 1 sharpness counterexample are proved in `StochasticExamples.lean`.

## Main declarations

- **Main convergence theorem (Algorithm 2, Generalized SOAP)**:
  `Papers.arxiv_2604_21616.gsoap_convergence_rate`.
- **Main convergence theorem (Algorithm 1, original SOAP)**:
  `Papers.arxiv_2604_21616.soap_convergence_rate`,
  `Papers.arxiv_2604_21616.soap_convergence_rate_of_countable`.

## Source correspondence

- `SOAP.tex`:
  - Theorem 1 (`\label{main-theorem}`, lines 233–246).
  - Proof of Theorem 1 (lines 357–381).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Cauchy–Schwarz, Degenerate Stationary-Point, and Algebraic Helpers -/

section Helpers

private lemma frobeniusNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm]; exact norm_nonneg A

private lemma integral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ}
    (hU2 : Integrable (fun ω ↦ U ω ^ 2) μ)
    (hV2 : Integrable (fun ω ↦ V ω ^ 2) μ)
    (hUV : Integrable (fun ω ↦ U ω * V ω) μ) :
    (∫ ω, U ω * V ω ∂μ) ^ 2 ≤ (∫ ω, U ω ^ 2 ∂μ) * (∫ ω, V ω ^ 2 ∂μ) := by
  set A : ℝ := ∫ ω, U ω ^ 2 ∂μ
  set B : ℝ := ∫ ω, U ω * V ω ∂μ
  set C : ℝ := ∫ ω, V ω ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    let f1 : Ω → ℝ := fun ω ↦ t ^ 2 * U ω ^ 2
    let f2 : Ω → ℝ := fun ω ↦ 2 * t * (U ω * V ω)
    let f3 : Ω → ℝ := fun ω ↦ V ω ^ 2
    have hf1 : Integrable f1 μ := hU2.const_mul (t ^ 2)
    have hf2 : Integrable f2 μ := hUV.const_mul (2 * t)
    have hnn : 0 ≤ ∫ ω, ((f1 ω - f2 ω) + f3 ω) ∂μ :=
      integral_nonneg fun ω ↦ by
        simp only [Pi.zero_apply, f1, f2, f3]
        nlinarith [sq_nonneg (t * U ω - V ω)]
    have h1 := integral_add (hf1.sub hf2) hV2
    have h2 := integral_sub hf1 hf2
    dsimp only [Pi.sub_apply, f1, f2, f3] at h1 h2
    have heq : ∫ ω, ((f1 ω - f2 ω) + f3 ω) ∂μ = t ^ 2 * A - 2 * t * B + C := by
      rw [h1, h2, integral_const_mul, integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_cases hB0 : B = 0
    · simp [← hA0, hB0]
    · exfalso
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp
      linarith
  · have hq := hquad (B / A)
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have h_id : (B / A) ^ 2 * A - 2 * (B / A) * B + C = -(B ^ 2 / A) + C := by
      field_simp; ring
    rw [h_id] at hq
    have hdiv : B ^ 2 / A ≤ C := by linarith
    have hmul : B ^ 2 ≤ C * A := (div_le_iff₀ hA_pos).mp hdiv
    linarith

private lemma gsoapX_eq_of_eta_zero {m n : ℕ} {Ω : Type*} (cfg : GSOAP)
    (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    (hη : cfg.eta = 0) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    gsoapX cfg X₁ gradOracle P Q k ω = X₁ := by
  induction k, hk using Nat.le_induction with
  | base => exact gsoapX_one cfg X₁ gradOracle P Q ω
  | succ k' hk' ih =>
    rw [gsoapX_step cfg X₁ gradOracle P Q hk' ω, hη, zero_smul, sub_zero, ih]

private lemma continuous_gradF_conv {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) :
    @Continuous (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix instTopologicalSpaceMatrix gradF := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [Metric.continuous_iff]
  intro X₀ ε hε
  let C : ℝ := ((m * n : ℕ) : ℝ) + 1
  have hC : 0 < C := by positivity
  have hL_nn : 0 ≤ L := by
    open scoped Matrix.Norms.Frobenius in
    exact (isFrobeniusSmooth_iff.mp hf).nonneg
  refine ⟨ε / ((L + 1) * C), by positivity, fun Y hY ↦ ?_⟩
  have hentry : ∀ i' j', |Y i' j' - X₀ i' j'| < ε / ((L + 1) * C) := fun i' j' ↦ by
    have h1 := abs_orthogonal_mul_apply_sq_le_opNorm_sq
      (1 : Matrix.orthogonalGroup (Fin m) ℝ) (1 : Matrix.orthogonalGroup (Fin n) ℝ) (Y - X₀) i' j'
    simp only [OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      opNorm_eq_norm, ← dist_eq_norm, Matrix.sub_apply] at h1
    have h2 : |Y i' j' - X₀ i' j'| ≤ dist Y X₀ :=
      (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by simpa only [sq_abs] using h1)
    exact h2.trans_lt hY
  have hfrob_le : frobeniusNorm (Y - X₀) < C * (ε / ((L + 1) * C)) := by
    have hsq : frobeniusNorm (Y - X₀) ^ 2 < (C * (ε / ((L + 1) * C))) ^ 2 := by
      rw [frobeniusNorm_sq_eq_sum_sq]
      simp only [Matrix.sub_apply]
      have hsum : ∑ i' : Fin m, ∑ j' : Fin n, (Y i' j' - X₀ i' j') ^ 2 ≤
          ((m * n : ℕ) : ℝ) * (ε / ((L + 1) * C)) ^ 2 := by
        calc ∑ i' : Fin m, ∑ j' : Fin n, (Y i' j' - X₀ i' j') ^ 2
            ≤ ∑ _i' : Fin m, ∑ _j' : Fin n, (ε / ((L + 1) * C)) ^ 2 :=
              Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hentry i' j').le 2
          _ = ((m * n : ℕ) : ℝ) * (ε / ((L + 1) * C)) ^ 2 := by simp [mul_assoc]
      have hmn_lt : ((m * n : ℕ) : ℝ) < C ^ 2 := by
        have h1 : ((m * n : ℕ) : ℝ) < C := lt_add_one _
        have h2 : (1 : ℝ) ≤ C := le_add_of_nonneg_left (Nat.cast_nonneg _)
        nlinarith
      have hpos_sq : 0 < (ε / ((L + 1) * C)) ^ 2 := by positivity
      nlinarith
    exact (sq_lt_sq₀ (frobeniusNorm_nonneg _) (by positivity)).mp hsq
  have hgrad_lip : frobeniusNorm (gradF Y - gradF X₀) ≤ L * frobeniusNorm (Y - X₀) := by
    open scoped Matrix.Norms.Frobenius in
    exact (isFrobeniusSmooth_iff.mp hf).lipschitz Y X₀
  have hgrad_ij : |gradF Y i j - gradF X₀ i j| ≤ frobeniusNorm (gradF Y - gradF X₀) := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobeniusNorm_eq_norm]; exact Matrix.norm_apply_le_frobenius_norm (gradF Y - gradF X₀) i j
  have h_mul : L * frobeniusNorm (Y - X₀) < (L + 1) * (C * (ε / ((L + 1) * C))) := by
    have hC_pos : 0 < C * (ε / ((L + 1) * C)) := by positivity
    calc L * frobeniusNorm (Y - X₀)
        ≤ L * (C * (ε / ((L + 1) * C))) := mul_le_mul_of_nonneg_left hfrob_le.le hL_nn
      _ < (L + 1) * (C * (ε / ((L + 1) * C))) :=
          mul_lt_mul_of_pos_right (lt_add_one L) hC_pos
  have h_lt : (L + 1) * (C * (ε / ((L + 1) * C))) = ε := by
    have hL1 : L + 1 ≠ 0 := by positivity
    have hC_ne : C ≠ 0 := hC.ne'
    field_simp
  rw [Real.dist_eq, ← h_lt]
  exact hgrad_ij.trans_lt (hgrad_lip.trans_lt h_mul)

private lemma gsoap_conv_range_properties {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {m n K : ℕ} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (σ_op : ℝ)
    (heps : 0 < cfg.eps) (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    (hP : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)))
    (hQ : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ) :
    (∀ k, 1 ≤ k → k ≤ K → StronglyMeasurable[ℱ k] (gsoapG cfg X₁ gradOracle P Q k)) ∧
    (∀ k, 1 ≤ k → k ≤ K → StronglyMeasurable[ℱ (k - 1)]
      (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ∧
    (∀ k, 1 ≤ k → k ≤ K → Integrable (fun ω ↦
      (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K → Integrable (fun ω ↦
      (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
        gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K → Integrable (fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
      (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K →
      Integrable (fun ω ↦ Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K → StronglyMeasurable[ℱ (k - 1)]
      (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k)) ∧
    (∀ k, 1 ≤ k → k ≤ K → ∀ i j, Integrable (fun ω ↦ Real.sqrt
      (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps)) μ) := by
  classical
  let P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ := fun s ω ↦ if s < K then P s ω else 1
  let Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ := fun s ω ↦ if s < K then Q s ω else 1
  let gradOracle' : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ :=
    fun s X ω ↦ if 1 ≤ s ∧ s ≤ K then gradOracle s X ω else 0
  have hP'_eq : ∀ r < K, P' r = P r := fun r hr ↦ by ext ω i j; simp [P', hr]
  have hQ'_eq : ∀ r < K, Q' r = Q r := fun r hr ↦ by ext ω i j; simp [Q', hr]
  have hGrad'_eq : ∀ r, 1 ≤ r → r ≤ K → gradOracle' r = gradOracle r := fun r hr1 hr2 ↦ by
    ext X ω i j; simp [gradOracle', hr1, hr2]
  have hP'_sm : ∀ s, StronglyMeasurable[ℱ s] (fun ω ↦ (P' s ω : Matrix (Fin m) (Fin m) ℝ)) := by
    intro s
    by_cases hs : s < K
    · convert hP s hs using 1; ext ω; simp [P', hs]
    · convert (stronglyMeasurable_const :
        StronglyMeasurable[ℱ s] (fun _ : Ω ↦ (1 : Matrix (Fin m) (Fin m) ℝ))) using 1
      ext ω; simp [P', hs]
  have hQ'_sm : ∀ s, StronglyMeasurable[ℱ s] (fun ω ↦ (Q' s ω : Matrix (Fin n) (Fin n) ℝ)) := by
    intro s
    by_cases hs : s < K
    · convert hQ s hs using 1; ext ω; simp [Q', hs]
    · convert (stronglyMeasurable_const :
        StronglyMeasurable[ℱ s] (fun _ : Ω ↦ (1 : Matrix (Fin n) (Fin n) ℝ))) using 1
      ext ω; simp [Q', hs]
  have hGrad'_meas : ∀ s, @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
      (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
      (Function.uncurry (gradOracle' s)) := by
    intro s
    by_cases hs : 1 ≤ s ∧ s ≤ K
    · convert hGrad s hs.1 hs.2 using 1; ext ⟨X, ω⟩; simp [gradOracle', hs]
    · have h0 : Function.uncurry (gradOracle' s) = fun _ ↦ (0 : Matrix (Fin m) (Fin n) ℝ) := by
        ext ⟨X, ω⟩; simp [gradOracle', hs]
      rw [h0]
      let m_s : MeasurableSpace Ω := ℱ s
      exact @measurable_const (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ × Ω)
        inferInstance (@Prod.instMeasurableSpace _ _ inferInstance m_s) 0
  have hX'_eq : ∀ s, s ≤ K + 1 →
      gsoapX cfg X₁ gradOracle' P' Q' s = gsoapX cfg X₁ gradOracle P Q s :=
    fun _ hs ↦ gsoapX_congr cfg X₁ hs hP'_eq hQ'_eq hGrad'_eq
  have hG'_eq : ∀ s, 1 ≤ s → s ≤ K →
      gsoapG cfg X₁ gradOracle' P' Q' s = gsoapG cfg X₁ gradOracle P Q s :=
    fun _ hs1 hs2 ↦ gsoapG_congr cfg X₁ hs1 hs2 hP'_eq hQ'_eq hGrad'_eq
  have hVtilde'_eq : ∀ s, 1 ≤ s → s ≤ K →
      gsoapTildeV cfg X₁ gradOracle' P' Q' gradF σ_op s =
        gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op s :=
    fun _ hs1 hs2 ↦ gsoapTildeV_congr cfg X₁ gradF σ_op hs1 hs2 hP'_eq hQ'_eq hGrad'_eq
  have hint := gsoap_integrable (ℱ := ℱ) (μ := μ) (K := K) (cfg := cfg) (X₁ := X₁)
    (gradOracle := gradOracle') (P := P') (Q := Q') hf heps hbeta0 hbeta1 hP'_sm hQ'_sm hGrad'_meas
    (fun s hs1 hs2 ↦ by
      simp_rw [congr_fun (hG'_eq s hs1 hs2), congr_fun (hX'_eq s (hs2.trans (Nat.le_succ K)))]
      exact hG_sq s hs1 hs2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hkK; rw [← hG'_eq k hk1 hkK]
    exact gsoapG_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas hk1
  · intro k hk1 hkK; simp_rw [← hX'_eq k (hkK.trans (Nat.le_succ K))]
    exact (continuous_gradF_conv hf).comp_stronglyMeasurable
      (gsoapX_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas hk1)
  · intro k hk1 hkK; simp_rw [← hX'_eq k (hkK.trans (Nat.le_succ K))]
    open scoped Matrix.Norms.Frobenius in
    have hmem := hint.2.2.2.1 k hk1 (hkK.trans (Nat.le_succ K))
    have hnorm := hmem.norm
    simpa only [frobeniusNorm_eq_norm, Real.norm_of_nonneg (norm_nonneg _)] using
      (memLp_two_iff_integrable_sq_norm hnorm.aestronglyMeasurable).mp hnorm
  · intro k hk1 hkK
    have haes : AEStronglyMeasurable (fun ω ↦ gsoapG cfg X₁ gradOracle P Q k ω -
        gradF (gsoapX cfg X₁ gradOracle P Q k ω)) μ := by
      have hGsm : StronglyMeasurable[ℱ k] (gsoapG cfg X₁ gradOracle P Q k) := by
        rw [← hG'_eq k hk1 hkK]
        exact gsoapG_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas hk1
      have hXsm : StronglyMeasurable[ℱ (k - 1)]
          (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) := by
        simp_rw [← hX'_eq k (hkK.trans (Nat.le_succ K))]
        exact (continuous_gradF_conv hf).comp_stronglyMeasurable
          (gsoapX_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas hk1)
      exact (hGsm.mono (ℱ.le k)).aestronglyMeasurable.sub
        (hXsm.mono (ℱ.le (k - 1))).aestronglyMeasurable
    exact integrable_opNorm_sq_of_frobeniusNorm_sq haes (hG_sq k hk1 hkK)
  · intro k hk1 hkK
    have hcongr : (fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm) =
      fun ω ↦ ((P' (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle' P' Q' k ω) *
        (Q' (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm := by
      ext ω
      simp only [hP'_eq (k - 1) (by omega), hQ'_eq (k - 1) (by omega),
        hX'_eq k (hkK.trans (Nat.le_succ K))]
    rw [hcongr]
    exact hint.2.2.2.2.2.2.2.2.1 k hk1 hkK
  · intro k hk1 hkK; simp_rw [← hX'_eq k (hkK.trans (Nat.le_succ K))]
    exact hint.2.2.2.2.2.2.2.2.2 k hk1 hkK
  · intro k hk1 hkK; rw [← hVtilde'_eq k hk1 hkK]
    exact gsoapTildeV_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas
      (continuous_gradF_conv hf) hk1
  · intro k hk1 hkK i j; simp_rw [← hVtilde'_eq k hk1 hkK]
    exact hint.2.2.2.2.2.2.2.1 σ_op k hk1 hkK i j

private lemma holder_entryL1_sum_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m n K : ℕ} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) (heps : 0 < cfg.eps) (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    (hGradX_sm : ∀ k, 1 ≤ k → k ≤ K →
      AEStronglyMeasurable (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) μ)
    (hP_sm : ∀ k, 1 ≤ k → k ≤ K →
      AEStronglyMeasurable (fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)) μ)
    (hQ_sm : ∀ k, 1 ≤ k → k ≤ K →
      AEStronglyMeasurable (fun ω ↦ (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) μ)
    (hVtilde_sm : ∀ k, 1 ≤ k → k ≤ K →
      AEStronglyMeasurable (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k) μ)
    (hGradX_sq : ∀ k, 1 ≤ k → k ≤ K →
      Integrable (fun ω ↦ frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2) μ)
    (hSqrtV_int : ∀ k, 1 ≤ k → k ≤ K → ∀ i j,
      Integrable (fun ω ↦ Real.sqrt
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps)) μ) :
    (∑ k ∈ Finset.Icc 1 K, ∫ ω, ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
      (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm ∂μ) ^ 2 ≤
      (∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm (entryDiv
        ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
        (entryFourthRoot (entryAddConst
          (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ) *
      (∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, ∑ j : Fin n,
        ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ) := by
  let Gtilde : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ := fun k ω ↦
    (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
      (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)
  let D : ℕ → Fin m → Fin n → Ω → ℝ := fun k i j ω ↦
    Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps)
  have hD_pos : ∀ k i j ω, 0 < D k i j ω := fun k i j ω ↦ by
    have hv : 0 ≤ gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j :=
      gsoapTildeV_nonneg hbeta0 hbeta1 k ω i j
    exact Real.sqrt_pos.mpr (by linarith)
  have hGtilde_sm : ∀ k, 1 ≤ k → k ≤ K → AEStronglyMeasurable (Gtilde k) μ := by
    intro k hk1 hkK
    have hmul1 : Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
        p.1 * p.2) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply]; fun_prop
    have hmul2 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        p.1 * p.2) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply]; fun_prop
    have htr : Continuous
        (Matrix.transpose : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    exact hmul2.comp_aestronglyMeasurable
      ((hmul1.comp_aestronglyMeasurable
        ((htr.comp_aestronglyMeasurable (hP_sm k hk1 hkK)).prodMk (hGradX_sm k hk1 hkK))).prodMk
        (hQ_sm k hk1 hkK))
  have h_entry_int : ∀ k, 1 ≤ k → k ≤ K → ∀ i j,
      Integrable (fun ω ↦ |Gtilde k ω i j|) μ := by
    intro k hk1 hkK i j
    have hij_sm : AEStronglyMeasurable (fun ω ↦ |Gtilde k ω i j|) μ :=
      continuous_abs.comp_aestronglyMeasurable
        ((continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
          |>.comp_aestronglyMeasurable (hGtilde_sm k hk1 hkK))
    have hdom : Integrable (fun ω ↦ frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2 +
        1) μ := (hGradX_sq k hk1 hkK).add (integrable_const 1)
    refine hdom.mono' hij_sm (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hle : |Gtilde k ω i j| ≤ frobeniusNorm (Gtilde k ω) := by
      open scoped Matrix.Norms.Frobenius in
      rw [frobeniusNorm_eq_norm]; exact Matrix.norm_apply_le_frobenius_norm (Gtilde k ω) i j
    rw [frobeniusNorm_orthogonal_conj (P (k - 1) ω) (Q (k - 1) ω)] at hle
    nlinarith [sq_nonneg (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) - 1)]
  have h_ratio_int : ∀ k, 1 ≤ k → k ≤ K → ∀ i j,
      Integrable (fun ω ↦ (Gtilde k ω i j) ^ 2 / D k i j ω) μ := by
    intro k hk1 hkK i j
    have hij_sm : AEStronglyMeasurable (fun ω ↦ Gtilde k ω i j) μ :=
      (continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
        |>.comp_aestronglyMeasurable (hGtilde_sm k hk1 hkK)
    have hv_sm : AEStronglyMeasurable (fun ω ↦
        gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j) μ :=
      (continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
        |>.comp_aestronglyMeasurable (hVtilde_sm k hk1 hkK)
    have hsq_int : Integrable (fun ω ↦ (Gtilde k ω i j) ^ 2) μ := by
      refine ((hGradX_sq k hk1 hkK).const_mul 1).mono'
        ((continuous_pow 2).comp_aestronglyMeasurable hij_sm) (ae_of_all μ fun ω ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (sq_nonneg _),
        ← frobeniusNorm_orthogonal_conj (P (k - 1) ω) (Q (k - 1) ω)
          (gradF (gsoapX cfg X₁ gradOracle P Q k ω)),
        frobeniusNorm_sq_eq_sum_sq]
      exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    exact integrable_div_sqrt_add_eps heps hsq_int (fun _ ↦ sq_nonneg _) hv_sm
      (fun ω ↦ gsoapTildeV_nonneg hbeta0 hbeta1 k ω i j)
  have h_entry_cs : ∀ k ∈ Finset.Icc 1 K, ∀ i j,
      ∫ ω, |Gtilde k ω i j| ∂μ ≤
        Real.sqrt (∫ ω, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ) *
          Real.sqrt (∫ ω, D k i j ω ∂μ) := by
    intro k hk i j; rw [Finset.mem_Icc] at hk
    let U : Ω → ℝ := fun ω ↦ |Gtilde k ω i j| / Real.sqrt (D k i j ω)
    let V : Ω → ℝ := fun ω ↦ Real.sqrt (D k i j ω)
    have hU2 : (fun ω ↦ U ω ^ 2) = fun ω ↦ (Gtilde k ω i j) ^ 2 / D k i j ω := by
      ext ω
      simp only [U, div_pow, sq_abs, Real.sq_sqrt (hD_pos k i j ω).le]
    have hV2 : (fun ω ↦ V ω ^ 2) = fun ω ↦ D k i j ω := by
      ext ω
      simp only [V, Real.sq_sqrt (hD_pos k i j ω).le]
    have hUV : (fun ω ↦ U ω * V ω) = fun ω ↦ |Gtilde k ω i j| := by
      ext ω
      simp only [U, V]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hD_pos k i j ω)).ne'
    have hcs := integral_mul_sq_le
      (hU2 ▸ h_ratio_int k hk.1 hk.2 i j)
      (hV2 ▸ hSqrtV_int k hk.1 hk.2 i j)
      (hUV ▸ h_entry_int k hk.1 hk.2 i j)
    rw [hU2, hV2, hUV] at hcs
    have h_lhs_nn : 0 ≤ ∫ ω, |Gtilde k ω i j| ∂μ := integral_nonneg fun ω ↦ abs_nonneg _
    have h_a_nn : 0 ≤ ∫ ω, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ :=
      integral_nonneg fun ω ↦ div_nonneg (sq_nonneg _) (hD_pos k i j ω).le
    have h_b_nn : 0 ≤ ∫ ω, D k i j ω ∂μ := integral_nonneg fun ω ↦ (hD_pos k i j ω).le
    have hsq : (∫ ω, |Gtilde k ω i j| ∂μ) ^ 2 ≤
        (Real.sqrt (∫ ω, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ) *
          Real.sqrt (∫ ω, D k i j ω ∂μ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h_a_nn, Real.sq_sqrt h_b_nn]
      exact hcs
    exact (sq_le_sq₀ h_lhs_nn (by positivity)).mp hsq
  let S_idx : Finset (ℕ × Fin m × Fin n) := Finset.Icc 1 K ×ˢ (Finset.univ ×ˢ Finset.univ)
  have h_sum_rewrite : ∑ k ∈ Finset.Icc 1 K, ∫ ω, (Gtilde k ω).entryL1Norm ∂μ =
      ∑ p ∈ S_idx, ∫ ω, |Gtilde p.1 ω p.2.1 p.2.2| ∂μ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have h_def : (fun ω ↦ (Gtilde k ω).entryL1Norm) =
        fun ω ↦ ∑ i : Fin m, ∑ j : Fin n, |Gtilde k ω i j| := by
      ext ω; exact Matrix.entryL1Norm_def (Gtilde k ω)
    rw [h_def, Finset.sum_product]
    have h_outer : (∫ ω, ∑ i : Fin m, ∑ j : Fin n, |Gtilde k ω i j| ∂μ) =
        ∑ i : Fin m, ∫ ω, ∑ j : Fin n, |Gtilde k ω i j| ∂μ := by
      simpa only [Finset.sum_apply] using
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ h_entry_int k hk.1 hk.2 i j
    rw [h_outer]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Finset.sum_apply] using
      integral_finsetSum Finset.univ fun j _ ↦ h_entry_int k hk.1 hk.2 i j
  have h_sum_le : ∑ p ∈ S_idx, ∫ ω, |Gtilde p.1 ω p.2.1 p.2.2| ∂μ ≤
      ∑ p ∈ S_idx, Real.sqrt (∫ ω, (Gtilde p.1 ω p.2.1 p.2.2) ^ 2 / D p.1 p.2.1 p.2.2 ω ∂μ) *
        Real.sqrt (∫ ω, D p.1 p.2.1 p.2.2 ω ∂μ) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hk, _⟩
    exact h_entry_cs p.1 hk p.2.1 p.2.2
  have h_fin_cs := Finset.sum_mul_sq_le_sq_mul_sq S_idx
    (fun p ↦ Real.sqrt (∫ ω, (Gtilde p.1 ω p.2.1 p.2.2) ^ 2 / D p.1 p.2.1 p.2.2 ω ∂μ))
    (fun p ↦ Real.sqrt (∫ ω, D p.1 p.2.1 p.2.2 ω ∂μ))
  have h_sq_a : ∑ p ∈ S_idx,
      (Real.sqrt (∫ ω, (Gtilde p.1 ω p.2.1 p.2.2) ^ 2 / D p.1 p.2.1 p.2.2 ω ∂μ)) ^ 2 =
      ∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm (entryDiv (Gtilde k ω)
        (entryFourthRoot (entryAddConst
          (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.sum_product]
    have h_inner : ∀ i : Fin m, ∑ j : Fin n,
        (Real.sqrt (∫ ω, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ)) ^ 2 =
        ∫ ω, ∑ j : Fin n, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ := by
      intro i
      have hterm : ∀ j : Fin n, (Real.sqrt (∫ ω, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ)) ^ 2 =
          ∫ ω, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ := fun j ↦
        Real.sq_sqrt (integral_nonneg fun ω ↦ div_nonneg (sq_nonneg _) (hD_pos k i j ω).le)
      simp_rw [hterm]
      simpa only [Finset.sum_apply] using
        (integral_finsetSum Finset.univ fun j _ ↦ h_ratio_int k hk.1 hk.2 i j).symm
    simp_rw [h_inner]
    have h_outer : ∑ i : Fin m, ∫ ω, ∑ j : Fin n, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ =
        ∫ ω, ∑ i : Fin m, ∑ j : Fin n, (Gtilde k ω i j) ^ 2 / D k i j ω ∂μ := by
      simpa only [Finset.sum_apply] using
        (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ h_ratio_int k hk.1 hk.2 i j).symm
    rw [h_outer]
    congr 1; ext ω
    rw [frobeniusNorm_sq_entryDiv_entryFourthRoot (Gtilde k ω)
      (entryAddConst (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps)]
    simp only [entryAddConst_apply, D]
  have h_sq_b : ∑ p ∈ S_idx, (Real.sqrt (∫ ω, D p.1 p.2.1 p.2.2 ω ∂μ)) ^ 2 =
      ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, ∑ j : Fin n, ∫ ω, D k i j ω ∂μ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact Real.sq_sqrt (integral_nonneg fun ω ↦ (hD_pos k i j ω).le)
  rw [h_sq_a, h_sq_b] at h_fin_cs
  have h_lhs_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, ∫ ω, (Gtilde k ω).entryL1Norm ∂μ :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ Matrix.entryL1Norm_nonneg _
  rw [h_sum_rewrite] at h_lhs_nn ⊢
  exact (pow_le_pow_left₀ h_lhs_nn h_sum_le 2).trans h_fin_cs

private lemma sqrt_add_le_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : (Real.sqrt (a + b)) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hprod : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq

private lemma rate_algebraic_bound {m n K : ℕ} {L diff σ_op sigmaFHatSq eps S : ℝ}
    (hK : 0 < (K : ℝ)) (hL : 0 < L) (hdiff : 0 < diff) (hσ : σ_op ≠ 0)
    (hsig : 0 < sigmaFHatSq) (heps : eps = σ_op ^ 2)
    (hS_sq : S ^ 2 ≤ 7 * Real.sqrt ((K : ℝ) * sigmaFHatSq * L * diff / eps) *
      ((K : ℝ) * (m : ℝ) * (n : ℝ) * Real.sqrt (σ_op ^ 2 + eps) +
        14 * Real.sqrt ((K : ℝ) * sigmaFHatSq * L * diff / eps))) :
    (1 / (K : ℝ)) * S ≤
      10 * Real.sqrt (sigmaFHatSq * L * diff / ((K : ℝ) * σ_op ^ 2)) +
        4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4) := by
  set R : ℝ := Real.sqrt ((K : ℝ) * sigmaFHatSq * L * diff / eps)
  have hσ2_pos : 0 < σ_op ^ 2 := sq_pos_of_ne_zero hσ
  have heps_pos : 0 < eps := by rw [heps]; exact hσ2_pos
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (K : ℝ) * sigmaFHatSq * L * diff / eps := Real.sq_sqrt (by positivity)
  set C : ℝ := 7 * (m : ℝ) * (n : ℝ) * (K : ℝ) * Real.sqrt (σ_op ^ 2 + eps) * R
  have hC_nn : 0 ≤ C := by positivity
  have hS_le_sqrt : S ≤ Real.sqrt (98 * R ^ 2 + C) := by
    have h_expand : 7 * R * ((K : ℝ) * (m : ℝ) * (n : ℝ) * Real.sqrt (σ_op ^ 2 + eps) + 14 * R) =
        98 * R ^ 2 + C := by dsimp [C]; ring
    rw [h_expand] at hS_sq
    exact Real.le_sqrt_of_sq_le hS_sq
  have h_split := hS_le_sqrt.trans (sqrt_add_le_sqrt (by positivity) hC_nn)
  have h_t1 : Real.sqrt (98 * R ^ 2) / (K : ℝ) ≤
      10 * Real.sqrt (sigmaFHatSq * L * diff / ((K : ℝ) * σ_op ^ 2)) := by
    have hsq : (Real.sqrt (98 * R ^ 2) / (K : ℝ)) ^ 2 ≤
        (10 * Real.sqrt (sigmaFHatSq * L * diff / ((K : ℝ) * σ_op ^ 2))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), hR_sq, mul_pow,
        Real.sq_sqrt (by positivity), heps]
      have hK_ne : (K : ℝ) ≠ 0 := hK.ne'
      have h_id : 98 * ((K : ℝ) * sigmaFHatSq * L * diff / σ_op ^ 2) / (K : ℝ) ^ 2 =
          98 * (sigmaFHatSq * L * diff / ((K : ℝ) * σ_op ^ 2)) := by
        field_simp
      rw [h_id]
      have hpos_term : 0 ≤ sigmaFHatSq * L * diff / ((K : ℝ) * σ_op ^ 2) := by positivity
      nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have h_t2 : Real.sqrt C / (K : ℝ) ≤
      4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
        (sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hpow4 : (Real.sqrt C / (K : ℝ)) ^ 4 ≤
        (4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 := by
      have h_lhs4 : (Real.sqrt C / (K : ℝ)) ^ 4 =
          98 * ((m : ℝ) * (n : ℝ)) ^ 2 * (sigmaFHatSq * L * diff / (K : ℝ)) := by
        have h1 : (Real.sqrt C / (K : ℝ)) ^ 4 = ((Real.sqrt C) ^ 2) ^ 2 / (K : ℝ) ^ 4 := by
          rw [div_pow]; ring
        rw [h1, Real.sq_sqrt hC_nn]
        have hC2 : C ^ 2 = 49 * ((m : ℝ) * (n : ℝ)) ^ 2 * (K : ℝ) ^ 2 *
            (Real.sqrt (σ_op ^ 2 + eps)) ^ 2 * R ^ 2 := by
          dsimp [C]; ring
        rw [hC2, Real.sq_sqrt (by positivity), hR_sq, heps]
        have hK_ne : (K : ℝ) ≠ 0 := hK.ne'
        field_simp; ring
      have h_rhs4 : (4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 =
          256 * ((m : ℝ) * (n : ℝ)) ^ 2 * (sigmaFHatSq * L * diff / (K : ℝ)) := by
        have h_rpow : ((sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 =
            sigmaFHatSq * L * diff / (K : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have h_mn4 : (Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 4 = ((m : ℝ) * (n : ℝ)) ^ 2 := by
          calc (Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 4
              = ((Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 2) ^ 2 := by ring
            _ = ((m : ℝ) * (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        calc (4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
              (sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4
            = 256 * (Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 4 *
                ((sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 := by ring
          _ = 256 * ((m : ℝ) * (n : ℝ)) ^ 2 * (sigmaFHatSq * L * diff / (K : ℝ)) := by
                rw [h_mn4, h_rpow]
      rw [h_lhs4, h_rhs4]
      have hpos_term : 0 ≤ ((m : ℝ) * (n : ℝ)) ^ 2 * (sigmaFHatSq * L * diff / (K : ℝ)) := by
        positivity
      nlinarith
    have h_l_nn : 0 ≤ Real.sqrt C / (K : ℝ) := by positivity
    have h_r_nn : 0 ≤ 4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
        (sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
    have hsq2 : (Real.sqrt C / (K : ℝ)) ^ 2 ≤
        (4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 := by
      have h4_eq : ((Real.sqrt C / (K : ℝ)) ^ 2) ^ 2 ≤
          ((4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
            (sigmaFHatSq * L * diff / (K : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 := by
        simpa only [← pow_mul] using hpow4
      exact (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mp h4_eq
    exact (sq_le_sq₀ h_l_nn h_r_nn).mp hsq2
  have hdivK := div_le_div_of_nonneg_right h_split hK.le
  rw [add_div] at hdivK
  rw [one_div_mul_eq_div]
  linarith

end Helpers

/-! ### 2. Main Convergence Theorems (Theorem 1) -/

section MainTheorem

/-- **Main Convergence Rate for Generalized SOAP**:
Suppose `f` is Frobenius `L`-smooth and bounded below by `fStar`, `1 ≤ K`, `σ_op ≠ 0`,
`γ ∈ (0, 1]`, `σ̂_F^2 = max { σ_F^2, L (f(X₁) - f^*) / (K γ^2) }`,
`0 ≤ β < 1`, `ε = σ_op^2`, `1 - θ = √(L (f(X₁) - f^*) / (K σ̂_F^2))`, and
`η = √(ε (f(X₁) - f^*) / (4 L K σ̂_F^2))`. Under unbiased stochastic gradients with
conditional Frobenius and spectral noise variance bounded by `σ_F^2` and `σ_op^2` and
`ℱ_{k-1}`-adapted orthogonal projections `P_{k-1}, Q_{k-1}`, both the projected entrywise `L^1`
gradient average and the primal nuclear-norm gradient average satisfy
`10 √(σ̂_F^2 L (f(X₁) - f^*) / (K σ_op^2)) + 4 √(mn) (σ̂_F^2 L (f(X₁) - f^*) / K)^{1/4}`. -/
theorem gsoap_convergence_rate {m n K : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L fStar : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF)
    (hlow : ∀ Y, fStar ≤ f Y)
    (σ_F σ_op γ : ℝ) (hK : 1 ≤ K)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ_op : σ_op ≠ 0)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta < 1)
    (heps_eq : cfg.eps = σ_op ^ 2)
    (htheta_eq : 1 - cfg.theta = Real.sqrt (L * (f X₁ - fStar) /
      ((K : ℝ) * max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2)))))
    (heta_eq : cfg.eta = Real.sqrt (cfg.eps * (f X₁ - fStar) /
      (4 * L * (K : ℝ) * max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2)))))
    (hP : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)))
    (hQ : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ)
    (hUnbiased : ∀ s, 1 ≤ s → s ≤ K →
      μ[gsoapG cfg X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω))
    (hVarF : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ frobeniusNorm
        (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2)
    (hVarOp : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    let sigmaFHatSq := max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2))
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm ∂μ ≤
      10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) +
        4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) ∧
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ∂μ ≤
      10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) +
        4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) := by
  intro sigmaFHatSq
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ2_pos : 0 < σ_op ^ 2 := sq_pos_of_ne_zero hσ_op
  have heps_pos : 0 < cfg.eps := by rw [heps_eq]; exact hσ2_pos
  have hL_nn : 0 ≤ L := by
    open scoped Matrix.Norms.Frobenius in
    exact (isFrobeniusSmooth_iff.mp hf).nonneg
  have hdiff_nn : 0 ≤ f X₁ - fStar := sub_nonneg.mpr (hlow X₁)
  have hsig_nn : 0 ≤ sigmaFHatSq := le_trans (sq_nonneg _) (le_max_left _ _)
  have h_rhs_nn : 0 ≤ 10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) +
      4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
        (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) := by
    have h1 : 0 ≤ 10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ 4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
        (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by positivity) _)
    linarith
  by_cases h_deg : L = 0 ∨ f X₁ = fStar
  · have hgrad_zero : ∀ k, 1 ≤ k → k ≤ K → ∀ ω,
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) = 0 := by
      rcases h_deg with hL0 | hf0
      · subst hL0
        intro k _ _ ω
        exact grad_eq_zero_of_isFrobeniusSmooth_zero hf hlow _
      · rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
        · have hL0' : L = 0 := hL0.symm
          subst hL0'
          intro k _ _ ω
          exact grad_eq_zero_of_isFrobeniusSmooth_zero hf hlow _
        · have heta0 : cfg.eta = 0 := by
            rw [heta_eq, hf0, sub_self, mul_zero, zero_div, Real.sqrt_zero]
          intro k hk1 _ ω
          rw [gsoapX_eq_of_eta_zero cfg X₁ gradOracle P Q heta0 hk1 ω]
          have hsq := frobeniusNorm_grad_sq_le_two_mul_sub hf hL_pos hlow X₁
          rw [hf0, sub_self, mul_zero] at hsq
          have hfn0 : frobeniusNorm (gradF X₁) = 0 :=
            le_antisymm (by nlinarith [frobeniusNorm_nonneg (gradF X₁)]) (frobeniusNorm_nonneg _)
          open scoped Matrix.Norms.Frobenius in
          rw [frobeniusNorm_eq_norm, norm_eq_zero] at hfn0
          exact hfn0
    have h_l1_zero : (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm ∂μ = 0 := by
      have hsum0 : ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
            (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm ∂μ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        simp [hgrad_zero k hk.1 hk.2, Matrix.entryL1Norm_def]
      rw [hsum0, mul_zero]
    have h_nuc_zero : (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ∂μ = 0 := by
      have hsum0 : ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ∂μ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        simp [hgrad_zero k hk.1 hk.2]
      rw [hsum0, mul_zero]
    exact ⟨h_l1_zero.trans_le h_rhs_nn, h_nuc_zero.trans_le h_rhs_nn⟩
  · push Not at h_deg
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm h_deg.1)
    have hdiff_pos : 0 < f X₁ - fStar :=
      lt_of_le_of_ne hdiff_nn (sub_ne_zero.mpr h_deg.2).symm
    have hsig_pos : 0 < sigmaFHatSq :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hsig_ge : σ_F ^ 2 ≤ sigmaFHatSq := le_max_left _ _
    have hgamma : L * (f X₁ - fStar) ≤ (K : ℝ) * sigmaFHatSq := by
      have h1 : L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2) ≤ sigmaFHatSq := le_max_right _ _
      have h2 : L * (f X₁ - fStar) ≤ sigmaFHatSq * ((K : ℝ) * γ ^ 2) :=
        (div_le_iff₀ (by positivity)).mp h1
      have hγ_sq : γ ^ 2 ≤ 1 := by nlinarith
      have h3 : sigmaFHatSq * ((K : ℝ) * γ ^ 2) ≤ sigmaFHatSq * ((K : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ_sq hK_pos.le) hsig_pos.le
      linarith
    have h1θ_pos : 0 < 1 - cfg.theta := by
      rw [htheta_eq]; exact Real.sqrt_pos.mpr (by positivity)
    have h1θ_le : 1 - cfg.theta ≤ 1 := by
      rw [htheta_eq]
      exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr hgamma)
    have htheta0 : 0 ≤ cfg.theta := by linarith
    have htheta1 : cfg.theta < 1 := by linarith
    have hprop := gsoap_conv_range_properties (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q
      hf σ_op heps_pos hbeta0 hbeta1.le hP hQ hGrad hG_sq
    have h_weighted := gsoap_sum_gradProj_weighted_le (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q
      hf hlow σ_F σ_op sigmaFHatSq hK hL_pos hsig_pos hsig_ge hgamma htheta0 htheta1
      hbeta0 hbeta1.le heps_pos htheta_eq heta_eq hP hQ hGrad hG_sq hUnbiased hVarF hVarOp
    have h_second := gsoap_second_moment_integral_sum_le (ℱ := ℱ) (μ := μ)
      (cfg := cfg) (X₁ := X₁) (gradOracle := gradOracle) (P := P) (Q := Q)
      gradF σ_op K hbeta0 hbeta1 heps_pos
      (fun s hs ↦ stronglyMeasurable_orthogonalGroup_of_val (hP s hs))
      (fun s hs ↦ stronglyMeasurable_orthogonalGroup_of_val (hQ s hs))
      hprop.1 hprop.2.1 hprop.2.2.1 hprop.2.2.2.1 hUnbiased hVarOp
    have h_holder := holder_entryL1_sum_sq_le (μ := μ) cfg X₁ gradOracle P Q gradF σ_op
      heps_pos hbeta0 hbeta1.le
      (fun k hk1 hkK ↦ ((hprop.2.1 k hk1 hkK).mono (ℱ.le (k - 1))).aestronglyMeasurable)
      (fun k hk1 hkK ↦ ((hP (k - 1) (by omega)).mono (ℱ.le (k - 1))).aestronglyMeasurable)
      (fun k hk1 hkK ↦ ((hQ (k - 1) (by omega)).mono (ℱ.le (k - 1))).aestronglyMeasurable)
      (fun k hk1 hkK ↦
        ((hprop.2.2.2.2.2.2.1 k hk1 hkK).mono (ℱ.le (k - 1))).aestronglyMeasurable)
      hprop.2.2.1 hprop.2.2.2.2.2.2.2
    set A : ℝ := ∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm (entryDiv
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ
    set B : ℝ := ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, ∑ j : Fin n,
      ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ
    set S : ℝ := ∑ k ∈ Finset.Icc 1 K, ∫ ω, ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
      (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm ∂μ
    set R : ℝ := Real.sqrt ((K : ℝ) * sigmaFHatSq * L * (f X₁ - fStar) / cfg.eps)
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ Real.sqrt_nonneg _
    have hB_le : B ≤ (K : ℝ) * (m : ℝ) * (n : ℝ) * Real.sqrt (σ_op ^ 2 + cfg.eps) + 14 * R := by
      linarith
    have hS_sq : S ^ 2 ≤ 7 * R *
        ((K : ℝ) * (m : ℝ) * (n : ℝ) * Real.sqrt (σ_op ^ 2 + cfg.eps) + 14 * R) := by
      calc S ^ 2 ≤ A * B := h_holder
        _ ≤ (7 * R) * ((K : ℝ) * (m : ℝ) * (n : ℝ) * Real.sqrt (σ_op ^ 2 + cfg.eps) + 14 * R) :=
            mul_le_mul h_weighted hB_le hB_nn (by positivity)
    have h_rate1 := rate_algebraic_bound (m := m) (n := n) hK_pos hL_pos hdiff_pos
      hσ_op hsig_pos heps_eq hS_sq
    have h_nuc_le_l1 : ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ∂μ ≤ S := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact integral_mono (hprop.2.2.2.2.2.1 k hk.1 hk.2) (hprop.2.2.2.2.1 k hk.1 hk.2)
        fun ω ↦ nuclearNorm_le_entryL1Norm_orthogonal_conj (P (k - 1) ω) (Q (k - 1) ω) _
    have h_rate2 : (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ∂μ ≤
        10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) +
          4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
            (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) :=
      (mul_le_mul_of_nonneg_left h_nuc_le_l1 (by positivity)).trans h_rate1
    exact ⟨h_rate1, h_rate2⟩

/-- **Main Convergence Rate for Original SOAP**: specializes `gsoap_convergence_rate` to
`soapX`/`soapP`/`soapQ` when the eigenvector selectors `eigL`, `eigR` are measurable. -/
theorem soap_convergence_rate {m n K : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    (cfg : SOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (eigL : Matrix (Fin m) (Fin m) ℝ → Matrix.orthogonalGroup (Fin m) ℝ)
    (eigR : Matrix (Fin n) (Fin n) ℝ → Matrix.orthogonalGroup (Fin n) ℝ)
    {L fStar : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF)
    (hlow : ∀ Y, fStar ≤ f Y)
    (σ_F σ_op γ : ℝ) (hK : 1 ≤ K)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ_op : σ_op ≠ 0)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta < 1)
    (heps_eq : cfg.eps = σ_op ^ 2)
    (htheta_eq : 1 - cfg.theta = Real.sqrt (L * (f X₁ - fStar) /
      ((K : ℝ) * max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2)))))
    (heta_eq : cfg.eta = Real.sqrt (cfg.eps * (f X₁ - fStar) /
      (4 * L * (K : ℝ) * max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2)))))
    (heigL : Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ (eigL A : Matrix (Fin m) (Fin m) ℝ)))
    (heigR : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (eigR A : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω -
        gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω)) ^ 2) μ)
    (hUnbiased : ∀ s, 1 ≤ s → s ≤ K →
      μ[soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω))
    (hVarF : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ frobeniusNorm
        (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω -
          gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω)) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2)
    (hVarOp : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω -
        gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω))) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    let sigmaFHatSq := max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2))
    let P := soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
    let Q := soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
    let X := soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (X k ω) * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm ∂μ ≤
      10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) +
        4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) ∧
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, Matrix.nuclearNorm (gradF (X k ω)) ∂μ ≤
      10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) +
        4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) := by
  intro sigmaFHatSq P Q X
  have hG_eq : ∀ s ω, gsoapG cfg.toGSOAP X₁ gradOracle P Q s ω =
      soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :=
    fun s ω ↦ (soapG_eq_gsoapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω).symm
  have hX_eq : ∀ s ω, gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω =
      soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :=
    fun s ω ↦ (soapX_eq_gsoapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω).symm
  have hG_sq' : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg.toGSOAP X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω)) ^ 2) μ := by
    intro s hs1 hsK; simp_rw [hG_eq, hX_eq]; exact hG_sq s hs1 hsK
  have hUnbiased' : ∀ s, 1 ≤ s → s ≤ K →
      μ[gsoapG cfg.toGSOAP X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω) := by
    intro s hs1 hsK
    rw [funext (hG_eq s)]
    filter_upwards [hUnbiased s hs1 hsK] with ω hω
    simpa only [hX_eq] using hω
  have hVarF' : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ frobeniusNorm
        (gsoapG cfg.toGSOAP X₁ gradOracle P Q s ω -
          gradF (gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω)) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2 := by
    intro s hs1 hsK; simp_rw [hG_eq, hX_eq]; exact hVarF s hs1 hsK
  have hVarOp' : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (gsoapG cfg.toGSOAP X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω))) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2 := by
    intro s hs1 hsK; simp_rw [hG_eq, hX_eq]; exact hVarOp s hs1 hsK
  have hmain := gsoap_convergence_rate (ℱ := ℱ) (μ := μ) cfg.toGSOAP X₁ gradOracle P Q
    hf hlow σ_F σ_op γ hK hγ0 hγ1 hσ_op hbeta0 hbeta1 heps_eq htheta_eq heta_eq
    (fun s hs ↦ soapP_stronglyMeasurable cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
      (fun r hr1 hrs ↦ hGrad r hr1 (hrs.trans hs.le)) heigL heigR)
    (fun s hs ↦ soapQ_stronglyMeasurable cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
      (fun r hr1 hrs ↦ hGrad r hr1 (hrs.trans hs.le)) heigL heigR)
    hGrad hG_sq' hUnbiased' hVarF' hVarOp'
  simpa only [X, hX_eq] using hmain

/-- **Main Convergence Rate for Original SOAP on Countable Sample Spaces with Canonical
`Matrix.IsHermitian.eigenvectorUnitary` (`soapEigenvectorUnitary`)**: instantiates SOAP directly on
any countable probability space `[Countable Ω]` and arbitrary filtration `ℱ : Filtration ℕ m₀` using
Mathlib's `Matrix.IsHermitian.eigenvectorUnitary`, without requiring Borel measurability of spectral
decomposition across degenerate eigenvalue multiplicities. -/
theorem soap_convergence_rate_of_countable {m n K : ℕ} {Ω : Type*} [Countable Ω]
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    (cfg : SOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    {L fStar : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF)
    (hlow : ∀ Y, fStar ≤ f Y)
    (σ_F σ_op γ : ℝ) (hK : 1 ≤ K)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ_op : σ_op ≠ 0)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta < 1)
    (heps_eq : cfg.eps = σ_op ^ 2)
    (htheta_eq : 1 - cfg.theta = Real.sqrt (L * (f X₁ - fStar) /
      ((K : ℝ) * max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2)))))
    (heta_eq : cfg.eta = Real.sqrt (cfg.eps * (f X₁ - fStar) /
      (4 * L * (K : ℝ) * max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2)))))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) s ω -
        gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
          (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) s ω)) ^ 2) μ)
    (hUnbiased : ∀ s, 1 ≤ s → s ≤ K →
      μ[soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
          (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) s ω))
    (hVarF : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ frobeniusNorm
        (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
          (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) s ω -
          gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
            (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) s ω)) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2)
    (hVarOp : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) s ω -
        gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
          (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) s ω))) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    let eigL := soapEigenvectorUnitary m
    let eigR := soapEigenvectorUnitary n
    let sigmaFHatSq := max (σ_F ^ 2) (L * (f X₁ - fStar) / ((K : ℝ) * γ ^ 2))
    let P := soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
    let Q := soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
    let X := soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (X k ω) * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm ∂μ ≤
      10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) +
        4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) ∧
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, Matrix.nuclearNorm (gradF (X k ω)) ∂μ ≤
      10 * Real.sqrt (sigmaFHatSq * L * (f X₁ - fStar) / ((K : ℝ) * σ_op ^ 2)) +
        4 * Real.sqrt ((m : ℝ) * (n : ℝ)) *
          (sigmaFHatSq * L * (f X₁ - fStar) / (K : ℝ)) ^ ((1 : ℝ) / 4) := by
  intro eigL eigR sigmaFHatSq P Q X
  have hG_eq : ∀ s ω, gsoapG cfg.toGSOAP X₁ gradOracle P Q s ω =
      soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :=
    fun s ω ↦ (soapG_eq_gsoapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω).symm
  have hX_eq : ∀ s ω, gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω =
      soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :=
    fun s ω ↦ (soapX_eq_gsoapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω).symm
  have hG_sq' : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg.toGSOAP X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω)) ^ 2) μ := by
    intro s hs1 hsK; simp_rw [hG_eq, hX_eq]; exact hG_sq s hs1 hsK
  have hUnbiased' : ∀ s, 1 ≤ s → s ≤ K →
      μ[gsoapG cfg.toGSOAP X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω) := by
    intro s hs1 hsK
    rw [funext (hG_eq s)]
    filter_upwards [hUnbiased s hs1 hsK] with ω hω
    simpa only [hX_eq] using hω
  have hVarF' : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ frobeniusNorm
        (gsoapG cfg.toGSOAP X₁ gradOracle P Q s ω -
          gradF (gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω)) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2 := by
    intro s hs1 hsK; simp_rw [hG_eq, hX_eq]; exact hVarF s hs1 hsK
  have hVarOp' : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (gsoapG cfg.toGSOAP X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg.toGSOAP X₁ gradOracle P Q s ω))) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2 := by
    intro s hs1 hsK; simp_rw [hG_eq, hX_eq]; exact hVarOp s hs1 hsK
  have hmain := gsoap_convergence_rate (ℱ := ℱ) (μ := μ) cfg.toGSOAP X₁ gradOracle P Q
    hf hlow σ_F σ_op γ hK hγ0 hγ1 hσ_op hbeta0 hbeta1 heps_eq htheta_eq heta_eq
    (fun s hs ↦ soapP_stronglyMeasurable_of_countable (ℱ := ℱ) cfg X₁ L₀ R₀ P₀ Q₀
      fun r hr1 hrs ↦ hGrad r hr1 (hrs.trans hs.le))
    (fun s hs ↦ soapQ_stronglyMeasurable_of_countable (ℱ := ℱ) cfg X₁ L₀ R₀ P₀ Q₀
      fun r hr1 hrs ↦ hGrad r hr1 (hrs.trans hs.le))
    hGrad hG_sq' hUnbiased' hVarF' hVarOp'
  simpa only [X, hX_eq] using hmain

end MainTheorem

end Papers.arxiv_2604_21616

end
