module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity
public import Papers.arxiv_2607_23577.TailBounds
public import Papers.arxiv_2607_23577.StrictConvexity
public import Papers.arxiv_2607_23577.NeumannGlasso
public import Papers.arxiv_2607_23577.LocalMinimizer
public import Papers.arxiv_2607_23577.PrimalDualWitness

/-!
# Algorithm 1 Initialization and Main Theorem 2 for Mglasso

Algorithm 1 step 2(d) zero-masked centering, Remark 3 initialization, and the finite-sample and
bounded-heterogeneity forms of `Theorem 2` for `arXiv:2607.23577v1`, proved under standard Lean
axioms.

## Main declarations

- **Algorithm 1 & Remark 3**: `maskedCenterGammaUpdate`, `meanMat_maskedCenterGammaUpdate`,
  `identifiableHadamard_maskedCenterGammaUpdate`, `isHermitian_maskedCenterGammaUpdate`,
  `glassoInitTheta`, `glassoInitGamma`, `identifiableHadamard_glassoInit`,
  `glassoInitDecomp_of_zero_mask`, `glassoInitDecomp`.
- **Theorem 2**: `delta_pos_and_le_threshold`, `IsMglassoRecovery`, `MglassoProbRecovery`,
  `theorem_2`, `theorem_2_repaired_rpow`, `repaired_rpow_of_boundedHeterogeneity`,
  `theorem_2_of_boundedHeterogeneity`.

## Source correspondence (`main2.tex`)

- Algorithm 1 step 2(d) (`main2.tex:862-868`): `maskedCenterGammaUpdate` et al.
- `\label{Remark 3}` (`main2.tex:174-184`): `glassoInitTheta`, `glassoInitGamma`,
  `glassoInitDecomp`.
- `\label{Theorem 2}`, `\label{(49)}` (`main2.tex:381-394`): `theorem_2`,
  `theorem_2_repaired_rpow`, `theorem_2_of_boundedHeterogeneity`.

## Formalization notes

Assumption 6.2 `(48)` and Lemma 0.4 `(77)` require `r_max` sufficiently small (verified via the
exact quadratic bound in `theorem_2`, the repaired `r^(1/4)` criterion in `theorem_2_repaired_rpow`,
and `c^4 ≤ κ_sup (1 + 8/α) / 8`, `r_max ≤ 1/256` in `theorem_2_of_boundedHeterogeneity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23577

open Filter MeasureTheory Topology
open scoped BigOperators Matrix

/-! ### 1. Algorithm 1 Step 2(d) Zero-Masked Centering and Remark 3 Initialization -/

section AlgorithmUpdates

variable {V ι : Type*}

/-- Algorithm 1 step 2(d) zero-masked centering (`main2.tex:862-868`). -/
def maskedCenterGammaUpdate [Fintype ι] (Γtilde : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) :
    ι → Matrix V V ℝ :=
  fun l ↦ Matrix.of fun i j ↦ if Θ i j = 0 then 0 else centerGammaUpdate Γtilde Θ l i j

/-- Definitional expansion of `maskedCenterGammaUpdate`. -/
lemma maskedCenterGammaUpdate_def [Fintype ι] (Γtilde : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) :
    maskedCenterGammaUpdate Γtilde Θ =
      fun l ↦ Matrix.of fun i j ↦ if Θ i j = 0 then 0 else centerGammaUpdate Γtilde Θ l i j := by
  rfl

/-- Entrywise evaluation of `maskedCenterGammaUpdate`. -/
@[simp, grind =]
lemma maskedCenterGammaUpdate_apply [Fintype ι] (Γtilde : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ)
    (l : ι) (i j : V) :
    maskedCenterGammaUpdate Γtilde Θ l i j =
      if Θ i j = 0 then 0 else centerGammaUpdate Γtilde Θ l i j := by
  rfl

/-- Zero-masked centering preserves `meanMat = supportIndicator Θ` on nonempty `ι`. -/
theorem meanMat_maskedCenterGammaUpdate [Fintype ι] [Nonempty ι]
    (Γtilde : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) :
    meanMat (maskedCenterGammaUpdate Γtilde Θ) = supportIndicator Θ := by
  classical
  ext i j; rw [meanMat_apply]
  by_cases h0 : Θ i j = 0
  · simp [h0]
  · have hsum : (∑ l : ι, maskedCenterGammaUpdate Γtilde Θ l i j) =
        ∑ l : ι, centerGammaUpdate Γtilde Θ l i j :=
      Finset.sum_congr rfl fun l _ ↦ by rw [maskedCenterGammaUpdate_apply, ite_eq_right h0]
    rw [hsum, ← meanMat_apply, meanMat_centerGammaUpdate]

/-- Zero-masked centering enforces `IdentifiableHadamard Θ (maskedCenterGammaUpdate Γtilde Θ)`. -/
theorem identifiableHadamard_maskedCenterGammaUpdate [Fintype ι] [Nonempty ι]
    (Γtilde : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) :
    IdentifiableHadamard Θ (maskedCenterGammaUpdate Γtilde Θ) := by
  rw [identifiableHadamard_iff]
  refine ⟨fun i j h0 l ↦ by rw [maskedCenterGammaUpdate_apply, ite_eq_left h0], fun i j h0 ↦ ?_⟩
  rw [meanMat_maskedCenterGammaUpdate, supportIndicator_apply_of_ne_zero h0]

/-- Zero-masked centering preserves Hermitian symmetry. -/
theorem isHermitian_maskedCenterGammaUpdate [Fintype ι] {Γtilde : ι → Matrix V V ℝ}
    {Θ : Matrix V V ℝ} (hΘ : Θ.IsHermitian) (hΓ : ∀ l, (Γtilde l).IsHermitian) (l : ι) :
    (maskedCenterGammaUpdate Γtilde Θ l).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  rw [Matrix.transpose_apply, maskedCenterGammaUpdate_apply, maskedCenterGammaUpdate_apply]
  have hΘji : Θ j i = Θ i j := by simpa using hΘ.apply i j
  have hCji : centerGammaUpdate Γtilde Θ l j i = centerGammaUpdate Γtilde Θ l i j := by
    simpa using (isHermitian_centerGammaUpdate hΘ hΓ l).apply i j
  rw [hΘji, hCji]

/-- Remark 3 initial `Θ₀ = meanMat Ωg` (`main2.tex:176`). -/
def glassoInitTheta [Fintype ι] (Ωg : ι → Matrix V V ℝ) : Matrix V V ℝ := meanMat Ωg

/-- Definitional expansion of `glassoInitTheta`. -/
lemma glassoInitTheta_def [Fintype ι] (Ωg : ι → Matrix V V ℝ) :
    glassoInitTheta Ωg = meanMat Ωg := by rfl

/-- Entrywise evaluation of `glassoInitTheta`. -/
@[simp, grind =]
lemma glassoInitTheta_apply [Fintype ι] (Ωg : ι → Matrix V V ℝ) (i j : V) :
    glassoInitTheta Ωg i j = meanMat Ωg i j := by rfl

/-- Remark 3 initial `Γ₀` (`main2.tex:177-182`): `Ωg l i j / meanMat Ωg i j` or `0`. -/
def glassoInitGamma [Fintype ι] (Ωg : ι → Matrix V V ℝ) : ι → Matrix V V ℝ :=
  fun l ↦ Matrix.of fun i j ↦ if meanMat Ωg i j = 0 then 0 else Ωg l i j / meanMat Ωg i j

/-- Definitional expansion of `glassoInitGamma`. -/
lemma glassoInitGamma_def [Fintype ι] (Ωg : ι → Matrix V V ℝ) :
    glassoInitGamma Ωg =
      fun l ↦ Matrix.of fun i j ↦
        if meanMat Ωg i j = 0 then 0 else Ωg l i j / meanMat Ωg i j := by rfl

/-- Entrywise evaluation of `glassoInitGamma`. -/
@[simp, grind =]
lemma glassoInitGamma_apply [Fintype ι] (Ωg : ι → Matrix V V ℝ) (l : ι) (i j : V) :
    glassoInitGamma Ωg l i j =
      if meanMat Ωg i j = 0 then 0 else Ωg l i j / meanMat Ωg i j := by rfl

/-- Remark 3 initialization `(glassoInitTheta Ωg, glassoInitGamma Ωg)` is identifiable. -/
theorem identifiableHadamard_glassoInit [Fintype ι] (Ωg : ι → Matrix V V ℝ) :
    IdentifiableHadamard (glassoInitTheta Ωg) (glassoInitGamma Ωg) := by
  rw [identifiableHadamard_iff]
  refine ⟨fun i j h0 l ↦ ?_, fun i j h0 ↦ ?_⟩
  · rw [glassoInitTheta_apply] at h0; rw [glassoInitGamma_apply, ite_eq_left h0]
  · rw [glassoInitTheta_apply] at h0
    have hsum : (∑ l : ι, glassoInitGamma Ωg l i j) =
        (∑ l : ι, Ωg l i j) / meanMat Ωg i j := by
      simp_rw [glassoInitGamma_apply, ite_eq_right h0, Finset.sum_div]
    rw [meanMat_apply, hsum, ← mul_div_assoc, ← meanMat_apply, div_self h0]

/-- When `meanMat Ωg` zero-masks `Ωg`, Remark 3 initialization reconstructs `Ωg`. -/
theorem glassoInitDecomp_of_zero_mask [Fintype ι] (Ωg : ι → Matrix V V ℝ)
    (hmask : ∀ i j : V, meanMat Ωg i j = 0 → ∀ l : ι, Ωg l i j = 0) :
    (∀ l : ι, Ωg l = glassoInitTheta Ωg ⊙ glassoInitGamma Ωg l) ∧
      IdentifiableHadamard (glassoInitTheta Ωg) (glassoInitGamma Ωg) ∧
      glassoInitTheta Ωg = meanMat Ωg := by
  refine ⟨fun l ↦ ?_, identifiableHadamard_glassoInit Ωg, rfl⟩
  ext i j; rw [Matrix.hadamard_apply, glassoInitTheta_apply, glassoInitGamma_apply]
  by_cases h0 : meanMat Ωg i j = 0
  · rw [ite_eq_left h0, h0, zero_mul, hmask i j h0 l]
  · rw [ite_eq_right h0, mul_div_cancel₀ _ h0]

/-- Remark 3 initialization under support inclusion in `E` and sup-norm proximity to `Ω₀`
strictly within the average signal floor `|meanMat Ω₀ p|`. -/
theorem glassoInitDecomp [Fintype V] [Fintype ι] [Nonempty ι]
    {Ω₀ Ωg : ι → Matrix V V ℝ} {E : Finset (V × V)} {ε : ℝ}
    (hsupp : ∀ l : ι, HasSupportIn (Ωg l) E) (hball : Ωg ∈ supNormBall Ω₀ ε)
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|) :
    ∃ (Θ₀ : Matrix V V ℝ) (Γ₀ : ι → Matrix V V ℝ),
      (∀ l : ι, Ωg l = Θ₀ ⊙ Γ₀ l) ∧ IdentifiableHadamard Θ₀ Γ₀ ∧ Θ₀ = meanMat Ωg := by
  refine exists_hadamard_decomp_of_zero_mask Ωg fun i j h0 l ↦ ?_
  by_cases hij : (i, j) ∈ E
  · have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hdiff : |meanMat Ωg i j - meanMat Ω₀ i j| ≤ ε := by
      rw [show meanMat Ωg i j - meanMat Ω₀ i j = (meanMat Ωg - meanMat Ω₀) i j from rfl,
        ← meanMat_sub Ωg Ω₀, meanMat_apply, abs_mul, abs_of_pos (inv_pos.mpr hL)]
      calc (Fintype.card ι : ℝ)⁻¹ * |∑ k : ι, (Ωg k - Ω₀ k) i j|
          ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, |(Ωg k - Ω₀ k) i j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hL).le
        _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _k : ι, ε :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
              (Matrix.abs_entry_le_entryMaxNorm _ i j).trans ((mem_supNormBall_iff).mp hball k))
              (inv_pos.mpr hL).le
        _ = ε := by simp [Finset.sum_const, nsmul_eq_mul, hL.ne']
    rw [h0, zero_sub, abs_neg] at hdiff
    exact False.elim ((hmin (i, j) hij).not_ge hdiff)
  · exact (hasSupportIn_iff (Ωg l) E).mp (hsupp l) i j hij

end AlgorithmUpdates

/-! ### 2. Main Estimation and Support-Recovery Theorem (Theorem 2) -/

section Theorem2

/-- Positivity and threshold upper bound for the worst-case tail deviation `delta`. -/
lemma delta_pos_and_le_threshold {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {α gamma : ℝ} (hΩ₀ : ArePosDef Ω₀)
    (hsupp : HasCommonSupport Ω₀ E) (hv₀ : ∀ l, 0 < v₀ l) (hα : 0 < α)
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l) :
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
    0 < delta ∧ delta ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E /
        (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
          Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) ∧
      ∀ l l', tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤ (v₀ l')⁻¹ := by
  intro delta
  obtain ⟨l₀⟩ := ‹Nonempty ι›
  have hthresh_pos := glassoSampleThreshold_pos hΩ₀ hsupp hv₀ hα
  have hle_thresh : ∀ l : ι,
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
        glassoSampleThreshold Ω₀ E v₀ α := fun l ↦
    tailDeviationDelta_le_of_sampleThresholdN_lt hthresh_pos hbdd_n (hmono l) (hn l)
  refine ⟨(hδ_pos l₀).trans_le (Finset.le_sup' (fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)) (Finset.mem_univ l₀)),
    (Finset.sup'_le _ _ fun l _ ↦ hle_thresh l).trans ?_, fun l l' ↦ (hle_thresh l).trans ?_⟩
  · rw [glassoSampleThreshold_def]; exact min_le_left _ _
  · rw [glassoSampleThreshold_def]
    exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ l'))

/-- Joint multi-population PDW recovery condition at rate `rate : ι → ℝ`. -/
def IsMglassoRecovery {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (S Ω₀ Ωhat : ι → Matrix V V ℝ) (E : Finset (V × V)) (lam mu : ℝ) (rate : ι → ℝ) : Prop :=
  ∀ l : ι,
    Matrix.entryMaxNorm (Ωhat l - Ω₀ l) ≤ rate l ∧
    (∀ i j : V, rate l < |Ω₀ l i j| → Ωhat l i j ≠ 0) ∧
    (∀ p ∈ E, (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
      (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 +
      mu * hetPenaltyGrad Ωhat l p.1 p.2 = 0) ∧
    (∀ p ∈ Eᶜ, (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
      (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 = 0 ∧
      |pdwDualZ S Ωhat E lam l p.1 p.2| < 1) ∧
    (∀ p ∈ E, |hetPenaltyGrad Ωhat l p.1 p.2| ≤ 1)

/-- Unfolding equivalence for `IsMglassoRecovery`. -/
@[simp, grind =]
lemma isMglassoRecovery_iff {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (S Ω₀ Ωhat : ι → Matrix V V ℝ) (E : Finset (V × V)) (lam mu : ℝ) (rate : ι → ℝ) :
    IsMglassoRecovery S Ω₀ Ωhat E lam mu rate ↔
      ∀ l : ι,
        Matrix.entryMaxNorm (Ωhat l - Ω₀ l) ≤ rate l ∧
        (∀ i j : V, rate l < |Ω₀ l i j| → Ωhat l i j ≠ 0) ∧
        (∀ p ∈ E, (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 +
          mu * hetPenaltyGrad Ωhat l p.1 p.2 = 0) ∧
        (∀ p ∈ Eᶜ, (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 = 0 ∧
          |pdwDualZ S Ωhat E lam l p.1 p.2| < 1) ∧
        (∀ p ∈ E, |hetPenaltyGrad Ωhat l p.1 p.2| ≤ 1) := Iff.rfl

/-- Joint unique local minimizer and high-probability `IsMglassoRecovery` conclusion. -/
def MglassoProbRecovery {Ω V ι : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : ι → Ω → Matrix V V ℝ) (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V))
    (gamma lam mu : ℝ) (rate : ι → ℝ) : Prop :=
  let ε := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
  (∀ ω : Ω, ∃! Ωhat : ι → Matrix V V ℝ, Ωhat ∈ supNormSupportPosDefBall Ω₀ E ε ∧
    IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωhat) ∧
  ∀ Ωhat : Ω → ι → Matrix V V ℝ,
    (∀ ω : Ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E ε ∧
      IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
        (supNormSupportPosDefBall Ω₀ E ε) (Ωhat ω)) →
    ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} = 1 ∧
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (Ωhat ω) E lam mu rate}

/-- Unfolding equivalence for `MglassoProbRecovery`. -/
@[simp, grind =]
lemma mglassoProbRecovery_iff {Ω V ι : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : ι → Ω → Matrix V V ℝ) (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V))
    (gamma lam mu : ℝ) (rate : ι → ℝ) :
    MglassoProbRecovery ℙ S Ω₀ E gamma lam mu rate ↔
      let ε := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
      (∀ ω : Ω, ∃! Ωhat : ι → Matrix V V ℝ, Ωhat ∈ supNormSupportPosDefBall Ω₀ E ε ∧
        IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωhat) ∧
      ∀ Ωhat : Ω → ι → Matrix V V ℝ,
        (∀ ω : Ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E ε ∧
          IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
            (supNormSupportPosDefBall Ω₀ E ε) (Ωhat ω)) →
        ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} = 1 ∧
        1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
          ℙ.real {ω | IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (Ωhat ω) E lam mu rate} := by
  rfl

private lemma prob_mglasso_of_det {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {α gamma lam mu : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hS_meas : ∀ l, AEMeasurable (S l) ℙ) (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hδ_le : ∀ l l', tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤ (v₀ l')⁻¹)
    (Ωhat : Ω → ι → Matrix V V ℝ)
    (hΩhat : ∀ ω : Ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E
        (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)) ∧
      IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
        (supNormSupportPosDefBall Ω₀ E
          (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))) (Ωhat ω))
    (hdet : ∀ ω : Ω,
      (∀ l : ι, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤
        Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
          tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) →
      IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (Ωhat ω) E lam mu (fun l ↦
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) *
          Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
            tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))) :
    ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} = 1 ∧
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (Ωhat ω) E lam mu (fun l ↦
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) *
          Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
            tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma))} := by
  refine ⟨?_, ?_⟩
  · have huniv : {ω : Ω | ∀ l : ι, HasSupportIn (Ωhat ω l) E} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ((mem_supNormSupportPosDefBall_iff).mp (hΩhat ω).1).2.1
    rw [huniv, probReal_univ]
  · have hpt := measureReal_exists_entryMaxNorm_sub_ge_le htail hS_meas hcont hmono hδ_pos hδ_bdd
      hδ_le
    set B : Set Ω := {ω | ∃ l : ι,
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
        Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹)}
    have hB : NullMeasurableSet B ℙ :=
      (show B = ⋃ l ∈ (Finset.univ : Finset ι), {ω |
          tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
            Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹)} by ext ω; simp [B]) ▸
        NullMeasurableSet.biUnion (Finset.countable_toSet _) fun l _ ↦
          nullMeasurableSet_entryMaxNorm_ge (hS_meas l) _ _
    refine le_trans (by rw [probReal_compl_eq_one_sub₀ hB]; linarith)
      (measureReal_mono fun ω hω ↦ ?_)
    exact hdet ω fun l ↦ (lt_of_not_ge fun hle ↦ hω (by simpa [B] using ⟨l, hle⟩)).le.trans
      (Finset.le_sup' (fun l' : ι ↦
        tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) (Finset.mem_univ l))

/-- **Theorem 2** (`\label{Theorem 2}`, `main2.tex:381-394`), exact finite-sample quadratic
form. -/
theorem theorem_2 {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {n : ι → ℕ} {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma lam mu : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp (arePosDef_of_hasEigenvalueBounds heig)
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u_max := (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)
      2 * u_max * (1 + u_max) ≤ m₀ - r_max) :
    let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d := (maxRowCard E : ℝ)
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
    (∀ ω : Ω, ∃! Ωhat : ι → Matrix V V ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
          (supNormSupportPosDefBall Ω₀ E (C₁ / d)) Ωhat) ∧
    ∀ Ωhat : Ω → ι → Matrix V V ℝ,
      (∀ ω : Ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
          (supNormSupportPosDefBall Ω₀ E (C₁ / d)) (Ωhat ω)) →
      ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} = 1 ∧
      1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
        ℙ.real {ω | ∀ l : ι,
          Matrix.entryMaxNorm (Ωhat ω l - Ω₀ l) ≤
            2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta ∧
          (∀ i j : V,
            2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l i j| →
              Ωhat ω l i j ≠ 0) ∧
          (∀ p ∈ E, (-(Ωhat ω l)⁻¹ + S l ω) p.1 p.2 +
            (lam / (Fintype.card ι : ℝ)) * pdwDualZ (fun k ↦ S k ω) (Ωhat ω) E lam l p.1 p.2 +
            mu * hetPenaltyGrad (Ωhat ω) l p.1 p.2 = 0) ∧
          (∀ p ∈ Eᶜ, (-(Ωhat ω l)⁻¹ + S l ω) p.1 p.2 +
            (lam / (Fintype.card ι : ℝ)) * pdwDualZ (fun k ↦ S k ω) (Ωhat ω) E lam l p.1 p.2 =
              0 ∧ |pdwDualZ (fun k ↦ S k ω) (Ωhat ω) E lam l p.1 p.2| < 1) ∧
          (∀ p ∈ E, |hetPenaltyGrad (Ωhat ω) l p.1 p.2| ≤ 1)} := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  obtain ⟨hdelta_pos, hdelta_le, hδ_le⟩ := delta_pos_and_le_threshold hpd hsupp
    ((hasTailCondition_iff _ _ _ _ _ _).mp htail).1 hα_pos hmono hδ_pos hbdd_n hn
  have hmu_sc := hmu_lt.trans (mglassoMuBound_lt_localStrictConvexConst α lam hsupp heig hsig)
  refine ⟨fun ω ↦ existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall
      (fun l ↦ S l ω) hsupp heig hsig hlam_pos.le hmu_pos.le hmu_sc, fun Ωhat hΩhat ↦ ?_⟩
  simpa only [isMglassoRecovery_iff] using prob_mglasso_of_det htail hS_meas hcont hmono hδ_pos
    hδ_bdd hδ_le Ωhat hΩhat fun ω hW l ↦ by
      obtain ⟨_, hpdw⟩ := mglasso_pdw_deterministic (fun k ↦ hS_sym k ω) hsupp heig hIrrep hsig
        hdelta_pos hdelta_le hlam_pos hmu_pos hmu_lt hpen_eq hW hquad
      obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := hpdw (Ωhat ω) (hΩhat ω).1 (hΩhat ω).2
      exact ⟨h6 l, h7 l, h1 l, fun p hp ↦ ⟨h2 l p hp, h5 l p hp⟩, h3 l⟩

/-- **Theorem 2** (repaired `r_max^(1/4)` criterion `(77)`). -/
theorem theorem_2_repaired_rpow {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma lam mu : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hrep :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp (arePosDef_of_hasEigenvalueBounds heig)
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      m₁ + (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤
        (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2) :
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
    MglassoProbRecovery ℙ S Ω₀ E gamma lam mu (fun l ↦
      2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta) := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  obtain ⟨hdelta_pos, hdelta_le, hδ_le⟩ := delta_pos_and_le_threshold hpd hsupp
    ((hasTailCondition_iff _ _ _ _ _ _).mp htail).1 hα_pos hmono hδ_pos hbdd_n hn
  have hmu_sc := hmu_lt.trans (mglassoMuBound_lt_localStrictConvexConst α lam hsupp heig hsig)
  refine ⟨fun ω ↦ existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall
      (fun l ↦ S l ω) hsupp heig hsig hlam_pos.le hmu_pos.le hmu_sc, fun Ωhat hΩhat ↦ ?_⟩
  exact prob_mglasso_of_det htail hS_meas hcont hmono hδ_pos hδ_bdd hδ_le Ωhat hΩhat
    fun ω hW l ↦ by
      obtain ⟨_, hpdw⟩ := mglasso_pdw_deterministic_repaired_rpow (fun k ↦ hS_sym k ω) hsupp heig
        hIrrep hsig hdelta_pos hdelta_le hlam_pos hmu_pos hmu_lt hpen_eq hW hrep
      obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := hpdw (Ωhat ω) (hΩhat ω).1 (hΩhat ω).2
      exact ⟨h6 l, h7 l, h1 l, fun p hp ↦ ⟨h2 l p hp, h5 l p hp⟩, h3 l⟩

/-- Pure algebraic deduction of the repaired `r^(1/4)` criterion `(77)` from Assumption 6.2. -/
theorem repaired_rpow_of_boundedHeterogeneity {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} (hE : E.Nonempty)
    {α delta c : ℝ} (hα : 0 < α) (hdelta : 0 < delta)
    (hhet : HasBoundedHeterogeneity Ω₀ E delta c)
    (hc : c ^ 4 ≤ (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) / 8)
    (hr_small : 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) * delta ≤ 1 / 256) :
    let κsup := Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E
    let r_max := 2 * κsup * (1 + 8 / α) * delta
    let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
    m₁ + (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤
      (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2 := by
  intro κsup r_max m₁
  obtain ⟨hc_pos, _, hhet_le⟩ := (hasBoundedHeterogeneity_iff Ω₀ E delta c).mp hhet
  have h18 : 0 < 1 + 8 / α := by positivity
  have hr_pos : 0 < r_max :=
    (by positivity : 0 < 16 * c ^ 4 * delta).trans_le (by dsimp only [r_max, κsup]; nlinarith)
  set u : ℝ := r_max ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr_pos _
  have hu4 : u ^ 4 = r_max := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have hu3 : u ^ 3 = r_max ^ ((3 : ℝ) / 4) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have hu_le : u ≤ 1 / 4 :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) (by rw [hu4]; linarith)
  have h2c_le : 2 * c * delta ^ ((1 : ℝ) / 4) ≤ u := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hu_pos.le ?_
    have hpow4 : (2 * c * delta ^ ((1 : ℝ) / 4)) ^ 4 = 16 * c ^ 4 * delta := by
      rw [mul_pow, mul_pow, show (delta ^ ((1 : ℝ) / 4)) ^ 4 = delta by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdelta.le]; norm_num]; ring
    rw [hpow4, hu4]; dsimp only [r_max, κsup]; nlinarith
  have hm₁_le : m₁ ≤ (-1 + Real.sqrt (1 + u)) / 2 :=
    (Finset.sup'_le _ _ fun l _ ↦ Finset.sup'_le _ _ fun p hp ↦ (hhet_le l p hp).2).trans
      (by have := Real.sqrt_le_sqrt (by linarith : 1 + 2 * c * delta ^ ((1 : ℝ) / 4) ≤ 1 + u)
          linarith)
  have hs1 : Real.sqrt (1 + 2 * u) < 5 / 4 :=
    (Real.sqrt_le_sqrt (by linarith : 1 + 2 * u ≤ 3 / 2)).trans_lt
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  have hs2 : Real.sqrt (1 + u) < 9 / 8 :=
    (Real.sqrt_le_sqrt (by linarith : 1 + u ≤ 5 / 4)).trans_lt
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  have hsum_pos : 0 < Real.sqrt (1 + 2 * u) + Real.sqrt (1 + u) := by positivity
  have hrat : (Real.sqrt (1 + 2 * u) - Real.sqrt (1 + u)) / 2 =
      u / (2 * (Real.sqrt (1 + 2 * u) + Real.sqrt (1 + u))) := by
    have hsq1 : (Real.sqrt (1 + 2 * u)) ^ 2 = 1 + 2 * u := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt (1 + u)) ^ 2 = 1 + u := Real.sq_sqrt (by positivity)
    have hdiff : (Real.sqrt (1 + 2 * u) - Real.sqrt (1 + u)) *
        (Real.sqrt (1 + 2 * u) + Real.sqrt (1 + u)) = u := by linarith
    field_simp [hsum_pos.ne']; linarith
  have hrhs_ge : (4 / 19 : ℝ) * u < (Real.sqrt (1 + 2 * u) - Real.sqrt (1 + u)) / 2 := by
    rw [hrat]
    have hrecip : (4 / 19 : ℝ) < (2 * (Real.sqrt (1 + 2 * u) + Real.sqrt (1 + u)))⁻¹ := by
      rw [show (4 / 19 : ℝ) = (19 / 4)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by positivity) (by linarith)
    simpa only [div_eq_mul_inv, mul_comm u] using mul_lt_mul_of_pos_left hrecip hu_pos
  have hlhs_le : (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤ (33 / 256 : ℝ) * u := by
    rw [← hu3, show (m₁ + 2) * u ^ 3 = ((m₁ + 2) * u ^ 2) * u by ring]
    have hm₁_nn : 0 ≤ m₁ := (div_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      ((Finset.le_sup' (fun p : V × V ↦ |Ω₀ (Classical.arbitrary ι) p.1 p.2 -
          meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) hE.choose_spec).trans
        (Finset.le_sup' (fun l : ι ↦ E.sup' hE fun p ↦
          |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|)
          (Finset.mem_univ (Classical.arbitrary ι))))
    have hcoeff : (m₁ + 2) * u ^ 2 ≤ 33 / 256 :=
      (mul_le_mul (by linarith : m₁ + 2 ≤ 33 / 16) (by nlinarith : u ^ 2 ≤ 1 / 16)
        (sq_nonneg u) (by norm_num)).trans (by norm_num)
    exact mul_le_mul_of_nonneg_right hcoeff hu_pos.le
  linarith [mul_lt_mul_of_pos_right (by norm_num : (33 / 256 : ℝ) < 4 / 19) hu_pos]

/-- **Theorem 2** under Assumption 6.2 (`HasBoundedHeterogeneity`), `c^4 ≤ κsup * (1 + 8/α) / 8`,
and `r_max ≤ 1 / 256`. -/
theorem theorem_2_of_boundedHeterogeneity {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma lam mu c : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hhet : HasBoundedHeterogeneity Ω₀ E
      (Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)) c)
    (hc : c ^ 4 ≤ (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) / 8)
    (hr_small : 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) * (Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)) ≤ 1 / 256) :
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
    MglassoProbRecovery ℙ S Ω₀ E gamma lam mu (fun l ↦
      2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta) := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  obtain ⟨hdelta_pos, _, _⟩ := delta_pos_and_le_threshold hpd hsupp
    ((hasTailCondition_iff _ _ _ _ _ _).mp htail).1 hα_pos hmono hδ_pos hbdd_n hn
  exact theorem_2_repaired_rpow htail hn hS_sym hS_meas hcont hmono hδ_pos hδ_bdd hbdd_n hsupp
    heig hIrrep hsig hlam_pos hmu_pos hmu_lt hpen_eq
    (repaired_rpow_of_boundedHeterogeneity hE hα_pos hdelta_pos hhet hc hr_small)

end Theorem2

end Papers.arxiv_2607_23577
