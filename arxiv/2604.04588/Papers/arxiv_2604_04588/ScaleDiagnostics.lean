module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Noisy Nonreciprocal
   Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions",
   arXiv:2604.04588 (v1), https://arxiv.org/abs/2604.04588. Original paper copyright (c) 2026
   Jean-Pierre Magnot, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_04588.Indicators

/-!
# Scale-Deformation Diagnostics and Brutal Reciprocal Projection Comparison

Formalizes the global and local scale-deformation diagnostics (`\Lambda` and `\Gamma`) and the
exact deterministic comparison between structured scale-deformed estimation and brutal reciprocal
projection for `arXiv:2604.04588v1` (`main_19_.tex`, Sections
4.6--4.8 and 5.6--5.7).

## Main declarations

* `Papers.«arxiv-2604.04588».scaleDeformationRatio_nonneg`,
  `Papers.«arxiv-2604.04588».scaleDeformationRatio_eq_norm_div`: nonnegativity and
  `\|\widehat s\|_2 / \|\widehat u\|_2` closed form for `\Lambda` (`\label{eq:Lambdacorr}`).
* `Papers.«arxiv-2604.04588».scaleImpactIndex_nonneg`,
  `Papers.«arxiv-2604.04588».isRankingCompatible_fittedMatrix_of_scaleImpactIndex_lt_one`:
  nonnegativity and ranking-compatibility sufficiency `\Gamma < 1` (`\label{eq:Gammacorr}`).
* `Papers.«arxiv-2604.04588».uHat_brutalProjection`,
  `Papers.«arxiv-2604.04588».sHat_brutalProjection`,
  `Papers.«arxiv-2604.04588».brutalResidualMatrix_eq_residualMatrix_add_scaleMatrix`: identity of
  latent ranking estimates `\widehat u(X^\sharp) = \widehat u(X)`, annihilation of scale variation,
  and residual decomposition `\widehat E^\sharp = \widehat E + \widehat S`
  (`\label{eq:ebrutalstructcorr}`).
* `Papers.«arxiv-2604.04588».IC2_brutalResidualMatrix`,
  `Papers.«arxiv-2604.04588».IR2_brutalResidualMatrix`,
  `Papers.«arxiv-2604.04588».sigmaSqBrutal`, `Papers.«arxiv-2604.04588».sigmaBrutal`,
  `Papers.«arxiv-2604.04588».rhoBrutal`, `Papers.«arxiv-2604.04588».sigmaSqBrutal_eq`,
  `Papers.«arxiv-2604.04588».sigmaSqHat_le_sigmaSqBrutal`,
  `Papers.«arxiv-2604.04588».sigmaSqHat_lt_sigmaSqBrutal`,
  `Papers.«arxiv-2604.04588».sigmaHat_lt_sigmaBrutal`,
  `Papers.«arxiv-2604.04588».rhoHat_lt_rhoBrutal_iff`,
  `Papers.«arxiv-2604.04588».rhoHat_lt_rhoBrutal_of_rhoHat_lt_one`: exact variance and
  opposite-pair correlation inflation under brutal reciprocal projection.

## Source correspondence

* `main_19_.tex` (`arXiv:2604.04588v1`), Sections 4.6--4.8 and
  5.6--5.7.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2604_04588

section DiagnosticsAndBrutal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the global scale-deformation ratio `\Lambda`. -/
theorem scaleDeformationRatio_nonneg (X : Matrix ι ι ℝ) :
    0 ≤ scaleDeformationRatio X := by
  rw [scaleDeformationRatio_def, frobeniusNorm_eq_sqrt, frobeniusNorm_eq_sqrt]
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Closed-form expression `\Lambda = \|\widehat s\|_2 / \|\widehat u\|_2` whenever
`\widehat u ≠ 0`. -/
theorem scaleDeformationRatio_eq_norm_div {X : Matrix ι ι ℝ} (hu : uHat X ≠ 0) :
    scaleDeformationRatio X = √(∑ i : ι, sHat X i ^ 2) / √(∑ i : ι, uHat X i ^ 2) := by
  have hex : ∃ i : ι, uHat X i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  have h2n : (0 : ℝ) < 2 * Fintype.card ι := mul_pos zero_lt_two hn
  have hS : frobeniusNorm (scaleMatrix (sHat X)) =
      √(2 * Fintype.card ι) * √(∑ i : ι, sHat X i ^ 2) := by
    rw [frobeniusNorm_eq_sqrt]
    have hnorm_sq : (∑ i : ι, ∑ j : ι, scaleMatrix (sHat X) i j ^ 2) =
        2 * (Fintype.card ι : ℝ) * ∑ i : ι, sHat X i ^ 2 := by
      simpa only [scaleMatrix_apply] using
        (frobeniusNorm_sq (scaleMatrix (sHat X))).symm.trans
          (frobeniusNorm_sq_scaleMatrix (sum_sHat_eq_zero X))
    rw [hnorm_sq, Real.sqrt_mul h2n.le]
  have hU : frobeniusNorm (rankMatrix (uHat X)) =
      √(2 * Fintype.card ι) * √(∑ i : ι, uHat X i ^ 2) := by
    rw [frobeniusNorm_eq_sqrt]
    have hnorm_sq : (∑ i : ι, ∑ j : ι, rankMatrix (uHat X) i j ^ 2) =
        2 * (Fintype.card ι : ℝ) * ∑ i : ι, uHat X i ^ 2 := by
      simpa only [rankMatrix_apply] using
        (frobeniusNorm_sq (rankMatrix (uHat X))).symm.trans
          (frobeniusNorm_sq_rankMatrix (sum_uHat_eq_zero X))
    rw [hnorm_sq, Real.sqrt_mul h2n.le]
  have hsqrt_ne : √(2 * (Fintype.card ι : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr h2n
  rw [scaleDeformationRatio_def, hS, hU, mul_div_mul_left _ _ hsqrt_ne]

/-- Nonnegativity of the scale-impact index `\Gamma`. -/
theorem scaleImpactIndex_nonneg (X : Matrix ι ι ℝ) : 0 ≤ scaleImpactIndex X := by
  rw [scaleImpactIndex_def]
  exact div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (rankingGap_nonneg _)

/-- Section 4.7 ranking-compatibility criterion: if `\mathrm{gap}(\widehat u) > 0` and
`\Gamma < 1`, then `\widehat M` is ranking-compatible with `\widehat u`. -/
theorem isRankingCompatible_fittedMatrix_of_scaleImpactIndex_lt_one {X : Matrix ι ι ℝ}
    (hgap : 0 < rankingGap (uHat X)) (hGamma : scaleImpactIndex X < 1) :
    IsRankingCompatible (fittedMatrix X) (uHat X) := by
  rw [scaleImpactIndex_def, div_lt_one hgap] at hGamma
  rw [fittedMatrix_def]
  exact isRankingCompatible_scaleDeformedMatrix hGamma

omit [DecidableEq ι] in
/-- Section 5.6 Proposition: the latent ranking estimator from brutal reciprocal projection
`X^\sharp = K` coincides identically with `\widehat u(X)`. -/
theorem uHat_brutalProjection (X : Matrix ι ι ℝ) :
    uHat (brutalProjection X) = uHat X := by
  ext i
  simp only [uHat_apply, brutalProjection_apply, antisymmPart_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Brutal reciprocal projection annihilates all scale variation (`\widehat s(X^\sharp) = 0`). -/
theorem sHat_brutalProjection (X : Matrix ι ι ℝ) :
    sHat (brutalProjection X) = 0 := by
  ext i
  have hsymm : symmPart (brutalProjection X) = 0 := by
    ext a b
    simp [symmPart_apply, brutalProjection_apply]
    ring
  have hrow : ∀ a : ι, symmRowSum (symmPart (brutalProjection X)) a = 0 := by
    intro a
    simp [symmRowSum_def, hsymm]
  have hmean : symmRowSumMean (symmPart (brutalProjection X)) = 0 := by
    simp [symmRowSumMean_def, hrow]
  simp [sHat_apply, hrow i, hmean]

/-- Equation `\label{eq:ebrutalstructcorr}`: `\widehat E^\sharp = \widehat E + \widehat S`. -/
theorem brutalResidualMatrix_eq_residualMatrix_add_scaleMatrix (X : Matrix ι ι ℝ) :
    brutalResidualMatrix X = residualMatrix X + scaleMatrix (sHat X) := by
  ext i j
  simp [brutalResidualMatrix_apply, residualMatrix_apply, scaleMatrix_apply]
  ring

private lemma symmRowSum_scaleMatrix {s : ι → ℝ} (hs : ∑ i : ι, s i = 0) (i : ι) :
    symmRowSum (scaleMatrix s) i = ((Fintype.card ι : ℝ) - 2) * s i := by
  rw [symmRowSum_def]
  have hsplit : ∀ j : ι,
      (if j ≠ i then scaleMatrix s i j else 0) =
        (s i + s j) - (if j = i then s i + s j else 0) := by
    intro j
    by_cases hij : j = i <;> simp [scaleMatrix_apply, hij]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hs, add_zero]
  rw [Finset.sum_ite_eq' Finset.univ i (fun j ↦ s i + s j)]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

private lemma sum_offDiag_symmPart_brutal (hcard : 2 < Fintype.card ι) (X : Matrix ι ι ℝ) :
    let E := residualMatrix X
    let S := scaleMatrix (sHat X)
    (∑ i : ι, ∑ j : ι, if i ≠ j then (symmPart E i j + S i j) ^ 2 else 0) =
      (∑ i : ι, ∑ j : ι, if i ≠ j then symmPart E i j ^ 2 else 0) +
        2 * ((Fintype.card ι : ℝ) - 2) * ∑ i : ι, sHat X i ^ 2 := by
  intro E S
  have hs0 : ∑ i : ι, sHat X i = 0 := sum_sHat_eq_zero X
  have hH_symm : (symmPart E).IsSymm := isSymm_symmPart E
  have hrow_E : ∀ i : ι, symmRowSum (symmPart E) i = symmRowSumMean (symmPart X) :=
    symmRowSum_symmPart_residualMatrix hcard X
  have hcross : ∑ i : ι, ∑ j : ι, (if i ≠ j then symmPart E i j * S i j else 0) = 0 := by
    have hsplit : ∀ i j : ι,
        (if i ≠ j then symmPart E i j * S i j else 0) =
          (if j ≠ i then symmPart E i j else 0) * sHat X i +
            (if i ≠ j then symmPart E i j else 0) * sHat X j := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp [S, scaleMatrix_apply, hij, ne_comm]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have p1 : ∑ i : ι, ∑ j : ι, (if j ≠ i then symmPart E i j else 0) * sHat X i = 0 := by
      have h1 : ∀ i : ι,
          ∑ j : ι, (if j ≠ i then symmPart E i j else 0) * sHat X i =
            symmRowSumMean (symmPart X) * sHat X i := by
        intro i
        rw [← Finset.sum_mul, ← symmRowSum_def, hrow_E i]
      simp_rw [h1, ← Finset.mul_sum, hs0, mul_zero]
    have p2 : ∑ i : ι, ∑ j : ι, (if i ≠ j then symmPart E i j else 0) * sHat X j = 0 := by
      rw [Finset.sum_comm]
      have h2 : ∀ j : ι,
          ∑ i : ι, (if i ≠ j then symmPart E i j else 0) * sHat X j =
            symmRowSumMean (symmPart X) * sHat X j := by
        intro j
        have hsym : ∑ i : ι, (if i ≠ j then symmPart E i j else 0) = symmRowSum (symmPart E) j := by
          rw [symmRowSum_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij_symm : symmPart E i j = symmPart E j i := hH_symm.apply j i
          by_cases hij : i = j
          · simp [hij]
          · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, hij_symm]
        rw [← Finset.sum_mul, hsym, hrow_E j]
      simp_rw [h2, ← Finset.mul_sum, hs0, mul_zero]
    rw [p1, p2, add_zero]
  have hterm : ∀ i j : ι,
      (if i ≠ j then (symmPart E i j + S i j) ^ 2 else 0) =
        (if i ≠ j then symmPart E i j ^ 2 else 0) +
          2 * (if i ≠ j then symmPart E i j * S i j else 0) +
          (if i ≠ j then S i j ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  exact congrArg ((∑ i : ι, ∑ j : ι, if i ≠ j then symmPart E i j ^ 2 else 0) + ·)
    (sum_offDiag_scaleMatrix_sq (sum_sHat_eq_zero X))

/-- Deterministic triangular-defect inflation under brutal reciprocal projection (`2 < n`):
`IC_2(\widehat E^\sharp) = IC_2(\widehat E) + \frac{4}{n} \|\widehat s\|_2^2`. -/
theorem IC2_brutalResidualMatrix (hcard : 2 < Fintype.card ι) (X : Matrix ι ι ℝ) :
    IC2 (brutalResidualMatrix X) =
      IC2 (residualMatrix X) + (4 / (Fintype.card ι : ℝ)) * ∑ i : ι, sHat X i ^ 2 := by
  set E := residualMatrix X
  set S := scaleMatrix (sHat X)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : n - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hn2 : n - 2 ≠ 0 := by
    have h2 : (2 : ℝ) < n := Nat.ofNat_lt_cast.mpr hcard
    linarith
  have hbrut : brutalResidualMatrix X = E + S :=
    brutalResidualMatrix_eq_residualMatrix_add_scaleMatrix X
  have hK : antisymmPart (E + S) = antisymmPart E := by
    ext i j
    simp [antisymmPart_apply, S, scaleMatrix_apply]
    ring
  have hH : symmPart (E + S) = symmPart E + S := by
    ext i j
    simp [symmPart_apply, S, scaleMatrix_apply]
    ring
  have hs0 : ∑ i : ι, sHat X i = 0 := sum_sHat_eq_zero X
  have hH_symm : (symmPart E).IsSymm := isSymm_symmPart E
  have hHS_symm : (symmPart E + S).IsSymm := hH_symm.add (isSymm_scaleMatrix (sHat X))
  have hrow_E : ∀ i : ι, symmRowSum (symmPart E) i = symmRowSumMean (symmPart X) :=
    symmRowSum_symmPart_residualMatrix hcard X
  have hrow_S : ∀ i : ι, symmRowSum S i = (n - 2) * sHat X i :=
    symmRowSum_scaleMatrix hs0
  have hrow_HS : ∀ i : ι,
      symmRowSum (symmPart E + S) i = symmRowSum (symmPart E) i + symmRowSum S i := by
    intro i
    simp only [symmRowSum_def, Matrix.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hrow_sq : ∑ i : ι, symmRowSum (symmPart E + S) i ^ 2 =
      (∑ i : ι, symmRowSum (symmPart E) i ^ 2) + (n - 2) ^ 2 * ∑ i : ι, sHat X i ^ 2 := by
    have hterm : ∀ i : ι,
        symmRowSum (symmPart E + S) i ^ 2 =
          symmRowSum (symmPart E) i ^ 2 +
            2 * symmRowSumMean (symmPart X) * (n - 2) * sHat X i +
            (n - 2) ^ 2 * sHat X i ^ 2 := by
      intro i
      rw [hrow_HS i, hrow_E i, hrow_S i]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hs0, mul_zero, add_zero]
  rw [hbrut, IC2_eq_add_antisymmPart_symmPart (E + S), IC2_eq_add_antisymmPart_symmPart E, hK, hH,
    add_assoc]
  refine congrArg (IC2 (antisymmPart E) + ·) ?_
  have hsum_brut : (∑ i : ι, ∑ j : ι, if i ≠ j then (symmPart E + S) i j ^ 2 else 0) =
      (∑ i : ι, ∑ j : ι, if i ≠ j then symmPart E i j ^ 2 else 0) +
        2 * (n - 2) * ∑ i : ι, sHat X i ^ 2 := by
    simpa only [Matrix.add_apply] using sum_offDiag_symmPart_brutal hcard X
  rw [IC2_symmPart_eq hHS_symm, IC2_symmPart_eq hH_symm, hsum_brut, hrow_sq]
  change ((3 * n - 4) *
      ((∑ i : ι, ∑ j : ι, if i ≠ j then symmPart E i j ^ 2 else 0) +
        2 * (n - 2) * ∑ i : ι, sHat X i ^ 2) -
      2 * ((∑ i : ι, symmRowSum (symmPart E) i ^ 2) + (n - 2) ^ 2 * ∑ i : ι, sHat X i ^ 2)) /
      (n * (n - 1) * (n - 2)) =
    ((3 * n - 4) * (∑ i : ι, ∑ j : ι, if i ≠ j then symmPart E i j ^ 2 else 0) -
      2 * ∑ i : ι, symmRowSum (symmPart E) i ^ 2) / (n * (n - 1) * (n - 2)) +
      (4 / n) * ∑ i : ι, sHat X i ^ 2
  field_simp [hn, hn1, hn2]
  ring

/-- Deterministic reciprocity-defect inflation under brutal reciprocal projection
(`2 < Fintype.card ι`):
`IR_2(\widehat E^\sharp) = IR_2(\widehat E) + \frac{8(n - 2)}{n(n - 1)} \|\widehat s\|_2^2`. -/
theorem IR2_brutalResidualMatrix (hcard : 2 < Fintype.card ι) (X : Matrix ι ι ℝ) :
    IR2 (brutalResidualMatrix X) =
      IR2 (residualMatrix X) +
        (8 * ((Fintype.card ι : ℝ) - 2) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) * ∑ i : ι, sHat X i ^ 2 := by
  set E := residualMatrix X
  set S := scaleMatrix (sHat X)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : n - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hbrut : brutalResidualMatrix X = E + S :=
    brutalResidualMatrix_eq_residualMatrix_add_scaleMatrix X
  have hH : symmPart (E + S) = symmPart E + S := by
    ext i j
    simp [symmPart_apply, S, scaleMatrix_apply]
    ring
  rw [hbrut, IR2_eq_four_mul_symmPart (E + S), IR2_eq_four_mul_symmPart E, hH]
  have hsum : (∑ i : ι, ∑ j : ι, if i ≠ j then (symmPart E + S) i j ^ 2 else 0) =
      (∑ i : ι, ∑ j : ι, if i ≠ j then symmPart E i j ^ 2 else 0) +
        2 * (n - 2) * ∑ i : ι, sHat X i ^ 2 := by
    simpa only [Matrix.add_apply] using sum_offDiag_symmPart_brutal hcard X
  rw [hsum]
  change (4 * ((∑ i : ι, ∑ j : ι, if i ≠ j then symmPart E i j ^ 2 else 0) +
      2 * (n - 2) * ∑ i : ι, sHat X i ^ 2)) / (n * (n - 1)) =
    (4 * ∑ i : ι, ∑ j : ι, if i ≠ j then symmPart E i j ^ 2 else 0) / (n * (n - 1)) +
      (8 * (n - 2) / (n * (n - 1))) * ∑ i : ι, sHat X i ^ 2
  field_simp [hn, hn1]
  ring

/-- Apparent residual variance `\widehat\sigma_\sharp^2 = \frac{1}{3} IC_2(\widehat E^\sharp)`
under brutal reciprocal projection. -/
def sigmaSqBrutal (X : Matrix ι ι ℝ) : ℝ :=
  IC2 (brutalResidualMatrix X) / 3

/-- Definitional unfolding of `sigmaSqBrutal`. -/
theorem sigmaSqBrutal_def (X : Matrix ι ι ℝ) :
    sigmaSqBrutal X = IC2 (brutalResidualMatrix X) / 3 :=
  rfl

/-- Apparent residual standard deviation
`\widehat\sigma_\sharp = \sqrt{IC_2(\widehat E^\sharp) / 3}` under brutal reciprocal projection. -/
def sigmaBrutal (X : Matrix ι ι ℝ) : ℝ :=
  √(sigmaSqBrutal X)

/-- Definitional unfolding of `sigmaBrutal`. -/
theorem sigmaBrutal_def (X : Matrix ι ι ℝ) :
    sigmaBrutal X = √(sigmaSqBrutal X) :=
  rfl

/-- Apparent opposite-pair correlation `\widehat\rho_\sharp = \frac{3}{2}
\frac{IR_2(\widehat E^\sharp)}{IC_2(\widehat E^\sharp)} - 1` under brutal reciprocal projection. -/
def rhoBrutal (X : Matrix ι ι ℝ) : ℝ :=
  (3 / 2 : ℝ) * (IR2 (brutalResidualMatrix X) / IC2 (brutalResidualMatrix X)) - 1

/-- Definitional unfolding of `rhoBrutal`. -/
theorem rhoBrutal_def (X : Matrix ι ι ℝ) :
    rhoBrutal X =
      (3 / 2 : ℝ) * (IR2 (brutalResidualMatrix X) / IC2 (brutalResidualMatrix X)) - 1 :=
  rfl

/-- Exact variance inflation law under brutal reciprocal projection (`2 < Fintype.card ι`):
`\widehat\sigma_\sharp^2 = \widehat\sigma^2 + \frac{4}{3n} \|\widehat s\|_2^2`. -/
theorem sigmaSqBrutal_eq (hcard : 2 < Fintype.card ι) (X : Matrix ι ι ℝ) :
    sigmaSqBrutal X =
      sigmaSqHat X + (4 / (3 * (Fintype.card ι : ℝ))) * ∑ i : ι, sHat X i ^ 2 := by
  rw [sigmaSqBrutal_def, sigmaSqHat_def, IC2_brutalResidualMatrix hcard X]
  ring

/-- Non-strict noise inflation under brutal reciprocal projection (`2 < Fintype.card ι`). -/
theorem sigmaSqHat_le_sigmaSqBrutal (hcard : 2 < Fintype.card ι) (X : Matrix ι ι ℝ) :
    sigmaSqHat X ≤ sigmaSqBrutal X := by
  rw [sigmaSqBrutal_eq hcard X]
  have hnonneg : 0 ≤ (4 / (3 * (Fintype.card ι : ℝ))) * ∑ i : ι, sHat X i ^ 2 :=
    mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Strict noise-variance inflation `\widehat\sigma^2 < \widehat\sigma_\sharp^2` whenever
`\widehat s ≠ 0` and `2 < Fintype.card ι`. -/
theorem sigmaSqHat_lt_sigmaSqBrutal (hcard : 2 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hs : sHat X ≠ 0) :
    sigmaSqHat X < sigmaSqBrutal X := by
  have hex : ∃ i : ι, sHat X i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have hpos_sum : 0 < ∑ i : ι, sHat X i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  rw [sigmaSqBrutal_eq hcard X]
  have hpos : 0 < (4 / (3 * (Fintype.card ι : ℝ))) * ∑ i : ι, sHat X i ^ 2 :=
    mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) hn)) hpos_sum
  linarith

/-- Strict noise-standard-deviation inflation `\widehat\sigma < \widehat\sigma_\sharp` whenever
`\widehat s ≠ 0` and `2 < Fintype.card ι`. -/
theorem sigmaHat_lt_sigmaBrutal (hcard : 2 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hs : sHat X ≠ 0) :
    sigmaHat X < sigmaBrutal X := by
  rw [sigmaHat_def, sigmaBrutal_def]
  exact Real.sqrt_lt_sqrt (sigmaSqHat_nonneg X) (sigmaSqHat_lt_sigmaSqBrutal hcard hs)

/-- Exact characterization of strict spurious correlation inflation
`\widehat\rho < \widehat\rho_\sharp` whenever `\widehat s ≠ 0` and `2 < Fintype.card ι`:
it holds if and only if `\widehat\rho < \frac{2n - 5}{n - 1}`. -/
theorem rhoHat_lt_rhoBrutal_iff (hcard : 2 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hs : sHat X ≠ 0) :
    rhoHat X < rhoBrutal X ↔
      rhoHat X < (2 * (Fintype.card ι : ℝ) - 5) / ((Fintype.card ι : ℝ) - 1) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set A : ℝ := IR2 (residualMatrix X)
  set B : ℝ := IC2 (residualMatrix X)
  set S2 : ℝ := ∑ i : ι, sHat X i ^ 2
  have hex : ∃ i : ι, sHat X i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hn2_pos : (0 : ℝ) < n - 2 := by
    have h2 : (2 : ℝ) < n := Nat.ofNat_lt_cast.mpr hcard
    linarith
  have hS2_pos : 0 < S2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hA_nonneg : 0 ≤ A := IR2_nonneg _
  have hB_nonneg : 0 ≤ B := IC2_nonneg _
  have hB_brut_pos : 0 < B + (4 / n) * S2 :=
    add_pos_of_nonneg_of_pos hB_nonneg (mul_pos (div_pos (by norm_num) hn_pos) hS2_pos)
  rw [rhoBrutal_def, IC2_brutalResidualMatrix hcard X, IR2_brutalResidualMatrix hcard X]
  change rhoHat X <
      (3 / 2 : ℝ) * ((A + (8 * (n - 2) / (n * (n - 1))) * S2) / (B + (4 / n) * S2)) - 1 ↔
    rhoHat X < (2 * n - 5) / (n - 1)
  by_cases hB0 : B = 0
  · have hA0 : A = 0 := IR2_eq_zero_of_IC2_eq_zero hcard hB0
    have hrho_eq : rhoHat X = -1 := by
      simp [rhoHat_def, A, B, hA0, hB0]
    have hbrut_eq :
        (3 / 2 : ℝ) * ((A + (8 * (n - 2) / (n * (n - 1))) * S2) / (B + (4 / n) * S2)) - 1 =
          (2 * n - 5) / (n - 1) := by
      rw [hA0, hB0, zero_add, zero_add]
      field_simp [hn_pos.ne', hn1_pos.ne', hS2_pos.ne']
      ring
    rw [hrho_eq, hbrut_eq]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
    have hdiff_brut :
        ((3 / 2 : ℝ) * ((A + (8 * (n - 2) / (n * (n - 1))) * S2) / (B + (4 / n) * S2)) - 1) -
          rhoHat X =
          (4 * S2 / (n * (B + (4 / n) * S2))) * ((2 * n - 5) / (n - 1) - rhoHat X) := by
      simp only [rhoHat_def]
      change ((3 / 2 : ℝ) * ((A + (8 * (n - 2) / (n * (n - 1))) * S2) / (B + (4 / n) * S2)) - 1) -
          ((3 / 2 : ℝ) * (A / B) - 1) =
        (4 * S2 / (n * (B + (4 / n) * S2))) * ((2 * n - 5) / (n - 1) - ((3 / 2 : ℝ) * (A / B) - 1))
      field_simp [hn_pos.ne', hn1_pos.ne', hB_pos.ne', hB_brut_pos.ne']
      ring
    have hcoeff_pos : 0 < 4 * S2 / (n * (B + (4 / n) * S2)) :=
      div_pos (mul_pos (by norm_num) hS2_pos) (mul_pos hn_pos hB_brut_pos)
    rw [← sub_pos, hdiff_brut, mul_pos_iff_of_pos_left hcoeff_pos, sub_pos]

/-- When `3 < Fintype.card ι`, `\widehat s ≠ 0`, and `\widehat\rho < 1` (for instance whenever
`\bar r(H(X)) = 0` and `(1 - \widehat\rho)\widehat\sigma^2 > 0`), brutal reciprocal projection
strictly inflates the estimated opposite-pair correlation (`\widehat\rho < \widehat\rho_\sharp`). -/
theorem rhoHat_lt_rhoBrutal_of_rhoHat_lt_one (hcard : 3 < Fintype.card ι) {X : Matrix ι ι ℝ}
    (hs : sHat X ≠ 0) (hrho : rhoHat X < 1) :
    rhoHat X < rhoBrutal X := by
  have hcard2 : 2 < Fintype.card ι := by omega
  rw [rhoHat_lt_rhoBrutal_iff hcard2 hs]
  have hn4 : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hn1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hle : (1 : ℝ) ≤ (2 * (Fintype.card ι : ℝ) - 5) / ((Fintype.card ι : ℝ) - 1) := by
    rw [le_div_iff₀ hn1]
    linarith
  exact lt_of_lt_of_le hrho hle

end DiagnosticsAndBrutal

end Papers.arxiv_2604_04588
