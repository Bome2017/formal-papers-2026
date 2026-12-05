module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "A Unified Matrix-Spectral
   Framework for Stability and Interpretability in Deep Learning", arXiv:2602.01136 (v1),
   https://arxiv.org/abs/2602.01136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.SpectralEntropy
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2602_01136.FeedforwardJacobian
public import Papers.arxiv_2602_01136.SpectralSensitivity
public import Papers.arxiv_2602_01136.StabilityProfile

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Attribution Anisotropy, Condition Numbers, and Spectral Entropy Trade-off

This module formalizes the singular-value median, the attribution condition number
`\kappa_{\mathrm{attr}}(x)`, the mean attribution ratio, the entropy–anisotropy majorization
trade-off, and concrete intended-domain witnesses for feedforward networks and NTK amplification,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_01136.medianFin` — permutation-invariant median of a finite real tuple via
  decreasing rearrangement.
* `Papers.arxiv_2602_01136.matrixAttrCondNumber` and `Papers.arxiv_2602_01136.attrCondNumber` —
  attribution condition number `\kappa_{\mathrm{attr}}(M) = \sigma_0(M) / \mathrm{median}`
  for matrices and MLP input Jacobians.
* `Papers.arxiv_2602_01136.meanAttrRatio` and
  `Papers.arxiv_2602_01136.prop_entropy_anisotropy_tradeoff` — majorization monotonicity for
  nuclear spectral entropy, top singular value, mean attribution ratio, and median-guarded
  attribution condition number.
* `Papers.arxiv_2602_01136.tanhWitness_spectral_sensitivity_witness` and
  `Papers.arxiv_2602_01136.fin2_entropy_anisotropy_and_ntk_witness` — concrete intended-domain
  witnesses on `tanhWitnessSpec` and `Fin 2` diagonal spectra.

## Source correspondence

Corresponds to Section 5.4 (`\label{subsec:attr-anisotropy}`, Attribution condition number,
Proposition (Entropy-anisotropy trade-off)) and Appendix Section A.5 (Proof of Entropy-Anisotropy
Relation) of `preprint.tex` (`arXiv:2602.01136v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace BigOperators

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### 1. Attribution condition number and entropy–anisotropy trade-off -/

/-- Median of a finite tuple `s : Fin r → ℝ` defined via its decreasing rearrangement
`d := TauCeti.decSort s`: `0` at `r = 0`, `d k` at `r = 2k + 1`, and `(d k + d (k + 1)) / 2` at
`r = 2k + 2`. -/
noncomputable def medianFin {r : ℕ} (s : Fin r → ℝ) : ℝ :=
  let d := TauCeti.decSort s
  if hr0 : r = 0 then 0
  else if hr : r % 2 = 1 then d ⟨r / 2, by omega⟩
  else (d ⟨r / 2 - 1, by omega⟩ + d ⟨r / 2, by omega⟩) / 2

/-- Definitional equation for `medianFin`. -/
theorem medianFin_def {r : ℕ} (s : Fin r → ℝ) :
    medianFin s =
      let d := TauCeti.decSort s
      if hr0 : r = 0 then 0
      else if hr : r % 2 = 1 then d ⟨r / 2, by omega⟩
      else (d ⟨r / 2 - 1, by omega⟩ + d ⟨r / 2, by omega⟩) / 2 := rfl

/-- At `r = 0`, `medianFin` vanishes. -/
@[simp] theorem medianFin_zero (s : Fin 0 → ℝ) : medianFin s = 0 := by simp [medianFin_def]

/-- Odd-length formula for `medianFin`. -/
theorem medianFin_odd (k : ℕ) (s : Fin (2 * k + 1) → ℝ) :
    medianFin s = TauCeti.decSort s ⟨k, by omega⟩ := by
  have h1 : ¬ 2 * k + 1 = 0 := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  rw [medianFin_def]; simp only [h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Even-length (`2k + 2`) formula for `medianFin`. -/
theorem medianFin_even (k : ℕ) (s : Fin (2 * k + 2) → ℝ) :
    medianFin s =
      (TauCeti.decSort s ⟨k, by omega⟩ + TauCeti.decSort s ⟨k + 1, by omega⟩) / 2 := by
  have h1 : ¬ 2 * k + 2 = 0 := by omega
  have h2 : ¬ (2 * k + 2) % 2 = 1 := by omega
  rw [medianFin_def]; simp only [h1, h2, ↓reduceDIte]
  congr 2 <;> [congr 1; congr 1] <;> exact Fin.ext (by dsimp; omega)

/-- `medianFin` is permutation-invariant. -/
@[simp] theorem medianFin_comp_perm {r : ℕ} (s : Fin r → ℝ) (σ : Equiv.Perm (Fin r)) :
    medianFin (s ∘ σ) = medianFin s := by
  simp only [medianFin_def, TauCeti.decSort_comp_perm]

/-- On antitone tuples, `medianFin` reads middle entries directly without sorting. -/
theorem medianFin_antitone_eq {r : ℕ} {s : Fin r → ℝ} (hs : Antitone s) :
    medianFin s = if hr0 : r = 0 then 0 else if hr : r % 2 = 1 then s ⟨r / 2, by omega⟩
      else (s ⟨r / 2 - 1, by omega⟩ + s ⟨r / 2, by omega⟩) / 2 := by
  simp only [medianFin_def, TauCeti.decSort_eq_self_of_antitone hs]

/-- If all coordinates of `s` are nonnegative, then `0 ≤ medianFin s`. -/
theorem medianFin_nonneg {r : ℕ} {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i) : 0 ≤ medianFin s := by
  have hd : ∀ j : Fin r, 0 ≤ TauCeti.decSort s j := fun j ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact hs _
  rw [medianFin_def]; split_ifs
  exacts [le_rfl, hd _, div_nonneg (add_nonneg (hd _) (hd _)) (by norm_num)]

/-- For `0 < r`, `medianFin s ≤ TauCeti.decSort s ⟨0, hr⟩`. -/
theorem medianFin_le_max {r : ℕ} {s : Fin r → ℝ} (hr : 0 < r) :
    medianFin s ≤ TauCeti.decSort s ⟨0, hr⟩ := by
  have h0 (j : Fin r) : TauCeti.decSort s j ≤ TauCeti.decSort s ⟨0, hr⟩ :=
    TauCeti.decSort_antitone s (Fin.le_def.mpr (Nat.zero_le _))
  rw [medianFin_def]; split_ifs
  · omega
  · exact h0 _
  · linarith [h0 ⟨r / 2 - 1, by omega⟩, h0 ⟨r / 2, by omega⟩]

/-- Nonnegative scaling of `medianFin`: `medianFin (c • s) = c * medianFin s` for `0 ≤ c`. -/
theorem medianFin_smul_pos {r : ℕ} {c : ℝ} (hc : 0 ≤ c) (s : Fin r → ℝ) :
    medianFin (c • s) = c * medianFin s := by
  have hmul : TauCeti.decSort (c • s) = fun i ↦ c * TauCeti.decSort s i :=
    TauCeti.decSort_const_mul hc s
  rw [medianFin_def, medianFin_def]; simp only [hmul]; split_ifs <;> ring

/-- Attribution condition number of a matrix `M : Matrix m n ℝ`:
`\kappa_{\mathrm{attr}}(M) := \sigma_0(M) / \mathrm{median}\{\sigma_k(M)\}` (with `0` when
`min |m| |n| = 0`). -/
noncomputable def matrixAttrCondNumber {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ℝ :=
  (if h : 0 < min (Fintype.card m) (Fintype.card n) then M.singularValuesFin ⟨0, h⟩ else 0) /
    medianFin M.singularValuesFin

/-- Definitional equation for `matrixAttrCondNumber`. -/
theorem matrixAttrCondNumber_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixAttrCondNumber M =
      (if h : 0 < min (Fintype.card m) (Fintype.card n) then
        M.singularValuesFin ⟨0, h⟩ else 0) / medianFin M.singularValuesFin := rfl

/-- Expression of `matrixAttrCondNumber M` using `M.singularValuesFin ⟨0, hmn⟩` when
`0 < min |m| |n|`. -/
theorem matrixAttrCondNumber_eq_singularValuesFin_zero_div {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (hmn : 0 < min (Fintype.card m) (Fintype.card n)) :
    matrixAttrCondNumber M = M.singularValuesFin ⟨0, hmn⟩ / medianFin M.singularValuesFin := by
  rw [matrixAttrCondNumber_def]; split_ifs; rfl

open scoped Matrix.Norms.L2Operator in
/-- Expression of `matrixAttrCondNumber M` using `‖M‖` when `[DecidableEq n]`. -/
theorem matrixAttrCondNumber_eq_l2_opNorm_div {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    matrixAttrCondNumber M = ‖M‖ / medianFin M.singularValuesFin := by
  by_cases hmn : 0 < min (Fintype.card m) (Fintype.card n)
  · rw [matrixAttrCondNumber_eq_singularValuesFin_zero_div M hmn,
      Matrix.singularValuesFin_zero_eq_l2_opNorm hmn M]
  · have h0 : min (Fintype.card m) (Fintype.card n) = 0 := Nat.eq_zero_of_not_pos hmn
    have hM : M = 0 := by
      ext a b; rcases Nat.min_eq_zero_iff.mp h0 with hm | hn
      · exact (Fintype.card_eq_zero_iff.mp hm).elim a
      · exact (Fintype.card_eq_zero_iff.mp hn).elim b
    rw [hM, matrixAttrCondNumber_def, norm_zero, zero_div]
    by_cases h : 0 < min (Fintype.card m) (Fintype.card n)
    · exact absurd h hmn
    · simp [h]

/-- Attribution condition number of an MLP at parameters `θ` and input `x`:
`\kappa_{\mathrm{attr}}(x) := \kappa_{\mathrm{attr}}(J_f(x))`. -/
noncomputable def attrCondNumber {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) : ℝ :=
  matrixAttrCondNumber (inputJacobian A θ x)

/-- Definitional equation for `attrCondNumber`. -/
theorem attrCondNumber_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    attrCondNumber A θ x = matrixAttrCondNumber (inputJacobian A θ x) := rfl

/-- Whenever `0 < medianFin M.singularValuesFin`, `1 ≤ matrixAttrCondNumber M`. -/
theorem matrixAttrCondNumber_ge_one_of_median_pos {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hpos : 0 < medianFin M.singularValuesFin) :
    1 ≤ matrixAttrCondNumber M := by
  have hmn : 0 < min (Fintype.card m) (Fintype.card n) := by
    by_contra hle
    have hm0 : medianFin M.singularValuesFin = 0 := by
      rw [medianFin_def]; split_ifs <;> first | rfl | omega
    linarith
  rw [matrixAttrCondNumber_eq_singularValuesFin_zero_div M hmn, one_le_div hpos]
  have hle := medianFin_le_max hmn (s := M.singularValuesFin)
  rwa [TauCeti.decSort_eq_self_of_antitone M.singularValuesFin_antitone] at hle

/-- If `0 < min |m| |n|` and all singular values equal `c > 0`,
then `matrixAttrCondNumber M = 1`. -/
theorem matrixAttrCondNumber_eq_one_of_const_sv {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hmn : 0 < min (Fintype.card m) (Fintype.card n)) {c : ℝ} (hc : 0 < c)
    (hconst : ∀ i, M.singularValuesFin i = c) :
    matrixAttrCondNumber M = 1 := by
  rw [matrixAttrCondNumber_eq_singularValuesFin_zero_div M hmn, hconst ⟨0, hmn⟩]
  have hmed : medianFin M.singularValuesFin = c := by
    rw [medianFin_antitone_eq M.singularValuesFin_antitone]
    simp only [hmn.ne', ↓reduceDIte]; split_ifs <;> simp [hconst]
  rw [hmed, div_self hc.ne']

/-- At maximal nuclear spectral entropy (`H_nuc(M) = log r`) for a nonzero matrix `M`,
`matrixAttrCondNumber M = 1`. -/
theorem matrixAttrCondNumber_eq_one_of_nuclearSpectralEntropy_eq_log {m n : Type*} [Fintype m]
    [Fintype n] {M : Matrix m n ℝ} (hM : M ≠ 0)
    (hH : M.nuclearSpectralEntropy =
      Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)) :
    matrixAttrCondNumber M = 1 := by
  obtain ⟨c, hc, hconst⟩ := (Matrix.nuclearSpectralEntropy_eq_log_min_card_iff hM).mp hH
  have hmn : 0 < min (Fintype.card m) (Fintype.card n) := by
    by_contra hle; apply hM; ext a b
    rcases Nat.min_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hle) with hm | hn
    · exact (Fintype.card_eq_zero_iff.mp hm).elim a
    · exact (Fintype.card_eq_zero_iff.mp hn).elim b
  exact matrixAttrCondNumber_eq_one_of_const_sv hmn hc hconst

/-- Mean attribution ratio `σ₀(M) / ((r : ℝ)⁻¹ * ∑ σ_i(M))` replacing the median by the mean
singular value. -/
noncomputable def meanAttrRatio {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  (if h : 0 < min (Fintype.card m) (Fintype.card n) then M.singularValuesFin ⟨0, h⟩ else 0) /
    (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ * ∑ i, M.singularValuesFin i)

/-- Definitional equation for `meanAttrRatio`. -/
theorem meanAttrRatio_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    meanAttrRatio M =
      (if h : 0 < min (Fintype.card m) (Fintype.card n) then
        M.singularValuesFin ⟨0, h⟩ else 0) /
        (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ * ∑ i, M.singularValuesFin i) :=
  rfl

/-- Singular-value majorization implies nuclear spectral weight majorization for equal-shape
matrices. -/
theorem singularValuesFin_majorizedBy_imp_nuclearSpectralWeights {m n : Type*} [Fintype m]
    [Fintype n] {M₁ M₂ : Matrix m n ℝ}
    (hmaj : TauCeti.MajorizedBy M₁.singularValuesFin M₂.singularValuesFin) :
    TauCeti.MajorizedBy M₁.nuclearSpectralWeights M₂.nuclearSpectralWeights := by
  let S := ∑ j, M₂.singularValuesFin j; have hsum : ∑ j, M₁.singularValuesFin j = S := hmaj.sum_eq
  have hw₁ : M₁.nuclearSpectralWeights = S⁻¹ • M₁.singularValuesFin := by
    ext i
    rw [Matrix.nuclearSpectralWeights_apply, Pi.smul_apply, smul_eq_mul, hsum, div_eq_inv_mul]
  have hw₂ : M₂.nuclearSpectralWeights = S⁻¹ • M₂.singularValuesFin := by
    ext i; rw [Matrix.nuclearSpectralWeights_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hw₁, hw₂]; exact hmaj.smul S⁻¹

/-- **Entropy–anisotropy trade-off**: for equal-shape matrices `M₁, M₂` under singular-value
majorization `M₁.singularValuesFin ≺ M₂.singularValuesFin`:
1. `M₂.nuclearSpectralEntropy ≤ M₁.nuclearSpectralEntropy`,
2. `M₁.singularValuesFin ⟨0, hmn⟩ ≤ M₂.singularValuesFin ⟨0, hmn⟩` and
   `meanAttrRatio M₁ ≤ meanAttrRatio M₂`,
3. if `0 < medianFin M₂.singularValuesFin` and
   `medianFin M₂.singularValuesFin ≤ medianFin M₁.singularValuesFin`,
   then `matrixAttrCondNumber M₁ ≤ matrixAttrCondNumber M₂`. -/
theorem prop_entropy_anisotropy_tradeoff {m n : Type*} [Fintype m] [Fintype n]
    {M₁ M₂ : Matrix m n ℝ}
    (hmaj : TauCeti.MajorizedBy M₁.singularValuesFin M₂.singularValuesFin) :
    M₂.nuclearSpectralEntropy ≤ M₁.nuclearSpectralEntropy ∧
      (∀ hmn : 0 < min (Fintype.card m) (Fintype.card n),
        M₁.singularValuesFin ⟨0, hmn⟩ ≤ M₂.singularValuesFin ⟨0, hmn⟩) ∧
      meanAttrRatio M₁ ≤ meanAttrRatio M₂ ∧
      (0 < medianFin M₂.singularValuesFin →
        medianFin M₂.singularValuesFin ≤ medianFin M₁.singularValuesFin →
        matrixAttrCondNumber M₁ ≤ matrixAttrCondNumber M₂) := by
  have hH : M₂.nuclearSpectralEntropy ≤ M₁.nuclearSpectralEntropy :=
    Matrix.nuclearSpectralEntropy_ge_of_majorizedBy
      (singularValuesFin_majorizedBy_imp_nuclearSpectralWeights hmaj)
  have hsv0 : ∀ hmn : 0 < min (Fintype.card m) (Fintype.card n),
      M₁.singularValuesFin ⟨0, hmn⟩ ≤ M₂.singularValuesFin ⟨0, hmn⟩ := fun hmn ↦ by
    have h1 := (TauCeti.weaklySubmajorizedBy_def.mp hmaj.weaklySubmajorizedBy) 1
    simp only [TauCeti.decSort_eq_self_of_antitone M₁.singularValuesFin_antitone,
      TauCeti.decSort_eq_self_of_antitone M₂.singularValuesFin_antitone,
      TauCeti.prefixSum_succ hmn, TauCeti.prefixSum_zero, zero_add] at h1
    exact h1
  have htop_le :
      (if h : 0 < min (Fintype.card m) (Fintype.card n) then
        M₁.singularValuesFin ⟨0, h⟩ else 0) ≤
        if h : 0 < min (Fintype.card m) (Fintype.card n) then
          M₂.singularValuesFin ⟨0, h⟩ else 0 := by
    split_ifs with hmn <;> [exact hsv0 hmn; exact le_rfl]
  have htop_nn : 0 ≤ if h : 0 < min (Fintype.card m) (Fintype.card n) then
      M₂.singularValuesFin ⟨0, h⟩ else 0 := by
    split_ifs; exacts [M₂.singularValuesFin_nonneg _, le_rfl]
  have hmean : meanAttrRatio M₁ ≤ meanAttrRatio M₂ := by
    rw [meanAttrRatio_def, meanAttrRatio_def, hmaj.sum_eq]
    exact div_le_div_of_nonneg_right htop_le (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ M₂.singularValuesFin_nonneg i))
  refine ⟨hH, hsv0, hmean, fun hmed2 hmed_le ↦ ?_⟩
  rw [matrixAttrCondNumber_def, matrixAttrCondNumber_def]
  exact div_le_div₀ htop_nn htop_le hmed2 hmed_le

/-! ### 2. Concrete non-degenerate witnesses -/

open scoped Matrix.Norms.L2Operator in
/-- End-to-end non-degenerate witness on `tanhWitnessSpec` / `tanhWitnessParams` verifying `serr`,
`attrCondNumber`, `ntk_spectral_sensitivity` (with positive amplification for `t > 0`), and
both pointwise and `μ`-integrated `integral_mlpEuclidean_sub_sq_le_entropy`. -/
theorem tanhWitness_spectral_sensitivity_witness {ε t : ℝ} (ht : 0 < t) :
    let ℙ : Measure (EuclideanSpace ℝ tanhWitnessSpec.ParameterIndex) :=
      Measure.dirac (ofParameters tanhWitnessSpec tanhWitnessParams)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac tanhWitnessInput0 + Measure.dirac tanhWitnessInput1
    let ρ := isotropicAxisMeasure 2 ε
    let K := ntkGram tanhWitnessSpec tanhWitnessParams tanhWitnessSample
    IsProbabilityMeasure ℙ ∧
      serrProduct tanhWitnessSpec ℙ tanhWitnessInput0 = serr tanhWitnessSpec ℙ tanhWitnessInput0 ∧
      serr tanhWitnessSpec ℙ tanhWitnessInput0 = 0 ∧
      attrCondNumber tanhWitnessSpec tanhWitnessParams tanhWitnessInput0 = 1 ∧
      (∃ (f fTilde : ℝ → EuclideanSpace ℝ (Fin 2)) (δy : EuclideanSpace ℝ (Fin 2)),
        ‖δy‖ = 1 ∧ f 0 = fTilde 0 ∧
        (∀ s, HasDerivAt f (-(K.toEuclideanLin (f s - 0))) s) ∧
        (∀ s, HasDerivAt fTilde (-(K.toEuclideanLin (fTilde s - (0 + δy)))) s) ∧
        ‖f t - fTilde t‖ ^ 2 = (1 - Real.exp (-t * ‖K‖)) ^ 2 ∧ 0 < ‖f t - fTilde t‖ ^ 2) ∧
      (∫ δ, ‖mlpEuclidean tanhWitnessSpec tanhWitnessParams (tanhWitnessInput0 + δ) -
          mlpEuclidean tanhWitnessSpec tanhWitnessParams tanhWitnessInput0‖ ^ 2 ∂ρ ≤
        2 * (ε ^ 2 / 2) * ‖inputJacobian tanhWitnessSpec tanhWitnessParams tanhWitnessInput0‖ ^ 2 *
            Real.exp (inputJacobian tanhWitnessSpec tanhWitnessParams
              tanhWitnessInput0).nuclearSpectralEntropy + (60 ^ 2 / 2) * ε ^ 4) ∧
      (∫ x, (∫ δ, ‖mlpEuclidean tanhWitnessSpec tanhWitnessParams (x + δ) -
          mlpEuclidean tanhWitnessSpec tanhWitnessParams x‖ ^ 2 ∂ρ) ∂μ ≤
        2 * (ε ^ 2 / 2) * 12 ^ 2 * ∫ x, Real.exp (inputJacobian tanhWitnessSpec tanhWitnessParams
          x).nuclearSpectralEntropy ∂μ + (60 ^ 2 / 2) * μ.real Set.univ * ε ^ 4) := by
  intro ℙ μ ρ K
  have hP : IsProbabilityMeasure ℙ := Measure.dirac.isProbabilityMeasure
  have hserr_eq : serrProduct tanhWitnessSpec ℙ tanhWitnessInput0 =
      serr tanhWitnessSpec ℙ tanhWitnessInput0 := serrProduct_eq_serr tanhWitnessSpec ℙ
    tanhWitnessInput0 fun _ x ↦ (Real.hasDerivAt_tanh x).differentiableAt
  have hserr_val : serr tanhWitnessSpec ℙ tanhWitnessInput0 = 0 := by
    rw [serr_def, integral_dirac, toParameters_ofParameters]
    exact (Matrix.nuclearSpectralEntropy_eq_zero_iff _).mpr
      (le_trans (Matrix.rank_le_card_height _) (by simp))
  have hin_ne : inputJacobian tanhWitnessSpec tanhWitnessParams tanhWitnessInput0 ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0
    have hjac := (inputJacobian_tanhWitness_apply tanhWitnessInput0).1
    rw [h00, Matrix.zero_apply] at hjac
    have hpos : 0 < 2 / Real.cosh (tanhWitnessInput0 0 + 2 * tanhWitnessInput0 1 + 1) ^ 2 +
        3 / Real.cosh (-tanhWitnessInput0 0 + tanhWitnessInput0 1 - 1) ^ 2 := by positivity
    linarith
  have hattr : attrCondNumber tanhWitnessSpec tanhWitnessParams tanhWitnessInput0 = 1 := by
    rw [attrCondNumber_def]; exact matrixAttrCondNumber_eq_one_of_nuclearSpectralEntropy_eq_log
      hin_ne (by rw [(Matrix.nuclearSpectralEntropy_eq_zero_iff _).mpr
        (le_trans (Matrix.rank_le_card_height _) (by simp))]; simp)
  have hntk_witness : ∃ (f fTilde : ℝ → EuclideanSpace ℝ (Fin 2)) (δy : EuclideanSpace ℝ (Fin 2)),
      ‖δy‖ = 1 ∧ f 0 = fTilde 0 ∧ (∀ s, HasDerivAt f (-(K.toEuclideanLin (f s - 0))) s) ∧
      (∀ s, HasDerivAt fTilde (-(K.toEuclideanLin (fTilde s - (0 + δy)))) s) ∧
      ‖f t - fTilde t‖ ^ 2 = (1 - Real.exp (-t * ‖K‖)) ^ 2 ∧ 0 < ‖f t - fTilde t‖ ^ 2 := by
    have hK_psd := ntkGram_posSemidef tanhWitnessSpec tanhWitnessParams tanhWitnessSample
    obtain ⟨δy, hδy_mem, hδy_eq⟩ := (worst_case_ntk_amplification_eq hK_psd ht.le).1
    rw [mem_sphere_zero_iff_norm] at hδy_mem
    obtain ⟨f, hf0, hf⟩ :=
      ntk_gradient_flow_exists tanhWitnessSpec tanhWitnessParams tanhWitnessSample 0 0
    obtain ⟨fTilde, hfT0, hfT⟩ :=
      ntk_gradient_flow_exists tanhWitnessSpec tanhWitnessParams tanhWitnessSample (0 + δy) 0
    have hnorm_eq : ‖f t - fTilde t‖ ^ 2 = (1 - Real.exp (-t * ‖K‖)) ^ 2 :=
      (ntk_spectral_sensitivity tanhWitnessSpec tanhWitnessParams tanhWitnessSample
        (hf0.trans hfT0.symm) hf hfT t).trans ((ntkGram_isSymm tanhWitnessSpec tanhWitnessParams
        tanhWitnessSample).norm_sq_sub_exp_neg_smul_mulVec t δy |>.symm.trans hδy_eq)
    have hK_pos : 0 < ‖K‖ := by
      have hsymm_pos : 0 < symmMaxEigenvalue K := tanhWitness_stability_nontrivial.2.2.2.2.2.2.2.1
      rwa [← symmMaxEigenvalue_posSemidef_eq_l2_opNorm hK_psd]
    refine ⟨f, fTilde, δy, hδy_mem, hf0.trans hfT0.symm, hf, hfT, hnorm_eq, ?_⟩
    rw [hnorm_eq]; exact sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hρ := isIsotropicSecondMoment_isotropicAxisMeasure 2 ε
  have hδ4 := integrable_norm_pow_four_isotropicAxisMeasure 2 ε
  have h4val : ∫ δ : EuclideanSpace ℝ (Fin (tanhWitnessSpec.width 0)), ‖δ‖ ^ 4 ∂ρ = ε ^ 4 :=
    integral_norm_pow_four_isotropicAxisMeasure (d := 2) (by norm_num) ε
  have hpt_sens := integral_mlpEuclidean_sub_sq_le_entropy tanhWitnessSpec tanhWitnessParams
    tanhWitnessInput0 hρ hδ4 differentiableAt_mlpEuclidean_tanhWitness fderiv_tanhWitness_lipschitz
  rw [h4val] at hpt_sens
  have _ : IsProbabilityMeasure ρ := isProbabilityMeasure_isotropicAxisMeasure 2 ε
  have hint_sens := integral_integral_mlpEuclidean_sub_sq_le_entropy tanhWitnessSpec
    tanhWitnessParams (μ := μ) (ρ := ρ) hρ hδ4 differentiableAt_mlpEuclidean_tanhWitness
    fderiv_tanhWitness_lipschitz fun x _ ↦ l2_opNorm_inputJacobian_tanhWitness_le x
  rw [h4val] at hint_sens; exact ⟨hP, hserr_eq, hserr_val, hattr, hntk_witness, hpt_sens, hint_sens⟩

private lemma posSemidef_diagonal_of_nonneg {n : Type*} [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef where
  left := Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun _ ↦ rfl)
  right x := Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ by
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, star_trivial]
      rw [show x i * d i * x i = d i * (x i * x i) by ring]
      exact mul_nonneg (hd i) (mul_self_nonneg _)
    · simp [Matrix.diagonal_apply_ne _ hij]

private lemma svFin_diag2 {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (Matrix.diagonal ![a, b]).singularValuesFin ⟨0, by decide⟩ = a ∧
      (Matrix.diagonal ![a, b]).singularValuesFin ⟨1, by decide⟩ = b := by
  have hsv := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![a, b]
    (fun i ↦ by fin_cases i <;> [exact hb.trans hba; exact hb])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  change (Matrix.diagonal ![a, b]).singularValuesFin = _ at hsv
  exact ⟨by simpa using congrFun hsv ⟨0, by decide⟩, by simpa using congrFun hsv ⟨1, by decide⟩⟩

private lemma diag2_eigenvalues₀ {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hK : (Matrix.diagonal ![a, b]).PosSemidef) :
    hK.isHermitian.eigenvalues₀ = ![a, b] ∘ finCongr (Fintype.card_fin 2) := by
  have hk := svFin_diag2 hb hba; ext ⟨i, hi⟩; have hi2 : i < 2 := by simpa using hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact (hK.singularValuesFin_apply_eq_eigenvalues₀ ⟨0, by decide⟩).symm.trans
      (by simpa using hk.1)
  · exact (hK.singularValuesFin_apply_eq_eigenvalues₀ ⟨1, by decide⟩).symm.trans
      (by simpa using hk.2)

private lemma medianFin_svFin_diag2 {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    medianFin (Matrix.diagonal ![a, b]).singularValuesFin = (a + b) / 2 := by
  have hm := svFin_diag2 hb hba
  rw [medianFin_antitone_eq (Matrix.diagonal ![a, b]).singularValuesFin_antitone]
  simp only [Fintype.card_fin, min_self]
  norm_num
  exact congrArg₂ (· + ·) hm.1 hm.2

private lemma majorizedBy_svFin_diag2 {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hba₁ : b₁ ≤ a₁)
    (hb₂ : 0 ≤ b₂) (hba₂ : b₂ ≤ a₂) (hb_le : b₂ ≤ b₁) (hsum : a₁ + b₁ = a₂ + b₂) :
    TauCeti.MajorizedBy (Matrix.diagonal ![a₁, b₁]).singularValuesFin
      (Matrix.diagonal ![a₂, b₂]).singularValuesFin := by
  have h2 : TauCeti.MajorizedBy ![a₁, b₁] ![a₂, b₂] := by
    rw [TauCeti.majorizedBy_fin2_iff]
    exact ⟨by simp only [min_eq_right hba₁, min_eq_right hba₂, hb_le], hsum⟩
  have hs₁ := svFin_diag2 hb₁ hba₁; have hs₂ := svFin_diag2 hb₂ hba₂
  have heq₁ : (Matrix.diagonal ![a₁, b₁]).singularValuesFin = ![a₁, b₁] := by
    ext i; fin_cases i <;> [exact hs₁.1; exact hs₁.2]
  have heq₂ : (Matrix.diagonal ![a₂, b₂]).singularValuesFin = ![a₂, b₂] := by
    ext i; fin_cases i <;> [exact hs₂.1; exact hs₂.2]
  rwa [heq₁, heq₂]

private lemma majorizedBy_comp_finCongr {a b : ℕ} (h : a = b) {u v : Fin b → ℝ}
    (hm : TauCeti.MajorizedBy u v) :
    TauCeti.MajorizedBy (u ∘ finCongr h) (v ∘ finCongr h) := by subst h; simpa using hm

open scoped Matrix.Norms.L2Operator in
/-- Strict `Fin 2` witness exercising `prop_entropy_anisotropy_tradeoff` (with `1 < attrCond`)
and `ntk_trace_amplification_le_of_majorizedBy` in the convex regime. -/
theorem fin2_entropy_anisotropy_and_ntk_witness :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (1 : ℝ)]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5 / 2, (1 / 2 : ℝ)]
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, (1 / 2 : ℝ)]
    let K₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (0 : ℝ)]
    TauCeti.MajorizedBy M₁.singularValuesFin M₂.singularValuesFin ∧
      M₂.nuclearSpectralEntropy ≤ M₁.nuclearSpectralEntropy ∧
      matrixAttrCondNumber M₁ = 4 / 3 ∧ matrixAttrCondNumber M₂ = 5 / 3 ∧
      1 < matrixAttrCondNumber M₁ ∧ matrixAttrCondNumber M₁ ≤ matrixAttrCondNumber M₂ ∧
      K₂.nuclearSpectralEntropy < K₁.nuclearSpectralEntropy ∧
      (∃ (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef),
        ∑ k : Fin 2, (1 - Real.exp (-(1 / 2 : ℝ) * hK₁.isHermitian.eigenvalues k)) ^ 2 ≤
          ∑ k : Fin 2, (1 - Real.exp (-(1 / 2 : ℝ) * hK₂.isHermitian.eigenvalues k)) ^ 2) := by
  intro M₁ M₂ K₁ K₂
  have hm₁ := svFin_diag2 (a := 2) (b := 1) (by norm_num) (by norm_num)
  have hm₂ := svFin_diag2 (a := 5 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
  have hmaj_M := majorizedBy_svFin_diag2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) + 1 = 5 / 2 + 1 / 2)
  have htrade := prop_entropy_anisotropy_tradeoff hmaj_M
  have hmed1 : medianFin M₁.singularValuesFin = 3 / 2 := by
    rw [medianFin_svFin_diag2 (a := 2) (b := 1) (by norm_num) (by norm_num)]; norm_num
  have hmed2 : medianFin M₂.singularValuesFin = 3 / 2 := by
    rw [medianFin_svFin_diag2 (a := 5 / 2) (b := 1 / 2) (by norm_num) (by norm_num)]; norm_num
  have hc1 : matrixAttrCondNumber M₁ = 4 / 3 := by
    rw [matrixAttrCondNumber_eq_singularValuesFin_zero_div M₁ (by decide), hm₁.1, hmed1]; norm_num
  have hc2 : matrixAttrCondNumber M₂ = 5 / 3 := by
    rw [matrixAttrCondNumber_eq_singularValuesFin_zero_div M₂ (by decide), hm₂.1, hmed2]; norm_num
  have hK₁ : K₁.PosSemidef := posSemidef_diagonal_of_nonneg fun i ↦ by fin_cases i <;> norm_num
  have hK₂ : K₂.PosSemidef := posSemidef_diagonal_of_nonneg fun i ↦ by fin_cases i <;> norm_num
  have hK₁_eig := diag2_eigenvalues₀ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) hK₁
  have hK₂_eig := diag2_eigenvalues₀ (a := 1) (b := 0) (by norm_num) (by norm_num) hK₂
  have hmaj_K : TauCeti.MajorizedBy hK₁.isHermitian.eigenvalues₀ hK₂.isHermitian.eigenvalues₀ := by
    rw [hK₁_eig, hK₂_eig]; exact majorizedBy_comp_finCongr (Fintype.card_fin 2)
      (by rw [TauCeti.majorizedBy_fin2_iff]; norm_num)
  have hlog_ge : (1 : ℝ) ≤ Real.log 2 / (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      simpa [Real.exp_neg] using (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))] :
        (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)))
    have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ))
      ((inv_le_inv₀ (by norm_num) (Real.exp_pos (1 / 2 : ℝ))).mp h2)
    rw [Real.log_exp] at hlog; linarith
  have hntk := ntk_trace_amplification_le_of_majorizedBy hK₁ hK₂ hmaj_K (t := 1 / 2) (by norm_num)
    fun k ↦ by fin_cases k <;> simp [hK₂_eig, Fin.cast] <;> linarith
  have hK₂_H : K₂.nuclearSpectralEntropy = 0 := by
    rw [Matrix.nuclearSpectralEntropy_eq_zero_iff]
    rw [show K₂ = Matrix.vecMulVec ![1, (0 : ℝ)] ![1, (0 : ℝ)] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [K₂, Matrix.vecMulVec]]
    exact Matrix.rank_vecMulVec_le _ _
  have hk₁ := svFin_diag2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
  have hK₁_H_pos : 0 < K₁.nuclearSpectralEntropy := by
    refine (Matrix.nuclearSpectralEntropy_nonneg K₁).lt_of_ne' fun h0 ↦ ?_
    have hr := (Matrix.nuclearSpectralEntropy_eq_zero_iff K₁).mp h0
    have hrank2 : K₁.rank = 2 := by
      rw [K₁.rank_eq_card_pos_singularValuesFin, show (Finset.univ.filter fun i :
          Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
            0 < K₁.singularValuesFin i) = Finset.univ by
        ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        simp only [Fintype.card_fin, min_self] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · change 0 < K₁.singularValuesFin ⟨0, by decide⟩; linarith [hk₁.1]
        · change 0 < K₁.singularValuesFin ⟨1, by decide⟩; linarith [hk₁.2], Finset.card_fin]; simp
    omega
  refine ⟨hmaj_M, htrade.1, hc1, hc2, by rw [hc1]; norm_num,
    htrade.2.2.2 (by rw [hmed2]; norm_num) (by rw [hmed1, hmed2]),
    by rwa [hK₂_H], ⟨hK₁, hK₂, hntk.2⟩⟩

end Papers.arxiv_2602_01136
