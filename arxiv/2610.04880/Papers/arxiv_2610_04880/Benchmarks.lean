module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Zeng and Wei Su, "A general synthetic
   iterative scheme with high-order spatial discretization for rarefied gas mixture flows",
   arXiv:2610.04880, https://arxiv.org/abs/2610.04880. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, analyses, and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_04880/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Numerical Benchmark Metrics, Mixture Ratios, Shock Jump Invariants, and Mesh Parameters

Formalization of all mathematical definitions, error and convergence metrics, dimensionless
mixture-ratio identities, monatomic Rankine–Hugoniot normal-shock invariants, tensor-product
DOF counts, and nozzle meridional geometry checks from Section 5 (`Numerical tests`) of Jianan
Zeng and Wei Su, *A general synthetic iterative scheme with high-order
spatial discretization for rarefied gas mixture flows* (`arXiv:2610.04880`).

## Main declarations

* **Mixture composition and dimensionless ratios**:
  `moleFraction`, `densityRatio`, `massRatio`,
  `diameterRatio`, `moleFraction_add_eq_one`,
  `moleFraction_nonneg`, `moleFraction_le_one`,
  `moleFraction_zero_eq_inv_one_add_densityRatio`,
  `moleFraction_one_div_zero_eq_densityRatio`,
  `moleFraction_equal`.
* **Steady-state convergence monitor**:
  `weightedRelChange`, `convergenceMonitor`,
  `convergenceMonitor_nonneg`, `convergenceMonitor_eq_zero_iff`,
  `convergenceMonitor_smul_weights`.
* **Normalized weighted $L_2$ error**:
  `weightedL2NormSq`, `fixedScaleNormFactor`,
  `relativeNormFactor`, `normalizedL2Error`,
  `normalizedL2Error_nonneg`, `normalizedL2Error_eq_zero_iff`,
  `normalizedL2Error_triangle`, `normalizedL2Error_sub_le`,
  `abs_normalizedL2Error_sub_le`,
  `normalizedL2Error_relative_smul`.
* **Normal shock, cavity, and 3D nozzle parameters**:
  `mixtureMeanMass`, `mixtureSoundSpeed`,
  `machNumber`, `rankineHugoniotVelocity`,
  `rankineHugoniotTemperature`, `rankineHugoniotDensity`,
  `rankineHugoniot_mass_conservation`,
  `rankineHugoniot_momentum_conservation`,
  `rankineHugoniot_enthalpy_conservation`,
  `tensorDofCount`, `meshDofCount`,
  `shock_1d_meshDofCount`, `cavity_2d_rarefied_meshDofCount`,
  `cavity_2d_continuum_meshDofCount`, `cavity_q1_fv_same_dofCount`,
  `nozzle_3d_tensorDofCount`, `nozzle_3d_meshDofCount`,
  `nozzleRadius`, `continuous_nozzleRadius`,
  `continuousAt_nozzleRadius_half`,
  `continuousAt_nozzleRadius_one`.

## Source correspondence

* `5_testcase.tex`:
  * Section `\label{sec:4}` intro: mole fractions $\chi_s$, ratios $\beta_n, \beta_m, \beta_d$,
    and the single-gas limit $\beta_m = \beta_n = 1$;
  * Eq. `\eqref{eq:dg-convergence}`: volume-weighted relative-change monitor $E^k$;
  * Eq. `\eqref{eq:dg-l2-error}`: normalized weighted $L_2$ error $E_2(Q)$ with relative and
    fixed-scale normalizations;
  * Section `\label{sec:dg-shock}`: mixture mean mass $m_{\mathrm{mix}}$, sound speed $v_s$, Mach
    number $\mathrm{Ma}$, Rankine–Hugoniot jump invariants, and 1D $p=2$, $24$-element DOF count;
  * Section `\label{sec:dg-cavity}` and Table `\label{tab:dg-fv-cavity-accuracy}`: 2D cavity
    DOF counts ($4\times 4$ $p=3$, $6\times 6$ $p=4$, and $16\times 16$ $Q_1$ vs $32\times 32$ FV);
  * Section `\label{sec:dg-nozzle}`: 3D nozzle DOF counts ($429$ elements, $p=2$, $27$ local DOFs,
    $11{,}583$ total DOFs) and piecewise-linear meridional radius profile.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_04880

@[expose] public section

section CombinatorialDof

/-- Number of nodal degrees of freedom on a tensor-product Lagrange element of polynomial
degree `p` in `d` spatial dimensions: `(p + 1) ^ d`. -/
def tensorDofCount (p d : ℕ) : ℕ := (p + 1) ^ d

theorem tensorDofCount_def (p d : ℕ) : tensorDofCount p d = (p + 1) ^ d := rfl

/-- Total spatial degrees of freedom per species and molecular velocity on a mesh of `numElems`
elements of degree `p` in dimension `d`. -/
def meshDofCount (numElems p d : ℕ) : ℕ := numElems * tensorDofCount p d

theorem meshDofCount_def (numElems p d : ℕ) :
    meshDofCount numElems p d = numElems * tensorDofCount p d := rfl

end CombinatorialDof

noncomputable section

section MixtureComposition

/-- Species mole fraction `χ_s = n_s / (n₁ + n₂)` for a binary gas mixture (`s = 0` for the
first species, `s = 1` for the second species). -/
def moleFraction (n₁ n₂ : ℝ) (s : Fin 2) : ℝ :=
  if s = 0 then n₁ / (n₁ + n₂) else n₂ / (n₁ + n₂)

theorem moleFraction_def (n₁ n₂ : ℝ) (s : Fin 2) :
    moleFraction n₁ n₂ s = if s = 0 then n₁ / (n₁ + n₂) else n₂ / (n₁ + n₂) :=
  rfl

@[simp, grind =]
theorem moleFraction_zero (n₁ n₂ : ℝ) : moleFraction n₁ n₂ 0 = n₁ / (n₁ + n₂) := rfl

@[simp, grind =]
theorem moleFraction_one (n₁ n₂ : ℝ) : moleFraction n₁ n₂ 1 = n₂ / (n₁ + n₂) := by
  simp [moleFraction_def]

/-- Number-density ratio `β_n = n₂ / n₁`. -/
def densityRatio (n₁ n₂ : ℝ) : ℝ := n₂ / n₁

theorem densityRatio_def (n₁ n₂ : ℝ) : densityRatio n₁ n₂ = n₂ / n₁ := rfl

/-- Molecular-mass ratio `β_m = m₂ / m₁`. -/
def massRatio (m₁ m₂ : ℝ) : ℝ := m₂ / m₁

theorem massRatio_def (m₁ m₂ : ℝ) : massRatio m₁ m₂ = m₂ / m₁ := rfl

/-- Molecular-diameter ratio `β_d = d₂ / d₁`. -/
def diameterRatio (d₁ d₂ : ℝ) : ℝ := d₂ / d₁

theorem diameterRatio_def (d₁ d₂ : ℝ) : diameterRatio d₁ d₂ = d₂ / d₁ := rfl

/-- For any mixture with nonzero total number density `n₁ + n₂ ≠ 0`, the two species mole
fractions sum to `1`. -/
theorem moleFraction_add_eq_one {n₁ n₂ : ℝ} (h : n₁ + n₂ ≠ 0) :
    moleFraction n₁ n₂ 0 + moleFraction n₁ n₂ 1 = 1 := by
  simp only [moleFraction_zero, moleFraction_one]
  field_simp

/-- Each species mole fraction is nonnegative when both number densities are nonnegative and total
number density is positive. -/
theorem moleFraction_nonneg {n₁ n₂ : ℝ} (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hsum : 0 < n₁ + n₂)
    (s : Fin 2) : 0 ≤ moleFraction n₁ n₂ s := by
  fin_cases s
  · exact div_nonneg hn₁ hsum.le
  · exact div_nonneg hn₂ hsum.le

/-- Each species mole fraction is at most `1` when both number densities are nonnegative and total
number density is positive. -/
theorem moleFraction_le_one {n₁ n₂ : ℝ} (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hsum : 0 < n₁ + n₂)
    (s : Fin 2) : moleFraction n₁ n₂ s ≤ 1 := by
  fin_cases s
  · exact (div_le_one hsum).2 (le_add_of_nonneg_right hn₂)
  · exact (div_le_one hsum).2 (le_add_of_nonneg_left hn₁)

/-- For `n₁ > 0` and `n₁ + n₂ ≠ 0`, the first species mole fraction equals `(1 + β_n)⁻¹`. -/
theorem moleFraction_zero_eq_inv_one_add_densityRatio {n₁ n₂ : ℝ} (hn₁ : 0 < n₁)
    (hsum : n₁ + n₂ ≠ 0) :
    moleFraction n₁ n₂ 0 = (1 + densityRatio n₁ n₂)⁻¹ := by
  rw [moleFraction_zero, densityRatio_def]
  have hn₁' : n₁ ≠ 0 := hn₁.ne'
  field_simp

/-- For `n₁ > 0` and `n₁ + n₂ ≠ 0`, the second species mole fraction equals `β_n / (1 + β_n)`. -/
theorem moleFraction_one_eq_densityRatio_div {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hsum : n₁ + n₂ ≠ 0) :
    moleFraction n₁ n₂ 1 = densityRatio n₁ n₂ / (1 + densityRatio n₁ n₂) := by
  rw [moleFraction_one, densityRatio_def]
  have hn₁' : n₁ ≠ 0 := hn₁.ne'
  field_simp

/-- For `n₁ ≠ 0` and `n₁ + n₂ ≠ 0`, the ratio `χ₂ / χ₁` equals the number-density ratio `β_n`. -/
theorem moleFraction_one_div_zero_eq_densityRatio {n₁ n₂ : ℝ} (hn₁ : n₁ ≠ 0)
    (hsum : n₁ + n₂ ≠ 0) :
    moleFraction n₁ n₂ 1 / moleFraction n₁ n₂ 0 = densityRatio n₁ n₂ := by
  rw [moleFraction_zero, moleFraction_one, densityRatio_def]
  field_simp

/-- When the number-density ratio equals `1`, the mixture is equimolar: `χ₁ = χ₂ = 1 / 2`. -/
theorem moleFraction_equal {n₁ n₂ : ℝ} (hβ : densityRatio n₁ n₂ = 1) :
    moleFraction n₁ n₂ 0 = 1 / 2 ∧ moleFraction n₁ n₂ 1 = 1 / 2 := by
  rw [densityRatio_def] at hβ
  have hn₁ : n₁ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hβ
    norm_num at hβ
  have hn₂ : n₂ = n₁ := (div_eq_one_iff_eq hn₁).mp hβ
  rw [moleFraction_zero, moleFraction_one, hn₂]
  have h2 : n₁ + n₁ ≠ 0 := by
    intro h0
    apply hn₁
    linarith
  constructor <;> · field_simp; ring

end MixtureComposition

section ConvergenceAndErrorMetrics

/-- Squared weighted `L₂` norm `∑ j, ω j * ‖q j‖ ^ 2` of a discrete grid function `q` with weights
`ω`. -/
def weightedL2NormSq {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (q : Fin J → α) : ℝ :=
  ∑ j, ω j * ‖q j‖ ^ 2

theorem weightedL2NormSq_def {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (q : Fin J → α) :
    weightedL2NormSq ω q = ∑ j, ω j * ‖q j‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem weightedL2NormSq_zero {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ) :
    weightedL2NormSq ω (0 : Fin J → α) = 0 := by
  simp [weightedL2NormSq_def]

/-- For nonnegative weights `0 ≤ ω j`, the squared weighted `L₂` norm is nonnegative. -/
theorem weightedL2NormSq_nonneg {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) (q : Fin J → α) : 0 ≤ weightedL2NormSq ω q :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω j) (sq_nonneg _)

/-- If weights are nonnegative and `q` is nonzero at some positive-weight point, then the
squared weighted `L₂` norm is strictly positive. -/
theorem weightedL2NormSq_pos {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) {q : Fin J → α} (hq : ∃ j, 0 < ω j ∧ q j ≠ 0) :
    0 < weightedL2NormSq ω q := by
  rcases hq with ⟨j₀, hj₀, hqj₀⟩
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hω j) (sq_nonneg _)) ⟨j₀, Finset.mem_univ _, ?_⟩
  exact mul_pos hj₀ (sq_pos_of_pos (norm_pos_iff.mpr hqj₀))

/-- For nonnegative weights `0 ≤ ω j`, `weightedL2NormSq ω q = 0` iff `q j = 0` at every
positive-weight point `0 < ω j`. -/
theorem weightedL2NormSq_eq_zero_iff {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) (q : Fin J → α) :
    weightedL2NormSq ω q = 0 ↔ ∀ j, 0 < ω j → q j = 0 := by
  rw [weightedL2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hω j)
    (sq_nonneg _))]
  constructor
  · intro h j hj
    have hterm := h j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with h0 | hnorm
    · exact False.elim (hj.ne' h0)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · intro h j _
    rcases eq_or_lt_of_le (hω j) with h0 | hj
    · simp [← h0]
    · simp [h j hj]

/-- Scaling the weight vector by `c` scales `weightedL2NormSq` by `c`. -/
theorem weightedL2NormSq_smul_weights {J : ℕ} {α : Type*} [NormedAddCommGroup α] (c : ℝ)
    (ω : Fin J → ℝ) (q : Fin J → α) :
    weightedL2NormSq (c • ω) q = c * weightedL2NormSq ω q := by
  simp [weightedL2NormSq_def, Finset.mul_sum, mul_assoc]

/-- Scaling a normed-space grid function by `c` scales `weightedL2NormSq` by `c ^ 2`. -/
theorem weightedL2NormSq_smul {J : ℕ} {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (c : ℝ) (ω : Fin J → ℝ) (q : Fin J → α) :
    weightedL2NormSq ω (c • q) = c ^ 2 * weightedL2NormSq ω q := by
  simp only [weightedL2NormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Minkowski (triangle) inequality for `√(weightedL2NormSq ω ·)` under nonnegative weights. -/
theorem sqrt_weightedL2NormSq_add_le {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) (u v : Fin J → α) :
    √(weightedL2NormSq ω (u + v)) ≤ √(weightedL2NormSq ω u) + √(weightedL2NormSq ω v) := by
  let a : Fin J → ℝ := fun j ↦ √(ω j) * ‖u j‖
  let b : Fin J → ℝ := fun j ↦ √(ω j) * ‖v j‖
  have ha_sq : ∑ j, a j ^ 2 = weightedL2NormSq ω u := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a, mul_pow, Real.sq_sqrt (hω j)]
  have hb_sq : ∑ j, b j ^ 2 = weightedL2NormSq ω v := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [b, mul_pow, Real.sq_sqrt (hω j)]
  have hcs : ∑ j, a j * b j ≤ √(weightedL2NormSq ω u) * √(weightedL2NormSq ω v) := by
    simpa [ha_sq, hb_sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have hterm : ∀ j, ω j * ‖(u + v) j‖ ^ 2 ≤
      ω j * ‖u j‖ ^ 2 + 2 * (a j * b j) + ω j * ‖v j‖ ^ 2 := fun j ↦ by
    have htri : ‖(u + v) j‖ ≤ ‖u j‖ + ‖v j‖ := norm_add_le (u j) (v j)
    have hsq : ‖(u + v) j‖ ^ 2 ≤ (‖u j‖ + ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hmul : ω j * ‖(u + v) j‖ ^ 2 ≤ ω j * (‖u j‖ + ‖v j‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (hω j)
    have hid : ω j * (‖u j‖ + ‖v j‖) ^ 2 =
        ω j * ‖u j‖ ^ 2 + 2 * (a j * b j) + ω j * ‖v j‖ ^ 2 := by
      dsimp [a, b]
      calc
        ω j * (‖u j‖ + ‖v j‖) ^ 2
            = ω j * ‖u j‖ ^ 2 + 2 * ω j * (‖u j‖ * ‖v j‖) + ω j * ‖v j‖ ^ 2 := by ring
        _ = ω j * ‖u j‖ ^ 2 + 2 * (√(ω j) * √(ω j)) * (‖u j‖ * ‖v j‖) + ω j * ‖v j‖ ^ 2 := by
            rw [Real.mul_self_sqrt (hω j)]
        _ = ω j * ‖u j‖ ^ 2 + 2 * (√(ω j) * ‖u j‖ * (√(ω j) * ‖v j‖)) +
              ω j * ‖v j‖ ^ 2 := by ring
    exact hmul.trans_eq hid
  have hsum : weightedL2NormSq ω (u + v) ≤
      (√(weightedL2NormSq ω u) + √(weightedL2NormSq ω v)) ^ 2 := by
    calc
      weightedL2NormSq ω (u + v)
          ≤ ∑ j, (ω j * ‖u j‖ ^ 2 + 2 * (a j * b j) + ω j * ‖v j‖ ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
      _ = weightedL2NormSq ω u + 2 * ∑ j, a j * b j + weightedL2NormSq ω v := by
            simp only [weightedL2NormSq_def, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ weightedL2NormSq ω u + 2 * (√(weightedL2NormSq ω u) * √(weightedL2NormSq ω v)) +
            weightedL2NormSq ω v := by linarith
      _ = (√(weightedL2NormSq ω u) + √(weightedL2NormSq ω v)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (weightedL2NormSq_nonneg hω u),
              Real.sq_sqrt (weightedL2NormSq_nonneg hω v)]
            ring
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsum⟩

/-- Volume-weighted relative change `[∑ j, ω j * ‖qCurr j - qPrev j‖^2]^{1/2} /
[∑ j, ω j * ‖qPrev j‖^2]^{1/2}` used in the steady-state convergence monitor. -/
def weightedRelChange {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (qCurr qPrev : Fin J → α) : ℝ :=
  √(∑ j, ω j * ‖qCurr j - qPrev j‖ ^ 2) / √(∑ j, ω j * ‖qPrev j‖ ^ 2)

theorem weightedRelChange_def {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (qCurr qPrev : Fin J → α) :
    weightedRelChange ω qCurr qPrev =
      √(∑ j, ω j * ‖qCurr j - qPrev j‖ ^ 2) / √(∑ j, ω j * ‖qPrev j‖ ^ 2) :=
  rfl

theorem weightedRelChange_eq_sqrt_weightedL2NormSq {J : ℕ} {α : Type*} [NormedAddCommGroup α]
    (ω : Fin J → ℝ) (qCurr qPrev : Fin J → α) :
    weightedRelChange ω qCurr qPrev =
      √(weightedL2NormSq ω (qCurr - qPrev)) / √(weightedL2NormSq ω qPrev) :=
  rfl

@[simp, grind =]
theorem weightedRelChange_self {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (q : Fin J → α) : weightedRelChange ω q q = 0 := by
  simp [weightedRelChange_def]

/-- The weighted relative change is nonnegative. -/
theorem weightedRelChange_nonneg {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (qCurr qPrev : Fin J → α) :
    0 ≤ weightedRelChange ω qCurr qPrev :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Under nonnegative weights and a nonzero reference norm (`∃ j, 0 < ω j ∧ qPrev j ≠ 0`),
`weightedRelChange ω qCurr qPrev = 0` iff `qCurr j = qPrev j` at every positive-weight point. -/
theorem weightedRelChange_eq_zero_iff {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) {qCurr qPrev : Fin J → α} (hden : ∃ j, 0 < ω j ∧ qPrev j ≠ 0) :
    weightedRelChange ω qCurr qPrev = 0 ↔ ∀ j, 0 < ω j → qCurr j = qPrev j := by
  rw [weightedRelChange_eq_sqrt_weightedL2NormSq]
  have hden_pos : 0 < √(weightedL2NormSq ω qPrev) :=
    Real.sqrt_pos.mpr (weightedL2NormSq_pos hω hden)
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne',
    Real.sqrt_eq_zero (weightedL2NormSq_nonneg hω _), weightedL2NormSq_eq_zero_iff hω]
  simp only [Pi.sub_apply, sub_eq_zero]

/-- Uniform positive scaling `c • ω` (`0 < c`) leaves `weightedRelChange` invariant. -/
theorem weightedRelChange_smul_weights {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    {c : ℝ} (hc : 0 < c) (qCurr qPrev : Fin J → α) :
    weightedRelChange (c • ω) qCurr qPrev = weightedRelChange ω qCurr qPrev := by
  rw [weightedRelChange_eq_sqrt_weightedL2NormSq, weightedRelChange_eq_sqrt_weightedL2NormSq,
    weightedL2NormSq_smul_weights, weightedL2NormSq_smul_weights, Real.sqrt_mul hc.le,
    Real.sqrt_mul hc.le]
  exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr hc).ne'

/-- Steady-state convergence monitor `E^k` taking the maximum of `weightedRelChange` over both
species (`s : Fin 2`) and all three macroscopic moment fields `(ρ_s, u_s, T_s)`, where `u_s`
carries the `d`-dimensional Euclidean norm. -/
def convergenceMonitor {J d : ℕ} (ω : Fin J → ℝ)
    (ρCurr ρPrev : Fin 2 → Fin J → ℝ)
    (uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d))
    (TCurr TPrev : Fin 2 → Fin J → ℝ) : ℝ :=
  max
    (max (weightedRelChange ω (ρCurr 0) (ρPrev 0))
      (max (weightedRelChange ω (uCurr 0) (uPrev 0))
        (weightedRelChange ω (TCurr 0) (TPrev 0))))
    (max (weightedRelChange ω (ρCurr 1) (ρPrev 1))
      (max (weightedRelChange ω (uCurr 1) (uPrev 1))
        (weightedRelChange ω (TCurr 1) (TPrev 1))))

theorem convergenceMonitor_def {J d : ℕ} (ω : Fin J → ℝ)
    (ρCurr ρPrev : Fin 2 → Fin J → ℝ)
    (uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d))
    (TCurr TPrev : Fin 2 → Fin J → ℝ) :
    convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev =
      max
        (max (weightedRelChange ω (ρCurr 0) (ρPrev 0))
          (max (weightedRelChange ω (uCurr 0) (uPrev 0))
            (weightedRelChange ω (TCurr 0) (TPrev 0))))
        (max (weightedRelChange ω (ρCurr 1) (ρPrev 1))
          (max (weightedRelChange ω (uCurr 1) (uPrev 1))
            (weightedRelChange ω (TCurr 1) (TPrev 1)))) :=
  rfl

@[simp, grind =]
theorem convergenceMonitor_self {J d : ℕ} (ω : Fin J → ℝ)
    (ρ : Fin 2 → Fin J → ℝ) (u : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d))
    (T : Fin 2 → Fin J → ℝ) :
    convergenceMonitor ω ρ ρ u u T T = 0 := by
  simp [convergenceMonitor_def]

/-- The steady-state convergence monitor `E^k` is nonnegative. -/
theorem convergenceMonitor_nonneg {J d : ℕ} (ω : Fin J → ℝ)
    (ρCurr ρPrev : Fin 2 → Fin J → ℝ)
    (uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d))
    (TCurr TPrev : Fin 2 → Fin J → ℝ) :
    0 ≤ convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev :=
  le_max_of_le_left <| le_max_of_le_left <| weightedRelChange_nonneg ω _ _

/-- Each species density relative change is bounded above by `convergenceMonitor`. -/
theorem weightedRelChange_rho_le_convergenceMonitor {J d : ℕ} (ω : Fin J → ℝ)
    (ρCurr ρPrev : Fin 2 → Fin J → ℝ)
    (uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d))
    (TCurr TPrev : Fin 2 → Fin J → ℝ) (s : Fin 2) :
    weightedRelChange ω (ρCurr s) (ρPrev s) ≤
      convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev := by
  fin_cases s <;> simp [convergenceMonitor_def]

/-- Each species velocity relative change is bounded above by `convergenceMonitor`. -/
theorem weightedRelChange_vel_le_convergenceMonitor {J d : ℕ} (ω : Fin J → ℝ)
    (ρCurr ρPrev : Fin 2 → Fin J → ℝ)
    (uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d))
    (TCurr TPrev : Fin 2 → Fin J → ℝ) (s : Fin 2) :
    weightedRelChange ω (uCurr s) (uPrev s) ≤
      convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev := by
  fin_cases s <;> simp [convergenceMonitor_def]

/-- Each species temperature relative change is bounded above by `convergenceMonitor`. -/
theorem weightedRelChange_temp_le_convergenceMonitor {J d : ℕ} (ω : Fin J → ℝ)
    (ρCurr ρPrev : Fin 2 → Fin J → ℝ)
    (uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d))
    (TCurr TPrev : Fin 2 → Fin J → ℝ) (s : Fin 2) :
    weightedRelChange ω (TCurr s) (TPrev s) ≤
      convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev := by
  fin_cases s <;> simp [convergenceMonitor_def]

/-- Under nonnegative weights and nonzero reference norms for all six monitored fields,
`convergenceMonitor = 0` iff all six field pairs agree at every positive-weight cubature point. -/
theorem convergenceMonitor_eq_zero_iff {J d : ℕ} {ω : Fin J → ℝ} (hω : ∀ j, 0 ≤ ω j)
    {ρCurr ρPrev : Fin 2 → Fin J → ℝ}
    {uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d)}
    {TCurr TPrev : Fin 2 → Fin J → ℝ}
    (hρ : ∀ s, ∃ j, 0 < ω j ∧ ρPrev s j ≠ 0)
    (hu : ∀ s, ∃ j, 0 < ω j ∧ uPrev s j ≠ 0)
    (hT : ∀ s, ∃ j, 0 < ω j ∧ TPrev s j ≠ 0) :
    convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev = 0 ↔
      ∀ s j, 0 < ω j → ρCurr s j = ρPrev s j ∧ uCurr s j = uPrev s j ∧ TCurr s j = TPrev s j := by
  have hnonneg : ∀ (s : Fin 2),
      0 ≤ weightedRelChange ω (ρCurr s) (ρPrev s) ∧
      0 ≤ weightedRelChange ω (uCurr s) (uPrev s) ∧
      0 ≤ weightedRelChange ω (TCurr s) (TPrev s) := fun s ↦
    ⟨weightedRelChange_nonneg ω _ _, weightedRelChange_nonneg ω _ _,
      weightedRelChange_nonneg ω _ _⟩
  constructor
  · intro h s j hj
    have h0 : ∀ s,
        weightedRelChange ω (ρCurr s) (ρPrev s) = 0 ∧
        weightedRelChange ω (uCurr s) (uPrev s) = 0 ∧
        weightedRelChange ω (TCurr s) (TPrev s) = 0 := fun s ↦ by
      refine ⟨le_antisymm ?_ (hnonneg s).1, le_antisymm ?_ (hnonneg s).2.1,
        le_antisymm ?_ (hnonneg s).2.2⟩
      · exact (weightedRelChange_rho_le_convergenceMonitor
          ω ρCurr ρPrev uCurr uPrev TCurr TPrev s).trans_eq h
      · exact (weightedRelChange_vel_le_convergenceMonitor
          ω ρCurr ρPrev uCurr uPrev TCurr TPrev s).trans_eq h
      · exact (weightedRelChange_temp_le_convergenceMonitor
          ω ρCurr ρPrev uCurr uPrev TCurr TPrev s).trans_eq h
    rcases h0 s with ⟨hr, hv, ht⟩
    exact ⟨(weightedRelChange_eq_zero_iff hω (hρ s)).mp hr j hj,
      (weightedRelChange_eq_zero_iff hω (hu s)).mp hv j hj,
      (weightedRelChange_eq_zero_iff hω (hT s)).mp ht j hj⟩
  · intro h
    have h0 : ∀ s,
        weightedRelChange ω (ρCurr s) (ρPrev s) = 0 ∧
        weightedRelChange ω (uCurr s) (uPrev s) = 0 ∧
        weightedRelChange ω (TCurr s) (TPrev s) = 0 := fun s ↦
      ⟨(weightedRelChange_eq_zero_iff hω (hρ s)).mpr (fun j hj ↦ (h s j hj).1),
        (weightedRelChange_eq_zero_iff hω (hu s)).mpr (fun j hj ↦ (h s j hj).2.1),
        (weightedRelChange_eq_zero_iff hω (hT s)).mpr (fun j hj ↦ (h s j hj).2.2)⟩
    rcases h0 0 with ⟨hr0, hv0, ht0⟩
    rcases h0 1 with ⟨hr1, hv1, ht1⟩
    simp [convergenceMonitor_def, hr0, hv0, ht0, hr1, hv1, ht1]

/-- For strictly positive weights and nonzero reference norms, `convergenceMonitor = 0` iff
`ρCurr = ρPrev`, `uCurr = uPrev`, and `TCurr = TPrev`. -/
theorem convergenceMonitor_eq_zero_iff_of_pos {J d : ℕ} {ω : Fin J → ℝ} (hω : ∀ j, 0 < ω j)
    {ρCurr ρPrev : Fin 2 → Fin J → ℝ}
    {uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d)}
    {TCurr TPrev : Fin 2 → Fin J → ℝ}
    (hρ : ∀ s, ∃ j, ρPrev s j ≠ 0)
    (hu : ∀ s, ∃ j, uPrev s j ≠ 0)
    (hT : ∀ s, ∃ j, TPrev s j ≠ 0) :
    convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev = 0 ↔
      ρCurr = ρPrev ∧ uCurr = uPrev ∧ TCurr = TPrev := by
  have hω0 : ∀ j, 0 ≤ ω j := fun j ↦ (hω j).le
  have hρ' : ∀ s, ∃ j, 0 < ω j ∧ ρPrev s j ≠ 0 := fun s ↦ let ⟨j, hj⟩ := hρ s; ⟨j, hω j, hj⟩
  have hu' : ∀ s, ∃ j, 0 < ω j ∧ uPrev s j ≠ 0 := fun s ↦ let ⟨j, hj⟩ := hu s; ⟨j, hω j, hj⟩
  have hT' : ∀ s, ∃ j, 0 < ω j ∧ TPrev s j ≠ 0 := fun s ↦ let ⟨j, hj⟩ := hT s; ⟨j, hω j, hj⟩
  rw [convergenceMonitor_eq_zero_iff hω0 hρ' hu' hT']
  constructor
  · intro h
    refine ⟨funext fun s ↦ funext fun j ↦ (h s j (hω j)).1,
      funext fun s ↦ funext fun j ↦ (h s j (hω j)).2.1,
      funext fun s ↦ funext fun j ↦ (h s j (hω j)).2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩ _ _ _
    exact ⟨rfl, rfl, rfl⟩

/-- Uniform positive weight scaling `c • ω` (`0 < c`) leaves `convergenceMonitor` invariant. -/
theorem convergenceMonitor_smul_weights {J d : ℕ} (ω : Fin J → ℝ) {c : ℝ} (hc : 0 < c)
    (ρCurr ρPrev : Fin 2 → Fin J → ℝ)
    (uCurr uPrev : Fin 2 → Fin J → EuclideanSpace ℝ (Fin d))
    (TCurr TPrev : Fin 2 → Fin J → ℝ) :
    convergenceMonitor (c • ω) ρCurr ρPrev uCurr uPrev TCurr TPrev =
      convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev := by
  simp [convergenceMonitor_def, weightedRelChange_smul_weights ω hc]

/-- Fixed-scale normalization factor `N_Q = S_Q * (∑ j, ω j)^{1/2}` for `E_2(Q)`. -/
def fixedScaleNormFactor {J : ℕ} (S : ℝ) (ω : Fin J → ℝ) : ℝ :=
  S * √(∑ j, ω j)

theorem fixedScaleNormFactor_def {J : ℕ} (S : ℝ) (ω : Fin J → ℝ) :
    fixedScaleNormFactor S ω = S * √(∑ j, ω j) :=
  rfl

/-- `fixedScaleNormFactor S ω` is strictly positive when `0 < S`, weights are nonnegative, and
at least one weight is positive. -/
theorem fixedScaleNormFactor_pos {J : ℕ} {S : ℝ} (hS : 0 < S) {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) (hpos : ∃ j, 0 < ω j) :
    0 < fixedScaleNormFactor S ω := by
  rcases hpos with ⟨j₀, hj₀⟩
  have hsum : 0 < ∑ j, ω j := Finset.sum_pos' (fun j _ ↦ hω j) ⟨j₀, Finset.mem_univ _, hj₀⟩
  exact mul_pos hS (Real.sqrt_pos.mpr hsum)

/-- Relative-error normalization factor `N_Q = (∑ j, ω j * ‖qRef j‖^2)^{1/2}` for `E_2(Q)`. -/
def relativeNormFactor {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (qRef : Fin J → α) : ℝ :=
  √(weightedL2NormSq ω qRef)

theorem relativeNormFactor_def {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (qRef : Fin J → α) :
    relativeNormFactor ω qRef = √(weightedL2NormSq ω qRef) :=
  rfl

/-- `relativeNormFactor` is nonnegative. -/
theorem relativeNormFactor_nonneg {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (qRef : Fin J → α) :
    0 ≤ relativeNormFactor ω qRef :=
  Real.sqrt_nonneg _

/-- `relativeNormFactor` is strictly positive when weights are nonnegative and `qRef` is nonzero
at some positive-weight point. -/
theorem relativeNormFactor_pos {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) {qRef : Fin J → α} (hden : ∃ j, 0 < ω j ∧ qRef j ≠ 0) :
    0 < relativeNormFactor ω qRef :=
  Real.sqrt_pos.mpr (weightedL2NormSq_pos hω hden)

/-- Normalized weighted `L₂` error `E_2(Q) = [∑ j, ω j * ‖q j - qRef j‖^2]^{1/2} / N`. -/
def normalizedL2Error {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (q qRef : Fin J → α) (N : ℝ) : ℝ :=
  √(∑ j, ω j * ‖q j - qRef j‖ ^ 2) / N

theorem normalizedL2Error_def {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (q qRef : Fin J → α) (N : ℝ) :
    normalizedL2Error ω q qRef N = √(∑ j, ω j * ‖q j - qRef j‖ ^ 2) / N :=
  rfl

theorem normalizedL2Error_eq_sqrt_weightedL2NormSq {J : ℕ} {α : Type*} [NormedAddCommGroup α]
    (ω : Fin J → ℝ) (q qRef : Fin J → α) (N : ℝ) :
    normalizedL2Error ω q qRef N = √(weightedL2NormSq ω (q - qRef)) / N :=
  rfl

@[simp, grind =]
theorem normalizedL2Error_self {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (q : Fin J → α) (N : ℝ) :
    normalizedL2Error ω q q N = 0 := by
  simp [normalizedL2Error_def]

/-- Choosing `N = relativeNormFactor ω qPrev` in `normalizedL2Error` recovers `weightedRelChange`.
-/
theorem normalizedL2Error_relativeNormFactor_eq_weightedRelChange {J : ℕ} {α : Type*}
    [NormedAddCommGroup α] (ω : Fin J → ℝ) (qCurr qPrev : Fin J → α) :
    normalizedL2Error ω qCurr qPrev (relativeNormFactor ω qPrev) =
      weightedRelChange ω qCurr qPrev :=
  rfl

/-- Symmetry of `normalizedL2Error` in `q` and `qRef`. -/
theorem normalizedL2Error_symm {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (q₁ q₂ : Fin J → α) (N : ℝ) :
    normalizedL2Error ω q₁ q₂ N = normalizedL2Error ω q₂ q₁ N := by
  simp only [normalizedL2Error_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sub_rev]

/-- For `0 < N`, `normalizedL2Error` is nonnegative. -/
theorem normalizedL2Error_nonneg {J : ℕ} {α : Type*} [NormedAddCommGroup α] (ω : Fin J → ℝ)
    (q qRef : Fin J → α) {N : ℝ} (hN : 0 < N) :
    0 ≤ normalizedL2Error ω q qRef N :=
  div_nonneg (Real.sqrt_nonneg _) hN.le

/-- For strictly positive weights and `0 < N`, `normalizedL2Error ω q qRef N = 0` iff `q = qRef`.
-/
theorem normalizedL2Error_eq_zero_iff {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 < ω j) (q qRef : Fin J → α) {N : ℝ} (hN : 0 < N) :
    normalizedL2Error ω q qRef N = 0 ↔ q = qRef := by
  have hω0 : ∀ j, 0 ≤ ω j := fun j ↦ (hω j).le
  rw [normalizedL2Error_eq_sqrt_weightedL2NormSq, div_eq_zero_iff, or_iff_left hN.ne',
    Real.sqrt_eq_zero (weightedL2NormSq_nonneg hω0 _), weightedL2NormSq_eq_zero_iff hω0]
  constructor
  · intro h
    ext j
    exact sub_eq_zero.mp (h j (hω j))
  · rintro rfl j _
    simp

/-- Triangle inequality for `normalizedL2Error` under nonnegative weights and `0 < N`. -/
theorem normalizedL2Error_triangle {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) (q₁ q₂ q₃ : Fin J → α) {N : ℝ} (hN : 0 < N) :
    normalizedL2Error ω q₁ q₃ N ≤
      normalizedL2Error ω q₁ q₂ N + normalizedL2Error ω q₂ q₃ N := by
  have hsplit : q₁ - q₃ = (q₁ - q₂) + (q₂ - q₃) := by
    ext j
    simp
  rw [normalizedL2Error_eq_sqrt_weightedL2NormSq, normalizedL2Error_eq_sqrt_weightedL2NormSq,
    normalizedL2Error_eq_sqrt_weightedL2NormSq, ← add_div, hsplit]
  exact div_le_div_of_nonneg_right (sqrt_weightedL2NormSq_add_le hω _ _) hN.le

/-- Subadditivity under difference for `normalizedL2Error` under nonnegative weights and `0 < N`.
-/
theorem normalizedL2Error_sub_le {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) (q₁ q₂ r₁ r₂ : Fin J → α) {N : ℝ} (hN : 0 < N) :
    normalizedL2Error ω (q₁ - q₂) (r₁ - r₂) N ≤
      normalizedL2Error ω q₁ r₁ N + normalizedL2Error ω q₂ r₂ N := by
  have hsplit : (q₁ - q₂) - (r₁ - r₂) = (q₁ - r₁) + (r₂ - q₂) := by
    ext j
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  rw [normalizedL2Error_eq_sqrt_weightedL2NormSq, normalizedL2Error_eq_sqrt_weightedL2NormSq,
    normalizedL2Error_eq_sqrt_weightedL2NormSq, ← add_div, hsplit]
  have hnorm_rev : weightedL2NormSq ω (r₂ - q₂) = weightedL2NormSq ω (q₂ - r₂) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [norm_sub_rev]
  calc
    √(weightedL2NormSq ω ((q₁ - r₁) + (r₂ - q₂))) / N
        ≤ (√(weightedL2NormSq ω (q₁ - r₁)) + √(weightedL2NormSq ω (r₂ - q₂))) / N :=
          div_le_div_of_nonneg_right (sqrt_weightedL2NormSq_add_le hω _ _) hN.le
    _ = (√(weightedL2NormSq ω (q₁ - r₁)) + √(weightedL2NormSq ω (q₂ - r₂))) / N := by
          rw [hnorm_rev]

/-- Reverse triangle inequality for `normalizedL2Error` under nonnegative weights and `0 < N`. -/
theorem abs_normalizedL2Error_sub_le {J : ℕ} {α : Type*} [NormedAddCommGroup α] {ω : Fin J → ℝ}
    (hω : ∀ j, 0 ≤ ω j) (q₁ q₂ qRef : Fin J → α) {N : ℝ} (hN : 0 < N) :
    |normalizedL2Error ω q₁ qRef N - normalizedL2Error ω q₂ qRef N| ≤
      normalizedL2Error ω q₁ q₂ N := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [normalizedL2Error_triangle hω q₁ q₂ qRef hN]
  · have htri := normalizedL2Error_triangle hω q₂ q₁ qRef hN
    rw [normalizedL2Error_symm ω q₂ q₁ N] at htri
    linarith

/-- Scaling invariance of the relative `L₂` error under nonzero scalar multiplication `c • ·`. -/
theorem normalizedL2Error_relative_smul {J : ℕ} {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] (ω : Fin J → ℝ) (q qRef : Fin J → α) {c : ℝ} (hc : c ≠ 0) :
    normalizedL2Error ω (c • q) (c • qRef) (relativeNormFactor ω (c • qRef)) =
      normalizedL2Error ω q qRef (relativeNormFactor ω qRef) := by
  have hsub : c • q - c • qRef = c • (q - qRef) := by
    ext j
    simp [smul_sub]
  rw [normalizedL2Error_eq_sqrt_weightedL2NormSq, normalizedL2Error_eq_sqrt_weightedL2NormSq,
    relativeNormFactor_def, relativeNormFactor_def, hsub, weightedL2NormSq_smul,
    weightedL2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

/-- Fixed-scale normalized `L₂` error is invariant under uniform positive weight scaling `c • ω`.
-/
theorem normalizedL2Error_fixedScale_smul_weights {J : ℕ} {α : Type*} [NormedAddCommGroup α]
    (ω : Fin J → ℝ) (q qRef : Fin J → α) {S c : ℝ} (hc : 0 < c) :
    normalizedL2Error (c • ω) q qRef (fixedScaleNormFactor S (c • ω)) =
      normalizedL2Error ω q qRef (fixedScaleNormFactor S ω) := by
  have hsum_smul : ∑ j, (c • ω) j = c * ∑ j, ω j := by
    simp [Finset.mul_sum]
  rw [normalizedL2Error_eq_sqrt_weightedL2NormSq, normalizedL2Error_eq_sqrt_weightedL2NormSq,
    fixedScaleNormFactor_def, fixedScaleNormFactor_def, weightedL2NormSq_smul_weights, hsum_smul,
    Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
  calc
    (√c * √(weightedL2NormSq ω (q - qRef))) / (S * (√c * √(∑ j, ω j)))
        = (√c * √(weightedL2NormSq ω (q - qRef))) / (√c * (S * √(∑ j, ω j))) := by ring
    _ = √(weightedL2NormSq ω (q - qRef)) / (S * √(∑ j, ω j)) :=
          mul_div_mul_left _ _ (Real.sqrt_pos.mpr hc).ne'

end ConvergenceAndErrorMetrics

section NormalShockAndParameters

/-- Mixture mean molecular mass `m_mix = m₁ * χ₁ + m₂ * χ₂`. -/
def mixtureMeanMass (m₁ m₂ χ₁ χ₂ : ℝ) : ℝ := m₁ * χ₁ + m₂ * χ₂

theorem mixtureMeanMass_def (m₁ m₂ χ₁ χ₂ : ℝ) :
    mixtureMeanMass m₁ m₂ χ₁ χ₂ = m₁ * χ₁ + m₂ * χ₂ :=
  rfl

/-- `mixtureMeanMass` is positive when both species masses are positive and both mole fractions are
nonnegative with positive sum. -/
theorem mixtureMeanMass_pos {m₁ m₂ χ₁ χ₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hχ₁ : 0 ≤ χ₁) (hχ₂ : 0 ≤ χ₂) (hsum : 0 < χ₁ + χ₂) :
    0 < mixtureMeanMass m₁ m₂ χ₁ χ₂ := by
  rw [mixtureMeanMass_def]
  rcases eq_or_lt_of_le hχ₁ with h0 | hpos
  · have hχ₂pos : 0 < χ₂ := by linarith
    nlinarith [mul_pos hm₂ hχ₂pos]
  · nlinarith [mul_pos hm₁ hpos, mul_nonneg hm₂.le hχ₂]

/-- In the equal-species single-gas limit `β_m = β_n = 1` (as in the lid-driven cavity),
the mixture mean mass reduces to `m₁`. -/
theorem mixtureMeanMass_eq_self_of_single_gas {m₁ m₂ n₁ n₂ : ℝ}
    (hm : massRatio m₁ m₂ = 1) (hn : densityRatio n₁ n₂ = 1) :
    mixtureMeanMass m₁ m₂ (moleFraction n₁ n₂ 0) (moleFraction n₁ n₂ 1) = m₁ := by
  rw [massRatio_def] at hm
  have hm₁ : m₁ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hm
    norm_num at hm
  have hm₂ : m₂ = m₁ := (div_eq_one_iff_eq hm₁).mp hm
  obtain ⟨hχ₀, hχ₁⟩ := moleFraction_equal hn
  rw [mixtureMeanMass_def, hm₂, hχ₀, hχ₁]
  ring

/-- Upstream mixture sound speed `v_s = √(5 * k_B * T_u / (3 * m_mix))`. -/
def mixtureSoundSpeed (kB T_u mMix : ℝ) : ℝ := √(5 * kB * T_u / (3 * mMix))

theorem mixtureSoundSpeed_def (kB T_u mMix : ℝ) :
    mixtureSoundSpeed kB T_u mMix = √(5 * kB * T_u / (3 * mMix)) :=
  rfl

/-- `mixtureSoundSpeed` is strictly positive for positive `k_B`, `T_u`, `m_mix`. -/
theorem mixtureSoundSpeed_pos {kB T_u mMix : ℝ} (hkB : 0 < kB) (hT : 0 < T_u) (hm : 0 < mMix) :
    0 < mixtureSoundSpeed kB T_u mMix :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of `mixtureSoundSpeed` for nonnegative `k_B`, `T_u` and positive `m_mix`. -/
theorem mixtureSoundSpeed_sq {kB T_u mMix : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T_u) (hm : 0 < mMix) :
    mixtureSoundSpeed kB T_u mMix ^ 2 = 5 * kB * T_u / (3 * mMix) :=
  Real.sq_sqrt (by positivity)

/-- Upstream Mach number `Ma = u_u / v_s`. -/
def machNumber (u_u v_s : ℝ) : ℝ := u_u / v_s

theorem machNumber_def (u_u v_s : ℝ) : machNumber u_u v_s = u_u / v_s := rfl

/-- `machNumber` is strictly positive when `0 < u_u` and `0 < v_s`. -/
theorem machNumber_pos {u_u v_s : ℝ} (hu : 0 < u_u) (hv : 0 < v_s) : 0 < machNumber u_u v_s :=
  div_pos hu hv

/-- Ideal-gas ratio `p / ρ = k_B * T_u / m_mix` equals `(3 / 5) * v_s^2 = (3 / 5) * u_u^2 / Ma^2`
when `v_s = mixtureSoundSpeed k_B T_u m_mix` and `Ma = machNumber u_u v_s`. -/
theorem idealGas_pressure_div_density_eq {kB T_u mMix u_u : ℝ} (hkB : 0 < kB) (hT : 0 < T_u)
    (hm : 0 < mMix) (hu : 0 < u_u) :
    kB * T_u / mMix =
      3 / 5 * mixtureSoundSpeed kB T_u mMix ^ 2 ∧
    3 / 5 * mixtureSoundSpeed kB T_u mMix ^ 2 =
      3 / 5 * u_u ^ 2 / machNumber u_u (mixtureSoundSpeed kB T_u mMix) ^ 2 := by
  have hsq : mixtureSoundSpeed kB T_u mMix ^ 2 = 5 * kB * T_u / (3 * mMix) :=
    mixtureSoundSpeed_sq hkB.le hT.le hm
  have hvpos : 0 < mixtureSoundSpeed kB T_u mMix := mixtureSoundSpeed_pos hkB hT hm
  have hvne : mixtureSoundSpeed kB T_u mMix ≠ 0 := hvpos.ne'
  have hune : u_u ≠ 0 := hu.ne'
  constructor
  · rw [hsq]
    field_simp
  · rw [machNumber_def, div_pow]
    field_simp

/-- Classical Rankine–Hugoniot downstream velocity
`u_d = u_u * ((γ - 1) * Ma^2 + 2) / ((γ + 1) * Ma^2)`. -/
def rankineHugoniotVelocity (γ ma u_u : ℝ) : ℝ :=
  u_u * (((γ - 1) * ma ^ 2 + 2) / ((γ + 1) * ma ^ 2))

theorem rankineHugoniotVelocity_def (γ ma u_u : ℝ) :
    rankineHugoniotVelocity γ ma u_u = u_u * (((γ - 1) * ma ^ 2 + 2) / ((γ + 1) * ma ^ 2)) :=
  rfl

/-- Monatomic specialization (`γ = 5 / 3`) of the Rankine–Hugoniot downstream velocity:
`u_d = u_u * (Ma^2 + 3) / (4 * Ma^2)`. -/
theorem rankineHugoniotVelocity_monatomic (ma u_u : ℝ) :
    rankineHugoniotVelocity (5 / 3) ma u_u = u_u * (ma ^ 2 + 3) / (4 * ma ^ 2) := by
  rw [rankineHugoniotVelocity_def]
  ring

/-- Classical Rankine–Hugoniot downstream temperature
`T_d = T_u * ((2 * γ * Ma^2 - (γ - 1)) * ((γ - 1) * Ma^2 + 2)) / ((γ + 1)^2 * Ma^2)`. -/
def rankineHugoniotTemperature (γ ma T_u : ℝ) : ℝ :=
  T_u * (((2 * γ * ma ^ 2 - (γ - 1)) * ((γ - 1) * ma ^ 2 + 2)) / ((γ + 1) ^ 2 * ma ^ 2))

theorem rankineHugoniotTemperature_def (γ ma T_u : ℝ) :
    rankineHugoniotTemperature γ ma T_u =
      T_u * (((2 * γ * ma ^ 2 - (γ - 1)) * ((γ - 1) * ma ^ 2 + 2)) / ((γ + 1) ^ 2 * ma ^ 2)) :=
  rfl

/-- Monatomic specialization (`γ = 5 / 3`) of the Rankine–Hugoniot downstream temperature:
`T_d = T_u * (5 * Ma^2 - 1) * (Ma^2 + 3) / (16 * Ma^2)`. -/
theorem rankineHugoniotTemperature_monatomic (ma T_u : ℝ) :
    rankineHugoniotTemperature (5 / 3) ma T_u =
      T_u * (5 * ma ^ 2 - 1) * (ma ^ 2 + 3) / (16 * ma ^ 2) := by
  rw [rankineHugoniotTemperature_def]
  ring

/-- Classical Rankine–Hugoniot downstream mass density `ρ_d = ρ_u * u_u / u_d`. -/
def rankineHugoniotDensity (γ ma ρ_u u_u : ℝ) : ℝ :=
  ρ_u * u_u / rankineHugoniotVelocity γ ma u_u

theorem rankineHugoniotDensity_def (γ ma ρ_u u_u : ℝ) :
    rankineHugoniotDensity γ ma ρ_u u_u = ρ_u * u_u / rankineHugoniotVelocity γ ma u_u :=
  rfl

/-- Monatomic specialization (`γ = 5 / 3`) of the Rankine–Hugoniot downstream mass density for
`u_u ≠ 0` and `Ma ≠ 0`: `ρ_d = ρ_u * (4 * Ma^2) / (Ma^2 + 3)`. -/
theorem rankineHugoniotDensity_monatomic (ρ_u : ℝ) {ma u_u : ℝ} (hma : ma ≠ 0) (hu : u_u ≠ 0) :
    rankineHugoniotDensity (5 / 3) ma ρ_u u_u = ρ_u * (4 * ma ^ 2) / (ma ^ 2 + 3) := by
  rw [rankineHugoniotDensity_def, rankineHugoniotVelocity_monatomic]
  have hpos : ma ^ 2 + 3 ≠ 0 := by positivity
  field_simp

/-- Exact mass conservation `ρ_d * u_d = ρ_u * u_u` for the monatomic (`γ = 5 / 3`)
Rankine–Hugoniot downstream state. -/
theorem rankineHugoniot_mass_conservation (ρ_u : ℝ) {ma u_u : ℝ} (hma : ma ≠ 0) (hu : u_u ≠ 0) :
    rankineHugoniotDensity (5 / 3) ma ρ_u u_u * rankineHugoniotVelocity (5 / 3) ma u_u =
      ρ_u * u_u := by
  rw [rankineHugoniotDensity_def]
  have hud : rankineHugoniotVelocity (5 / 3) ma u_u ≠ 0 := by
    rw [rankineHugoniotVelocity_monatomic]
    have h1 : ma ^ 2 + 3 ≠ 0 := by positivity
    have h2 : 4 * ma ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hma)
    exact div_ne_zero (mul_ne_zero hu h1) h2
  exact div_mul_cancel₀ _ hud

/-- Algebraic momentum and total-enthalpy conservation stated directly in terms of
`p / ρ = (3 / 5) * u_u^2 / Ma^2` for any positive `ρ_u, u_u, T_u, Ma`. -/
theorem rankineHugoniot_momentum_and_enthalpy_of_mach {ρ_u u_u T_u ma : ℝ}
    (hρ : 0 < ρ_u) (hu : 0 < u_u) (hT : 0 < T_u) (hma : 0 < ma) :
    rankineHugoniotDensity (5 / 3) ma ρ_u u_u *
        rankineHugoniotVelocity (5 / 3) ma u_u ^ 2 +
      3 / 5 * rankineHugoniotDensity (5 / 3) ma ρ_u u_u *
        (rankineHugoniotTemperature (5 / 3) ma T_u / T_u) * u_u ^ 2 / ma ^ 2 =
      ρ_u * u_u ^ 2 + 3 / 5 * ρ_u * u_u ^ 2 / ma ^ 2 ∧
    5 / 2 * ((3 / 5 * rankineHugoniotDensity (5 / 3) ma ρ_u u_u *
        (rankineHugoniotTemperature (5 / 3) ma T_u / T_u) * u_u ^ 2 / ma ^ 2) /
        rankineHugoniotDensity (5 / 3) ma ρ_u u_u) +
      1 / 2 * rankineHugoniotVelocity (5 / 3) ma u_u ^ 2 =
      5 / 2 * ((3 / 5 * ρ_u * u_u ^ 2 / ma ^ 2) / ρ_u) + 1 / 2 * u_u ^ 2 := by
  have hma_ne : ma ≠ 0 := hma.ne'
  have hu_ne : u_u ≠ 0 := hu.ne'
  have hρ_ne : ρ_u ≠ 0 := hρ.ne'
  have hT_ne : T_u ≠ 0 := hT.ne'
  have hρd_pos : 0 < rankineHugoniotDensity (5 / 3) ma ρ_u u_u := by
    rw [rankineHugoniotDensity_monatomic ρ_u hma_ne hu_ne]
    positivity
  have hρd_ne : rankineHugoniotDensity (5 / 3) ma ρ_u u_u ≠ 0 := hρd_pos.ne'
  have hsum_ne : ma ^ 2 + 3 ≠ 0 := by positivity
  constructor
  · rw [rankineHugoniotVelocity_monatomic, rankineHugoniotTemperature_monatomic,
      rankineHugoniotDensity_monatomic ρ_u hma_ne hu_ne]
    field_simp
    ring
  · rw [rankineHugoniotVelocity_monatomic, rankineHugoniotTemperature_monatomic,
      rankineHugoniotDensity_monatomic ρ_u hma_ne hu_ne]
    field_simp
    ring

/-- Exact momentum conservation `ρ_d * u_d^2 + p_d = ρ_u * u_u^2 + p_u` for the monatomic
(`γ = 5 / 3`) Rankine–Hugoniot jump, with ideal-gas mixture pressure `p = ρ * (k_B * T / m_mix)`
and `Ma = u_u / v_s` where `v_s = √(5 * k_B * T_u / (3 * m_mix))`. -/
theorem rankineHugoniot_momentum_conservation {ρ_u u_u T_u kB mMix : ℝ}
    (hρ : 0 < ρ_u) (hu : 0 < u_u) (hT : 0 < T_u) (hkB : 0 < kB) (hm : 0 < mMix) :
    rankineHugoniotDensity (5 / 3) (machNumber u_u (mixtureSoundSpeed kB T_u mMix)) ρ_u u_u *
        rankineHugoniotVelocity (5 / 3) (machNumber u_u (mixtureSoundSpeed kB T_u mMix)) u_u ^ 2 +
      rankineHugoniotDensity (5 / 3) (machNumber u_u (mixtureSoundSpeed kB T_u mMix)) ρ_u u_u *
        (kB * rankineHugoniotTemperature (5 / 3)
          (machNumber u_u (mixtureSoundSpeed kB T_u mMix)) T_u / mMix) =
      ρ_u * u_u ^ 2 + ρ_u * (kB * T_u / mMix) := by
  set ma := machNumber u_u (mixtureSoundSpeed kB T_u mMix)
  have hma_pos : 0 < ma := machNumber_pos hu (mixtureSoundSpeed_pos hkB hT hm)
  have hpr := idealGas_pressure_div_density_eq hkB hT hm hu
  have hkm : kB * T_u / mMix = 3 / 5 * u_u ^ 2 / ma ^ 2 := hpr.1.trans hpr.2
  have hT_ne : T_u ≠ 0 := hT.ne'
  have hmom := (rankineHugoniot_momentum_and_enthalpy_of_mach hρ hu hT hma_pos).1
  have hpd_eq :
      rankineHugoniotDensity (5 / 3) ma ρ_u u_u *
          (kB * rankineHugoniotTemperature (5 / 3) ma T_u / mMix) =
        3 / 5 * rankineHugoniotDensity (5 / 3) ma ρ_u u_u *
          (rankineHugoniotTemperature (5 / 3) ma T_u / T_u) * u_u ^ 2 / ma ^ 2 := by
    rw [show kB * rankineHugoniotTemperature (5 / 3) ma T_u / mMix =
        (rankineHugoniotTemperature (5 / 3) ma T_u / T_u) * (kB * T_u / mMix) by field_simp, hkm]
    ring
  have hpu_eq : ρ_u * (kB * T_u / mMix) = 3 / 5 * ρ_u * u_u ^ 2 / ma ^ 2 := by
    rw [hkm]
    ring
  simpa only [hpd_eq, hpu_eq] using hmom

/-- Exact total-enthalpy conservation
`(5 / 2) * (p_d / ρ_d) + (1 / 2) * u_d^2 = (5 / 2) * (p_u / ρ_u) + (1 / 2) * u_u^2`
for the monatomic (`γ = 5 / 3`) Rankine–Hugoniot jump, with `p = ρ * (k_B * T / m_mix)` and
`Ma = u_u / v_s`. -/
theorem rankineHugoniot_enthalpy_conservation {ρ_u u_u T_u kB mMix : ℝ}
    (hρ : 0 < ρ_u) (hu : 0 < u_u) (hT : 0 < T_u) (hkB : 0 < kB) (hm : 0 < mMix) :
    5 / 2 * ((rankineHugoniotDensity (5 / 3)
          (machNumber u_u (mixtureSoundSpeed kB T_u mMix)) ρ_u u_u *
        (kB * rankineHugoniotTemperature (5 / 3)
          (machNumber u_u (mixtureSoundSpeed kB T_u mMix)) T_u / mMix)) /
        rankineHugoniotDensity (5 / 3)
          (machNumber u_u (mixtureSoundSpeed kB T_u mMix)) ρ_u u_u) +
      1 / 2 * rankineHugoniotVelocity (5 / 3)
        (machNumber u_u (mixtureSoundSpeed kB T_u mMix)) u_u ^ 2 =
      5 / 2 * (ρ_u * (kB * T_u / mMix) / ρ_u) + 1 / 2 * u_u ^ 2 := by
  set ma := machNumber u_u (mixtureSoundSpeed kB T_u mMix)
  have hma_pos : 0 < ma := machNumber_pos hu (mixtureSoundSpeed_pos hkB hT hm)
  have hpr := idealGas_pressure_div_density_eq hkB hT hm hu
  have hkm : kB * T_u / mMix = 3 / 5 * u_u ^ 2 / ma ^ 2 := hpr.1.trans hpr.2
  have hT_ne : T_u ≠ 0 := hT.ne'
  have hent := (rankineHugoniot_momentum_and_enthalpy_of_mach hρ hu hT hma_pos).2
  have hpd_eq :
      rankineHugoniotDensity (5 / 3) ma ρ_u u_u *
          (kB * rankineHugoniotTemperature (5 / 3) ma T_u / mMix) =
        3 / 5 * rankineHugoniotDensity (5 / 3) ma ρ_u u_u *
          (rankineHugoniotTemperature (5 / 3) ma T_u / T_u) * u_u ^ 2 / ma ^ 2 := by
    rw [show kB * rankineHugoniotTemperature (5 / 3) ma T_u / mMix =
        (rankineHugoniotTemperature (5 / 3) ma T_u / T_u) * (kB * T_u / mMix) by field_simp, hkm]
    ring
  have hpu_eq : ρ_u * (kB * T_u / mMix) = 3 / 5 * ρ_u * u_u ^ 2 / ma ^ 2 := by
    rw [hkm]
    ring
  simpa only [hpd_eq, hpu_eq] using hent

/-- For supersonic upstream flow `1 < Ma`, the monatomic Rankine–Hugoniot jump strictly
decelerates, compresses, and heats the gas, and produces a subsonic downstream Mach number. -/
theorem rankineHugoniot_supersonic_jump_properties {ρ_u u_u T_u kB mMix : ℝ}
    (hρ : 0 < ρ_u) (hu : 0 < u_u) (hT : 0 < T_u) (hkB : 0 < kB) (hm : 0 < mMix)
    (hma_gt : 1 < machNumber u_u (mixtureSoundSpeed kB T_u mMix)) :
    let ma := machNumber u_u (mixtureSoundSpeed kB T_u mMix)
    (0 < rankineHugoniotVelocity (5 / 3) ma u_u ∧
      rankineHugoniotVelocity (5 / 3) ma u_u < u_u) ∧
    ρ_u < rankineHugoniotDensity (5 / 3) ma ρ_u u_u ∧
    T_u < rankineHugoniotTemperature (5 / 3) ma T_u ∧
    machNumber (rankineHugoniotVelocity (5 / 3) ma u_u)
      (mixtureSoundSpeed kB (rankineHugoniotTemperature (5 / 3) ma T_u) mMix) < 1 := by
  intro ma
  set u_d := rankineHugoniotVelocity (5 / 3) ma u_u
  set T_d := rankineHugoniotTemperature (5 / 3) ma T_u
  set ρ_d := rankineHugoniotDensity (5 / 3) ma ρ_u u_u
  have hma_pos : 0 < ma := lt_trans zero_lt_one hma_gt
  have hma_sq_gt : 1 < ma ^ 2 := by nlinarith
  have hud : u_d = u_u * (ma ^ 2 + 3) / (4 * ma ^ 2) :=
    rankineHugoniotVelocity_monatomic ma u_u
  have hTd : T_d = T_u * (5 * ma ^ 2 - 1) * (ma ^ 2 + 3) / (16 * ma ^ 2) :=
    rankineHugoniotTemperature_monatomic ma T_u
  have hρd : ρ_d = ρ_u * (4 * ma ^ 2) / (ma ^ 2 + 3) :=
    rankineHugoniotDensity_monatomic ρ_u hma_pos.ne' hu.ne'
  have hud_pos : 0 < u_d := by
    rw [hud]
    positivity
  have hud_lt : u_d < u_u := by
    rw [hud, div_lt_iff₀ (by positivity)]
    nlinarith
  have hρd_gt : ρ_u < ρ_d := by
    rw [hρd, lt_div_iff₀ (by positivity)]
    nlinarith
  have hTd_gt : T_u < T_d := by
    rw [hTd, lt_div_iff₀ (by positivity)]
    have hpoly : 16 * ma ^ 2 < (5 * ma ^ 2 - 1) * (ma ^ 2 + 3) := by nlinarith
    exact mul_lt_mul_of_pos_left hpoly hT |>.trans_eq (by ring)
  have hT_d_pos : 0 < T_d := lt_trans hT hTd_gt
  have hvs_d_pos : 0 < mixtureSoundSpeed kB T_d mMix := mixtureSoundSpeed_pos hkB hT_d_pos hm
  have hma_d_lt : machNumber u_d (mixtureSoundSpeed kB T_d mMix) < 1 := by
    rw [machNumber_def, div_lt_one hvs_d_pos, ← sq_lt_sq₀ hud_pos.le hvs_d_pos.le,
      mixtureSoundSpeed_sq hkB.le hT_d_pos.le hm]
    have hpr := idealGas_pressure_div_density_eq hkB hT hm hu
    have hkm : 5 * kB * T_u / (3 * mMix) = u_u ^ 2 / ma ^ 2 := by
      have hpr_eq := hpr.1.trans hpr.2
      calc
        5 * kB * T_u / (3 * mMix) = 5 / 3 * (kB * T_u / mMix) := by ring
        _ = 5 / 3 * (3 / 5 * u_u ^ 2 / ma ^ 2) := by rw [hpr_eq]
        _ = u_u ^ 2 / ma ^ 2 := by ring
    have hT_ne : T_u ≠ 0 := hT.ne'
    have hvs_d_sq : 5 * kB * T_d / (3 * mMix) =
        u_u ^ 2 * ((5 * ma ^ 2 - 1) * (ma ^ 2 + 3)) / (16 * ma ^ 4) := by
      calc
        5 * kB * T_d / (3 * mMix)
            = (5 * kB * T_u / (3 * mMix)) * (T_d / T_u) := by field_simp
        _ = (u_u ^ 2 / ma ^ 2) * (T_d / T_u) := by rw [hkm]
        _ = u_u ^ 2 * ((5 * ma ^ 2 - 1) * (ma ^ 2 + 3)) / (16 * ma ^ 4) := by
              rw [hTd]; field_simp
    rw [hvs_d_sq, hud, div_pow]
    have hu_sq : 0 < u_u ^ 2 := sq_pos_of_pos hu
    have hma4 : 0 < 16 * ma ^ 4 := by positivity
    rw [show (u_u * (ma ^ 2 + 3)) ^ 2 / (4 * ma ^ 2) ^ 2 =
        u_u ^ 2 * (ma ^ 2 + 3) ^ 2 / (16 * ma ^ 4) by ring]
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ hu_sq) hma4
    nlinarith
  exact ⟨⟨hud_pos, hud_lt⟩, hρd_gt, hTd_gt, hma_d_lt⟩

/-- Normal-shock 1D mesh degree-of-freedom count: `24` elements with `p = 2` gives `72` spatial
DOFs per species and molecular velocity. -/
theorem shock_1d_meshDofCount : meshDofCount 24 2 1 = 72 := by
  norm_num [meshDofCount_def, tensorDofCount_def]

/-- Rarefied 2D lid-driven cavity mesh DOF count (`Kn₁ = 10` and `Kn₁ = 0.075`): `4 × 4 = 16`
elements with `p = 3` gives `256` spatial DOFs. -/
theorem cavity_2d_rarefied_meshDofCount : meshDofCount 16 3 2 = 256 := by
  norm_num [meshDofCount_def, tensorDofCount_def]

/-- Near-continuum 2D lid-driven cavity mesh DOF count (`Re = 1000`): `6 × 6 = 36` elements with
`p = 4` gives `900` spatial DOFs. -/
theorem cavity_2d_continuum_meshDofCount : meshDofCount 36 4 2 = 900 := by
  norm_num [meshDofCount_def, tensorDofCount_def]

/-- Equal-DOF comparison between `Q₁` (`p = 1`) DG on a `16 × 16` mesh and finite volume (`p = 0`)
on a `32 × 32` mesh: both have `1024` spatial degrees of freedom. -/
theorem cavity_q1_fv_same_dofCount :
    meshDofCount (16 * 16) 1 2 = 1024 ∧ meshDofCount (32 * 32) 0 2 = 1024 := by
  norm_num [meshDofCount_def, tensorDofCount_def]

/-- The `16 × 16` `Q₁` DG mesh uses one quarter of the spatial degrees of freedom of the `64 × 64`
finite-volume mesh. -/
theorem cavity_q1_quarter_fv64_dofCount :
    4 * meshDofCount (16 * 16) 1 2 = meshDofCount (64 * 64) 0 2 := by
  norm_num [meshDofCount_def, tensorDofCount_def]

/-- Each 3D hexahedral element with `p = 2` has `27` nodal degrees of freedom. -/
theorem nozzle_3d_tensorDofCount : tensorDofCount 2 3 = 27 := by
  norm_num [tensorDofCount_def]

/-- The 3D nozzle mesh of `429` hexahedral elements with `p = 2` has `11583` spatial degrees of
freedom per species and molecular velocity. -/
theorem nozzle_3d_meshDofCount : meshDofCount 429 2 3 = 11583 := by
  norm_num [meshDofCount_def, tensorDofCount_def]

/-- Piecewise-linear meridional radius profile `nozzleRadius x` of the 3D converging–diverging
nozzle passing through `A(0, 0.5)`, `B(0.5, 0.5)`, `C(1, 0.25)`, and `D(3, 1)`. -/
def nozzleRadius (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 1 / 2
  else if x ≤ 1 then 3 / 4 - x / 2
  else 3 / 8 * x - 1 / 8

theorem nozzleRadius_def (x : ℝ) :
    nozzleRadius x =
      if x ≤ 1 / 2 then 1 / 2
      else if x ≤ 1 then 3 / 4 - x / 2
      else 3 / 8 * x - 1 / 8 :=
  rfl

/-- Nozzle inlet diameter at `x = 0` equals `1` (in units of `L₀`). -/
theorem nozzleRadius_inlet_diameter : 2 * nozzleRadius 0 = 1 := by
  rw [nozzleRadius_def]
  norm_num

/-- Nozzle radius at the junction `x = 0.5` equals `0.5`. -/
theorem nozzleRadius_corner_half : nozzleRadius (1 / 2) = 1 / 2 := by
  rw [nozzleRadius_def]
  norm_num

/-- Nozzle throat diameter at `x = 1` equals `0.5` (in units of `L₀`). -/
theorem nozzleRadius_throat_diameter : 2 * nozzleRadius 1 = 0.5 := by
  rw [nozzleRadius_def]
  norm_num

/-- Nozzle outlet diameter at `x = 3` equals `2` (in units of `L₀`). -/
theorem nozzleRadius_outlet_diameter : 2 * nozzleRadius 3 = 2 := by
  rw [nozzleRadius_def]
  norm_num

/-- The piecewise-linear nozzle radius profile is globally continuous on `ℝ`. -/
theorem continuous_nozzleRadius : Continuous nozzleRadius := by
  have hinner : Continuous fun x : ℝ ↦ if x ≤ 1 then 3 / 4 - x / 2 else 3 / 8 * x - 1 / 8 := by
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    intro a ha
    change a ∈ frontier (Set.Iic (1 : ℝ)) at ha
    rw [frontier_Iic, Set.mem_singleton_iff] at ha
    subst ha
    norm_num
  have houter : Continuous fun x : ℝ ↦
      if x ≤ 1 / 2 then (1 / 2 : ℝ)
      else if x ≤ 1 then 3 / 4 - x / 2
      else 3 / 8 * x - 1 / 8 := by
    refine Continuous.if ?_ continuous_const hinner
    intro a ha
    change a ∈ frontier (Set.Iic (1 / 2 : ℝ)) at ha
    rw [frontier_Iic, Set.mem_singleton_iff] at ha
    subst ha
    norm_num
  exact houter

/-- Continuity of the nozzle radius profile at the converging corner `x = 0.5`. -/
theorem continuousAt_nozzleRadius_half : ContinuousAt nozzleRadius (1 / 2) :=
  continuous_nozzleRadius.continuousAt

/-- Continuity of the nozzle radius profile at the throat corner `x = 1`. -/
theorem continuousAt_nozzleRadius_one : ContinuousAt nozzleRadius 1 :=
  continuous_nozzleRadius.continuousAt

/-- The nozzle throat `x = 1` attains the minimum radius `0.25` (`1 / 4 ≤ nozzleRadius x` for
all `x : ℝ`). -/
theorem nozzleRadius_throat_le (x : ℝ) : 1 / 4 ≤ nozzleRadius x := by
  rw [nozzleRadius_def]
  split_ifs with h1 h2 <;> linarith

/-- Along the nozzle `[0, 3]`, the radius is bounded above by the outlet radius `1`. -/
theorem nozzleRadius_le_outlet {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 3) : nozzleRadius x ≤ 1 := by
  rw [nozzleRadius_def]
  rcases hx with ⟨hx0, hx3⟩
  split_ifs with h1 h2 <;> linarith

end NormalShockAndParameters

section BenchmarkWitnesses

/-- Concrete normal-shock equimolar Maxwell-mixture (`β_m = 10`, `β_d = 1`, `χ₁ = 1/2`, `Ma = 5`)
verification of mixture mean mass, Rankine–Hugoniot jump ratios, and all three conservation laws.
-/
theorem normalShock_equimolar_ma5_witness :
    massRatio 1 10 = 10 ∧
      diameterRatio 1 1 = 1 ∧
      moleFraction (1 / 2) (1 / 2) 0 = 1 / 2 ∧
      mixtureMeanMass 1 10 (moleFraction (1 / 2) (1 / 2) 0) (moleFraction (1 / 2) (1 / 2) 1) =
        11 / 2 ∧
      machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2)) (mixtureSoundSpeed 1 1 (11 / 2)) = 5 ∧
      rankineHugoniotVelocity (5 / 3) 5 (5 * mixtureSoundSpeed 1 1 (11 / 2)) =
        7 / 25 * (5 * mixtureSoundSpeed 1 1 (11 / 2)) ∧
      rankineHugoniotTemperature (5 / 3) 5 1 = 217 / 25 ∧
      rankineHugoniotDensity (5 / 3) 5 1 (5 * mixtureSoundSpeed 1 1 (11 / 2)) = 25 / 7 ∧
      rankineHugoniotDensity (5 / 3) 5 1 (5 * mixtureSoundSpeed 1 1 (11 / 2)) *
        rankineHugoniotVelocity (5 / 3) 5 (5 * mixtureSoundSpeed 1 1 (11 / 2)) =
        1 * (5 * mixtureSoundSpeed 1 1 (11 / 2)) ∧
      rankineHugoniotDensity (5 / 3) (machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2))
          (mixtureSoundSpeed 1 1 (11 / 2))) 1 (5 * mixtureSoundSpeed 1 1 (11 / 2)) *
        rankineHugoniotVelocity (5 / 3) (machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2))
          (mixtureSoundSpeed 1 1 (11 / 2))) (5 * mixtureSoundSpeed 1 1 (11 / 2)) ^ 2 +
        rankineHugoniotDensity (5 / 3) (machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2))
          (mixtureSoundSpeed 1 1 (11 / 2))) 1 (5 * mixtureSoundSpeed 1 1 (11 / 2)) *
          (1 * rankineHugoniotTemperature (5 / 3) (machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2))
            (mixtureSoundSpeed 1 1 (11 / 2))) 1 / (11 / 2)) =
        1 * (5 * mixtureSoundSpeed 1 1 (11 / 2)) ^ 2 + 1 * (1 * 1 / (11 / 2)) ∧
      5 / 2 * ((rankineHugoniotDensity (5 / 3) (machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2))
            (mixtureSoundSpeed 1 1 (11 / 2))) 1 (5 * mixtureSoundSpeed 1 1 (11 / 2)) *
          (1 * rankineHugoniotTemperature (5 / 3) (machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2))
            (mixtureSoundSpeed 1 1 (11 / 2))) 1 / (11 / 2))) /
          rankineHugoniotDensity (5 / 3) (machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2))
            (mixtureSoundSpeed 1 1 (11 / 2))) 1 (5 * mixtureSoundSpeed 1 1 (11 / 2))) +
        1 / 2 * rankineHugoniotVelocity (5 / 3) (machNumber (5 * mixtureSoundSpeed 1 1 (11 / 2))
          (mixtureSoundSpeed 1 1 (11 / 2))) (5 * mixtureSoundSpeed 1 1 (11 / 2)) ^ 2 =
        5 / 2 * (1 * (1 * 1 / (11 / 2)) / 1) +
          1 / 2 * (5 * mixtureSoundSpeed 1 1 (11 / 2)) ^ 2 := by
  set mMix : ℝ := 11 / 2
  set v_s := mixtureSoundSpeed 1 1 mMix
  set u_u := 5 * v_s
  have hm_pos : 0 < mMix := by norm_num [mMix]
  have hvpos : 0 < v_s := mixtureSoundSpeed_pos (by norm_num) (by norm_num) hm_pos
  have hu_pos : 0 < u_u := by dsimp [u_u]; positivity
  have hma : machNumber u_u v_s = 5 := by
    dsimp [u_u]
    rw [machNumber_def]
    field_simp [hvpos.ne']
  have hud : rankineHugoniotVelocity (5 / 3) 5 u_u = 7 / 25 * u_u := by
    rw [rankineHugoniotVelocity_monatomic]
    ring
  have hTd : rankineHugoniotTemperature (5 / 3) 5 1 = 217 / 25 := by
    rw [rankineHugoniotTemperature_monatomic]
    norm_num
  have hρd : rankineHugoniotDensity (5 / 3) 5 1 u_u = 25 / 7 := by
    rw [rankineHugoniotDensity_monatomic _ (by norm_num) hu_pos.ne']
    norm_num
  refine ⟨?_, ?_, ?_, ?_, hma, hud, hTd, hρd, ?_, ?_, ?_⟩
  · norm_num [massRatio_def]
  · norm_num [diameterRatio_def]
  · norm_num [moleFraction_def]
  · norm_num [mixtureMeanMass_def, moleFraction_def]
  · exact rankineHugoniot_mass_conservation 1 (by norm_num) hu_pos.ne'
  · exact rankineHugoniot_momentum_conservation (by norm_num) hu_pos (by norm_num)
      (by norm_num) hm_pos
  · exact rankineHugoniot_enthalpy_conservation (by norm_num) hu_pos (by norm_num)
      (by norm_num) hm_pos

/-- Verification of the three upstream normal-shock mixture compositions `χ₁ = 0.1, 0.5, 0.9`
and their corresponding number-density ratios `β_n = 9, 1, 1/9` and mean masses under `β_m = 10`.
-/
theorem normalShock_compositions_witness :
    (moleFraction 1 9 0 = 0.1 ∧ densityRatio 1 9 = 9 ∧
      mixtureMeanMass 1 10 (moleFraction 1 9 0) (moleFraction 1 9 1) = 9.1) ∧
    (moleFraction 5 5 0 = 0.5 ∧ densityRatio 5 5 = 1 ∧
      mixtureMeanMass 1 10 (moleFraction 5 5 0) (moleFraction 5 5 1) = 5.5) ∧
    (moleFraction 9 1 0 = 0.9 ∧ densityRatio 9 1 = 1 / 9 ∧
      mixtureMeanMass 1 10 (moleFraction 9 1 0) (moleFraction 9 1 1) = 1.9) := by
  norm_num [moleFraction_def, densityRatio_def, mixtureMeanMass_def]

/-- Concrete non-vacuity witness for the steady-state convergence monitor `convergenceMonitor` and
normalized `L₂` error `normalizedL2Error` using `2` cubature points in `d = 2` velocity
dimensions. -/
theorem convergenceMonitor_and_l2Error_witness :
    let ω : Fin 2 → ℝ := ![1, 1]
    let ρPrev : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let ρCurr : Fin 2 → Fin 2 → ℝ := fun s j ↦ if s = 0 ∧ j = 0 then 2 else 1
    let uPrev : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[1, 0]
    let uCurr : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) := uPrev
    let TPrev : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let TCurr : Fin 2 → Fin 2 → ℝ := TPrev
    0 < convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev ∧
      0 < normalizedL2Error ω (ρCurr 0) (ρPrev 0) (relativeNormFactor ω (ρPrev 0)) := by
  intro ω ρPrev ρCurr uPrev uCurr TPrev TCurr
  have hω : ∀ j, 0 < ω j := fun j ↦ by fin_cases j <;> norm_num [ω]
  have hω0 : ∀ j, 0 ≤ ω j := fun j ↦ (hω j).le
  have hden : ∃ j, 0 < ω j ∧ ρPrev 0 j ≠ 0 := ⟨0, hω 0, by norm_num [ρPrev]⟩
  have hrel_pos : 0 < weightedRelChange ω (ρCurr 0) (ρPrev 0) := by
    have hge := weightedRelChange_nonneg ω (ρCurr 0) (ρPrev 0)
    refine lt_of_le_of_ne hge (Ne.symm ?_)
    intro hzero
    have heq := (weightedRelChange_eq_zero_iff hω0 hden).mp hzero 0 (hω 0)
    norm_num [ρCurr, ρPrev] at heq
  refine ⟨lt_of_lt_of_le hrel_pos
    (weightedRelChange_rho_le_convergenceMonitor ω ρCurr ρPrev uCurr uPrev TCurr TPrev 0), ?_⟩
  rw [normalizedL2Error_relativeNormFactor_eq_weightedRelChange]
  exact hrel_pos

end BenchmarkWitnesses

end

end

end Papers.arxiv_2610_04880
