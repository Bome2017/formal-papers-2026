module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianlong Lu, "The Type-I Seesaw as a
   Relativistic Fermionic Proximity Effect: Spectral Moments, EFT Consistency, and
   Sterile-Sector Reconstruction", arXiv:2609.00888 (v1), https://arxiv.org/abs/2609.00888.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00888.Kernel
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Energy Expansion and Spectral Moment Towers

This module formalizes Section 4 (`eq:Amoments`--`eq:Bcovariant`), Section 1--2 leading matching
(`eq:seesaw-matrix`--`eq:seesaw-formula`, `eq:leadingmatching`), and Appendix B (`eq:momentcov`)
of `arXiv:2609.00888v1`:

1. **Anomalous and normal moment towers**: `anomalousMoment M Y n`
   (`A_n = ∑_i y_i y_iᵀ / M_i^{2n+1}`) and `normalMoment M Y n`
   (`B_n = ∑_i y_i y_i† / M_i^{2n+2}`), together with their convergent low-energy power series
   `∑' n, (-Q²)ⁿ A_n = A(Q²)` and `∑' n, (-Q²)ⁿ B_n = B(Q²)` inside the nearest sterile
   threshold `|Q²| < M_i²`.
2. **Symmetry, positivity, and leading EFT matching**: complex symmetry `A_nᵀ = A_n`, Hermitian
   positive semidefiniteness `B_n† = B_n ⪰ 0`, factorizations `A_0 = G M̂⁻¹ Gᵀ`,
   `B_0 = G M̂⁻² G†`, and electroweak matching to the Weinberg neutrino mass
   `m_ν^{(5)} = -m_D M_R⁻¹ m_Dᵀ = -(v² / 2) A_0` and nonunitarity coefficient
   `δZ_ν = Θ Θ† = (v² / 2) B_0`.
3. **Covariant weak-basis and active-flavor transformations**: weak-basis expressions
   `A_n = Y (M_R† M_R)^{-n} M_R⁻¹ Yᵀ` and `B_n = Y (M_R† M_R)^{-(n+1)} Y†` via Takagi
   factorization, and active-flavor covariance under `Y ↦ V_L† Y`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00888

open scoped Matrix ComplexOrder

/-! ### 1. Anomalous and Normal Moment Definitions and Basic Properties -/

section MomentDefs

variable {α ι : Type*}

/-- The `n`-th lepton-number-violating anomalous spectral moment
`A_n = ∑ i, (1 / M_i^{2n + 1}) • (y_i y_iᵀ)` in the sterile Takagi basis. -/
def anomalousMoment [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) : Matrix α α ℂ :=
  ∑ i : ι, (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ) • Matrix.vecMulVec (Y.col i) (Y.col i)

/-- The `n`-th lepton-number-conserving normal spectral moment
`B_n = ∑ i, (1 / M_i^{2n + 2}) • (y_i y_i†)` in the sterile Takagi basis. -/
def normalMoment [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) : Matrix α α ℂ :=
  ∑ i : ι, (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) •
    Matrix.vecMulVec (Y.col i) (star (Y.col i))

/-- Definitional expansion of `anomalousMoment`. -/
theorem anomalousMoment_def [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) :
    anomalousMoment M Y n =
      ∑ i : ι, (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ) • Matrix.vecMulVec (Y.col i) (Y.col i) :=
  rfl

/-- Entrywise formula for `anomalousMoment`. -/
@[simp, grind =]
theorem anomalousMoment_apply [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) (a b : α) :
    anomalousMoment M Y n a b =
      ∑ i : ι, (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ) * Y a i * Y b i := by
  simp [anomalousMoment, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Definitional expansion of `normalMoment`. -/
theorem normalMoment_def [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) :
    normalMoment M Y n =
      ∑ i : ι, (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) •
        Matrix.vecMulVec (Y.col i) (star (Y.col i)) :=
  rfl

/-- Entrywise formula for `normalMoment`. -/
@[simp, grind =]
theorem normalMoment_apply [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) (a b : α) :
    normalMoment M Y n a b =
      ∑ i : ι, (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) * Y a i * star (Y b i) := by
  simp [normalMoment, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- At zero momentum `Q² = 0`, `anomalousKernel M Y 0` equals `anomalousMoment M Y 0` when all
sterile masses are nonzero. -/
theorem anomalousMoment_zero_eq_anomalousKernel [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ)
    (hM : ∀ i, M i ≠ 0) :
    anomalousMoment M Y 0 = anomalousKernel M Y 0 := by
  ext a b
  simp only [anomalousMoment_apply, anomalousKernel_apply, mul_zero, zero_add, pow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hMi : M i ≠ 0 := hM i
  have hcoeff : (1 / M i : ℝ) = M i / (M i) ^ 2 := by
    field_simp [hMi]
  rw [hcoeff]

/-- At zero momentum `Q² = 0`, `normalKernel M Y 0` equals `normalMoment M Y 0`. -/
theorem normalMoment_zero_eq_normalKernel [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) :
    normalMoment M Y 0 = normalKernel M Y 0 := by
  ext a b
  simp only [normalMoment_apply, normalKernel_apply, mul_zero, zero_add]

/-- Every anomalous moment `A_n` is complex symmetric: `A_nᵀ = A_n`. -/
theorem anomalousMoment_transpose [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) :
    (anomalousMoment M Y n)ᵀ = anomalousMoment M Y n := by
  ext a b
  simp only [Matrix.transpose_apply, anomalousMoment_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every normal moment `B_n` is Hermitian: `B_nᴴ = B_n`. -/
theorem isHermitian_normalMoment [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) :
    (normalMoment M Y n).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, normalMoment_apply, star_sum, star_mul,
    Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every normal moment `B_n` is positive semidefinite: `B_n ⪰ 0`. -/
theorem posSemidef_normalMoment [Finite α] [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) :
    (normalMoment M Y n).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [normalMoment_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have hw : 0 ≤ 1 / (M i) ^ (2 * n + 2) := by
    have heven : 2 * n + 2 = 2 * (n + 1) := by omega
    rw [heven, pow_mul]
    exact one_div_nonneg.mpr (pow_nonneg (sq_nonneg (M i)) (n + 1))
  have hrank1 : (Matrix.vecMulVec (Y.col i) (star (Y.col i))).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star (Y.col i)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hrank1 ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hrank1.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hx := hrank1.2 x
    positivity

end MomentDefs

/-! ### 2. Low-Energy Power Series Convergence (`|Q²| < M_i²`) -/

section LowEnergySeries

variable {α ι : Type*}

private lemma geom_anomalous_hasSum {m Qsq : ℝ} (hm : m ≠ 0) (hQ : |Qsq| < m ^ 2) :
    HasSum (fun n : ℕ ↦ ((-Qsq : ℝ) : ℂ) ^ n * (((1 / m ^ (2 * n + 1)) : ℝ) : ℂ))
      (((m / (Qsq + m ^ 2)) : ℝ) : ℂ) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  set r : ℂ := ((-Qsq / m ^ 2 : ℝ) : ℂ)
  have hr_norm : ‖r‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hm2]
    exact (div_lt_one hm2).mpr hQ
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hr_norm
  have hscaled := hgeom.mul_left (((1 / m : ℝ) : ℂ))
  have hterm : (fun n : ℕ ↦ ((1 / m : ℝ) : ℂ) * r ^ n) =
      (fun n : ℕ ↦ ((-Qsq : ℝ) : ℂ) ^ n * (((1 / m ^ (2 * n + 1)) : ℝ) : ℂ)) := by
    ext n
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [div_pow, ← pow_mul, pow_add, pow_one]
    field_simp [hm]
  have hsum_val : ((1 / m : ℝ) : ℂ) * (1 - r)⁻¹ = (((m / (Qsq + m ^ 2)) : ℝ) : ℂ) := by
    have hden : Qsq + m ^ 2 ≠ 0 := by
      have habs : -m ^ 2 < Qsq := (abs_lt.mp hQ).1
      linarith
    have h1r : 1 - r = (((Qsq + m ^ 2) / m ^ 2 : ℝ) : ℂ) := by
      dsimp only [r]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      field_simp [hm]
      ring
    rw [h1r, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    field_simp [hm, hden]
  rwa [hterm, hsum_val] at hscaled

private lemma geom_normal_hasSum {m Qsq : ℝ} (hm : m ≠ 0) (hQ : |Qsq| < m ^ 2) :
    HasSum (fun n : ℕ ↦ ((-Qsq : ℝ) : ℂ) ^ n * (((1 / m ^ (2 * n + 2)) : ℝ) : ℂ))
      (((1 / (Qsq + m ^ 2)) : ℝ) : ℂ) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  set r : ℂ := ((-Qsq / m ^ 2 : ℝ) : ℂ)
  have hr_norm : ‖r‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hm2]
    exact (div_lt_one hm2).mpr hQ
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hr_norm
  have hscaled := hgeom.mul_left (((1 / m ^ 2 : ℝ) : ℂ))
  have hterm : (fun n : ℕ ↦ ((1 / m ^ 2 : ℝ) : ℂ) * r ^ n) =
      (fun n : ℕ ↦ ((-Qsq : ℝ) : ℂ) ^ n * (((1 / m ^ (2 * n + 2)) : ℝ) : ℂ)) := by
    ext n
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [div_pow, ← pow_mul, pow_add]
    field_simp [hm]
  have hsum_val : ((1 / m ^ 2 : ℝ) : ℂ) * (1 - r)⁻¹ = (((1 / (Qsq + m ^ 2)) : ℝ) : ℂ) := by
    have hden : Qsq + m ^ 2 ≠ 0 := by
      have habs : -m ^ 2 < Qsq := (abs_lt.mp hQ).1
      linarith
    have h1r : 1 - r = (((Qsq + m ^ 2) / m ^ 2 : ℝ) : ℂ) := by
      dsimp only [r]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      field_simp [hm]
      ring
    rw [h1r, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    field_simp [hm, hden]
  rwa [hterm, hsum_val] at hscaled

/-- Entrywise convergent low-energy power series expansion of `anomalousKernel`:
for `|Q²| < M_i²` (for every coupled sterile state `i`),
`∑' n, (-Q²)ⁿ (A_n)_{a,b} = A(Q²)_{a,b}`. -/
theorem hasSum_anomalousMoment_apply [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) {Qsq : ℝ}
    (hQ : ∀ i, Y.col i ≠ 0 → |Qsq| < (M i) ^ 2) (a b : α) :
    HasSum (fun n : ℕ ↦ (((-Qsq : ℝ) : ℂ) ^ n • anomalousMoment M Y n) a b)
      (anomalousKernel M Y Qsq a b) := by
  have hinner : ∀ i ∈ (Finset.univ : Finset ι),
      HasSum (fun n : ℕ ↦
        ((-Qsq : ℝ) : ℂ) ^ n * (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ) * Y a i * Y b i)
        ((((M i / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) * Y a i * Y b i) := by
    intro i _
    by_cases hy : Y.col i = 0
    · have hya : Y a i = 0 := congr_fun hy a
      simp [hya, hasSum_zero]
    · have hQi : |Qsq| < (M i) ^ 2 := hQ i hy
      have hMi : M i ≠ 0 := by
        intro h0
        rw [h0, sq, mul_zero] at hQi
        linarith [abs_nonneg Qsq]
      exact ((geom_anomalous_hasSum hMi hQi).mul_right (Y a i)).mul_right (Y b i)
  have hsum := hasSum_sum hinner
  simpa only [Matrix.smul_apply, anomalousMoment_apply, anomalousKernel_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc] using hsum

/-- Entrywise convergent low-energy power series expansion of `normalKernel`:
for `|Q²| < M_i²` (for every coupled sterile state `i`),
`∑' n, (-Q²)ⁿ (B_n)_{a,b} = B(Q²)_{a,b}`. -/
theorem hasSum_normalMoment_apply [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) {Qsq : ℝ}
    (hQ : ∀ i, Y.col i ≠ 0 → |Qsq| < (M i) ^ 2) (a b : α) :
    HasSum (fun n : ℕ ↦ (((-Qsq : ℝ) : ℂ) ^ n • normalMoment M Y n) a b)
      (normalKernel M Y Qsq a b) := by
  have hinner : ∀ i ∈ (Finset.univ : Finset ι),
      HasSum (fun n : ℕ ↦
        ((-Qsq : ℝ) : ℂ) ^ n * (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) * Y a i * star (Y b i))
        ((((1 / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) * Y a i * star (Y b i)) := by
    intro i _
    by_cases hy : Y.col i = 0
    · have hya : Y a i = 0 := congr_fun hy a
      simp [hya, hasSum_zero]
    · have hQi : |Qsq| < (M i) ^ 2 := hQ i hy
      have hMi : M i ≠ 0 := by
        intro h0
        rw [h0, sq, mul_zero] at hQi
        linarith [abs_nonneg Qsq]
      exact ((geom_normal_hasSum hMi hQi).mul_right (Y a i)).mul_right (star (Y b i))
  have hsum := hasSum_sum hinner
  simpa only [Matrix.smul_apply, normalMoment_apply, normalKernel_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc] using hsum

end LowEnergySeries

/-! ### 3. Leading EFT Matching (`d = 5, 6`) and Weak-Basis / Flavor Covariance -/

section MatrixFactorizations

variable {α ι : Type*}

/-- Matrix product form of `anomalousMoment`:
`A_n = G * diag(M_i^{-(2n+1)}) * Gᵀ`. -/
theorem anomalousMoment_eq_mul_diagonal [Fintype ι] [DecidableEq ι]
    (M : ι → ℝ) (G : Matrix α ι ℂ) (n : ℕ) :
    anomalousMoment M G n =
      G * Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ)) * Gᵀ := by
  ext a b
  rw [anomalousMoment_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; ring
  · intro x _ hxi; simp [Ne.symm hxi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Matrix product form of `normalMoment`:
`B_n = G * diag(M_i^{-(2n+2)}) * Gᴴ`. -/
theorem normalMoment_eq_mul_diagonal [Fintype ι] [DecidableEq ι]
    (M : ι → ℝ) (G : Matrix α ι ℂ) (n : ℕ) :
    normalMoment M G n =
      G * Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ)) * Gᴴ := by
  ext a b
  rw [normalMoment_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; ring
  · intro x _ hxi; simp [Ne.symm hxi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Leading anomalous moment `A_0 = G * diag(M_i⁻¹) * Gᵀ`. -/
theorem anomalousMoment_zero_eq [Fintype ι] [DecidableEq ι] (M : ι → ℝ) (G : Matrix α ι ℂ) :
    anomalousMoment M G 0 = G * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * Gᵀ := by
  simpa using anomalousMoment_eq_mul_diagonal M G 0

/-- Leading normal moment `B_0 = G * diag((M_i²)⁻¹) * Gᴴ`. -/
theorem normalMoment_zero_eq [Fintype ι] [DecidableEq ι] (M : ι → ℝ) (G : Matrix α ι ℂ) :
    normalMoment M G 0 = G * Matrix.diagonal (fun i ↦ ((((M i) ^ 2)⁻¹ : ℝ) : ℂ)) * Gᴴ := by
  simpa using normalMoment_eq_mul_diagonal M G 0

/-- Full neutral-fermion seesaw mass matrix `[[0, m_D], [m_Dᵀ, M_R]]`. -/
def seesawMassMatrix (m_D : Matrix α ι ℂ) (M_R : Matrix ι ι ℂ) :
    Matrix (α ⊕ ι) (α ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 m_D m_Dᵀ M_R

/-- Leading Weinberg light-neutrino mass matrix `m_ν^{(5)} = -m_D * M_R⁻¹ * m_Dᵀ`. -/
def seesawWeinbergMass [Fintype ι] [DecidableEq ι] (m_D : Matrix α ι ℂ) (M_R : Matrix ι ι ℂ) :
    Matrix α α ℂ :=
  -(m_D * M_R⁻¹ * m_Dᵀ)

/-- Active-sterile mixing amplitude `Θ = m_D * M_R⁻¹`. -/
def seesawMixing [Fintype ι] [DecidableEq ι] (m_D : Matrix α ι ℂ) (M_R : Matrix ι ι ℂ) :
    Matrix α ι ℂ :=
  m_D * M_R⁻¹

/-- Eliminating the sterile sector from `seesawMassMatrix m_D M_R` via the skew/symmetric Schur
complement recovers the Weinberg formula `m_ν^{(5)} = -m_D * M_R⁻¹ * m_Dᵀ`. -/
theorem seesawWeinbergMass_eq_grassmannSchurKernel [Fintype ι] [DecidableEq ι]
    (m_D : Matrix α ι ℂ) (M_R : Matrix ι ι ℂ) :
    seesawWeinbergMass m_D M_R = grassmannSchurKernel 0 m_D (-M_R) := by
  have hinv_neg : (-M_R)⁻¹ = -M_R⁻¹ := by
    by_cases hdet : IsUnit M_R.det
    · refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv M_R hdet]
    · have hndet : ¬IsUnit (-M_R).det := by
        rw [Matrix.det_neg]
        intro h
        exact hdet (by simpa using h.neg)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hndet, neg_zero]
  rw [seesawWeinbergMass, grassmannSchurKernel_def, hinv_neg, Matrix.mul_neg,
    Matrix.neg_mul, zero_add]

private lemma unitary_transpose_mul_map_star_m {W : Matrix ι ι ℂ} [Fintype ι] [DecidableEq ι]
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    Wᵀ * W.map star = 1 := by
  have h2 := congrArg Matrix.transpose ((Matrix.mem_unitaryGroup_iff').mp hW)
  rwa [Matrix.transpose_mul, Matrix.transpose_one] at h2

private lemma inv_takagi_mass_matrix [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    (hM : ∀ i, M i ≠ 0) :
    M_R⁻¹ = W * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * Wᵀ := by
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (M i : ℂ))
  set Dinv : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ))
  have hWW : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW
  have hWW' : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  have hWT : Wᵀ * W.map star = 1 := unitary_transpose_mul_map_star_m hW
  have hMR : M_R = W.map star * D * Wᴴ := (takagi_iff hW M_R M).mp hTakagi
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (M i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM i)
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.ofReal_inv]
      exact mul_inv_cancel₀ hne
    · simp [hij]
  rw [hMR]
  refine Matrix.inv_eq_right_inv ?_
  calc
    (W.map star * D * Wᴴ) * (W * Dinv * Wᵀ) =
        W.map star * D * (Wᴴ * W) * Dinv * Wᵀ := by simp only [Matrix.mul_assoc]
    _ = W.map star * (D * Dinv) * Wᵀ := by rw [hWW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = W.map star * Wᵀ := by rw [hDD, Matrix.mul_one]
    _ = 1 := by
      have h2 := congrArg Matrix.transpose hWW
      rwa [Matrix.transpose_mul, Matrix.transpose_one] at h2

private lemma takagi_hermitian_sq_inv_pow [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    (hM : ∀ i, M i ≠ 0) (k : ℕ) :
    ((M_Rᴴ * M_R)⁻¹) ^ k =
      W * Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * k)) : ℝ) : ℂ)) * Wᴴ := by
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (M i : ℂ))
  set E : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (((M i) ^ 2 : ℝ) : ℂ))
  set Einv : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (((1 / (M i) ^ 2 : ℝ)) : ℂ))
  have hWW : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW
  have hWW' : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  have hWT : Wᵀ * W.map star = 1 := unitary_transpose_mul_map_star_m hW
  have hMR : M_R = W.map star * D * Wᴴ := (takagi_iff hW M_R M).mp hTakagi
  have hMRH : M_Rᴴ = W * D * Wᵀ := by
    have hD : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hWstar : (W.map star)ᴴ = Wᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [hMR, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD, hWstar, Matrix.mul_assoc]
  have hQuad : M_Rᴴ * M_R = W * E * Wᴴ := by
    have hDD : D * D = E := by
      ext i j; by_cases hij : i = j <;> simp [D, E, hij, sq]
    calc
      M_Rᴴ * M_R = (W * D * Wᵀ) * (W.map star * D * Wᴴ) := by rw [hMRH, hMR]
      _ = W * (D * (Wᵀ * W.map star) * D) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * E * Wᴴ := by rw [hWT, Matrix.mul_one, hDD]
  have hEE : E * Einv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (((M i) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hM i))
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, one_div, Complex.ofReal_inv]
      exact mul_inv_cancel₀ hne
    · simp [hij]
  have hBase : (M_Rᴴ * M_R)⁻¹ = W * Einv * Wᴴ := by
    rw [hQuad]
    refine Matrix.inv_eq_right_inv ?_
    calc
      (W * E * Wᴴ) * (W * Einv * Wᴴ) =
          W * E * (Wᴴ * W) * Einv * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (E * Einv) * Wᴴ := by rw [hWW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEE, Matrix.mul_one, hWW]
  rw [hBase]
  induction k with
  | zero =>
    simp only [pow_zero, mul_zero, div_one, Complex.ofReal_one, Matrix.diagonal_one,
      Matrix.mul_one, hWW]
  | succ k ih =>
    rw [pow_succ, ih]
    calc
      (W * Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * k)) : ℝ) : ℂ)) * Wᴴ) * (W * Einv * Wᴴ) =
          W * (Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * k)) : ℝ) : ℂ)) * (Wᴴ * W) * Einv) *
            Wᴴ := by
        simp only [Matrix.mul_assoc]
      _ = W * (Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * k)) : ℝ) : ℂ)) * Einv) * Wᴴ := by
        rw [hWW', Matrix.mul_one]
      _ = W * Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * (k + 1))) : ℝ) : ℂ)) * Wᴴ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
          congr 1
          have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [hexp, pow_add]
          field_simp [hM i]
        · simp [hij]

/-- Weak-basis covariant expression for all anomalous moments (`eq:Acovariant`):
`A_n = Y_weak * (M_Rᴴ * M_R)⁻¹ ^ n * M_R⁻¹ * Y_weakᵀ`. -/
theorem anomalousMoment_weak [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    (Y_weak : Matrix α ι ℂ) (hM : ∀ i, M i ≠ 0) (n : ℕ) :
    anomalousMoment M (Y_weak * W) n =
      Y_weak * ((M_Rᴴ * M_R)⁻¹) ^ n * M_R⁻¹ * Y_weakᵀ := by
  have hWW' : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  rw [anomalousMoment_eq_mul_diagonal, takagi_hermitian_sq_inv_pow hW hTakagi hM n,
    inv_takagi_mass_matrix hW hTakagi hM]
  have hrhs : Y_weak * (W * Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * n)) : ℝ) : ℂ)) * Wᴴ) *
      (W * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * Wᵀ) * Y_weakᵀ =
      (Y_weak * W) *
        (Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * n)) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ))) * (Y_weak * W)ᵀ := by
    calc
      Y_weak * (W * Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * n)) : ℝ) : ℂ)) * Wᴴ) *
          (W * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * Wᵀ) * Y_weakᵀ =
          (Y_weak * W) * Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * n)) : ℝ) : ℂ)) *
            (Wᴴ * W) * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * (Wᵀ * Y_weakᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = (Y_weak * W) *
            (Matrix.diagonal (fun i ↦ (((1 / (M i) ^ (2 * n)) : ℝ) : ℂ)) *
              Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ))) * (Y_weak * W)ᵀ := by
        rw [hWW', Matrix.mul_one, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hrhs]
  congr 2
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
    congr 1
    rw [pow_add, pow_one]
    field_simp [hM i]
  · simp [hij]

/-- Weak-basis covariant expression for all normal moments (`eq:Bcovariant`):
`B_n = Y_weak * (M_Rᴴ * M_R)⁻¹ ^ (n + 1) * Y_weakᴴ`. -/
theorem normalMoment_weak [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    (Y_weak : Matrix α ι ℂ) (hM : ∀ i, M i ≠ 0) (n : ℕ) :
    normalMoment M (Y_weak * W) n =
      Y_weak * ((M_Rᴴ * M_R)⁻¹) ^ (n + 1) * Y_weakᴴ := by
  rw [normalMoment_eq_mul_diagonal, takagi_hermitian_sq_inv_pow hW hTakagi hM (n + 1),
    Matrix.conjTranspose_mul]
  have h2 : 2 * n + 2 = 2 * (n + 1) := by omega
  rw [h2]
  simp only [Matrix.mul_assoc]

/-- Leading electroweak matching (`eq:leadingmatching`): for `m_D = (v / √2) Y_weak` and
`G = Y_weak * W`, the Weinberg mass is `m_ν^{(5)} = -(v² / 2) A_0` and the dimension-six
nonunitarity correction is `δZ_ν = Θ Θᴴ = (v² / 2) B_0`. -/
theorem electroweak_leading_matching [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    (Y_weak : Matrix α ι ℂ) (hM : ∀ i, M i ≠ 0) (v : ℝ) :
    let m_D : Matrix α ι ℂ := ((v / Real.sqrt 2 : ℝ) : ℂ) • Y_weak
    let Θ : Matrix α ι ℂ := seesawMixing m_D M_R
    seesawWeinbergMass m_D M_R = -(((v ^ 2 / 2 : ℝ) : ℂ) • anomalousMoment M (Y_weak * W) 0) ∧
      Θ * Θᴴ = ((v ^ 2 / 2 : ℝ) : ℂ) • normalMoment M (Y_weak * W) 0 := by
  dsimp only
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hA0 := anomalousMoment_weak hW hTakagi Y_weak hM 0
  simp only [pow_zero, Matrix.mul_one] at hA0
  have hWT : Wᵀ * W.map star = 1 := unitary_transpose_mul_map_star_m hW
  have hMinv : M_R⁻¹ = W * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * Wᵀ :=
    inv_takagi_mass_matrix hW hTakagi hM
  have hMinvH : (M_R⁻¹)ᴴ = W.map star * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * Wᴴ := by
    have hD : (Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)))ᴴ =
        Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hWT_H : (Wᵀ)ᴴ = W.map star := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [hMinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD, hWT_H, Matrix.mul_assoc]
  constructor
  · rw [hA0, seesawWeinbergMass, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul]
    congr 2
    field_simp
    rw [hsq2]
  · rw [seesawMixing, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.ofReal_mul]
    have hcoeff : v / Real.sqrt 2 * (v / Real.sqrt 2) = v ^ 2 / 2 := by
      field_simp
      rw [hsq2]
    rw [hcoeff, normalMoment_zero_eq]
    congr 1
    rw [hMinvH, hMinv, Matrix.conjTranspose_mul]
    calc
      Y_weak * (W * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * Wᵀ) *
          (W.map star * Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * Wᴴ * Y_weakᴴ) =
          (Y_weak * W) * (Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ)) * (Wᵀ * W.map star) *
            Matrix.diagonal (fun i ↦ (((M i)⁻¹ : ℝ) : ℂ))) * (Wᴴ * Y_weakᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = (Y_weak * W) * Matrix.diagonal (fun i ↦ ((((M i) ^ 2)⁻¹ : ℝ) : ℂ)) *
            (Wᴴ * Y_weakᴴ) := by
        rw [hWT, Matrix.mul_one]
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
          congr 1
          rw [sq, mul_inv]
        · simp [hij]

/-- Active-flavor transformation law for `anomalousMoment` under `Y ↦ V_Lᴴ * Y` (`eq:momentcov`). -/
theorem anomalousMoment_conjTranspose_mul {β : Type*} [Fintype α] [Fintype ι]
    (M : ι → ℝ) (V_L : Matrix α β ℂ) (Y : Matrix α ι ℂ) (n : ℕ) :
    anomalousMoment M (V_Lᴴ * Y) n = V_Lᴴ * anomalousMoment M Y n * V_L.map star := by
  ext b₁ b₂
  simp only [anomalousMoment_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by ring

/-- Active-flavor transformation law for `normalMoment` under `Y ↦ V_Lᴴ * Y` (`eq:momentcov`). -/
theorem normalMoment_conjTranspose_mul {β : Type*} [Fintype α] [Fintype ι]
    (M : ι → ℝ) (V_L : Matrix α β ℂ) (Y : Matrix α ι ℂ) (n : ℕ) :
    normalMoment M (V_Lᴴ * Y) n = V_Lᴴ * normalMoment M Y n * V_L := by
  ext b₁ b₂
  simp only [normalMoment_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul, star_star]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by ring

end MatrixFactorizations

end Papers.arxiv_2609_00888
