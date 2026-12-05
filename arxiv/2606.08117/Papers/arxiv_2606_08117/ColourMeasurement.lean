module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Berthier, Gabriel Niebel, Edoardo
   Provenzi, "Markovian dynamics of single-rebit open quantum systems with applications to
   colour perception", arXiv:2606.08117 (v1), https://arxiv.org/abs/2606.08117v1, DOI:
   https://doi.org/10.1007/s10773-026-06379-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.DataProcessing
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2606_08117.Defs
public import Papers.arxiv_2606_08117.SemigroupGenerator
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hering Opponency, Lüders Measurement, and Cortese Relative Entropy

Section 4 of `arXiv:2606.08117v1` (Berthier, Niebel, Provenzi):
* **Hering opponency (`eq:oppo`)**: `achromaticState`, unique hues `hueRed`/`hueGreen`/`hueYellow`/
  `hueBlue`, Pauli encodings, `rebitDensity_hering_eq`.
* **Effects & Lüders (`eq:Lud`)**: `rebitEffect`, `isEffect_rebitEffect_iff`,
  `rebitEffect_expectation_mem_Icc`, `exists_rebitEffect_not_isEffect_of_le_one`, `einsteinGamma`,
  `einsteinAdd`, `ludersPostGeneral`, `ludersExpectation`, `ludersPostGeneral_eq`,
  `ludersPostState_eq`.
* **Cortese entropy & DPI (`eq:DPI`)**: `rebitRelativeEntropy`, `rebitRelativeEntropy_achromatic`,
  `rebitRelativeEntropy_cortese_lt`, `rebitRelativeEntropy_cortese_pure`,
  `rebitRelativeEntropy_le_of_isCPTP`, `rebitRelativeEntropy_rebitLinearMap_le`.
* **Formalization notes**: `MarkovRebit.tex:1185-1187,1194` omits `e₀ * (1 + ‖ve‖) ≤ 1`;
  `1204-1208` leaves `γ_e` undefined at `‖ve‖ = 1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### Private spectral, rotation, and functional-calculus helpers -/

private lemma exists_rotMat_blochVec_norm (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : ℝ, (rotMat (2 * θ)).toEuclideanLin (blochVec ‖v‖ 0) = v := by
  by_cases hv : v = 0; · exact ⟨0, by subst hv; simp⟩
  set r := ‖v‖; set x := v 0 / r; set y := v 1 / r
  have hr : r ≠ 0 := (norm_pos_iff.mpr hv).ne'
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]; rw [div_pow, div_pow, ← add_div, ← norm_sq_eq_coords, div_self (pow_ne_zero 2 hr)]
  have hx : |x| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
  obtain ⟨φ, hc, hs⟩ : ∃ φ : ℝ, Real.cos φ = x ∧ Real.sin φ = y := by
    by_cases hy : 0 ≤ y
    · exact ⟨Real.arccos x, Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2, by
        rw [Real.sin_arccos]; exact (Real.sqrt_eq_iff_eq_sq (by nlinarith) hy).mpr (by linarith)⟩
    · push Not at hy
      have hsq' : √(1 - x ^ 2) = -y :=
        (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by linarith)).mpr (by linarith)
      exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos (abs_le.mp hx).1
        (abs_le.mp hx).2], by rw [Real.sin_neg, Real.sin_arccos, hsq', neg_neg]⟩
  refine ⟨φ / 2, ?_⟩
  rw [show 2 * (φ / 2) = φ by ring, toEuclideanLin_blochVec]
  apply ext_blochVec <;> simp only [blochVec_zero, blochVec_one, rotMat_zero_zero,
    rotMat_one_zero, mul_zero, add_zero, hc, hs] <;> exact div_mul_cancel₀ _ hr

private lemma rebitDensity_eq_rotMat_diagonal {θ : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hθ : (rotMat (2 * θ)).toEuclideanLin (blochVec ‖v‖ 0) = v) :
    rebitDensity v =
      rotMat θ * Matrix.diagonal ![(1 + ‖v‖) / 2, (1 - ‖v‖) / 2] * (rotMat θ)ᵀ := by
  rw [← hθ, ← rotMat_conj_rebitDensity, hθ]
  congr 1; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma rotMat_conjTranspose_mul_self (θ : ℝ) : (rotMat θ)ᴴ * rotMat θ = 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul_rotMat]

private lemma rotMat_conj_mul (θ : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (rotMat θ * A * (rotMat θ)ᵀ) * (rotMat θ * B * (rotMat θ)ᵀ) =
      rotMat θ * (A * B) * (rotMat θ)ᵀ := by
  calc _ = rotMat θ * (A * ((rotMat θ)ᵀ * rotMat θ) * B) * (rotMat θ)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [transpose_mul_rotMat, Matrix.mul_one]

private lemma rotMat_blochVec_one_zero {θ : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hθ : (rotMat (2 * θ)).toEuclideanLin (blochVec ‖v‖ 0) = v) :
    (rotMat (2 * θ)).toEuclideanLin (blochVec 1 0) = ‖v‖⁻¹ • v :=
  (eq_inv_smul_iff₀ (norm_pos_iff.mpr hv).ne').mpr
    (by rw [← map_smul, ← blochVec_smul, mul_one, mul_zero, hθ])

private lemma inner_rotMat_toEuclideanLin (α : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(rotMat α).toEuclideanLin u, (rotMat α).toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [inner_eq_coords, inner_eq_coords]
  simp only [toEuclideanLin_apply_zero, toEuclideanLin_apply_one, rotMat_zero_zero,
    rotMat_zero_one, rotMat_one_zero, rotMat_one_one]
  linear_combination (norm := ring) (u 0 * v 0 + u 1 * v 1) * Real.sin_sq_add_cos_sq α

private lemma posSemidef_diagonal_fin_two_iff (a b : ℝ) :
    (Matrix.diagonal ![a, b]).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b := by
  refine ⟨fun h ↦ ⟨by simpa using h.diag_nonneg (i := 0),
    by simpa using h.diag_nonneg (i := 1)⟩, fun ⟨ha, hb⟩ ↦ PosSemidef.diagonal fun i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma cfc_diagonal_fin_two (f : ℝ → ℝ) (d : Fin 2 → ℝ) :
    cfc f (Matrix.diagonal d) = Matrix.diagonal (f ∘ d) := by
  have hd : (Matrix.diagonal d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hcfc (i : Fin 2) : cfc f (Matrix.diagonal d) * Matrix.single i i (1 : ℝ) =
      f (d i) • Matrix.single i i (1 : ℝ) := by
    rw [hd.cfc_mul_eq_mul_cfc (isHermitian_one.smul (IsSelfAdjoint.all (d i))) (by
      ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]) f,
      ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
      Matrix.mul_smul, mul_one]
  ext a b; have hcol := congr_fun₂ (hcfc b) a b
  rw [show (cfc f (Matrix.diagonal d) * Matrix.single b b (1 : ℝ)) a b =
    cfc f (Matrix.diagonal d) a b by simp only [Matrix.mul_single_apply_same, mul_one]] at hcol
  rw [hcol]; fin_cases a <;> fin_cases b <;> simp

private lemma diag_mul_rebit_mul_diag (d₀ d₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.diagonal ![d₀, d₁] * rebitDensity v * Matrix.diagonal ![d₀, d₁] =
      Matrix.of ![![d₀ ^ 2 * ((1 + v 0) / 2), d₀ * d₁ * (v 1 / 2)],
        ![d₀ * d₁ * (v 1 / 2), d₁ ^ 2 * ((1 - v 0) / 2)]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, rebitDensity_zero_zero, rebitDensity_zero_one,
      rebitDensity_one_zero, rebitDensity_one_one, Matrix.of_apply] <;> ring

private lemma norm_mul_cos_angle_eq_inner_div_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ * Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫_ℝ / ‖v‖ := by
  by_cases hv : v = 0; · subst hv; simp
  by_cases hu : u = 0; · subst hu; simp
  rw [InnerProductGeometry.cos_angle]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]

/-! ### Part 1: Hering opponency decomposition (`eq:oppo`) -/

/-- The maximally mixed *achromatic state* `ρ₀ = σ₀ / 2 = rebitDensity 0`. -/
def achromaticState : Matrix (Fin 2) (Fin 2) ℝ := rebitDensity 0
theorem achromaticState_def : achromaticState = rebitDensity 0 := by rfl
theorem achromaticState_eq_half_sigma0 : achromaticState = (1 / 2 : ℝ) • sigma0 := by
  rw [achromaticState_def, rebitDensity_zero_vec]
theorem isDensityMatrix_achromaticState : achromaticState.IsDensityMatrix := by
  rw [achromaticState_def, isDensityMatrix_rebitDensity_iff]; exact zero_mem_blochDisk

/-- The achromatic state has maximal von Neumann entropy `log 2`. -/
@[simp] theorem vonNeumannEntropy_achromaticState :
    achromaticState.vonNeumannEntropy = Real.log 2 := by
  rw [achromaticState_eq_half_sigma0, show (1 / 2 : ℝ) • sigma0 =
    (Fintype.card (Fin 2) : ℝ)⁻¹ • 1 by rw [sigma0_def, Fintype.card_fin]; norm_num,
    Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin]; norm_num

/-- Every rebit density matrix has von Neumann entropy at most that of `achromaticState`. -/
theorem vonNeumannEntropy_rebitDensity_le_achromaticState {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ blochDisk) :
    (rebitDensity v).vonNeumannEntropy ≤ achromaticState.vonNeumannEntropy := by
  rw [vonNeumannEntropy_achromaticState]
  simpa [Fintype.card_fin] using
    ((isDensityMatrix_rebitDensity_iff v).mpr hv).vonNeumannEntropy_le_log_card

/-- The unique pure red hue state `ρ_{(1,0)}`. -/
def hueRed : Matrix (Fin 2) (Fin 2) ℝ := rebitDensity (blochVec 1 0)
/-- The unique pure green hue state `ρ_{(-1,0)}`. -/
def hueGreen : Matrix (Fin 2) (Fin 2) ℝ := rebitDensity (blochVec (-1) 0)
/-- The unique pure yellow hue state `ρ_{(0,1)}`. -/
def hueYellow : Matrix (Fin 2) (Fin 2) ℝ := rebitDensity (blochVec 0 1)
/-- The unique pure blue hue state `ρ_{(0,-1)}`. -/
def hueBlue : Matrix (Fin 2) (Fin 2) ℝ := rebitDensity (blochVec 0 (-1))

theorem hueRed_def : hueRed = rebitDensity (blochVec 1 0) := by rfl
theorem hueGreen_def : hueGreen = rebitDensity (blochVec (-1) 0) := by rfl
theorem hueYellow_def : hueYellow = rebitDensity (blochVec 0 1) := by rfl
theorem hueBlue_def : hueBlue = rebitDensity (blochVec 0 (-1)) := by rfl

theorem isDensityMatrix_hueRed : hueRed.IsDensityMatrix := by
  rw [hueRed_def, isDensityMatrix_rebitDensity_iff, blochVec_mem_blochDisk_iff]; norm_num
theorem isDensityMatrix_hueGreen : hueGreen.IsDensityMatrix := by
  rw [hueGreen_def, isDensityMatrix_rebitDensity_iff, blochVec_mem_blochDisk_iff]; norm_num
theorem isDensityMatrix_hueYellow : hueYellow.IsDensityMatrix := by
  rw [hueYellow_def, isDensityMatrix_rebitDensity_iff, blochVec_mem_blochDisk_iff]; norm_num
theorem isDensityMatrix_hueBlue : hueBlue.IsDensityMatrix := by
  rw [hueBlue_def, isDensityMatrix_rebitDensity_iff, blochVec_mem_blochDisk_iff]; norm_num

@[simp] theorem det_hueRed : hueRed.det = 0 := by
  rw [hueRed_def, det_rebitDensity, norm_sq_eq_coords]; simp
@[simp] theorem det_hueGreen : hueGreen.det = 0 := by
  rw [hueGreen_def, det_rebitDensity, norm_sq_eq_coords]; simp
@[simp] theorem det_hueYellow : hueYellow.det = 0 := by
  rw [hueYellow_def, det_rebitDensity, norm_sq_eq_coords]; simp
@[simp] theorem det_hueBlue : hueBlue.det = 0 := by
  rw [hueBlue_def, det_rebitDensity, norm_sq_eq_coords]; simp

/-- Orthogonal pure red and green hue states satisfy `hueRed * hueGreen = 0`. -/
@[simp] theorem hueRed_mul_hueGreen : hueRed * hueGreen = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hueRed_def, hueGreen_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Orthogonal pure yellow and blue hue states satisfy `hueYellow * hueBlue = 0`. -/
@[simp] theorem hueYellow_mul_hueBlue : hueYellow * hueBlue = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hueYellow_def, hueBlue_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Pauli encoding of red-green chromatic opponency: `σ₁ = ρ_{(1,0)} - ρ_{(-1,0)}`. -/
theorem sigma1_eq_hueRed_sub_hueGreen : sigma1 = hueRed - hueGreen := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hueRed_def, hueGreen_def]

/-- Pauli encoding of yellow-blue chromatic opponency: `σ₂ = ρ_{(0,1)} - ρ_{(0,-1)}`. -/
theorem sigma2_eq_hueYellow_sub_hueBlue : sigma2 = hueYellow - hueBlue := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hueYellow_def, hueBlue_def] <;> norm_num

/-- Hering chromatic opponency decomposition (`eq:oppo`) of `rebitDensity` in polar coordinates. -/
theorem rebitDensity_hering_eq (r ϑ : ℝ) :
    rebitDensity (blochVec (r * Real.cos ϑ) (r * Real.sin ϑ)) =
      (1 / 2 : ℝ) • (sigma0 + (r * Real.cos ϑ) • (hueRed - hueGreen) +
        (r * Real.sin ϑ) • (hueYellow - hueBlue)) := by
  rw [← sigma1_eq_hueRed_sub_hueGreen, ← sigma2_eq_hueYellow_sub_hueBlue, rebitDensity_def]; simp

/-! ### Part 2: Quantum effects and Lüders measurement = Einstein relativistic sum -/

/-- Rebit quantum effect `η_e = 2 e₀ ρ_{v_e}` parameterized by `e₀` and Bloch vector `ve`. -/
def rebitEffect (e₀ : ℝ) (ve : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * e₀) • rebitDensity ve
theorem rebitEffect_def (e₀ : ℝ) (ve : EuclideanSpace ℝ (Fin 2)) :
    rebitEffect e₀ ve = (2 * e₀) • rebitDensity ve := by rfl

private lemma rebitEffect_eq_rotMat_diagonal (e₀ : ℝ) {ve : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hθ : (rotMat (2 * θ)).toEuclideanLin (blochVec ‖ve‖ 0) = ve) :
    rebitEffect e₀ ve =
      rotMat θ * Matrix.diagonal ![e₀ * (1 + ‖ve‖), e₀ * (1 - ‖ve‖)] * (rotMat θ)ᵀ := by
  rw [rebitEffect_def, rebitDensity_eq_rotMat_diagonal hθ, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 1; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact characterization of when `rebitEffect e₀ ve` is a POVM effect (`0 ≤ η_e ≤ I₂`). -/
theorem isEffect_rebitEffect_iff (e₀ : ℝ) (ve : EuclideanSpace ℝ (Fin 2)) :
    Matrix.IsEffect (rebitEffect e₀ ve) ↔
      0 ≤ e₀ ∧ (e₀ = 0 ∨ (ve ∈ blochDisk ∧ e₀ * (1 + ‖ve‖) ≤ 1)) := by
  obtain ⟨θ, hθ⟩ := exists_rotMat_blochVec_norm ve
  have hdiag := rebitEffect_eq_rotMat_diagonal e₀ hθ
  have h1diag : 1 - rebitEffect e₀ ve =
      rotMat θ * Matrix.diagonal ![1 - e₀ * (1 + ‖ve‖), 1 - e₀ * (1 - ‖ve‖)] * (rotMat θ)ᵀ := by
    rw [hdiag]; conv_lhs => rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      rotMat θ * 1 * (rotMat θ)ᵀ by rw [Matrix.mul_one, rotMat_mul_transpose]]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hW := rotMat_conjTranspose_mul_self θ
  rw [Matrix.isEffect_iff, h1diag, hdiag]
  simp only [← conjTranspose_eq_transpose_of_trivial,
    posSemidef_conj_iff_of_conjTranspose_mul_self hW, posSemidef_diagonal_fin_two_iff]
  have h1r_pos : 0 < 1 + ‖ve‖ := by linarith [norm_nonneg ve]
  constructor
  · rintro ⟨⟨ha, hb⟩, ⟨hc, _⟩⟩; have he₀ := nonneg_of_mul_nonneg_left ha h1r_pos
    rcases he₀.eq_or_lt with rfl | hpos
    · exact ⟨le_rfl, Or.inl rfl⟩
    · exact ⟨he₀, Or.inr ⟨mem_blochDisk_iff.mpr
        (by linarith [nonneg_of_mul_nonneg_right hb hpos]), by linarith⟩⟩
  · rintro ⟨he₀, rfl | ⟨hve, hle⟩⟩; · norm_num
    rw [mem_blochDisk_iff] at hve
    have h2le : e₀ * (1 - ‖ve‖) ≤ e₀ * (1 + ‖ve‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ve]) he₀
    exact ⟨⟨mul_nonneg he₀ h1r_pos.le, mul_nonneg he₀ (by linarith)⟩, ⟨by linarith, by linarith⟩⟩

/-- Measurement probability `e₀ (1 + ⟪ve, vs⟫_ℝ)` lies in `[0, 1]` for effects and states. -/
theorem rebitEffect_expectation_mem_Icc {e₀ : ℝ} {ve vs : EuclideanSpace ℝ (Fin 2)}
    (heff : Matrix.IsEffect (rebitEffect e₀ ve)) (hvs : vs ∈ blochDisk) :
    0 ≤ e₀ * (1 + ⟪ve, vs⟫_ℝ) ∧ e₀ * (1 + ⟪ve, vs⟫_ℝ) ≤ 1 := by
  obtain ⟨he₀, rfl | ⟨hve, hle⟩⟩ := (isEffect_rebitEffect_iff e₀ ve).mp heff; · norm_num
  rw [mem_blochDisk_iff] at hve hvs
  obtain ⟨hl, hu⟩ := abs_le.mp
    ((abs_real_inner_le_norm ve vs).trans (mul_le_of_le_one_right (norm_nonneg ve) hvs))
  exact ⟨mul_nonneg he₀ (by linarith), (mul_le_mul_of_nonneg_left (by linarith) he₀).trans hle⟩

/-- Errata witness (`MarkovRebit.tex:1185-1187`, `1194`): `e₀ = 1, ve = blochVec 1 0` fails
`Matrix.IsEffect`. -/
theorem exists_rebitEffect_not_isEffect_of_le_one :
    ∃ (e₀ : ℝ) (ve : EuclideanSpace ℝ (Fin 2)),
      0 < e₀ ∧ e₀ ≤ 1 ∧ ve ∈ blochDisk ∧
        ¬Matrix.IsEffect (rebitEffect e₀ ve) ∧ 1 < e₀ * (1 + ⟪ve, ve⟫_ℝ) := by
  refine ⟨1, blochVec 1 0, zero_lt_one, le_rfl, ?_, ?_, ?_⟩
  · rw [blochVec_mem_blochDisk_iff]; norm_num
  · rw [isEffect_rebitEffect_iff]; push Not; intro _; refine ⟨one_ne_zero, fun _ ↦ ?_⟩
    rw [show ‖blochVec 1 0‖ = 1 by rw [norm_eq_sqrt_coords]; simp]; norm_num
  · rw [inner_eq_coords]; simp

/-- Relativistic Lorentz factor `γ_e = (√(1 - ‖ve‖²))⁻¹`. -/
def einsteinGamma (ve : EuclideanSpace ℝ (Fin 2)) : ℝ := (√(1 - ‖ve‖ ^ 2))⁻¹
theorem einsteinGamma_def (ve : EuclideanSpace ℝ (Fin 2)) :
    einsteinGamma ve = (√(1 - ‖ve‖ ^ 2))⁻¹ := by rfl

/-- Einstein relativistic sum `ve ⊕ vs` on the Bloch disk (`0 ⊕ vs = vs`, `‖ve‖ = 1 → ve`). -/
def einsteinAdd (ve vs : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ve = 0 then vs else if ‖ve‖ = 1 then ve else (1 + ⟪ve, vs⟫_ℝ)⁻¹ •
    (ve + √(1 - ‖ve‖ ^ 2) • vs + (⟪ve, vs⟫_ℝ / (1 + √(1 - ‖ve‖ ^ 2))) • ve)

theorem einsteinAdd_def (ve vs : EuclideanSpace ℝ (Fin 2)) :
    einsteinAdd ve vs = if ve = 0 then vs else if ‖ve‖ = 1 then ve else (1 + ⟪ve, vs⟫_ℝ)⁻¹ •
      (ve + √(1 - ‖ve‖ ^ 2) • vs + (⟪ve, vs⟫_ℝ / (1 + √(1 - ‖ve‖ ^ 2))) • ve) := by rfl

/-- Adapted observer identity (`e_a`, `MarkovRebit.tex:1233`): `0 ⊕ vs = vs`. -/
@[simp] theorem einsteinAdd_zero_left (vs : EuclideanSpace ℝ (Fin 2)) :
    einsteinAdd 0 vs = vs := by simp [einsteinAdd_def]

/-- Pure-effect boundary formula for `einsteinAdd`: when `‖ve‖ = 1`, `ve ⊕ vs = ve`. -/
theorem einsteinAdd_of_norm_eq_one {ve : EuclideanSpace ℝ (Fin 2)} (hve : ‖ve‖ = 1)
    (vs : EuclideanSpace ℝ (Fin 2)) : einsteinAdd ve vs = ve := by
  have hne : ve ≠ 0 := norm_ne_zero_iff.mp (by rw [hve]; exact one_ne_zero)
  simp [einsteinAdd_def, hne, hve]

/-- Exact match between `einsteinAdd ve vs` and `MarkovRebit.tex:1204` for `ve ≠ 0`, `‖ve‖ < 1`. -/
theorem einsteinAdd_eq_gamma_formula {ve : EuclideanSpace ℝ (Fin 2)} (hne : ve ≠ 0)
    (hlt : ‖ve‖ < 1) (vs : EuclideanSpace ℝ (Fin 2)) :
    einsteinAdd ve vs = (1 + ⟪ve, vs⟫_ℝ)⁻¹ •
      (ve + (einsteinGamma ve)⁻¹ • vs +
        (einsteinGamma ve * ⟪ve, vs⟫_ℝ / (1 + einsteinGamma ve)) • ve) := by
  simp only [einsteinAdd_def, hne, ↓reduceIte, hlt.ne, einsteinGamma_def, inv_inv]
  have hs_ne : √(1 - ‖ve‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg ve])).ne'
  congr 2; congr 1; rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp; ring

/-- When `‖ve‖ < 1` and `vs ∈ blochDisk`, the Lüders denominator `1 + ⟪ve, vs⟫_ℝ` is positive. -/
theorem one_add_inner_pos_of_norm_lt_one {ve vs : EuclideanSpace ℝ (Fin 2)}
    (hve : ‖ve‖ < 1) (hvs : vs ∈ blochDisk) : 0 < 1 + ⟪ve, vs⟫_ℝ := by
  have hbd := (abs_real_inner_le_norm ve vs).trans
    (mul_le_of_le_one_right (norm_nonneg ve) (mem_blochDisk_iff.mp hvs))
  linarith [(abs_le.mp hbd).1]

/-- When `ve, vs ∈ blochDisk` and `vs ≠ -ve`, the denominator `1 + ⟪ve, vs⟫_ℝ` is nonzero. -/
theorem one_add_inner_ne_zero_of_ne_neg {ve vs : EuclideanSpace ℝ (Fin 2)}
    (hve : ve ∈ blochDisk) (hvs : vs ∈ blochDisk) (hne : vs ≠ -ve) : 1 + ⟪ve, vs⟫_ℝ ≠ 0 := by
  rw [mem_blochDisk_iff] at hve hvs; intro heq
  have hsq : ‖ve + vs‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, show ⟪ve, vs⟫_ℝ = -1 by linarith]
    nlinarith [norm_nonneg ve, norm_nonneg vs]
  exact hne (eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (by nlinarith [norm_nonneg (ve + vs)])))

private lemma cfc_sqrt_rebitEffect {e₀ : ℝ} {ve : EuclideanSpace ℝ (Fin 2)}
    (he₀ : 0 ≤ e₀) (hve : ve ∈ blochDisk) {θ : ℝ}
    (hθ : (rotMat (2 * θ)).toEuclideanLin (blochVec ‖ve‖ 0) = ve) :
    CFC.sqrt (rebitEffect e₀ ve) =
      rotMat θ * Matrix.diagonal ![√(e₀ * (1 + ‖ve‖)), √(e₀ * (1 - ‖ve‖))] * (rotMat θ)ᵀ := by
  rw [mem_blochDisk_iff] at hve
  set D := Matrix.diagonal ![√(e₀ * (1 + ‖ve‖)), √(e₀ * (1 - ‖ve‖))]
  have hB_psd : (rotMat θ * D * (rotMat θ)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using ((posSemidef_diagonal_fin_two_iff _
      _).mpr ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩).mul_mul_conjTranspose_same (rotMat θ)
  have hDD : D * D = Matrix.diagonal ![e₀ * (1 + ‖ve‖), e₀ * (1 - ‖ve‖)] := by
    rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i
    · exact Real.mul_self_sqrt (mul_nonneg he₀ (by linarith [norm_nonneg ve]))
    · exact Real.mul_self_sqrt (mul_nonneg he₀ (by linarith))
  exact CFC.sqrt_unique
    (by rw [rotMat_conj_mul, hDD, ← rebitEffect_eq_rotMat_diagonal e₀ hθ]) hB_psd.nonneg

/-- Unnormalized post-measurement state `ψ_e(s) = η_e^{1/2} ρ_s η_e^{1/2}` (`eq:Lud`). -/
def ludersPostGeneral (e₀ : ℝ) (ve vs : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  CFC.sqrt (rebitEffect e₀ ve) * rebitDensity vs * CFC.sqrt (rebitEffect e₀ ve)
theorem ludersPostGeneral_def (e₀ : ℝ) (ve vs : EuclideanSpace ℝ (Fin 2)) :
    ludersPostGeneral e₀ ve vs =
      CFC.sqrt (rebitEffect e₀ ve) * rebitDensity vs * CFC.sqrt (rebitEffect e₀ ve) := by rfl

/-- Measurement expectation value `⟨e⟩_s = e₀ (1 + ⟪ve, vs⟫_ℝ)` (`MarkovRebit.tex:1194`). -/
def ludersExpectation (e₀ : ℝ) (ve vs : EuclideanSpace ℝ (Fin 2)) : ℝ := e₀ * (1 + ⟪ve, vs⟫_ℝ)
theorem ludersExpectation_def (e₀ : ℝ) (ve vs : EuclideanSpace ℝ (Fin 2)) :
    ludersExpectation e₀ ve vs = e₀ * (1 + ⟪ve, vs⟫_ℝ) := by rfl

/-- The trace of the post-measurement generalized state `ψ_e(s)` equals `⟨e⟩_s`. -/
theorem ludersExpectation_eq_trace {e₀ : ℝ} {ve : EuclideanSpace ℝ (Fin 2)}
    (he₀ : 0 ≤ e₀) (hve : ve ∈ blochDisk) (vs : EuclideanSpace ℝ (Fin 2)) :
    (ludersPostGeneral e₀ ve vs).trace = ludersExpectation e₀ ve vs := by
  rw [ludersPostGeneral_def, rebitEffect_def, (((posSemidef_rebitDensity_iff ve).mpr hve).smul
    (mul_nonneg zero_le_two he₀)).trace_sqrt_mul_mul_sqrt, ludersExpectation_def,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, inner_eq_coords]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    rebitDensity_zero_zero, rebitDensity_zero_one, rebitDensity_one_zero, rebitDensity_one_one]
  ring

private lemma luders_rotFrame_calc {e₀ : ℝ} {ve vs : EuclideanSpace ℝ (Fin 2)}
    (he₀ : 0 ≤ e₀) (hve_disk : ve ∈ blochDisk) (hvs : vs ∈ blochDisk) {θ : ℝ}
    (hθ : (rotMat (2 * θ)).toEuclideanLin (blochVec ‖ve‖ 0) = ve) :
    ludersPostGeneral e₀ ve vs = ludersExpectation e₀ ve vs • rebitDensity (einsteinAdd ve vs) ∧
      einsteinAdd ve vs ∈ blochDisk := by
  have hve : ‖ve‖ ≤ 1 := mem_blochDisk_iff.mp hve_disk
  have hvs_n : ‖vs‖ ≤ 1 := mem_blochDisk_iff.mp hvs
  by_cases hve0 : ve = 0
  · subst hve0
    have hsqrt0 : CFC.sqrt (rebitEffect e₀ 0) = √e₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      CFC.sqrt_unique (by rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt he₀,
        rebitEffect_def, rebitDensity_zero_vec, sigma0_def, smul_smul]; ring_nf)
        (PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
    exact ⟨by rw [ludersPostGeneral_def, hsqrt0, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, Real.mul_self_sqrt he₀, ludersExpectation_def,
      inner_zero_left, add_zero, mul_one, einsteinAdd_zero_left], by simpa using hvs⟩
  · set r := ‖ve‖; set v' := (rotMat (-2 * θ)).toEuclideanLin vs
    have hr_pos : 0 < r := norm_pos_iff.mpr hve0
    have hv'_rot : (rotMat (2 * θ)).toEuclideanLin v' = vs := by simp [v', neg_mul]
    have hvs_mat : rebitDensity vs = rotMat θ * rebitDensity v' * (rotMat θ)ᵀ := by
      rw [← hv'_rot, ← rotMat_conj_rebitDensity]
    have hsqrt := cfc_sqrt_rebitEffect he₀ hve_disk hθ
    have hinner : ⟪ve, vs⟫_ℝ = r * v' 0 := by
      rw [← hθ, ← hv'_rot, inner_rotMat_toEuclideanLin, inner_eq_coords]; simp
    rcases hve.eq_or_lt with hr1 | hr_lt
    · have he1 : einsteinAdd ve vs = ve := einsteinAdd_of_norm_eq_one hr1 vs
      have hD_mid : Matrix.diagonal ![√(e₀ * (1 + r)), √(e₀ * (1 - r))] * rebitDensity v' *
            Matrix.diagonal ![√(e₀ * (1 + r)), √(e₀ * (1 - r))] =
          ludersExpectation e₀ ve vs • rebitDensity (blochVec r 0) := by
        rw [show 1 - r = 0 by linarith, show 1 + r = 2 by linarith, diag_mul_rebit_mul_diag,
          mul_zero, Real.sqrt_zero, mul_zero, zero_pow two_ne_zero, zero_mul,
          Real.sq_sqrt (by linarith), ludersExpectation_def, hinner, hr1, one_mul]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul, rebitDensity_zero_zero,
            rebitDensity_zero_one, rebitDensity_one_zero, rebitDensity_one_one, blochVec_zero,
            blochVec_one] <;> ring
      exact ⟨by rw [ludersPostGeneral_def, hsqrt, hvs_mat, rotMat_conj_mul, rotMat_conj_mul,
        hD_mid, Matrix.mul_smul, Matrix.smul_mul, rotMat_conj_rebitDensity, hθ, he1],
        by rw [he1]; exact hve_disk⟩
    · set s := √(1 - r ^ 2); have hs_sq : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
      have hden_ne : 1 + r * v' 0 ≠ 0 :=
        ne_of_gt (by rw [← hinner]; exact one_add_inner_pos_of_norm_lt_one hr_lt hvs)
      set w' := blochVec ((r + v' 0) / (1 + r * v' 0)) (s * v' 1 / (1 + r * v' 0))
      have hw'_mem : w' ∈ blochDisk := by
        rw [blochVec_mem_blochDisk_iff, div_pow, div_pow, ← add_div, div_le_one (by positivity)]
        have hv'_sq : v' 0 ^ 2 + v' 1 ^ 2 ≤ 1 := by
          rw [← norm_sq_eq_coords, show ‖v'‖ = ‖vs‖ by simp [v']]; nlinarith [norm_nonneg vs]
        have hid : (1 + r * v' 0) ^ 2 - ((r + v' 0) ^ 2 + (s * v' 1) ^ 2) =
            (1 - r ^ 2) * (1 - (v' 0 ^ 2 + v' 1 ^ 2)) := by
          linear_combination (norm := ring) (-v' 1 ^ 2) * hs_sq
        nlinarith [mul_nonneg (show 0 ≤ 1 - r ^ 2 by nlinarith)
          (show 0 ≤ 1 - (v' 0 ^ 2 + v' 1 ^ 2) by linarith)]
      have hLw' : (rotMat (2 * θ)).toEuclideanLin w' = einsteinAdd ve vs := by
        have hw'_d : w' = (1 + ⟪ve, vs⟫_ℝ)⁻¹ •
            (blochVec r 0 + s • v' + (r⁻¹ * (1 - s) * ⟪ve, vs⟫_ℝ) • blochVec 1 0) := by
          rw [hinner]; apply ext_blochVec
          · simp only [w', PiLp.smul_apply, PiLp.add_apply, blochVec_zero, smul_eq_mul]
            field_simp [hr_pos.ne', hden_ne]; ring
          · simp only [w', PiLp.smul_apply, PiLp.add_apply, blochVec_one, smul_eq_mul]
            field_simp [hden_ne]; ring
        have hinv_s : (1 - s) / r ^ 2 = (1 + s)⁻¹ := by
          have h1s : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (1 - r ^ 2)]
          field_simp [hr_pos.ne', h1s]; linarith [hs_sq]
        have hne1 : ‖ve‖ ≠ 1 := hr_lt.ne
        rw [hw'_d, map_smul, map_add, map_add, map_smul, map_smul, hθ, hv'_rot,
          rotMat_blochVec_one_zero hve0 hθ, smul_smul]
        simp only [einsteinAdd_def, hve0, ↓reduceIte, hne1]; congr 2; congr 1
        rw [show (r⁻¹ * (1 - s) * ⟪ve, vs⟫_ℝ) * ‖ve‖⁻¹ = ((1 - s) / r ^ 2) * ⟪ve, vs⟫_ℝ by
          dsimp [r]; ring, hinv_s, div_eq_inv_mul]
      have hD_mid : Matrix.diagonal ![√(e₀ * (1 + r)), √(e₀ * (1 - r))] * rebitDensity v' *
            Matrix.diagonal ![√(e₀ * (1 + r)), √(e₀ * (1 - r))] =
          ludersExpectation e₀ ve vs • rebitDensity w' := by
        have hsq_pm : √(e₀ * (1 + r)) * √(e₀ * (1 - r)) = e₀ * s := by
          rw [← Real.sqrt_mul (mul_nonneg he₀ (by linarith)),
            show e₀ * (1 + r) * (e₀ * (1 - r)) = e₀ ^ 2 * (1 - r ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg e₀), Real.sqrt_sq he₀]
        rw [diag_mul_rebit_mul_diag, Real.sq_sqrt (mul_nonneg he₀ (by linarith)),
          Real.sq_sqrt (mul_nonneg he₀ (by linarith)), hsq_pm, ludersExpectation_def, hinner]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul, rebitDensity_zero_zero,
            rebitDensity_zero_one, rebitDensity_one_zero, rebitDensity_one_one, blochVec_zero,
            blochVec_one, w'] <;> field_simp [hden_ne]
        all_goals ring
      exact ⟨by rw [ludersPostGeneral_def, hsqrt, hvs_mat, rotMat_conj_mul, rotMat_conj_mul,
        hD_mid, Matrix.mul_smul, Matrix.smul_mul, rotMat_conj_rebitDensity, hLw'], by
        rw [← hLw', mem_blochDisk_iff, norm_rotMat_toEuclideanLin]
        exact mem_blochDisk_iff.mp hw'_mem⟩

/-- For any `ve, vs ∈ blochDisk`, the Einstein sum `einsteinAdd ve vs` lies in `blochDisk`. -/
theorem einsteinAdd_mem_blochDisk {ve vs : EuclideanSpace ℝ (Fin 2)}
    (hve : ve ∈ blochDisk) (hvs : vs ∈ blochDisk) : einsteinAdd ve vs ∈ blochDisk :=
  let ⟨_, hθ⟩ := exists_rotMat_blochVec_norm ve; (luders_rotFrame_calc le_rfl hve hvs hθ).2

/-- Lüders measurement identity (`eq:Lud`): `ψ_e(s) = ⟨e⟩_s • ρ_{ve ⊕ vs}`. -/
theorem ludersPostGeneral_eq {e₀ : ℝ} {ve vs : EuclideanSpace ℝ (Fin 2)}
    (he₀ : 0 ≤ e₀) (hve : ve ∈ blochDisk) (hvs : vs ∈ blochDisk) :
    ludersPostGeneral e₀ ve vs = ludersExpectation e₀ ve vs • rebitDensity (einsteinAdd ve vs) :=
  let ⟨_, hθ⟩ := exists_rotMat_blochVec_norm ve; (luders_rotFrame_calc he₀ hve hvs hθ).1

/-- Normalized post-measurement state `φ_e(s) = ⟨e⟩_s⁻¹ ψ_e(s) = ρ_{ve ⊕ vs}`. -/
theorem ludersPostState_eq {e₀ : ℝ} {ve vs : EuclideanSpace ℝ (Fin 2)}
    (he₀ : 0 < e₀) (hve : ve ∈ blochDisk) (hvs : vs ∈ blochDisk) (hne : 1 + ⟪ve, vs⟫_ℝ ≠ 0) :
    (ludersExpectation e₀ ve vs)⁻¹ • ludersPostGeneral e₀ ve vs =
      rebitDensity (einsteinAdd ve vs) := by
  have hexp_ne : ludersExpectation e₀ ve vs ≠ 0 := mul_ne_zero he₀.ne' hne
  rw [ludersPostGeneral_eq he₀.le hve hvs, smul_smul, inv_mul_cancel₀ hexp_ne, one_smul]

/-! ### Part 3: Cortese base-2 relative entropy and Data Processing Inequality (`eq:DPI`) -/

/-- Base-2 quantum relative entropy `R(ρ ‖ σ) = (log 2)⁻¹ * D(ρ ‖ σ)` on `2 × 2` matrices. -/
def rebitRelativeEntropy (ρ σ : Matrix (Fin 2) (Fin 2) ℝ) : EReal :=
  (((Real.log 2)⁻¹ : ℝ) : EReal) * Matrix.relativeEntropy ρ σ
theorem rebitRelativeEntropy_def (ρ σ : Matrix (Fin 2) (Fin 2) ℝ) :
    rebitRelativeEntropy ρ σ = (((Real.log 2)⁻¹ : ℝ) : EReal) * Matrix.relativeEntropy ρ σ := by rfl

/-- Nonnegativity of `rebitRelativeEntropy` on density matrices. -/
theorem rebitRelativeEntropy_nonneg {ρ σ : Matrix (Fin 2) (Fin 2) ℝ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : 0 ≤ rebitRelativeEntropy ρ σ := by
  rw [rebitRelativeEntropy_def]
  exact mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_pos one_lt_two).le))
    (hρ.relativeEntropy_nonneg hσ)

/-- Exact base-2 relative entropy against the achromatic state `ρ₀ = σ₀ / 2`. -/
theorem rebitRelativeEntropy_achromatic (vs : EuclideanSpace ℝ (Fin 2)) :
    rebitRelativeEntropy (rebitDensity vs) achromaticState =
      ((1 - (rebitDensity vs).vonNeumannEntropy / Real.log 2 : ℝ) : EReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [rebitRelativeEntropy_def, show achromaticState = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      by rw [achromaticState_eq_half_sigma0, sigma0_def]; norm_num,
    (isHermitian_rebitDensity vs).relativeEntropy_smul_one (by norm_num), trace_rebitDensity,
    RCLike.one_re, mul_one, Real.log_inv, sub_neg_eq_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  field_simp [hlog2]; ring

private lemma vonNeumannEntropy_rebitDensity_of_norm_lt_one {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ < 1) : (rebitDensity v).vonNeumannEntropy =
      Real.log 2 - (1 / 2 : ℝ) * Real.log (1 - ‖v‖ ^ 2) -
        (‖v‖ / 2) * Real.log ((1 + ‖v‖) / (1 - ‖v‖)) := by
  obtain ⟨θ, hθ⟩ := exists_rotMat_blochVec_norm v
  have h1p : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
  have h1m : 0 < 1 - ‖v‖ := by linarith
  rw [rebitDensity_eq_rotMat_diagonal hθ, ← conjTranspose_eq_transpose_of_trivial,
    vonNeumannEntropy_conj_of_conjTranspose_mul_self (rotMat_conjTranspose_mul_self θ),
    vonNeumannEntropy_def, cfc_diagonal_fin_two, trace_diagonal]
  simp only [RCLike.re_to_real, Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.negMulLog]
  rw [Real.log_div h1p.ne' (by norm_num), Real.log_div h1m.ne' (by norm_num),
    show 1 - ‖v‖ ^ 2 = (1 + ‖v‖) * (1 - ‖v‖) by ring, Real.log_mul h1p.ne' h1m.ne',
    Real.log_div h1p.ne' h1m.ne']; ring

private lemma vonNeumannEntropy_rebitDensity_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) : (rebitDensity v).vonNeumannEntropy = 0 := by
  obtain ⟨θ, hθ⟩ := exists_rotMat_blochVec_norm v
  rw [rebitDensity_eq_rotMat_diagonal hθ, ← conjTranspose_eq_transpose_of_trivial,
    vonNeumannEntropy_conj_of_conjTranspose_mul_self (rotMat_conjTranspose_mul_self θ),
    vonNeumannEntropy_def, cfc_diagonal_fin_two, trace_diagonal]; simp [hv, Real.negMulLog]

private lemma trace_rebitDensity_mul_cfc_log_rebitDensity {vs vt : EuclideanSpace ℝ (Fin 2)}
    (hvt : ‖vt‖ < 1) :
    (rebitDensity vs * cfc Real.log (rebitDensity vt)).trace =
      (1 / 2 : ℝ) * Real.log (1 - ‖vt‖ ^ 2) - Real.log 2 +
        (‖vs‖ * Real.cos (InnerProductGeometry.angle vs vt) / 2) *
          Real.log ((1 + ‖vt‖) / (1 - ‖vt‖)) := by
  by_cases hvt0 : vt = 0
  · subst hvt0; rw [rebitDensity_zero_vec, sigma0_def, ← Algebra.algebraMap_eq_smul_one,
      cfc_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, trace_rebitDensity, smul_eq_mul, mul_one, one_div, Real.log_inv]; simp
  · obtain ⟨θ, hθ⟩ := exists_rotMat_blochVec_norm vt
    set r := ‖vt‖; have h1p : 0 < 1 + r := by linarith [norm_nonneg vt]
    have h1m : 0 < 1 - r := by linarith
    set a := Real.log ((1 + r) / 2); set b := Real.log ((1 - r) / 2)
    have hrot_s1 : rotMat θ * sigma1 * (rotMat θ)ᵀ =
        (vt 0 / r) • sigma1 + (vt 1 / r) • sigma2 := by
      have hs1 : sigma1 = (2 : ℝ) • rebitDensity (blochVec 1 0) - sigma0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
      rw [hs1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        rotMat_conj_rebitDensity, rotMat_blochVec_one_zero hvt0 hθ, sigma0_def, Matrix.mul_one,
        rotMat_mul_transpose, rebitDensity_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul, r]
    have htr1 : (rebitDensity vs * sigma1).trace = vs 0 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have htr2 : (rebitDensity vs * sigma2).trace = vs 1 := by simp [Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_two]
    rw [rebitDensity_eq_rotMat_diagonal hθ, ← conjTranspose_eq_transpose_of_trivial,
      cfc_conj_of_conjTranspose_mul_self (rotMat_conjTranspose_mul_self θ) Real.log_zero,
      conjTranspose_eq_transpose_of_trivial, cfc_diagonal_fin_two,
      show Matrix.diagonal (Real.log ∘ ![(1 + ‖vt‖) / 2, (1 - ‖vt‖) / 2]) =
        Matrix.diagonal ![a, b] from
          congrArg Matrix.diagonal (by ext i; fin_cases i; all_goals rfl),
      ← scaleMat_def, scaleMat_eq_pauli, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, sigma0_def, Matrix.mul_one,
      rotMat_mul_transpose, ← sigma0_def, hrot_s1]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      mul_sigma0, trace_rebitDensity, htr1, htr2, mul_one]
    have hab1 : (a + b) / 2 = (1 / 2 : ℝ) * Real.log (1 - r ^ 2) - Real.log 2 := by
      dsimp [a, b]; rw [Real.log_div h1p.ne' (by norm_num), Real.log_div h1m.ne' (by norm_num),
        show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.log_mul h1p.ne' h1m.ne']; ring
    have hab2 : (a - b) / 2 = (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
      dsimp [a, b]; rw [Real.log_div h1p.ne' (by norm_num), Real.log_div h1m.ne' (by norm_num),
        Real.log_div h1p.ne' h1m.ne']; ring
    rw [hab1, hab2, show vt 0 / r * vs 0 + vt 1 / r * vs 1 =
      ‖vs‖ * Real.cos (InnerProductGeometry.angle vs vt) by
        rw [norm_mul_cos_angle_eq_inner_div_norm, inner_eq_coords]; dsimp [r]; ring]; ring

private lemma ker_rebitDensity_le_of_norm_lt_one (vs : EuclideanSpace ℝ (Fin 2))
    {vt : EuclideanSpace ℝ (Fin 2)} (hvt : ‖vt‖ < 1) :
    LinearMap.ker (rebitDensity vt).mulVecLin ≤ LinearMap.ker (rebitDensity vs).mulVecLin := by
  obtain ⟨θ, hθ⟩ := exists_rotMat_blochVec_norm vt
  have hdiag : (Matrix.diagonal ![(1 + ‖vt‖) / 2, (1 - ‖vt‖) / 2]).PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> simp <;> linarith [norm_nonneg vt]
  have hpos : (rebitDensity vt).PosDef := by
    rw [rebitDensity_eq_rotMat_diagonal hθ, ← conjTranspose_eq_transpose_of_trivial]
    exact hdiag.mul_mul_conjTranspose_same fun u w h ↦ by
      simpa [Matrix.vecMul_vecMul, ← rotMat_add] using congrArg (· ᵥ* rotMat (-θ)) h
  rw [LinearMap.ker_eq_bot.mpr hpos.mulVec_injective]; exact bot_le

/-- Cortese base-2 relative entropy formula (`MarkovRebit.tex:1218-1219`) for `‖vs‖, ‖vt‖ < 1`. -/
theorem rebitRelativeEntropy_cortese_lt {vs vt : EuclideanSpace ℝ (Fin 2)}
    (hvs : ‖vs‖ < 1) (hvt : ‖vt‖ < 1) :
    rebitRelativeEntropy (rebitDensity vs) (rebitDensity vt) =
      (((1 / 2 : ℝ) * Real.logb 2 (1 - ‖vs‖ ^ 2) +
          (‖vs‖ / 2) * Real.logb 2 ((1 + ‖vs‖) / (1 - ‖vs‖)) -
          (1 / 2 : ℝ) * Real.logb 2 (1 - ‖vt‖ ^ 2) -
          (‖vs‖ * Real.cos (InnerProductGeometry.angle vs vt) / 2) *
            Real.logb 2 ((1 + ‖vt‖) / (1 - ‖vt‖)) : ℝ) : EReal) := by
  rw [rebitRelativeEntropy_def,
    (isHermitian_rebitDensity vs).relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (ker_rebitDensity_le_of_norm_lt_one vs hvt), ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    RCLike.re_to_real, vonNeumannEntropy_rebitDensity_of_norm_lt_one hvs,
    trace_rebitDensity_mul_cfc_log_rebitDensity hvt]; simp only [Real.logb, div_eq_inv_mul]; ring

/-- Cortese base-2 relative entropy formula for a pure state `‖vs‖ = 1` vs. `‖vt‖ < 1`. -/
theorem rebitRelativeEntropy_cortese_pure {vs vt : EuclideanSpace ℝ (Fin 2)}
    (hvs : ‖vs‖ = 1) (hvt : ‖vt‖ < 1) :
    rebitRelativeEntropy (rebitDensity vs) (rebitDensity vt) =
      ((1 - (1 / 2 : ℝ) * Real.logb 2 (1 - ‖vt‖ ^ 2) -
          (Real.cos (InnerProductGeometry.angle vs vt) / 2) *
            Real.logb 2 ((1 + ‖vt‖) / (1 - ‖vt‖)) : ℝ) : EReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [rebitRelativeEntropy_def,
    (isHermitian_rebitDensity vs).relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (ker_rebitDensity_le_of_norm_lt_one vs hvt), ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    RCLike.re_to_real, vonNeumannEntropy_rebitDensity_of_norm_eq_one hvs,
    trace_rebitDensity_mul_cfc_log_rebitDensity hvt, hvs, one_mul]
  simp only [Real.logb, div_eq_inv_mul]; field_simp [hlog2]; ring

/-- **Data Processing Inequality (`eq:DPI`)** for base-2 relative entropy under CPTP maps. -/
theorem rebitRelativeEntropy_le_of_isCPTP
    {Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ : Matrix.IsCompletelyPositiveMap Φ) (htr : Matrix.IsTracePreservingMap Φ)
    {ρ σ : Matrix (Fin 2) (Fin 2) ℝ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rebitRelativeEntropy (Φ ρ) (Φ σ) ≤ rebitRelativeEntropy ρ σ := by
  simp only [rebitRelativeEntropy_def]
  exact mul_le_mul_of_nonneg_left (hΦ.relativeEntropy_le htr hρ hσ)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_pos one_lt_two).le))

/-- **Data Processing Inequality (`eq:DPI`)** specialized to `rebitLinearMap A w lam₃`. -/
theorem rebitRelativeEntropy_rebitLinearMap_le {A : Matrix (Fin 2) (Fin 2) ℝ}
    {w vs vt : EuclideanSpace ℝ (Fin 2)} {lam₃ : ℝ}
    (hCP : Matrix.IsCompletelyPositiveMap (rebitLinearMap A w lam₃))
    (hvs : vs ∈ blochDisk) (hvt : vt ∈ blochDisk) :
    rebitRelativeEntropy (rebitDensity (A.toEuclideanLin vs + w))
        (rebitDensity (A.toEuclideanLin vt + w)) ≤
      rebitRelativeEntropy (rebitDensity vs) (rebitDensity vt) := by
  rw [← rebitLinearMap_rebitDensity A w lam₃ vs, ← rebitLinearMap_rebitDensity A w lam₃ vt]
  exact rebitRelativeEntropy_le_of_isCPTP hCP (isTracePreservingMap_rebitLinearMap A w lam₃)
    ((posSemidef_rebitDensity_iff vs).mpr hvs) ((posSemidef_rebitDensity_iff vt).mpr hvt)

end Papers.arxiv_2606_08117
end
