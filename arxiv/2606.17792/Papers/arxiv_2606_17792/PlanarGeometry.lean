module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Early, Stanislav Volkov, "The Loss of
   Tension in an Infinite Membrane with Holes of Decaying Spatial Density", arXiv:2606.17792,
   https://arxiv.org/abs/2606.17792. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17792.Model
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Annular Sectors and Seed Convex-Hull Covering Geometry

This module develops the planar Euclidean annular-sector geometry used in Early and Volkov
(`arXiv:2606.17792`, Section 2):

- `Papers.«arxiv-2606.17792».unitVec` and `Papers.«arxiv-2606.17792».sectorArg`: unit direction
  vectors `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)` and measurable polar angles in `(-π, π]`.
- `Papers.«arxiv-2606.17792».annulus` and `Papers.«arxiv-2606.17792».annularSector`: concentric
  annuli `B_{r₂}(z₀) \ B_{r₁}(z₀)` partitioned into `K` equal measurable annular sectors with
  exact Lebesgue area `(π / K) * (r₂² - r₁²)` and chord-diameter bounds.
- `Papers.«arxiv-2606.17792».closedBall_subset_tensionStep_of_sector_hits`: deterministic covering
  step of Lemma 2.5 (`\label{lem1}`) showing that hitting all `⌊13 R⌋` annular sectors of
  `Q_R(z₀)` with unit discs covers `B_R(z₀)` in one step of `tensionStep`.

## Source correspondence

- `article.tex`:
  - Lemma 2.5 (`\label{lem1}`, sector geometry and seed covering):
    `Papers.«arxiv-2606.17792».dist_le_of_mem_annularSector`,
    `Papers.«arxiv-2606.17792».dist_le_of_mem_adj_annularSector`,
    `Papers.«arxiv-2606.17792».volume_annularSector`,
    `Papers.«arxiv-2606.17792».closedBall_subset_tensionStep_of_sector_hits`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2606_17792

/-! ### Polar unit vectors and polar angle in `(-π, π]` -/

/-- The unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

/-- Defining equation for `unitVec`. -/
theorem unitVec_def (θ : ℝ) :
    unitVec θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ] := by
  simp only [unitVec]

@[simp]
theorem unitVec_apply_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := by
  simp [unitVec]

@[simp]
theorem unitVec_apply_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := by
  simp [unitVec]

/-- Every `unitVec θ` has Euclidean norm `1`. -/
@[simp]
theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Chord length between two unit vectors is bounded by the angle difference. -/
theorem norm_sub_unitVec_le (θ₁ θ₂ : ℝ) : ‖unitVec θ₁ - unitVec θ₂‖ ≤ |θ₁ - θ₂| := by
  have hsq : ‖unitVec θ₁ - unitVec θ₂‖ ^ 2 ≤ (θ₁ - θ₂) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, unitVec_apply_zero, unitVec_apply_one, Real.norm_eq_abs, sq_abs]
    have htrig : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have hcos : Real.cos θ₁ - Real.cos θ₂ =
          -2 * Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2) := by
        simpa using Real.cos_sub_cos θ₁ θ₂
      have hsin : Real.sin θ₁ - Real.sin θ₂ =
          2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ + θ₂) / 2) := by
        simpa using Real.sin_sub_sin θ₁ θ₂
      rw [hcos, hsin]
      calc
        (-2 * Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 +
            (2 * Real.sin ((θ₁ - θ₂) / 2) * Real.cos ((θ₁ + θ₂) / 2)) ^ 2 =
            4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 *
              (Real.sin ((θ₁ + θ₂) / 2) ^ 2 + Real.cos ((θ₁ + θ₂) / 2) ^ 2) := by ring
        _ = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [htrig]
    have hsin_le : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| :=
      Real.abs_sin_le_abs
    have hsin_sq : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
      nlinarith [abs_nonneg (Real.sin ((θ₁ - θ₂) / 2)), abs_nonneg ((θ₁ - θ₂) / 2),
        sq_abs (Real.sin ((θ₁ - θ₂) / 2)), sq_abs ((θ₁ - θ₂) / 2)]
    linarith
  nlinarith [norm_nonneg (unitVec θ₁ - unitVec θ₂), abs_nonneg (θ₁ - θ₂), sq_abs (θ₁ - θ₂)]

/-- Distance bound between two planar points in polar coordinates. -/
theorem norm_smul_sub_smul_le {r₁ r₂ R θ₁ θ₂ α : ℝ}
    (hr₂ : 0 ≤ r₂) (hr₂R : r₂ ≤ R) (hθ : |θ₁ - θ₂| ≤ α) :
    ‖r₁ • unitVec θ₁ - r₂ • unitVec θ₂‖ ≤ |r₁ - r₂| + R * α := by
  have hdecomp : r₁ • unitVec θ₁ - r₂ • unitVec θ₂ =
      (r₁ - r₂) • unitVec θ₁ + r₂ • (unitVec θ₁ - unitVec θ₂) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hdecomp]
  calc
    ‖(r₁ - r₂) • unitVec θ₁ + r₂ • (unitVec θ₁ - unitVec θ₂)‖ ≤
        ‖(r₁ - r₂) • unitVec θ₁‖ + ‖r₂ • (unitVec θ₁ - unitVec θ₂)‖ := norm_add_le _ _
    _ = |r₁ - r₂| + r₂ * ‖unitVec θ₁ - unitVec θ₂‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₂]
    _ ≤ |r₁ - r₂| + R * α := by
        have h1 : r₂ * ‖unitVec θ₁ - unitVec θ₂‖ ≤ R * α :=
          mul_le_mul hr₂R ((norm_sub_unitVec_le θ₁ θ₂).trans hθ)
            (norm_nonneg _) (hr₂.trans hr₂R)
        linarith

private def toComplex (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (z 0 : ℂ) + (z 1 : ℂ) * Complex.I

private lemma toComplex_re (z : EuclideanSpace ℝ (Fin 2)) : (toComplex z).re = z 0 := by
  simp [toComplex]

private lemma toComplex_im (z : EuclideanSpace ℝ (Fin 2)) : (toComplex z).im = z 1 := by
  simp [toComplex]

private lemma norm_toComplex (z : EuclideanSpace ℝ (Fin 2)) : ‖toComplex z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, toComplex_re, toComplex_im,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [sq]

/-- The polar angle of `z ∈ EuclideanSpace ℝ (Fin 2)` in `(-π, π]`. -/
def sectorArg (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (toComplex z)

/-- Defining equation for `sectorArg`. -/
theorem sectorArg_def (z : EuclideanSpace ℝ (Fin 2)) :
    sectorArg z = Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) := by
  simp only [sectorArg, toComplex]

/-- `sectorArg` is Borel measurable. -/
@[fun_prop]
theorem measurable_sectorArg : Measurable sectorArg := by
  have htc : Measurable toComplex := by
    unfold toComplex
    fun_prop
  exact Complex.measurable_arg.comp htc

/-- For any vector `z`, `sectorArg z` lies in `(-π, π]`. -/
theorem sectorArg_mem_Ioc (z : EuclideanSpace ℝ (Fin 2)) :
    sectorArg z ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc (toComplex z)

/-- Polar decomposition `z = ‖z‖ • unitVec (sectorArg z)`. -/
theorem eq_norm_smul_unitVec_sectorArg (z : EuclideanSpace ℝ (Fin 2)) :
    z = ‖z‖ • unitVec (sectorArg z) := by
  have hcomplex : (‖toComplex z‖ : ℂ) *
      (Complex.cos (Complex.arg (toComplex z)) +
        Complex.sin (Complex.arg (toComplex z)) * Complex.I) = toComplex z :=
    Complex.norm_mul_cos_add_sin_mul_I (toComplex z)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hcomplex
  ext i
  fin_cases i
  · have hre := congrArg Complex.re hcomplex
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, zero_mul, sub_zero,
      norm_toComplex, toComplex_re] at hre
    simpa [sectorArg] using hre.symm
  · have him := congrArg Complex.im hcomplex
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_mul,
      norm_toComplex, toComplex_im] at him
    simpa [sectorArg] using him.symm

/-! ### Annuli and equal annular sectors -/

/-- The closed annulus `{z | r₁ ≤ ‖z - z₀‖ ≤ r₂}` around `z₀`. -/
def annulus (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}

/-- Defining equation for `annulus`. -/
theorem annulus_def (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    annulus z₀ r₁ r₂ = {z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂} := by
  simp only [annulus]

/-- Membership characterization for `annulus`. -/
@[simp]
theorem mem_annulus_iff {z₀ z : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} :
    z ∈ annulus z₀ r₁ r₂ ↔ r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂ := by
  simp only [annulus_def, mem_ofPred_eq]

/-- Lower polar angle `-π + 2π j / K` of the `j`-th sector among `K` equal sectors. -/
def sectorAngleLow (K : ℕ) (j : Fin K) : ℝ :=
  -Real.pi + 2 * Real.pi * (j : ℝ) / (K : ℝ)

/-- Defining equation for `sectorAngleLow`. -/
theorem sectorAngleLow_def (K : ℕ) (j : Fin K) :
    sectorAngleLow K j = -Real.pi + 2 * Real.pi * (j : ℝ) / (K : ℝ) := by
  simp only [sectorAngleLow]

/-- Upper polar angle `-π + 2π (j + 1) / K` of the `j`-th sector among `K` equal sectors. -/
def sectorAngleHigh (K : ℕ) (j : Fin K) : ℝ :=
  -Real.pi + 2 * Real.pi * ((j : ℝ) + 1) / (K : ℝ)

/-- Defining equation for `sectorAngleHigh`. -/
theorem sectorAngleHigh_def (K : ℕ) (j : Fin K) :
    sectorAngleHigh K j = -Real.pi + 2 * Real.pi * ((j : ℝ) + 1) / (K : ℝ) := by
  simp only [sectorAngleHigh]

/-- Angular width `2π / K` of each sector among `K` equal sectors. -/
theorem sectorAngleHigh_sub_low {K : ℕ} (hK : 0 < K) (j : Fin K) :
    sectorAngleHigh K j - sectorAngleLow K j = 2 * Real.pi / (K : ℝ) := by
  simp only [sectorAngleHigh_def, sectorAngleLow_def]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKne]
  ring

/-- The `j`-th equal annular sector of `annulus z₀ r₁ r₂` among `K` sectors. -/
def annularSector (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) (K : ℕ) (j : Fin K) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂ ∧
    sectorArg (z - z₀) ∈ Set.Ioc (sectorAngleLow K j) (sectorAngleHigh K j)}

/-- Defining equation for `annularSector`. -/
theorem annularSector_def (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) (K : ℕ) (j : Fin K) :
    annularSector z₀ r₁ r₂ K j =
      {z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂ ∧
        sectorArg (z - z₀) ∈ Set.Ioc (sectorAngleLow K j) (sectorAngleHigh K j)} := by
  simp only [annularSector]

/-- Membership characterization for `annularSector`. -/
@[simp]
theorem mem_annularSector_iff {z₀ z : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    {K : ℕ} {j : Fin K} :
    z ∈ annularSector z₀ r₁ r₂ K j ↔
      r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂ ∧
        sectorArg (z - z₀) ∈ Set.Ioc (sectorAngleLow K j) (sectorAngleHigh K j) := by
  simp only [annularSector_def, mem_ofPred_eq]

/-- Every annular sector is Borel measurable. -/
theorem measurableSet_annularSector (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ)
    (K : ℕ) (j : Fin K) :
    MeasurableSet (annularSector z₀ r₁ r₂ K j) := by
  have hnorm : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - z₀‖) := by fun_prop
  have harg : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ sectorArg (z - z₀)) :=
    measurable_sectorArg.comp (measurable_id.sub measurable_const)
  have hset : annularSector z₀ r₁ r₂ K j =
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - z₀‖) ⁻¹' Set.Ici r₁ ∩
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - z₀‖) ⁻¹' Set.Iic r₂) ∩
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ sectorArg (z - z₀)) ⁻¹'
        Set.Ioc (sectorAngleLow K j) (sectorAngleHigh K j) := by
    ext z
    simp [and_assoc]
  rw [hset]
  exact ((measurableSet_Ici.preimage hnorm).inter (measurableSet_Iic.preimage hnorm)).inter
    (measurableSet_Ioc.preimage harg)

/-- Every annular sector is contained in the ambient annulus. -/
theorem annularSector_subset_annulus (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ)
    (K : ℕ) (j : Fin K) :
    annularSector z₀ r₁ r₂ K j ⊆ annulus z₀ r₁ r₂ := by
  intro z hz
  rw [mem_annularSector_iff] at hz
  rw [mem_annulus_iff]
  exact ⟨hz.1, hz.2.1⟩

/-- The `K` annular sectors of an annulus are pairwise disjoint. -/
theorem annularSector_pairwise_disjoint (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) (K : ℕ) :
    Pairwise (Disjoint on annularSector z₀ r₁ r₂ K) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_annularSector_iff] at hz₁ hz₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : sectorAngleHigh K j₁ ≤ sectorAngleLow K j₂ := by
      simp only [sectorAngleHigh_def, sectorAngleLow_def]
      have hcast : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hmul : 2 * Real.pi * ((j₁ : ℝ) + 1) / (K : ℝ) ≤
          2 * Real.pi * (j₂ : ℝ) / (K : ℝ) := by gcongr
      linarith
    exact not_lt_of_ge hle (hz₂.2.2.1.trans_le hz₁.2.2.2)
  · have hle : sectorAngleHigh K j₂ ≤ sectorAngleLow K j₁ := by
      simp only [sectorAngleHigh_def, sectorAngleLow_def]
      have hcast : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hmul : 2 * Real.pi * ((j₂ : ℝ) + 1) / (K : ℝ) ≤
          2 * Real.pi * (j₁ : ℝ) / (K : ℝ) := by gcongr
      linarith
    exact not_lt_of_ge hle (hz₁.2.2.1.trans_le hz₂.2.2.2)

/-- For `0 < r₁` and `0 < K`, the `K` annular sectors cover the entire annulus. -/
theorem annulus_subset_iUnion_annularSector {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) {K : ℕ} (hK : 0 < K) :
    annulus z₀ r₁ r₂ ⊆ ⋃ j : Fin K, annularSector z₀ r₁ r₂ K j := by
  intro z hz
  rw [mem_annulus_iff] at hz
  have hzne : z - z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    linarith [hz.1]
  have harg := sectorArg_mem_Ioc (z - z₀)
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let t := (sectorArg (z - z₀) + Real.pi) * (K : ℝ) / (2 * Real.pi)
  have ht_pos : 0 < t := by
    have h1 : 0 < sectorArg (z - z₀) + Real.pi := by linarith [harg.1]
    positivity
  have ht_le : t ≤ (K : ℝ) := by
    have h1 : sectorArg (z - z₀) + Real.pi ≤ 2 * Real.pi := by linarith [harg.2]
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let idx := ⌈t⌉₊ - 1
  have hidx_lt : idx < K := by
    have hceil_le : ⌈t⌉₊ ≤ K := Nat.ceil_le.mpr ht_le
    have hceil_pos : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht_pos).ne'
    omega
  refine mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, ?_⟩
  rw [mem_annularSector_iff]
  refine ⟨hz.1, hz.2, ?_, ?_⟩
  · simp only [sectorAngleLow_def, idx]
    have hceil_pos : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht_pos).ne'
    have hcast : ((⌈t⌉₊ - 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) - (1 : ℕ) := Nat.cast_sub hceil_pos
    rw [hcast, Nat.cast_one]
    have hlt_ceil : (⌈t⌉₊ : ℝ) - 1 < t := by linarith [Nat.ceil_lt_add_one ht_pos.le]
    dsimp [t] at hlt_ceil
    rw [lt_div_iff₀ (by positivity)] at hlt_ceil
    rw [neg_add_eq_sub, sub_lt_iff_lt_add, div_lt_iff₀ hKpos]
    nlinarith
  · simp only [sectorAngleHigh_def, idx]
    have hceil_pos : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht_pos).ne'
    have hcast : ((⌈t⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈t⌉₊ : ℝ) := by
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
    rw [hcast]
    have hle_ceil : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    dsimp [t] at hle_ceil
    rw [div_le_iff₀ (by positivity)] at hle_ceil
    rw [neg_add_eq_sub, le_sub_iff_add_le, le_div_iff₀ hKpos]
    nlinarith

/-- Maximum distance between two points in the same annular sector (`Lemma 2.5 (a)`). -/
theorem dist_le_of_mem_annularSector {z₀ z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ : ℝ} {K : ℕ} (hK : 0 < K) {j : Fin K}
    (hz₁ : z₁ ∈ annularSector z₀ r₁ r₂ K j) (hz₂ : z₂ ∈ annularSector z₀ r₁ r₂ K j) :
    ‖z₁ - z₂‖ ≤ (r₂ - r₁) + r₂ * (2 * Real.pi / (K : ℝ)) := by
  rw [mem_annularSector_iff] at hz₁ hz₂
  have heq : z₁ - z₂ = (z₁ - z₀) - (z₂ - z₀) := by abel
  rw [heq, eq_norm_smul_unitVec_sectorArg (z₁ - z₀), eq_norm_smul_unitVec_sectorArg (z₂ - z₀)]
  have habs_r : |‖z₁ - z₀‖ - ‖z₂ - z₀‖| ≤ r₂ - r₁ := by
    rw [abs_le]
    constructor <;> linarith [hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1]
  have habs_θ : |sectorArg (z₁ - z₀) - sectorArg (z₂ - z₀)| ≤ 2 * Real.pi / (K : ℝ) := by
    rw [abs_le, ← sectorAngleHigh_sub_low hK j]
    constructor <;> linarith [hz₁.2.2.1, hz₁.2.2.2, hz₂.2.2.1, hz₂.2.2.2]
  have hle := norm_smul_sub_smul_le (r₁ := ‖z₁ - z₀‖) (norm_nonneg _) hz₂.2.1 habs_θ
  linarith

/-- Maximum distance between two points in adjacent annular sectors (`Lemma 2.5 (b)`). -/
theorem dist_le_of_mem_adj_annularSector {z₀ z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ : ℝ} {K : ℕ} (hK : 0 < K) {j₁ j₂ : Fin K}
    (hadj : (j₂ : ℕ) = (j₁ : ℕ) + 1)
    (hz₁ : z₁ ∈ annularSector z₀ r₁ r₂ K j₁) (hz₂ : z₂ ∈ annularSector z₀ r₁ r₂ K j₂) :
    ‖z₁ - z₂‖ ≤ (r₂ - r₁) + r₂ * (4 * Real.pi / (K : ℝ)) := by
  rw [mem_annularSector_iff] at hz₁ hz₂
  have heq : z₁ - z₂ = (z₁ - z₀) - (z₂ - z₀) := by abel
  rw [heq, eq_norm_smul_unitVec_sectorArg (z₁ - z₀), eq_norm_smul_unitVec_sectorArg (z₂ - z₀)]
  have habs_r : |‖z₁ - z₀‖ - ‖z₂ - z₀‖| ≤ r₂ - r₁ := by
    rw [abs_le]
    constructor <;> linarith [hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1]
  have hlow_eq : sectorAngleLow K j₂ = sectorAngleHigh K j₁ := by
    simp only [sectorAngleLow_def, sectorAngleHigh_def, hadj, Nat.cast_add, Nat.cast_one]
  have habs_θ : |sectorArg (z₁ - z₀) - sectorArg (z₂ - z₀)| ≤ 4 * Real.pi / (K : ℝ) := by
    rw [abs_le]
    have hspan₁ := sectorAngleHigh_sub_low hK j₁
    have hspan₂ := sectorAngleHigh_sub_low hK j₂
    have h4 : 4 * Real.pi / (K : ℝ) = 2 * Real.pi / (K : ℝ) + 2 * Real.pi / (K : ℝ) := by ring
    constructor <;> linarith [hz₁.2.2.1, hz₁.2.2.2, hz₂.2.2.1, hz₂.2.2.2, hlow_eq]
  have hle := norm_smul_sub_smul_le (r₁ := ‖z₁ - z₀‖) (norm_nonneg _) hz₂.2.1 habs_θ
  linarith

/-! ### Exact Lebesgue area of an annular sector via polar coordinates -/

private def planeMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma volume_preserving_planeMeasEquiv :
    MeasurePreserving planeMeasEquiv (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma planeMeasEquiv_symm_coord_zero (p : ℝ × ℝ) :
    (planeMeasEquiv.symm p) 0 = p.1 := rfl

private lemma planeMeasEquiv_symm_coord_one (p : ℝ × ℝ) :
    (planeMeasEquiv.symm p) 1 = p.2 := rfl

private lemma volume_annularSector_zero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    {K : ℕ} (hK : 2 ≤ K) (j : Fin K) :
    volume (annularSector 0 r₁ r₂ K j) =
      ENNReal.ofReal ((Real.pi / (K : ℝ)) * (r₂ ^ 2 - r₁ ^ 2)) := by
  have hKpos : 0 < K := by omega
  have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  let θ₁ := sectorAngleLow K j
  let θ₂ := sectorAngleHigh K j
  have hθ₁_gt : -Real.pi ≤ θ₁ := by
    dsimp [θ₁]
    rw [sectorAngleLow_def]
    have : 0 ≤ 2 * Real.pi * (j : ℝ) / (K : ℝ) := by positivity
    linarith
  have hθ₂_lt : θ₂ ≤ Real.pi := by
    dsimp [θ₂]
    rw [sectorAngleHigh_def]
    have hj : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
    have hmul : 2 * Real.pi * ((j : ℝ) + 1) ≤ 2 * Real.pi * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    have hdiv : 2 * Real.pi * ((j : ℝ) + 1) / (K : ℝ) ≤ 2 * Real.pi :=
      (div_le_iff₀ hKreal).mpr hmul
    linarith
  let T : Set (ℝ × ℝ) := planeMeasEquiv '' (annularSector 0 r₁ r₂ K j)
  have hT_meas : MeasurableSet T :=
    planeMeasEquiv.measurableSet_image.mpr (measurableSet_annularSector 0 r₁ r₂ K j)
  have hvol_T : volume (annularSector 0 r₁ r₂ K j) = volume T := by
    rw [← volume_preserving_planeMeasEquiv.measure_preimage hT_meas.nullMeasurableSet,
      planeMeasEquiv.preimage_image]
  rw [hvol_T, ← lintegral_indicator_one hT_meas, ← lintegral_comp_polarCoord_symm]
  let Rbox : Set (ℝ × ℝ) := Set.Icc r₁ r₂ ×ˢ Set.Ioc θ₁ θ₂
  have hRbox_meas : MeasurableSet Rbox := measurableSet_Icc.prod measurableSet_Ioc
  have hind_eq : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • T.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) =
        (Rbox ∩ polarCoord.target).indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) p := by
    rintro ⟨r, θ⟩ hp_tgt
    obtain ⟨hrpos, hθmem⟩ := hp_tgt
    have hnorm : ‖planeMeasEquiv.symm (polarCoord.symm (r, θ)) - 0‖ = r := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [planeMeasEquiv_symm_coord_zero, planeMeasEquiv_symm_coord_one,
        polarCoord_symm_apply, Real.norm_eq_abs, sq_abs]
      have hring : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc
          (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
              r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hring, Real.sqrt_sq hrpos.le]
    have harg : sectorArg (planeMeasEquiv.symm (polarCoord.symm (r, θ)) - 0) = θ := by
      have hpt := polarCoord.right_inv ⟨hrpos, hθmem⟩
      have harg0 := congrArg Prod.snd hpt
      simpa [sectorArg_def, planeMeasEquiv_symm_coord_zero, planeMeasEquiv_symm_coord_one,
        polarCoord, Complex.mk_eq_add_mul_I] using harg0
    have hiff : polarCoord.symm (r, θ) ∈ T ↔ (r, θ) ∈ Rbox := by
      constructor
      · rintro ⟨z, hzSec, hzeq⟩
        have hz_eq : z = planeMeasEquiv.symm (polarCoord.symm (r, θ)) := by
          rw [← hzeq, planeMeasEquiv.symm_apply_apply]
        rw [hz_eq, mem_annularSector_iff, hnorm, harg] at hzSec
        exact ⟨⟨hzSec.1, hzSec.2.1⟩, hzSec.2.2⟩
      · intro hpR
        refine ⟨planeMeasEquiv.symm (polarCoord.symm (r, θ)), ?_,
          planeMeasEquiv.apply_symm_apply _⟩
        rw [mem_annularSector_iff, hnorm, harg]
        exact ⟨hpR.1.1, hpR.1.2, hpR.2⟩
    by_cases hpR : (r, θ) ∈ Rbox
    · have hmemT : (r * Real.cos θ, r * Real.sin θ) ∈ T := hiff.mpr hpR
      simp [hpR, hmemT, hrpos, hθmem]
    · have hnotT : (r * Real.cos θ, r * Real.sin θ) ∉ T := fun h ↦ hpR (hiff.mp h)
      simp [hpR, hnotT]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind_eq,
    lintegral_indicator (hRbox_meas.inter polarCoord.open_target.measurableSet),
    Measure.restrict_restrict (hRbox_meas.inter polarCoord.open_target.measurableSet),
    inter_assoc, inter_self]
  have hae_eq : (Rbox ∩ polarCoord.target : Set (ℝ × ℝ)) =ᵐ[volume] Rbox := by
    have hsub_null : Rbox \ polarCoord.target ⊆ Set.Icc r₁ r₂ ×ˢ {Real.pi} := by
      rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hnot⟩
      refine ⟨hr, ?_⟩
      simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with hr0 | hθ1 | hθ2
      · linarith [hr₁.trans_le hr.1]
      · linarith [hθ₁_gt.trans_lt hθ.1]
      · exact le_antisymm (hθ.2.trans hθ₂_lt) hθ2
    have hnull : volume (Set.Icc r₁ r₂ ×ˢ ({Real.pi} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hzero : volume (Rbox \ polarCoord.target) = 0 := measure_mono_null hsub_null hnull
    rw [eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hzero
    rw [mem_ofPred_eq] at hp
    by_cases hpR : p ∈ Rbox
    · exact ⟨hpR, fun ht ↦ hp ⟨fun _ ↦ hpR, fun _ ↦ ⟨hpR, ht⟩⟩⟩
    · exact False.elim (hp ⟨fun h ↦ False.elim (hpR h.1), fun h ↦ False.elim (hpR h)⟩)
  rw [setLIntegral_congr hae_eq, ← lintegral_indicator hRbox_meas, Measure.volume_eq_prod,
    lintegral_prod _ (by fun_prop)]
  have hslice : ∀ r : ℝ, ∫⁻ θ : ℝ, Rbox.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) (r, θ) =
      (Set.Icc r₁ r₂).indicator (fun r ↦ ENNReal.ofReal r * volume (Set.Ioc θ₁ θ₂)) r := by
    intro r
    by_cases hr : r ∈ Set.Icc r₁ r₂
    · have hind : (fun θ : ℝ ↦ Rbox.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) (r, θ)) =
          (Set.Ioc θ₁ θ₂).indicator (fun _ ↦ ENNReal.ofReal r) := by
        ext θ
        by_cases hθ : θ ∈ Set.Ioc θ₁ θ₂ <;> simp [Rbox, hr, hθ]
      rw [hind, lintegral_indicator measurableSet_Ioc, setLIntegral_const, indicator_of_mem hr]
    · have hind : (fun θ : ℝ ↦ Rbox.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) (r, θ)) = 0 := by
        ext θ; simp [Rbox, hr]
      rw [hind, indicator_of_notMem hr]
      exact lintegral_zero
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, lintegral_mul_const _ (by fun_prop),
    Real.volume_Ioc]
  have hint_r : ∫⁻ r in Set.Icc r₁ r₂, ENNReal.ofReal r =
      ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Icc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr₁₂, integral_id]
    · exact continuous_id.integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact (hr₁.trans_le hr.1).le
  have hnonneg_sq : 0 ≤ (r₂ ^ 2 - r₁ ^ 2) / 2 :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr₁.le hr₁₂ 2)) zero_le_two
  rw [hint_r, ← ENNReal.ofReal_mul hnonneg_sq, sectorAngleHigh_sub_low hKpos j]
  congr 1
  field_simp [hKreal.ne']

/-- Exact Lebesgue area of `annularSector z₀ r₁ r₂ K j`. -/
theorem volume_annularSector (z₀ : EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {K : ℕ} (hK : 2 ≤ K) (j : Fin K) :
    volume (annularSector z₀ r₁ r₂ K j) =
      ENNReal.ofReal ((Real.pi / (K : ℝ)) * (r₂ ^ 2 - r₁ ^ 2)) := by
  have heq : annularSector z₀ r₁ r₂ K j = (fun z ↦ z - z₀) ⁻¹' annularSector 0 r₁ r₂ K j := by
    ext z; simp [annularSector_def]
  have hsub : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - z₀) = fun z ↦ z + (-z₀) :=
    funext fun z ↦ sub_eq_add_neg z z₀
  rw [heq, hsub, measure_preimage_add_right volume (-z₀) (annularSector 0 r₁ r₂ K j)]
  exact volume_annularSector_zero hr₁ hr₁₂ hK j

/-! ### Deterministic seed-covering lemma (`Lemma 2.5`) -/

/-- If `R ≥ 10`, `K = ⌊13 R⌋₊`, and each of the `K` annular sectors of `annulus z₀ (R - 1/2) R`
contains a point of `X`, then `B_R(z₀) ⊆ tensionStep (⋃ z ∈ X, B_1(z))`. -/
theorem closedBall_subset_tensionStep_of_sector_hits
    {z₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 10 ≤ R)
    {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hhit : ∀ j : Fin ⌊13 * R⌋₊, (X ∩ annularSector z₀ (R - 1 / 2) R ⌊13 * R⌋₊ j).Nonempty) :
    Metric.closedBall z₀ R ⊆ tensionStep (⋃ z ∈ X, Metric.closedBall z 1) := by
  set K := ⌊13 * R⌋₊
  have hKR : (129 : ℝ) ≤ (K : ℝ) := by
    have : (129 : ℝ) ≤ 13 * R - 1 := by linarith
    exact this.trans (Nat.sub_one_lt_floor (13 * R)).le
  have hKpos : 0 < K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hKR_ratio : 2 * Real.pi * R / (K : ℝ) < 1 / 2 := by
    have hK_gt : 13 * R - 1 < (K : ℝ) := Nat.sub_one_lt_floor (13 * R)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h8R : 4 * Real.pi * R ≤ 12.6 * R := by nlinarith
    have h2 : 2 * (2 * Real.pi * R) < (K : ℝ) := by linarith
    rw [div_lt_iff₀ hKreal]
    linarith
  choose z hzX hzSec using hhit
  have hsec_cov : ∀ j : Fin K, annularSector z₀ (R - 1 / 2) R K j ⊆ Metric.closedBall (z j) 1 := by
    intro j w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hd := dist_le_of_mem_annularSector hKpos hw (hzSec j)
    have hsub : R - (R - 1 / 2) = 1 / 2 := by ring
    rw [hsub] at hd
    have hmul : R * (2 * Real.pi / (K : ℝ)) = 2 * Real.pi * R / (K : ℝ) := by ring
    linarith
  have hadj_overlap : ∀ j : Fin (K - 1),
      (Metric.closedBall (z ⟨j, by omega⟩) 1 ∩
        Metric.closedBall (z ⟨j + 1, by omega⟩) 1).Nonempty := by
    intro j
    let j₁ : Fin K := ⟨j, by omega⟩
    let j₂ : Fin K := ⟨j + 1, by omega⟩
    have hd := dist_le_of_mem_adj_annularSector hKpos rfl (hzSec j₁) (hzSec j₂)
    have hsub : R - (R - 1 / 2) = 1 / 2 := by ring
    have h4pi : R * (4 * Real.pi / (K : ℝ)) = 2 * (2 * Real.pi * R / (K : ℝ)) := by ring
    rw [hsub, h4pi] at hd
    have hdist2 : ‖z j₁ - z j₂‖ < 2 := by linarith
    refine ⟨(1 / 2 : ℝ) • (z j₁ + z j₂), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : (1 / 2 : ℝ) • (z j₁ + z j₂) - z j₁ = (1 / 2 : ℝ) • (z j₂ - z j₁) := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_sub_rev]
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : (1 / 2 : ℝ) • (z j₁ + z j₂) - z j₂ = (1 / 2 : ℝ) • (z j₁ - z j₂) := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
  have hhull_sub : convexHull ℝ (⋃ j : Fin K, Metric.closedBall (z j) 1) ⊆
      tensionStep (⋃ w ∈ X, Metric.closedBall w 1) := by
    have hKm : K = (K - 1) + 1 := by omega
    let H : Fin ((K - 1) + 1) → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ Metric.closedBall (z (i.cast hKm.symm)) 1
    have hsub1 : (⋃ j : Fin K, Metric.closedBall (z j) 1) = ⋃ i, H i := by
      ext w
      simp only [mem_iUnion, H]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.cast hKm, by simpa using hj⟩, fun ⟨i, hi⟩ ↦ ⟨i.cast hKm.symm, hi⟩⟩
    rw [hsub1]
    refine convexHull_chain_subset_tensionStep
      (fun i ↦ subset_biUnion_of_mem (u := fun w ↦ Metric.closedBall w 1) (hzX _))
      (fun i ↦ ⟨⟨z _, Metric.mem_closedBall_self zero_le_one⟩,
        (convex_closedBall _ 1).isPreconnected⟩)
      (fun i ↦ hadj_overlap i)
  intro x hx
  apply hhull_sub
  by_cases hxz₀ : x = z₀
  · rw [hxz₀]
    let p₁ := z₀ + R • unitVec 0
    let p₂ := z₀ + (-R) • unitVec 0
    have hp₁ : p₁ ∈ ⋃ j : Fin K, Metric.closedBall (z j) 1 := by
      have hp₁_ann : p₁ ∈ annulus z₀ (R - 1 / 2) R := by
        simp [annulus, p₁, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R)]
      obtain ⟨j, hj⟩ := mem_iUnion.mp
        (annulus_subset_iUnion_annularSector (by linarith) hKpos hp₁_ann)
      exact mem_iUnion.mpr ⟨j, hsec_cov j hj⟩
    have hp₂ : p₂ ∈ ⋃ j : Fin K, Metric.closedBall (z j) 1 := by
      have hp₂_ann : p₂ ∈ annulus z₀ (R - 1 / 2) R := by
        simp [annulus, p₂, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R)]
      obtain ⟨j, hj⟩ := mem_iUnion.mp
        (annulus_subset_iUnion_annularSector (by linarith) hKpos hp₂_ann)
      exact mem_iUnion.mpr ⟨j, hsec_cov j hj⟩
    have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = z₀ := by
      dsimp [p₁, p₂]; module
    rw [← hmid]
    exact segment_subset_convexHull hp₁ hp₂
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  · have hnorm_pos : 0 < ‖x - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz₀)
    have hnorm_le : ‖x - z₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    let u := (1 / ‖x - z₀‖) • (x - z₀)
    have hunorm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    let p₁ := z₀ + R • u
    let p₂ := z₀ + (-R) • u
    have hp₁ : p₁ ∈ ⋃ j : Fin K, Metric.closedBall (z j) 1 := by
      have hp₁_ann : p₁ ∈ annulus z₀ (R - 1 / 2) R := by
        simp [annulus, p₁, norm_smul, hunorm, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R)]
      obtain ⟨j, hj⟩ := mem_iUnion.mp
        (annulus_subset_iUnion_annularSector (by linarith) hKpos hp₁_ann)
      exact mem_iUnion.mpr ⟨j, hsec_cov j hj⟩
    have hp₂ : p₂ ∈ ⋃ j : Fin K, Metric.closedBall (z j) 1 := by
      have hp₂_ann : p₂ ∈ annulus z₀ (R - 1 / 2) R := by
        simp [annulus, p₂, norm_smul, hunorm, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R)]
      obtain ⟨j, hj⟩ := mem_iUnion.mp
        (annulus_subset_iUnion_annularSector (by linarith) hKpos hp₂_ann)
      exact mem_iUnion.mpr ⟨j, hsec_cov j hj⟩
    let a := (R + ‖x - z₀‖) / (2 * R)
    let b := (R - ‖x - z₀‖) / (2 * R)
    have hRne : R ≠ 0 := by linarith
    have hab_sum : a + b = 1 := by
      dsimp [a, b]; field_simp [hRne]; ring
    have hcombo : a • p₁ + b • p₂ = x := by
      have hsub : x - z₀ = ‖x - z₀‖ • u := by
        dsimp [u]
        rw [smul_smul, mul_one_div_cancel hnorm_pos.ne', one_smul]
      have hcoeff : a * R + b * (-R) = ‖x - z₀‖ := by
        dsimp [a, b]; field_simp [hRne]; ring
      calc
        a • p₁ + b • p₂ = (a + b) • z₀ + (a * R + b * (-R)) • u := by
          dsimp [p₁, p₂]; module
        _ = z₀ + ‖x - z₀‖ • u := by rw [hab_sum, one_smul, hcoeff]
        _ = x := by rw [← hsub, add_sub_cancel]
    rw [← hcombo]
    exact segment_subset_convexHull hp₁ hp₂
      ⟨a, b, div_nonneg (by linarith) (by linarith),
        div_nonneg (by linarith) (by linarith), hab_sum, rfl⟩

end Papers.arxiv_2606_17792
