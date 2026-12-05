/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen-Cung, Binh T. Nguyen,
   "Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices", arXiv:2608.29823 (v1),
   https://arxiv.org/abs/2608.29823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29823.Kreiss
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Radial Scaling and Nonsingular Hermitian Metrics

Formalizes Section 6 and the finiteness remark on
`\mathcal{K}_\gamma(A)` from Section 2 (`main.tex` line 220) of `arXiv:2608.29823v1`
(*Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices*):

- Finiteness of $\mathcal{K}_\gamma(A)$ whenever $\rho(A) < \gamma$
  (`scaledDiscreteKreiss_ne_top_of_spectralRadius_lt`).
- Scaled-disk geometric decay corollary:
  $\|A^k\|_2 \le \nu_J(A)(1 + 1/k)^k \mathcal{K}_\gamma(A)\gamma^k \le
  e\,\nu_J(A)\mathcal{K}_\gamma(A)\gamma^k$ (`geometric_decay_ennreal`, `geometric_decay`).
- Weighted absolute value $|G|$, sign symmetry $J = \mathrm{sign}(G)$, square root
  $R = |G|^{1/2}$, weighted norms $\|\cdot\|_{|G|}$, and weighted Kreiss / power-growth
  constants $\mathcal{M}_{|G|}(A)$, $\mathcal{K}_{|G|}(A)$, $\mathcal{K}_{\gamma,|G|}(A)$.
- Nonsingular Hermitian metric extension: if $G = G^*$ is nonsingular and
  $A^* G = G A$, then $B = R A R^{-1}$ is $J$-selfadjoint and preserves spectral radius, spectrum,
  and minimal polynomial degree, yielding the weighted uniform and geometric decay bounds
  (`metric_uniform_bound`, `metric_geometric_decay_ennreal`, `metric_geometric_decay`).

## Main declarations

- `Papers.arxiv_2608_29823.scaledDiscreteKreiss_ne_top_of_spectralRadius_lt`
- `Papers.arxiv_2608_29823.geometric_decay_ennreal`
- `Papers.arxiv_2608_29823.geometric_decay`
- `Papers.arxiv_2608_29823.weightedAbs`, `Papers.arxiv_2608_29823.weightedSign`,
  `Papers.arxiv_2608_29823.weightedSqrt`
- `Papers.arxiv_2608_29823.weightedVecNorm`, `Papers.arxiv_2608_29823.weightedOpNorm`,
  `Papers.arxiv_2608_29823.weightedMaxPowerGrowth`,
  `Papers.arxiv_2608_29823.weightedDiscreteKreiss`,
  `Papers.arxiv_2608_29823.weightedScaledDiscreteKreiss`
- `Papers.arxiv_2608_29823.metric_uniform_bound`,
  `Papers.arxiv_2608_29823.metric_geometric_decay_ennreal`,
  `Papers.arxiv_2608_29823.metric_geometric_decay`

## Source correspondence

- `main.tex` (`arXiv:2608.29823v1`):
  - Section  (line 220):
    `scaledDiscreteKreiss_ne_top_of_spectralRadius_lt`.
  - : `geometric_decay_ennreal`, `geometric_decay`.
  - : `weightedAbs`, `weightedSign`, `weightedSqrt`,
    `weightedAbs_posDef`, `weightedSqrt_posDef`, `isFundamentalSymmetry_weightedSign`,
    `negInertia_weightedSign`, `posInertia_weightedSign`, `commute_weightedSqrt_weightedSign`,
    `weightedSqrt_mul_weightedSign_mul_weightedSqrt`, `weightedVecNorm`, `weightedOpNorm`,
    `weightedOpNorm_eq_sSup_ratio`, `weightedMaxPowerGrowth`, `weightedDiscreteKreiss`,
    `weightedScaledDiscreteKreiss`.
  - : `metric_uniform_bound`, `metric_geometric_decay_ennreal`,
    `metric_geometric_decay`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Real
open scoped ComplexOrder ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2608_29823

section Consequences

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Part 1: Radial Scaling and Geometric Decay -/

omit [DecidableEq ι] in
private lemma pos_of_spectralRadius_lt_ofReal {A : Matrix ι ι ℂ} {γ : ℝ}
    (hρ : spectralRadius ℂ A < ENNReal.ofReal γ) : 0 < γ := by
  by_contra hle
  push Not at hle
  rw [ENNReal.ofReal_of_nonpos hle] at hρ
  exact not_lt_zero hρ

/-- If $\rho(A) < \gamma$, then every eigenvalue $z \in \sigma(A)$ satisfies $|z| < \gamma$. -/
theorem spectrum_subset_ball_of_spectralRadius_lt {A : Matrix ι ι ℂ} {γ : ℝ}
    (hρ : spectralRadius ℂ A < ENNReal.ofReal γ) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ‖z‖ < γ := by
  have hγ : 0 < γ := pos_of_spectralRadius_lt_ofReal hρ
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
    rw [spectralRadius_eq_of_unital]
    exact le_biSup (fun w : ℂ ↦ (‖w‖₊ : ℝ≥0∞)) hz
  have hlt : (‖z‖₊ : ℝ≥0∞) < ENNReal.ofReal γ := hle.trans_lt hρ
  have hr := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
  rwa [ENNReal.coe_toReal, coe_nnNorm, ENNReal.toReal_ofReal hγ.le] at hr

private lemma isUnit_smul_iff {c : ℂ} (hc : c ≠ 0) (M : Matrix ι ι ℂ) :
    IsUnit (c • M) ↔ IsUnit M := by
  constructor
  · intro h
    have hinv : IsUnit (c⁻¹ • (c • M)) := by
      rw [Algebra.smul_def]
      exact (IsUnit.map (algebraMap ℂ (Matrix ι ι ℂ)) (Ne.isUnit (inv_ne_zero hc))).mul h
    simpa [smul_smul, inv_mul_cancel₀ hc] using hinv
  · intro h
    rw [Algebra.smul_def]
    exact (IsUnit.map (algebraMap ℂ (Matrix ι ι ℂ)) (Ne.isUnit hc)).mul h

private lemma inv_smul_matrix {c : ℂ} (hc : c ≠ 0) (M : Matrix ι ι ℂ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hu : IsUnit M
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
  · have hcu : ¬ IsUnit (c • M) := fun h ↦ hu ((isUnit_smul_iff hc M).mp h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hu),
      Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hcu),
      smul_zero]

omit [DecidableEq ι] in
/-- Real scalar multiples preserve $J$-selfadjointness. -/
theorem isJSelfadjoint_smul {J A : Matrix ι ι ℂ} (hA : IsJSelfadjoint J A) (c : ℝ) :
    IsJSelfadjoint J ((c : ℂ) • A) := by
  rw [isJSelfadjoint_def] at hA ⊢
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, hA]

/-- For nonzero $c \in \mathbb{C}$, $w \in \sigma(c^{-1} A) \iff c w \in \sigma(A)$. -/
theorem spectrum_inv_smul {A : Matrix ι ι ℂ} {γ : ℝ} (hγ : 0 < γ) (w : ℂ) :
    w ∈ spectrum ℂ ((γ⁻¹ : ℂ) • A) ↔ (γ : ℂ) * w ∈ spectrum ℂ A := by
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hfac : w • (1 : Matrix ι ι ℂ) - (γ⁻¹ : ℂ) • A =
      (γ⁻¹ : ℂ) • (((γ : ℂ) * w) • (1 : Matrix ι ι ℂ) - A) := by
    rw [smul_sub, smul_smul, inv_mul_cancel_left₀ hγ0]
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hfac]
  exact not_congr (isUnit_smul_iff (inv_ne_zero hγ0) _)

omit [DecidableEq ι] in
/-- If $\rho(A) < \gamma$, then $\rho(A / \gamma) < 1$. -/
theorem spectralRadius_inv_smul_lt_one {A : Matrix ι ι ℂ} {γ : ℝ}
    (hρ : spectralRadius ℂ A < ENNReal.ofReal γ) :
    spectralRadius ℂ ((γ⁻¹ : ℂ) • A) < 1 := by
  classical
  have hγ : 0 < γ := pos_of_spectralRadius_lt_ofReal hρ
  have hle : spectralRadius ℂ ((γ⁻¹ : ℂ) • A) ≤
      ENNReal.ofReal γ⁻¹ * spectralRadius ℂ A := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun w hw ↦ ?_
    have hwA : (γ : ℂ) * w ∈ spectrum ℂ A := (spectrum_inv_smul hγ w).mp hw
    have hnorm : (‖w‖₊ : ℝ≥0∞) = ENNReal.ofReal γ⁻¹ * (‖(γ : ℂ) * w‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le), ← mul_assoc, inv_mul_cancel₀ hγ.ne',
        one_mul]
    rw [hnorm]
    have hspec_le : (‖(γ : ℂ) * w‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
      rw [spectralRadius_eq_of_unital]
      exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) hwA
    gcongr
  refine hle.trans_lt ?_
  calc ENNReal.ofReal γ⁻¹ * spectralRadius ℂ A
    _ = spectralRadius ℂ A * ENNReal.ofReal γ⁻¹ := mul_comm _ _
    _ < ENNReal.ofReal γ * ENNReal.ofReal γ⁻¹ :=
        ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγ)).ne'
          ENNReal.ofReal_ne_top hρ
    _ = 1 := by
        rw [← ENNReal.ofReal_mul hγ.le, mul_inv_cancel₀ hγ.ne', ENNReal.ofReal_one]

/-- Nonzero scalar multiplication preserves minimal polynomial degree: $d(c A) = d(A)$. -/
theorem minpolyDeg_smul (A : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    minpolyDeg (c • A) = minpolyDeg A := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim (c • A) A]
  · have haux : ∀ (B : Matrix ι ι ℂ) (d : ℂ), d ≠ 0 → minpolyDeg B ≤ minpolyDeg (d • B) := by
      intro B d hd
      let p : Polynomial ℂ := minpoly ℂ (d • B)
      let q : Polynomial ℂ := p.comp (Polynomial.C d * Polynomial.X)
      have hdeg1 : (Polynomial.C d * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hd, Polynomial.natDegree_X]
      have hq_deg : q.natDegree = p.natDegree := by
        dsimp [q]
        rw [Polynomial.natDegree_comp, hdeg1, mul_one]
      have hpos : 0 < p.natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (d • B))
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, Polynomial.natDegree_zero] at hq_deg
        omega
      have haeval : Polynomial.aeval B q = 0 := by
        dsimp [q]
        rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        exact minpoly.aeval ℂ (d • B)
      rw [minpolyDeg_def, minpolyDeg_def]
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ B haeval) hq_ne).trans_eq hq_deg
    exact le_antisymm (by
      have h := haux (c • A) c⁻¹ (inv_ne_zero hc)
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h) (haux A c hc)

/-- Nonzero scalar multiplication preserves effective dimension: $\nu_J(c A) = \nu_J(A)$. -/
theorem effectiveDim_smul (J A : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    effectiveDim J (c • A) = effectiveDim J A := by
  rw [effectiveDim_def, effectiveDim_def, minpolyDeg_smul A hc]

/-- Change of variables $\mathcal{K}(A / \gamma) = \mathcal{K}_\gamma(A)$ for $\gamma > 0$. -/
theorem discreteKreiss_inv_smul_eq (A : Matrix ι ι ℂ) {γ : ℝ} (hγ : 0 < γ) :
    discreteKreiss ((γ⁻¹ : ℂ) • A) = scaledDiscreteKreiss γ A := by
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  rw [discreteKreiss_def, scaledDiscreteKreiss_def]
  refine le_antisymm (iSup_le fun w ↦ ?_) (iSup_le fun z ↦ ?_)
  · let z : ℂ := (γ : ℂ) * w.1
    have hz_norm : ‖z‖ = γ * ‖w.1‖ := by
      dsimp [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
    have hzγ : γ < ‖z‖ := by
      rw [hz_norm]
      nlinarith [w.2]
    have hterm : (‖w.1‖ - 1) * ‖(w.1 • (1 : Matrix ι ι ℂ) - (γ⁻¹ : ℂ) • A)⁻¹‖ =
        (‖z‖ - γ) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      have hmat : w.1 • (1 : Matrix ι ι ℂ) - (γ⁻¹ : ℂ) • A =
          (γ⁻¹ : ℂ) • (z • (1 : Matrix ι ι ℂ) - A) := by
        dsimp [z]
        rw [smul_sub, smul_smul, inv_mul_cancel_left₀ hγ0]
      rw [hmat, inv_smul_matrix (inv_ne_zero hγ0), inv_inv, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hγ.le, hz_norm]
      field_simp [hγ.ne']
    rw [hterm]
    exact le_iSup (fun u : {u : ℂ // γ < ‖u‖} ↦
      ENNReal.ofReal ((‖u.1‖ - γ) * ‖(u.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖)) ⟨z, hzγ⟩
  · let w : ℂ := (γ⁻¹ : ℂ) * z.1
    have hw_norm : ‖w‖ = γ⁻¹ * ‖z.1‖ := by
      dsimp [w]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ.le]
    have hw1 : 1 < ‖w‖ := by
      rw [hw_norm]
      exact (one_lt_inv_mul₀ hγ).mpr z.2
    have hterm : (‖z.1‖ - γ) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖ =
        (‖w‖ - 1) * ‖(w • (1 : Matrix ι ι ℂ) - (γ⁻¹ : ℂ) • A)⁻¹‖ := by
      have hmat : w • (1 : Matrix ι ι ℂ) - (γ⁻¹ : ℂ) • A =
          (γ⁻¹ : ℂ) • (z.1 • (1 : Matrix ι ι ℂ) - A) := by
        dsimp [w]
        rw [smul_sub, smul_smul]
      rw [hmat, inv_smul_matrix (inv_ne_zero hγ0), inv_inv, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hγ.le, hw_norm]
      field_simp [hγ.ne']
    rw [hterm]
    exact le_iSup (fun u : {u : ℂ // 1 < ‖u‖} ↦
      ENNReal.ofReal ((‖u.1‖ - 1) * ‖(u.1 • (1 : Matrix ι ι ℂ) - (γ⁻¹ : ℂ) • A)⁻¹‖)) ⟨w, hw1⟩

/-- If $\rho(A) < \gamma$, then the scaled Kreiss constant $\mathcal{K}_\gamma(A)$ is finite
(`main.tex` line 220). -/
theorem scaledDiscreteKreiss_ne_top_of_spectralRadius_lt {A : Matrix ι ι ℂ} {γ : ℝ}
    (hρ : spectralRadius ℂ A < ENNReal.ofReal γ) :
    scaledDiscreteKreiss γ A ≠ ⊤ := by
  have hγ : 0 < γ := pos_of_spectralRadius_lt_ofReal hρ
  let B : Matrix ι ι ℂ := (γ⁻¹ : ℂ) • A
  have hρB : spectralRadius ℂ B < 1 := spectralRadius_inv_smul_lt_one hρ
  have hspecB : ∀ w ∈ spectrum ℂ B, ‖w‖ ≤ 1 := by
    intro w hw
    exact (spectrum_subset_ball_of_spectralRadius_lt (by simpa using hρB) hw).le
  obtain ⟨C, _, hC⟩ := exists_pow_norm_le_of_spectralRadius_lt B zero_lt_one (by simpa using hρB)
  have hM : maxPowerGrowth B ≤ ENNReal.ofReal C := by
    rw [maxPowerGrowth_def]
    refine iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_
    simpa using hC m
  rw [← discreteKreiss_inv_smul_eq A hγ]
  have hlt : discreteKreiss B < ⊤ :=
    (discreteKreiss_le_maxPowerGrowth hspecB).trans_lt (hM.trans_lt ENNReal.ofReal_lt_top)
  exact hlt.ne

/-- Geometric decay corollary (, extended `ℝ≥0∞` form):
if $A$ is $J$-selfadjoint and $\rho(A) < \gamma$, then for every $k \ge 1$,
$$
\|A^k\|_2 \le \nu_J(A)\left(1 + \frac{1}{k}\right)^k \mathcal{K}_\gamma(A)\gamma^k
\le e\,\nu_J(A)\mathcal{K}_\gamma(A)\gamma^k.
$$ -/
theorem geometric_decay_ennreal {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    {γ : ℝ} (hρ : spectralRadius ℂ A < ENNReal.ofReal γ) {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal ‖A ^ k‖ ≤
        ENNReal.ofReal ((effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k * γ ^ k) *
          scaledDiscreteKreiss γ A ∧
      ENNReal.ofReal ((effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k * γ ^ k) *
          scaledDiscreteKreiss γ A ≤
        ENNReal.ofReal (Real.exp 1 * (effectiveDim J A : ℝ) * γ ^ k) *
          scaledDiscreteKreiss γ A := by
  have hγ : 0 < γ := pos_of_spectralRadius_lt_ofReal hρ
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  let B : Matrix ι ι ℂ := (γ⁻¹ : ℂ) • A
  have hB_sa : IsJSelfadjoint J B := by
    simpa [B] using isJSelfadjoint_smul hA γ⁻¹
  have hρB : spectralRadius ℂ B < 1 := spectralRadius_inv_smul_lt_one hρ
  have hspecB : ∀ w ∈ spectrum ℂ B, ‖w‖ ≤ 1 := fun w hw ↦
    (spectrum_subset_ball_of_spectralRadius_lt (by simpa using hρB) hw).le
  have hmain := kreiss_pointwise_bound hJ hB_sa hspecB hk
  have heff : effectiveDim J B = effectiveDim J A :=
    effectiveDim_smul J A (inv_ne_zero hγ0)
  have hKB : discreteKreiss B = scaledDiscreteKreiss γ A := by
    simpa [B] using discreteKreiss_inv_smul_eq A hγ
  rw [heff, hKB] at hmain
  have hAk_eq : A ^ k = (γ : ℂ) ^ k • B ^ k := by
    dsimp [B]
    rw [smul_pow, smul_smul, ← mul_pow, mul_inv_cancel₀ hγ0, one_pow, one_smul]
  have hAk_norm : ‖A ^ k‖ = γ ^ k * ‖B ^ k‖ := by
    rw [hAk_eq, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hfirst : ENNReal.ofReal ‖A ^ k‖ ≤
      ENNReal.ofReal ((effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k * γ ^ k) *
        scaledDiscreteKreiss γ A := by
    calc ENNReal.ofReal ‖A ^ k‖
      _ = ENNReal.ofReal (γ ^ k) * ENNReal.ofReal ‖B ^ k‖ := by
          rw [hAk_norm, ENNReal.ofReal_mul (pow_nonneg hγ.le k)]
      _ ≤ ENNReal.ofReal (γ ^ k) *
            (ENNReal.ofReal ((effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k) *
              scaledDiscreteKreiss γ A) := by gcongr
      _ = ENNReal.ofReal ((effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k * γ ^ k) *
            scaledDiscreteKreiss γ A := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hγ.le k), mul_comm (γ ^ k)]
  refine ⟨hfirst, mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le⟩
  have hexp : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := (one_add_inv_pow_lt_exp k).le
  have h1 : (effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k ≤
      Real.exp 1 * (effectiveDim J A : ℝ) := by
    calc (effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k
      _ ≤ (effectiveDim J A : ℝ) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
      _ = Real.exp 1 * (effectiveDim J A : ℝ) := mul_comm _ _
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hγ.le k)

/-- Geometric decay corollary (, real-valued form):
for $A$ $J$-selfadjoint with $\rho(A) < \gamma$ and $k \ge 1$,
$$
\|A^k\|_2 \le \nu_J(A)\left(1 + \frac{1}{k}\right)^k \mathcal{K}_\gamma(A)\gamma^k
\le e\,\nu_J(A)\mathcal{K}_\gamma(A)\gamma^k.
$$ -/
theorem geometric_decay {J A : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (hA : IsJSelfadjoint J A)
    {γ : ℝ} (hρ : spectralRadius ℂ A < ENNReal.ofReal γ) {k : ℕ} (hk : 1 ≤ k) :
    ‖A ^ k‖ ≤ (effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k *
          (scaledDiscreteKreiss γ A).toReal * γ ^ k ∧
      (effectiveDim J A : ℝ) * (1 + 1 / (k : ℝ)) ^ k *
          (scaledDiscreteKreiss γ A).toReal * γ ^ k ≤
        Real.exp 1 * (effectiveDim J A : ℝ) *
          (scaledDiscreteKreiss γ A).toReal * γ ^ k := by
  have hγ : 0 < γ := pos_of_spectralRadius_lt_ofReal hρ
  have hK : scaledDiscreteKreiss γ A ≠ ⊤ := scaledDiscreteKreiss_ne_top_of_spectralRadius_lt hρ
  obtain ⟨h1, h2⟩ := geometric_decay_ennreal hJ hA hρ hk
  have h1r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) h1
  have h2r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) h2
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h1r
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h2r
  refine ⟨by linarith, by linarith⟩

/-! ### Part 2: Weighted Metric Definitions -/

/-- The absolute value $|G|$ of a Hermitian matrix $G$ defined via the continuous functional
calculus $t \mapsto |t|$. -/
@[expose] noncomputable def weightedAbs (G : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ |t|) G

/-- Definitional expansion of `weightedAbs`. -/
theorem weightedAbs_def (G : Matrix ι ι ℂ) :
    weightedAbs G = cfc (fun t : ℝ ↦ |t|) G := rfl

/-- The sign symmetry $J = \mathrm{sign}(G)$ defined via the continuous functional calculus
$t \mapsto \mathrm{sign}(t)$. -/
@[expose] noncomputable def weightedSign (G : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sign G

/-- Definitional expansion of `weightedSign`. -/
theorem weightedSign_def (G : Matrix ι ι ℂ) :
    weightedSign G = cfc Real.sign G := rfl

/-- The square root $R = |G|^{1/2}$ defined via the continuous functional calculus
$t \mapsto \sqrt{|t|}$. -/
@[expose] noncomputable def weightedSqrt (G : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ Real.sqrt |t|) G

/-- Definitional expansion of `weightedSqrt`. -/
theorem weightedSqrt_def (G : Matrix ι ι ℂ) :
    weightedSqrt G = cfc (fun t : ℝ ↦ Real.sqrt |t|) G := rfl

/-- The weighted Euclidean norm $\|x\|_{|G|} := \|R x\|_2$ on $\mathbb{C}^\iota$. -/
@[expose] noncomputable def weightedVecNorm (G : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  ‖(weightedSqrt G).toEuclideanLin x‖

/-- Definitional expansion of `weightedVecNorm`. -/
theorem weightedVecNorm_def (G : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    weightedVecNorm G x = ‖(weightedSqrt G).toEuclideanLin x‖ := rfl

/-- The weighted operator norm $\|T\|_{|G|} := \|R T R^{-1}\|_2$. -/
@[expose] noncomputable def weightedOpNorm (G T : Matrix ι ι ℂ) : ℝ :=
  ‖weightedSqrt G * T * (weightedSqrt G)⁻¹‖

/-- Definitional expansion of `weightedOpNorm`. -/
theorem weightedOpNorm_def (G T : Matrix ι ι ℂ) :
    weightedOpNorm G T = ‖weightedSqrt G * T * (weightedSqrt G)⁻¹‖ := rfl

/-- The weighted maximal power growth
$\mathcal{M}_{|G|}(A) := \sup_{k \ge 0} \|A^k\|_{|G|} \in [0, \infty]$. -/
@[expose] noncomputable def weightedMaxPowerGrowth (G A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (weightedOpNorm G (A ^ k))

/-- Definitional expansion of `weightedMaxPowerGrowth`. -/
theorem weightedMaxPowerGrowth_def (G A : Matrix ι ι ℂ) :
    weightedMaxPowerGrowth G A = ⨆ k : ℕ, ENNReal.ofReal (weightedOpNorm G (A ^ k)) := rfl

/-- The weighted discrete-time Kreiss constant
$\mathcal{K}_{|G|}(A) := \sup_{|z| > 1} (|z| - 1)\|(zI - A)^{-1}\|_{|G|} \in [0, \infty]$. -/
@[expose] noncomputable def weightedDiscreteKreiss (G A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ z : {z : ℂ // 1 < ‖z‖},
    ENNReal.ofReal ((‖z.1‖ - 1) * weightedOpNorm G ((z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹))

/-- Definitional expansion of `weightedDiscreteKreiss`. -/
theorem weightedDiscreteKreiss_def (G A : Matrix ι ι ℂ) :
    weightedDiscreteKreiss G A = ⨆ z : {z : ℂ // 1 < ‖z‖},
      ENNReal.ofReal ((‖z.1‖ - 1) * weightedOpNorm G ((z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹)) :=
  rfl

/-- The scaled weighted discrete-time Kreiss constant
$\mathcal{K}_{\gamma,|G|}(A) := \sup_{|z| > \gamma} (|z| - \gamma)\|(zI - A)^{-1}\|_{|G|}
\in [0, \infty]$. -/
@[expose] noncomputable def weightedScaledDiscreteKreiss (γ : ℝ) (G A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ z : {z : ℂ // γ < ‖z‖},
    ENNReal.ofReal ((‖z.1‖ - γ) * weightedOpNorm G ((z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹))

/-- Definitional expansion of `weightedScaledDiscreteKreiss`. -/
theorem weightedScaledDiscreteKreiss_def (γ : ℝ) (G A : Matrix ι ι ℂ) :
    weightedScaledDiscreteKreiss γ G A = ⨆ z : {z : ℂ // γ < ‖z‖},
      ENNReal.ofReal ((‖z.1‖ - γ) * weightedOpNorm G ((z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹)) :=
  rfl

/-- Every nonsingular Hermitian matrix has nonzero eigenvalues. -/
theorem hermitian_eigenvalues_ne_zero_of_isUnit {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hGu : IsUnit G) (i : ι) :
    hG.eigenvalues i ≠ 0 := by
  have hdet : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det G).mp hGu).ne_zero
  rw [hG.det_eq_prod_eigenvalues] at hdet
  have hi : (hG.eigenvalues i : ℂ) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)
  exact Complex.ofReal_ne_zero.mp hi

/-- Spectral representation of `weightedAbs`. -/
theorem weightedAbs_eq_spectral {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    weightedAbs G = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hG.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ |t|) ∘ hG.eigenvalues)) := by
  rw [weightedAbs_def, hG.cfc_eq]
  rfl

/-- Spectral representation of `weightedSign`. -/
theorem weightedSign_eq_spectral {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    weightedSign G = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hG.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ Real.sign ∘ hG.eigenvalues)) := by
  rw [weightedSign_def, hG.cfc_eq]
  rfl

/-- Spectral representation of `weightedSqrt`. -/
theorem weightedSqrt_eq_spectral {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    weightedSqrt G = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hG.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ Real.sqrt |t|) ∘ hG.eigenvalues)) := by
  rw [weightedSqrt_def, hG.cfc_eq]
  rfl

/-- `weightedAbs` agrees with Mathlib's `CFC.abs` for Hermitian matrices. -/
theorem weightedAbs_eq_cfc_abs {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    weightedAbs G = CFC.abs G := by
  rw [CFC.abs_eq_cfc_norm G hG, weightedAbs_def]
  congr 1

/-- `weightedSqrt` agrees with Mathlib's `CFC.sqrt (weightedAbs G)` for Hermitian matrices. -/
theorem weightedSqrt_eq_cfc_sqrt {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    weightedSqrt G = CFC.sqrt (weightedAbs G) := by
  have ha : 0 ≤ weightedAbs G := by
    rw [weightedAbs_def]
    exact cfc_nonneg fun x _ ↦ abs_nonneg x
  have hb : 0 ≤ weightedSqrt G := by
    rw [weightedSqrt_def]
    exact cfc_nonneg fun x _ ↦ Real.sqrt_nonneg |x|
  refine (CFC.sqrt_eq_iff (weightedAbs G) (weightedSqrt G) ha hb).mpr ?_ |>.symm
  rw [weightedSqrt_eq_spectral hG, weightedAbs_eq_spectral hG, ← map_mul, diagonal_mul_diagonal]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Function.comp_apply]
    norm_cast
    rw [Real.mul_self_sqrt (abs_nonneg _)]
  · simp [diagonal_apply_ne _ hij]

/-- $|G|$ is positive definite whenever $G$ is Hermitian and nonsingular. -/
theorem weightedAbs_posDef {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (hGu : IsUnit G) :
    (weightedAbs G).PosDef := by
  rw [weightedAbs_eq_spectral hG, Unitary.conjStarAlgAut_apply]
  refine (Unitary.isUnit_coe.posDef_star_right_conjugate_iff).mpr ?_
  rw [Matrix.posDef_diagonal_iff]
  intro i
  simp [Complex.zero_lt_real, hermitian_eigenvalues_ne_zero_of_isUnit hG hGu i]

/-- $R = |G|^{1/2}$ is positive definite whenever $G$ is Hermitian and nonsingular. -/
theorem weightedSqrt_posDef {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (hGu : IsUnit G) :
    (weightedSqrt G).PosDef := by
  rw [weightedSqrt_eq_spectral hG, Unitary.conjStarAlgAut_apply]
  refine (Unitary.isUnit_coe.posDef_star_right_conjugate_iff).mpr ?_
  rw [Matrix.posDef_diagonal_iff]
  intro i
  simp only [Function.comp_apply]
  change (0 : ℂ) < ((Real.sqrt |hG.eigenvalues i| : ℝ) : ℂ)
  rw [Complex.zero_lt_real]
  exact Real.sqrt_pos.mpr (abs_pos.mpr (hermitian_eigenvalues_ne_zero_of_isUnit hG hGu i))

/-- $J = \mathrm{sign}(G)$ is a fundamental symmetry whenever $G$ is Hermitian and nonsingular. -/
theorem isFundamentalSymmetry_weightedSign {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hGu : IsUnit G) :
    IsFundamentalSymmetry (weightedSign G) := by
  rw [isFundamentalSymmetry_def, weightedSign_eq_spectral hG]
  refine ⟨?_, ?_⟩
  · change (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hG.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ Real.sign ∘ hG.eigenvalues)))ᴴ = _
    rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  · rw [← map_mul, diagonal_mul_diagonal]
    have hdiag1 : diagonal (fun i ↦
        (RCLike.ofReal ∘ Real.sign ∘ hG.eigenvalues) i *
          (RCLike.ofReal ∘ Real.sign ∘ hG.eigenvalues) i) = (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Function.comp_apply, Matrix.one_apply_eq]
        rcases Real.sign_apply_eq_of_ne_zero (hG.eigenvalues i)
            (hermitian_eigenvalues_ne_zero_of_isUnit hG hGu i) with h1 | h1 <;>
          simp [h1]
      · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag1, map_one]

/-- $R = |G|^{1/2}$ and $J = \mathrm{sign}(G)$ commute for any Hermitian matrix $G$. -/
theorem commute_weightedSqrt_weightedSign {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    Commute (weightedSqrt G) (weightedSign G) := by
  rw [Commute, SemiconjBy, weightedSqrt_eq_spectral hG, weightedSign_eq_spectral hG, ← map_mul,
    ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij]

/-- Factorization $G = R J R$ for any Hermitian matrix $G$. -/
theorem weightedSqrt_mul_weightedSign_mul_weightedSqrt {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    weightedSqrt G * weightedSign G * weightedSqrt G = G := by
  rw [weightedSqrt_eq_spectral hG, weightedSign_eq_spectral hG, ← map_mul, ← map_mul,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  conv_rhs => rw [hG.spectral_theorem]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Function.comp_apply]
    norm_cast
    calc Real.sqrt |hG.eigenvalues i| * Real.sign (hG.eigenvalues i) *
          Real.sqrt |hG.eigenvalues i|
      _ = (Real.sqrt |hG.eigenvalues i| * Real.sqrt |hG.eigenvalues i|) *
            Real.sign (hG.eigenvalues i) := by ring
      _ = |hG.eigenvalues i| * Real.sign (hG.eigenvalues i) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = hG.eigenvalues i := by
          obtain hn | h0 | hp := lt_trichotomy (hG.eigenvalues i) 0
          · rw [abs_of_neg hn, Real.sign_of_neg hn]; ring
          · simp [h0]
          · rw [abs_of_pos hp, Real.sign_of_pos hp, mul_one]
  · simp [hij]

/-- The negative inertia index of $J = \mathrm{sign}(G)$ equals the number of negative eigenvalues
of $G$ counted with multiplicity. -/
theorem negInertia_weightedSign {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (hGu : IsUnit G) :
    negInertia (weightedSign G) =
      (Finset.univ.filter fun i : ι ↦ hG.eigenvalues i < 0).card := by
  have hJ := isFundamentalSymmetry_weightedSign hG hGu
  let J := weightedSign G
  let d : ι → ℂ := fun i ↦ (Real.sign (hG.eigenvalues i) : ℂ) + 1
  let D : Matrix ι ι ℂ := diagonal d
  let U : Matrix ι ι ℂ := (hG.eigenvectorUnitary : Matrix ι ι ℂ)
  let Us : Matrix ι ι ℂ := (star hG.eigenvectorUnitary : Matrix ι ι ℂ)
  have hJ1 : J + 1 = U * D * Us := by
    have hspec := weightedSign_eq_spectral hG
    change J = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hG.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ Real.sign ∘ hG.eigenvalues)) at hspec
    rw [hspec, ← map_one (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hG.eigenvectorUnitary),
      ← map_add, Unitary.conjStarAlgAut_apply]
    congr 1
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, d]
    · simp [D, hij]
  have hU_mul : U * Us = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hUs_mul : Us * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  let Uclm := Matrix.toEuclideanCLM (𝕜 := ℂ) U
  let Usclm := Matrix.toEuclideanCLM (𝕜 := ℂ) Us
  have hUs_inv : ∀ x : EuclideanSpace ℂ ι, Uclm (Usclm x) = x := fun x ↦ by
    change (Uclm * Usclm) x = x
    rw [← map_mul, hU_mul, map_one, one_apply_eq_self]
  have hU_inv : ∀ x : EuclideanSpace ℂ ι, Usclm (Uclm x) = x := fun x ↦ by
    change (Usclm * Uclm) x = x
    rw [← map_mul, hUs_mul, map_one, one_apply_eq_self]
  have hconj_lin : ∀ x : EuclideanSpace ℂ ι,
      Matrix.toEuclideanLin (J + 1) x = Uclm (Matrix.toEuclideanLin D (Usclm x)) := by
    intro x
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) (J + 1) x,
      ← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) D (Usclm x)]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (J + 1) x =
      (Uclm * (Matrix.toEuclideanCLM (𝕜 := ℂ) D * Usclm)) x
    rw [← map_mul, ← map_mul, ← Matrix.mul_assoc, hJ1]
  have hker_eq : LinearMap.ker (Matrix.toEuclideanLin D) =
      Submodule.span ℂ (Set.range fun i : {i : ι // hG.eigenvalues i < 0} ↦
        WithLp.toLp (2 : ENNReal) (Pi.single i.1 (1 : ℂ) : ι → ℂ)) := by
    have hd0 : ∀ i : ι, d i = 0 ↔ hG.eigenvalues i < 0 := fun i ↦ by
      dsimp [d]
      rcases Real.sign_apply_eq_of_ne_zero (hG.eigenvalues i)
          (hermitian_eigenvalues_ne_zero_of_isUnit hG hGu i) with hs | hs
      · have hlt : hG.eigenvalues i < 0 := by
          by_contra hge
          push Not at hge
          have hgt : 0 < hG.eigenvalues i :=
            lt_of_le_of_ne hge (Ne.symm (hermitian_eigenvalues_ne_zero_of_isUnit hG hGu i))
          rw [Real.sign_of_pos hgt] at hs
          linarith
        simp [hs, hlt]
      · have hnlt : ¬ hG.eigenvalues i < 0 := by
          intro hlt
          rw [Real.sign_of_neg hlt] at hs
          linarith
        simp [hs, hnlt]
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx_comp : ∀ i : ι, d i * x.ofLp i = 0 := fun i ↦ by
        have hi := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) hx
        simpa [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] using hi
      have hrepr : x =
          ∑ i : ι, x.ofLp i • WithLp.toLp (2 : ENNReal) (Pi.single i (1 : ℂ) : ι → ℂ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hrepr]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : hG.eigenvalues i < 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have hd_ne : d i ≠ 0 := fun h0 ↦ hi ((hd0 i).mp h0)
        have hxi : x.ofLp i = 0 := (mul_eq_zero.mp (hx_comp i)).resolve_left hd_ne
        simp [hxi]
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext k
      simp only [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Pi.zero_apply]
      by_cases hik : k = i
      · subst hik
        rw [(hd0 k).mpr hi, zero_mul]
      · simp [Pi.single_eq_of_ne hik]
  let e : LinearMap.ker (Matrix.toEuclideanLin (J + 1)) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toEuclideanLin D) :=
    { toFun := fun x ↦ ⟨Usclm x.1, by
        rw [LinearMap.mem_ker]
        have hx := LinearMap.mem_ker.mp x.2
        rw [hconj_lin x.1] at hx
        have h1 := congrArg Usclm hx
        simpa [hU_inv] using h1⟩
      invFun := fun y ↦ ⟨Uclm y.1, by
        rw [LinearMap.mem_ker, hconj_lin, hU_inv, LinearMap.mem_ker.mp y.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (hUs_inv x.1)
      right_inv := fun y ↦ Subtype.ext (hU_inv y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add Usclm x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul Usclm c x.1) }
  rw [negInertia_def, e.finrank_eq, hker_eq]
  have hlin : LinearIndependent ℂ (fun i : {i : ι // hG.eigenvalues i < 0} ↦
      WithLp.toLp (2 : ENNReal) (Pi.single i.1 (1 : ℂ) : ι → ℂ)) := by
    have horth : Orthonormal ℂ
        (fun i : ι ↦ WithLp.toLp (2 : ENNReal) (Pi.single i (1 : ℂ) : ι → ℂ)) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [PiLp.inner_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_apply]
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp
      · simp [Pi.single_apply, hij]
    exact horth.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hlin, Fintype.card_subtype]

/-- The positive inertia index of $J = \mathrm{sign}(G)$ equals the number of positive eigenvalues
of $G$ counted with multiplicity. -/
theorem posInertia_weightedSign {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (hGu : IsUnit G) :
    posInertia (weightedSign G) =
      (Finset.univ.filter fun i : ι ↦ 0 < hG.eigenvalues i).card := by
  have hJ := isFundamentalSymmetry_weightedSign hG hGu
  rw [posInertia_eq_card_sub_of_isFundamentalSymmetry hJ, negInertia_weightedSign hG hGu]
  have hcomp : (Finset.univ.filter fun i : ι ↦ 0 < hG.eigenvalues i) =
      (Finset.univ.filter fun i : ι ↦ hG.eigenvalues i < 0)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
    constructor
    · intro hpos; exact hpos.le
    · intro hge
      exact lt_of_le_of_ne hge (Ne.symm (hermitian_eigenvalues_ne_zero_of_isUnit hG hGu i))
  rw [hcomp, Finset.card_compl]

/-- Characterization $\|T\|_{|G|} = \sup_{x \ne 0} \|Tx\|_{|G|} / \|x\|_{|G|}$ from
. -/
theorem weightedOpNorm_eq_sSup_ratio {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hGu : IsUnit G) (T : Matrix ι ι ℂ) :
    weightedOpNorm G T = sSup {r : ℝ | ∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧
      r = weightedVecNorm G (T.toEuclideanLin x) / weightedVecNorm G x} := by
  let R := weightedSqrt G
  have hRu : IsUnit R := (weightedSqrt_posDef hG hGu).isUnit
  have hRdet : R.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R).mp hRu).ne_zero
  let S := {r : ℝ | ∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧
    r = weightedVecNorm G (T.toEuclideanLin x) / weightedVecNorm G x}
  rcases isEmpty_or_nonempty ι with _ | _
  · have hS : S = ∅ := by
      ext r
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx
      exact False.elim (hx (Subsingleton.elim x 0))
    have hM0 : R * T * R⁻¹ = 0 := Subsingleton.elim _ _
    change ‖R * T * R⁻¹‖ = sSup S
    rw [hM0, norm_zero, hS, Real.sSup_empty]
  · have hlin_eq : ∀ x : EuclideanSpace ℂ ι,
        R.toEuclideanLin (T.toEuclideanLin x) =
          (R * T * R⁻¹).toEuclideanLin (R.toEuclideanLin x) := by
      intro x
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) R,
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) T,
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) (R * T * R⁻¹),
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) R]
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) R * Matrix.toEuclideanCLM (𝕜 := ℂ) T) x =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (R * T * R⁻¹) * Matrix.toEuclideanCLM (𝕜 := ℂ) R) x
      rw [← map_mul, ← map_mul, Matrix.mul_assoc (R * T) R⁻¹ R,
        Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hRu), Matrix.mul_one]
    have hRx_ne : ∀ {x : EuclideanSpace ℂ ι}, x ≠ 0 → R.toEuclideanLin x ≠ 0 := by
      intro x hx h0
      apply hx
      have hinv : Matrix.toEuclideanCLM (𝕜 := ℂ) R⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℂ) R x) = x := by
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) R⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℂ) R) x = x
        rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det R).mp hRu),
          map_one, one_apply_eq_self]
      rw [Matrix.toEuclideanCLM_apply (𝕜 := ℂ) R x, h0, map_zero] at hinv
      exact hinv.symm
    have hS_ne : S.Nonempty := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      let x0 : EuclideanSpace ℂ ι := WithLp.toLp (2 : ENNReal) (Pi.single i (1 : ℂ) : ι → ℂ)
      have hx0 : x0 ≠ 0 := by
        intro h
        have hval := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) h
        simp [x0] at hval
      exact ⟨_, x0, hx0, rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨weightedOpNorm G T, ?_⟩
      rintro r ⟨x, hx, rfl⟩
      rw [weightedVecNorm_def, weightedVecNorm_def, hlin_eq x, weightedOpNorm_def]
      have hy0 : R.toEuclideanLin x ≠ 0 := hRx_ne hx
      have hy_pos : 0 < ‖R.toEuclideanLin x‖ := norm_pos_iff.mpr hy0
      rw [div_le_iff₀ hy_pos]
      exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (R * T * R⁻¹)).le_opNorm (R.toEuclideanLin x)
    refine le_antisymm ?_ (csSup_le hS_ne fun r hr ↦ ?_)
    · rw [weightedOpNorm_def, ← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sSup_nonneg (by
        rintro _ ⟨x, _, rfl⟩
        rw [weightedVecNorm_def, weightedVecNorm_def]
        exact div_nonneg (norm_nonneg _) (norm_nonneg _))) fun y ↦ ?_
      by_cases hy : y = 0
      · simp [hy]
      · let x := (Matrix.toEuclideanCLM (𝕜 := ℂ) R⁻¹) y
        have hRx_eq : R.toEuclideanLin x = y := by
          rw [← Matrix.toEuclideanCLM_apply]
          exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hRdet y
        have hx : x ≠ 0 := fun h0 ↦ hy (by
          rw [← hRx_eq, h0, map_zero])
        have hmem : weightedVecNorm G (T.toEuclideanLin x) / weightedVecNorm G x ∈ S :=
          ⟨x, hx, rfl⟩
        have hle := le_csSup hS_bdd hmem
        rw [weightedVecNorm_def, weightedVecNorm_def, hlin_eq x, hRx_eq,
          div_le_iff₀ (norm_pos_iff.mpr hy)] at hle
        change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (R * T * R⁻¹)) y‖ ≤ sSup S * ‖y‖
        rw [Matrix.toEuclideanCLM_apply]
        exact hle
    · rcases hr with ⟨x, hx, rfl⟩
      rw [weightedVecNorm_def, weightedVecNorm_def, hlin_eq x, weightedOpNorm_def]
      have hy_pos : 0 < ‖R.toEuclideanLin x‖ := norm_pos_iff.mpr (hRx_ne hx)
      rw [div_le_iff₀ hy_pos]
      exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (R * T * R⁻¹)).le_opNorm (R.toEuclideanLin x)

/-! ### Part 3: Nonsingular Hermitian Metric Corollary -/

private lemma conj_pow {R M : Matrix ι ι ℂ} (hRu : IsUnit R) (k : ℕ) :
    (R * M * R⁻¹) ^ k = R * M ^ k * R⁻¹ := by
  induction k with
  | zero =>
    simp [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R).mp hRu)]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (R * M ^ k * R⁻¹) * (R * M * R⁻¹)
      _ = R * M ^ k * (R⁻¹ * R) * M * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R * M ^ k * 1 * M * R⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det R).mp hRu)]
      _ = R * (M ^ k * M) * R⁻¹ := by simp [Matrix.mul_assoc]

private lemma conj_inv {R M : Matrix ι ι ℂ} (hRu : IsUnit R) :
    (R * M * R⁻¹)⁻¹ = R * M⁻¹ * R⁻¹ := by
  by_cases hM : IsUnit M
  · refine Matrix.inv_eq_right_inv ?_
    calc (R * M * R⁻¹) * (R * M⁻¹ * R⁻¹)
      _ = R * M * (R⁻¹ * R) * M⁻¹ * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R * (M * M⁻¹) * R⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det R).mp hRu), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = R * 1 * R⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
      _ = 1 := by
          rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R).mp hRu)]
  · have hconj : ¬ IsUnit (R * M * R⁻¹) := by
      intro h
      apply hM
      lift R to (Matrix ι ι ℂ)ˣ using hRu
      rw [← Matrix.coe_units_inv] at h
      have h1 := ((Units.isUnit R⁻¹).mul h).mul (Units.isUnit R)
      simpa [Matrix.mul_assoc] using h1
    rw [Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hM),
      Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hconj),
      Matrix.mul_zero, Matrix.zero_mul]

private lemma similarity_invariants {R A : Matrix ι ι ℂ} (hRu : IsUnit R) :
    spectrum ℂ (R * A * R⁻¹) = spectrum ℂ A ∧
      spectralRadius ℂ (R * A * R⁻¹) = spectralRadius ℂ A ∧
      minpolyDeg (R * A * R⁻¹) = minpolyDeg A := by
  let u := hRu.unit
  have huR : (u : Matrix ι ι ℂ) = R := IsUnit.unit_spec hRu
  have huinv : (↑u⁻¹ : Matrix ι ι ℂ) = R⁻¹ := by
    rw [Matrix.coe_units_inv, huR]
  have hspec : spectrum ℂ (R * A * R⁻¹) = spectrum ℂ A := by
    rw [← huinv, ← huR]
    exact spectrum.units_conjugate
  have hrho : spectralRadius ℂ (R * A * R⁻¹) = spectralRadius ℂ A := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  let e : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun M ↦ (u : Matrix ι ι ℂ) * M * (↑u⁻¹ : Matrix ι ι ℂ)
      invFun := fun M ↦ (↑u⁻¹ : Matrix ι ι ℂ) * M * (u : Matrix ι ι ℂ)
      left_inv := fun M ↦ by simp [Matrix.mul_assoc]
      right_inv := fun M ↦ by simp [Matrix.mul_assoc]
      map_mul' := fun M1 M2 ↦ by simp [Matrix.mul_assoc]
      map_add' := fun M1 M2 ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  have hmin : minpolyDeg (R * A * R⁻¹) = minpolyDeg A := by
    rw [minpolyDeg_def, minpolyDeg_def, show R * A * R⁻¹ = e A by simp [e, huR, huinv],
      minpoly.algEquiv_eq]
  exact ⟨hspec, hrho, hmin⟩

private lemma metric_transfer {G A : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hGu : IsUnit G) (hAG : Aᴴ * G = G * A) :
    let R := weightedSqrt G
    let J := weightedSign G
    let B := R * A * R⁻¹
    IsFundamentalSymmetry J ∧ IsJSelfadjoint J B ∧
      spectrum ℂ B = spectrum ℂ A ∧
      spectralRadius ℂ B = spectralRadius ℂ A ∧
      effectiveDim J B = effectiveDim J A ∧
      maxPowerGrowth B = weightedMaxPowerGrowth G A ∧
      discreteKreiss B = weightedDiscreteKreiss G A ∧
      ∀ γ : ℝ, scaledDiscreteKreiss γ B = weightedScaledDiscreteKreiss γ G A := by
  intro R J B
  have hJ := isFundamentalSymmetry_weightedSign hG hGu
  have hR_pos := weightedSqrt_posDef hG hGu
  have hRu : IsUnit R := hR_pos.isUnit
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRu
  have hRherm : R.IsHermitian := hR_pos.isHermitian
  have hRinv_herm : R⁻¹.IsHermitian := hR_pos.inv.isHermitian
  have hB_sa : IsJSelfadjoint J B := by
    rw [isJSelfadjoint_def]
    have hB_conj : Bᴴ = R⁻¹ * Aᴴ * R := by
      dsimp [B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRherm.eq, hRinv_herm.eq,
        Matrix.mul_assoc]
    rw [hB_conj]
    have hfac : Aᴴ * (R * J * R) = (R * J * R) * A := by
      rwa [weightedSqrt_mul_weightedSign_mul_weightedSqrt hG]
    have hmul := congrArg (fun M ↦ R⁻¹ * M * R⁻¹) hfac
    calc (R⁻¹ * Aᴴ * R) * J
      _ = R⁻¹ * (Aᴴ * (R * J * R)) * R⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one]
      _ = R⁻¹ * ((R * J * R) * A) * R⁻¹ := hmul
      _ = J * (R * A * R⁻¹) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc R⁻¹ R, Matrix.nonsing_inv_mul R hRdet, Matrix.one_mul]
  obtain ⟨hspec, hrho, hmin⟩ := similarity_invariants (A := A) hRu
  have heff : effectiveDim J B = effectiveDim J A := by
    rw [effectiveDim_def, effectiveDim_def, hmin]
  have hM : maxPowerGrowth B = weightedMaxPowerGrowth G A := by
    rw [maxPowerGrowth_def, weightedMaxPowerGrowth_def]
    refine iSup_congr fun k ↦ ?_
    rw [show B ^ k = R * A ^ k * R⁻¹ from conj_pow hRu k, weightedOpNorm_def]
  have hres_eq : ∀ z : ℂ, (z • (1 : Matrix ι ι ℂ) - B)⁻¹ =
      R * (z • (1 : Matrix ι ι ℂ) - A)⁻¹ * R⁻¹ := by
    intro z
    have hsub : z • (1 : Matrix ι ι ℂ) - B = R * (z • (1 : Matrix ι ι ℂ) - A) * R⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ hRdet]
    rw [hsub, conj_inv hRu]
  have hK : discreteKreiss B = weightedDiscreteKreiss G A := by
    rw [discreteKreiss_def, weightedDiscreteKreiss_def]
    refine iSup_congr fun z ↦ ?_
    rw [hres_eq z.1, weightedOpNorm_def]
  have hK_scaled : ∀ γ : ℝ, scaledDiscreteKreiss γ B = weightedScaledDiscreteKreiss γ G A := by
    intro γ
    rw [scaledDiscreteKreiss_def, weightedScaledDiscreteKreiss_def]
    refine iSup_congr fun z ↦ ?_
    rw [hres_eq z.1, weightedOpNorm_def]
  exact ⟨hJ, hB_sa, hspec, hrho, heff, hM, hK, hK_scaled⟩

/-- Weighted-norm uniform Kreiss estimate (, first display):
for a nonsingular Hermitian matrix $G$ and $A$ satisfying $A^* G = G A$ with
$\sigma(A) \subseteq \overline{\mathbb{D}}$,
$$
\mathcal{M}_{|G|}(A) \le e\,\nu_{\mathrm{sign}(G)}(A)\,\mathcal{K}_{|G|}(A).
$$ -/
theorem metric_uniform_bound {G A : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hGu : IsUnit G) (hAG : Aᴴ * G = G * A)
    (hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 1) :
    weightedMaxPowerGrowth G A ≤
      ENNReal.ofReal (Real.exp 1 * (effectiveDim (weightedSign G) A : ℝ)) *
        weightedDiscreteKreiss G A := by
  obtain ⟨hJ, hB_sa, hspecB, _, heff, hM, hK, _⟩ := metric_transfer hG hGu hAG
  have hspecB' : ∀ z ∈ spectrum ℂ (weightedSqrt G * A * (weightedSqrt G)⁻¹), ‖z‖ ≤ 1 := by
    rwa [hspecB]
  have hmain := kreiss_uniform_bound hJ hB_sa hspecB'
  rwa [hM, heff, hK] at hmain

/-- Weighted-norm geometric decay estimate (, extended `ℝ≥0∞` form):
for a nonsingular Hermitian matrix $G$, $A^* G = G A$, $\rho(A) < \gamma$, and $k \ge 1$,
$$
\|A^k\|_{|G|} \le \nu_{\mathrm{sign}(G)}(A)\left(1 + \frac{1}{k}\right)^k
\mathcal{K}_{\gamma,|G|}(A)\gamma^k \le e\,\nu_{\mathrm{sign}(G)}(A)
\mathcal{K}_{\gamma,|G|}(A)\gamma^k.
$$ -/
theorem metric_geometric_decay_ennreal {G A : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hGu : IsUnit G) (hAG : Aᴴ * G = G * A)
    {γ : ℝ} (hρ : spectralRadius ℂ A < ENNReal.ofReal γ) {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal (weightedOpNorm G (A ^ k)) ≤
        ENNReal.ofReal ((effectiveDim (weightedSign G) A : ℝ) *
          (1 + 1 / (k : ℝ)) ^ k * γ ^ k) * weightedScaledDiscreteKreiss γ G A ∧
      ENNReal.ofReal ((effectiveDim (weightedSign G) A : ℝ) *
          (1 + 1 / (k : ℝ)) ^ k * γ ^ k) * weightedScaledDiscreteKreiss γ G A ≤
        ENNReal.ofReal (Real.exp 1 * (effectiveDim (weightedSign G) A : ℝ) * γ ^ k) *
          weightedScaledDiscreteKreiss γ G A := by
  have hRu : IsUnit (weightedSqrt G) := (weightedSqrt_posDef hG hGu).isUnit
  obtain ⟨hJ, hB_sa, _, hrhoB, heff, _, _, hKγ⟩ := metric_transfer hG hGu hAG
  have hρB' : spectralRadius ℂ (weightedSqrt G * A * (weightedSqrt G)⁻¹) < ENNReal.ofReal γ := by
    rwa [hrhoB]
  obtain ⟨h1, h2⟩ := geometric_decay_ennreal hJ hB_sa hρB' hk
  rw [conj_pow hRu k, ← weightedOpNorm_def G (A ^ k)] at h1
  rw [heff, hKγ γ] at h1 h2
  exact ⟨h1, h2⟩

/-- Weighted-norm geometric decay estimate (, real-valued form):
for a nonsingular Hermitian matrix $G$, $A^* G = G A$, $\rho(A) < \gamma$, and $k \ge 1$,
$$
\|A^k\|_{|G|} \le \nu_{\mathrm{sign}(G)}(A)\left(1 + \frac{1}{k}\right)^k
\mathcal{K}_{\gamma,|G|}(A)\gamma^k \le e\,\nu_{\mathrm{sign}(G)}(A)
\mathcal{K}_{\gamma,|G|}(A)\gamma^k.
$$ -/
theorem metric_geometric_decay {G A : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hGu : IsUnit G) (hAG : Aᴴ * G = G * A)
    {γ : ℝ} (hρ : spectralRadius ℂ A < ENNReal.ofReal γ) {k : ℕ} (hk : 1 ≤ k) :
    weightedOpNorm G (A ^ k) ≤ (effectiveDim (weightedSign G) A : ℝ) *
          (1 + 1 / (k : ℝ)) ^ k * (weightedScaledDiscreteKreiss γ G A).toReal * γ ^ k ∧
      (effectiveDim (weightedSign G) A : ℝ) * (1 + 1 / (k : ℝ)) ^ k *
          (weightedScaledDiscreteKreiss γ G A).toReal * γ ^ k ≤
        Real.exp 1 * (effectiveDim (weightedSign G) A : ℝ) *
          (weightedScaledDiscreteKreiss γ G A).toReal * γ ^ k := by
  have hRu : IsUnit (weightedSqrt G) := (weightedSqrt_posDef hG hGu).isUnit
  obtain ⟨hJ, hB_sa, _, hrhoB, heff, _, _, hKγ⟩ := metric_transfer hG hGu hAG
  have hρB' : spectralRadius ℂ (weightedSqrt G * A * (weightedSqrt G)⁻¹) < ENNReal.ofReal γ := by
    rwa [hrhoB]
  obtain ⟨h1, h2⟩ := geometric_decay hJ hB_sa hρB' hk
  rw [conj_pow hRu k, ← weightedOpNorm_def G (A ^ k)] at h1
  rw [heff, hKγ γ] at h1 h2
  exact ⟨h1, h2⟩

end Consequences

end Papers.arxiv_2608_29823
