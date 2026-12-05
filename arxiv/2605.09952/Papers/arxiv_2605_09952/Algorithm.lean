module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Fast Evaluation of the
   Azimuthal Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives",
   arXiv:2605.09952, https://arxiv.org/abs/2605.09952, DOI:
   https://doi.org/10.1016/j.jcp.2026.115464. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09952.ContourDeformation
public import Papers.arxiv_2605_09952.RecurrenceSolver

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Complete Fast Evaluators for Modal Green's Functions and Cylindrical Derivative Jets

This module formalizes Section 6 of *Fast Evaluation of the Azimuthal
Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives* (`arXiv:2605.09952`)
under standard Lean axioms:
1. Shared Bernstein-ellipse parameter selection `contourRho` ($B^{1 / \max(m, 5)}$) unifying low
   modes $m \le 5$ on the $m = 5$ contour and high modes on the $m$-contour.
2. The non-decay all-mode evaluator `algoAllGm` combining four boundary contour evaluations at
   $\{0, 1, M - 1, M\}$ with the $(M - 3) \times (M - 3)$ pentadiagonal solve, its banded Givens
   QR realization `exists_givens_qr_algoAllGm`, unconditional low-frequency exactness
   `algoAllGm_eq_modalGreen_of_lowFreq`, and concrete off-axis witness `algoAllGm_witness_exact`.
3. The non-decay value-and-derivatives evaluator `algoAllGmDeriv` assembling the full 15-component
   cylindrical jet (`algoAllGmDeriv_eq_exactCylindricalJet`), together with the forced
   pentadiagonal mitigation `algoPentaDa` (`algoPentaDa_eq_modalGreenABDa`).
4. The decay-regime Miller evaluators `algoDecayGm` and `algoDecayDeriv`, exact interior
   perturbation identity `algoDecayGm_sub_modalGreen_interior`, explicit diagonal-dominance error
   bound `norm_algoDecayGm_sub_modalGreen_le`, asymptotic Miller convergence
   `tendsto_algoDecayGm_modalGreen` as $M' \to \infty$, exactness of the seeded downward pipeline
   `downwardDerivJet_exact`, and zero-seeded downward derivative error bounds.

## Main declarations

* `Papers.arxiv_2605_09952.contourRho`, `Papers.arxiv_2605_09952.one_lt_contourRho`
* `Papers.arxiv_2605_09952.algoAllGm`, `Papers.arxiv_2605_09952.algoAllGm_eq_modalGreen`,
  `Papers.arxiv_2605_09952.exists_givens_qr_algoAllGm`,
  `Papers.arxiv_2605_09952.algoAllGm_eq_modalGreen_of_lowFreq`,
  `Papers.arxiv_2605_09952.algoAllGm_witness_exact`
* `Papers.arxiv_2605_09952.algoAllGmDeriv`,
  `Papers.arxiv_2605_09952.algoAllGmDeriv_eq_exactCylindricalJet`,
  `Papers.arxiv_2605_09952.algoPentaDa`, `Papers.arxiv_2605_09952.algoPentaDa_eq_modalGreenABDa`
* `Papers.arxiv_2605_09952.algoDecayGm`,
  `Papers.arxiv_2605_09952.algoDecayGm_sub_modalGreen_interior`,
  `Papers.arxiv_2605_09952.norm_algoDecayGm_sub_modalGreen_le`,
  `Papers.arxiv_2605_09952.tendsto_algoDecayGm_modalGreen`
* `Papers.arxiv_2605_09952.downwardDerivJet`, `Papers.arxiv_2605_09952.downwardDerivJet_exact`,
  `Papers.arxiv_2605_09952.algoDecayDa`, `Papers.arxiv_2605_09952.algoDecayDeriv`,
  `Papers.arxiv_2605_09952.norm_algoDecayDa_sub_modalGreenABDa_le`,
  `Papers.arxiv_2605_09952.norm_algoDecayDeriv_dz_sub_exact_le`

## Source correspondence

`main1.tex`, Section 6:
* `\label{rmk:rhob}`, `\label{rem:seed_pairs}`:
  `Papers.arxiv_2605_09952.contourRho`, `Papers.arxiv_2605_09952.contourRho_of_le_five`,
  `Papers.arxiv_2605_09952.contourRho_of_five_le`, `Papers.arxiv_2605_09952.one_lt_contourRho`.
* Section 6.1, Algorithm 1:
  `Papers.arxiv_2605_09952.algoAllGm`, `Papers.arxiv_2605_09952.algoAllGm_eq_modalGreen`,
  `Papers.arxiv_2605_09952.exists_givens_qr_algoAllGm`,
  `Papers.arxiv_2605_09952.algoAllGm_eq_modalGreen_of_lowFreq`,
  `Papers.arxiv_2605_09952.algoAllGm_witness_exact`.
* Section 6.2, Algorithm 2, Remark 6.3: `Papers.arxiv_2605_09952.algoAllGmDeriv`,
  `Papers.arxiv_2605_09952.algoAllGmDeriv_eq_exactCylindricalJet`,
  `Papers.arxiv_2605_09952.algoPentaDa`,
  `Papers.arxiv_2605_09952.algoPentaDa_eq_modalGreenABDa`.
* Section 6.3, Algorithm 3, Algorithm 4: `Papers.arxiv_2605_09952.algoDecayGm`,
  `Papers.arxiv_2605_09952.algoDecayGm_zero_one`,
  `Papers.arxiv_2605_09952.algoDecayGm_sub_modalGreen_interior`,
  `Papers.arxiv_2605_09952.norm_algoDecayGm_sub_modalGreen_le`,
  `Papers.arxiv_2605_09952.tendsto_algoDecayGm_modalGreen`,
  `Papers.arxiv_2605_09952.downwardDerivJet`,
  `Papers.arxiv_2605_09952.downwardDerivJet_exact`,
  `Papers.arxiv_2605_09952.algoDecayDa`, `Papers.arxiv_2605_09952.algoDecayDeriv`,
  `Papers.arxiv_2605_09952.norm_algoDecayDa_sub_modalGreenABDa_le`,
  `Papers.arxiv_2605_09952.norm_algoDecayDeriv_dz_sub_exact_le`.

## Formalization Notes

None.
-/

public section

open Complex Filter Set
open scoped Topology Real Matrix

namespace Papers.arxiv_2605_09952

/-! ### Shared Bernstein-ellipse parameter selection -/

/-- Shared Bernstein-ellipse parameter $\rho_m(B) = B^{1 / \max(m, 5)}$, clamping modes $m \le 5$
to the $m = 5$ contour while using $B^{1 / m}$ for $m \ge 5$. -/
noncomputable def contourRho (B : ℝ) (m : ℕ) : ℝ :=
  B ^ ((max (m : ℝ) 5)⁻¹)

/-- Explicit formula for `contourRho`. -/
theorem contourRho_def (B : ℝ) (m : ℕ) :
    contourRho B m = B ^ ((max (m : ℝ) 5)⁻¹) := by rfl

/-- Modes $m \le 5$ use the clamped $m = 5$ Bernstein-ellipse parameter $B^{1 / 5}$. -/
theorem contourRho_of_le_five (B : ℝ) {m : ℕ} (hm : m ≤ 5) :
    contourRho B m = B ^ ((5 : ℝ)⁻¹) := by
  have hm' : (m : ℝ) ≤ 5 := by exact_mod_cast hm
  rw [contourRho_def, max_eq_right hm']

@[simp, grind =]
theorem contourRho_five (B : ℝ) : contourRho B 5 = B ^ ((5 : ℝ)⁻¹) :=
  contourRho_of_le_five B le_rfl

/-- Modes $m \ge 5$ use the mode-scaled Bernstein-ellipse parameter $B^{1 / m}$. -/
theorem contourRho_of_five_le (B : ℝ) {m : ℕ} (hm : 5 ≤ m) :
    contourRho B m = B ^ ((m : ℝ)⁻¹) := by
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  rw [contourRho_def, max_eq_left hm']

/-- Whenever $B > 1$, `contourRho B m > 1` for every mode index $m \in \mathbb{N}$. -/
theorem one_lt_contourRho {B : ℝ} (hB : 1 < B) (m : ℕ) : 1 < contourRho B m := by
  rw [contourRho_def]
  exact Real.one_lt_rpow hB
    (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5) (le_max_right _ _)))

/-! ### Private coordinate and contour bridge helpers -/

private lemma ab_lt_of_offAxis {r z r' z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2 :=
  abs_two_mul_lt_refRadius_sq hr.le hr'.le hsep

private lemma contourEvalGm_eq_modalGreen {k r z r' z' B : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (hB : 1 < B) (n m : ℕ) :
    contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B n) m =
      modalGreen k (m : ℤ) r z r' z' :=
  (modalGreen_eq_contourEvalGm k (m : ℤ) hr hr' hsep (one_lt_contourRho hB n)).symm

private lemma contourEvalGm_eq_modalGreenAB {k r z r' z' B : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (hB : 1 < B) (n m : ℕ) :
    contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B n) m =
      modalGreenAB k m (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') :=
  (contourEvalGm_eq_modalGreen hr hr' hsep hB n m).trans
    (modalGreen_eq_modalGreenAB_of_abs_lt k (m : ℤ) (ab_lt_of_offAxis hr hr' hsep))

private lemma lowFreq_mul_lt {k r z r' z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z'))
    (hlow : k ^ 2 * (2 * r * r') ^ 2 / (r ^ 2 + r' ^ 2 + (z - z') ^ 2) <
      12 * (1 - singularityParam r z r' z')) :
    0 < r ^ 2 + r' ^ 2 + (z - z') ^ 2 ∧
      k ^ 2 * (2 * r * r') ^ 2 <
        12 * (r ^ 2 + r' ^ 2 + (z - z') ^ 2) *
          (1 - |2 * r * r'| / (r ^ 2 + r' ^ 2 + (z - z') ^ 2)) := by
  have hab := ab_lt_of_offAxis hr hr' hsep
  have ha : 0 < r ^ 2 + r' ^ 2 + (z - z') ^ 2 := lt_of_le_of_lt (abs_nonneg _) hab
  have hα : singularityParam r z r' z' =
      |2 * r * r'| / (r ^ 2 + r' ^ 2 + (z - z') ^ 2) := by
    rw [singularityParam_def, refRadius_sq, abs_of_pos (by positivity : 0 < 2 * r * r')]
  rw [hα, div_lt_iff₀ ha] at hlow
  exact ⟨ha, by linarith⟩

/-! ### Non-decay all-mode evaluator -/

/-- Non-decay all-mode evaluator computing $\{G_{k,m}\}_{m=0}^{M}$ by direct contour deformation on
the $m = 5$ contour when $M \le 5$, and by boundary contour evaluation at $\{0, 1, M - 1, M\}$
paired with the $(M - 3) \times (M - 3)$ pentadiagonal linear solve when $M > 5$. -/
noncomputable def algoAllGm (k r z r' z' B : ℝ) (M m : ℕ) : ℂ :=
  let R₀ := refRadius r z r' z'
  let α := singularityParam r z r' z'
  let κ := dimlessKappa k r z r' z'
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  if M ≤ 5 then
    if m ≤ M then contourEvalGm R₀ α κ (contourRho B 5) m else 0
  else if m = 0 then
    contourEvalGm R₀ α κ (contourRho B 5) 0
  else if m = 1 then
    contourEvalGm R₀ α κ (contourRho B 5) 1
  else if hm : 2 ≤ m ∧ m + 2 ≤ M then
    ((pentaMatrix k a b M)⁻¹ *ᵥ
      pentaRHS k a b M
        (contourEvalGm R₀ α κ (contourRho B 5) 0)
        (contourEvalGm R₀ α κ (contourRho B 5) 1)
        (contourEvalGm R₀ α κ (contourRho B M) (M - 1))
        (contourEvalGm R₀ α κ (contourRho B M) M))
      ⟨m - 2, by omega⟩
  else if m = M - 1 then
    contourEvalGm R₀ α κ (contourRho B M) (M - 1)
  else if m = M then
    contourEvalGm R₀ α κ (contourRho B M) M
  else 0

/-- Explicit formula for `algoAllGm`. -/
theorem algoAllGm_def (k r z r' z' B : ℝ) (M m : ℕ) :
    algoAllGm k r z r' z' B M m =
      let R₀ := refRadius r z r' z'
      let α := singularityParam r z r' z'
      let κ := dimlessKappa k r z r' z'
      let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
      let b := 2 * r * r'
      if M ≤ 5 then
        if m ≤ M then contourEvalGm R₀ α κ (contourRho B 5) m else 0
      else if m = 0 then
        contourEvalGm R₀ α κ (contourRho B 5) 0
      else if m = 1 then
        contourEvalGm R₀ α κ (contourRho B 5) 1
      else if hm : 2 ≤ m ∧ m + 2 ≤ M then
        ((pentaMatrix k a b M)⁻¹ *ᵥ
          pentaRHS k a b M
            (contourEvalGm R₀ α κ (contourRho B 5) 0)
            (contourEvalGm R₀ α κ (contourRho B 5) 1)
            (contourEvalGm R₀ α κ (contourRho B M) (M - 1))
            (contourEvalGm R₀ α κ (contourRho B M) M))
          ⟨m - 2, by omega⟩
      else if m = M - 1 then
        contourEvalGm R₀ α κ (contourRho B M) (M - 1)
      else if m = M then
        contourEvalGm R₀ α κ (contourRho B M) M
      else 0 := by rfl

/-- When $M \le 5$ and $m \le M$, `algoAllGm` evaluates `contourEvalGm` on the $m = 5$ contour. -/
theorem algoAllGm_of_le_five (k r z r' z' B : ℝ) {M m : ℕ} (hM : M ≤ 5) (hm : m ≤ M) :
    algoAllGm k r z r' z' B M m =
      contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) m := by
  rw [algoAllGm_def]; simp only [hM, hm, ↓reduceIte]

/-- Outside the requested range $0 \le m \le M$, `algoAllGm` vanishes. -/
@[simp, grind =]
theorem algoAllGm_of_gt (k r z r' z' B : ℝ) {M m : ℕ} (hm : M < m) :
    algoAllGm k r z r' z' B M m = 0 := by
  rw [algoAllGm_def]
  dsimp only
  split_ifs <;> first | rfl | omega

/-- At mode $m = 0$, `algoAllGm` always evaluates `contourEvalGm` on the $m = 5$ contour. -/
@[simp, grind =]
theorem algoAllGm_zero (k r z r' z' B : ℝ) (M : ℕ) :
    algoAllGm k r z r' z' B M 0 =
      contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 0 := by
  rw [algoAllGm_def]; dsimp only
  by_cases h : M ≤ 5 <;> simp [h]

/-- Exactness of `algoAllGm`: for off-axis distinct cylindrical points and $B > 1$, whenever
$M \le 5$ or `pentaMatrix` is invertible, `algoAllGm` recovers `modalGreen` for all $m \le M$. -/
theorem algoAllGm_eq_modalGreen (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (hB : 1 < B) {M : ℕ}
    (hM : M ≤ 5 ∨ IsUnit (pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M))
    {m : ℕ} (hm : m ≤ M) :
    algoAllGm k r z r' z' B M m = modalGreen k (m : ℤ) r z r' z' := by
  rw [algoAllGm_def]
  dsimp only
  by_cases hle5 : M ≤ 5
  · simp only [hle5, hm, ↓reduceIte]
    exact contourEvalGm_eq_modalGreen hr hr' hsep hB 5 m
  · simp only [hle5, ↓reduceIte]
    split_ifs with hm0 hm1 hm_int hm_sub hm_top
    · rw [hm0]; exact contourEvalGm_eq_modalGreen hr hr' hsep hB 5 0
    · rw [hm1]; exact contourEvalGm_eq_modalGreen hr hr' hsep hB 5 1
    · have hunit := hM.resolve_left hle5
      have hab := ab_lt_of_offAxis hr hr' hsep
      rw [contourEvalGm_eq_modalGreenAB hr hr' hsep hB 5 0,
        contourEvalGm_eq_modalGreenAB hr hr' hsep hB 5 1,
        contourEvalGm_eq_modalGreenAB hr hr' hsep hB M (M - 1),
        contourEvalGm_eq_modalGreenAB hr hr' hsep hB M M,
        inv_mulVec_pentaRHS_modalGreenAB hab hunit]
      dsimp only
      rw [show m - 2 + 2 = m by omega, ← Int.natAbs_natCast m]
      exact (modalGreen_eq_modalGreenAB_of_abs_lt k (m : ℤ) hab).symm
    · rw [hm_sub]; exact contourEvalGm_eq_modalGreen hr hr' hsep hB M (M - 1)
    · rw [hm_top]; exact contourEvalGm_eq_modalGreen hr hr' hsep hB M M
    · omega

/-- Banded Givens QR realization of the interior linear solve in `algoAllGm`: whenever
`pentaMatrix` is invertible, it factors as `Q * R` with unitary `Q` and upper-triangular
`(0, 4)`-banded `R` such that back-substitution `R⁻¹ *ᵥ (Qᴴ *ᵥ pentaRHS ...)` recovers the exact
interior Fourier modes `(fun i ↦ modalGreen k (i.val + 2) r z r' z')`. -/
theorem exists_givens_qr_algoAllGm (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (hB : 1 < B) {M : ℕ}
    (hunit : IsUnit (pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M)) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin (M - 3)) ℂ,
      ∃ R : Matrix (Fin (M - 3)) (Fin (M - 3)) ℂ,
        R.IsUpperTriangular ∧ R.IsBanded 0 4 ∧ IsUnit R ∧
        pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M = Q * R ∧
        R⁻¹ *ᵥ (Qᴴ *ᵥ pentaRHS k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M
          (contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
            (dimlessKappa k r z r' z') (contourRho B 5) 0)
          (contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
            (dimlessKappa k r z r' z') (contourRho B 5) 1)
          (contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
            (dimlessKappa k r z r' z') (contourRho B M) (M - 1))
          (contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
            (dimlessKappa k r z r' z') (contourRho B M) M)) =
          fun i : Fin (M - 3) ↦ modalGreen k ((i.val + 2 : ℕ) : ℤ) r z r' z' := by
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  obtain ⟨Q, hQ, R, htri, hband, hfac⟩ := exists_givens_qr_pentaMatrix k a b M
  have hQQ : Qᴴ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQQ' : Q * Qᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  have hQ_adj_unit : IsUnit Qᴴ := ⟨⟨Qᴴ, Q, hQQ, hQQ'⟩, rfl⟩
  have hR_eq : R = Qᴴ * pentaMatrix k a b M := by
    rw [hfac, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  have hR_unit : IsUnit R := hR_eq ▸ hQ_adj_unit.mul hunit
  have hab := ab_lt_of_offAxis hr hr' hsep
  refine ⟨Q, hQ, R, htri, hband, hR_unit, hfac, ?_⟩
  rw [contourEvalGm_eq_modalGreenAB hr hr' hsep hB 5 0,
    contourEvalGm_eq_modalGreenAB hr hr' hsep hB 5 1,
    contourEvalGm_eq_modalGreenAB hr hr' hsep hB M (M - 1),
    contourEvalGm_eq_modalGreenAB hr hr' hsep hB M M,
    ← pentaMatrix_mulVec_modalGreenAB k hab M, hfac, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ Qᴴ Q, hQQ, Matrix.one_mulVec,
    Matrix.mulVec_mulVec _ R⁻¹ R,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit), Matrix.one_mulVec]
  ext i
  rw [← Int.natAbs_natCast (i.val + 2)]
  exact (modalGreen_eq_modalGreenAB_of_abs_lt k ((i.val + 2 : ℕ) : ℤ) hab).symm

/-- Unconditional exactness of `algoAllGm` in the strictly diagonally dominant low-frequency
regime $k^2 (2rr')^2 / (r^2 + r'^2 + (z - z')^2) < 12(1 - \alpha)$. -/
theorem algoAllGm_eq_modalGreen_of_lowFreq (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (hB : 1 < B)
    (hlow : k ^ 2 * (2 * r * r') ^ 2 / (r ^ 2 + r' ^ 2 + (z - z') ^ 2) <
      12 * (1 - singularityParam r z r' z'))
    (M : ℕ) {m : ℕ} (hm : m ≤ M) :
    algoAllGm k r z r' z' B M m = modalGreen k (m : ℤ) r z r' z' := by
  obtain ⟨ha, hk⟩ := lowFreq_mul_lt hr hr' hsep hlow
  exact algoAllGm_eq_modalGreen k hr hr' hsep hB
    (Or.inr (isUnit_pentaMatrix_of_lowFreq ha (ab_lt_of_offAxis hr hr' hsep) hk M)) hm

/-- Concrete off-axis 3D non-vacuity check for `algoAllGm` in the $M > 5$ pentadiagonal regime
$(r, z, r', z', k, B, M) = (2, 3, 3, 2, 1/10, 100, 10)$. -/
theorem algoAllGm_witness_exact :
    5 < (10 : ℕ) ∧ ∀ m ≤ (10 : ℕ),
      algoAllGm (1 / 10) 2 3 3 2 100 10 m = modalGreen (1 / 10) (m : ℤ) 2 3 3 2 := by
  refine ⟨by decide, fun m hm ↦ ?_⟩
  have hα : singularityParam 2 3 3 2 = 6 / 7 := by
    rw [singularityParam_def, refRadius_sq]; norm_num
  exact algoAllGm_eq_modalGreen_of_lowFreq (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hα]; norm_num) 10 hm

/-! ### Non-decay value-and-derivatives evaluator and pentadiagonal derivative solve -/

/-- Zero cylindrical derivative jet with all 15 value and partial-derivative components equal to
`0`. -/
noncomputable def zeroCylindricalJet : CylindricalDerivJet :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Explicit formula for `zeroCylindricalJet`. -/
theorem zeroCylindricalJet_def :
    zeroCylindricalJet = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by rfl

@[simp, grind =] theorem zeroCylindricalJet_val : zeroCylindricalJet.val = 0 := by rfl
@[simp, grind =] theorem zeroCylindricalJet_dz : zeroCylindricalJet.dz = 0 := by rfl

/-- Non-decay evaluator computing `modalGreen` together with all 14 first- and second-order
cylindrical partial derivatives for $0 \le m \le M$ via contour deformation ($M \le 5$) or
`algoAllGm` paired with upward two-term and combined recurrences ($M > 5$). -/
noncomputable def algoAllGmDeriv (k r z r' z' B : ℝ) (M m : ℕ) : CylindricalDerivJet :=
  if m ≤ M then
    let R₀ := refRadius r z r' z'
    let α := singularityParam r z r' z'
    let κ := dimlessKappa k r z r' z'
    let b := 2 * r * r'
    let G := algoAllGm k r z r' z' B M
    let da : ℕ → ℂ :=
      if M ≤ 5 then
        fun n ↦ if n ≤ M + 1 then contourEvalDa R₀ α κ (contourRho B 5) n else 0
      else
        upwardTwoTerm b G
          (contourEvalDa R₀ α κ (contourRho B 5) 0)
          (contourEvalDa R₀ α κ (contourRho B 5) 1)
    let daAddDb : ℕ → ℂ :=
      if M ≤ 5 then
        fun n ↦ if n ≤ M + 1 then contourEvalDaAddDb R₀ α κ (contourRho B 5) n else 0
      else
        upwardCombined b G
          (contourEvalDaAddDb R₀ α κ (contourRho B 5) 0)
          (contourEvalDaAddDb R₀ α κ (contourRho B 5) 1)
    let d2a : ℕ → ℂ :=
      if M ≤ 5 then
        fun n ↦ if n ≤ M + 1 then contourEvalD2a R₀ α κ (contourRho B 5) n else 0
      else
        upwardTwoTerm b da
          (contourEvalD2a R₀ α κ (contourRho B 5) 0)
          (contourEvalD2a R₀ α κ (contourRho B 5) 1)
    let d2aAddDab : ℕ → ℂ :=
      if M ≤ 5 then
        fun n ↦ if n ≤ M + 1 then contourEvalD2aAddDab R₀ α κ (contourRho B 5) n else 0
      else
        upwardCombined b da
          (contourEvalD2aAddDab R₀ α κ (contourRho B 5) 0)
          (contourEvalD2aAddDab R₀ α κ (contourRho B 5) 1)
    assembleCylindricalJet r z r' z' (G m) (da m) (recoverLocal da m) (daAddDb m)
      (d2a m) (recoverLocal d2a m) (d2aAddDab m) (recoverLocal d2aAddDab m)
  else
    zeroCylindricalJet

/-- Explicit formula for `algoAllGmDeriv`. -/
theorem algoAllGmDeriv_def (k r z r' z' B : ℝ) (M m : ℕ) :
    algoAllGmDeriv k r z r' z' B M m =
      if m ≤ M then
        let R₀ := refRadius r z r' z'
        let α := singularityParam r z r' z'
        let κ := dimlessKappa k r z r' z'
        let b := 2 * r * r'
        let G := algoAllGm k r z r' z' B M
        let da : ℕ → ℂ :=
          if M ≤ 5 then
            fun n ↦ if n ≤ M + 1 then contourEvalDa R₀ α κ (contourRho B 5) n else 0
          else
            upwardTwoTerm b G
              (contourEvalDa R₀ α κ (contourRho B 5) 0)
              (contourEvalDa R₀ α κ (contourRho B 5) 1)
        let daAddDb : ℕ → ℂ :=
          if M ≤ 5 then
            fun n ↦ if n ≤ M + 1 then contourEvalDaAddDb R₀ α κ (contourRho B 5) n else 0
          else
            upwardCombined b G
              (contourEvalDaAddDb R₀ α κ (contourRho B 5) 0)
              (contourEvalDaAddDb R₀ α κ (contourRho B 5) 1)
        let d2a : ℕ → ℂ :=
          if M ≤ 5 then
            fun n ↦ if n ≤ M + 1 then contourEvalD2a R₀ α κ (contourRho B 5) n else 0
          else
            upwardTwoTerm b da
              (contourEvalD2a R₀ α κ (contourRho B 5) 0)
              (contourEvalD2a R₀ α κ (contourRho B 5) 1)
        let d2aAddDab : ℕ → ℂ :=
          if M ≤ 5 then
            fun n ↦ if n ≤ M + 1 then contourEvalD2aAddDab R₀ α κ (contourRho B 5) n else 0
          else
            upwardCombined b da
              (contourEvalD2aAddDab R₀ α κ (contourRho B 5) 0)
              (contourEvalD2aAddDab R₀ α κ (contourRho B 5) 1)
        assembleCylindricalJet r z r' z' (G m) (da m) (recoverLocal da m) (daAddDb m)
          (d2a m) (recoverLocal d2a m) (d2aAddDab m) (recoverLocal d2aAddDab m)
      else
        zeroCylindricalJet := by rfl

/-- Outside $0 \le m \le M$, `algoAllGmDeriv` returns `zeroCylindricalJet`. -/
@[simp, grind =]
theorem algoAllGmDeriv_of_gt (k r z r' z' B : ℝ) {M m : ℕ} (hm : M < m) :
    algoAllGmDeriv k r z r' z' B M m = zeroCylindricalJet := by
  rw [algoAllGmDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- The `val` field of `algoAllGmDeriv` agrees with `algoAllGm` for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem algoAllGmDeriv_val (k r z r' z' B : ℝ) (M m : ℕ) :
    (algoAllGmDeriv k r z r' z' B M m).val = algoAllGm k r z r' z' B M m := by
  rw [algoAllGmDeriv_def]
  by_cases hm : m ≤ M
  · simp [hm]
  · simp [hm, algoAllGm_of_gt k r z r' z' B (by omega : M < m)]

/-- Main exactness theorem for `algoAllGmDeriv`: for off-axis separated cylindrical points and
$B > 1$, whenever $M \le 5$ or `pentaMatrix` is invertible, `algoAllGmDeriv` equals
`exactCylindricalJet` (exact value and all 14 first- and second-order cylindrical partial
derivatives) at every mode $0 \le m \le M$. -/
theorem algoAllGmDeriv_eq_exactCylindricalJet (k : ℝ) {r z r' z' B : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (hB : 1 < B) {M : ℕ}
    (hM : M ≤ 5 ∨ IsUnit (pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M))
    {m : ℕ} (hm : m ≤ M) :
    algoAllGmDeriv k r z r' z' B M m = exactCylindricalJet k (m : ℤ) r z r' z' := by
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  have hab : |b| < a := ab_lt_of_offAxis hr hr' hsep
  have hb : b ≠ 0 := (by positivity : 0 < 2 * r * r').ne'
  have hG : ∀ n ≤ M, algoAllGm k r z r' z' B M n = modalGreenAB k n a b := fun n hn ↦
    (algoAllGm_eq_modalGreen k hr hr' hsep hB hM hn).trans
      (modalGreen_eq_modalGreenAB_of_abs_lt k (n : ℤ) hab)
  rw [algoAllGmDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  dsimp only
  by_cases hM5 : M ≤ 5
  · simp only [hM5, ↓reduceIte]
    have hda : ∀ n ≤ M + 1, (if n ≤ M + 1 then contourEvalDa (refRadius r z r' z')
        (singularityParam r z r' z') (dimlessKappa k r z r' z') (contourRho B 5) n else 0) =
        modalGreenABDa k n a b := fun n hn ↦ by
      simp only [hn, ↓reduceIte]
      exact (modalGreenABDa_cyl_eq_contourEvalDa k n hr hr' hsep (one_lt_contourRho hB 5)).symm
    have hd2a : ∀ n ≤ M + 1, (if n ≤ M + 1 then contourEvalD2a (refRadius r z r' z')
        (singularityParam r z r' z') (dimlessKappa k r z r' z') (contourRho B 5) n else 0) =
        modalGreenABD2a k n a b := fun n hn ↦ by
      simp only [hn, ↓reduceIte]
      exact (modalGreenABD2a_cyl_eq_contourEvalD2a k n hr hr' hsep (one_lt_contourRho hB 5)).symm
    have hs2 : ∀ n ≤ M + 1, (if n ≤ M + 1 then contourEvalD2aAddDab (refRadius r z r' z')
        (singularityParam r z r' z') (dimlessKappa k r z r' z') (contourRho B 5) n else 0) =
        modalGreenABD2aAddDab k n a b := fun n hn ↦ by
      simp only [hn, ↓reduceIte]
      exact (modalGreenABD2aAddDab_cyl_eq_contourEvalD2aAddDab k n hr hr' hsep
        (one_lt_contourRho hB 5)).symm
    rw [algoAllGm_eq_modalGreen k hr hr' hsep hB hM hm,
      hda m (by omega),
      recoverLocal_congr m (fun n hn ↦ hda n (by omega)), recoverLocal_da_eq_db k hab m,
      show (if m ≤ M + 1 then contourEvalDaAddDb (refRadius r z r' z')
          (singularityParam r z r' z') (dimlessKappa k r z r' z') (contourRho B 5) m else 0) =
        modalGreenABDaAddDb k m a b by
        simp only [show m ≤ M + 1 by omega, ↓reduceIte]
        exact (modalGreenABDaAddDb_cyl_eq_contourEvalDaAddDb k m hr hr' hsep
          (one_lt_contourRho hB 5)).symm,
      hd2a m (by omega),
      recoverLocal_congr m (fun n hn ↦ hd2a n (by omega)), recoverLocal_d2a_eq_dab k hab m,
      hs2 m (by omega),
      recoverLocal_congr m (fun n hn ↦ hs2 n (by omega)),
      recoverLocal_d2aAddDab_eq_dabAddD2b k hab m]
    simpa [a, b] using assembleCylindricalJet_eq_exactCylindricalJet k (m : ℤ) hab
  · simp only [hM5, ↓reduceIte]
    let daSeq := upwardTwoTerm b (algoAllGm k r z r' z' B M)
      (contourEvalDa (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 0)
      (contourEvalDa (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 1)
    have hda : ∀ n ≤ M + 1, daSeq n = modalGreenABDa k n a b := fun n hn ↦ by
      dsimp only [daSeq]
      rw [(modalGreenABDa_cyl_eq_contourEvalDa k 0 hr hr' hsep (one_lt_contourRho hB 5)).symm,
        (modalGreenABDa_cyl_eq_contourEvalDa k 1 hr hr' hsep (one_lt_contourRho hB 5)).symm,
        upwardTwoTerm_congr b _ _ n (fun j _ hj ↦ hG j (by omega)),
        upwardTwoTerm_modalGreenAB_eq_da k hab hb n]
    let d2aSeq := upwardTwoTerm b daSeq
      (contourEvalD2a (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 0)
      (contourEvalD2a (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 1)
    have hd2a : ∀ n ≤ M + 1, d2aSeq n = modalGreenABD2a k n a b := fun n hn ↦ by
      dsimp only [d2aSeq]
      rw [(modalGreenABD2a_cyl_eq_contourEvalD2a k 0 hr hr' hsep (one_lt_contourRho hB 5)).symm,
        (modalGreenABD2a_cyl_eq_contourEvalD2a k 1 hr hr' hsep (one_lt_contourRho hB 5)).symm,
        upwardTwoTerm_congr b _ _ n (fun j _ hj ↦ hda j (by omega)),
        upwardTwoTerm_modalGreenABDa_eq_d2a k hab hb n]
    let s2Seq := upwardCombined b daSeq
      (contourEvalD2aAddDab (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 0)
      (contourEvalD2aAddDab (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 1)
    have hs2 : ∀ n ≤ M + 1, s2Seq n = modalGreenABD2aAddDab k n a b := fun n hn ↦ by
      dsimp only [s2Seq]
      rw [(modalGreenABD2aAddDab_cyl_eq_contourEvalD2aAddDab k 0 hr hr' hsep
          (one_lt_contourRho hB 5)).symm,
        (modalGreenABD2aAddDab_cyl_eq_contourEvalD2aAddDab k 1 hr hr' hsep
          (one_lt_contourRho hB 5)).symm,
        upwardCombined_congr b _ _ n (fun j hj ↦ hda j (by omega)),
        upwardCombined_modalGreenABDa_eq_d2aAddDab k hab hb n]
    have hs1_m : upwardCombined b (algoAllGm k r z r' z' B M)
        (contourEvalDaAddDb (refRadius r z r' z') (singularityParam r z r' z')
          (dimlessKappa k r z r' z') (contourRho B 5) 0)
        (contourEvalDaAddDb (refRadius r z r' z') (singularityParam r z r' z')
          (dimlessKappa k r z r' z') (contourRho B 5) 1) m =
        modalGreenABDaAddDb k m a b := by
      rw [(modalGreenABDaAddDb_cyl_eq_contourEvalDaAddDb k 0 hr hr' hsep
          (one_lt_contourRho hB 5)).symm,
        (modalGreenABDaAddDb_cyl_eq_contourEvalDaAddDb k 1 hr hr' hsep
          (one_lt_contourRho hB 5)).symm,
        upwardCombined_congr b _ _ m (fun j hj ↦ hG j (by omega)),
        upwardCombined_modalGreenAB_eq_daAddDb k hab hb m]
    change assembleCylindricalJet r z r' z' (algoAllGm k r z r' z' B M m)
        (daSeq m) (recoverLocal daSeq m) _ (d2aSeq m) (recoverLocal d2aSeq m)
        (s2Seq m) (recoverLocal s2Seq m) = _
    rw [algoAllGm_eq_modalGreen k hr hr' hsep hB hM hm,
      hda m (by omega),
      recoverLocal_congr m (fun n hn ↦ hda n (by omega)), recoverLocal_da_eq_db k hab m,
      hs1_m, hd2a m (by omega),
      recoverLocal_congr m (fun n hn ↦ hd2a n (by omega)), recoverLocal_d2a_eq_dab k hab m,
      hs2 m (by omega),
      recoverLocal_congr m (fun n hn ↦ hs2 n (by omega)),
      recoverLocal_d2aAddDab_eq_dabAddD2b k hab m]
    simpa [a, b] using assembleCylindricalJet_eq_exactCylindricalJet k (m : ℤ) hab

/-- Forced-pentadiagonal evaluator for $\partial G_{k,m} / \partial a$ on $0 \le m \le M + 1$,
replacing upward propagation of $\partial G_{k,m} / \partial a$ when $M > 5$ by contour boundary
values at $\{0, 1, M - 1, M\}$, the forced pentadiagonal solve with right-hand side
$-G_{k,m} / a$ on $2 \le m \le M - 2$, and one upward recurrence step at $m = M + 1$. -/
noncomputable def algoPentaDa (k r z r' z' B : ℝ) (M m : ℕ) : ℂ :=
  let R₀ := refRadius r z r' z'
  let α := singularityParam r z r' z'
  let κ := dimlessKappa k r z r' z'
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  if M ≤ 5 then
    if m ≤ M + 1 then contourEvalDa R₀ α κ (contourRho B 5) m else 0
  else if m = 0 then
    contourEvalDa R₀ α κ (contourRho B 5) 0
  else if m = 1 then
    contourEvalDa R₀ α κ (contourRho B 5) 1
  else if hm : 2 ≤ m ∧ m + 2 ≤ M then
    ((pentaMatrix k a b M)⁻¹ *ᵥ
      pentaRHSForced k a b M
        (contourEvalDa R₀ α κ (contourRho B 5) 0)
        (contourEvalDa R₀ α κ (contourRho B 5) 1)
        (contourEvalDa R₀ α κ (contourRho B M) (M - 1))
        (contourEvalDa R₀ α κ (contourRho B M) M)
        (fun n ↦ -algoAllGm k r z r' z' B M n / (a : ℂ)))
      ⟨m - 2, by omega⟩
  else if m = M - 1 then
    contourEvalDa R₀ α κ (contourRho B M) (M - 1)
  else if m = M then
    contourEvalDa R₀ α κ (contourRho B M) M
  else if m = M + 1 then
    contourEvalDa R₀ α κ (contourRho B M) (M - 1) +
      ((2 * (M : ℝ) / b : ℝ) : ℂ) * algoAllGm k r z r' z' B M M
  else 0

/-- Explicit formula for `algoPentaDa`. -/
theorem algoPentaDa_def (k r z r' z' B : ℝ) (M m : ℕ) :
    algoPentaDa k r z r' z' B M m =
      let R₀ := refRadius r z r' z'
      let α := singularityParam r z r' z'
      let κ := dimlessKappa k r z r' z'
      let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
      let b := 2 * r * r'
      if M ≤ 5 then
        if m ≤ M + 1 then contourEvalDa R₀ α κ (contourRho B 5) m else 0
      else if m = 0 then
        contourEvalDa R₀ α κ (contourRho B 5) 0
      else if m = 1 then
        contourEvalDa R₀ α κ (contourRho B 5) 1
      else if hm : 2 ≤ m ∧ m + 2 ≤ M then
        ((pentaMatrix k a b M)⁻¹ *ᵥ
          pentaRHSForced k a b M
            (contourEvalDa R₀ α κ (contourRho B 5) 0)
            (contourEvalDa R₀ α κ (contourRho B 5) 1)
            (contourEvalDa R₀ α κ (contourRho B M) (M - 1))
            (contourEvalDa R₀ α κ (contourRho B M) M)
            (fun n ↦ -algoAllGm k r z r' z' B M n / (a : ℂ)))
          ⟨m - 2, by omega⟩
      else if m = M - 1 then
        contourEvalDa R₀ α κ (contourRho B M) (M - 1)
      else if m = M then
        contourEvalDa R₀ α κ (contourRho B M) M
      else if m = M + 1 then
        contourEvalDa R₀ α κ (contourRho B M) (M - 1) +
          ((2 * (M : ℝ) / b : ℝ) : ℂ) * algoAllGm k r z r' z' B M M
      else 0 := by rfl

/-- Outside $0 \le m \le M + 1$, `algoPentaDa` vanishes. -/
@[simp, grind =]
theorem algoPentaDa_of_gt (k r z r' z' B : ℝ) {M m : ℕ} (hm : M + 1 < m) :
    algoPentaDa k r z r' z' B M m = 0 := by
  rw [algoPentaDa_def]; dsimp only
  split_ifs <;> first | rfl | omega

/-- Exactness of `algoPentaDa`: whenever $M \le 5$ or `pentaMatrix` is invertible, `algoPentaDa`
recovers `modalGreenABDa` for every mode $0 \le m \le M + 1$. -/
theorem algoPentaDa_eq_modalGreenABDa (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (hB : 1 < B) {M : ℕ}
    (hM : M ≤ 5 ∨ IsUnit (pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M))
    {m : ℕ} (hm : m ≤ M + 1) :
    algoPentaDa k r z r' z' B M m =
      modalGreenABDa k m (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') := by
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  have hab : |b| < a := ab_lt_of_offAxis hr hr' hsep
  have hb : b ≠ 0 := (by positivity : 0 < 2 * r * r').ne'
  rw [algoPentaDa_def]; dsimp only
  by_cases hle5 : M ≤ 5
  · simp only [hle5, hm, ↓reduceIte]
    exact (modalGreenABDa_cyl_eq_contourEvalDa k m hr hr' hsep (one_lt_contourRho hB 5)).symm
  · simp only [hle5, ↓reduceIte]
    split_ifs with hm0 hm1 hm_int hm_sub hm_top hm_succ
    · rw [hm0]
      exact (modalGreenABDa_cyl_eq_contourEvalDa k 0 hr hr' hsep (one_lt_contourRho hB 5)).symm
    · rw [hm1]
      exact (modalGreenABDa_cyl_eq_contourEvalDa k 1 hr hr' hsep (one_lt_contourRho hB 5)).symm
    · have hunit := hM.resolve_left hle5
      have hrhs : pentaRHSForced k a b M
          (contourEvalDa (refRadius r z r' z') (singularityParam r z r' z')
            (dimlessKappa k r z r' z') (contourRho B 5) 0)
          (contourEvalDa (refRadius r z r' z') (singularityParam r z r' z')
            (dimlessKappa k r z r' z') (contourRho B 5) 1)
          (contourEvalDa (refRadius r z r' z') (singularityParam r z r' z')
            (dimlessKappa k r z r' z') (contourRho B M) (M - 1))
          (contourEvalDa (refRadius r z r' z') (singularityParam r z r' z')
            (dimlessKappa k r z r' z') (contourRho B M) M)
          (fun n ↦ -algoAllGm k r z r' z' B M n / (a : ℂ)) =
        pentaRHSForced k a b M (modalGreenABDa k 0 a b) (modalGreenABDa k 1 a b)
          (modalGreenABDa k (M - 1) a b) (modalGreenABDa k M a b)
          (fun n ↦ -modalGreenAB k n a b / (a : ℂ)) := by
        ext j
        rw [pentaRHSForced_apply, pentaRHSForced_apply,
          (modalGreenABDa_cyl_eq_contourEvalDa k 0 hr hr' hsep (one_lt_contourRho hB 5)).symm,
          (modalGreenABDa_cyl_eq_contourEvalDa k 1 hr hr' hsep (one_lt_contourRho hB 5)).symm,
          (modalGreenABDa_cyl_eq_contourEvalDa k (M - 1) hr hr' hsep
            (one_lt_contourRho hB M)).symm,
          (modalGreenABDa_cyl_eq_contourEvalDa k M hr hr' hsep (one_lt_contourRho hB M)).symm,
          algoAllGm_eq_modalGreen k hr hr' hsep hB hM (by omega : j.val + 2 ≤ M),
          modalGreen_eq_modalGreenAB_of_abs_lt k ((j.val + 2 : ℕ) : ℤ) hab, Int.natAbs_natCast]
      change ((pentaMatrix k a b M)⁻¹ *ᵥ _) ⟨m - 2, _⟩ = modalGreenABDa k m a b
      rw [hrhs, inv_mulVec_pentaRHSForced_modalGreenABDa hab hunit]
      dsimp only
      rw [show m - 2 + 2 = m by omega]
    · rw [hm_sub]
      exact (modalGreenABDa_cyl_eq_contourEvalDa k (M - 1) hr hr' hsep
        (one_lt_contourRho hB M)).symm
    · rw [hm_top]
      exact (modalGreenABDa_cyl_eq_contourEvalDa k M hr hr' hsep (one_lt_contourRho hB M)).symm
    · rw [hm_succ, (modalGreenABDa_cyl_eq_contourEvalDa k (M - 1) hr hr' hsep
          (one_lt_contourRho hB M)).symm,
        algoAllGm_eq_modalGreen k hr hr' hsep hB hM le_rfl,
        modalGreen_eq_modalGreenAB_of_abs_lt k (M : ℤ) hab, Int.natAbs_natCast]
      have hrec := modalGreenABDa_add_one_sub_sub_one k (by omega : 1 ≤ M) hab hb
      change modalGreenABDa k (M - 1) a b +
          ((2 * (M : ℝ) / b : ℝ) : ℂ) * modalGreenAB k M a b =
        modalGreenABDa k (M + 1) a b
      linear_combination -hrec
    · omega

/-! ### Decay-regime Miller all-mode evaluator and convergence -/

/-- Decay-regime Miller evaluator with truncation index $M'$: evaluates $G_0, G_1$ on the $m = 5$
contour, solves the $(M' - 3) \times (M' - 3)$ pentadiagonal system with zero top boundary seeds
$G_{M'-1} = G_{M'} = 0$ for $2 \le m \le M' - 2$, and sets $G_m = 0$ for $m \ge M' - 1$. -/
noncomputable def algoDecayGm (k r z r' z' B : ℝ) (M' m : ℕ) : ℂ :=
  let g0 := contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
    (dimlessKappa k r z r' z') (contourRho B 5) 0
  let g1 := contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
    (dimlessKappa k r z r' z') (contourRho B 5) 1
  if m = 0 then g0
  else if m = 1 then g1
  else if hm : 2 ≤ m ∧ m + 2 ≤ M' then
    ((pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M')⁻¹ *ᵥ
      pentaRHS k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M' g0 g1 0 0)
      ⟨m - 2, by omega⟩
  else 0

/-- Explicit formula for `algoDecayGm`. -/
theorem algoDecayGm_def (k r z r' z' B : ℝ) (M' m : ℕ) :
    algoDecayGm k r z r' z' B M' m =
      let g0 := contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 0
      let g1 := contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 1
      if m = 0 then g0
      else if m = 1 then g1
      else if hm : 2 ≤ m ∧ m + 2 ≤ M' then
        ((pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M')⁻¹ *ᵥ
          pentaRHS k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M' g0 g1 0 0)
          ⟨m - 2, by omega⟩
      else 0 := by rfl

@[simp, grind =]
theorem algoDecayGm_zero (k r z r' z' B : ℝ) (M' : ℕ) :
    algoDecayGm k r z r' z' B M' 0 =
      contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 0 := by
  rw [algoDecayGm_def]; simp only [↓reduceIte]

@[simp, grind =]
theorem algoDecayGm_one (k r z r' z' B : ℝ) (M' : ℕ) :
    algoDecayGm k r z r' z' B M' 1 =
      contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') (contourRho B 5) 1 := by
  rw [algoDecayGm_def]; simp only [one_ne_zero, ↓reduceIte]

/-- For $M' \ge 3$ and $m \ge M' - 1$, `algoDecayGm` vanishes. -/
theorem algoDecayGm_of_sub_one_le (k r z r' z' B : ℝ) {M' m : ℕ} (hM' : 3 ≤ M')
    (hm : M' - 1 ≤ m) :
    algoDecayGm k r z r' z' B M' m = 0 := by
  rw [algoDecayGm_def]; dsimp only
  split_ifs <;> first | rfl | omega

/-- Exactness of `algoDecayGm` at the two low contour seed modes $m = 0$ and $m = 1$. -/
theorem algoDecayGm_zero_one (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (hB : 1 < B) (M' : ℕ) :
    algoDecayGm k r z r' z' B M' 0 = modalGreen k 0 r z r' z' ∧
      algoDecayGm k r z r' z' B M' 1 = modalGreen k 1 r z r' z' :=
  ⟨by simpa using contourEvalGm_eq_modalGreen hr hr' hsep hB 5 0,
    by simpa using contourEvalGm_eq_modalGreen hr hr' hsep hB 5 1⟩

private lemma pentaRHS_zero_top_sub (k a b : ℝ) (M' : ℕ) (g0 g1 gMm1 gM : ℂ) :
    pentaRHS k a b M' g0 g1 0 0 - pentaRHS k a b M' g0 g1 gMm1 gM =
      -pentaRHS k a b M' 0 0 gMm1 gM := by
  ext j
  simp only [Pi.sub_apply, Pi.neg_apply, pentaRHS_def, pentaRHSForced_apply, Pi.zero_apply,
    mul_zero, add_zero, ite_self]
  ring

/-- Exact Miller interior perturbation identity: whenever `pentaMatrix` is invertible, the
interior error of `algoDecayGm` at mode `i.val + 2` equals the negative inverse pentadiagonal
response to the truncated top modes $(G_{M'-1}, G_{M'})$ alone. -/
theorem algoDecayGm_sub_modalGreen_interior (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (hB : 1 < B) {M' : ℕ}
    (hunit : IsUnit (pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M'))
    (i : Fin (M' - 3)) :
    algoDecayGm k r z r' z' B M' (i.val + 2) -
        modalGreen k ((i.val + 2 : ℕ) : ℤ) r z r' z' =
      -((pentaMatrix k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M')⁻¹ *ᵥ
        pentaRHS k (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') M' 0 0
          (modalGreen k ((M' : ℤ) - 1) r z r' z')
          (modalGreen k (M' : ℤ) r z r' z')) i := by
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  have hab := ab_lt_of_offAxis hr hr' hsep
  have hi_lt : i.val < M' - 3 := i.isLt
  have hdecay : algoDecayGm k r z r' z' B M' (i.val + 2) =
      ((pentaMatrix k a b M')⁻¹ *ᵥ pentaRHS k a b M'
        (modalGreenAB k 0 a b) (modalGreenAB k 1 a b) 0 0) i := by
    rw [algoDecayGm_def]; dsimp only
    simp only [show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega,
      show 2 ≤ i.val + 2 by omega, show i.val + 2 + 2 ≤ M' by omega, and_self, ↓reduceIte,
      ↓reduceDIte]
    rw [contourEvalGm_eq_modalGreenAB hr hr' hsep hB 5 0,
      contourEvalGm_eq_modalGreenAB hr hr' hsep hB 5 1]
    rfl
  have hexact : modalGreen k ((i.val + 2 : ℕ) : ℤ) r z r' z' =
      ((pentaMatrix k a b M')⁻¹ *ᵥ pentaRHS k a b M'
        (modalGreenAB k 0 a b) (modalGreenAB k 1 a b)
        (modalGreenAB k (M' - 1) a b) (modalGreenAB k M' a b)) i := by
    rw [modalGreen_eq_modalGreenAB_of_abs_lt k ((i.val + 2 : ℕ) : ℤ) hab, Int.natAbs_natCast]
    exact (congr_fun (inv_mulVec_pentaRHS_modalGreenAB hab hunit) i).symm
  have hMm1 : modalGreen k ((M' : ℤ) - 1) r z r' z' = modalGreenAB k (M' - 1) a b := by
    rw [modalGreen_eq_modalGreenAB_of_abs_lt k ((M' : ℤ) - 1) hab,
      show ((M' : ℤ) - 1).natAbs = M' - 1 by omega]
  have hM' : modalGreen k (M' : ℤ) r z r' z' = modalGreenAB k M' a b := by
    rw [modalGreen_eq_modalGreenAB_of_abs_lt k (M' : ℤ) hab, Int.natAbs_natCast]
  rw [hdecay, hexact, hMm1, hM']
  change ((pentaMatrix k a b M')⁻¹ *ᵥ _ - (pentaMatrix k a b M')⁻¹ *ᵥ _) i = _
  rw [← Matrix.mulVec_sub, pentaRHS_zero_top_sub, Matrix.mulVec_neg, Pi.neg_apply]

private lemma norm_pentaRHS_zero_low_le {k a b : ℝ} (ha : 0 < a)
    (hk : k ^ 2 * b ^ 2 < 12 * a * (1 - |b| / a)) (M' : ℕ) (gMm1 gM : ℂ) (j : Fin (M' - 3)) :
    ‖pentaRHS k a b M' 0 0 gMm1 gM j‖ ≤ max ‖gMm1‖ ‖gM‖ := by
  let n := j.val + 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hpos1 : ‖recurCoeffPosOne a b n‖ ≤ |b| / a := by
    rw [recurCoeffPosOne_def, norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
      abs_of_pos ha, abs_of_pos (by positivity : 0 < (2 * (n : ℝ) + 1) / (4 * (n : ℝ)))]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity : 0 < 4 * (n : ℝ))).mpr (by linarith))
  have hpos2 : ‖recurCoeffPosTwo k a b n‖ ≤ k ^ 2 * b ^ 2 / (12 * a) := by
    have hn_sq : (6 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
    rw [recurCoeffPosTwo_def, norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ k ^ 2 * b ^ 2),
      abs_of_pos (by positivity : 0 < 16 * a * (n : ℝ) * ((n : ℝ) + 1))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hsum_le : ‖recurCoeffPosOne a b n‖ + ‖recurCoeffPosTwo k a b n‖ ≤ 1 := by
    have hk_div : k ^ 2 * b ^ 2 / (12 * a) < 1 - |b| / a :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [pentaRHS_def, pentaRHSForced_apply]
  simp only [Pi.zero_apply, mul_zero, add_zero, ite_self, sub_zero]
  by_cases h5 : j.val + 5 = M'
  · simp only [h5, show j.val + 4 ≠ M' by omega, ↓reduceIte, sub_zero, zero_sub, norm_neg,
      norm_mul]
    calc ‖recurCoeffPosTwo k a b n‖ * ‖gMm1‖
        ≤ 1 * max ‖gMm1‖ ‖gM‖ := mul_le_mul
          ((le_add_of_nonneg_left (norm_nonneg _)).trans hsum_le) (le_max_left _ _)
          (norm_nonneg _) zero_le_one
      _ = max ‖gMm1‖ ‖gM‖ := one_mul _
  · by_cases h4 : j.val + 4 = M'
    · simp only [h5, h4, ↓reduceIte, neg_zero, zero_sub, norm_neg]
      change ‖recurCoeffPosOne a b n * gMm1 + recurCoeffPosTwo k a b n * gM‖ ≤ _
      calc ‖recurCoeffPosOne a b n * gMm1 + recurCoeffPosTwo k a b n * gM‖
          ≤ ‖recurCoeffPosOne a b n‖ * ‖gMm1‖ + ‖recurCoeffPosTwo k a b n‖ * ‖gM‖ :=
            (norm_add_le _ _).trans_eq (by simp only [norm_mul])
        _ ≤ (‖recurCoeffPosOne a b n‖ + ‖recurCoeffPosTwo k a b n‖) * max ‖gMm1‖ ‖gM‖ := by
            have := mul_le_mul_of_nonneg_left (le_max_left ‖gMm1‖ ‖gM‖)
              (norm_nonneg (recurCoeffPosOne a b n))
            have := mul_le_mul_of_nonneg_left (le_max_right ‖gMm1‖ ‖gM‖)
              (norm_nonneg (recurCoeffPosTwo k a b n))
            linarith
        _ ≤ 1 * max ‖gMm1‖ ‖gM‖ :=
            mul_le_mul_of_nonneg_right hsum_le (le_trans (norm_nonneg _) (le_max_left _ _))
        _ = max ‖gMm1‖ ‖gM‖ := one_mul _
    · simp only [h5, h4, ↓reduceIte, sub_zero, norm_zero]
      exact le_trans (norm_nonneg _) (le_max_left _ _)

/-- Explicit componentwise Miller error bound in the strictly diagonally dominant regime: for all
$m \le M' - 2$, the error of `algoDecayGm` is bounded by the inverse diagonal-dominance margin
times $\max(\|G_{M'-1}\|, \|G_{M'}\|)$. -/
theorem norm_algoDecayGm_sub_modalGreen_le (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (hB : 1 < B)
    (hlow : k ^ 2 * (2 * r * r') ^ 2 / (r ^ 2 + r' ^ 2 + (z - z') ^ 2) <
      12 * (1 - singularityParam r z r' z'))
    (M' : ℕ) {m : ℕ} (hm : m ≤ M' - 2) :
    let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
    let b := 2 * r * r'
    ‖algoDecayGm k r z r' z' B M' m - modalGreen k (m : ℤ) r z r' z'‖ ≤
      (1 - singularityParam r z r' z' - k ^ 2 * b ^ 2 / (12 * a))⁻¹ *
        max ‖modalGreen k ((M' : ℤ) - 1) r z r' z'‖ ‖modalGreen k (M' : ℤ) r z r' z'‖ := by
  dsimp only
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  obtain ⟨ha, hk⟩ := lowFreq_mul_lt hr hr' hsep hlow
  have hα : singularityParam r z r' z' = |b| / a := by
    rw [singularityParam_def, refRadius_sq, abs_of_pos (by positivity : 0 < b)]
  let δ := 1 - |b| / a - k ^ 2 * b ^ 2 / (12 * a)
  have hδ : 0 < δ := by
    have : k ^ 2 * b ^ 2 / (12 * a) < 1 - |b| / a :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    dsimp only [δ]; linarith
  rw [hα]; change _ ≤ δ⁻¹ * _
  let E := max ‖modalGreen k ((M' : ℤ) - 1) r z r' z'‖ ‖modalGreen k (M' : ℤ) r z r' z'‖
  have hE : 0 ≤ E := le_trans (norm_nonneg _) (le_max_left _ _)
  obtain ⟨h0, h1⟩ := algoDecayGm_zero_one k hr hr' hsep hB M'
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero, h0, sub_self, norm_zero]; positivity
  · rcases eq_or_ne m 1 with rfl | hm1
    · rw [Nat.cast_one, h1, sub_self, norm_zero]; positivity
    · obtain ⟨hunit, hinv_bd⟩ := norm_inv_mulVec_le_of_strictDiagDominant hδ
        (strictDiagDominant_margin_pentaMatrix ha hk M')
      let i : Fin (M' - 3) := ⟨m - 2, by omega⟩
      have hi_eq : i.val + 2 = m := by dsimp [i]; omega
      rw [← hi_eq, algoDecayGm_sub_modalGreen_interior k hr hr' hsep hB hunit i, norm_neg]
      exact (hinv_bd _ hE
        (norm_pentaRHS_zero_low_le ha hk M' _ _) i).trans_eq (div_eq_inv_mul E δ)

/-- Asymptotic convergence of Miller's algorithm (`algoDecayGm`): in the strictly diagonally
dominant regime, for every fixed Fourier mode $m \in \mathbb{N}$, `algoDecayGm` converges to
`modalGreen k m r z r' z'` as the truncation mode $M' \to \infty$. -/
theorem tendsto_algoDecayGm_modalGreen (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (hB : 1 < B)
    (hlow : k ^ 2 * (2 * r * r') ^ 2 / (r ^ 2 + r' ^ 2 + (z - z') ^ 2) <
      12 * (1 - singularityParam r z r' z'))
    (m : ℕ) :
    Tendsto (fun M' : ℕ ↦ algoDecayGm k r z r' z' B M' m)
      atTop (𝓝 (modalGreen k (m : ℤ) r z r' z')) := by
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  let δ := 1 - singularityParam r z r' z' - k ^ 2 * b ^ 2 / (12 * a)
  obtain ⟨ha, _⟩ := lowFreq_mul_lt hr hr' hsep hlow
  have hδ : 0 < δ := by
    have hk_div : k ^ 2 * b ^ 2 / (12 * a) < 1 - singularityParam r z r' z' := by
      have h12 : k ^ 2 * b ^ 2 / (12 * a) = (k ^ 2 * b ^ 2 / a) / 12 := by
        field_simp [ha.ne']
      linarith
    dsimp only [δ]; linarith
  obtain ⟨C, hC, q, ⟨hq0, hq1⟩, hdec⟩ := exists_geometric_decay_modalGreen k hr hr' hsep
  have hbd : ∀ᶠ M' : ℕ in atTop,
      ‖algoDecayGm k r z r' z' B M' m - modalGreen k (m : ℤ) r z r' z'‖ ≤
        (δ⁻¹ * (C / q)) * q ^ M' := by
    filter_upwards [eventually_ge_atTop (m + 2)] with M' hM'
    have h1 : 1 ≤ M' := by omega
    have hMm1 : ((M' : ℤ) - 1) = ((M' - 1 : ℕ) : ℤ) := by omega
    have hmax_le : max ‖modalGreen k ((M' : ℤ) - 1) r z r' z'‖
        ‖modalGreen k (M' : ℤ) r z r' z'‖ ≤ (C / q) * q ^ M' := by
      have hq_pow : C * q ^ (M' - 1) = (C / q) * q ^ M' := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [hq0.ne']
      refine max_le ?_ ?_
      · rw [hMm1]; exact (hdec (M' - 1)).trans_eq hq_pow
      · refine (hdec M').trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq0.le hq1.le (by omega : M' - 1 ≤ M')) hC.le).trans_eq hq_pow)
    exact (norm_algoDecayGm_sub_modalGreen_le k hr hr' hsep hB hlow M'
      (by omega : m ≤ M' - 2)).trans
      ((mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hδ.le)).trans_eq (mul_assoc _ _ _).symm)
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
    (by simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (δ⁻¹ * (C / q)))

/-! ### Decay-regime downward derivative jet evaluator and error bounds -/

/-- General downward derivative-jet assembly operator starting from source mode values `G` and top
seeds at $(M', M' + 1)$ for the four direct $(a, b)$-derivative recurrences. -/
noncomputable def downwardDerivJet (r z r' z' : ℝ) (G : ℕ → ℂ) (M' : ℕ)
    (daTop0 daTop1 s1Top0 s1Top1 d2aTop0 d2aTop1 s2Top0 s2Top1 : ℂ) (m : ℕ) :
    CylindricalDerivJet :=
  let b := 2 * r * r'
  let da := downwardTwoTerm b G M' daTop0 daTop1
  let daAddDb := downwardCombined b G M' s1Top0 s1Top1
  let d2a := downwardTwoTerm b da M' d2aTop0 d2aTop1
  let d2aAddDab := downwardCombined b da M' s2Top0 s2Top1
  assembleCylindricalJet r z r' z' (G m) (da m) (recoverLocal da m) (daAddDb m)
    (d2a m) (recoverLocal d2a m) (d2aAddDab m) (recoverLocal d2aAddDab m)

/-- Explicit formula for `downwardDerivJet`. -/
theorem downwardDerivJet_def (r z r' z' : ℝ) (G : ℕ → ℂ) (M' : ℕ)
    (daTop0 daTop1 s1Top0 s1Top1 d2aTop0 d2aTop1 s2Top0 s2Top1 : ℂ) (m : ℕ) :
    downwardDerivJet r z r' z' G M' daTop0 daTop1 s1Top0 s1Top1 d2aTop0 d2aTop1 s2Top0 s2Top1 m =
      let b := 2 * r * r'
      let da := downwardTwoTerm b G M' daTop0 daTop1
      let daAddDb := downwardCombined b G M' s1Top0 s1Top1
      let d2a := downwardTwoTerm b da M' d2aTop0 d2aTop1
      let d2aAddDab := downwardCombined b da M' s2Top0 s2Top1
      assembleCylindricalJet r z r' z' (G m) (da m) (recoverLocal da m) (daAddDb m)
        (d2a m) (recoverLocal d2a m) (d2aAddDab m) (recoverLocal d2aAddDab m) := by rfl

/-- Exactness of the downward recurrence pipeline: when seeded with exact mode values `modalGreen`
and exact top derivative values at $(M', M' + 1)$, `downwardDerivJet` recovers
`exactCylindricalJet` at every mode $0 \le m \le M'$. -/
theorem downwardDerivJet_exact (k : ℝ) {r z r' z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) (M' : ℕ) {m : ℕ} (hm : m ≤ M') :
    let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
    let b := 2 * r * r'
    downwardDerivJet r z r' z' (fun n ↦ modalGreen k (n : ℤ) r z r' z') M'
      (modalGreenABDa k M' a b) (modalGreenABDa k (M' + 1) a b)
      (modalGreenABDaAddDb k M' a b) (modalGreenABDaAddDb k (M' + 1) a b)
      (modalGreenABD2a k M' a b) (modalGreenABD2a k (M' + 1) a b)
      (modalGreenABD2aAddDab k M' a b) (modalGreenABD2aAddDab k (M' + 1) a b) m =
      exactCylindricalJet k (m : ℤ) r z r' z' := by
  dsimp only
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  have hab : |b| < a := ab_lt_of_offAxis hr hr' hsep
  have hb : b ≠ 0 := (by positivity : 0 < b).ne'
  have hG : (fun n : ℕ ↦ modalGreen k (n : ℤ) r z r' z') = fun n ↦ modalGreenAB k n a b := by
    ext n; rw [modalGreen_eq_modalGreenAB_of_abs_lt k (n : ℤ) hab, Int.natAbs_natCast]
  rw [downwardDerivJet_def]; dsimp only
  let daSeq := downwardTwoTerm b (fun n ↦ modalGreen k (n : ℤ) r z r' z') M'
    (modalGreenABDa k M' a b) (modalGreenABDa k (M' + 1) a b)
  have hda : ∀ n ≤ M' + 1, daSeq n = modalGreenABDa k n a b := fun n hn ↦ by
    dsimp only [daSeq]
    rw [hG, downwardTwoTerm_modalGreenAB_eq_da k hab hb M' hn]
  let d2aSeq := downwardTwoTerm b daSeq M'
    (modalGreenABD2a k M' a b) (modalGreenABD2a k (M' + 1) a b)
  have hd2a : ∀ n ≤ M' + 1, d2aSeq n = modalGreenABD2a k n a b := fun n hn ↦ by
    dsimp only [d2aSeq]
    rw [downwardTwoTerm_congr b M' _ _ n (fun j _ hj ↦ hda j (by omega)),
      downwardTwoTerm_modalGreenABDa_eq_d2a k hab hb M' hn]
  let s2Seq := downwardCombined b daSeq M'
    (modalGreenABD2aAddDab k M' a b) (modalGreenABD2aAddDab k (M' + 1) a b)
  have hs2 : ∀ n ≤ M' + 1, s2Seq n = modalGreenABD2aAddDab k n a b := fun n hn ↦ by
    dsimp only [s2Seq]
    rw [downwardCombined_congr b M' _ _ n (fun j _ hj ↦ hda j hj),
      downwardCombined_modalGreenABDa_eq_d2aAddDab k hab hb M' hn]
  have hs1_m : downwardCombined b (fun n ↦ modalGreen k (n : ℤ) r z r' z') M'
      (modalGreenABDaAddDb k M' a b) (modalGreenABDaAddDb k (M' + 1) a b) m =
      modalGreenABDaAddDb k m a b := by
    rw [hG, downwardCombined_modalGreenAB_eq_daAddDb k hab hb M' (by omega)]
  change assembleCylindricalJet r z r' z' (modalGreen k (m : ℤ) r z r' z')
      (daSeq m) (recoverLocal daSeq m) _ (d2aSeq m) (recoverLocal d2aSeq m)
      (s2Seq m) (recoverLocal s2Seq m) = _
  rw [hda m (by omega),
    recoverLocal_congr m (fun n hn ↦ hda n (by omega)), recoverLocal_da_eq_db k hab m,
    hs1_m, hd2a m (by omega),
    recoverLocal_congr m (fun n hn ↦ hd2a n (by omega)), recoverLocal_d2a_eq_dab k hab m,
    hs2 m (by omega),
    recoverLocal_congr m (fun n hn ↦ hs2 n (by omega)),
    recoverLocal_d2aAddDab_eq_dabAddD2b k hab m]
  simpa [a, b] using assembleCylindricalJet_eq_exactCylindricalJet k (m : ℤ) hab

/-- Zero-seeded downward approximation to $\partial G_{k,m} / \partial a$ driven by
`algoDecayGm`. -/
noncomputable def algoDecayDa (k r z r' z' B : ℝ) (M' m : ℕ) : ℂ :=
  downwardTwoTerm (2 * r * r') (algoDecayGm k r z r' z' B M') M' 0 0 m

/-- Explicit formula for `algoDecayDa`. -/
theorem algoDecayDa_def (k r z r' z' B : ℝ) (M' m : ℕ) :
    algoDecayDa k r z r' z' B M' m =
      downwardTwoTerm (2 * r * r') (algoDecayGm k r z r' z' B M') M' 0 0 m := by rfl

/-- Decay-regime value-and-derivatives evaluator: combines `algoDecayGm` with zero-seeded downward
recurrences at $(M', M' + 1)$ for $m \le M'$ and returns `zeroCylindricalJet` for $m > M'$. -/
noncomputable def algoDecayDeriv (k r z r' z' B : ℝ) (M' m : ℕ) : CylindricalDerivJet :=
  if m ≤ M' then
    downwardDerivJet r z r' z' (algoDecayGm k r z r' z' B M') M' 0 0 0 0 0 0 0 0 m
  else
    zeroCylindricalJet

/-- Explicit formula for `algoDecayDeriv`. -/
theorem algoDecayDeriv_def (k r z r' z' B : ℝ) (M' m : ℕ) :
    algoDecayDeriv k r z r' z' B M' m =
      if m ≤ M' then
        downwardDerivJet r z r' z' (algoDecayGm k r z r' z' B M') M' 0 0 0 0 0 0 0 0 m
      else
        zeroCylindricalJet := by rfl

/-- For modes $m > M'$, `algoDecayDeriv` returns `zeroCylindricalJet`. -/
@[simp, grind =]
theorem algoDecayDeriv_of_gt (k r z r' z' B : ℝ) {M' m : ℕ} (hm : M' < m) :
    algoDecayDeriv k r z r' z' B M' m = zeroCylindricalJet := by
  rw [algoDecayDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- For $m \le M'$, the `val` field of `algoDecayDeriv` equals `algoDecayGm`. -/
theorem algoDecayDeriv_val_of_le (k r z r' z' B : ℝ) {M' m : ℕ} (hm : m ≤ M') :
    (algoDecayDeriv k r z r' z' B M' m).val = algoDecayGm k r z r' z' B M' m := by
  simp [algoDecayDeriv_def, hm, downwardDerivJet_def]

/-- For $m \le M'$, the `dz` field of `algoDecayDeriv` equals $2(z - z')\,\mathrm{algoDecayDa}$. -/
theorem algoDecayDeriv_dz_of_le (k r z r' z' B : ℝ) {M' m : ℕ} (hm : m ≤ M') :
    (algoDecayDeriv k r z r' z' B M' m).dz =
      2 * ((z - z' : ℝ) : ℂ) * algoDecayDa k r z r' z' B M' m := by
  simp [algoDecayDeriv_def, hm, downwardDerivJet_def, algoDecayDa_def, cylFirstDerivZ_def]

/-- Explicit perturbation bound for `algoDecayDa`: for $m \le M' + 1$, the downward $\partial /
\partial a$ error is bounded by the neglected top derivative values at $(M', M' + 1)$ plus the
accumulated `algoDecayGm` errors on $m + 1 \le n \le M'$. -/
theorem norm_algoDecayDa_sub_modalGreenABDa_le (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (M' : ℕ) {m : ℕ} (hm : m ≤ M' + 1) :
    let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
    let b := 2 * r * r'
    ‖algoDecayDa k r z r' z' B M' m - modalGreenABDa k m a b‖ ≤
      max ‖modalGreenABDa k M' a b‖ ‖modalGreenABDa k (M' + 1) a b‖ +
        ∑ n ∈ Finset.Ico (m + 1) (M' + 1),
          (2 * (n : ℝ) / b) *
            ‖algoDecayGm k r z r' z' B M' n - modalGreen k (n : ℤ) r z r' z'‖ := by
  dsimp only
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  have hab : |b| < a := ab_lt_of_offAxis hr hr' hsep
  have hb_pos : 0 < b := by positivity
  rw [algoDecayDa_def]
  refine (downwardTwoTerm_zero_seed_sub_norm_le b (modalGreenAB k · a b)
    (algoDecayGm k r z r' z' B M') (modalGreenABDa k · a b) M'
    (fun _ hn _ ↦ modalGreenABDa_add_one_sub_sub_one k hn hab hb_pos.ne') hm).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [abs_of_pos hb_pos, modalGreen_eq_modalGreenAB_of_abs_lt k (n : ℤ) hab, Int.natAbs_natCast]

/-- Explicit cylindrical `dz`-derivative error bound for `algoDecayDeriv` on $0 \le m \le M'$. -/
theorem norm_algoDecayDeriv_dz_sub_exact_le (k : ℝ) {r z r' z' B : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (M' : ℕ) {m : ℕ} (hm : m ≤ M') :
    let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
    let b := 2 * r * r'
    ‖(algoDecayDeriv k r z r' z' B M' m).dz -
        (exactCylindricalJet k (m : ℤ) r z r' z').dz‖ ≤
      (2 * |z - z'|) *
        (max ‖modalGreenABDa k M' a b‖ ‖modalGreenABDa k (M' + 1) a b‖ +
          ∑ n ∈ Finset.Ico (m + 1) (M' + 1),
            (2 * (n : ℝ) / b) *
              ‖algoDecayGm k r z r' z' B M' n - modalGreen k (n : ℤ) r z r' z'‖) := by
  dsimp only
  let a := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b := 2 * r * r'
  have hab : |b| < a := ab_lt_of_offAxis hr hr' hsep
  rw [algoDecayDeriv_dz_of_le k r z r' z' B hm, exactCylindricalJet_def,
    deriv_modalGreen_z k (m : ℤ) hab, Int.natAbs_natCast, cylFirstDerivZ_def, ← mul_sub,
    norm_mul, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_algoDecayDa_sub_modalGreenABDa_le k hr hr' hsep M' (by omega : m ≤ M' + 1))
    (by positivity)

end Papers.arxiv_2605_09952
