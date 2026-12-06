module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.Real.MetallicRatio
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2604_05010.DigitTile
public import Papers.arxiv_2604_05010.MomentFormula

/-!
# The $\lambda_{N, \ell}$ Two-Parameter Family of Plane-Filling Digit Tiles

This module formalizes the core Section 3 constructions and formulas of
Dmitry Mekhontsev, *"The aspect ratio of the Twin Dragon is $1/\varphi$"* (`arXiv:2604.05010`):
1. **Centered standard digits and the $N$-map tiling IFS**: defines
   `Papers.arxiv_2604_05010.quadTileCenteredDigits` ($t_k = k - \frac{N - 1}{2}$ for
   $k \in \mathrm{Fin}\,N$), proves zero mean, positive variance, real-aligned algebraic
   variance, and collinear anisotropy $\kappa = 1$, defines
   `Papers.arxiv_2604_05010.quadTileAttractor`, `Papers.arxiv_2604_05010.quadTileMeasure`,
   `Papers.arxiv_2604_05010.quadTileSecondMoment`, and
   `Papers.arxiv_2604_05010.quadTileMajorAxisAngle`, and proves that the attractor is a genuine
   plane-filling tile satisfying `Dynamics.SatisfiesOSC` whose invariant self-similar measure
   equals normalized planar Lebesgue and Hausdorff measure.
2. **Closed-form aspect ratio and principal-axis orientation (`prop:family-N`)**: proves
   $\|\lambda_{N,\ell}^2 - 1\|^2 = (N + 1)^2 - \ell^2$, the exact aspect ratio formula, the
   exact major-axis angle $\psi = -\frac{1}{2}\arg(\lambda^2 - 1)$ for $1 \le \ell$
   together with unconditional `Real.Angle` and unit-eigenvector laws for all $0 \le \ell$, and
   evaluates the principal-value branch cut at the boundary $(N, \ell) = (2, 0)$.
3. **The $\ell = 2$ sub-family and metallic orientations (`prop:family-N`)**: simplifies
   $\lambda_{N, 2} = 1 + i\sqrt{N - 1}$ and $\mathrm{AR}_{N, 2} = (\sqrt{N + 3} -
   \sqrt{N - 1})/2$, proves $(\tan\psi)^2 + \sqrt{N - 1}\,\tan\psi - 1 = 0$, and for
   $N = m^2 + 1$ ($m \ge 1$) proves $\tan\psi = -\mu_m$ and $\psi = -\arctan(\mu_m)$ with
   specializations at $m = 1, 2$.

## Main declarations

- `Papers.arxiv_2604_05010.quadTileCenteredDigits`,
  `Papers.arxiv_2604_05010.digitAnisotropy_quadTileCenteredDigits`,
  `Papers.arxiv_2604_05010.quadTileAttractor`, `Papers.arxiv_2604_05010.quadTileMeasure`,
  `Papers.arxiv_2604_05010.quadTileSecondMoment`,
  `Papers.arxiv_2604_05010.quadTileMajorAxisAngle`,
  `Papers.arxiv_2604_05010.quadTileMeasure_eq_normalizedVolume`,
  `Papers.arxiv_2604_05010.quadTileMeasure_eq_normalizedHausdorffMeasure_two`: $N$-map centered
  digit-tile IFS and Lebesgue/Hausdorff measure identification.
- `Papers.arxiv_2604_05010.quadTileRoot_sq_sub_one`,
  `Papers.arxiv_2604_05010.norm_sq_sub_one_sq_of_quad_root`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure`,
  `Papers.arxiv_2604_05010.quadTileSecondMoment_eq_div`,
  `Papers.arxiv_2604_05010.quadTileMajorAxisAngle_of_pos`,
  `Papers.arxiv_2604_05010.two_mul_quadTileMajorAxisAngle_coe_angle`,
  `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_quadTile_neg_arg_div_two`,
  `Papers.arxiv_2604_05010.ifsMajorAxisAngle_quadTile_two_zero_ne`: aspect ratio, orientation, and
  $\ell = 0$ branch-cut analysis (`prop:family-N`).
- `Papers.arxiv_2604_05010.quadTileRoot_two`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure_two`,
  `Papers.arxiv_2604_05010.tan_quadTileMajorAxisAngle_two_quadratic`,
  `Papers.arxiv_2604_05010.tan_ifsMajorAxisAngle_quadTile_sq_add_one`,
  `Papers.arxiv_2604_05010.ifsMajorAxisAngle_quadTile_sq_add_one`: $\ell = 2$ sub-family and
  metallic ratios.

## Source correspondence

- `sec:family-N` (introductory tile construction):
  `Papers.arxiv_2604_05010.quadTileCenteredDigits`,
  `Papers.arxiv_2604_05010.quadTileAttractor`, `Papers.arxiv_2604_05010.quadTileMeasure`,
  `Papers.arxiv_2604_05010.nonempty_interior_quadTileAttractor`,
  `Papers.arxiv_2604_05010.volume_quadTileAttractor_pos`,
  `Papers.arxiv_2604_05010.satisfiesOSC_quadTileIFS`,
  `Papers.arxiv_2604_05010.quadTileMeasure_eq_normalizedVolume`,
  `Papers.arxiv_2604_05010.quadTileMeasure_eq_normalizedHausdorffMeasure_two`
- `prop:family-N`, `eq:family-N`, `eq:psi-N`:
  `Papers.arxiv_2604_05010.quadTileRoot_sq_sub_one`,
  `Papers.arxiv_2604_05010.norm_quadTileRoot_sq_sub_one_sq`,
  `Papers.arxiv_2604_05010.norm_sq_sub_one_sq_of_quad_root`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_of_quad_root`,
  `Papers.arxiv_2604_05010.quadTileSecondMoment_eq_div`,
  `Papers.arxiv_2604_05010.quadTileMajorAxisAngle_of_pos`,
  `Papers.arxiv_2604_05010.two_mul_quadTileMajorAxisAngle_coe_angle`,
  `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_quadTile_neg_arg_div_two`,
  `Papers.arxiv_2604_05010.quadTileRoot_two`,
  `Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure_two`,
  `Papers.arxiv_2604_05010.tan_quadTileMajorAxisAngle_two_quadratic`,
  `Papers.arxiv_2604_05010.tan_ifsMajorAxisAngle_quadTile_sq_add_one`,
  `Papers.arxiv_2604_05010.ifsMajorAxisAngle_quadTile_sq_add_one`,
  `Papers.arxiv_2604_05010.tan_ifsMajorAxisAngle_quadTile_two_two`,
  `Papers.arxiv_2604_05010.tan_ifsMajorAxisAngle_quadTile_five_two`

## Formalization Notes

- In Proposition 12(ii) (Equation (11), lines 655–661) and Remark 13 of
  `arXiv:2604.05010`, the principal-axis angle defined in Theorem 2 by
  $\psi := \frac{1}{2}\arg\omega$ under the standard principal value
  $\arg : \mathbb{C}^\times \to (-\pi, \pi]$ is stated to satisfy
  $\psi_{N, \ell} = -\frac{1}{2}\arg(\lambda^2 - 1)$ across $0 \le \ell < 2\sqrt{N}$.
  At the boundary $\ell = 0$ ($\lambda = i\sqrt{N}$), both $\lambda^2 - 1 = -(N + 1)$ and
  $\omega = -\sigma^2 / (N + 1)$ lie on the negative real axis, where $\arg(-(N + 1)) = +\pi$,
  giving $\psi = +\pi/2$ whereas $-\frac{1}{2}\arg(\lambda^2 - 1) = -\pi/2$
  (`Papers.arxiv_2604_05010.ifsMajorAxisAngle_quadTile_two_zero_ne`). The two angles differ by
  $\pi$ and define the same vertical principal axis line
  (`Papers.arxiv_2604_05010.two_mul_quadTileMajorAxisAngle_coe_angle`,
  `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_quadTile_neg_arg_div_two`), while exact real
  equality holds for all $1 \le \ell$ (`Papers.arxiv_2604_05010.quadTileMajorAxisAngle_of_pos`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_05010

open Dynamics

section QuadTileDigitsAndMeasure

open MeasureTheory Set TopologicalSpace
open scoped Real ENNReal

/-- Centered standard integer digits $t_k = k - \frac{N - 1}{2}$ ($k \in \mathrm{Fin}\,N$) obtained
by subtracting the arithmetic mean from $\{0, 1, \dots, N - 1\}$. -/
@[expose]
noncomputable def quadTileCenteredDigits (N : ℕ) : Fin N → ℂ :=
  centerDigits (fun k : Fin N ↦ ((k : ℕ) : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2604_05010.quadTileCenteredDigits`. -/
lemma quadTileCenteredDigits_def (N : ℕ) :
    quadTileCenteredDigits N = centerDigits (fun k : Fin N ↦ ((k : ℕ) : ℂ)) :=
  rfl

private lemma two_mul_sum_range_natCast_complex (N : ℕ) :
    2 * (∑ j ∈ Finset.range N, (j : ℂ)) = (N : ℂ) * ((N : ℂ) - 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Arithmetic mean $\frac{N - 1}{2}$ of the standard digits $\{0, \dots, N - 1\}$ ($N \ge 1$). -/
theorem digitMean_natCast_fin {N : ℕ} (hN : 1 ≤ N) :
    digitMean (fun k : Fin N ↦ ((k : ℕ) : ℂ)) = (((N : ℝ) - 1) / 2 : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [digitMean_def, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℂ)) N]
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [← mul_div_assoc, two_mul_sum_range_natCast_complex N, mul_div_cancel_left₀ _ hN0]
  push_cast
  ring

/-- Pointwise evaluation $t_k = k - \frac{N - 1}{2}$ of
`Papers.arxiv_2604_05010.quadTileCenteredDigits`. -/
@[simp, grind =]
theorem quadTileCenteredDigits_apply {N : ℕ} (k : Fin N) :
    quadTileCenteredDigits N k = ((k : ℕ) : ℂ) - (((N : ℝ) - 1) / 2 : ℂ) := by
  have hN : 1 ≤ N := Nat.one_le_of_lt k.isLt
  rw [quadTileCenteredDigits_def, centerDigits_apply, digitMean_natCast_fin hN]

/-- The centered standard digits `Papers.arxiv_2604_05010.quadTileCenteredDigits N` sum to zero
for $N \ge 2$. -/
theorem sum_quadTileCenteredDigits {N : ℕ} (hN : 2 ≤ N) :
    ∑ k : Fin N, quadTileCenteredDigits N k = 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  exact sum_centerDigits_eq_zero _

/-- For $N \ge 2$, at least one centered standard digit is nonzero. -/
theorem exists_quadTileCenteredDigits_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    ∃ k : Fin N, quadTileCenteredDigits N k ≠ 0 := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  rw [quadTileCenteredDigits_apply]
  intro h0
  have hre := congr_arg Complex.re h0
  simp only [Nat.cast_zero, zero_sub, Complex.neg_re, Complex.div_ofNat_re, Complex.sub_re,
    Complex.ofReal_natCast, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Strict positivity $\sigma^2 > 0$ of `Papers.arxiv_2604_05010.digitVariance` on
`Papers.arxiv_2604_05010.quadTileCenteredDigits N` for $N \ge 2$. -/
theorem digitVariance_quadTileCenteredDigits_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < digitVariance (quadTileCenteredDigits N) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  exact digitVariance_pos_iff.mpr (exists_quadTileCenteredDigits_ne_zero hN)

/-- Because every `Papers.arxiv_2604_05010.quadTileCenteredDigits N k` is real, its complex
algebraic variance
equals its real digit variance cast to $\mathbb{C}$. -/
theorem algebraicVariance_quadTileCenteredDigits (N : ℕ) :
    algebraicVariance (quadTileCenteredDigits N) =
      (digitVariance (quadTileCenteredDigits N) : ℂ) := by
  rw [algebraicVariance_def, digitVariance_def, Fintype.card_fin]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set r : ℝ := (k : ℝ) - ((N : ℝ) - 1) / 2
  have hk : quadTileCenteredDigits N k = (r : ℂ) := by
    rw [quadTileCenteredDigits_apply]
    push_cast [r]
    rfl
  rw [hk, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]

/-- Real-alignment and positivity of `Papers.arxiv_2604_05010.algebraicVariance` on
`Papers.arxiv_2604_05010.quadTileCenteredDigits N` for $N \ge 2$. -/
theorem algebraicVariance_quadTileCenteredDigits_re_pos_and_im_zero {N : ℕ} (hN : 2 ≤ N) :
    0 < (algebraicVariance (quadTileCenteredDigits N)).re ∧
      (algebraicVariance (quadTileCenteredDigits N)).im = 0 := by
  rw [algebraicVariance_quadTileCenteredDigits, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨digitVariance_quadTileCenteredDigits_pos hN, rfl⟩

/-- Collinear unit anisotropy $\kappa = 1$ of `Papers.arxiv_2604_05010.quadTileCenteredDigits N`
for $N \ge 2$. -/
theorem digitAnisotropy_quadTileCenteredDigits {N : ℕ} (hN : 2 ≤ N) :
    digitAnisotropy (quadTileCenteredDigits N) = 1 := by
  have hσ := digitVariance_quadTileCenteredDigits_pos hN
  rw [digitAnisotropy_def, algebraicVariance_quadTileCenteredDigits, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hσ, div_self hσ.ne']

/-- Expansion bound $1 < \|\lambda_{N, \ell}\|$ for $N \ge 2$ and $\ell^2 < 4 N$. -/
theorem one_lt_norm_quadTileRoot {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    1 < ‖quadTileRoot N ℓ‖ :=
  (isDiscreteSubringCRS_quadTileSubring hN hdisc).one_lt_norm

/-- Nonvanishing $\lambda_{N, \ell} \ne 0$ for $N \ge 2$ and $\ell^2 < 4 N$. -/
theorem quadTileRoot_ne_zero {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileRoot N ℓ ≠ 0 :=
  (isDiscreteSubringCRS_quadTileSubring hN hdisc).lam_ne_zero

/-- Positivity $0 < \|\lambda_{N, \ell}^{-1}\|$ of the contraction factor for $N \ge 2$ and
$\ell^2 < 4 N$. -/
theorem norm_inv_quadTileRoot_pos {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    0 < ‖(quadTileRoot N ℓ)⁻¹‖ :=
  (isDiscreteSubringCRS_quadTileSubring hN hdisc).inv_norm_bounds.1

/-- Strict contraction $\|\lambda_{N, \ell}^{-1}\| < 1$ for $N \ge 2$ and $\ell^2 < 4 N$. -/
theorem norm_inv_quadTileRoot_lt_one {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    ‖(quadTileRoot N ℓ)⁻¹‖ < 1 :=
  (isDiscreteSubringCRS_quadTileSubring hN hdisc).inv_norm_bounds.2

/-- Squared modulus $\|\lambda_{N, \ell}^{-1}\|^2 = N^{-1}$ when $\ell^2 < 4 N$. -/
theorem norm_inv_quadTileRoot_sq {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    ‖(quadTileRoot N ℓ)⁻¹‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [norm_inv, inv_pow, (quadTileRoot_properties hdisc).2.2.2.2]

/-- The compact plane-filling digit-tile attractor $K_{N, \ell} \subseteq \mathbb{C}$ of the $N$-map
tiling IFS $f_k(z) = \lambda_{N, \ell}^{-1}(z + t_k)$ with centered standard digits. -/
@[expose]
noncomputable def quadTileAttractor {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) : NonemptyCompacts ℂ :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  ifsAttractor (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
    (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.quadTileAttractor`. -/
lemma quadTileAttractor_def {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    quadTileAttractor hN hdisc =
      ifsAttractor (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
        (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true) :=
  rfl

/-- Identification of `Papers.arxiv_2604_05010.quadTileAttractor` with
`Papers.arxiv_2604_05010.ifsAttractor` under
`[NeZero N]`. -/
@[simp, grind =]
lemma quadTileAttractor_eq_ifsAttractor {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileAttractor hN hdisc =
      ifsAttractor (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
        (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true) :=
  rfl

/-- The equal-weight self-similar Borel probability measure $\mu_{N, \ell}$ on $\mathbb{C}$ for the
$N$-map tiling IFS with contraction $\lambda_{N, \ell}^{-1}$ and centered standard digits. -/
@[expose]
noncomputable def quadTileMeasure {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) : Measure ℂ :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  ifsSelfSimilarMeasure (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
    (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.quadTileMeasure`. -/
lemma quadTileMeasure_def {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    quadTileMeasure hN hdisc =
      ifsSelfSimilarMeasure (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
        (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true) :=
  rfl

/-- Identification of `Papers.arxiv_2604_05010.quadTileMeasure` with
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure` under
`[NeZero N]`. -/
@[simp, grind =]
lemma quadTileMeasure_eq_ifsSelfSimilarMeasure {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileMeasure hN hdisc =
      ifsSelfSimilarMeasure (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
        (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true) :=
  rfl

/-- The complex second moment $\omega_{N, \ell} = \int z^2\,d\mu_{N, \ell}(z)$ of the $N$-map
$\lambda_{N, \ell}$ tiling IFS. -/
@[expose]
noncomputable def quadTileSecondMoment {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) : ℂ :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  ifsSecondMoment (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
    (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true)

/-- Definitional integral characterization of `Papers.arxiv_2604_05010.quadTileSecondMoment`. -/
lemma quadTileSecondMoment_def {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileSecondMoment hN hdisc = ∫ z, z ^ 2 ∂(quadTileMeasure hN hdisc) :=
  rfl

/-- Identification of `Papers.arxiv_2604_05010.quadTileSecondMoment` with
`Papers.arxiv_2604_05010.ifsSecondMoment` under
`[NeZero N]`. -/
@[simp, grind =]
lemma quadTileSecondMoment_eq_ifsSecondMoment {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileSecondMoment hN hdisc =
      ifsSecondMoment (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
        (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true) :=
  rfl

/-- The principal-axis orientation angle $\psi_{N, \ell} = \frac{1}{2}\arg\omega_{N, \ell}$ of the
$N$-map $\lambda_{N, \ell}$ tiling IFS. -/
@[expose]
noncomputable def quadTileMajorAxisAngle {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) : ℝ :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  ifsMajorAxisAngle (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
    (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.quadTileMajorAxisAngle` in terms of
`Papers.arxiv_2604_05010.quadTileSecondMoment`. -/
lemma quadTileMajorAxisAngle_def {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileMajorAxisAngle hN hdisc = Complex.arg (quadTileSecondMoment hN hdisc) / 2 :=
  rfl

/-- Identification of `Papers.arxiv_2604_05010.quadTileMajorAxisAngle` with
`Papers.arxiv_2604_05010.ifsMajorAxisAngle` under
`[NeZero N]`. -/
@[simp, grind =]
lemma quadTileMajorAxisAngle_eq_ifsMajorAxisAngle {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileMajorAxisAngle hN hdisc =
      ifsMajorAxisAngle (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
        (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true) :=
  rfl

/-- `Papers.arxiv_2604_05010.quadTileMeasure` is a Borel probability measure on $\mathbb{C}$. -/
instance isProbabilityMeasure_quadTileMeasure {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) : IsProbabilityMeasure (quadTileMeasure hN hdisc) := by
  have : NeZero N := ⟨by omega⟩
  rw [quadTileMeasure_eq_ifsSelfSimilarMeasure]
  infer_instance

private lemma simIFS_quadTile_eq_digitTileIFS (N : ℕ) (ℓ : ℤ) :
    simIFS (quadTileRoot N ℓ)⁻¹ (fun _ : Fin N ↦ (1 : ℂ)) (quadTileCenteredDigits N)
      (fun _ ↦ true) = digitTileIFS (quadTileRoot N ℓ) (quadTileCenteredDigits N) := by
  ext k z
  simp [digitTileIFS_apply]

private lemma digitTile_attractor_eq_quadTileAttractor {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    (isHyperbolicIFS_digitTileIFS (one_lt_norm_quadTileRoot hN hdisc)
      (quadTileCenteredDigits N)).attractor = quadTileAttractor hN hdisc := by
  set hw := isHyperbolicIFS_digitTileIFS (one_lt_norm_quadTileRoot hN hdisc)
    (quadTileCenteredDigits N)
  rw [quadTileAttractor_eq_ifsAttractor]
  apply eq_ifsAttractor_of_iUnion_image_eq
  rw [simIFS_quadTile_eq_digitTileIFS]
  exact iUnion_image_attractor hw

private lemma quadTileAttractor_tile_and_sum_map {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    let K : Set ℂ := (quadTileAttractor hN hdisc : Set ℂ)
    (interior K).Nonempty ∧
      0 < volume K ∧
      IsProbabilityMeasure ((volume K)⁻¹ • volume.restrict K) ∧
      ((volume K)⁻¹ • volume.restrict K =
        ∑ k : Fin N, ((Fintype.card (Fin N) : ℝ≥0∞)⁻¹) •
          ((volume K)⁻¹ • volume.restrict K).map
            (simIFS (quadTileRoot N ℓ)⁻¹ (fun _ : Fin N ↦ (1 : ℂ)) (quadTileCenteredDigits N)
              (fun _ ↦ true) k)) := by
  have : NeZero N := ⟨by omega⟩
  intro K
  have hcrs := isDiscreteSubringCRS_quadTileSubring hN hdisc
  have hprops := crs_shifted_attractor_properties hcrs
    (digitMean (fun k : Fin N ↦ ((k : ℕ) : ℂ)))
  have hdig : (fun k : Fin N ↦ ((k : ℕ) : ℂ) - digitMean (fun j : Fin N ↦ ((j : ℕ) : ℂ))) =
      quadTileCenteredDigits N := (quadTileCenteredDigits_def N).symm
  have hK_eq : ((isHyperbolicIFS_digitTileIFS (one_lt_norm_quadTileRoot hN hdisc)
      (quadTileCenteredDigits N)).attractor : Set ℂ) = K :=
    congrArg SetLike.coe (digitTile_attractor_eq_quadTileAttractor hN hdisc)
  refine ⟨by simpa only [hdig, hK_eq] using hprops.1,
    by simpa only [hdig, hK_eq] using hprops.2.1,
    by simpa only [hdig, hK_eq] using hprops.2.2.2.1, ?_⟩
  rw [simIFS_quadTile_eq_digitTileIFS]
  simpa only [hdig, hK_eq] using hprops.2.2.2.2

/-- The compact digit-tile attractor `Papers.arxiv_2604_05010.quadTileAttractor` has nonempty
interior. -/
theorem nonempty_interior_quadTileAttractor {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    (interior (quadTileAttractor hN hdisc : Set ℂ)).Nonempty :=
  (quadTileAttractor_tile_and_sum_map hN hdisc).1

/-- The compact digit-tile attractor `Papers.arxiv_2604_05010.quadTileAttractor` has strictly
positive planar
Lebesgue measure. -/
theorem volume_quadTileAttractor_pos {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    0 < volume (quadTileAttractor hN hdisc : Set ℂ) :=
  (quadTileAttractor_tile_and_sum_map hN hdisc).2.1

/-- The $N$-map centered-digit tiling IFS for $\lambda_{N, \ell}$ satisfies the Open Set Condition
(`Dynamics.SatisfiesOSC`). -/
theorem satisfiesOSC_quadTileIFS {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    SatisfiesOSC
      (simIFS (quadTileRoot N ℓ)⁻¹ (fun _ : Fin N ↦ (1 : ℂ)) (quadTileCenteredDigits N)
        (fun _ ↦ true)) := by
  rw [simIFS_quadTile_eq_digitTileIFS]
  exact (crs_shifted_attractor_properties (isDiscreteSubringCRS_quadTileSubring hN hdisc)
    (digitMean (fun k : Fin N ↦ ((k : ℕ) : ℂ)))).2.2.1

/-- **Measure Identification Theorem for the $\lambda_{N, \ell}$ Tile**:
`Papers.arxiv_2604_05010.quadTileMeasure`
coincides with the normalized restricted Lebesgue measure on
`Papers.arxiv_2604_05010.quadTileAttractor`. -/
theorem quadTileMeasure_eq_normalizedVolume {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    let K : Set ℂ := (quadTileAttractor hN hdisc : Set ℂ)
    quadTileMeasure hN hdisc = (volume K)⁻¹ • volume.restrict K := by
  have : NeZero N := ⟨by omega⟩
  intro K
  obtain ⟨_, _, hprob, hfp⟩ := quadTileAttractor_tile_and_sum_map hN hdisc
  rw [quadTileMeasure_eq_ifsSelfSimilarMeasure]
  exact (eq_ifsSelfSimilarMeasure_of_eq_sum_map (norm_inv_quadTileRoot_lt_one hN hdisc)
    (fun _ ↦ norm_one) hfp).symm

/-- **Hausdorff Measure Identification for the $\lambda_{N, \ell}$ Tile**:
`Papers.arxiv_2604_05010.quadTileMeasure` coincides with the normalized restricted $2$-dimensional
Hausdorff
measure $(\mathcal{H}^2(K))^{-1} \cdot \mathcal{H}^2|_K$ on
`Papers.arxiv_2604_05010.quadTileAttractor`. -/
theorem quadTileMeasure_eq_normalizedHausdorffMeasure_two {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    let K : Set ℂ := (quadTileAttractor hN hdisc : Set ℂ)
    quadTileMeasure hN hdisc =
      (Measure.hausdorffMeasure 2 K)⁻¹ • (Measure.hausdorffMeasure 2).restrict K := by
  intro K
  rw [quadTileMeasure_eq_normalizedVolume hN hdisc,
    normalizedVolume_eq_normalizedHausdorffMeasure_two K]

end QuadTileDigitsAndMeasure

section PropositionFamilyN

open Matrix
open scoped Real ComplexConjugate

/-- Ring-of-integers linear reduction $\lambda_{N, \ell}^2 - 1 = \ell\lambda_{N, \ell} - (N + 1) \in
\mathbb{Z}[\lambda_{N, \ell}]$ when $\ell^2 < 4 N$. -/
theorem quadTileRoot_sq_sub_one_eq_sub {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    (quadTileRoot N ℓ) ^ 2 - 1 = (ℓ : ℂ) * quadTileRoot N ℓ - ((N : ℂ) + 1) ∧
      (quadTileRoot N ℓ) ^ 2 - 1 ∈ quadTileSubring N ℓ := by
  have hquad := (quadTileRoot_properties hdisc).2.2.2.1
  have hlin : (quadTileRoot N ℓ) ^ 2 - 1 = (ℓ : ℂ) * quadTileRoot N ℓ - ((N : ℂ) + 1) := by
    linear_combination hquad
  refine ⟨hlin, (mem_quadTileSubring_iff hdisc _).mpr ⟨-((N : ℤ) + 1), ℓ, ?_⟩⟩
  rw [hlin]
  push_cast
  ring

/-- Explicit Cartesian expansion
$\lambda_{N, \ell}^2 - 1 = \frac{(\ell^2 - 2N - 2) + i \ell\sqrt{4N - \ell^2}}{2}$. -/
theorem quadTileRoot_sq_sub_one {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    (quadTileRoot N ℓ) ^ 2 - 1 =
      ((((ℓ : ℝ) ^ 2 - 2 * (N : ℝ) - 2 : ℝ)) +
        Complex.I * (((ℓ : ℝ) * √(4 * (N : ℝ) - (ℓ : ℝ) ^ 2) : ℝ))) / 2 := by
  rw [(quadTileRoot_sq_sub_one_eq_sub hdisc).1, quadTileRoot_def]
  push_cast
  ring

/-- Characterization of complex roots of $x^2 - \ell x + N = 0$ for $\ell^2 < 4 N$: they are
precisely `Papers.arxiv_2604_05010.quadTileRoot N ℓ` and its complex conjugate. -/
theorem quad_root_eq_quadTileRoot_or_conj {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ))
    {lam : ℂ} :
    lam ^ 2 - (ℓ : ℂ) * lam + (N : ℂ) = 0 ↔
      lam = quadTileRoot N ℓ ∨ lam = conj (quadTileRoot N ℓ) := by
  obtain ⟨hre, _, _, _, hnorm⟩ := quadTileRoot_properties hdisc
  set r := quadTileRoot N ℓ
  have hsum : r + conj r = (ℓ : ℂ) := by
    rw [Complex.add_conj, hre]
    push_cast
    ring
  have hprod : r * conj r = (N : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_cast
  have hfac : lam ^ 2 - (ℓ : ℂ) * lam + (N : ℂ) = (lam - r) * (lam - conj r) := by
    rw [← hsum, ← hprod]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Norm identity** for `Papers.arxiv_2604_05010.quadTileRoot`:
$\|\lambda_{N, \ell}^2 - 1\|^2 = (N + 1)^2 - \ell^2$ when $\ell^2 < 4 N$. -/
theorem norm_quadTileRoot_sq_sub_one_sq {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    ‖(quadTileRoot N ℓ) ^ 2 - 1‖ ^ 2 = ((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2 := by
  have hpos : 0 ≤ 4 * (N : ℝ) - (ℓ : ℝ) ^ 2 := by
    have : (ℓ : ℝ) ^ 2 < 4 * (N : ℝ) := by exact_mod_cast hdisc
    linarith
  have hre : ((quadTileRoot N ℓ) ^ 2 - 1).re = ((ℓ : ℝ) ^ 2 - 2 * (N : ℝ) - 2) / 2 := by
    rw [(quadTileRoot_sq_sub_one_eq_sub hdisc).1]
    simp only [Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
      sub_zero, Complex.add_re, Complex.natCast_re, Complex.one_re,
      (quadTileRoot_properties hdisc).1]
    ring
  have him : ((quadTileRoot N ℓ) ^ 2 - 1).im =
      ((ℓ : ℝ) * √(4 * (N : ℝ) - (ℓ : ℝ) ^ 2)) / 2 := by
    rw [(quadTileRoot_sq_sub_one_eq_sub hdisc).1]
    simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.add_im, Complex.natCast_im, Complex.one_im, sub_zero,
      (quadTileRoot_properties hdisc).2.1]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  calc ((ℓ : ℝ) ^ 2 - 2 * (N : ℝ) - 2) / 2 * (((ℓ : ℝ) ^ 2 - 2 * (N : ℝ) - 2) / 2) +
        (ℓ : ℝ) * √(4 * (N : ℝ) - (ℓ : ℝ) ^ 2) / 2 *
          ((ℓ : ℝ) * √(4 * (N : ℝ) - (ℓ : ℝ) ^ 2) / 2)
      = (((ℓ : ℝ) ^ 2 - 2 * (N : ℝ) - 2) ^ 2 +
          (ℓ : ℝ) ^ 2 * (√(4 * (N : ℝ) - (ℓ : ℝ) ^ 2)) ^ 2) / 4 := by ring
    _ = (((ℓ : ℝ) ^ 2 - 2 * (N : ℝ) - 2) ^ 2 +
          (ℓ : ℝ) ^ 2 * (4 * (N : ℝ) - (ℓ : ℝ) ^ 2)) / 4 := by rw [Real.sq_sqrt hpos]
    _ = ((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2 := by ring

/-- Modulus formula $\|\lambda_{N, \ell}^2 - 1\| = \sqrt{(N + 1)^2 - \ell^2}$ when
$\ell^2 < 4 N$. -/
theorem norm_quadTileRoot_sq_sub_one {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    ‖(quadTileRoot N ℓ) ^ 2 - 1‖ = √(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) := by
  rw [← norm_quadTileRoot_sq_sub_one_sq hdisc, Real.sqrt_sq (norm_nonneg _)]

/-- **Norm identity for both conjugate roots**: for any root $\lambda \in
\mathbb{C}$ of $\lambda^2 - \ell \lambda + N = 0$ with $\ell^2 < 4 N$,
$\|\lambda^2 - 1\|^2 = (N + 1)^2 - \ell^2$. -/
theorem norm_sq_sub_one_sq_of_quad_root {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ))
    {lam : ℂ} (hroot : lam ^ 2 - (ℓ : ℂ) * lam + (N : ℂ) = 0) :
    ‖lam ^ 2 - 1‖ ^ 2 = ((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2 := by
  rcases (quad_root_eq_quadTileRoot_or_conj hdisc).mp hroot with rfl | rfl
  · exact norm_quadTileRoot_sq_sub_one_sq hdisc
  · have hconj : conj (quadTileRoot N ℓ) ^ 2 - 1 = conj ((quadTileRoot N ℓ) ^ 2 - 1) := by simp
    rw [hconj, Complex.norm_conj]
    exact norm_quadTileRoot_sq_sub_one_sq hdisc

/-- Strict contraction $\|\lambda^{-1}\| < 1$ for any root $\lambda \in \mathbb{C}$ of
$\lambda^2 - \ell\lambda + N = 0$ with $N \ge 2$ and $\ell^2 < 4 N$. -/
theorem norm_inv_lt_one_of_quad_root {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) {lam : ℂ}
    (hroot : lam ^ 2 - (ℓ : ℂ) * lam + (N : ℂ) = 0) : ‖lam⁻¹‖ < 1 := by
  have hlam_norm : ‖lam‖ ^ 2 = (N : ℝ) := by
    rcases (quad_root_eq_quadTileRoot_or_conj hdisc).mp hroot with rfl | rfl
    · exact (quadTileRoot_properties hdisc).2.2.2.2
    · rw [Complex.norm_conj]; exact (quadTileRoot_properties hdisc).2.2.2.2
  rw [norm_inv]
  apply inv_lt_one_of_one_lt₀
  have hsq : (1 : ℝ) ^ 2 < ‖lam‖ ^ 2 := by
    rw [one_pow, hlam_norm]
    exact_mod_cast (show 1 < N by omega)
  nlinarith [norm_nonneg lam]

/-- **Aspect ratio formula for both conjugate roots**:
for $N \ge 2$, $\ell^2 < 4 N$, and any root $\lambda \in \mathbb{C}$ of $\lambda^2 - \ell\lambda +
N = 0$, the $N$-map centered-digit tiling IFS with contraction $a = \lambda^{-1}$ has aspect ratio
$\sqrt{\frac{\sqrt{(N + 1)^2 - \ell^2} - (N - 1)}{\sqrt{(N + 1)^2 - \ell^2} + (N - 1)}}$. -/
theorem measureAspectRatio_of_quad_root {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) {lam : ℂ}
    (hroot : lam ^ 2 - (ℓ : ℂ) * lam + (N : ℂ) = 0) :
    measureAspectRatio
        (ifsSelfSimilarMeasure (s := fun _ : Fin N ↦ (1 : ℂ))
          (norm_inv_lt_one_of_quad_root hN hdisc hroot) (fun _ ↦ norm_one)
          (quadTileCenteredDigits N) (fun _ ↦ true)) =
      √((√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) - ((N : ℝ) - 1)) /
        (√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) + ((N : ℝ) - 1))) := by
  have hlam_norm : ‖lam‖ ^ 2 = (N : ℝ) := by
    rcases (quad_root_eq_quadTileRoot_or_conj hdisc).mp hroot with rfl | rfl
    · exact (quadTileRoot_properties hdisc).2.2.2.2
    · rw [Complex.norm_conj]; exact (quadTileRoot_properties hdisc).2.2.2.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hlam_norm
    linarith
  have ha0 : 0 < ‖lam⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hlam0)
  rw [measureAspectRatio_of_rot_one ha0 (norm_inv_lt_one_of_quad_root hN hdisc hroot)
    (fun _ ↦ norm_one) (fun _ ↦ rfl) (sum_quadTileCenteredDigits hN)
    (exists_quadTileCenteredDigits_ne_zero hN) (fun _ ↦ rfl),
    digitAnisotropy_quadTileCenteredDigits hN, mul_one]
  have h1a : ‖1 - (lam⁻¹) ^ 2‖ = √(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) / (N : ℝ) := by
    have hrew : (1 : ℂ) - (lam⁻¹) ^ 2 = (lam ^ 2 - 1) / lam ^ 2 := by
      field_simp
    rw [hrew, norm_div, norm_pow, hlam_norm, ← norm_sq_sub_one_sq_of_quad_root hdisc hroot,
      Real.sqrt_sq (norm_nonneg _)]
  have h1norm : 1 - ‖lam⁻¹‖ ^ 2 = ((N : ℝ) - 1) / (N : ℝ) := by
    rw [norm_inv, inv_pow, hlam_norm]
    field_simp
  rw [h1a, h1norm]
  congr 1
  field_simp

/-- **Aspect ratio formula**: for $N \ge 2$ and
$\ell^2 < 4 N$, the geometric aspect ratio of `Papers.arxiv_2604_05010.quadTileMeasure` equals
$\sqrt{\frac{\sqrt{(N + 1)^2 - \ell^2} - (N - 1)}{\sqrt{(N + 1)^2 - \ell^2} + (N - 1)}}$. -/
theorem measureAspectRatio_quadTileMeasure {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    measureAspectRatio (quadTileMeasure hN hdisc) =
      √((√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) - ((N : ℝ) - 1)) /
        (√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) + ((N : ℝ) - 1))) := by
  have : NeZero N := ⟨by omega⟩
  rw [quadTileMeasure_eq_ifsSelfSimilarMeasure]
  exact measureAspectRatio_of_quad_root hN hdisc (quadTileRoot_properties hdisc).2.2.2.1

/-- Squared aspect ratio form of `Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure`. -/
theorem sq_measureAspectRatio_quadTileMeasure {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    (measureAspectRatio (quadTileMeasure hN hdisc)) ^ 2 =
      (√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) - ((N : ℝ) - 1)) /
        (√(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) + ((N : ℝ) - 1)) := by
  have hdiff : ((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2 > ((N : ℝ) - 1) ^ 2 := by
    have : (ℓ : ℝ) ^ 2 < 4 * (N : ℝ) := by exact_mod_cast hdisc
    linarith
  have hNm1 : 0 ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hS : (N : ℝ) - 1 < √(((N : ℝ) + 1) ^ 2 - (ℓ : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq hNm1]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
  rw [measureAspectRatio_quadTileMeasure hN hdisc,
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]

/-- Complex second moment identity $\omega_{N, \ell} = \sigma^2 / (\lambda_{N, \ell}^2 - 1)$ for the
$\lambda_{N, \ell}$ tiling IFS. -/
theorem quadTileSecondMoment_eq_div {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileSecondMoment hN hdisc =
      (digitVariance (quadTileCenteredDigits N) : ℂ) / ((quadTileRoot N ℓ) ^ 2 - 1) := by
  have : NeZero N := ⟨by omega⟩
  have hlam0 : quadTileRoot N ℓ ≠ 0 := quadTileRoot_ne_zero hN hdisc
  have hlam_sq_ne : (quadTileRoot N ℓ) ^ 2 - 1 ≠ 0 := by
    intro h0
    have hnorm := norm_quadTileRoot_sq_sub_one_sq hdisc
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    have hdisc_real : (ℓ : ℝ) ^ 2 < 4 * (N : ℝ) := by exact_mod_cast hdisc
    have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  rw [quadTileSecondMoment_eq_ifsSecondMoment,
    ifsSecondMoment_of_rot_one (norm_inv_quadTileRoot_lt_one hN hdisc) (fun _ ↦ norm_one)
      (fun _ ↦ rfl) (sum_quadTileCenteredDigits hN) (fun _ ↦ rfl),
    algebraicVariance_quadTileCenteredDigits]
  field_simp

/-- Alias of `Papers.arxiv_2604_05010.quadTileSecondMoment_eq_div` directly on
`Papers.arxiv_2604_05010.ifsSecondMoment` under
`[NeZero N]`. -/
theorem ifsSecondMoment_quadTile {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    ifsSecondMoment (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
        (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true) =
      (digitVariance (quadTileCenteredDigits N) : ℂ) / ((quadTileRoot N ℓ) ^ 2 - 1) :=
  quadTileSecondMoment_eq_div hN hdisc

private lemma arg_quadTileSecondMoment_eq_arg_inv {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    Complex.arg (quadTileSecondMoment hN hdisc) =
      Complex.arg (((quadTileRoot N ℓ) ^ 2 - 1)⁻¹) := by
  rw [quadTileSecondMoment_eq_div hN hdisc, div_eq_mul_inv,
    Complex.arg_real_mul _ (digitVariance_quadTileCenteredDigits_pos hN)]

/-- **Repaired exact real angle formula**: for $N \ge 2$ and
$1 \le \ell$ ($\ell > 0$, $\ell^2 < 4 N$), the principal-axis angle satisfies exact real equality
$\psi_{N, \ell} = -\frac{1}{2}\arg(\lambda_{N, \ell}^2 - 1)$. -/
theorem quadTileMajorAxisAngle_of_pos {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ} (hℓ : 0 < ℓ)
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    quadTileMajorAxisAngle hN hdisc = -Complex.arg ((quadTileRoot N ℓ) ^ 2 - 1) / 2 := by
  have him_pos : 0 < ((quadTileRoot N ℓ) ^ 2 - 1).im := by
    rw [(quadTileRoot_sq_sub_one_eq_sub hdisc).1]
    simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.add_im, Complex.natCast_im, Complex.one_im, sub_zero,
      (quadTileRoot_properties hdisc).2.1]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Int.cast_pos.mpr hℓ
    have hrad_pos : 0 < 4 * (N : ℝ) - (ℓ : ℝ) ^ 2 := by
      have : (ℓ : ℝ) ^ 2 < 4 * (N : ℝ) := by exact_mod_cast hdisc
      linarith
    have hsqrt_pos : 0 < √(4 * (N : ℝ) - (ℓ : ℝ) ^ 2) := Real.sqrt_pos.mpr hrad_pos
    positivity
  have hnot_pi : Complex.arg ((quadTileRoot N ℓ) ^ 2 - 1) ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff]
    rintro ⟨_, him0⟩
    exact him_pos.ne' him0
  rw [quadTileMajorAxisAngle_def, arg_quadTileSecondMoment_eq_arg_inv hN hdisc, Complex.arg_inv]
  simp only [hnot_pi, ↓reduceIte]

/-- Direct `Papers.arxiv_2604_05010.ifsMajorAxisAngle` form of
`Papers.arxiv_2604_05010.quadTileMajorAxisAngle_of_pos` under
`[NeZero N]`. -/
theorem ifsMajorAxisAngle_quadTile_of_pos {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ℓ : ℤ} (hℓ : 0 < ℓ)
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    ifsMajorAxisAngle (s := fun _ : Fin N ↦ (1 : ℂ)) (norm_inv_quadTileRoot_lt_one hN hdisc)
        (fun _ ↦ norm_one) (quadTileCenteredDigits N) (fun _ ↦ true) =
      -Complex.arg ((quadTileRoot N ℓ) ^ 2 - 1) / 2 :=
  quadTileMajorAxisAngle_of_pos hN hℓ hdisc

/-- **Unconditional $\mathbb{R}/2\pi\mathbb{Z}$ orientation law**: for all
$N \ge 2$ and $\ell \in \mathbb{Z}$ with $\ell^2 < 4 N$ (including the boundary $\ell = 0$),
$2\psi_{N, \ell} \equiv -\arg(\lambda_{N, \ell}^2 - 1) \pmod{2\pi}$. -/
theorem two_mul_quadTileMajorAxisAngle_coe_angle {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    ((2 * quadTileMajorAxisAngle hN hdisc : ℝ) : Real.Angle) =
      ((-Complex.arg ((quadTileRoot N ℓ) ^ 2 - 1) : ℝ) : Real.Angle) := by
  have h2ψ : 2 * quadTileMajorAxisAngle hN hdisc = Complex.arg (quadTileSecondMoment hN hdisc) := by
    rw [quadTileMajorAxisAngle_def]
    ring
  rw [h2ψ, arg_quadTileSecondMoment_eq_arg_inv hN hdisc, Complex.arg_inv_coe_angle,
    Real.Angle.coe_neg]

/-- **Unconditional unit principal-eigenvector property of $-\frac{1}{2}\arg(\lambda^2 - 1)$**: for
all $N \ge 2$ and $\ell \in \mathbb{Z}$ with $\ell^2 < 4 N$ (including $\ell = 0$), the unit vector
$(\cos\theta, \sin\theta)$ with $\theta = -\frac{1}{2}\arg(\lambda_{N, \ell}^2 - 1)$ is an
eigenvector of `Papers.arxiv_2604_05010.complexCovMatrix` for
`Papers.arxiv_2604_05010.covMaxEigenval`. -/
theorem mulVec_complexCovMatrix_quadTile_neg_arg_div_two {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    let μ := quadTileMeasure hN hdisc
    let θ := -Complex.arg ((quadTileRoot N ℓ) ^ 2 - 1) / 2
    ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 ∧
      complexCovMatrix μ *ᵥ ![Real.cos θ, Real.sin θ] =
        covMaxEigenval μ • ![Real.cos θ, Real.sin θ] := by
  have : NeZero N := ⟨by omega⟩
  intro μ θ
  have hunit : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  refine ⟨hunit, ?_⟩
  set ψ := quadTileMajorAxisAngle hN hdisc
  have heig : complexCovMatrix μ *ᵥ ![Real.cos ψ, Real.sin ψ] =
      covMaxEigenval μ • ![Real.cos ψ, Real.sin ψ] := by
    simpa only [μ, ψ, quadTileMeasure_eq_ifsSelfSimilarMeasure,
      quadTileMajorAxisAngle_eq_ifsMajorAxisAngle] using
      mulVec_complexCovMatrix_ifsMajorAxisAngle (s := fun _ : Fin N ↦ (1 : ℂ))
        (norm_inv_quadTileRoot_lt_one hN hdisc) (fun _ ↦ norm_one)
        (sum_quadTileCenteredDigits hN) (fun _ ↦ true)
  by_cases hpi : Complex.arg ((quadTileRoot N ℓ) ^ 2 - 1) = Real.pi
  · have hψ : ψ = Real.pi / 2 := by
      change quadTileMajorAxisAngle hN hdisc = Real.pi / 2
      rw [quadTileMajorAxisAngle_def, arg_quadTileSecondMoment_eq_arg_inv hN hdisc,
        Complex.arg_inv]
      simp only [hpi, ↓reduceIte]
    have hθ : θ = ψ - Real.pi := by
      dsimp [θ]
      rw [hpi, hψ]
      ring
    have hvec : ![Real.cos θ, Real.sin θ] = -![Real.cos ψ, Real.sin ψ] := by
      rw [hθ, Real.cos_sub_pi, Real.sin_sub_pi]
      ext i
      fin_cases i <;> rfl
    rw [hvec, Matrix.mulVec_neg, heig, smul_neg]
  · have hθ_eq : θ = ψ := by
      change -Complex.arg ((quadTileRoot N ℓ) ^ 2 - 1) / 2 = quadTileMajorAxisAngle hN hdisc
      rw [quadTileMajorAxisAngle_def, arg_quadTileSecondMoment_eq_arg_inv hN hdisc,
        Complex.arg_inv]
      simp only [hpi, ↓reduceIte]
    rwa [hθ_eq]

/-- **Principal-branch evaluation at the boundary $(N, \ell) = (2, 0)$**: under
$\arg : \mathbb{C} \to (-\pi, \pi]$, $\psi_{2, 0} = +\pi / 2$ whereas
$-\frac{1}{2}\arg(\lambda_{2, 0}^2 - 1) = -\pi / 2$, differing by $\pi$ along the negative real
branch cut. -/
theorem ifsMajorAxisAngle_quadTile_two_zero_ne :
    let hN : 2 ≤ 2 := le_rfl
    let hdisc : (0 : ℤ) ^ 2 < 4 * (2 : ℤ) := by decide
    let ψ := ifsMajorAxisAngle (s := fun _ : Fin 2 ↦ (1 : ℂ))
      (norm_inv_quadTileRoot_lt_one hN hdisc) (fun _ ↦ norm_one) (quadTileCenteredDigits 2)
      (fun _ ↦ true)
    ψ = Real.pi / 2 ∧
      -Complex.arg ((quadTileRoot 2 0) ^ 2 - 1) / 2 = -Real.pi / 2 ∧
      ψ ≠ -Complex.arg ((quadTileRoot 2 0) ^ 2 - 1) / 2 := by
  intro hN hdisc ψ
  have hsq : (quadTileRoot 2 0) ^ 2 - 1 = ((-3 : ℝ) : ℂ) := by
    rw [quadTileRoot_sq_sub_one hdisc]
    push_cast
    norm_num
  have harg : Complex.arg ((quadTileRoot 2 0) ^ 2 - 1) = Real.pi := by
    rw [hsq]
    exact Complex.arg_ofReal_of_neg (by norm_num)
  have hψ : ψ = Real.pi / 2 := by
    change quadTileMajorAxisAngle hN hdisc = Real.pi / 2
    rw [quadTileMajorAxisAngle_def, arg_quadTileSecondMoment_eq_arg_inv hN hdisc, Complex.arg_inv]
    simp only [harg, ↓reduceIte]
  have hrhs : -Complex.arg ((quadTileRoot 2 0) ^ 2 - 1) / 2 = -Real.pi / 2 := by
    rw [harg]
  refine ⟨hψ, hrhs, ?_⟩
  rw [hψ, hrhs]
  linarith [Real.pi_pos]

end PropositionFamilyN

section SubfamilyEllTwoAndMetallicOrientation

open scoped Real

/-- **Root formula**: $\lambda_{N, 2} = 1 + i\sqrt{N - 1}$. -/
theorem quadTileRoot_two (N : ℕ) :
    quadTileRoot N 2 = 1 + Complex.I * √((N : ℝ) - 1) := by
  have hrad : √(4 * (N : ℝ) - ((2 : ℤ) : ℝ) ^ 2) = 2 * √((N : ℝ) - 1) := by
    rw [show 4 * (N : ℝ) - ((2 : ℤ) : ℝ) ^ 2 = (2 : ℝ) ^ 2 * ((N : ℝ) - 1) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [quadTileRoot_def, hrad]
  push_cast
  ring

/-- **Aspect ratio simplification**: for $N \ge 2$ and $\ell = 2$,
$\mathrm{AR}_{N, 2} = \frac{\sqrt{N + 3} - \sqrt{N - 1}}{2}$. -/
theorem measureAspectRatio_quadTileMeasure_two {N : ℕ} (hN : 2 ≤ N) :
    measureAspectRatio (quadTileMeasure (ℓ := 2) hN (by omega)) =
      (√((N : ℝ) + 3) - √((N : ℝ) - 1)) / 2 := by
  rw [measureAspectRatio_quadTileMeasure hN (ℓ := 2) (by omega)]
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set u : ℝ := √((N : ℝ) - 1)
  set v : ℝ := √((N : ℝ) + 3)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = (N : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = (N : ℝ) + 3 := Real.sq_sqrt (by linarith)
  have huv_lt : u ≤ v := Real.sqrt_le_sqrt (by linarith)
  have hrad : √(((N : ℝ) + 1) ^ 2 - ((2 : ℤ) : ℝ) ^ 2) = u * v := by
    rw [show ((N : ℝ) + 1) ^ 2 - ((2 : ℤ) : ℝ) ^ 2 = ((N : ℝ) - 1) * ((N : ℝ) + 3) by
        push_cast; ring,
      Real.sqrt_mul (by linarith)]
  have hquot : (u * v - ((N : ℝ) - 1)) / (u * v + ((N : ℝ) - 1)) = ((v - u) / 2) ^ 2 := by
    rw [← hu_sq]
    have hden2 : v + u ≠ 0 := by positivity
    have h1 : (u * v - u ^ 2) / (u * v + u ^ 2) = (v - u) / (v + u) := by
      calc (u * v - u ^ 2) / (u * v + u ^ 2)
          = (u * (v - u)) / (u * (v + u)) := by ring_nf
        _ = (v - u) / (v + u) := mul_div_mul_left _ _ hu_pos.ne'
    rw [h1, div_eq_iff hden2]
    calc v - u
        = (v - u) * ((v ^ 2 - u ^ 2) / 4) := by rw [hv_sq, hu_sq]; ring
      _ = ((v - u) / 2) ^ 2 * (v + u) := by ring
  rw [hrad, hquot, Real.sqrt_sq (by linarith)]

private lemma quadTileRoot_two_sq_sub_one_re_im {N : ℕ} (hN : 2 ≤ N) :
    ((quadTileRoot N 2) ^ 2 - 1).re = -(√((N : ℝ) - 1) ^ 2) ∧
      ((quadTileRoot N 2) ^ 2 - 1).im = 2 * √((N : ℝ) - 1) := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (quadTileRoot N 2) ^ 2 - 1 =
      ((1 - (N : ℝ) : ℝ) : ℂ) + ((2 * √((N : ℝ) - 1) : ℝ) : ℂ) * Complex.I := by
    rw [quadTileRoot_two N]
    have hsq : (√((N : ℝ) - 1) : ℂ) ^ 2 = ((N : ℝ) - 1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast
      rfl
    calc (1 + Complex.I * (√((N : ℝ) - 1) : ℂ)) ^ 2 - 1
        = Complex.I ^ 2 * (√((N : ℝ) - 1) : ℂ) ^ 2 +
            2 * (√((N : ℝ) - 1) : ℂ) * Complex.I := by ring
      _ = ((1 - (N : ℝ) : ℝ) : ℂ) + ((2 * √((N : ℝ) - 1) : ℝ) : ℂ) * Complex.I := by
            rw [Complex.I_sq, hsq]
            push_cast
            ring
  refine ⟨?_, ?_⟩
  · rw [hz, Real.sq_sqrt (by linarith)]
    simp
  · rw [hz]
    simp

/-- Strict enclosure $-\pi/2 < \psi_{N, 2} < -\pi/4$ of the principal-axis angle in the $\ell = 2$
sub-family ($N \ge 2$). -/
theorem quadTileMajorAxisAngle_two_mem_Ioo {N : ℕ} (hN : 2 ≤ N) :
    -Real.pi / 2 < quadTileMajorAxisAngle (ℓ := 2) hN (by omega) ∧
      quadTileMajorAxisAngle (ℓ := 2) hN (by omega) < -Real.pi / 4 := by
  have hψ_eq := quadTileMajorAxisAngle_of_pos (ℓ := 2) hN (by decide) (by omega)
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hz_re, hz_im⟩ := quadTileRoot_two_sq_sub_one_re_im hN
  have him_pos : 0 < ((quadTileRoot N 2) ^ 2 - 1).im := by
    rw [hz_im]
    exact mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
  have hre_neg : ((quadTileRoot N 2) ^ 2 - 1).re < 0 := by
    rw [hz_re, Real.sq_sqrt (by linarith)]
    linarith
  have harg_lt_pi : Complex.arg ((quadTileRoot N 2) ^ 2 - 1) < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
  have hpi2_lt_arg : Real.pi / 2 < Complex.arg ((quadTileRoot N 2) ^ 2 - 1) := by
    by_contra hle
    push Not at hle
    rcases Complex.arg_le_pi_div_two_iff.mp hle with hre0 | him0
    · linarith
    · linarith
  rw [hψ_eq]
  constructor <;> linarith

/-- Double-angle tangent formula $\tan(2\psi_{N, 2}) = 2 / \sqrt{N - 1}$ in the $\ell = 2$
sub-family ($N \ge 2$). -/
theorem tan_two_mul_quadTileMajorAxisAngle_two {N : ℕ} (hN : 2 ≤ N) :
    Real.tan (2 * quadTileMajorAxisAngle (ℓ := 2) hN (by omega)) = 2 / √((N : ℝ) - 1) := by
  have hψ_eq := quadTileMajorAxisAngle_of_pos (ℓ := 2) hN (by decide) (by omega)
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hz_re, hz_im⟩ := quadTileRoot_two_sq_sub_one_re_im hN
  set u : ℝ := √((N : ℝ) - 1)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have h2ψ : 2 * quadTileMajorAxisAngle (ℓ := 2) hN (by omega) =
      -Complex.arg ((quadTileRoot N 2) ^ 2 - 1) := by
    rw [hψ_eq]
    ring
  rw [h2ψ, Real.tan_neg, Complex.tan_arg, hz_im, hz_re]
  calc -((2 * u) / -(u ^ 2))
      = (u * 2) / (u * u) := by ring
    _ = 2 / u := mul_div_mul_left 2 u hu_pos.ne'

/-- **Quadratic equation for $\tan\psi$**: for $N \ge 2$ and $\ell = 2$,
$(\tan\psi_{N, 2})^2 + \sqrt{N - 1}\,\tan\psi_{N, 2} - 1 = 0$. -/
theorem tan_quadTileMajorAxisAngle_two_quadratic {N : ℕ} (hN : 2 ≤ N) :
    let ψ := quadTileMajorAxisAngle (ℓ := 2) hN (by omega)
    (Real.tan ψ) ^ 2 + √((N : ℝ) - 1) * Real.tan ψ - 1 = 0 := by
  intro ψ
  obtain ⟨hψ_lo, hψ_hi⟩ := quadTileMajorAxisAngle_two_mem_Ioo hN
  have hcos_pos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hψ_eq : ψ = -Complex.arg ((quadTileRoot N 2) ^ 2 - 1) / 2 :=
    quadTileMajorAxisAngle_of_pos (ℓ := 2) hN (by decide) (by omega)
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hz_re, hz_im⟩ := quadTileRoot_two_sq_sub_one_re_im hN
  set u : ℝ := √((N : ℝ) - 1)
  have hz_ne : (quadTileRoot N 2) ^ 2 - 1 ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    rw [hz_re, Real.sq_sqrt (by linarith), Complex.zero_re] at this
    linarith
  have h2ψ : 2 * ψ = -Complex.arg ((quadTileRoot N 2) ^ 2 - 1) := by rw [hψ_eq]; ring
  have hrel : u * Real.sin (2 * ψ) - 2 * Real.cos (2 * ψ) = 0 := by
    rw [h2ψ, Real.sin_neg, Real.cos_neg, Complex.sin_arg, Complex.cos_arg hz_ne, hz_im, hz_re]
    ring
  rw [Real.sin_two_mul, Real.cos_two_mul'] at hrel
  have hc0 : Real.cos ψ ≠ 0 := hcos_pos.ne'
  rw [Real.tan_eq_sin_div_cos]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc0))
  calc 2 * Real.cos ψ ^ 2 * ((Real.sin ψ / Real.cos ψ) ^ 2 + u * (Real.sin ψ / Real.cos ψ) - 1)
      = u * (2 * Real.sin ψ * Real.cos ψ) - 2 * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) := by
          field_simp
          ring
    _ = 0 := hrel
    _ = 2 * Real.cos ψ ^ 2 * 0 := by ring

/-- For $N = m^2 + 1$ ($m \ge 1$) and $\ell = 2$, the aspect ratio equals the reciprocal metallic
ratio $\mu_m^{-1}$. -/
theorem measureAspectRatio_quadTileMeasure_sq_add_one_two {m : ℕ} (hm : 1 ≤ m) :
    let hN : 2 ≤ m ^ 2 + 1 := by nlinarith
    measureAspectRatio (quadTileMeasure (ℓ := 2) hN (by omega)) = (Real.metallicRatio m)⁻¹ := by
  intro hN
  rw [measureAspectRatio_quadTileMeasure_two hN, Real.inv_metallicRatio]
  have h1 : √(((m ^ 2 + 1 : ℕ) : ℝ) + 3) = √((m : ℝ) ^ 2 + 4) := by push_cast; ring_nf
  have h2 : √(((m ^ 2 + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by
    rw [show ((m ^ 2 + 1 : ℕ) : ℝ) - 1 = (m : ℝ) ^ 2 by push_cast; ring,
      Real.sqrt_sq m.cast_nonneg]
  rw [h1, h2]

/-- **Metallic tangent equation**: for $N = m^2 + 1$ ($m \ge 1$) and $\ell = 2$,
$(\tan\psi)^2 + m\tan\psi - 1 = 0$ and $\tan\psi \in \{\mu_m^{-1}, -\mu_m\}$. -/
theorem tan_ifsMajorAxisAngle_quadTile_sq_add_one_quadratic {m : ℕ} (hm : 1 ≤ m) :
    let hN : 2 ≤ m ^ 2 + 1 := by nlinarith
    let ψ := ifsMajorAxisAngle (s := fun _ : Fin (m ^ 2 + 1) ↦ (1 : ℂ))
      (norm_inv_quadTileRoot_lt_one (ℓ := 2) hN (by omega)) (fun _ ↦ norm_one)
      (quadTileCenteredDigits (m ^ 2 + 1)) (fun _ ↦ true)
    (Real.tan ψ) ^ 2 + (m : ℝ) * Real.tan ψ - 1 = 0 ∧
      Real.tan ψ ∈ ({(Real.metallicRatio m)⁻¹, -Real.metallicRatio m} : Set ℝ) := by
  intro hN ψ
  have hq : (Real.tan ψ) ^ 2 + √(((m ^ 2 + 1 : ℕ) : ℝ) - 1) * Real.tan ψ - 1 = 0 :=
    tan_quadTileMajorAxisAngle_two_quadratic hN
  have hm_sqrt : √(((m ^ 2 + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by
    rw [show ((m ^ 2 + 1 : ℕ) : ℝ) - 1 = (m : ℝ) ^ 2 by push_cast; ring,
      Real.sqrt_sq m.cast_nonneg]
  rw [hm_sqrt] at hq
  exact ⟨hq, (Real.sq_add_mul_sub_one_eq_zero_iff m (Real.tan ψ)).mp hq⟩

/-- **Sign-fixed metallic tangent**: for $N = m^2 + 1$ ($m \ge 1$) and
$\ell = 2$, $\tan\psi = -\mu_m$. -/
theorem tan_ifsMajorAxisAngle_quadTile_sq_add_one {m : ℕ} (hm : 1 ≤ m) :
    let hN : 2 ≤ m ^ 2 + 1 := by nlinarith
    let ψ := ifsMajorAxisAngle (s := fun _ : Fin (m ^ 2 + 1) ↦ (1 : ℂ))
      (norm_inv_quadTileRoot_lt_one (ℓ := 2) hN (by omega)) (fun _ ↦ norm_one)
      (quadTileCenteredDigits (m ^ 2 + 1)) (fun _ ↦ true)
    Real.tan ψ = -Real.metallicRatio m := by
  intro hN ψ
  obtain ⟨_, hmem⟩ := tan_ifsMajorAxisAngle_quadTile_sq_add_one_quadratic hm
  obtain ⟨hψ_lo, hψ_hi⟩ : -Real.pi / 2 < ψ ∧ ψ < -Real.pi / 4 :=
    quadTileMajorAxisAngle_two_mem_Ioo hN
  have hsin_neg : Real.sin ψ < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have htan_neg : Real.tan ψ < 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_neg_of_neg_of_pos hsin_neg hcos_pos
  rcases Set.mem_insert_iff.mp hmem with hpos_root | hneg_root
  · linarith [Real.inv_metallicRatio_pos m]
  · exact Set.mem_singleton_iff.mp hneg_root

/-- **Exact metallic orientation angle**: for $N = m^2 + 1$ ($m \ge 1$) and
$\ell = 2$, $\psi = -\arctan(\mu_m)$. -/
theorem ifsMajorAxisAngle_quadTile_sq_add_one {m : ℕ} (hm : 1 ≤ m) :
    let hN : 2 ≤ m ^ 2 + 1 := by nlinarith
    let ψ := ifsMajorAxisAngle (s := fun _ : Fin (m ^ 2 + 1) ↦ (1 : ℂ))
      (norm_inv_quadTileRoot_lt_one (ℓ := 2) hN (by omega)) (fun _ ↦ norm_one)
      (quadTileCenteredDigits (m ^ 2 + 1)) (fun _ ↦ true)
    ψ = -Real.arctan (Real.metallicRatio m) := by
  intro hN ψ
  obtain ⟨hψ_lo, hψ_hi⟩ : -Real.pi / 2 < ψ ∧ ψ < -Real.pi / 4 :=
    quadTileMajorAxisAngle_two_mem_Ioo hN
  have htan := tan_ifsMajorAxisAngle_quadTile_sq_add_one hm
  dsimp only at htan
  rw [← Real.arctan_tan (by linarith : -(Real.pi / 2) < ψ)
    (by linarith [Real.pi_pos] : ψ < Real.pi / 2), htan, Real.arctan_neg]

/-- Specialization of `Papers.arxiv_2604_05010.tan_ifsMajorAxisAngle_quadTile_sq_add_one` at $m =
1$ ($N = 2$,
Twin Dragon): $\tan\psi_{2, 2} = -\varphi$. -/
theorem tan_ifsMajorAxisAngle_quadTile_two_two :
    let ψ := ifsMajorAxisAngle (s := fun _ : Fin 2 ↦ (1 : ℂ))
      (norm_inv_quadTileRoot_lt_one (le_rfl : 2 ≤ 2) (by decide : (2 : ℤ) ^ 2 < 4 * 2))
      (fun _ ↦ norm_one) (quadTileCenteredDigits 2) (fun _ ↦ true)
    Real.tan ψ = -Real.goldenRatio := by
  simpa [Real.metallicRatio_one] using tan_ifsMajorAxisAngle_quadTile_sq_add_one (le_rfl : 1 ≤ 1)

/-- Specialization of `Papers.arxiv_2604_05010.tan_ifsMajorAxisAngle_quadTile_sq_add_one` at $m =
2$ ($N = 5$):
$\tan\psi_{5, 2} = -(1 + \sqrt{2})$. -/
theorem tan_ifsMajorAxisAngle_quadTile_five_two :
    let ψ := ifsMajorAxisAngle (s := fun _ : Fin 5 ↦ (1 : ℂ))
      (norm_inv_quadTileRoot_lt_one (by decide : 2 ≤ 5) (by decide : (2 : ℤ) ^ 2 < 4 * 5))
      (fun _ ↦ norm_one) (quadTileCenteredDigits 5) (fun _ ↦ true)
    Real.tan ψ = -(1 + √2) := by
  simpa [Real.metallicRatio_two] using tan_ifsMajorAxisAngle_quadTile_sq_add_one (by decide : 1 ≤ 2)

end SubfamilyEllTwoAndMetallicOrientation

end Papers.arxiv_2604_05010
