module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario J. Bencomo, Joseph Igot, Emma
   Maltes, "Superconvergence of Centered Finite Difference Approximations", arXiv:2609.15831
   (staged source dated 2026-02-07; published 2026-09-14), https://arxiv.org/abs/2609.15831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Asymptotic Notation and Vandermonde Matrices for Centered Finite Differences

This module formalizes Appendices A and B of Bencomo–Igot–Maltes
(`arXiv:2609.15831`, `main.tex`, lines 1050–1202), together with
the row-replacement nonvanishing criterion used in Section 2 to show exact convergence orders of
centered finite difference approximations:

1. **Asymptotic notation at `0⁺` (Appendix A)**: right-neighborhood characterizations of
   `f =O[𝓝[>] (0 : ℝ)] g` and `f =Θ[𝓝[>] (0 : ℝ)] g`, the dominant-term Big-Theta criterion for
   `E(h) = |K₁ h^r + K₂(h) h^{r+s}|` with bounded remainder coefficient `K₂`, its natural-exponent
   specialization, and a general `IsLittleO` perturbation criterion.
2. **Square and generalized Vandermonde matrices (Appendix B)**: the paper's transposed convention
   `vanderMatrix x = (Matrix.vandermonde x)ᵀ` and rectangular generalized Vandermonde matrix
   `genVanderMatrix x z`, determinant and invertibility (`IsUnit`) criteria reusing
   `Matrix.det_vandermonde_ne_zero_iff` and `Matrix.det_genVandermonde_ne_zero`, row-replaced
   exponent tuples `replacedGenVanderExponents`, and the resulting nonvanishing dot-product
   criterion `dotProduct_pow_ne_zero_of_genVanderMatrix`.

## Main declarations

* `Papers.arxiv_2609_15831.isBigO_nhdsGT_iff`, `Papers.arxiv_2609_15831.isTheta_nhdsGT_iff`,
  `Papers.arxiv_2609_15831.isTheta_rpow_of_bounded_rem` ,
  `Papers.arxiv_2609_15831.isTheta_pow_of_bounded_rem` ,
  `Papers.arxiv_2609_15831.isTheta_abs_add_isLittleO_pow`
* `Papers.arxiv_2609_15831.rectVanderMatrix`, `Papers.arxiv_2609_15831.rectVanderMatrix_def`,
  `Papers.arxiv_2609_15831.rectVanderMatrix_apply` , `Papers.arxiv_2609_15831.vanderMatrix` ,
  `Papers.arxiv_2609_15831.vanderMatrix_def` ,
  `Papers.arxiv_2609_15831.vanderMatrix_apply` ,
  `Papers.arxiv_2609_15831.vanderMatrix_eq_rectVanderMatrix` ,
  `Papers.arxiv_2609_15831.det_vanderMatrix` ,
  `Papers.arxiv_2609_15831.vanderMatrix_det_ne_zero_iff` ,
  `Papers.arxiv_2609_15831.isUnit_vanderMatrix_iff`
* `Papers.arxiv_2609_15831.genVanderMatrix`, `Papers.arxiv_2609_15831.genVanderMatrix_def`,
  `Papers.arxiv_2609_15831.genVanderMatrix_apply` ,
  `Papers.arxiv_2609_15831.rectVanderMatrix_eq_genVanderMatrix` ,
  `Papers.arxiv_2609_15831.genVanderMatrix_eq_transpose`,
  `Papers.arxiv_2609_15831.det_genVandermonde_ne_zero` ,
  `Papers.arxiv_2609_15831.isUnit_genVanderMatrix`
* `Papers.arxiv_2609_15831.replacedGenVanderExponents` ,
  `Papers.arxiv_2609_15831.replacedGenVanderExponents_def` ,
  `Papers.arxiv_2609_15831.replacedGenVanderExponents_apply` ,
  `Papers.arxiv_2609_15831.strictMono_replacedGenVanderExponents` ,
  `Papers.arxiv_2609_15831.isUnit_replacedGenVanderMatrix`,
  `Papers.arxiv_2609_15831.dotProduct_pow_ne_zero_of_genVanderMatrix`

## Source correspondence

* Appendix A  (`main.tex`, lines 1050–1149):
  -  -> `Papers.arxiv_2609_15831.isBigO_nhdsGT_iff`
  -  -> `Papers.arxiv_2609_15831.isTheta_nhdsGT_iff`
  -  -> `Papers.arxiv_2609_15831.isTheta_rpow_of_bounded_rem`,
    `Papers.arxiv_2609_15831.isTheta_pow_of_bounded_rem` ,
    `Papers.arxiv_2609_15831.isTheta_abs_add_isLittleO_pow`
* Appendix B  (`main.tex`, lines 1152–1202) and
  Section 2 (, lines 579–600):
  -  -> `Papers.arxiv_2609_15831.rectVanderMatrix` ,
    `Papers.arxiv_2609_15831.vanderMatrix` ,
    `Papers.arxiv_2609_15831.vanderMatrix_eq_rectVanderMatrix` ,
    `Papers.arxiv_2609_15831.rectVanderMatrix_eq_genVanderMatrix`
  - Unlabelled square Vandermonde lemma (lines 1167–1173) ->
    `Papers.arxiv_2609_15831.det_vanderMatrix` ,
    `Papers.arxiv_2609_15831.vanderMatrix_det_ne_zero_iff` ,
    `Papers.arxiv_2609_15831.isUnit_vanderMatrix_iff`
  -  -> `Papers.arxiv_2609_15831.genVanderMatrix`,
    `Papers.arxiv_2609_15831.genVanderMatrix_eq_transpose`
  -  -> `Papers.arxiv_2609_15831.det_genVandermonde_ne_zero`,
    `Papers.arxiv_2609_15831.isUnit_genVanderMatrix`
  - Generalized Vandermonde row-replacement argument (, lines 579–600) ->
    `Papers.arxiv_2609_15831.replacedGenVanderExponents` ,
    `Papers.arxiv_2609_15831.strictMono_replacedGenVanderExponents` ,
    `Papers.arxiv_2609_15831.isUnit_replacedGenVanderMatrix`,
    `Papers.arxiv_2609_15831.dotProduct_pow_ne_zero_of_genVanderMatrix`

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter
open scoped Matrix Topology

namespace Papers.arxiv_2609_15831

section Asymptotics

/-- Characterization of `f =O[𝓝[>] (0 : ℝ)] g` on right neighborhoods `(0, a)`: there exist
positive constants `C > 0` and `a > 0` such that `|f h| ≤ C * |g h|` for all `h ∈ (0, a)`. -/
theorem isBigO_nhdsGT_iff {f g : ℝ → ℝ} :
    f =O[𝓝[>] (0 : ℝ)] g ↔
      ∃ C > 0, ∃ a > 0, ∀ h ∈ Set.Ioo (0 : ℝ) a, |f h| ≤ C * |g h| := by
  simp only [Asymptotics.isBigO_iff', (nhdsGT_basis (0 : ℝ)).eventually_iff,
    Real.norm_eq_abs]

/-- Characterization of `f =Θ[𝓝[>] (0 : ℝ)] g` on right neighborhoods `(0, a)`: there exist
positive constants `c₁ > 0`, `c₂ > 0`, and `a > 0` such that
`c₁ * |g h| ≤ |f h| ∧ |f h| ≤ c₂ * |g h|` for all `h ∈ (0, a)`. -/
theorem isTheta_nhdsGT_iff {f g : ℝ → ℝ} :
    f =Θ[𝓝[>] (0 : ℝ)] g ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ a > 0,
        ∀ h ∈ Set.Ioo (0 : ℝ) a, c₁ * |g h| ≤ |f h| ∧ |f h| ≤ c₂ * |g h| := by
  constructor
  · rintro ⟨hfg, hgf⟩
    obtain ⟨c₂, hc₂, a₂, ha₂, h₂⟩ := isBigO_nhdsGT_iff.mp hfg
    obtain ⟨C₁, hC₁, a₁, ha₁, h₁⟩ := isBigO_nhdsGT_iff.mp hgf
    refine ⟨C₁⁻¹, inv_pos.mpr hC₁, c₂, hc₂, min a₁ a₂, lt_min ha₁ ha₂, fun h hh ↦ ?_⟩
    have hh₁ : h ∈ Set.Ioo (0 : ℝ) a₁ := ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_left a₁ a₂)⟩
    have hh₂ : h ∈ Set.Ioo (0 : ℝ) a₂ := ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_right a₁ a₂)⟩
    exact ⟨(inv_mul_le_iff₀ hC₁).mpr (h₁ h hh₁), h₂ h hh₂⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, a, ha, hbound⟩
    refine ⟨isBigO_nhdsGT_iff.mpr ⟨c₂, hc₂, a, ha, fun h hh ↦ (hbound h hh).2⟩,
      isBigO_nhdsGT_iff.mpr ⟨c₁⁻¹, inv_pos.mpr hc₁, a, ha, fun h hh ↦ ?_⟩⟩
    exact (le_inv_mul_iff₀ hc₁).mpr (hbound h hh).1

/-- Dominant-term Big-Theta lemma for real-exponent errors: if `0 < s`, `K₁ ≠ 0`, `0 < K₂Bound`,
`|K₂ h| < K₂Bound` eventually as `h → 0⁺`, and `E h = |K₁ * h ^ r + K₂ h * h ^ (r + s)|`
eventually as `h → 0⁺`, then `E =Θ[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ r)`. -/
theorem isTheta_rpow_of_bounded_rem {E K₂ : ℝ → ℝ} {r s K₁ K₂Bound : ℝ}
    (hs : 0 < s) (hK₁ : K₁ ≠ 0) (hK₂pos : 0 < K₂Bound)
    (hK₂ : ∀ᶠ h in 𝓝[>] (0 : ℝ), |K₂ h| < K₂Bound)
    (hE : ∀ᶠ h in 𝓝[>] (0 : ℝ), E h = |K₁ * h ^ r + K₂ h * h ^ (r + s)|) :
    E =Θ[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ r) := by
  have hK₁_abs : 0 < |K₁| := abs_pos.mpr hK₁
  have hratio_pos : 0 < |K₁| / (2 * K₂Bound) := div_pos hK₁_abs (by positivity)
  let δ : ℝ := min 1 ((|K₁| / (2 * K₂Bound)) ^ s⁻¹)
  have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos hratio_pos s⁻¹)
  have h_bounds :
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖E h‖ ≤ (|K₁| + K₂Bound) * ‖h ^ r‖ ∧ (|K₁| / 2) * ‖h ^ r‖ ≤ ‖E h‖ := by
    filter_upwards [hE, hK₂, (nhdsGT_basis (0 : ℝ)).mem_of_mem hδ_pos]
      with h hEh hK₂h ⟨hh_pos, hh_lt⟩
    have hh1 : h ≤ 1 := (lt_of_lt_of_le hh_lt (min_le_left _ _)).le
    have hh_rad : h ≤ (|K₁| / (2 * K₂Bound)) ^ s⁻¹ :=
      (lt_of_lt_of_le hh_lt (min_le_right _ _)).le
    have hr_pos : 0 < h ^ r := Real.rpow_pos_of_pos hh_pos r
    have hE_eq : E h = h ^ r * |K₁ + K₂ h * h ^ s| := by
      rw [hEh, Real.rpow_add hh_pos r s]
      have hfac : K₁ * h ^ r + K₂ h * (h ^ r * h ^ s) = h ^ r * (K₁ + K₂ h * h ^ s) := by
        ring
      rw [hfac, abs_mul, abs_of_pos hr_pos]
    have hE_norm : ‖E h‖ = h ^ r * |K₁ + K₂ h * h ^ s| := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hEh ▸ abs_nonneg _), hE_eq]
    have hr_norm : ‖h ^ r‖ = h ^ r := by
      rw [Real.norm_eq_abs, abs_of_pos hr_pos]
    have hs_le_one : h ^ s ≤ 1 := Real.rpow_le_one hh_pos.le hh1 hs.le
    have hs_nonneg : 0 ≤ h ^ s := Real.rpow_nonneg hh_pos.le s
    have h_upper : |K₁ + K₂ h * h ^ s| ≤ |K₁| + K₂Bound := by
      calc
        |K₁ + K₂ h * h ^ s|
            ≤ |K₁| + |K₂ h * h ^ s| := abs_add_le _ _
        _ = |K₁| + |K₂ h| * h ^ s := by rw [abs_mul, abs_of_nonneg hs_nonneg]
        _ ≤ |K₁| + K₂Bound * 1 := by gcongr
        _ = |K₁| + K₂Bound := by ring
    have hs_le_ratio : h ^ s ≤ |K₁| / (2 * K₂Bound) := by
      calc
        h ^ s ≤ ((|K₁| / (2 * K₂Bound)) ^ s⁻¹) ^ s :=
          Real.rpow_le_rpow hh_pos.le hh_rad hs.le
        _ = (|K₁| / (2 * K₂Bound)) ^ (s⁻¹ * s) := by
          rw [← Real.rpow_mul hratio_pos.le]
        _ = |K₁| / (2 * K₂Bound) := by
          rw [inv_mul_cancel₀ hs.ne', Real.rpow_one]
    have h_rem_le : |K₂ h * h ^ s| ≤ |K₁| / 2 := by
      calc
        |K₂ h * h ^ s| = |K₂ h| * h ^ s := by rw [abs_mul, abs_of_nonneg hs_nonneg]
        _ ≤ K₂Bound * (|K₁| / (2 * K₂Bound)) := by gcongr
        _ = |K₁| / 2 := by field_simp
    have h_rev : |K₁| ≤ |K₁ + K₂ h * h ^ s| + |K₂ h * h ^ s| := by
      calc
        |K₁| = |(K₁ + K₂ h * h ^ s) + -(K₂ h * h ^ s)| := by ring_nf
        _ ≤ |K₁ + K₂ h * h ^ s| + |-(K₂ h * h ^ s)| := abs_add_le _ _
        _ = |K₁ + K₂ h * h ^ s| + |K₂ h * h ^ s| := by rw [abs_neg]
    have h_lower : |K₁| / 2 ≤ |K₁ + K₂ h * h ^ s| := by linarith
    rw [hE_norm, hr_norm, mul_comm (|K₁| + K₂Bound), mul_comm (|K₁| / 2)]
    exact ⟨mul_le_mul_of_nonneg_left h_upper hr_pos.le,
      mul_le_mul_of_nonneg_left h_lower hr_pos.le⟩
  refine ⟨Asymptotics.IsBigO.of_bound (|K₁| + K₂Bound) (h_bounds.mono fun _ hh ↦ hh.1),
    Asymptotics.IsBigO.of_bound (2 / |K₁|) (h_bounds.mono fun h hh ↦ ?_)⟩
  calc
    ‖h ^ r‖ = (2 / |K₁|) * ((|K₁| / 2) * ‖h ^ r‖) := by field_simp
    _ ≤ (2 / |K₁|) * ‖E h‖ := mul_le_mul_of_nonneg_left hh.2 (by positivity)

/-- Natural-exponent specialization of `isTheta_rpow_of_bounded_rem`: if `0 < s`, `K₁ ≠ 0`,
`0 < K₂Bound`, `|K₂ h| < K₂Bound` eventually as `h → 0⁺`, and
`E h = |K₁ * h ^ r + K₂ h * h ^ (r + s)|` eventually as `h → 0⁺`, then
`E =Θ[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ r)`. -/
theorem isTheta_pow_of_bounded_rem {E K₂ : ℝ → ℝ} {r s : ℕ} {K₁ K₂Bound : ℝ}
    (hs : 0 < s) (hK₁ : K₁ ≠ 0) (hK₂pos : 0 < K₂Bound)
    (hK₂ : ∀ᶠ h in 𝓝[>] (0 : ℝ), |K₂ h| < K₂Bound)
    (hE : ∀ᶠ h in 𝓝[>] (0 : ℝ), E h = |K₁ * h ^ r + K₂ h * h ^ (r + s)|) :
    E =Θ[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ r) := by
  have hE' :
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        E h = |K₁ * h ^ (r : ℝ) + K₂ h * h ^ ((r : ℝ) + (s : ℝ))| := by
    filter_upwards [hE] with h hh
    simpa only [Real.rpow_natCast, ← Nat.cast_add] using hh
  simpa only [Real.rpow_natCast] using
    isTheta_rpow_of_bounded_rem (Nat.cast_pos.mpr hs) hK₁ hK₂pos hK₂ hE'

/-- Big-Theta equivalence for a nonzero leading power term perturbed by a little-o remainder:
if `c ≠ 0` and `rem =o[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r)`, then
`(fun h : ℝ ↦ |c * h ^ r + rem h|) =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r)`. -/
theorem isTheta_abs_add_isLittleO_pow {c : ℝ} (hc : c ≠ 0) {r : ℕ} {rem : ℝ → ℝ}
    (hrem : rem =o[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r)) :
    (fun h : ℝ ↦ |c * h ^ r + rem h|) =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r) := by
  have hlead : (fun h : ℝ ↦ c * h ^ r) =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r) :=
    (Asymptotics.isTheta_const_mul_left hc).mpr Asymptotics.isTheta_rfl
  simpa only [Real.norm_eq_abs, Pi.add_apply] using (hlead.add_isLittleO hrem).norm_left

end Asymptotics

section Vandermonde

/-- The `M × N` rectangular Vandermonde matrix associated with stencil nodes `x : Fin N → ℝ`,
whose `(m, n)`-entry is `x n ^ (m : ℕ)`. -/
def rectVanderMatrix (M : ℕ) {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun (m : Fin M) (n : Fin N) ↦ x n ^ (m : ℕ)

/-- Definitional unfolding of `rectVanderMatrix`. -/
theorem rectVanderMatrix_def (M : ℕ) {N : ℕ} (x : Fin N → ℝ) :
    rectVanderMatrix M x = Matrix.of fun (m : Fin M) (n : Fin N) ↦ x n ^ (m : ℕ) := rfl

/-- Entrywise evaluation of `rectVanderMatrix M x`. -/
@[simp, grind =]
theorem rectVanderMatrix_apply (M : ℕ) {N : ℕ} (x : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    rectVanderMatrix M x m n = x n ^ (m : ℕ) := rfl

/-- The `N × N` Vandermonde matrix associated with stencil nodes `x : Fin N → ℝ`, whose
`(m, n)`-entry is `x n ^ (m : ℕ)` (transposed relative to Mathlib's `Matrix.vandermonde`). -/
def vanderMatrix {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (Matrix.vandermonde x)ᵀ

/-- Definitional unfolding of `vanderMatrix`. -/
theorem vanderMatrix_def {N : ℕ} (x : Fin N → ℝ) :
    vanderMatrix x = (Matrix.vandermonde x)ᵀ := rfl

/-- Entrywise evaluation of `vanderMatrix x`. -/
@[simp, grind =]
theorem vanderMatrix_apply {N : ℕ} (x : Fin N → ℝ) (m n : Fin N) :
    vanderMatrix x m n = x n ^ (m : ℕ) := rfl

/-- The square Vandermonde matrix `vanderMatrix x` coincides with `rectVanderMatrix N x`. -/
theorem vanderMatrix_eq_rectVanderMatrix {N : ℕ} (x : Fin N → ℝ) :
    vanderMatrix x = rectVanderMatrix N x := by
  ext m n
  simp

/-- Determinant product formula for the square Vandermonde matrix `vanderMatrix x`. -/
theorem det_vanderMatrix {N : ℕ} (x : Fin N → ℝ) :
    (vanderMatrix x).det = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [vanderMatrix_def, Matrix.det_transpose, Matrix.det_vandermonde]

/-- Nonvanishing of `(vanderMatrix x).det` holds if and only if the nodes `x` are injective. -/
theorem vanderMatrix_det_ne_zero_iff {N : ℕ} {x : Fin N → ℝ} :
    (vanderMatrix x).det ≠ 0 ↔ Function.Injective x := by
  rw [vanderMatrix_def, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]

/-- The square Vandermonde matrix `vanderMatrix x` is invertible (`IsUnit`) if and only if the
nodes `x` are pairwise distinct. -/
theorem isUnit_vanderMatrix_iff {N : ℕ} {x : Fin N → ℝ} :
    IsUnit (vanderMatrix x) ↔ Function.Injective x := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, vanderMatrix_det_ne_zero_iff]

/-- The `M × N` generalized Vandermonde matrix associated with nodes `x : Fin N → ℝ` and row
exponents `z : Fin M → ℕ`, whose `(m, n)`-entry is `x n ^ z m`. -/
def genVanderMatrix {M N : ℕ} (x : Fin N → ℝ) (z : Fin M → ℕ) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun m n ↦ x n ^ z m

/-- Definitional unfolding of `genVanderMatrix`. -/
theorem genVanderMatrix_def {M N : ℕ} (x : Fin N → ℝ) (z : Fin M → ℕ) :
    genVanderMatrix x z = Matrix.of fun m n ↦ x n ^ z m := rfl

/-- Entrywise evaluation of `genVanderMatrix x z`. -/
@[simp, grind =]
theorem genVanderMatrix_apply {M N : ℕ} (x : Fin N → ℝ) (z : Fin M → ℕ) (m : Fin M) (n : Fin N) :
    genVanderMatrix x z m n = x n ^ z m := rfl

/-- Rectangular Vandermonde matrices coincide with generalized Vandermonde matrices having
consecutive exponents `0, 1, ..., M - 1`. -/
theorem rectVanderMatrix_eq_genVanderMatrix (M : ℕ) {N : ℕ} (x : Fin N → ℝ) :
    rectVanderMatrix M x = genVanderMatrix x (fun m : Fin M ↦ (m : ℕ)) := by
  ext m n
  simp

/-- When `M = N`, `genVanderMatrix x z` is the transpose of `Matrix.genVandermonde x z`. -/
theorem genVanderMatrix_eq_transpose {N : ℕ} (x : Fin N → ℝ) (z : Fin N → ℕ) :
    genVanderMatrix x z = (Matrix.genVandermonde x z)ᵀ := by
  ext m n
  simp

/-- Nonvanishing of `(genVanderMatrix x z).det` for strictly increasing positive nodes `x` and
strictly increasing nonnegative integer exponents `z`. -/
theorem det_genVandermonde_ne_zero {N : ℕ} {x : Fin N → ℝ} {z : Fin N → ℕ}
    (hx : StrictMono x) (hx_pos : ∀ n, 0 < x n) (hz : StrictMono z) :
    (genVanderMatrix x z).det ≠ 0 := by
  rw [genVanderMatrix_eq_transpose, Matrix.det_transpose]
  exact Matrix.det_genVandermonde_ne_zero hx.injective hx_pos hz.injective

/-- Invertibility (`IsUnit`) of a square generalized Vandermonde matrix `genVanderMatrix x z` with
strictly increasing positive nodes `0 < x 0 < ...` and strictly increasing integer exponents `z`. -/
theorem isUnit_genVanderMatrix {N : ℕ} {x : Fin N → ℝ} {z : Fin N → ℕ}
    (hx : StrictMono x) (hx_pos : ∀ n, 0 < x n) (hz : StrictMono z) :
    IsUnit (genVanderMatrix x z) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_genVandermonde_ne_zero hx hx_pos hz

/-- Row-replacement exponent tuple obtained by deleting index `ℓ` from `z : Fin (m + 1) → ℕ` and
appending `zTop` at the last position. -/
def replacedGenVanderExponents {m : ℕ} (z : Fin (m + 1) → ℕ) (ℓ : Fin (m + 1))
    (zTop : ℕ) : Fin (m + 1) → ℕ :=
  Fin.snoc (z ∘ ℓ.succAbove) zTop

/-- Definitional unfolding of `replacedGenVanderExponents`. -/
theorem replacedGenVanderExponents_def {m : ℕ} (z : Fin (m + 1) → ℕ) (ℓ : Fin (m + 1))
    (zTop : ℕ) :
    replacedGenVanderExponents z ℓ zTop = Fin.snoc (z ∘ ℓ.succAbove) zTop := rfl

/-- Entrywise evaluation of `replacedGenVanderExponents z ℓ zTop`. -/
@[simp, grind =]
theorem replacedGenVanderExponents_apply {m : ℕ} (z : Fin (m + 1) → ℕ) (ℓ : Fin (m + 1))
    (zTop : ℕ) (i : Fin (m + 1)) :
    replacedGenVanderExponents z ℓ zTop i =
      Fin.snoc (α := fun _ ↦ ℕ) (z ∘ ℓ.succAbove) zTop i := rfl

/-- If `z` is strictly increasing and every `z i < zTop`, then `replacedGenVanderExponents z ℓ zTop`
is strictly increasing. -/
theorem strictMono_replacedGenVanderExponents {m : ℕ} {z : Fin (m + 1) → ℕ} {ℓ : Fin (m + 1)}
    {zTop : ℕ} (hz : StrictMono z) (hzTop : ∀ i, z i < zTop) :
    StrictMono (replacedGenVanderExponents z ℓ zTop) := by
  intro a b hab
  cases a using Fin.lastCases with
  | last =>
    exact absurd hab (Fin.le_last b).not_gt
  | cast i =>
    cases b using Fin.lastCases with
    | last =>
      simp [hzTop]
    | cast j =>
      simp only [replacedGenVanderExponents_apply, Fin.snoc_castSucc, Function.comp_apply]
      exact hz ((Fin.strictMono_succAbove ℓ) (Fin.castSucc_lt_castSucc_iff.mp hab))

/-- The row-replaced generalized Vandermonde matrix
`genVanderMatrix x (replacedGenVanderExponents z ℓ zTop)` is invertible when `x` is strictly
increasing and positive, `z` is strictly increasing, and `z i < zTop` for all `i`. -/
theorem isUnit_replacedGenVanderMatrix {m : ℕ} {x : Fin (m + 1) → ℝ}
    {z : Fin (m + 1) → ℕ} {ℓ : Fin (m + 1)} {zTop : ℕ}
    (hx : StrictMono x) (hx_pos : ∀ n, 0 < x n) (hz : StrictMono z)
    (hzTop : ∀ i, z i < zTop) :
    IsUnit (genVanderMatrix x (replacedGenVanderExponents z ℓ zTop)) :=
  isUnit_genVanderMatrix hx hx_pos (strictMono_replacedGenVanderExponents hz hzTop)

/-- Nonvanishing of the higher-order power pairing `∑ n, w n * x n ^ zTop` whenever `w` solves
`genVanderMatrix x z *ᵥ w = c₀ • Pi.single ℓ 1` with `c₀ ≠ 0`, `0 < x 0 < ...`, `StrictMono z`,
and `∀ i, z i < zTop`. -/
theorem dotProduct_pow_ne_zero_of_genVanderMatrix {M : ℕ} {x : Fin M → ℝ} {z : Fin M → ℕ}
    {zTop : ℕ} {c₀ : ℝ} {w : Fin M → ℝ} {ℓ : Fin M}
    (hx : StrictMono x) (hx_pos : ∀ n, 0 < x n) (hz : StrictMono z) (hzTop : ∀ i, z i < zTop)
    (hc₀ : c₀ ≠ 0) (hw : genVanderMatrix x z *ᵥ w = c₀ • Pi.single ℓ 1) :
    (∑ n : Fin M, w n * x n ^ zTop) ≠ 0 := by
  cases M with
  | zero => exact ℓ.elim0
  | succ m =>
    intro hsum
    have hdet :
        (genVanderMatrix x (replacedGenVanderExponents z ℓ zTop)).det ≠ 0 :=
      isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_replacedGenVanderMatrix hx hx_pos hz hzTop))
    have hmul :
        genVanderMatrix x (replacedGenVanderExponents z ℓ zTop) *ᵥ w = 0 := by
      ext k
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
      cases k using Fin.lastCases with
      | last =>
        simpa [mul_comm] using hsum
      | cast i =>
        have hrow :
            (∑ n : Fin (m + 1),
              genVanderMatrix x (replacedGenVanderExponents z ℓ zTop) i.castSucc n * w n) =
              (genVanderMatrix x z *ᵥ w) (ℓ.succAbove i) := by
          simp [Matrix.mulVec, dotProduct]
        rw [hrow, hw, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (Fin.succAbove_ne ℓ i), mul_zero]
    have hw0 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    have hℓ := congrFun hw ℓ
    rw [hw0, Matrix.mulVec_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, mul_one] at hℓ
    exact hc₀ hℓ.symm

end Vandermonde

end Papers.arxiv_2609_15831
