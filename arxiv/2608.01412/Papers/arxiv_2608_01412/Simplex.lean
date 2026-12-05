module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxi Ji, "Bridging Differential Privacy
   and Random Triangles", arXiv:2608.01412 (v1), https://arxiv.org/abs/2608.01412. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01412.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# View 1: Simplex Representation of Normalized Random Triangles

This module formalizes View 1 of `arXiv:2608.01412v1`, which embeds normalized random triangles
$(x, y, z) = (\|\bm{e}_1\|_2^2, \|\bm{e}_2\|_2^2, \|\bm{e}_3\|_2^2)$ on the simplex plane
$x + y + z = 1$ and derives the exact joint probability density function of $(x, y)$, its
open rotated-ellipse support, and the simplex reconstruction of the Gaussian privacy loss random
variable (PLRV).

## Main declarations

- `simplexInvP`, `simplexInvQ`, `simplexEllipticalSupport`: inverse mapping $(x, y) \mapsto
  (p(x, y), q(x, y)) = (a, r^2)$ and the open elliptical support $\mathcal{S}_{\mathrm{ell}}$.
- `mem_simplexEllipticalSupport_iff`, `isOpen_simplexEllipticalSupport`, `simplexInvQ_pos_iff`,
  `simplexCoords_mem_ellipticalSupport`, `ae_simplexCoords_mem_ellipticalSupport`:
  characterization of $\mathcal{S}_{\mathrm{ell}}$ as the rotated ellipse
  $(x - 1/3)^2 + (x - 1/3)(y - 1/3) + (y - 1/3)^2 < 1/12$, openness, equivalence with $q(x, y) > 0$,
  and almost-sure containment of simplex coordinates.
- `simplexForward`, `simplexInv`, `simplexInvFDeriv`, `hasFDerivAt_simplexInv`,
  `det_simplexInvFDeriv`: open diffeomorphism between $\mathbb{R} \times (0, \infty)$ and
  $\mathcal{S}_{\mathrm{ell}}$ with Jacobian determinant $-\Delta^3 / (2 x^3)$.
- `simplexJointPDF`, `hasLaw_simplexCoords_2d`: exact joint density $f_{X,Y}(x, y)$ on
  $\mathcal{S}_{\mathrm{ell}}$ under isotropic Gaussian noise
  $\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$ for $M \ge 2$.
- `simplexPLRVPaperFormula`, `simplexPLRVFormula`, `gaussianPLRVFormula_eq_simplexPLRVFormula`,
  `ae_llr_gaussianMechanism_eq_simplexPLRVFormula`,
  `simplexPLRVPaperFormula_ne_gaussianPLRVFormula_example`: exact PLRV reconstruction on the
  simplex, measure-theoretic `MeasureTheory.llr` bridge, and resolution of the sign discrepancy in
  the paper's Corollary 1.

## Source correspondence

From `arXiv:2608.01412v1`:

- Eq. `\label{eq:p-q}` & Appendix `\label{app:simplex-proof}` (`sections/3_tasks_t1.tex`,
  `sections/appendix.tex`): `simplexInvP`, `simplexInvQ`, `simplexForward`, `simplexInv`,
  `simplexInvFDeriv`, `hasFDerivAt_simplexInv`, `det_simplexInvFDeriv`.
- Theorem `\label{thm:simplex-density}` & Eq. `\label{eq:jointpdf}` (`sections/3_tasks_t1.tex`,
  `sections/appendix.tex`): `simplexJointPDF`, `hasLaw_simplexCoords_2d`.
- Corollary `\label{corollary:new-plrv}` & Eq. `\label{eq:plrv-simplex}`
  (`sections/3_tasks_t1.tex`, `sections/appendix.tex`): `simplexPLRVPaperFormula`,
  `simplexPLRVFormula`, `gaussianPLRVFormula_eq_simplexPLRVFormula`,
  `ae_llr_gaussianMechanism_eq_simplexPLRVFormula`,
  `simplexPLRVPaperFormula_ne_gaussianPLRVFormula_example`.
- Proposition `\label{prop:phase_transition}` Part 1 & Eq. `\label{eq:elliptical-support}`
  (`sections/3_tasks_t1.tex`, `sections/appendix.tex`): `simplexEllipticalSupport`,
  `mem_simplexEllipticalSupport_iff`, `simplexInvQ_pos_iff`,
  `simplexCoords_mem_ellipticalSupport`, `ae_simplexCoords_mem_ellipticalSupport`.

## Formalization Notes

In Eq. `\label{eq:plrv-simplex}` (Corollary `\label{corollary:new-plrv}`), the paper drops the
leading minus sign in its final step, writing $(\Delta_2 f)^2 / (2\sigma^2) \cdot (x + 2y - 1) / x$
instead of $(\Delta_2 f)^2 / (2\sigma^2) \cdot (1 - x - 2y) / x$; see
`README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix MeasureTheory

namespace Papers.arxiv_2608_01412

/-! ### Simplex inverse mapping and elliptical support -/

section EllipticalSupport

/-- First inverse coordinate $a = p(x, y) = \Delta(1 - 2x - 2y)/(2x)$ mapping simplex
coordinates $(x, y)$ back to the parallel noise projection $n_\parallel$. -/
noncomputable def simplexInvP (Δ x y : ℝ) : ℝ :=
  Δ * (1 - 2 * x - 2 * y) / (2 * x)

/-- Unfolding formula for `simplexInvP`. -/
lemma simplexInvP_def (Δ x y : ℝ) :
    simplexInvP Δ x y = Δ * (1 - 2 * x - 2 * y) / (2 * x) := by rfl

/-- Measurability of `simplexInvP Δ`. -/
@[fun_prop]
lemma measurable_simplexInvP (Δ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ simplexInvP Δ p.1 p.2) := by
  simp only [simplexInvP_def]
  fun_prop

/-- Second inverse coordinate $r^2 = q(x, y) = \Delta^2 y / x - p(x, y)^2$ mapping simplex
coordinates $(x, y)$ back to the squared orthogonal noise norm $\|\mathbf{n}_\perp\|_2^2$. -/
noncomputable def simplexInvQ (Δ x y : ℝ) : ℝ :=
  Δ ^ 2 * y / x - simplexInvP Δ x y ^ 2

/-- Unfolding formula for `simplexInvQ`. -/
lemma simplexInvQ_def (Δ x y : ℝ) :
    simplexInvQ Δ x y = Δ ^ 2 * y / x - simplexInvP Δ x y ^ 2 := by rfl

/-- Measurability of `simplexInvQ Δ`. -/
@[fun_prop]
lemma measurable_simplexInvQ (Δ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ simplexInvQ Δ p.1 p.2) := by
  simp only [simplexInvQ_def]
  fun_prop

/-- Open elliptical support $\mathcal{S}_{\mathrm{ell}} \subset \mathbb{R}^2$ of the normalized
triangle simplex coordinates $(x, y)$. -/
def simplexEllipticalSupport : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 ∧
    4 * p.1 ^ 2 + 4 * p.1 * p.2 + 4 * p.2 ^ 2 - 4 * p.1 - 4 * p.2 + 1 < 0}

/-- Defining membership characterization for `simplexEllipticalSupport`. -/
lemma mem_simplexEllipticalSupport_iff_raw (p : ℝ × ℝ) :
    p ∈ simplexEllipticalSupport ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 ∧
        4 * p.1 ^ 2 + 4 * p.1 * p.2 + 4 * p.2 ^ 2 - 4 * p.1 - 4 * p.2 + 1 < 0 := by rfl

/-- Centered rotated-ellipse characterization of `simplexEllipticalSupport`: the quadratic
inequality $(x - 1/3)^2 + (x - 1/3)(y - 1/3) + (y - 1/3)^2 < 1/12$ automatically implies the
simplex bounds $0 < x$, $0 < y$, and $x + y < 1$. -/
theorem mem_simplexEllipticalSupport_iff (x y : ℝ) :
    (x, y) ∈ simplexEllipticalSupport ↔
      (x - 1 / 3) ^ 2 + (x - 1 / 3) * (y - 1 / 3) + (y - 1 / 3) ^ 2 < 1 / 12 := by
  rw [mem_simplexEllipticalSupport_iff_raw]
  have hpoly :
      4 * ((x - 1 / 3) ^ 2 + (x - 1 / 3) * (y - 1 / 3) + (y - 1 / 3) ^ 2 - 1 / 12) =
        4 * x ^ 2 + 4 * x * y + 4 * y ^ 2 - 4 * x - 4 * y + 1 := by ring
  constructor
  · rintro ⟨_, _, _, hq⟩
    linarith
  · intro hell
    have hx_id :
        (3 / 4) * (x - 1 / 3) ^ 2 + (y - 1 / 3 + (x - 1 / 3) / 2) ^ 2 =
          (x - 1 / 3) ^ 2 + (x - 1 / 3) * (y - 1 / 3) + (y - 1 / 3) ^ 2 := by ring
    have hy_id :
        (3 / 4) * (y - 1 / 3) ^ 2 + (x - 1 / 3 + (y - 1 / 3) / 2) ^ 2 =
          (x - 1 / 3) ^ 2 + (x - 1 / 3) * (y - 1 / 3) + (y - 1 / 3) ^ 2 := by ring
    have hxy_id :
        (3 / 4) * (x + y - 2 / 3) ^ 2 + (1 / 4) * (x - y) ^ 2 =
          (x - 1 / 3) ^ 2 + (x - 1 / 3) * (y - 1 / 3) + (y - 1 / 3) ^ 2 := by ring
    have hx_sq : (x - 1 / 3) ^ 2 < (1 / 3) ^ 2 := by
      have h1 : 0 ≤ (y - 1 / 3 + (x - 1 / 3) / 2) ^ 2 := sq_nonneg _
      linarith
    have hy_sq : (y - 1 / 3) ^ 2 < (1 / 3) ^ 2 := by
      have h1 : 0 ≤ (x - 1 / 3 + (y - 1 / 3) / 2) ^ 2 := sq_nonneg _
      linarith
    have hxy_sq : (x + y - 2 / 3) ^ 2 < (1 / 3) ^ 2 := by
      have h1 : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      linarith
    have hx_abs : |x - 1 / 3| < 1 / 3 := by
      rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at hx_sq
      exact hx_sq
    have hy_abs : |y - 1 / 3| < 1 / 3 := by
      rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at hy_sq
      exact hy_sq
    have hxy_abs : |x + y - 2 / 3| < 1 / 3 := by
      rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at hxy_sq
      exact hxy_sq
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [(abs_lt.mp hx_abs).1]
    · linarith [(abs_lt.mp hy_abs).1]
    · linarith [(abs_lt.mp hxy_abs).2]
    · linarith

/-- The elliptical support `simplexEllipticalSupport` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_simplexEllipticalSupport : IsOpen simplexEllipticalSupport := by
  have heq : simplexEllipticalSupport =
      {p : ℝ × ℝ | (p.1 - 1 / 3) ^ 2 + (p.1 - 1 / 3) * (p.2 - 1 / 3) + (p.2 - 1 / 3) ^ 2 <
        1 / 12} := by
    ext ⟨x, y⟩
    exact mem_simplexEllipticalSupport_iff x y
  rw [heq]
  exact isOpen_lt (by fun_prop) continuous_const

/-- For $\Delta > 0$ and $x > 0$, positivity of $q(x, y)$ is equivalent to membership of $(x, y)$
in `simplexEllipticalSupport`. -/
theorem simplexInvQ_pos_iff {Δ x y : ℝ} (hΔ : 0 < Δ) (hx : 0 < x) :
    0 < simplexInvQ Δ x y ↔ (x, y) ∈ simplexEllipticalSupport := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  have hq_id : simplexInvQ Δ x y =
      -(Δ ^ 2 * (4 * x ^ 2 + 4 * x * y + 4 * y ^ 2 - 4 * x - 4 * y + 1)) / (4 * x ^ 2) := by
    rw [simplexInvQ_def, simplexInvP_def]
    field_simp [hx.ne']
    ring
  rw [hq_id, div_pos_iff_of_pos_right (by positivity), neg_pos]
  constructor
  · intro hquad
    rw [mem_simplexEllipticalSupport_iff]
    have hq_neg : 4 * x ^ 2 + 4 * x * y + 4 * y ^ 2 - 4 * x - 4 * y + 1 < 0 := by nlinarith
    linarith
  · intro hmem
    have hq_neg : 4 * x ^ 2 + 4 * x * y + 4 * y ^ 2 - 4 * x - 4 * y + 1 < 0 :=
      ((mem_simplexEllipticalSupport_iff_raw (x, y)).mp hmem).2.2.2
    nlinarith

end EllipticalSupport

/-! ### Open diffeomorphism and Jacobian determinant -/

section SimplexDiffeomorphism

/-- Forward coordinate map $(a, r^2) \mapsto (x, y) = (\Delta^2 / S, (a^2 + r^2) / S)$ where
$S = 2(a^2 + \Delta a + \Delta^2 + r^2)$. -/
noncomputable def simplexForward (Δ a r2 : ℝ) : ℝ × ℝ :=
  let S := 2 * (a ^ 2 + Δ * a + Δ ^ 2 + r2)
  (Δ ^ 2 / S, (a ^ 2 + r2) / S)

/-- Unfolding formula for `simplexForward`. -/
lemma simplexForward_def (Δ a r2 : ℝ) :
    simplexForward Δ a r2 =
      (Δ ^ 2 / (2 * (a ^ 2 + Δ * a + Δ ^ 2 + r2)),
        (a ^ 2 + r2) / (2 * (a ^ 2 + Δ * a + Δ ^ 2 + r2))) := by rfl

/-- Measurability of `fun z : ℝ × ℝ ↦ simplexForward Δ z.1 z.2`. -/
@[fun_prop]
lemma measurable_simplexForward (Δ : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ simplexForward Δ z.1 z.2) := by
  simp only [simplexForward_def]
  fun_prop

/-- Inverse coordinate map $(x, y) \mapsto (p(x, y), q(x, y))$. -/
noncomputable def simplexInv (Δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (simplexInvP Δ p.1 p.2, simplexInvQ Δ p.1 p.2)

/-- Unfolding formula for `simplexInv`. -/
lemma simplexInv_def (Δ : ℝ) (p : ℝ × ℝ) :
    simplexInv Δ p = (simplexInvP Δ p.1 p.2, simplexInvQ Δ p.1 p.2) := by rfl

private lemma simplexForward_denom_pos {Δ : ℝ} (hΔ : 0 < Δ) (a : ℝ) {r2 : ℝ} (hr2 : 0 ≤ r2) :
    0 < 2 * (a ^ 2 + Δ * a + Δ ^ 2 + r2) := by
  have hsq : 0 ≤ (a + Δ / 2) ^ 2 := sq_nonneg _
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  linarith

/-- Left inverse identity `simplexInv Δ (simplexForward Δ a r2) = (a, r2)` for $\Delta > 0$ and
$r^2 > 0$. -/
theorem simplexInv_left_inv {Δ a r2 : ℝ} (hΔ : 0 < Δ) (hr2 : 0 < r2) :
    simplexInv Δ (simplexForward Δ a r2) = (a, r2) := by
  have hS : 0 < 2 * (a ^ 2 + Δ * a + Δ ^ 2 + r2) := simplexForward_denom_pos hΔ a hr2.le
  rw [simplexInv_def, simplexForward_def, simplexInvQ_def, simplexInvP_def]
  dsimp only
  set S := 2 * (a ^ 2 + Δ * a + Δ ^ 2 + r2)
  have hS_ne : S ≠ 0 := hS.ne'
  ext
  · field_simp [hΔ.ne', hS_ne]
    dsimp only [S]
    ring
  · field_simp [hΔ.ne', hS_ne]
    dsimp only [S]
    ring

/-- The forward image `simplexForward Δ a r2` lies in `simplexEllipticalSupport` whenever
$\Delta > 0$ and $r^2 > 0$. -/
theorem simplexForward_mem_ellipticalSupport {Δ a r2 : ℝ} (hΔ : 0 < Δ) (hr2 : 0 < r2) :
    simplexForward Δ a r2 ∈ simplexEllipticalSupport := by
  have hS : 0 < 2 * (a ^ 2 + Δ * a + Δ ^ 2 + r2) := simplexForward_denom_pos hΔ a hr2.le
  have hx : 0 < (simplexForward Δ a r2).1 := by
    rw [simplexForward_def]
    exact div_pos (sq_pos_of_pos hΔ) hS
  rw [← simplexInvQ_pos_iff hΔ hx]
  have hleft : simplexInvQ Δ (simplexForward Δ a r2).1 (simplexForward Δ a r2).2 = r2 :=
    congrArg Prod.snd (simplexInv_left_inv (a := a) hΔ hr2)
  rw [hleft]
  exact hr2

/-- Whenever $\bm{v} \ne \mathbf{0}$ and $\mathbf{n}_\perp \ne \mathbf{0}$, the normalized
triangle coordinates $(x, y)$ lie strictly inside `simplexEllipticalSupport`. -/
theorem simplexCoords_mem_ellipticalSupport {M : ℕ} {v n : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (horth : noiseOrth v n ≠ 0) :
    ((simplexCoords v n).1, (simplexCoords v n).2.1) ∈ simplexEllipticalSupport := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hr2 : 0 < noiseOrthNormSq v n := by
    rw [noiseOrthNormSq_def]
    exact sq_pos_of_pos (norm_pos_iff.mpr horth)
  have heq : ((simplexCoords v n).1, (simplexCoords v n).2.1) =
      simplexForward ‖v‖ (noiseParallel v n) (noiseOrthNormSq v n) := by
    rw [simplexCoords_eq_decomp hv n, triangleFrobSq_eq_decomp hv n, simplexForward_def]
  rw [heq]
  exact simplexForward_mem_ellipticalSupport hv_pos hr2

/-- Under isotropic Gaussian noise $\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$
with $M \ge 2$, $\bm{v} \ne \mathbf{0}$, and $\sigma \ne 0$, the first two normalized triangle
coordinates $(x, y)$ lie almost surely inside `simplexEllipticalSupport`. -/
theorem ae_simplexCoords_mem_ellipticalSupport {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ n ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)),
      ((simplexCoords v n).1, (simplexCoords v n).2.1) ∈ simplexEllipticalSupport := by
  filter_upwards [ae_noiseOrth_ne_zero hM hv hσ] with n horth
  exact simplexCoords_mem_ellipticalSupport hv horth

/-- For $\Delta > 0$ and $p \in \mathcal{S}_{\mathrm{ell}}$, the inverse image `simplexInv Δ p`
lies in $\mathbb{R} \times (0, \infty)$. -/
theorem simplexInv_mem_prod_Ioi {Δ : ℝ} (hΔ : 0 < Δ) {p : ℝ × ℝ}
    (hp : p ∈ simplexEllipticalSupport) :
    simplexInv Δ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  refine ⟨Set.mem_univ _, ?_⟩
  rw [simplexInv_def, Set.mem_Ioi]
  exact (simplexInvQ_pos_iff hΔ ((mem_simplexEllipticalSupport_iff_raw p).mp hp).1).mpr hp

/-- Right inverse identity `simplexForward Δ (simplexInv Δ p).1 (simplexInv Δ p).2 = p` for
$\Delta > 0$ and $p \in \mathcal{S}_{\mathrm{ell}}$. -/
theorem simplexInv_right_inv {Δ : ℝ} (hΔ : 0 < Δ) {p : ℝ × ℝ}
    (hp : p ∈ simplexEllipticalSupport) :
    simplexForward Δ (simplexInv Δ p).1 (simplexInv Δ p).2 = p := by
  rcases p with ⟨x, y⟩
  have hx : 0 < x := ((mem_simplexEllipticalSupport_iff_raw (x, y)).mp hp).1
  rw [simplexInv_def, simplexForward_def, simplexInvQ_def, simplexInvP_def]
  dsimp only
  ext
  · field_simp [hΔ.ne', hx.ne']
    have hden :
        (1 - 2 * x - 2 * y) * (1 - 2 * x - 2 * y + 2 * x) + 2 ^ 2 * x ^ 2 +
          (2 ^ 2 * x * y - (1 - 2 * x - 2 * y) ^ 2) = 2 * x := by ring
    rw [hden, div_self (mul_ne_zero two_ne_zero hx.ne')]
  · field_simp [hΔ.ne', hx.ne']
    have hden :
        (1 - 2 * x - 2 * y) * (1 - 2 * x - 2 * y + 2 * x) + 2 ^ 2 * x ^ 2 +
          (2 ^ 2 * x * y - (1 - 2 * x - 2 * y) ^ 2) = 2 * x := by ring
    have hnum :
        (1 - 2 * x - 2 * y) ^ 2 + (2 ^ 2 * x * y - (1 - 2 * x - 2 * y) ^ 2) =
          2 * x * (2 * y) := by ring
    rw [hden, hnum, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hx.ne')]

/-- Explicit Fréchet derivative $D_{(x,y)}(p, q) : \mathbb{R}^2 \to_L \mathbb{R}^2$ of
`simplexInv Δ`. -/
noncomputable def simplexInvFDeriv (Δ x y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let p := simplexInvP Δ x y
  let px := Δ * (2 * y - 1) / (2 * x ^ 2)
  let py := -(Δ / x)
  let qx := -(Δ ^ 2 * y / x ^ 2) - 2 * p * px
  let qy := Δ ^ 2 / x - 2 * p * py
  (px • ContinuousLinearMap.fst ℝ ℝ ℝ + py • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (qx • ContinuousLinearMap.fst ℝ ℝ ℝ + qy • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Fréchet differentiability of `simplexInv Δ` at every point of `simplexEllipticalSupport`. -/
theorem hasFDerivAt_simplexInv (Δ : ℝ) {p : ℝ × ℝ} (hp : p ∈ simplexEllipticalSupport) :
    HasFDerivAt (simplexInv Δ) (simplexInvFDeriv Δ p.1 p.2) p := by
  rcases p with ⟨x, y⟩
  have hx : x ≠ 0 := ((mem_simplexEllipticalSupport_iff_raw (x, y)).mp hp).1.ne'
  have h1 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_snd
  have hconst1 : HasFDerivAt (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x, y) :=
    hasFDerivAt_const (1 : ℝ) (x, y)
  have hnumP :
      HasFDerivAt (fun u : ℝ × ℝ ↦ Δ * (1 - 2 * u.1 - 2 * u.2))
        (Δ • (((0 : (ℝ × ℝ) →L[ℝ] ℝ) - (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
          (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, y) :=
    ((hconst1.sub (h1.const_mul (2 : ℝ))).sub (h2.const_mul (2 : ℝ))).const_mul Δ
  have hdenP :
      HasFDerivAt (fun u : ℝ × ℝ ↦ 2 * u.1) ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    h1.const_mul (2 : ℝ)
  have hinvP := (hasDerivAt_inv (mul_ne_zero two_ne_zero hx)).comp_hasFDerivAt (x, y) hdenP
  set dP : (ℝ × ℝ) →L[ℝ] ℝ :=
    (Δ * (2 * y - 1) / (2 * x ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(Δ / x)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hP : HasFDerivAt (fun u : ℝ × ℝ ↦ simplexInvP Δ u.1 u.2) dP (x, y) := by
    simp only [simplexInvP_def, div_eq_mul_inv]
    refine HasFDerivAt.congr_fderiv (hnumP.mul hinvP) (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [dP, add_apply, sub_apply, smul_apply, zero_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hx]
    ring
  have hinv1 := (hasDerivAt_inv hx).comp_hasFDerivAt (x, y) h1
  have hterm1 := (h2.const_mul (Δ ^ 2)).mul hinv1
  have hterm2 := hP.pow 2
  set dQ : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-(Δ ^ 2 * y / x ^ 2) - 2 * simplexInvP Δ x y * (Δ * (2 * y - 1) / (2 * x ^ 2))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Δ ^ 2 / x - 2 * simplexInvP Δ x y * (-(Δ / x))) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hQ : HasFDerivAt (fun u : ℝ × ℝ ↦ simplexInvQ Δ u.1 u.2) dQ (x, y) := by
    simp only [simplexInvQ_def, div_eq_mul_inv]
    refine HasFDerivAt.congr_fderiv (hterm1.sub hterm2) (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [dQ, dP, add_apply, sub_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    field_simp [hx]
    ring
  exact hP.prodMk hQ

/-- Exact Jacobian determinant $\det D_{(x,y)}(p, q) = -\Delta^3 / (2 x^3)$ for $x \ne 0$. -/
theorem det_simplexInvFDeriv (Δ : ℝ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (simplexInvFDeriv Δ x y).det = -(Δ ^ 3 / (2 * x ^ 3)) := by
  change LinearMap.det (simplexInvFDeriv Δ x y).toLinearMap = -(Δ ^ 3 / (2 * x ^ 3))
  rw [LinearMap.det_finTwoProd]
  simp only [ContinuousLinearMap.coe_coe, simplexInvFDeriv, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  field_simp [hx]
  ring

/-- Absolute Jacobian determinant $|\det D_{(x,y)}(p, q)| = \Delta^3 / (2 x^3)$ for $\Delta > 0$
and $x > 0$. -/
theorem abs_det_simplexInvFDeriv {Δ x : ℝ} (hΔ : 0 < Δ) (hx : 0 < x) (y : ℝ) :
    |(simplexInvFDeriv Δ x y).det| = Δ ^ 3 / (2 * x ^ 3) := by
  rw [det_simplexInvFDeriv Δ hx.ne' y, abs_neg, abs_of_pos (by positivity)]

end SimplexDiffeomorphism

/-! ### Exact joint PDF on the simplex (Theorem 3.1) -/

section SimplexDensity

/-- Joint probability density function $f_{X,Y}(x, y)$ of the first two normalized triangle
coordinates $(x, y)$ on `simplexEllipticalSupport` for ambient dimension $M \ge 2$,
$\ell_2$-sensitivity $\Delta = \|\bm{v}\|_2 > 0$, and noise scale $\sigma > 0$. -/
noncomputable def simplexJointPDF (M : ℕ) (Δ σ x y : ℝ) : ℝ :=
  (Δ ^ 3 / (2 * x ^ 3)) *
    ((1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(simplexInvP Δ x y ^ 2 / (2 * σ ^ 2)))) *
    ((simplexInvQ Δ x y ^ (((M : ℝ) - 3) / 2) /
        (2 ^ (((M : ℝ) - 1) / 2) * σ ^ (M - 1) * Real.Gamma (((M : ℝ) - 1) / 2))) *
      Real.exp (-(simplexInvQ Δ x y / (2 * σ ^ 2))))

/-- Unfolding formula for `simplexJointPDF`. -/
lemma simplexJointPDF_def (M : ℕ) (Δ σ x y : ℝ) :
    simplexJointPDF M Δ σ x y =
      (Δ ^ 3 / (2 * x ^ 3)) *
        ((1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(simplexInvP Δ x y ^ 2 / (2 * σ ^ 2)))) *
        ((simplexInvQ Δ x y ^ (((M : ℝ) - 3) / 2) /
            (2 ^ (((M : ℝ) - 1) / 2) * σ ^ (M - 1) * Real.Gamma (((M : ℝ) - 1) / 2))) *
          Real.exp (-(simplexInvQ Δ x y / (2 * σ ^ 2)))) := by rfl

/-- Measurability of `fun p : ℝ × ℝ ↦ simplexJointPDF M Δ σ p.1 p.2`. -/
@[fun_prop]
lemma measurable_simplexJointPDF (M : ℕ) (Δ σ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ simplexJointPDF M Δ σ p.1 p.2) := by
  simp only [simplexJointPDF_def]
  fun_prop

/-- Positivity of `simplexJointPDF M Δ σ x y` on `simplexEllipticalSupport` when $M \ge 2$,
$\Delta > 0$, and $\sigma > 0$. -/
theorem simplexJointPDF_pos {M : ℕ} (hM : 2 ≤ M) {Δ σ x y : ℝ}
    (hΔ : 0 < Δ) (hσ : 0 < σ) (hp : (x, y) ∈ simplexEllipticalSupport) :
    0 < simplexJointPDF M Δ σ x y := by
  have hx : 0 < x := ((mem_simplexEllipticalSupport_iff_raw (x, y)).mp hp).1
  have hq : 0 < simplexInvQ Δ x y := (simplexInvQ_pos_iff hΔ hx).mpr hp
  have hM1 : 0 < ((M : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  rw [simplexJointPDF_def]
  have h1 : 0 < Δ ^ 3 / (2 * x ^ 3) := by positivity
  have h2 : 0 < (1 / (Real.sqrt (2 * Real.pi) * σ)) *
      Real.exp (-(simplexInvP Δ x y ^ 2 / (2 * σ ^ 2))) :=
    mul_pos (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)) (Real.exp_pos _)
  have h3 : 0 < (simplexInvQ Δ x y ^ (((M : ℝ) - 3) / 2) /
      (2 ^ (((M : ℝ) - 1) / 2) * σ ^ (M - 1) * Real.Gamma (((M : ℝ) - 1) / 2))) *
      Real.exp (-(simplexInvQ Δ x y / (2 * σ ^ 2))) := by
    refine mul_pos (div_pos (Real.rpow_pos_of_pos hq _) ?_) (Real.exp_pos _)
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (pow_pos hσ _))
      (Real.Gamma_pos_of_pos hM1)
  exact mul_pos (mul_pos h1 h2) h3

/-- Nonnegativity of `simplexJointPDF M Δ σ x y` on `simplexEllipticalSupport` when $M \ge 2$,
$\Delta > 0$, and $\sigma > 0$. -/
theorem simplexJointPDF_nonneg {M : ℕ} (hM : 2 ≤ M) {Δ σ x y : ℝ}
    (hΔ : 0 < Δ) (hσ : 0 < σ) (hp : (x, y) ∈ simplexEllipticalSupport) :
    0 ≤ simplexJointPDF M Δ σ x y :=
  (simplexJointPDF_pos hM hΔ hσ hp).le

private lemma map_mul_chiSquaredMeasure_eq_withDensity {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    (TauCeti.Probability.chiSquaredMeasure k).map (fun u ↦ c * u) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r2 ↦ ENNReal.ofReal (c⁻¹ * TauCeti.Probability.chiSquaredPDFReal k (r2 / c))) := by
  have hmeas_mul : Measurable (fun u : ℝ ↦ c * u) := by fun_prop
  ext t ht
  rw [Measure.map_apply hmeas_mul ht, TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk,
    withDensity_apply _ (hmeas_mul ht), withDensity_apply _ ht, Measure.restrict_restrict ht]
  have hsplit : (fun u : ℝ ↦ c * u) ⁻¹' t =
      ((fun u : ℝ ↦ c * u) ⁻¹' (t ∩ Set.Ioi 0)) ∪
        ((fun u : ℝ ↦ c * u) ⁻¹' t ∩ Set.Iic 0) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
    constructor
    · intro hu
      rcases lt_or_ge 0 u with hu_pos | hu_le
      · exact Or.inl ⟨hu, mul_pos hc hu_pos⟩
      · exact Or.inr ⟨hu, hu_le⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hdisj : Disjoint ((fun u : ℝ ↦ c * u) ⁻¹' (t ∩ Set.Ioi 0))
      ((fun u : ℝ ↦ c * u) ⁻¹' t ∩ Set.Iic 0) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic] at hu1 hu2
    nlinarith [hu1.2]
  have hnull :
      ∫⁻ u in (fun u : ℝ ↦ c * u) ⁻¹' t ∩ Set.Iic 0,
        TauCeti.Probability.chiSquaredPDF k u ∂volume = 0 := by
    have hsub :
        ∫⁻ u in (fun u : ℝ ↦ c * u) ⁻¹' t ∩ Set.Iic 0,
          TauCeti.Probability.chiSquaredPDF k u ∂volume ≤
        ∫⁻ u in Set.Iic (0 : ℝ), TauCeti.Probability.chiSquaredPDF k u ∂volume :=
      lintegral_mono_set Set.inter_subset_right
    have hzero : ∫⁻ u in Set.Iic (0 : ℝ), TauCeti.Probability.chiSquaredPDF k u ∂volume = 0 := by
      have hae : ∀ᵐ u ∂(volume : Measure ℝ),
          u ∈ Set.Iic (0 : ℝ) → TauCeti.Probability.chiSquaredPDF k u = 0 := by
        have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := by simp [ae_iff]
        filter_upwards [hne] with u hu hle
        exact TauCeti.Probability.chiSquaredPDF_of_neg (lt_of_le_of_ne hle hu)
      exact (setLIntegral_eq_zero_iff' measurableSet_Iic
        (TauCeti.Probability.measurable_chiSquaredPDF k).aemeasurable).mpr hae
    exact le_antisymm (hsub.trans hzero.le) zero_le
  rw [hsplit, lintegral_union ((ht.preimage hmeas_mul).inter measurableSet_Iic) hdisj,
    hnull, add_zero]
  have hscale : (volume : Measure ℝ).map (fun u ↦ c * u) =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]
  calc
    ∫⁻ u in (fun u : ℝ ↦ c * u) ⁻¹' (t ∩ Set.Ioi 0),
        TauCeti.Probability.chiSquaredPDF k u ∂volume
      = ∫⁻ u in (fun u : ℝ ↦ c * u) ⁻¹' (t ∩ Set.Ioi 0),
          TauCeti.Probability.chiSquaredPDF k ((c * u) / c) ∂volume := by
        refine setLIntegral_congr_fun ((ht.inter measurableSet_Ioi).preimage hmeas_mul) fun u _ ↦ ?_
        rw [mul_div_cancel_left₀ u hc.ne']
    _ = ∫⁻ r2 in t ∩ Set.Ioi 0,
          TauCeti.Probability.chiSquaredPDF k (r2 / c)
            ∂((volume : Measure ℝ).map (fun u ↦ c * u)) := by
        rw [setLIntegral_map (ht.inter measurableSet_Ioi)
          (by fun_prop : Measurable fun r2 ↦ TauCeti.Probability.chiSquaredPDF k (r2 / c))
          hmeas_mul]
    _ = ENNReal.ofReal c⁻¹ *
          ∫⁻ r2 in t ∩ Set.Ioi 0, TauCeti.Probability.chiSquaredPDF k (r2 / c) ∂volume := by
        rw [hscale, Measure.restrict_smul, lintegral_smul_measure]
        rfl
    _ = ∫⁻ r2 in t ∩ Set.Ioi 0,
          ENNReal.ofReal (c⁻¹ * TauCeti.Probability.chiSquaredPDFReal k (r2 / c)) ∂volume := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun (ht.inter measurableSet_Ioi) fun r2 _ ↦ ?_
        rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]

private lemma prod_withDensity_eq_restrict_withDensity
    {f₁ f₂ : ℝ → ℝ} (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_nonneg : ∀ a, 0 ≤ f₁ a) :
    Measure.prod
      (volume.withDensity (fun a ↦ ENNReal.ofReal (f₁ a)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r2 ↦ ENNReal.ofReal (f₂ r2))) =
    (volume.restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ))).withDensity
      (fun z ↦ ENNReal.ofReal (f₁ z.1 * f₂ z.2)) := by
  have hvol : (volume.restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ))) =
      (volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hvol]
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht]
  have hrect :
      ∫⁻ z in s ×ˢ t, ENNReal.ofReal (f₁ z.1 * f₂ z.2)
        ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) =
      ∫⁻ z, s.indicator (fun a ↦ ENNReal.ofReal (f₁ a)) z.1 *
        t.indicator (fun r2 ↦ ENNReal.ofReal (f₂ r2)) z.2
        ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [← lintegral_indicator (hs.prod ht)]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzs : z.1 ∈ s <;> by_cases hzt : z.2 ∈ t <;>
      simp [hzs, hzt, Set.mem_prod, ENNReal.ofReal_mul (hf₁_nonneg z.1)]
  rw [hrect, lintegral_prod _ (by fun_prop)]
  simp_rw [lintegral_const_mul _
    (by fun_prop : Measurable (t.indicator fun r2 ↦ ENNReal.ofReal (f₂ r2)))]
  rw [lintegral_mul_const _ (by fun_prop : Measurable (s.indicator fun a ↦ ENNReal.ofReal (f₁ a))),
    lintegral_indicator hs, lintegral_indicator ht]

/-- **Theorem 3.1 (Joint PDF on the Simplex)**: under isotropic Gaussian noise
$\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$ with $M \ge 2$, $\bm{v} \ne 0$,
and $\sigma > 0$, the first two normalized triangle edge coordinates $(x, y)$ have joint
Lebesgue density `simplexJointPDF M ‖v‖ σ x y` supported on `simplexEllipticalSupport`. -/
theorem hasLaw_simplexCoords_2d {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
      ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
    HasLaw (fun n ↦ ((simplexCoords v n).1, (simplexCoords v n).2.1))
      ((volume.restrict simplexEllipticalSupport).withDensity
        fun p ↦ ENNReal.ofReal (simplexJointPDF M ‖v‖ σ p.1 p.2)) P := by
  intro P
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hM1 : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  have hmeas_xy : Measurable (fun n ↦ ((simplexCoords v n).1, (simplexCoords v n).2.1)) := by
    simp only [simplexCoords_def, triangleFrobSq_def]
    fun_prop
  refine { aemeasurable := hmeas_xy.aemeasurable, map_eq := ?_ }
  obtain ⟨hlaw_par, hlaw_orth, hindep⟩ := hasLaw_noiseParallel_and_orthNormSq hM hv hσ
  let vσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hvσ : vσ ≠ 0 := by
    intro h0
    have : (vσ : ℝ) = 0 := congrArg NNReal.toReal h0
    dsimp [vσ] at this
    nlinarith
  let f₁ : ℝ → ℝ := gaussianPDFReal 0 vσ
  let f₂ : ℝ → ℝ := fun r2 ↦
    (σ ^ 2)⁻¹ * TauCeti.Probability.chiSquaredPDFReal ((M : ℝ) - 1) (r2 / σ ^ 2)
  have hlaw_prod :
      Measure.map (fun n ↦ (noiseParallel v n, noiseOrthNormSq v n)) P =
        (volume.restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ))).withDensity
          (fun z ↦ ENNReal.ofReal (f₁ z.1 * f₂ z.2)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      (measurable_noiseParallel v).aemeasurable
      (measurable_noiseOrthNormSq v).aemeasurable).mp hindep,
      hlaw_par.map_eq, hlaw_orth.map_eq, gaussianReal_of_var_ne_zero 0 hvσ,
      map_mul_chiSquaredMeasure_eq_withDensity hM1 (sq_pos_of_pos hσ)]
    have hgauss_eq : volume.withDensity (gaussianPDF 0 vσ) =
        volume.withDensity (fun a ↦ ENNReal.ofReal (f₁ a)) := rfl
    rw [hgauss_eq]
    exact prod_withDensity_eq_restrict_withDensity
      (measurable_gaussianPDFReal 0 vσ)
      ((TauCeti.Probability.measurable_chiSquaredPDFReal _).comp (by fun_prop) |>.const_mul _)
      (gaussianPDFReal_nonneg 0 vσ)
  have hcomp :
      (fun n ↦ ((simplexCoords v n).1, (simplexCoords v n).2.1)) =
        (fun z : ℝ × ℝ ↦ simplexForward ‖v‖ z.1 z.2) ∘
          fun n ↦ (noiseParallel v n, noiseOrthNormSq v n) := by
    funext n
    dsimp only [Function.comp_apply]
    rw [simplexCoords_eq_decomp hv n, simplexForward_def, triangleFrobSq_eq_decomp hv n]
  rw [hcomp, ← Measure.map_map (measurable_simplexForward ‖v‖)
    ((measurable_noiseParallel v).prodMk (measurable_noiseOrthNormSq v)), hlaw_prod,
    map_withDensity_of_open_bij isOpen_simplexEllipticalSupport
      (measurable_simplexForward ‖v‖)
      (fun z hz ↦ simplexForward_mem_ellipticalSupport hv_pos (Set.mem_prod.mp hz).2)
      (fun w hw ↦ simplexInv_mem_prod_Ioi hv_pos hw)
      (fun z hz ↦ simplexInv_left_inv hv_pos (Set.mem_prod.mp hz).2)
      (fun w hw ↦ simplexInv_right_inv hv_pos hw)
      (fun w hw ↦ hasFDerivAt_simplexInv ‖v‖ hw)
      (fun z ↦ f₁ z.1 * f₂ z.2)]
  refine withDensity_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_simplexEllipticalSupport.measurableSet]
  refine Filter.Eventually.of_forall fun ⟨x, y⟩ hp ↦ ?_
  have hx : 0 < x := ((mem_simplexEllipticalSupport_iff_raw (x, y)).mp hp).1
  have hq : 0 < simplexInvQ ‖v‖ x y := (simplexInvQ_pos_iff hv_pos hx).mpr hp
  have hq_nonneg : 0 ≤ simplexInvQ ‖v‖ x y / σ ^ 2 := div_nonneg hq.le (sq_nonneg σ)
  congr 1
  rw [abs_det_simplexInvFDeriv hv_pos hx y, simplexInv_def]
  dsimp only [f₁, f₂]
  rw [gaussianPDFReal_def, TauCeti.Probability.chiSquaredPDFReal_of_nonneg hq_nonneg,
    simplexJointPDF_def]
  dsimp only [vσ, NNReal.coe_mk]
  have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hexp_sub : -(simplexInvP ‖v‖ x y - 0) ^ 2 / (2 * σ ^ 2) =
      -(simplexInvP ‖v‖ x y ^ 2 / (2 * σ ^ 2)) := by ring
  have hexp_div : -(simplexInvQ ‖v‖ x y / σ ^ 2) / 2 =
      -(simplexInvQ ‖v‖ x y / (2 * σ ^ 2)) := by ring
  have hdeg_sub : ((M : ℝ) - 1) / 2 - 1 = ((M : ℝ) - 3) / 2 := by ring
  have hrpow_div : (simplexInvQ ‖v‖ x y / σ ^ 2) ^ (((M : ℝ) - 3) / 2) =
      simplexInvQ ‖v‖ x y ^ (((M : ℝ) - 3) / 2) / (σ ^ 2) ^ (((M : ℝ) - 3) / 2) :=
    Real.div_rpow hq.le (sq_nonneg σ) (((M : ℝ) - 3) / 2)
  have hsigma_pow : (σ ^ 2) * (σ ^ 2) ^ (((M : ℝ) - 3) / 2) = σ ^ (M - 1) := by
    calc
      (σ ^ 2) * (σ ^ 2) ^ (((M : ℝ) - 3) / 2)
        = (σ ^ 2) ^ (1 : ℝ) * (σ ^ 2) ^ (((M : ℝ) - 3) / 2) := by rw [Real.rpow_one]
      _ = (σ ^ 2) ^ (1 + ((M : ℝ) - 3) / 2) :=
          (Real.rpow_add (sq_pos_of_pos hσ) 1 (((M : ℝ) - 3) / 2)).symm
      _ = (σ ^ 2) ^ (((M : ℝ) - 1) / 2) := by congr 1; ring
      _ = σ ^ ((2 : ℝ) * (((M : ℝ) - 1) / 2)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hσ.le]
      _ = σ ^ (((M - 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
          congr 1
          ring
      _ = σ ^ (M - 1) := Real.rpow_natCast σ (M - 1)
  rw [hsqrt, hexp_sub, hdeg_sub, hexp_div, hrpow_div, one_div]
  have hσ2_ne : (σ ^ 2) ^ (((M : ℝ) - 3) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (sq_pos_of_pos hσ) _).ne'
  have hgam_ne : Real.Gamma (((M : ℝ) - 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (half_pos hM1)).ne'
  have h2pow_ne : (2 : ℝ) ^ (((M : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  have hσpow_ne : σ ^ (M - 1) ≠ 0 := pow_ne_zero _ hσ.ne'
  field_simp [hσ.ne', hσ2_ne, hgam_ne, h2pow_ne, hσpow_ne]
  exact hsigma_pow.symm

end SimplexDensity

/-! ### Simplex PLRV reconstruction and sign discrepancy repair (Corollary 1) -/

section SimplexPLRV

/-- Formula printed in Eq. `\label{eq:plrv-simplex}` of `arXiv:2608.01412v1` (Corollary 1),
which omits the leading minus sign on $(1 - x - 2y) / x$. -/
noncomputable def simplexPLRVPaperFormula (Δ σ x y : ℝ) : ℝ :=
  Δ ^ 2 / (2 * σ ^ 2) * ((x + 2 * y - 1) / x)

/-- Unfolding formula for `simplexPLRVPaperFormula`. -/
lemma simplexPLRVPaperFormula_def (Δ σ x y : ℝ) :
    simplexPLRVPaperFormula Δ σ x y = Δ ^ 2 / (2 * σ ^ 2) * ((x + 2 * y - 1) / x) := by rfl

/-- Corrected simplex PLRV reconstruction $L(x, y) = \frac{\Delta^2}{2\sigma^2} \cdot
\frac{1 - x - 2y}{x}$ matching `gaussianPLRVFormula v n σ`. -/
noncomputable def simplexPLRVFormula (Δ σ x y : ℝ) : ℝ :=
  Δ ^ 2 / (2 * σ ^ 2) * ((1 - x - 2 * y) / x)

/-- Unfolding formula for `simplexPLRVFormula`. -/
lemma simplexPLRVFormula_def (Δ σ x y : ℝ) :
    simplexPLRVFormula Δ σ x y = Δ ^ 2 / (2 * σ ^ 2) * ((1 - x - 2 * y) / x) := by rfl

/-- Exact reconstruction of the Gaussian PLRV from the first two simplex coordinates $(x, y)$
whenever $\bm{v} \ne \mathbf{0}$ and $\sigma \ne 0$. -/
theorem gaussianPLRVFormula_eq_simplexPLRVFormula {M : ℕ}
    {v n : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    gaussianPLRVFormula v n σ =
      simplexPLRVFormula ‖v‖ σ (simplexCoords v n).1 (simplexCoords v n).2.1 := by
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hS : 0 < triangleFrobSq v n := triangleFrobSq_pos_of_ne_zero hv n
  rw [gaussianPLRVFormula_def, simplexPLRVFormula_def, simplexCoords_def]
  dsimp only
  have hinner : 2 * ⟪n, v⟫ = ‖n + v‖ ^ 2 - ‖n‖ ^ 2 - ‖v‖ ^ 2 := by
    rw [norm_add_sq_real]
    ring
  have hS_def : triangleFrobSq v n = ‖v‖ ^ 2 + ‖n‖ ^ 2 + ‖n + v‖ ^ 2 :=
    triangleFrobSq_def v n
  field_simp [hv_norm, hσ, hS.ne']
  linarith [hS_def, hinner]

/-- For $\sigma \ne 0$ and neighboring datasets $\bm{x}, \bm{x}'$ with nonzero sensitivity
$\bm{v} = f(\bm{x}) - f(\bm{x}') \ne \mathbf{0}$, the measure-theoretic log-likelihood ratio
`MeasureTheory.llr` of the Gaussian mechanism agrees almost everywhere with the corrected simplex
PLRV reconstruction `simplexPLRVFormula`. -/
theorem ae_llr_gaussianMechanism_eq_simplexPLRVFormula {M : ℕ} {X : Type*}
    (f : X → EuclideanSpace ℝ (Fin M)) (x x' : X)
    (hv : sensitivityVec f x x' ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    let S : Matrix (Fin M) (Fin M) ℝ := (σ ^ 2) • 1
    ∀ᵐ s ∂multivariateGaussian (f x) S,
      llr (multivariateGaussian (f x) S) (multivariateGaussian (f x') S) s =
        simplexPLRVFormula ‖sensitivityVec f x x'‖ σ
          (simplexCoords (sensitivityVec f x x') (s - f x)).1
          (simplexCoords (sensitivityVec f x x') (s - f x)).2.1 := by
  intro S
  filter_upwards [ae_llr_gaussianMechanism_eq_plrv f x x' hσ] with s hs
  rw [hs, gaussianPLRVFormula_eq_simplexPLRVFormula hv hσ]

/-- The paper's printed Eq. `\label{eq:plrv-simplex}` is the exact negative of the true
Gaussian PLRV formula `simplexPLRVFormula`. -/
theorem simplexPLRVPaperFormula_eq_neg (Δ σ x y : ℝ) :
    simplexPLRVPaperFormula Δ σ x y = -simplexPLRVFormula Δ σ x y := by
  rw [simplexPLRVPaperFormula_def, simplexPLRVFormula_def]
  ring

/-- Concrete interior counterexample in $\mathbb{R}^2$ showing that at $\bm{v} = (1, 0)$,
$\mathbf{n} = (1, 1)$, and $\sigma = 1$, the simplex coordinates $(x, y) = (1/8, 1/4)$ lie strictly
inside `simplexEllipticalSupport`, yet `simplexPLRVPaperFormula` evaluates to $-3/2$ while the
true Gaussian PLRV equals $+3/2$. -/
theorem simplexPLRVPaperFormula_ne_gaussianPLRVFormula_example :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ((simplexCoords v n).1, (simplexCoords v n).2.1) ∈ simplexEllipticalSupport ∧
      gaussianPLRVFormula v n 1 = 3 / 2 ∧
      simplexPLRVPaperFormula ‖v‖ 1 (simplexCoords v n).1 (simplexCoords v n).2.1 = -(3 / 2) ∧
      simplexPLRVPaperFormula ‖v‖ 1 (simplexCoords v n).1 (simplexCoords v n).2.1 ≠
        gaussianPLRVFormula v n 1 := by
  intro v n
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [v]
  have hv_norm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  have hn_norm_sq : ‖n‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [n]
    norm_num
  have hnv_norm_sq : ‖n + v‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [v, n]
    norm_num
  have hinner : ⟪n, v⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [v, n]
  have hS : triangleFrobSq v n = 8 := by
    rw [triangleFrobSq_def, hv_norm_sq, hn_norm_sq, hnv_norm_sq]
    norm_num
  have hcoords : ((simplexCoords v n).1, (simplexCoords v n).2.1) = (1 / 8, 1 / 4) := by
    rw [simplexCoords_def]
    dsimp only
    rw [hv_norm_sq, hn_norm_sq, hS]
    norm_num
  have hell : ((simplexCoords v n).1, (simplexCoords v n).2.1) ∈ simplexEllipticalSupport := by
    rw [hcoords, mem_simplexEllipticalSupport_iff]
    norm_num
  have hplrv : gaussianPLRVFormula v n 1 = 3 / 2 := by
    rw [gaussianPLRVFormula_def, hinner, hv_norm_sq]
    norm_num
  have hpaper :
      simplexPLRVPaperFormula ‖v‖ 1 (simplexCoords v n).1 (simplexCoords v n).2.1 = -(3 / 2) := by
    rw [simplexPLRVPaperFormula_def, simplexCoords_def]
    dsimp only
    rw [hv_norm, hn_norm_sq, hS]
    norm_num
  refine ⟨hell, hplrv, hpaper, ?_⟩
  rw [hplrv, hpaper]
  norm_num

end SimplexPLRV

end Papers.arxiv_2608_01412
