module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damir Shamuratov, "Integral representations
   and asymptotic behaviors of the Multivariate Mittag-Leffler function", arXiv:2607.19103,
   https://arxiv.org/abs/2607.19103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.PathConnected

/-!
# Core Definitions for Multivariate Mittag-Leffler Functions and Hankel Contours

Defines the multivariate, three-variable, and two-variable Mittag-Leffler functions, the
Hankel contour regions $\Omega^{(-)}(\varepsilon; \eta)$ and $\Omega^{(+)}(\varepsilon; \eta)$,
the Hankel contour integral operator $\int_{\omega(\varepsilon; \eta)}$, and the auxiliary
parameter scalings $\beta_l$ and $\gamma_l$.

## Main declarations

- `Papers.arxiv_2607_19103.multivariateMittagLeffler`: the $n$-variable Mittag-Leffler function
  $E_{\alpha_1, \dots, \alpha_n}(z_1, \dots, z_n; \mu)$.
- `Papers.arxiv_2607_19103.threeVarMittagLeffler`: the three-variable Mittag-Leffler function
  $E_{\alpha, \beta, \gamma}(x, y, z; \mu)$.
- `Papers.arxiv_2607_19103.twoVarMittagLeffler`: the two-variable Mittag-Leffler function
  $E_{\alpha, \beta}(x, y; \mu)$.
- `Papers.arxiv_2607_19103.hankelLeftRegion`, `Papers.arxiv_2607_19103.hankelRightRegion`:
  the exterior region $\Omega^{(-)}(\varepsilon; \eta)$ to the left of $\omega(\varepsilon; \eta)$
  and the interior wedge $\Omega^{(+)}(\varepsilon; \eta)$ to the right of
  $\omega(\varepsilon; \eta)$.
- `Papers.arxiv_2607_19103.hankelContourIntegral`,
  `Papers.arxiv_2607_19103.hankelLogBranchIntegral`: Hankel contour integrals along
  $\omega(\varepsilon; \eta)$.
- `Papers.arxiv_2607_19103.betaScale`, `Papers.arxiv_2607_19103.gammaShift`,
  `Papers.arxiv_2607_19103.rescaledRadius`, `Papers.arxiv_2607_19103.rescaledAngle`:
  parameter scalings $\beta_l = (\prod_j \alpha_j) / \alpha_l$,
  $\gamma_l = \sum_j \alpha_j - \alpha_l$, $\varepsilon^{1/\beta_l}$, and $\eta / \beta_l$.

## Source correspondence

* `main__3_.tex` (`arXiv:2607.19103`):
  - Eq. `\label{multi variable ML}`: `multivariateMittagLeffler`.
  - Section 2: `hankelLeftRegion`, `hankelRightRegion`,
    `hankelContourIntegral`, `hankelLogBranchIntegral`, `twoVarMittagLeffler`,
    `threeVarMittagLeffler`.
  - Section 5: `betaScale`, `gammaShift`, `rescaledRadius`, `rescaledAngle`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2607_19103

/-! ### Multivariate, Three-Variable, and Two-Variable Mittag-Leffler Functions -/

/-- The $n$-variable Mittag-Leffler function
$$E_{\alpha_1, \dots, \alpha_n}(z_1, \dots, z_n; \mu) =
  \sum_{k_1, \dots, k_n = 0}^\infty
  \frac{\prod_{j=1}^n z_j^{k_j}}{\Gamma(\mu + \sum_{j=1}^n \alpha_j k_j)}.$$ -/
noncomputable def multivariateMittagLeffler {n : ℕ} (α : Fin n → ℂ) (μ : ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑' k : Fin n → ℕ,
    (∏ j : Fin n, z j ^ k j) / Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ))

/-- Definitional unfolding of `multivariateMittagLeffler`. -/
lemma multivariateMittagLeffler_def {n : ℕ} (α : Fin n → ℂ) (μ : ℂ) (z : Fin n → ℂ) :
    multivariateMittagLeffler α μ z =
      ∑' k : Fin n → ℕ,
        (∏ j : Fin n, z j ^ k j) / Complex.Gamma (μ + ∑ j : Fin n, α j * (k j : ℂ)) := rfl

/-- Zero-variable evaluation $E_{()}((); \mu) = \Gamma(\mu)^{-1}$. -/
@[simp, grind =]
theorem multivariateMittagLeffler_zero_vars (α : Fin 0 → ℂ) (μ : ℂ) (z : Fin 0 → ℂ) :
    multivariateMittagLeffler α μ z = (Complex.Gamma μ)⁻¹ := by
  rw [multivariateMittagLeffler_def, tsum_eq_single 0]
  · simp [one_div]
  · intro k hk
    exact (hk (Subsingleton.elim k 0)).elim

/-- One-variable reduction $E_{\alpha_0}(z_0; \mu) = E_{\alpha_0, \mu}(z_0)$. -/
theorem multivariateMittagLeffler_one (α : Fin 1 → ℂ) (μ : ℂ) (z : Fin 1 → ℂ) :
    multivariateMittagLeffler α μ z = Complex.mittagLeffler (α 0) μ (z 0) := by
  rw [multivariateMittagLeffler_def, Complex.mittagLeffler_def]
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  rw [← e.tsum_eq]
  congr 1; ext k
  have hd : (default : Fin 1) = 0 := Subsingleton.elim _ _
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, e, Equiv.funUnique_apply, hd]
  ring_nf

/-- Origin evaluation $E_{\alpha_1, \dots, \alpha_n}(0, \dots, 0; \mu) = \Gamma(\mu)^{-1}$. -/
@[simp, grind =]
theorem multivariateMittagLeffler_origin {n : ℕ} (α : Fin n → ℂ) (μ : ℂ) :
    multivariateMittagLeffler α μ 0 = (Complex.Gamma μ)⁻¹ := by
  rw [multivariateMittagLeffler_def, tsum_eq_single 0]
  · simp [one_div]
  · intro k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    have hprod : (∏ i : Fin n, (0 : ℂ) ^ k i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    simp [hprod]

/-- The three-variable Mittag-Leffler function
$$E_{\alpha, \beta, \gamma}(x, y, z; \mu) =
  \sum_{n, m, p = 0}^\infty \frac{x^n y^m z^p}{\Gamma(n\alpha + m\beta + p\gamma + \mu)}.$$ -/
noncomputable def threeVarMittagLeffler (α β γ x y z μ : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ × ℕ,
    x ^ p.1 * y ^ p.2.1 * z ^ p.2.2 /
      Complex.Gamma ((p.1 : ℂ) * α + (p.2.1 : ℂ) * β + (p.2.2 : ℂ) * γ + μ)

/-- Definitional unfolding of `threeVarMittagLeffler`. -/
lemma threeVarMittagLeffler_def (α β γ x y z μ : ℂ) :
    threeVarMittagLeffler α β γ x y z μ =
      ∑' p : ℕ × ℕ × ℕ,
        x ^ p.1 * y ^ p.2.1 * z ^ p.2.2 /
          Complex.Gamma ((p.1 : ℂ) * α + (p.2.1 : ℂ) * β + (p.2.2 : ℂ) * γ + μ) := rfl

/-- Equivalence between `threeVarMittagLeffler` and `multivariateMittagLeffler` on `Fin 3`. -/
theorem threeVarMittagLeffler_eq_multivariateMittagLeffler (α β γ x y z μ : ℂ) :
    threeVarMittagLeffler α β γ x y z μ =
      multivariateMittagLeffler ![α, β, γ] μ ![x, y, z] := by
  rw [threeVarMittagLeffler_def, multivariateMittagLeffler_def]
  let e : (Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ :=
    { toFun := fun k ↦ (k 0, k 1, k 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun k ↦ by
        ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by
        rcases p with ⟨a, b, c⟩; rfl }
  rw [← e.tsum_eq]
  congr 1; ext k
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, e, Equiv.coe_fn_mk]
  congr 1
  congr 1
  ring

/-- Origin evaluation $E_{\alpha, \beta, \gamma}(0, 0, 0; \mu) = \Gamma(\mu)^{-1}$. -/
@[simp, grind =]
theorem threeVarMittagLeffler_origin (α β γ μ : ℂ) :
    threeVarMittagLeffler α β γ 0 0 0 μ = (Complex.Gamma μ)⁻¹ := by
  rw [threeVarMittagLeffler_eq_multivariateMittagLeffler]
  have h0 : (![0, 0, 0] : Fin 3 → ℂ) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [h0, multivariateMittagLeffler_origin]

/-- The two-variable Mittag-Leffler function
$$E_{\alpha, \beta}(x, y; \mu) =
  \sum_{n, m = 0}^\infty \frac{x^n y^m}{\Gamma(n\alpha + m\beta + \mu)}.$$ -/
noncomputable def twoVarMittagLeffler (α β x y μ : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    x ^ p.1 * y ^ p.2 / Complex.Gamma ((p.1 : ℂ) * α + (p.2 : ℂ) * β + μ)

/-- Definitional unfolding of `twoVarMittagLeffler`. -/
lemma twoVarMittagLeffler_def (α β x y μ : ℂ) :
    twoVarMittagLeffler α β x y μ =
      ∑' p : ℕ × ℕ,
        x ^ p.1 * y ^ p.2 / Complex.Gamma ((p.1 : ℂ) * α + (p.2 : ℂ) * β + μ) := rfl

/-- Equivalence between `twoVarMittagLeffler` and `multivariateMittagLeffler` on `Fin 2`. -/
theorem twoVarMittagLeffler_eq_multivariateMittagLeffler (α β x y μ : ℂ) :
    twoVarMittagLeffler α β x y μ =
      multivariateMittagLeffler ![α, β] μ ![x, y] := by
  rw [twoVarMittagLeffler_def, multivariateMittagLeffler_def]
  let e : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
    { toFun := fun k ↦ (k 0, k 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun k ↦ by
        ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by
        rcases p with ⟨a, b⟩; rfl }
  rw [← e.tsum_eq]
  congr 1; ext k
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    e, Equiv.coe_fn_mk]
  congr 1
  congr 1; ring

/-- Origin evaluation $E_{\alpha, \beta}(0, 0; \mu) = \Gamma(\mu)^{-1}$. -/
@[simp, grind =]
theorem twoVarMittagLeffler_origin (α β μ : ℂ) :
    twoVarMittagLeffler α β 0 0 μ = (Complex.Gamma μ)⁻¹ := by
  rw [twoVarMittagLeffler_eq_multivariateMittagLeffler]
  have h0 : (![0, 0] : Fin 2 → ℂ) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [h0, multivariateMittagLeffler_origin]

/-! ### Hankel Contour Regions $\Omega^{(-)}$ and $\Omega^{(+)}$ -/

/-- The region $\Omega^{(-)}(\varepsilon; \eta)$ lying to the left of the Hankel contour
$\omega(\varepsilon; \eta)$ (containing the origin, the open disk $\|s\| < \varepsilon$, and
the exterior sector $\eta < |\arg s|$). -/
def hankelLeftRegion (ε η : ℝ) : Set ℂ :=
  {s : ℂ | ‖s‖ < ε ∨ η < |s.arg|}

/-- Membership characterization for `hankelLeftRegion`. -/
@[simp, grind =]
lemma mem_hankelLeftRegion_iff {ε η : ℝ} {s : ℂ} :
    s ∈ hankelLeftRegion ε η ↔ ‖s‖ < ε ∨ η < |s.arg| := Iff.rfl

/-- The region $\Omega^{(+)}(\varepsilon; \eta)$ lying to the right of the Hankel contour
$\omega(\varepsilon; \eta)$ (the truncated open sector
$\{\varepsilon < \|s\|,\ |\arg s| < \eta\}$). -/
def hankelRightRegion (ε η : ℝ) : Set ℂ :=
  {s : ℂ | ε < ‖s‖ ∧ |s.arg| < η}

/-- Membership characterization for `hankelRightRegion`. -/
@[simp, grind =]
lemma mem_hankelRightRegion_iff {ε η : ℝ} {s : ℂ} :
    s ∈ hankelRightRegion ε η ↔ ε < ‖s‖ ∧ |s.arg| < η := Iff.rfl

/-- `hankelLeftRegion` and `hankelRightRegion` are disjoint. -/
theorem disjoint_hankelLeftRegion_hankelRightRegion (ε η : ℝ) :
    Disjoint (hankelLeftRegion ε η) (hankelRightRegion ε η) := by
  rw [Set.disjoint_left]
  intro s hsL hsR
  rcases hsL with hnorm | harg
  · linarith [hsR.1]
  · linarith [hsR.2]

/-- The origin belongs to $\Omega^{(-)}(\varepsilon; \eta)$ whenever $\varepsilon > 0$. -/
theorem zero_mem_hankelLeftRegion {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    (0 : ℂ) ∈ hankelLeftRegion ε η := by
  simp [hε]

/-- Every point of norm strictly less than $\varepsilon$ lies in
$\Omega^{(-)}(\varepsilon; \eta)$. -/
theorem mem_hankelLeftRegion_of_norm_lt {ε η : ℝ} {s : ℂ} (hs : ‖s‖ < ε) :
    s ∈ hankelLeftRegion ε η :=
  Or.inl hs

private lemma abs_arg_gt_iff_re_lt_cos_mul_norm {ψ : ℝ} (hψ₀ : 0 < ψ) (hψπ : ψ < π) (z : ℂ) :
    ψ < |z.arg| ↔ z.re < Real.cos ψ * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp [not_lt.mpr hψ₀.le]
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hre : z.re = ‖z‖ * Real.cos z.arg := by
      have hpol := Complex.norm_mul_exp_arg_mul_I z
      calc z.re = (((‖z‖ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * I)).re := by rw [hpol]
        _ = ‖z‖ * Real.cos z.arg := by simp
    rw [hre, mul_comm (Real.cos ψ) ‖z‖, mul_lt_mul_iff_of_pos_left hnorm, ← Real.cos_abs z.arg]
    refine ⟨fun hlt ↦ Real.strictAntiOn_cos ⟨hψ₀.le, hψπ.le⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hlt, fun hlt ↦ ?_⟩
    by_contra hle
    push Not at hle
    exact not_lt.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hψπ.le hle) hlt

private lemma abs_arg_lt_iff_cos_mul_norm_lt_re {ψ : ℝ} (hψ₀ : 0 < ψ) (hψπ : ψ ≤ π)
    {z : ℂ} (hz : z ≠ 0) :
    |z.arg| < ψ ↔ Real.cos ψ * ‖z‖ < z.re := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : z.re = ‖z‖ * Real.cos z.arg := by
    have hpol := Complex.norm_mul_exp_arg_mul_I z
    calc z.re = (((‖z‖ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * I)).re := by rw [hpol]
      _ = ‖z‖ * Real.cos z.arg := by simp
  rw [hre, mul_comm (Real.cos ψ) ‖z‖, mul_lt_mul_iff_of_pos_left hnorm, ← Real.cos_abs z.arg]
  refine ⟨fun hlt ↦ Real.strictAntiOn_cos ⟨abs_nonneg _, le_trans hlt.le hψπ⟩
    ⟨hψ₀.le, hψπ⟩ hlt, fun hlt ↦ ?_⟩
  by_contra hle
  push Not at hle
  exact not_lt.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hψ₀.le (Complex.abs_arg_le_pi z) hle) hlt

/-- $\Omega^{(-)}(\varepsilon; \eta)$ is open for all $\varepsilon \in \mathbb{R}$ and
$0 < \eta \le \pi$. -/
theorem isOpen_hankelLeftRegion (ε : ℝ) {η : ℝ} (hη₀ : 0 < η) (hηπ : η ≤ π) :
    IsOpen (hankelLeftRegion ε η) := by
  rcases hηπ.eq_or_lt with rfl | hlt
  · have heq : hankelLeftRegion ε π = {s : ℂ | ‖s‖ < ε} := by
      ext s
      simp only [mem_hankelLeftRegion_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
      intro hgt
      linarith [Complex.abs_arg_le_pi s]
    rw [heq]
    exact isOpen_lt continuous_norm continuous_const
  · have heq : hankelLeftRegion ε η =
        {s : ℂ | ‖s‖ < ε} ∪ {s : ℂ | s.re < Real.cos η * ‖s‖} := by
      ext s
      simp only [mem_hankelLeftRegion_iff, Set.mem_union, Set.mem_ofPred_eq,
        abs_arg_gt_iff_re_lt_cos_mul_norm hη₀ hlt]
    rw [heq]
    exact (isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt Complex.continuous_re (continuous_const.mul continuous_norm))

/-- $\Omega^{(+)}(\varepsilon; \eta)$ is open for all $\varepsilon \ge 0$ and
$0 < \eta \le \pi$. -/
theorem isOpen_hankelRightRegion {ε : ℝ} (hε : 0 ≤ ε) {η : ℝ} (hη₀ : 0 < η) (hηπ : η ≤ π) :
    IsOpen (hankelRightRegion ε η) := by
  have heq : hankelRightRegion ε η =
      {s : ℂ | ε < ‖s‖} ∩ {s : ℂ | Real.cos η * ‖s‖ < s.re} := by
    ext s
    simp only [mem_hankelRightRegion_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hn, ha⟩ ↦ ?_, fun ⟨hn, hr⟩ ↦ ?_⟩
    · have hs : s ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hε hn)
      exact ⟨hn, (abs_arg_lt_iff_cos_mul_norm_lt_re hη₀ hηπ hs).mp ha⟩
    · have hs : s ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hε hn)
      exact ⟨hn, (abs_arg_lt_iff_cos_mul_norm_lt_re hη₀ hηπ hs).mpr hr⟩
  rw [heq]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt (continuous_const.mul continuous_norm) Complex.continuous_re)

/-- $\Omega^{(-)}(\varepsilon; \eta)$ is star-convex with center $0$ for $\varepsilon > 0$. -/
theorem starConvex_hankelLeftRegion {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    StarConvex ℝ (0 : ℂ) (hankelLeftRegion ε η) := by
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add, mem_hankelLeftRegion_iff]
  rcases hz with hnorm | harg
  · left
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
    nlinarith [norm_nonneg z]
  · rcases hb.eq_or_lt with rfl | hbpos
    · left; simp [hε]
    · right
      rwa [Complex.real_smul, Complex.arg_real_mul z hbpos]

/-- $\Omega^{(-)}(\varepsilon; \eta)$ is preconnected for $\varepsilon > 0$. -/
theorem isPreconnected_hankelLeftRegion {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    IsPreconnected (hankelLeftRegion ε η) :=
  ((starConvex_hankelLeftRegion hε η).isPathConnected
    (zero_mem_hankelLeftRegion hε η)).isConnected.isPreconnected

/-! ### Parameter Scalings $\beta_l$, $\gamma_l$, $\varepsilon_{\alpha_l}$, $\eta_{\alpha_l}$ -/

/-- Auxiliary product parameter $\beta_l = \left(\prod_{j=1}^n \alpha_j\right) / \alpha_l$. -/
noncomputable def betaScale {n : ℕ} (α : Fin n → ℝ) (l : Fin n) : ℝ :=
  (∏ j : Fin n, α j) / α l

/-- Definitional unfolding of `betaScale`. -/
lemma betaScale_def {n : ℕ} (α : Fin n → ℝ) (l : Fin n) :
    betaScale α l = (∏ j : Fin n, α j) / α l := rfl

/-- Auxiliary sum parameter $\gamma_l = \sum_{j=1}^n \alpha_j - \alpha_l$. -/
def gammaShift {n : ℕ} (α : Fin n → ℝ) (l : Fin n) : ℝ :=
  (∑ j : Fin n, α j) - α l

/-- Definitional unfolding of `gammaShift`. -/
lemma gammaShift_def {n : ℕ} (α : Fin n → ℝ) (l : Fin n) :
    gammaShift α l = (∑ j : Fin n, α j) - α l := rfl

/-- Rescaled contour radius $\varepsilon^{1 / b}$. -/
noncomputable def rescaledRadius (ε b : ℝ) : ℝ :=
  ε ^ (1 / b)

/-- Definitional unfolding of `rescaledRadius`. -/
lemma rescaledRadius_def (ε b : ℝ) : rescaledRadius ε b = ε ^ (1 / b) := rfl

/-- Rescaled contour angle $\eta / b$. -/
noncomputable def rescaledAngle (η b : ℝ) : ℝ :=
  η / b

/-- Definitional unfolding of `rescaledAngle`. -/
lemma rescaledAngle_def (η b : ℝ) : rescaledAngle η b = η / b := rfl

/-- Identity $\beta_l \alpha_l = \prod_{j=1}^n \alpha_j$ when $\alpha_l \ne 0$. -/
theorem betaScale_mul_self {n : ℕ} (α : Fin n → ℝ) (l : Fin n) (hα : α l ≠ 0) :
    betaScale α l * α l = ∏ j : Fin n, α j := by
  rw [betaScale_def, div_mul_cancel₀ _ hα]

/-- Positivity of $\beta_l$ when $\alpha_j > 0$ for all $j$. -/
theorem betaScale_pos {n : ℕ} {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) (l : Fin n) :
    0 < betaScale α l :=
  div_pos (Finset.prod_pos fun j _ ↦ hα j) (hα l)

/-- Identity $\gamma_l + \alpha_l = \sum_{j=1}^n \alpha_j$. -/
@[simp]
theorem gammaShift_add_self {n : ℕ} (α : Fin n → ℝ) (l : Fin n) :
    gammaShift α l + α l = ∑ j : Fin n, α j := by
  rw [gammaShift_def, sub_add_cancel]

/-- Positivity of `rescaledRadius ε b` for $\varepsilon > 0$. -/
theorem rescaledRadius_pos {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    0 < rescaledRadius ε b :=
  Real.rpow_pos_of_pos hε (1 / b)

/-- Scaling identity $(\varepsilon^{1 / b_1})^{b_1 / b_2} = \varepsilon^{1 / b_2}$ for
$\varepsilon > 0$ and $b_1 \ne 0$. -/
theorem rescaledRadius_rpow_div {ε b₁ b₂ : ℝ} (hε : 0 < ε) (hb₁ : b₁ ≠ 0) :
    (rescaledRadius ε b₁) ^ (b₁ / b₂) = rescaledRadius ε b₂ := by
  rw [rescaledRadius_def, rescaledRadius_def, ← Real.rpow_mul hε.le]
  congr 1
  field_simp [hb₁]

/-! ### Hankel Contour Integrals Along $\omega(\varepsilon; \eta)$ -/

/-- Hankel contour integral $\int_{\omega(\varepsilon; \eta)} g(s)\,\mathrm{d}s$ parameterized in
log-polar coordinates $s = \mathrm{e}^w$ with $a = \log \varepsilon$ and angle $\eta$. -/
noncomputable def hankelContourIntegral (ε η : ℝ) (g : ℂ → ℂ) : ℂ :=
  Complex.hankelLogPolarIntegral (Real.log ε) η (fun w ↦ g (Complex.exp w) * Complex.exp w)

/-- Definitional unfolding of `hankelContourIntegral`. -/
lemma hankelContourIntegral_def (ε η : ℝ) (g : ℂ → ℂ) :
    hankelContourIntegral ε η g =
      Complex.hankelLogPolarIntegral (Real.log ε) η
        (fun w ↦ g (Complex.exp w) * Complex.exp w) := rfl

/-- Log-polar Hankel contour integral $\int_{\omega(\varepsilon; \eta)} F_{\log}(w)\,\mathrm{d}s$,
evaluating fractional powers along the continuous branch $s^c = \mathrm{e}^{c w}$ on
$w \in \{u \pm \mathrm{i}\eta,\ \log\varepsilon + \mathrm{i}\theta\}$. This agrees with
`hankelContourIntegral` for $0 < \eta < \pi$ and extends continuously to the keyhole contour
$\eta = \pi$. -/
noncomputable def hankelLogBranchIntegral (ε η : ℝ) (f : ℂ → ℂ) : ℂ :=
  Complex.hankelLogPolarIntegral (Real.log ε) η (fun w ↦ f w * Complex.exp w)

/-- Definitional unfolding of `hankelLogBranchIntegral`. -/
lemma hankelLogBranchIntegral_def (ε η : ℝ) (f : ℂ → ℂ) :
    hankelLogBranchIntegral ε η f =
      Complex.hankelLogPolarIntegral (Real.log ε) η (fun w ↦ f w * Complex.exp w) := rfl

/-- When $0 < \eta < \pi$ and $f(w) = g(\mathrm{e}^w)$ on $\{|\mathrm{Im}(w)| \le \eta\}$,
`hankelLogBranchIntegral` agrees identically with `hankelContourIntegral`. -/
theorem hankelLogBranchIntegral_eq_hankelContourIntegral {ε η : ℝ} (hη₀ : 0 < η)
    {f g : ℂ → ℂ}
    (hfg : ∀ w : ℂ, |w.im| ≤ η → f w = g (Complex.exp w)) :
    hankelLogBranchIntegral ε η f = hankelContourIntegral ε η g := by
  rw [hankelLogBranchIntegral_def, hankelContourIntegral_def,
    Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def]
  have hpos : (∫ u in Set.Ioi (Real.log ε), f ((u : ℂ) + (η : ℂ) * I) *
        Complex.exp ((u : ℂ) + (η : ℂ) * I)) =
      ∫ u in Set.Ioi (Real.log ε), g (Complex.exp ((u : ℂ) + (η : ℂ) * I)) *
        Complex.exp ((u : ℂ) + (η : ℂ) * I) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hfg _ (by simp [abs_of_pos hη₀])]
  have hneg : (∫ u in Set.Ioi (Real.log ε), f ((u : ℂ) - (η : ℂ) * I) *
        Complex.exp ((u : ℂ) - (η : ℂ) * I)) =
      ∫ u in Set.Ioi (Real.log ε), g (Complex.exp ((u : ℂ) - (η : ℂ) * I)) *
        Complex.exp ((u : ℂ) - (η : ℂ) * I) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hfg _ (by simp [abs_of_pos hη₀])]
  have harc : (∫ θ in -η..η, f ((Real.log ε : ℂ) + (θ : ℂ) * I) *
        Complex.exp ((Real.log ε : ℂ) + (θ : ℂ) * I)) =
      ∫ θ in -η..η, g (Complex.exp ((Real.log ε : ℂ) + (θ : ℂ) * I)) *
        Complex.exp ((Real.log ε : ℂ) + (θ : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    rw [hfg _ (by simpa using abs_le.mpr hθ)]
  rw [hpos, hneg, harc]

/-- On the open strip $|\mathrm{Im}(w)| < \pi$, the principal complex power
$(\mathrm{e}^w)^c$ equals $\mathrm{e}^{c w}$. -/
theorem exp_cpow_eq_exp_mul {w c : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im < π) :
    (Complex.exp w) ^ c = Complex.exp (c * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w),
    Complex.log_exp hw₁ hw₂.le, mul_comm]

end Papers.arxiv_2607_19103
