module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22084.AsymptoticAndEigenvectorBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Asymptotic Eigenvalue Bounds

This module formalizes Section 3.2 (`thm:boundeige2`) of Francesco Hrobat and Yuji Nakatsukasa,
*Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices* (`arXiv:2602.22084`),
building on `Papers.arxiv-2602.22084.AsymptoticAndEigenvectorBounds`:

1. **Biorthogonal inner-product decomposition**: expansion of the denominator
   `⟪y_i(s), x_i(s)⟫_𝕜 = 1 + ⟪ℓ_i^{(0)}(s), r_i^{(0)}(s)⟫_𝕜` using orthogonality of the zeroth-
   order residuals to `e_i`.
2. **Derivative and integrated eigenvalue bounds (`thm:boundeige2`)**: pointwise bound on
   `‖deriv (eigBranchVal d E i) s‖` via the derivative formula `lem:derivative`, followed by
   integration on `[0, t]` to establish both the refined `‖B(i, :)‖`, `‖B(:, i)‖` bound and the
   spectral-gap ratio bound in terms of `ρ_i = ‖E‖ / eigGap d i` for `3 * ‖E‖ < eigGap d i` and
   `t ∈ Set.Icc 0 1`.

## Main declarations

- `inner_eigBranchLeftVec_eigBranchRightVec_eq`: denominator identity
  `⟪eigBranchLeftVec d E i s, eigBranchRightVec d E i s⟫_𝕜 = 1 + ⟪ℓ_i^{(0)}(s), r_i^{(0)}(s)⟫_𝕜`.
- `norm_deriv_eigBranchVal_le`: pointwise upper bound on `‖deriv (eigBranchVal d E i) s‖`.
- `thm_boundeige2`: integrated non-asymptotic eigenvalue perturbation bounds (`thm:boundeige2`).

## Source correspondence

- Subsection 3.2, `\label{thm:boundeige2}` (`main.tex`, lines
  693–726): `inner_eigBranchLeftVec_eigBranchRightVec_eq`, `norm_deriv_eigBranchVal_le`,
  `thm_boundeige2`.

## Formalization Notes

- In the second display inequality of `thm:boundeige2` (`arXiv:2602.22084`, `main.tex` line 702),
  the numerator writes `\frac{\rho_i^2}{1 - \rho_i}` instead of `\frac{\rho_i^2}{1 - 2\rho_i}`
  (while the denominator has `1 - 2\rho_i - \frac{\rho_i^2}{1 - 2\rho_i}`). Because
  `(1 - 2\rho_i)^{-1} > (1 - \rho_i)^{-1}` for `0 < \rho_i < 1 / 3`, the printed second RHS is
  strictly smaller than the first RHS whenever `‖B(i, :)‖ = ‖B(:, i)‖ = \rho_i > 0` and `t > 0`
  (a concrete `2 × 2` matrix counterexample is formalized in `ErrataWitnesses.lean` as
  `thm_boundeige2_rhs_counterexample`). We formalize `thm_boundeige2` with the repaired numerator
  `1 - 2 * \rho_i`.
-/

public section

namespace Papers.arxiv_2602_22084

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology ComplexOrder NNReal Interval

/-! ### Non-Asymptotic Eigenvalue Bounds (`thm:boundeige2`) -/

section NonAsymptoticEigenvalueBounds

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]

private lemma algebraic_deriv_bound_eq {u v w a : ℝ} (ha : a ≠ 0) :
    (u / a + v / a ^ 2) / (1 - w / a ^ 2) = (u + v / a) / (a - w / a) := by
  field [ha]

private lemma three_mul_abs_lt_of_mem_Icc {eta a t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h3 : 3 * a < eta) (ha : 0 ≤ a) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    3 * |s| * a < eta := by
  have hs_le_one : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2.trans ht.2
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le_one zero_le_three) ha]

private lemma one_sub_two_rho_pos {rho : ℝ} (h3 : 3 * rho < 1) :
    0 < 1 - 2 * rho := by linarith

private lemma denom_boundeige2_pos {rho : ℝ} (h3 : 3 * rho < 1) :
    0 < 1 - 2 * rho - rho ^ 2 / (1 - 2 * rho) := by
  have ha : 0 < 1 - 2 * rho := one_sub_two_rho_pos h3
  rw [sub_pos, div_lt_iff₀ ha]
  nlinarith

private lemma eigBranchVal_integral_eq {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hgap3 : 3 * ‖E‖ < eigGap d i) :
    eigBranchVal d E i t - d i = ∫ s in (0 : ℝ)..t, deriv (eigBranchVal d E i) s := by
  let U : Set ℝ := {s : ℝ | 3 * |s| * ‖E‖ < eigGap d i}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hsub : Set.uIcc (0 : ℝ) t ⊆ U := by
    rw [Set.uIcc_of_le ht.1]
    intro s hs
    exact three_mul_abs_lt_of_mem_Icc ht hgap3 (norm_nonneg E) hs
  have hcd : ContDiffOn ℝ ⊤ (eigBranchVal d E i) U :=
    fun s hs ↦ (contDiffAt_eigBranchVal hd E i hs).contDiffWithinAt
  have hdiff : ∀ s ∈ Set.uIcc (0 : ℝ) t, DifferentiableAt ℝ (eigBranchVal d E i) s :=
    fun s hs ↦ (contDiffAt_eigBranchVal hd E i (hsub hs)).differentiableAt (by simp)
  have hcont_deriv : ContinuousOn (deriv (eigBranchVal d E i)) (Set.uIcc (0 : ℝ) t) :=
    (hcd.continuousOn_deriv_of_isOpen hU_open (by simp)).mono hsub
  have hint := intervalIntegral.integral_deriv_eq_sub hdiff hcont_deriv.intervalIntegrable
  simpa [eigBranchVal_zero] using hint.symm

private lemma norm_eigResidual0_eigBranchRightVec_le_static {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hgap3 : 3 * ‖E‖ < eigGap d i) :
    ‖eigResidual0 i (eigBranchRightVec d E i s)‖ ≤
      (s * ‖colVec (canonicalCommutatorPartner d E) i‖) / (1 - 2 * (‖E‖ / eigGap d i)) := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i :=
    three_mul_abs_lt_of_mem_Icc ⟨hs0, hs1⟩ hgap3 (norm_nonneg E) ⟨hs0, le_rfl⟩
  have hbounds := eigBranchRightVec_residual_bounds hd hE i hs3
  have hlam : ‖eigBranchVal d E i s - d i‖ ≤ s * ‖E‖ := by
    simpa [abs_of_nonneg hs0] using norm_eigBranchVal_sub_le hd hE i hs3
  have h3rho : 3 * (‖E‖ / eigGap d i) < 1 := by
    rw [← mul_div_assoc, div_lt_one hgap]; exact hgap3
  have ha_pos : 0 < 1 - 2 * (‖E‖ / eigGap d i) := one_sub_two_rho_pos h3rho
  have hden_le : 1 - 2 * (‖E‖ / eigGap d i) ≤
      1 - (‖eigBranchVal d E i s - d i‖ + s * ‖E‖) / eigGap d i := by
    have h1 : ‖eigBranchVal d E i s - d i‖ + s * ‖E‖ ≤ 2 * ‖E‖ := by
      nlinarith [norm_nonneg E]
    have h2 : (‖eigBranchVal d E i s - d i‖ + s * ‖E‖) / eigGap d i ≤
        2 * (‖E‖ / eigGap d i) := by
      rw [show 2 * (‖E‖ / eigGap d i) = (2 * ‖E‖) / eigGap d i from by ring]
      exact div_le_div_of_nonneg_right h1 hgap.le
    linarith
  have hres := hbounds.1.1
  rw [abs_of_nonneg hs0] at hres
  exact hres.trans (div_le_div_of_nonneg_left (by positivity) ha_pos hden_le)

private lemma norm_leftEigResidual0_eigBranchLeftVec_le_static {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hgap3 : 3 * ‖E‖ < eigGap d i) :
    ‖leftEigResidual0 i (eigBranchLeftVec d E i s)‖ ≤
      (s * ‖rowVec (canonicalCommutatorPartner d E) i‖) / (1 - 2 * (‖E‖ / eigGap d i)) := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i :=
    three_mul_abs_lt_of_mem_Icc ⟨hs0, hs1⟩ hgap3 (norm_nonneg E) ⟨hs0, le_rfl⟩
  have hlam : ‖eigBranchVal d E i s - d i‖ ≤ s * ‖E‖ := by
    simpa [abs_of_nonneg hs0] using norm_eigBranchVal_sub_le hd hE i hs3
  have hsE : s * ‖E‖ ≤ ‖E‖ := mul_le_of_le_one_left (norm_nonneg E) hs1
  have hbounds := leftEigenvector_residual_bounds hd hE (eigBranchLeftVec_apply_self d E i s)
    (eigBranchLeftVec_mulVec hd hE i hs3) (by linarith) (by linarith)
  have h3rho : 3 * (‖E‖ / eigGap d i) < 1 := by
    rw [← mul_div_assoc, div_lt_one hgap]; exact hgap3
  have ha_pos : 0 < 1 - 2 * (‖E‖ / eigGap d i) := one_sub_two_rho_pos h3rho
  have hden_le : 1 - 2 * (‖E‖ / eigGap d i) ≤
      1 - (‖eigBranchVal d E i s - d i‖ + s * ‖E‖) / eigGap d i := by
    have h1 : ‖eigBranchVal d E i s - d i‖ + s * ‖E‖ ≤ 2 * ‖E‖ := by linarith
    have h2 : (‖eigBranchVal d E i s - d i‖ + s * ‖E‖) / eigGap d i ≤
        2 * (‖E‖ / eigGap d i) := by
      rw [show 2 * (‖E‖ / eigGap d i) = (2 * ‖E‖) / eigGap d i from by ring]
      exact div_le_div_of_nonneg_right h1 hgap.le
    linarith
  have hres := hbounds.1.1
  rw [abs_of_nonneg hs0] at hres
  exact hres.trans (div_le_div_of_nonneg_left (by positivity) ha_pos hden_le)

/-- Denominator decomposition `⟪y_i(s), x_i(s)⟫_𝕜 = 1 + ⟪ℓ_i^{(0)}(s), r_i^{(0)}(s)⟫_𝕜`
from the proof of `thm:boundeige2`, using `e_i ⊥ r_i^{(0)}(s)` and `e_i ⊥ ℓ_i^{(0)}(s)`. -/
theorem inner_eigBranchLeftVec_eigBranchRightVec_eq {d : n → 𝕜}
    (E : Matrix n n 𝕜) (i : n) (s : ℝ) :
    ⟪eigBranchLeftVec d E i s, eigBranchRightVec d E i s⟫_𝕜 =
      1 + ⟪leftEigResidual0 i (eigBranchLeftVec d E i s),
        eigResidual0 i (eigBranchRightVec d E i s)⟫_𝕜 := by
  let e : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Pi.single i (1 : 𝕜))
  let r0 := eigResidual0 i (eigBranchRightVec d E i s)
  let l0 := leftEigResidual0 i (eigBranchLeftVec d E i s)
  have hx : eigBranchRightVec d E i s = e + r0 := by
    dsimp only [e, r0]; rw [eigResidual0_def]; abel
  have hy : eigBranchLeftVec d E i s = e + l0 := by
    dsimp only [e, l0]; rw [leftEigResidual0_def]; abel
  have hr0_i : r0 i = 0 := by simp [r0]
  have hl0_i : l0 i = 0 := by simp [l0]
  have hee : ⟪e, e⟫_𝕜 = 1 := by simp [e]
  have her : ⟪e, r0⟫_𝕜 = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [e, hr0_i]
    · intro j _ hj; simp [e, hj]
    · simp
  have hle : ⟪l0, e⟫_𝕜 = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [e, hl0_i]
    · intro j _ hj; simp [e, hj]
    · simp
  conv_lhs => rw [hy, hx]
  rw [inner_add_left, inner_add_right, inner_add_right, hee, her, hle]
  ring

private lemma inner_eigBranchLeftVec_mulVec_eigBranchRightVec_eq {d : n → 𝕜}
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) (s : ℝ) :
    ⟪eigBranchLeftVec d E i s, WithLp.toLp 2 (E *ᵥ (eigBranchRightVec d E i s).ofLp)⟫_𝕜 =
      ⟪leftEigResidual0 i (eigBranchLeftVec d E i s), WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 +
      ⟪WithLp.toLp 2 (Pi.single i 1),
        WithLp.toLp 2 (E *ᵥ (eigResidual0 i (eigBranchRightVec d E i s)).ofLp)⟫_𝕜 +
      ⟪leftEigResidual0 i (eigBranchLeftVec d E i s),
        WithLp.toLp 2 (E *ᵥ (eigResidual0 i (eigBranchRightVec d E i s)).ofLp)⟫_𝕜 := by
  let e : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Pi.single i (1 : 𝕜))
  let r0 := eigResidual0 i (eigBranchRightVec d E i s)
  let l0 := leftEigResidual0 i (eigBranchLeftVec d E i s)
  have hx : eigBranchRightVec d E i s = e + r0 := by
    dsimp only [e, r0]; rw [eigResidual0_def]; abel
  have hy : eigBranchLeftVec d E i s = e + l0 := by
    dsimp only [e, l0]; rw [leftEigResidual0_def]; abel
  have hEx : WithLp.toLp 2 (E *ᵥ (eigBranchRightVec d E i s).ofLp) =
      WithLp.toLp 2 (E *ᵥ e.ofLp) + WithLp.toLp 2 (E *ᵥ r0.ofLp) := by
    conv_lhs => rw [hx]
    rw [WithLp.ofLp_add, Matrix.mulVec_add]; rfl
  have hee : ⟪e, WithLp.toLp 2 (E *ᵥ e.ofLp)⟫_𝕜 = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [e, hE i]
    · intro j _ hj; simp [e, hj]
    · simp
  conv_lhs => rw [hy]
  rw [hEx, inner_add_left, inner_add_right, inner_add_right, hee]
  change 0 + ⟪e, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 +
      (⟪l0, WithLp.toLp 2 (E *ᵥ e.ofLp)⟫_𝕜 + ⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜) = _
  ring

/-- Pointwise bound on `‖deriv (eigBranchVal d E i) s‖` for `s ∈ Set.Icc 0 t` when
`3 * ‖E‖ < eigGap d i`. -/
theorem norm_deriv_eigBranchVal_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hgap3 : 3 * ‖E‖ < eigGap d i)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    let B := canonicalCommutatorPartner d E
    let rho := ‖E‖ / eigGap d i
    let bRow := ‖rowVec B i‖
    let bCol := ‖colVec B i‖
    ‖deriv (eigBranchVal d E i) s‖ ≤
      (s * ‖E‖ * (bRow + bCol) + s ^ 2 * ‖E‖ * bRow * bCol / (1 - 2 * rho)) /
        (1 - 2 * rho - bRow * bCol / (1 - 2 * rho)) := by
  dsimp only
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2.trans ht.2
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i :=
    three_mul_abs_lt_of_mem_Icc ht hgap3 (norm_nonneg E) hs
  have hderiv : deriv (eigBranchVal d E i) s =
      ⟪eigBranchLeftVec d E i s, WithLp.toLp 2 (E *ᵥ (eigBranchRightVec d E i s).ofLp)⟫_𝕜 /
        ⟪eigBranchLeftVec d E i s, eigBranchRightVec d E i s⟫_𝕜 :=
    (hasDerivAt_eigBranchVal hd hE i hs3).deriv
  rw [hderiv, norm_div]
  set B := canonicalCommutatorPartner d E
  set rho := ‖E‖ / eigGap d i
  set bRow := ‖rowVec B i‖
  set bCol := ‖colVec B i‖
  set a := 1 - 2 * rho
  have hrho_nn : 0 ≤ rho := by positivity
  have h3rho : 3 * rho < 1 := by
    dsimp only [rho]; rw [← mul_div_assoc, div_lt_one hgap]; exact hgap3
  have ha_pos : 0 < a := one_sub_two_rho_pos h3rho
  have hden_rho_pos : 0 < a - rho ^ 2 / a := denom_boundeige2_pos h3rho
  have hbRow_le : bRow ≤ rho := norm_rowVec_canonicalCommutatorPartner_le hd E i
  have hbCol_le : bCol ≤ rho := norm_colVec_canonicalCommutatorPartner_le hd E i
  have hden_pos : 0 < a - bRow * bCol / a := by
    have hprod : bRow * bCol ≤ rho ^ 2 :=
      (mul_le_mul hbRow_le hbCol_le (norm_nonneg _) hrho_nn).trans_eq (sq rho).symm
    have hdiv : bRow * bCol / a ≤ rho ^ 2 / a := div_le_div_of_nonneg_right hprod ha_pos.le
    linarith
  have hr0_le : ‖eigResidual0 i (eigBranchRightVec d E i s)‖ ≤ s * bCol / a :=
    norm_eigResidual0_eigBranchRightVec_le_static hd hE i hs0 hs1 hgap3
  have hl0_le : ‖leftEigResidual0 i (eigBranchLeftVec d E i s)‖ ≤ s * bRow / a :=
    norm_leftEigResidual0_eigBranchLeftVec_le_static hd hE i hs0 hs1 hgap3
  let e : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Pi.single i (1 : 𝕜))
  have he_norm : ‖e‖ = 1 := by
    have h1 : e = PiLp.single 2 i (1 : 𝕜) := by
      ext j; simp [e, PiLp.single_apply, Pi.single_apply]
    rw [h1, PiLp.norm_single, norm_one]
  have hEe_norm : ‖WithLp.toLp 2 (E *ᵥ (Pi.single i (1 : 𝕜)))‖ ≤ ‖E‖ := by
    change ‖WithLp.toLp 2 (E *ᵥ e.ofLp)‖ ≤ ‖E‖
    have h := E.l2_opNorm_mulVec e
    rwa [he_norm, mul_one] at h
  have hnum_le :
      ‖⟪eigBranchLeftVec d E i s, WithLp.toLp 2 (E *ᵥ (eigBranchRightVec d E i s).ofLp)⟫_𝕜‖ ≤
        (s * ‖E‖ * (bRow + bCol)) / a + (s ^ 2 * ‖E‖ * bRow * bCol) / a ^ 2 := by
    rw [inner_eigBranchLeftVec_mulVec_eigBranchRightVec_eq hE i s]
    set l0 : EuclideanSpace 𝕜 n := leftEigResidual0 i (eigBranchLeftVec d E i s)
    set r0 : EuclideanSpace 𝕜 n := eigResidual0 i (eigBranchRightVec d E i s)
    have ht1 : ‖⟪l0, WithLp.toLp 2 (E *ᵥ (Pi.single i (1 : 𝕜)))⟫_𝕜‖ ≤
        (s * bRow / a) * ‖E‖ :=
      (norm_inner_le_norm l0
        (WithLp.toLp 2 (E *ᵥ (Pi.single i (1 : 𝕜))) : EuclideanSpace 𝕜 n)).trans
        (mul_le_mul hl0_le hEe_norm (norm_nonneg _) (by positivity))
    have ht2 : ‖⟪e, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜‖ ≤ ‖E‖ * (s * bCol / a) := by
      have h2 := (norm_inner_le_norm (𝕜 := 𝕜) e
        (WithLp.toLp 2 (E *ᵥ r0.ofLp) : EuclideanSpace 𝕜 n)).trans
        (mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec r0) (norm_nonneg e))
      rw [he_norm, one_mul] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hr0_le (norm_nonneg E))
    have ht3 : ‖⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜‖ ≤
        (s * bRow / a) * (‖E‖ * (s * bCol / a)) :=
      (norm_inner_le_norm l0 (WithLp.toLp 2 (E *ᵥ r0.ofLp) : EuclideanSpace 𝕜 n)).trans
        (mul_le_mul hl0_le ((E.l2_opNorm_mulVec r0).trans
          (mul_le_mul_of_nonneg_left hr0_le (norm_nonneg E))) (norm_nonneg _) (by positivity))
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq ?_)
    ring
  have hden_ge : 1 - bRow * bCol / a ^ 2 ≤
      ‖⟪eigBranchLeftVec d E i s, eigBranchRightVec d E i s⟫_𝕜‖ := by
    rw [inner_eigBranchLeftVec_eigBranchRightVec_eq E i s]
    set l0 : EuclideanSpace 𝕜 n := leftEigResidual0 i (eigBranchLeftVec d E i s)
    set r0 : EuclideanSpace 𝕜 n := eigResidual0 i (eigBranchRightVec d E i s)
    have hrev : (1 : ℝ) - ‖⟪l0, r0⟫_𝕜‖ ≤ ‖(1 : 𝕜) + ⟪l0, r0⟫_𝕜‖ := by
      simpa using norm_sub_norm_le (1 : 𝕜) (-⟪l0, r0⟫_𝕜)
    have hinner : ‖⟪l0, r0⟫_𝕜‖ ≤ (s * bRow / a) * (s * bCol / a) :=
      (norm_inner_le_norm l0 r0).trans (mul_le_mul hl0_le hr0_le (norm_nonneg _) (by positivity))
    have hs2 : (s * bRow / a) * (s * bCol / a) ≤ bRow * bCol / a ^ 2 := by
      have hss : s ^ 2 ≤ 1 := by nlinarith
      have h1 : (s * bRow / a) * (s * bCol / a) = s ^ 2 * (bRow * bCol / a ^ 2) := by ring
      rw [h1]
      exact mul_le_of_le_one_left (by positivity) hss
    linarith
  have h1m_pos : 0 < 1 - bRow * bCol / a ^ 2 := by
    have heq : 1 - bRow * bCol / a ^ 2 = (a - bRow * bCol / a) / a := by
      rw [sub_div, div_self ha_pos.ne', div_div, sq]
    rw [heq]
    exact div_pos hden_pos ha_pos
  have hdiv := div_le_div₀ (by positivity) hnum_le h1m_pos hden_ge
  exact hdiv.trans_eq (algebraic_deriv_bound_eq ha_pos.ne')

/-- **Non-asymptotic eigenvalue bounds (`thm:boundeige2`)**: for `t ∈ Set.Icc 0 1` and
`3 * ‖E‖ < eigGap d i`, both the refined bound using `‖B(i, :)‖`, `‖B(:, i)‖` and the
spectral-gap ratio bound in terms of `ρ_i = ‖E‖ / eigGap d i` (repaired numerator `1 - 2 * ρ_i`)
hold for `‖eigBranchVal d E i t - d i‖`. -/
theorem thm_boundeige2 {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hgap3 : 3 * ‖E‖ < eigGap d i) :
    let B := canonicalCommutatorPartner d E
    let rho := ‖E‖ / eigGap d i
    let bRow := ‖rowVec B i‖
    let bCol := ‖colVec B i‖
    ‖eigBranchVal d E i t - d i‖ ≤
        (t ^ 2 * ‖E‖ * ((bRow + bCol) / 2) +
          t ^ 3 * ‖E‖ * bRow * bCol / (3 * (1 - 2 * rho))) /
          (1 - 2 * rho - bRow * bCol / (1 - 2 * rho)) ∧
      (t ^ 2 * ‖E‖ * ((bRow + bCol) / 2) +
          t ^ 3 * ‖E‖ * bRow * bCol / (3 * (1 - 2 * rho))) /
          (1 - 2 * rho - bRow * bCol / (1 - 2 * rho)) ≤
        (t ^ 2 * ‖E‖ * (rho + (t / 3) * (rho ^ 2 / (1 - 2 * rho)))) /
          (1 - 2 * rho - rho ^ 2 / (1 - 2 * rho)) := by
  dsimp only
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  set B := canonicalCommutatorPartner d E
  set rho := ‖E‖ / eigGap d i
  set bRow := ‖rowVec B i‖
  set bCol := ‖colVec B i‖
  set a := 1 - 2 * rho
  have hrho_nn : 0 ≤ rho := by positivity
  have h3rho : 3 * rho < 1 := by
    dsimp only [rho]; rw [← mul_div_assoc, div_lt_one hgap]; exact hgap3
  have ha_pos : 0 < a := one_sub_two_rho_pos h3rho
  have hden_rho_pos : 0 < a - rho ^ 2 / a := denom_boundeige2_pos h3rho
  have hbRow_le : bRow ≤ rho := norm_rowVec_canonicalCommutatorPartner_le hd E i
  have hbCol_le : bCol ≤ rho := norm_colVec_canonicalCommutatorPartner_le hd E i
  have hprod_le : bRow * bCol ≤ rho ^ 2 :=
    (mul_le_mul hbRow_le hbCol_le (norm_nonneg _) hrho_nn).trans_eq (sq rho).symm
  have hden_pos : 0 < a - bRow * bCol / a := by
    have hdiv : bRow * bCol / a ≤ rho ^ 2 / a := div_le_div_of_nonneg_right hprod_le ha_pos.le
    linarith
  set D := a - bRow * bCol / a
  set c₁ := (‖E‖ * (bRow + bCol)) / D
  set c₂ := (‖E‖ * bRow * bCol / a) / D
  let g : ℝ → ℝ := fun s ↦ c₁ * s + c₂ * s ^ 2
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hle_ae : ∀ᵐ s ∂MeasureTheory.volume,
      s ∈ Set.Ioc (0 : ℝ) t → ‖deriv (eigBranchVal d E i) s‖ ≤ g s := by
    filter_upwards with s hs
    have hpt := norm_deriv_eigBranchVal_le hd hE i ht hgap3 ⟨hs.1.le, hs.2⟩
    refine hpt.trans_eq ?_
    dsimp only [g, c₁, c₂, D, a, rho, bRow, bCol, B]
    ring
  have hint_le : ‖∫ s in (0 : ℝ)..t, deriv (eigBranchVal d E i) s‖ ≤ ∫ s in (0 : ℝ)..t, g s :=
    intervalIntegral.norm_integral_le_of_norm_le ht.1 hle_ae hg_int
  have hg_eval : ∫ s in (0 : ℝ)..t, g s =
      (t ^ 2 * ‖E‖ * ((bRow + bCol) / 2) +
        t ^ 3 * ‖E‖ * bRow * bCol / (3 * a)) / D := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ c₁ * s) MeasureTheory.volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have h2 : IntervalIntegrable (fun s : ℝ ↦ c₂ * s ^ 2) MeasureTheory.volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    change ∫ s in (0 : ℝ)..t, (c₁ * s + c₂ * s ^ 2) = _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    dsimp only [c₁, c₂]
    field_simp [ha_pos.ne', hden_pos.ne']
  have hfirst : ‖eigBranchVal d E i t - d i‖ ≤
      (t ^ 2 * ‖E‖ * ((bRow + bCol) / 2) + t ^ 3 * ‖E‖ * bRow * bCol / (3 * a)) / D := by
    rw [eigBranchVal_integral_eq hd E i ht hgap3]
    exact hint_le.trans_eq hg_eval
  refine ⟨hfirst, ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have hnum_le : t ^ 2 * ‖E‖ * ((bRow + bCol) / 2) + t ^ 3 * ‖E‖ * bRow * bCol / (3 * a) ≤
      t ^ 2 * ‖E‖ * (rho + (t / 3) * (rho ^ 2 / a)) := by
    have havg : (bRow + bCol) / 2 ≤ rho := by linarith
    have ht1 : t ^ 2 * ‖E‖ * ((bRow + bCol) / 2) ≤ t ^ 2 * ‖E‖ * rho :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    have ht2 : t ^ 3 * ‖E‖ * bRow * bCol / (3 * a) ≤ t ^ 3 * ‖E‖ * rho ^ 2 / (3 * a) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [mul_assoc (t ^ 3 * ‖E‖) bRow bCol]
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have heq : t ^ 2 * ‖E‖ * rho + t ^ 3 * ‖E‖ * rho ^ 2 / (3 * a) =
        t ^ 2 * ‖E‖ * (rho + (t / 3) * (rho ^ 2 / a)) := by
      field [ha_pos.ne']
    linarith
  have hden_le : a - rho ^ 2 / a ≤ D := by
    dsimp only [D]
    linarith [div_le_div_of_nonneg_right hprod_le ha_pos.le]
  have hnum_nn : 0 ≤ t ^ 2 * ‖E‖ * (rho + (t / 3) * (rho ^ 2 / a)) := by positivity
  exact div_le_div₀ hnum_nn hnum_le hden_rho_pos hden_le

end NonAsymptoticEigenvalueBounds

end Papers.arxiv_2602_22084
